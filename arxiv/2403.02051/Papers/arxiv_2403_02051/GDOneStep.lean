/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v1), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02051.Moments
public import Papers.arxiv_2403_02051.Perturbation

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Subordinated One-Step Sensitivity Bounds for Heavy-Tailed Noisy (S)GD

Proves concave subadditivity (`rpow_add_le_add_rpow_of_le_one`), minibatch drift and Bernoulli
contraction, the subordinated one-step $V$-norm bound (Lemma 15), and $O(1 / n)$ sensitivity
bounds $\gamma \le C_\gamma / n$ for noisy GD (Lemma 7), fixed size-$b$ minibatches, and
minibatch SGD (Lemma 20) in `arXiv:2403.02051v1`.

## Formalization notes

* Lemma 15 (lines 847–848) and line 891 of `main.tex` print covariance $\phi \sigma^2 I_d$
  instead of $2 \phi \sigma^2 I_d$ (needed for Eq. (10)) and omit $1 / 2$ in Gaussian KL. With
  true covariance $2 \phi \sigma^2 I_d$ (`mvnStep`),
  $\mathrm{KL} = \|\Delta T(\theta)\|^2 / (4 \phi \sigma^2)$ (`toReal_klDiv_mvnStep`), smaller by
  $1 / 4$, so $C_6, C_7$ in lines 1031 and 1039 remain valid upper bounds.
* `stepKernel_weightedTVDist_le_subordinator` and `lem_v_norm_cond` include explicit Lean
  integrability guards on $V$, $V^2$, and the $(0, \infty)$ subordinator integral.
-/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_02051

/-! ### 1. Reusable Minibatch Gradient, Quadratic Drift, and Bernoulli Estimates -/
section DriftHelpers
/-- Concave subadditivity $(a + b)^r \le a^r + b^r$ for $a, b \ge 0$ and $0 \le r \le 1$. -/
theorem rpow_add_le_add_rpow_of_le_one {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : (a + b) ^ r ≤ a ^ r + b ^ r := Real.rpow_add_le_add_rpow ha hb hr0 hr1
/-- Lower bound $\|\theta - \vartheta_\star\|^p \le V_p(\theta)$ for $p \ge 0$. -/
theorem norm_sub_rpow_le_lyapunovV {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp0 : 0 ≤ p)
    (θ : EuclideanSpace ℝ (Fin d)) : ‖θ - θstar‖ ^ p ≤ lyapunovV θstar p θ := by
  rw [lyapunovV_def, show ‖θ - θstar‖ ^ p = (‖θ - θstar‖ ^ 2) ^ (p / 2) by
    rw [← Real.rpow_two ‖_‖, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
  exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
/-- Under `HasUniversalStablePoint f θstar`, every minibatch gradient vanishes at `θstar`. -/
theorem minibatchGrad_eq_zero_of_universalStablePoint {X : Type*} {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    (hstar : HasUniversalStablePoint f θstar) (X_n : Fin n → X) (Ω : Finset (Fin n)) :
    minibatchGrad f θstar X_n Ω = 0 := by
  simp [minibatchGrad_def, (hasUniversalStablePoint_iff f θstar).mp hstar]
/-- Under `HasUniversalStablePoint f θstar`, the full-dataset ERM gradient vanishes at `θstar`. -/
theorem ermGrad_eq_zero_of_universalStablePoint {X : Type*} {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    (hstar : HasUniversalStablePoint f θstar) (X_n : Fin n → X) : ermGrad f θstar X_n = 0 := by
  rw [← minibatchGrad_univ]; exact minibatchGrad_eq_zero_of_universalStablePoint hstar X_n .univ
/-- Same-batch Lipschitz bound on `minibatchGrad` under `IsPseudoLipschitzGrad`. -/
theorem norm_minibatchGrad_sub_le {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ : ℝ} {X_n : Fin n → X} {Ω : Finset (Fin n)}
    (hΩ : Ω.Nonempty) (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖minibatchGrad f θ₁ X_n Ω - minibatchGrad f θ₂ X_n Ω‖ ≤ K₁ * ‖θ₁ - θ₂‖ := by
  have hc : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  rw [minibatchGrad_def, minibatchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa [dist_self] using hf1.norm_gradient_sub_le θ₁ θ₂ (X_n i) (X_n i)))
    (inv_nonneg.mpr hc.le)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hc.ne']
/-- Same-batch dissipativity lower bound on `minibatchGrad` under `IsDissipativeLoss`. -/
theorem dissipative_minibatchGrad {X : Type*} {n d : ℕ} {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {B m K : ℝ} {X_n : Fin n → X} {Ω : Finset (Fin n)} (hΩ : Ω.Nonempty)
    (hf2 : IsDissipativeLoss f B m K) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    m * ‖θ₁ - θ₂‖ ^ 2 - K ≤ ⟪minibatchGrad f θ₁ X_n Ω - minibatchGrad f θ₂ X_n Ω, θ₁ - θ₂⟫ := by
  have hc : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  rw [minibatchGrad_def, minibatchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
    real_inner_smul_left, sum_inner]
  refine (?_ : _ = (Ω.card : ℝ)⁻¹ * ∑ _i ∈ Ω, (m * ‖θ₁ - θ₂‖ ^ 2 - K)).trans_le
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf2.dissipative θ₁ θ₂ (X_n i))
      (inv_nonneg.mpr hc.le))
  simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hc.ne']
/-- Quadratic one-step drift contraction for `minibatchDrift` (Eqs. (31), (43), (59)). -/
theorem norm_sub_minibatchDrift_sq_le {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η : ℝ} {X_n : Fin n → X}
    {Ω : Finset (Fin n)} {θstar : EuclideanSpace ℝ (Fin d)} (hΩ : Ω.Nonempty)
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (h0 : minibatchGrad f θstar X_n Ω = 0) (hη : 0 ≤ η) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖minibatchDrift f X_n Ω η θ - θstar‖ ^ 2 ≤
      (1 - 2 * η * m + η ^ 2 * K₁ ^ 2) * ‖θ - θstar‖ ^ 2 + 2 * η * K := by
  have hlip := norm_minibatchGrad_sub_le (X_n := X_n) hΩ hf1 θ θstar
  have hdiss := dissipative_minibatchGrad (X_n := X_n) hΩ hf2 θ θstar
  rw [h0, sub_zero] at hlip hdiss
  have hlip_sq : ‖minibatchGrad f θ X_n Ω‖ ^ 2 ≤ K₁ ^ 2 * ‖θ - θstar‖ ^ 2 := by
    nlinarith [norm_nonneg (minibatchGrad f θ X_n Ω), hf1.k1_pos, norm_nonneg (θ - θstar)]
  have hexp : ‖minibatchDrift f X_n Ω η θ - θstar‖ ^ 2 = ‖θ - θstar‖ ^ 2 -
      2 * η * ⟪minibatchGrad f θ X_n Ω, θ - θstar⟫ + η ^ 2 * ‖minibatchGrad f θ X_n Ω‖ ^ 2 := by
    rw [minibatchDrift_def, sub_right_comm, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm (θ - θstar), norm_smul, Real.norm_of_nonneg hη]; ring
  rw [hexp]; nlinarith [sq_nonneg η]
/-- Full-batch quadratic drift contraction for `gdDrift` under `ermGrad f θstar X_n = 0`. -/
theorem norm_sub_gdDrift_sq_le {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η : ℝ} {X_n : Fin n → X}
    {θstar : EuclideanSpace ℝ (Fin d)} (hn : 1 ≤ n) (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (h0 : ermGrad f θstar X_n = 0) (hη : 0 ≤ η)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gdDrift f X_n η θ - θstar‖ ^ 2 ≤
      (1 - 2 * η * m + η ^ 2 * K₁ ^ 2) * ‖θ - θstar‖ ^ 2 + 2 * η * K := by
  rw [← minibatchDrift_univ]; exact norm_sub_minibatchDrift_sq_le
    (Finset.card_pos.mp (by simp; omega)) hf1 hf2 (by simpa using h0) hη θ
/-- Fractional $p$-th power drift bound for `minibatchDrift` ($0 < p \le 2$). -/
theorem norm_sub_minibatchDrift_rpow_le {X : Type*} [PseudoMetricSpace X] {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K η p : ℝ} {X_n : Fin n → X}
    {Ω : Finset (Fin n)} {θstar : EuclideanSpace ℝ (Fin d)} (hΩ : Ω.Nonempty) (hmK : m ≤ K₁)
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (h0 : minibatchGrad f θstar X_n Ω = 0) (hη : 0 ≤ η) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖minibatchDrift f X_n Ω η θ - θstar‖ ^ p ≤
      (1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2) * ‖θ - θstar‖ ^ p + (2 * η * K) ^ (p / 2) := by
  have hqη_nn : 0 ≤ 1 - 2 * η * m + η ^ 2 * K₁ ^ 2 := one_sub_two_mul_add_sq_nonneg hmK hf2.m_pos.le
  have hsq := norm_sub_minibatchDrift_sq_le hΩ hf1 hf2 h0 hη θ
  rw [show ‖minibatchDrift f X_n Ω η θ - θstar‖ ^ p =
      (‖minibatchDrift f X_n Ω η θ - θstar‖ ^ 2) ^ (p / 2) by
    rw [← Real.rpow_two ‖_‖, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
  refine ((Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)).trans
    (Real.rpow_add_le_add_rpow (by positivity) (mul_nonneg (by positivity) hf2.k_nonneg)
      (by positivity) (by linarith))).trans_eq ?_
  rw [Real.mul_rpow hqη_nn (sq_nonneg _), ← Real.rpow_two ‖θ - θstar‖,
    ← Real.rpow_mul (norm_nonneg _), show 2 * (p / 2) = p by ring]
/-- Bernoulli contraction inequality for $(1 - 2\eta m + \eta^2 K_1^2)^{p / 2}$ when
$0 < \eta < \min(m / K_1^2, 1 / m)$ and $0 < p \le 1$ (Lemma 16 proof, `main.tex` line 1083). -/
theorem one_sub_two_mul_add_sq_rpow_le {m K₁ η p : ℝ} (hm : 0 < m) (hK₁ : 0 < K₁) (hmK : m ≤ K₁)
    (hη0 : 0 < η) (hη : η < min (m / K₁ ^ 2) (1 / m)) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2) ≤ 1 - η * m * p / 2 ∧ 0 < 1 - η * m * p / 2 := by
  have hK_mul : η * K₁ ^ 2 < m := (lt_div_iff₀ (sq_pos_of_pos hK₁)).mp (lt_min_iff.mp hη).1
  have hηm_lt : η * m < 1 := (lt_div_iff₀ hm).mp (lt_min_iff.mp hη).2
  set qη : ℝ := 1 - 2 * η * m + η ^ 2 * K₁ ^ 2
  have hbern := Real.geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := 1 - p / 2)
    (p₁ := qη) (p₂ := 1) (by linarith) (by linarith) (one_sub_two_mul_add_sq_nonneg hmK hm.le)
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at hbern
  have hquad_le : qη ≤ 1 - η * m := by dsimp [qη]; nlinarith
  exact ⟨hbern.trans (by nlinarith), by nlinarith⟩
end DriftHelpers

/-! ### 2. Subordinated One-Step Weighted-TV Bound (`lem:v_norm_cond`) -/
section SubordinatedStep
/-- Conditional Gaussian transition law $\mathcal{N}(m, 2 \phi \sigma^2 I_d)$ in subordination. -/
def mvnStep {d : ℕ} (σ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (φ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian m ((2 * φ * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
theorem mvnStep_def {d : ℕ} (σ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (φ : ℝ) : mvnStep σ m φ =
    multivariateGaussian m ((2 * φ * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl
instance instIsProbabilityMeasureMvnStep {d : ℕ} (σ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (φ : ℝ) :
    IsProbabilityMeasure (mvnStep σ m φ) := by rw [mvnStep_def]; infer_instance
theorem measurable_mvnStep {d : ℕ} (σ : ℝ) (m : EuclideanSpace ℝ (Fin d)) :
    Measurable (mvnStep σ m) :=
  measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))
private def mvnStepKernel {d : ℕ} (σ : ℝ) (m : EuclideanSpace ℝ (Fin d)) :
    Kernel ℝ (EuclideanSpace ℝ (Fin d)) := ⟨mvnStep σ m, measurable_mvnStep σ m⟩
private lemma dotProduct_smul_one_mulVec_local {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec u.ofLp = c * ‖u‖ ^ 2 := by
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Subordination representation of one step under `scaledNoiseLaw d α σ` ($0 < \alpha < 2$). -/
theorem stepKernel_scaledNoiseLaw_eq_bind {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : Measurable T) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    stepKernel T hT (scaledNoiseLaw d α σ) θ =
      (stableSubMeasure α 1).bind (fun φ ↦ mvnStep σ (T θ) φ) := by
  have : IsProbabilityMeasure (stableSubMeasure α 1) := isProbabilityMeasure_stableSubMeasure
    hα0 hα2 1
  have : IsProbabilityMeasure ((stableSubMeasure α 1).bind (mvnStep σ (T θ))) := ⟨by
    rw [Measure.bind_apply .univ (measurable_mvnStep σ (T θ)).aemeasurable]; simp [measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_apply, integral_stepKernel (by fun_prop), integral_scaledNoiseLaw d α σ (by fun_prop)]
  have hlhs : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (((⟪T θ + σ • ξ, u⟫ : ℝ) : ℂ) * .I)) =
      fun ξ ↦ Complex.exp (((⟪T θ, u⟫ : ℝ) : ℂ) * .I) *
        Complex.exp (((⟪ξ, σ • u⟫ : ℝ) : ℂ) * .I) := funext fun ξ ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, Complex.ofReal_add, add_mul,
      Complex.exp_add]
  rw [hlhs, integral_const_mul, ← charFun_apply,
    charFun_isotropicStableLaw d hα0 hα2.le one_pos (σ • u), charFun_apply,
    Measure.integral_bind (measurable_mvnStep σ (T θ)).aemeasurable
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by simp))]
  have hae_nn : ∀ᵐ φ ∂(stableSubMeasure α 1), 0 ≤ φ := by
    rw [ae_iff]; convert stableSubMeasure_Iio_zero hα0 hα2 1 using 2; ext φ; simp [not_le]
  have hcongr : (fun φ : ℝ ↦ ∫ y, Complex.exp (((⟪y, u⟫ : ℝ) : ℂ) * .I) ∂(mvnStep σ (T θ) φ)) =ᵐ[
      stableSubMeasure α 1] fun φ ↦ Complex.exp (((⟪T θ, u⟫ : ℝ) : ℂ) * .I) *
        ((Real.exp (-(‖σ • u‖ ^ 2 * φ)) : ℝ) : ℂ) := by
    filter_upwards [hae_nn] with φ hφ
    rw [← charFun_apply, mvnStep_def, charFun_multivariateGaussian
      (Matrix.PosDef.one.posSemidef.smul (by positivity)) u, dotProduct_smul_one_mulVec_local,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; rw [real_inner_comm u (T θ), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast; ring
  rw [integral_congr_ae hcongr, integral_const_mul, integral_complex_ofReal,
    integral_stableSubMeasure_eq_setIntegral hα0 hα2 one_pos,
    laplace_stableSubDensity hα0 hα2 one_pos (sq_nonneg ‖σ • u‖), Complex.ofReal_exp]
  congr 2; rw [← Real.rpow_two ‖σ • u‖, ← Real.rpow_mul (norm_nonneg _),
    show (2 : ℝ) * (α / 2) = α by ring, Complex.ofReal_neg]
/-- Exact real-valued KL divergence between two subordinated Gaussian step laws `mvnStep`. -/
theorem toReal_klDiv_mvnStep {d : ℕ} {σ φ : ℝ} (hσ : 0 < σ) (hφ : 0 < φ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    (klDiv (mvnStep σ m₁ φ) (mvnStep σ m₂ φ)).toReal = ‖m₁ - m₂‖ ^ 2 / (4 * φ * σ ^ 2) := by
  set v : ℝ := 2 * φ * σ ^ 2; have hv : 0 < v := by positivity
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • 1 := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul,
      Matrix.mul_one])
  rw [mvnStep_def, mvnStep_def,
    toReal_klDiv_multivariateGaussian_same_cov m₁ m₂ (Matrix.PosDef.one.smul hv), hinv, map_smul,
    LinearMap.smul_apply, real_inner_smul_right,
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (m₂ - m₁) = m₂ - m₁ by ext i; simp,
    real_inner_self_eq_norm_sq, norm_sub_rev]
  dsimp only [v]; field_simp [hσ.ne', hφ.ne']; ring
private lemma integrable_integral_mvnStep {d : ℕ} {α σ : ℝ} {m : EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h)
    (hh : Integrable h ((stableSubMeasure α 1).bind (mvnStep σ m))) :
    Integrable (fun φ ↦ ∫ y, h y ∂(mvnStep σ m φ)) (stableSubMeasure α 1) :=
  ((Measure.integrable_bind_iff (measurable_mvnStep σ m) hm.aestronglyMeasurable).mp hh).2.mono'
    (hm.stronglyMeasurable.integral_kernel (κ := mvnStepKernel σ m)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm h)
/-- General subordinated one-step `weightedTVDist` bound ($0 < \alpha < 2$, $\sigma > 0$). -/
theorem stepKernel_weightedTVDist_le_subordinator {d : ℕ}
    (T₁ T₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT₁ : Measurable T₁)
    (hT₂ : Measurable T₂) {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    (hV1 : ∀ y, 1 ≤ V y) {α σ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin d))
    (hV_int₁ : Integrable V (stepKernel T₁ hT₁ (scaledNoiseLaw d α σ) θ))
    (hV_int₂ : Integrable V (stepKernel T₂ hT₂ (scaledNoiseLaw d α σ) θ))
    (hV2_mvn₁ : ∀ φ > 0, Integrable (fun y ↦ V y ^ 2) (mvnStep σ (T₁ θ) φ))
    (hV2_mvn₂ : ∀ φ > 0, Integrable (fun y ↦ V y ^ 2) (mvnStep σ (T₂ θ) φ))
    (hRHS_int : IntegrableOn (fun φ ↦ Real.sqrt (2 * (∫ y, V y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
        ∫ y, V y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) *
      (klDiv (mvnStep σ (T₁ θ) φ) (mvnStep σ (T₂ θ) φ)).toReal) * stableSubDensity α 1 φ)
      (Ioi (0 : ℝ)) volume) :
    weightedTVDist V (stepKernel T₁ hT₁ (scaledNoiseLaw d α σ) θ)
        (stepKernel T₂ hT₂ (scaledNoiseLaw d α σ) θ) ≤
      ∫ φ in Ioi (0 : ℝ), Real.sqrt (2 * (∫ y, V y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
          ∫ y, V y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) *
        (klDiv (mvnStep σ (T₁ θ) φ) (mvnStep σ (T₂ θ) φ)).toReal) * stableSubDensity α 1 φ := by
  refine (weightedTVDist_le_iff hV_int₁ hV_int₂ (setIntegral_nonneg measurableSet_Ioi fun φ _ ↦
    mul_nonneg (Real.sqrt_nonneg _) (stableSubDensity_nonneg α 1 φ))).mpr fun h hm hle ↦ ?_
  have hh := fun T (hT : Measurable T)
      (hVi : Integrable V (stepKernel T hT (scaledNoiseLaw d α σ) θ)) ↦
    stepKernel_scaledNoiseLaw_eq_bind T hT hα0 hα2 σ θ ▸
      hVi.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hh₁ := hh T₁ hT₁ hV_int₁; have hh₂ := hh T₂ hT₂ hV_int₂
  have hg₁ := integrable_integral_mvnStep hm hh₁; have hg₂ := integrable_integral_mvnStep hm hh₂
  have hdiff_int : IntegrableOn
      (fun φ ↦ (∫ y, h y ∂(mvnStep σ (T₁ θ) φ) - ∫ y, h y ∂(mvnStep σ (T₂ θ) φ)) *
        stableSubDensity α 1 φ) (Ioi (0 : ℝ)) volume := by
    have hd := hg₁.sub hg₂
    rw [stableSubMeasure_eq_withDensity hα0 hα2 one_pos,
      integrable_withDensity_iff_integrable_smul' (measurable_stableSubDensity α 1).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hd
    exact (hd.integrableOn : IntegrableOn _ (Ioi (0 : ℝ)) volume).congr_fun (fun φ _ ↦ by
      dsimp only [Pi.sub_apply]
      rw [ENNReal.toReal_ofReal (stableSubDensity_nonneg α 1 φ), smul_eq_mul, mul_comm])
      measurableSet_Ioi
  rw [stepKernel_scaledNoiseLaw_eq_bind T₁ hT₁ hα0 hα2 σ θ,
    stepKernel_scaledNoiseLaw_eq_bind T₂ hT₂ hα0 hα2 σ θ,
    Measure.integral_bind (measurable_mvnStep σ (T₁ θ)).aemeasurable hh₁,
    Measure.integral_bind (measurable_mvnStep σ (T₂ θ)).aemeasurable hh₂, ← integral_sub hg₁ hg₂,
    integral_stableSubMeasure_eq_setIntegral hα0 hα2 one_pos]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hdiff_int.abs hRHS_int
    measurableSet_Ioi fun φ hφ ↦ ?_)
  have hφ_pos : 0 < φ := hφ; rw [abs_mul, abs_of_nonneg (stableSubDensity_nonneg α 1 φ)]
  refine mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg α 1 φ)
  have hS : ((2 * φ * σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hV_of_sq : ∀ {μ : Measure (EuclideanSpace ℝ (Fin d))},
      Integrable (fun y ↦ V y ^ 2) μ → Integrable V μ := fun hsq ↦
    hsq.mono' hV.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (by linarith [hV1 y])]; nlinarith [hV1 y])
  have hvkl := (abs_integral_sub_le_weightedTVDist (hV_of_sq (hV2_mvn₁ φ hφ_pos))
    (hV_of_sq (hV2_mvn₂ φ hφ_pos)) hm hle).trans (lem_vnorm_kl hV hV1 (hV2_mvn₁ φ hφ_pos)
      (hV2_mvn₂ φ hφ_pos) (klDiv_multivariateGaussian_ne_top hS hS))
  have hsum_nn : 0 ≤ ∫ y, V y ^ 2 ∂(mvnStep σ (T₁ θ) φ) + ∫ y, V y ^ 2 ∂(mvnStep σ (T₂ θ) φ) :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  rwa [add_comm (∫ y, V y ^ 2 ∂(mvnStep σ (T₂ θ) φ)), ← Real.sqrt_mul zero_le_two _,
    ← Real.sqrt_mul (mul_nonneg zero_le_two hsum_nn) _] at hvkl

/-- **Lemma 15** of `arXiv:2403.02051v1`: subordinated conditional
KL-to-$V$-norm bound between noisy GD transition kernels $P$ and $\hat{P}$ ($\alpha \in (1, 2)$). -/
theorem lem_v_norm_cond {X : Type*} {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (hf : ∀ x : X, Differentiable ℝ (fun θ ↦ f θ x)) (X_n Xhat_n : Fin n → X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V) (hV1 : ∀ y, 1 ≤ V y) {η σ α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hσ : 0 < σ) (θ : EuclideanSpace ℝ (Fin d))
    (hV_int₁ : Integrable V (gdKernel f hf X_n η σ α θ))
    (hV_int₂ : Integrable V (gdKernel f hf Xhat_n η σ α θ))
    (hV2_mvn₁ : ∀ φ > 0, Integrable (fun y ↦ V y ^ 2) (mvnStep σ (gdDrift f X_n η θ) φ))
    (hV2_mvn₂ : ∀ φ > 0, Integrable (fun y ↦ V y ^ 2) (mvnStep σ (gdDrift f Xhat_n η θ) φ))
    (hRHS_int : IntegrableOn (fun φ ↦ Real.sqrt (2 *
        (∫ y, V y ^ 2 ∂(mvnStep σ (gdDrift f X_n η θ) φ) +
          ∫ y, V y ^ 2 ∂(mvnStep σ (gdDrift f Xhat_n η θ) φ)) *
        (klDiv (mvnStep σ (gdDrift f X_n η θ) φ)
          (mvnStep σ (gdDrift f Xhat_n η θ) φ)).toReal) * stableSubDensity α 1 φ)
      (Ioi (0 : ℝ)) volume) :
    weightedTVDist V (gdKernel f hf X_n η σ α θ) (gdKernel f hf Xhat_n η σ α θ) ≤
      ∫ φ in Ioi (0 : ℝ), Real.sqrt (2 * (∫ y, V y ^ 2 ∂(mvnStep σ (gdDrift f X_n η θ) φ) +
          ∫ y, V y ^ 2 ∂(mvnStep σ (gdDrift f Xhat_n η θ) φ)) *
        (klDiv (mvnStep σ (gdDrift f X_n η θ) φ)
          (mvnStep σ (gdDrift f Xhat_n η θ) φ)).toReal) * stableSubDensity α 1 φ := by
  have hgd : ∀ Y_n : Fin n → X, gdKernel f hf Y_n η σ α θ =
      stepKernel (gdDrift f Y_n η) (measurable_gdDrift f hf Y_n η) (scaledNoiseLaw d α σ) θ :=
    fun _ ↦ by rw [gdKernel_apply, stepKernel_apply]
  rw [hgd X_n] at hV_int₁ ⊢; rw [hgd Xhat_n] at hV_int₂ ⊢
  exact stepKernel_weightedTVDist_le_subordinator _ _ _ _ hV hV1 (zero_lt_one.trans hα1) hα2 hσ θ
    hV_int₁ hV_int₂ hV2_mvn₁ hV2_mvn₂ hRHS_int
end SubordinatedStep

/-! ### 3. One-Step Sensitivity Bounds (`lem:gamma_gd_new`) -/
section OneStepSensitivity
/-- Standard Gaussian $2p$-th radial moment $C(p) = 2^p \Gamma(p + d / 2) / \Gamma(d / 2)$. -/
def gaussMomentConst (d : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ p * Real.Gamma (p + (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
theorem gaussMomentConst_def (d : ℕ) (p : ℝ) : gaussMomentConst d p =
    (2 : ℝ) ^ p * Real.Gamma (p + (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by rfl
theorem gaussMomentConst_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : -(d : ℝ) / 2 < p) :
    0 < gaussMomentConst d p := by
  rw [gaussMomentConst_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos two_pos p) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (half_pos (Nat.cast_pos.mpr hd)))
/-- Scaled numerator $n C_6$ from line 1031 of `main.tex`. -/
def gdGammaC6 (α p K₁ K₂ m D η σ : ℝ) : ℝ :=
  (8 * K₂ * D * η / σ) * (Real.Gamma (1 + 1 / α) / Real.sqrt Real.pi) *
    (1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2)
theorem gdGammaC6_def (α p K₁ K₂ m D η σ : ℝ) :
    gdGammaC6 α p K₁ K₂ m D η σ = (8 * K₂ * D * η / σ) *
      (Real.Gamma (1 + 1 / α) / Real.sqrt Real.pi) *
      (1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2) := by rfl
private lemma gdGammaC6_nonneg {α p K₁ K₂ m D η σ : ℝ} (hα0 : 0 < α) (hm0 : 0 ≤ m) (hmK : m ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hD : 0 ≤ D) (hη : 0 ≤ η) (hσ : 0 < σ) : 0 ≤ gdGammaC6 α p K₁ K₂ m D η σ := by
  have := one_sub_two_mul_add_sq_nonneg (η := η) hmK hm0
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / α); rw [gdGammaC6_def]; positivity
/-- Scaled numerator $n C_7$ from line 1039 of `main.tex`. -/
def gdGammaC7 (d : ℕ) (α p K₂ K D η σ : ℝ) : ℝ :=
  (4 * K₂ * D * η / σ) *
    ((2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α) * (Real.sqrt 2 + (2 * η * K) ^ (p / 2)) +
      (Real.Gamma ((1 + α - p) / α) / Real.Gamma ((3 - p) / 2)) *
        Real.sqrt 2 * σ ^ p * Real.sqrt (gaussMomentConst d p))
theorem gdGammaC7_def (d : ℕ) (α p K₂ K D η σ : ℝ) :
    gdGammaC7 d α p K₂ K D η σ = (4 * K₂ * D * η / σ) *
      ((2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α) * (Real.sqrt 2 + (2 * η * K) ^ (p / 2)) +
        (Real.Gamma ((1 + α - p) / α) / Real.Gamma ((3 - p) / 2)) *
          Real.sqrt 2 * σ ^ p * Real.sqrt (gaussMomentConst d p)) := by rfl
private lemma gdGammaC7_nonneg (d : ℕ) {α p K₂ K D η σ : ℝ} (hα0 : 0 < α) (hp3 : p < 3)
    (hαp : p < 1 + α) (hK₂ : 0 ≤ K₂) (hK : 0 ≤ K) (hD : 0 ≤ D) (hη : 0 ≤ η) (hσ : 0 < σ) :
    0 ≤ gdGammaC7 d α p K₂ K D η σ := by
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / α)
  have := Real.Gamma_pos_of_pos (div_pos (by linarith) hα0 : 0 < (1 + α - p) / α)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (3 - p) / 2); rw [gdGammaC7_def]; positivity
/-- Sensitivity constant $C_\gamma = n (C_6 + C_7) (2 + \|\vartheta_\star\|)$ from Lemma 7. -/
def gdGammaConst (d : ℕ) (α p K₁ K₂ m K D η σ : ℝ) (θstar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gdGammaC6 α p K₁ K₂ m D η σ + gdGammaC7 d α p K₂ K D η σ) * (2 + ‖θstar‖)
theorem gdGammaConst_def (d : ℕ) (α p K₁ K₂ m K D η σ : ℝ) (θstar : EuclideanSpace ℝ (Fin d)) :
    gdGammaConst d α p K₁ K₂ m K D η σ θstar =
      (gdGammaC6 α p K₁ K₂ m D η σ + gdGammaC7 d α p K₂ K D η σ) * (2 + ‖θstar‖) := by rfl
theorem gdGammaConst_nonneg {d : ℕ} {α p K₁ K₂ m K D η σ : ℝ}
    (θstar : EuclideanSpace ℝ (Fin d)) (hα0 : 0 < α) (hp1 : p < 3) (hm0 : 0 ≤ m) (hmK : m ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hK : 0 ≤ K) (hD : 0 ≤ D) (hη : 0 ≤ η) (hσ : 0 < σ) (hαp : p < 1 + α) :
    0 ≤ gdGammaConst d α p K₁ K₂ m K D η σ θstar := by
  rw [gdGammaConst_def]; exact mul_nonneg (add_nonneg (gdGammaC6_nonneg hα0 hm0 hmK hK₂ hD hη hσ)
    (gdGammaC7_nonneg d hα0 hp1 hαp hK₂ hK hD hη hσ)) (by positivity)
theorem gdGammaConst_pos {d : ℕ} (hd : 1 ≤ d) {α p K₁ K₂ m K D η σ : ℝ}
    (θstar : EuclideanSpace ℝ (Fin d)) (hα1 : 1 < α) (hp0 : 0 < p) (hp1 : p < 1) (hm0 : 0 ≤ m)
    (hmK : m ≤ K₁) (hK₂ : 0 < K₂) (hK : 0 ≤ K) (hD : 0 < D) (hη : 0 < η) (hσ : 0 < σ) :
    0 < gdGammaConst d α p K₁ K₂ m K D η σ θstar := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / α)
  have := Real.Gamma_pos_of_pos (div_pos (by linarith) hα0 : 0 < (1 + α - p) / α)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (3 - p) / 2)
  have := gaussMomentConst_pos hd (by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)] :
    -(d : ℝ) / 2 < p)
  have hc6 := gdGammaC6_nonneg (p := p) hα0 hm0 hmK hK₂.le hD.le hη.le hσ
  have hc7 : 0 < gdGammaC7 d α p K₂ K D η σ := by rw [gdGammaC7_def]; positivity
  rw [gdGammaConst_def]; exact mul_pos (by linarith) (by positivity)
/-- Subadditive bound $V_p(y) \le 1 + \|y - \vartheta_\star\|^p$ for $0 \le p \le 2$. -/
theorem lyapunovV_le_one_add_norm_rpow {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (y : EuclideanSpace ℝ (Fin d)) :
    lyapunovV θstar p y ≤ 1 + ‖y - θstar‖ ^ p := by
  rw [lyapunovV_def]; refine (Real.rpow_add_le_add_rpow zero_le_one (sq_nonneg _) (by linarith)
    (by linarith)).trans_eq (by rw [Real.one_rpow, ← Real.rpow_two ‖_‖,
      ← Real.rpow_mul (norm_nonneg _)]; congr 2; ring)
/-- Integrability of `lyapunovV θstar p` under `stepKernel T hT (scaledNoiseLaw d α σ) θ`. -/
theorem integrable_lyapunovV_stepKernel_small_p {d : ℕ} (hd : 1 ≤ d)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : Measurable T)
    (θstar : EuclideanSpace ℝ (Fin d)) {α σ p : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hpα : p < α) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV θstar p) (stepKernel T hT (scaledNoiseLaw d α σ) θ) := by
  rw [integrable_stepKernel_iff (measurable_lyapunovV θstar p).aestronglyMeasurable]
  refine ((integrable_const (1 + ‖T θ - θstar‖ ^ p)).add
    (integrable_rpow_norm_scaledNoiseLaw hd hα0 hα2 hp0 hpα)).mono'
      ((measurable_lyapunovV θstar p).comp (measurable_const_add _)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (lyapunovV_nonneg θstar p _)]
  have h1 : lyapunovV θstar p (T θ + ξ) ≤ 1 + ‖(T θ - θstar) + ξ‖ ^ p := by
    rw [← add_sub_right_comm]; exact lyapunovV_le_one_add_norm_rpow θstar hp0 (by linarith) _
  linarith [Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (T θ - θstar) ξ) hp0,
    Real.rpow_add_le_add_rpow (norm_nonneg (T θ - θstar)) (norm_nonneg ξ) hp0 hp1]
/-- Integrability and second-moment bound for `lyapunovV θstar p` under `mvnStep σ m φ`. -/
theorem integrable_and_integral_sq_lyapunovV_mvnStep_le {d : ℕ} (hd : 1 ≤ d)
    (θstar m : EuclideanSpace ℝ (Fin d)) {σ φ p : ℝ} (hσ : 0 < σ) (hφ : 0 < φ) (hp0 : 0 ≤ p)
    (hp_half : p ≤ 1 / 2) :
    Integrable (fun y ↦ lyapunovV θstar p y ^ 2) (mvnStep σ m φ) ∧
      ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ m φ) ≤
        1 + ‖m - θstar‖ ^ (2 * p) + 2 ^ p * φ ^ p * σ ^ (2 * p) * gaussMomentConst d p := by
  have hdpos : -(d : ℝ) < 2 * p := by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
  have hval := integral_rpow_norm_sub_multivariateGaussian_smul_one hd m
    (by positivity : 0 < 2 * φ * σ ^ 2) hdpos
  have hrad_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - m‖ ^ (2 * p))
      (mvnStep σ m φ) := by
    rw [mvnStep_def]; refine Integrable.of_integral_ne_zero ?_; rw [hval]
    exact (div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (half_pos (Nat.cast_pos.mpr hd)))).ne'
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      lyapunovV θstar p y ^ 2 ≤ (1 + ‖m - θstar‖ ^ (2 * p)) + ‖y - m‖ ^ (2 * p) := fun y ↦ by
    have hsq_eq : lyapunovV θstar p y ^ 2 = lyapunovV θstar (2 * p) y := by
      rw [lyapunovV_def, lyapunovV_def, ← Real.rpow_two ((1 + _) ^ _),
        ← Real.rpow_mul (by positivity)]; congr 1; ring
    have h1 : lyapunovV θstar (2 * p) y ≤ 1 + ‖(m - θstar) + (y - m)‖ ^ (2 * p) := by
      rw [sub_add_sub_cancel']; exact lyapunovV_le_one_add_norm_rpow θstar (by linarith)
        (by linarith) y
    linarith [hsq_eq, Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (m - θstar) (y - m))
      (by linarith : 0 ≤ 2 * p), Real.rpow_add_le_add_rpow (norm_nonneg (m - θstar))
        (norm_nonneg (y - m)) (by linarith : 0 ≤ 2 * p) (by linarith : 2 * p ≤ 1)]
  have hdom : Integrable (fun y ↦ (1 + ‖m - θstar‖ ^ (2 * p)) + ‖y - m‖ ^ (2 * p))
      (mvnStep σ m φ) := (integrable_const _).add hrad_int
  have hint := hdom.mono' ((measurable_lyapunovV θstar p).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
  refine ⟨hint, ?_⟩; have hle := integral_mono hint hdom hpt
  have hrad_eq : ∫ y, ‖y - m‖ ^ (2 * p) ∂(mvnStep σ m φ) =
      2 ^ p * φ ^ p * σ ^ (2 * p) * gaussMomentConst d p := by
    rw [mvnStep_def, hval, show 2 * p / 2 = p by ring,
      show ((d : ℝ) + 2 * p) / 2 = p + (d : ℝ) / 2 by ring,
      show 2 * (2 * φ * σ ^ 2) = (2 * 2) * (φ * σ ^ 2) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow two_pos.le two_pos.le,
      Real.mul_rpow hφ.le (sq_nonneg σ), ← Real.rpow_two σ, ← Real.rpow_mul hσ.le,
      gaussMomentConst_def]; ring
  rwa [integral_add (integrable_const _) hrad_int, integral_const, probReal_univ, one_smul,
    hrad_eq] at hle
private lemma two_factor_lyapunovV_ratio_le {d : ℕ} (θstar : EuclideanSpace ℝ (Fin d))
    {p C₆ C₇ : ℝ} (hp0 : 0 < p) (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇) (θ : EuclideanSpace ℝ (Fin d)) :
    (C₆ * ‖θ - θstar‖ ^ p + C₇) * ((1 + ‖θ - θstar‖) + ‖θstar‖) ≤
      (C₆ + C₇) * (2 + ‖θstar‖) * lyapunovV θstar (1 + p) θ := by
  set r : ℝ := ‖θ - θstar‖; set s : ℝ := ‖θstar‖
  have hr0 : 0 ≤ r := norm_nonneg _; have hs0 : 0 ≤ s := norm_nonneg _
  have hV1 : 1 ≤ lyapunovV θstar (1 + p) θ := one_le_lyapunovV θstar (by linarith) θ
  rcases le_or_gt r 1 with hr1 | hr1
  · have hrp : r ^ p ≤ 1 := Real.rpow_le_one hr0 hr1 hp0.le
    exact (mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (mul_nonneg (add_nonneg hC₆ hC₇) (by positivity)) hV1)
  · have hr_v : r ^ (1 + p) ≤ lyapunovV θstar (1 + p) θ :=
      norm_sub_rpow_le_lyapunovV θstar (by linarith) θ
    have hrp_le := (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith : p ≤ 1 + p)).trans hr_v
    have hr_le : r ≤ lyapunovV θstar (1 + p) θ := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith : (1 : ℝ) ≤ 1 + p)).trans hr_v
    have hr_mul : r ^ p * r = r ^ (1 + p) := by
      nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add (zero_lt_one.trans hr1), add_comm]
    calc (C₆ * r ^ p + C₇) * ((1 + r) + s)
        = C₆ * (1 + s) * r ^ p + C₆ * r ^ (1 + p) + C₇ * r + C₇ * (1 + s) * 1 := by
          rw [← hr_mul]; ring
      _ ≤ C₆ * (1 + s) * lyapunovV θstar (1 + p) θ + C₆ * lyapunovV θstar (1 + p) θ +
            C₇ * lyapunovV θstar (1 + p) θ + C₇ * (1 + s) * lyapunovV θstar (1 + p) θ := by gcongr
      _ = (C₆ + C₇) * (2 + s) * lyapunovV θstar (1 + p) θ := by ring
private lemma sqrt_add_le_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
private lemma sqrt_sum_four_le (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    Real.sqrt (a + b + c + e) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt e := by
  linarith [sqrt_add_le_local (add_nonneg (add_nonneg ha hb) hc) he,
    sqrt_add_le_local (add_nonneg ha hb) hc, sqrt_add_le_local ha hb]
private lemma sqrt_rpow_eq {x p : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ p) = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring
/-- Fixed-minibatch one-step sensitivity bound for any batch `Ω` of size `b ≥ 1`. -/
theorem minibatch_stepKernel_weightedTVDist_le {X : Type*} [PseudoMetricSpace X] {n d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {K₁ K₂ B m K D η σ α p : ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (hstar : HasUniversalStablePoint f θstar) (hD0 : 0 ≤ D) (hD : ∀ x x' : X, dist x x' ≤ D)
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp_half : p < 1 / 2) (hη : 0 < η) (hσ : 0 < σ)
    {X_n Xhat_n : Fin n → X} {i₀ : Fin n} (hadj : ∀ i : Fin n, i ≠ i₀ → X_n i = Xhat_n i)
    {Ω : Finset (Fin n)} (hΩ_card : Ω.card = b) (θ : EuclideanSpace ℝ (Fin d)) :
    weightedTVDist (lyapunovV θstar p)
        (stepKernel (minibatchDrift f X_n Ω η)
          (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ) θ)
        (stepKernel (minibatchDrift f Xhat_n Ω η)
          (measurable_minibatchDrift f hf1.differentiable Xhat_n Ω η) (scaledNoiseLaw d α σ) θ) ≤
      if i₀ ∈ Ω then (gdGammaConst d α p K₁ K₂ m K D η σ θstar / b) * lyapunovV θstar (1 + p) θ
      else 0 := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hΩ_ne : Ω.Nonempty := Finset.card_pos.mp (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb; have : Nonempty X := ⟨X_n i₀⟩
  have hmK : m ≤ K₁ := pseudoLipschitz_m_le_K1 hd hf1 hf2
  have hK₂_pos : 0 < K₂ := hf1.k2_pos; have hK_nn : 0 ≤ K := hf2.k_nonneg
  split_ifs with hi₀
  · set T₁ := minibatchDrift f X_n Ω η; set T₂ := minibatchDrift f Xhat_n Ω η
    have hT₁ : Measurable T₁ := measurable_minibatchDrift f hf1.differentiable X_n Ω η
    have hT₂ : Measurable T₂ := measurable_minibatchDrift f hf1.differentiable Xhat_n Ω η
    set Sθ : ℝ := (1 + ‖θ - θstar‖) + ‖θstar‖; have hSθ_nn : 0 ≤ Sθ := by dsimp [Sθ]; positivity
    have hdiff_T : ‖T₁ θ - T₂ θ‖ ≤ (2 * K₂ * D * η / b) * Sθ := by
      have hsub : T₁ θ - T₂ θ = (η * (b : ℝ)⁻¹) •
          (gradient (fun w ↦ f w (Xhat_n i₀)) θ - gradient (fun w ↦ f w (X_n i₀)) θ) := by
        dsimp only [T₁, T₂]; rw [minibatchDrift_def, minibatchDrift_def, sub_sub_sub_cancel_left,
          ← smul_sub, minibatchGrad_def, minibatchGrad_def, hΩ_card, ← smul_sub, smul_smul,
          ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
        · intro i _ hi; simp [hadj i hi]
        · intro hnot; exact absurd hi₀ hnot
      have hlip := hf1.norm_gradient_sub_le θ θ (Xhat_n i₀) (X_n i₀)
      rw [sub_self, norm_zero, mul_zero, zero_add] at hlip
      have hg_bd := hlip.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hD _ _) hK₂_pos.le)
        (by linarith [norm_nonneg θ] : ‖θ‖ + ‖θ‖ + 1 ≤ 2 * ‖θ‖ + 2) (by positivity) (by positivity))
      have hθ_le : ‖θ‖ ≤ ‖θ - θstar‖ + ‖θstar‖ := by
        simpa only [sub_add_cancel] using norm_add_le (θ - θstar) θstar
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left hg_bd (by positivity)).trans ?_
      rw [show η * (b : ℝ)⁻¹ * (K₂ * D * (2 * ‖θ‖ + 2)) = (2 * K₂ * D * η / b) * (1 + ‖θ‖) by
        field_simp [hb_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_left (by dsimp [Sθ]; linarith) (by positivity)
    set qη : ℝ := 1 - 2 * η * m + η ^ 2 * K₁ ^ 2
    have hqη_nn : 0 ≤ qη := one_sub_two_mul_add_sq_nonneg hmK hf2.m_pos.le
    have hdr : ∀ Y_n : Fin n → X, ‖minibatchDrift f Y_n Ω η θ - θstar‖ ^ (2 * p) ≤
        qη ^ p * ‖θ - θstar‖ ^ (2 * p) + (2 * η * K) ^ p := fun Y_n ↦ by
      simpa only [mul_div_cancel_left₀ p two_ne_zero] using norm_sub_minibatchDrift_rpow_le hΩ_ne
        hmK hf1 hf2 (minibatchGrad_eq_zero_of_universalStablePoint hstar Y_n Ω) hη.le
        (by linarith : 0 < 2 * p) (by linarith) θ
    have hdr₁ := hdr X_n; have hdr₂ := hdr Xhat_n
    set C₁ : ℝ := 2 * K₂ * D * η / (b * σ); have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    set A₀ : ℝ := 2 * C₁ * Sθ * (Real.sqrt 2 + qη ^ (p / 2) * ‖θ - θstar‖ ^ p +
      (2 * η * K) ^ (p / 2))
    set B₀ : ℝ := 2 * C₁ * Sθ * (Real.sqrt 2 * σ ^ p * Real.sqrt (gaussMomentConst d p))
    have hCp_pos := gaussMomentConst_pos hd (by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)] :
      -(d : ℝ) / 2 < p)
    have hm_sq := fun m {φ : ℝ} (hφ : 0 < φ) ↦
      integrable_and_integral_sq_lyapunovV_mvnStep_le hd θstar m hσ hφ hp0.le hp_half.le
    let Fsub : ℝ → ℝ := fun φ ↦ Real.sqrt (2 * (∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
        ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) *
      (klDiv (mvnStep σ (T₁ θ) φ) (mvnStep σ (T₂ θ) φ)).toReal)
    have hpt_integrand : ∀ φ > 0, Fsub φ ≤ A₀ * φ ^ (-(1 / 2 : ℝ)) + B₀ * φ ^ ((p - 1) / 2) :=
      fun φ hφ ↦ by
      have hm₁ := (hm_sq (T₁ θ) hφ).2; have hm₂ := (hm_sq (T₂ θ) hφ).2
      set Mφ : ℝ := 1 + qη ^ p * ‖θ - θstar‖ ^ (2 * p) + (2 * η * K) ^ p +
        2 ^ p * φ ^ p * σ ^ (2 * p) * gaussMomentConst d p
      have hMφ_nn : 0 ≤ Mφ := by dsimp [Mφ]; positivity
      have hkl_le : (klDiv (mvnStep σ (T₁ θ) φ) (mvnStep σ (T₂ θ) φ)).toReal ≤
          (C₁ * Sθ / (2 * Real.sqrt φ)) ^ 2 := by
        rw [toReal_klDiv_mvnStep hσ hφ]
        have h1 : ‖T₁ θ - T₂ θ‖ ≤ C₁ * σ * Sθ := by
          dsimp only [C₁]; field_simp [hb_pos.ne', hσ.ne'] at hdiff_T ⊢; linarith
        refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)
          (by positivity)).trans_eq ?_
        rw [div_pow, mul_pow 2, Real.sq_sqrt hφ.le]; field_simp [hσ.ne', hφ.ne']; ring
      have hprod_le := mul_le_mul (by dsimp only [Mφ]; linarith :
        2 * (∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
          ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) ≤ 4 * Mφ)
        hkl_le ENNReal.toReal_nonneg (by positivity)
      have hsqrt_M : Real.sqrt Mφ ≤ Real.sqrt 2 + qη ^ (p / 2) * ‖θ - θstar‖ ^ p + (2 * η * K) ^
        (p / 2) + Real.sqrt 2 * φ ^ (p / 2) * σ ^ p * Real.sqrt (gaussMomentConst d p) := by
        have h4 := sqrt_sum_four_le 1 (qη ^ p * ‖θ - θstar‖ ^ (2 * p)) ((2 * η * K) ^ p)
          (2 ^ p * φ ^ p * σ ^ (2 * p) * gaussMomentConst d p)
          zero_le_one (by positivity) (by positivity) (by positivity)
        have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two
        have hs2 : Real.sqrt (qη ^ p * ‖θ - θstar‖ ^ (2 * p)) = qη ^ (p / 2) * ‖θ - θstar‖ ^ p := by
          rw [Real.sqrt_mul (Real.rpow_nonneg hqη_nn p), sqrt_rpow_eq hqη_nn,
            sqrt_rpow_eq (norm_nonneg _), mul_div_cancel_left₀ p two_ne_zero]
        have hs4 : Real.sqrt (2 ^ p * φ ^ p * σ ^ (2 * p) * gaussMomentConst d p) ≤
            Real.sqrt 2 * φ ^ (p / 2) * σ ^ p * Real.sqrt (gaussMomentConst d p) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), sqrt_rpow_eq two_pos.le, sqrt_rpow_eq hφ.le,
            sqrt_rpow_eq hσ.le, mul_div_cancel_left₀ p two_ne_zero]
          have : (2 : ℝ) ^ (p / 2) ≤ Real.sqrt 2 :=
            Real.sqrt_eq_rpow 2 ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          gcongr
        change Real.sqrt (1 + _ + _ + _) ≤ _
        rw [Real.sqrt_one, hs2, sqrt_rpow_eq (by positivity : 0 ≤ 2 * η * K)] at h4; linarith
      have hstep1 : Fsub φ ≤ C₁ * Sθ * φ ^ (-(1 / 2 : ℝ)) * Real.sqrt Mφ :=
        (Real.sqrt_le_sqrt hprod_le).trans_eq (by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_four,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
            Real.sqrt_sq (by positivity), ← show (Real.sqrt φ)⁻¹ = φ ^ (-(1 / 2 : ℝ)) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hφ.le]]
          field_simp [(Real.sqrt_pos.mpr hφ).ne'])
      have h2x : C₁ * Sθ * φ ^ (-(1 / 2 : ℝ)) * Real.sqrt Mφ ≤
          2 * C₁ * Sθ * φ ^ (-(1 / 2 : ℝ)) * Real.sqrt Mφ := by
        linarith [show 0 ≤ C₁ * Sθ * φ ^ (-(1 / 2 : ℝ)) * Real.sqrt Mφ by positivity]
      refine (hstep1.trans (h2x.trans (mul_le_mul_of_nonneg_left hsqrt_M (by positivity)))).trans_eq
        ?_
      rw [← show φ ^ (-(1 / 2 : ℝ)) * φ ^ (p / 2) = φ ^ ((p - 1) / 2) by
        rw [← Real.rpow_add hφ]; congr 1; ring]; dsimp only [A₀, B₀]; ring
    have heq_dom : (fun φ ↦ (A₀ * φ ^ (-(1 / 2 : ℝ)) + B₀ * φ ^ ((p - 1) / 2)) *
          stableSubDensity α 1 φ) = fun φ ↦ A₀ * (φ ^ (-(1 / 2 : ℝ)) * stableSubDensity α 1 φ) +
          B₀ * (φ ^ ((p - 1) / 2) * stableSubDensity α 1 φ) := funext fun _ ↦ by ring
    have hi1 := (integrableOn_rpow_neg_stableSubDensity hα0 hα2 one_pos
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul A₀
    have hi2 : IntegrableOn (fun φ ↦ B₀ * (φ ^ ((p - 1) / 2) * stableSubDensity α 1 φ)) (Ioi 0)
        volume := by rw [show (p - 1) / 2 = -((1 - p) / 2) by ring]; exact
          (integrableOn_rpow_neg_stableSubDensity hα0 hα2 one_pos (by linarith)).const_mul B₀
    have hdom_int : IntegrableOn (fun φ ↦ (A₀ * φ ^ (-(1 / 2 : ℝ)) + B₀ * φ ^ ((p - 1) / 2)) *
      stableSubDensity α 1 φ) (Ioi (0 : ℝ)) volume := heq_dom ▸ hi1.add hi2
    have hm_mvn : ∀ m, Measurable (fun φ ↦ ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ m φ)) :=
      fun m ↦ ((measurable_lyapunovV θstar p).pow_const 2).stronglyMeasurable.integral_kernel
        (κ := mvnStepKernel σ m).measurable
    have hm_alt : Measurable (fun φ : ℝ ↦ Real.sqrt (2 *
        (∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₁ θ) φ) +
          ∫ y, lyapunovV θstar p y ^ 2 ∂(mvnStep σ (T₂ θ) φ)) *
        (‖T₁ θ - T₂ θ‖ ^ 2 / (4 * φ * σ ^ 2))) * stableSubDensity α 1 φ) :=
      ((((hm_mvn (T₁ θ)).add (hm_mvn (T₂ θ))).const_mul 2).mul (by fun_prop)).sqrt.mul
        (measurable_stableSubDensity α 1)
    have hRHS_int : IntegrableOn (fun φ ↦ Fsub φ * stableSubDensity α 1 φ) (Ioi 0) volume := by
      refine hdom_int.mono' (hm_alt.aestronglyMeasurable.congr ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
        dsimp only [Fsub]; rw [toReal_klDiv_mvnStep hσ hφ]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
        rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (stableSubDensity_nonneg α 1 φ))]
        exact mul_le_mul_of_nonneg_right (hpt_integrand φ hφ) (stableSubDensity_nonneg α 1 φ)
    have hint_V := fun T (hT : Measurable T) ↦ integrable_lyapunovV_stepKernel_small_p (σ := σ)
      hd T hT θstar hα0 hα2.le hp0.le (by linarith) (by linarith) θ
    have hsub := stepKernel_weightedTVDist_le_subordinator T₁ T₂ hT₁ hT₂
      (measurable_lyapunovV θstar p) (one_le_lyapunovV θstar hp0.le) hα0 hα2 hσ θ (hint_V T₁ hT₁)
      (hint_V T₂ hT₂) (fun _ hφ ↦ (hm_sq (T₁ θ) hφ).1) (fun _ hφ ↦ (hm_sq (T₂ θ) hφ).1) hRHS_int
    have hint_upper : ∫ φ in Ioi (0 : ℝ),
        (A₀ * φ ^ (-(1 / 2 : ℝ)) + B₀ * φ ^ ((p - 1) / 2)) * stableSubDensity α 1 φ =
        (gdGammaC6 α p K₁ K₂ m D η σ / b * ‖θ - θstar‖ ^ p +
          gdGammaC7 d α p K₂ K D η σ / b) * Sθ := by
      rw [heq_dom, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_neg_half_stableSubDensity hα0 hα2,
        integral_sub_half_stableSubDensity hα0 hα2 ⟨hp0, by linarith⟩, gdGammaC6_def, gdGammaC7_def]
      dsimp only [A₀, B₀, C₁, qη]; field_simp [hb_pos.ne', hσ.ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.Gamma_pos_of_pos (by linarith : 0 < (3 - p) / 2)).ne']; ring
    have hC6_nn := div_nonneg (gdGammaC6_nonneg (p := p) hα0 hf2.m_pos.le hmK hK₂_pos.le hD0
      hη.le hσ) hb_pos.le
    have hC7_nn := div_nonneg (gdGammaC7_nonneg d (p := p) hα0 (by linarith) (by linarith)
      hK₂_pos.le hK_nn hD0 hη.le hσ) hb_pos.le
    exact (hsub.trans ((setIntegral_mono_on hRHS_int hdom_int measurableSet_Ioi fun φ hφ ↦
      mul_le_mul_of_nonneg_right (hpt_integrand φ hφ) (stableSubDensity_nonneg α 1 φ)).trans_eq
        hint_upper)).trans ((two_factor_lyapunovV_ratio_le θstar hp0 hC6_nn hC7_nn θ).trans_eq
          (by rw [gdGammaConst_def]; ring))
  · have heq : minibatchDrift f X_n Ω η = minibatchDrift f Xhat_n Ω η := funext fun y ↦ by
      rw [minibatchDrift_def, minibatchDrift_def, minibatchGrad_def, minibatchGrad_def]
      congr 3; exact Finset.sum_congr rfl fun i hi ↦ by rw [hadj i (fun h ↦ hi₀ (h ▸ hi))]
    rw [stepKernel_apply, stepKernel_apply, heq, weightedTVDist_self]
/-- Ratio form of `minibatch_stepKernel_weightedTVDist_le` for any batch of size `b ≥ 1`. -/
theorem minibatch_stepKernel_weightedTVDist_div_le {X : Type*} [PseudoMetricSpace X] {n d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {K₁ K₂ B m K D η σ α p : ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (hstar : HasUniversalStablePoint f θstar) (hD0 : 0 ≤ D) (hD : ∀ x x' : X, dist x x' ≤ D)
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp_lt : p < min (1 / 2) (α - 1)) (hη : 0 < η)
    (hσ : 0 < σ) {X_n Xhat_n : Fin n → X} (hadj : AdjacentDatasets X_n Xhat_n)
    {Ω : Finset (Fin n)} (hΩ_card : Ω.card = b) (θ : EuclideanSpace ℝ (Fin d)) :
    weightedTVDist (lyapunovV θstar p)
        (stepKernel (minibatchDrift f X_n Ω η)
          (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ) θ)
        (stepKernel (minibatchDrift f Xhat_n Ω η)
          (measurable_minibatchDrift f hf1.differentiable Xhat_n Ω η) (scaledNoiseLaw d α σ) θ) /
      lyapunovV θstar (1 + p) θ ≤ gdGammaConst d α p K₁ K₂ m K D η σ θstar / b := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff X_n Xhat_n).mp hadj
  have hp_half : p < 1 / 2 := (lt_min_iff.mp hp_lt).1
  have hp_α : p < α - 1 := (lt_min_iff.mp hp_lt).2; have : Nonempty X := ⟨X_n i₀⟩
  have hmK : m ≤ K₁ := pseudoLipschitz_m_le_K1 hd hf1 hf2
  have hC_nn := gdGammaConst_nonneg (p := p) (K₁ := K₁) θstar (zero_lt_one.trans hα1) (by linarith)
    hf2.m_pos.le hmK hf1.k2_pos.le hf2.k_nonneg hD0 hη.le hσ (by linarith)
  rw [div_le_iff₀ (lyapunovV_pos θstar (1 + p) θ)]
  refine (minibatch_stepKernel_weightedTVDist_le hd hb hf1 hf2 hstar hD0 hD hα1 hα2 hp0 hp_half hη
    hσ hi₀ hΩ_card θ).trans ?_
  split_ifs; exacts [le_rfl,
    mul_nonneg (div_nonneg hC_nn (Nat.cast_nonneg b)) (lyapunovV_nonneg θstar (1 + p) θ)]

/-- **Lemma 7** of `arXiv:2403.02051v1`: one-step $V_p$-norm
sensitivity bound $\|P(\theta, \cdot) - \hat{P}(\theta, \cdot)\|_{V_p} / V_{1 + p}(\theta) \le
C_\gamma / n$ for noisy GD between adjacent datasets. -/
theorem lem_gamma_gd_new {X : Type*} [PseudoMetricSpace X] {n d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {K₁ K₂ B m K D η σ α p : ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} (hf1 : IsPseudoLipschitzGrad f K₁ K₂)
    (hf2 : IsDissipativeLoss f B m K) (hstar : HasUniversalStablePoint f θstar) (hD0 : 0 ≤ D)
    (hD : ∀ x x' : X, dist x x' ≤ D) (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p)
    (hp_lt : p < min (1 / 2) (α - 1)) (hη : 0 < η) (hσ : 0 < σ) {X_n Xhat_n : Fin n → X}
    (hadj : AdjacentDatasets X_n Xhat_n) (θ : EuclideanSpace ℝ (Fin d)) :
    weightedTVDist (lyapunovV θstar p) (gdKernel f hf1.differentiable X_n η σ α θ)
        (gdKernel f hf1.differentiable Xhat_n η σ α θ) /
      lyapunovV θstar (1 + p) θ ≤ gdGammaConst d α p K₁ K₂ m K D η σ θstar / n := by
  have hgd : ∀ Y_n : Fin n → X, gdKernel f hf1.differentiable Y_n η σ α θ = stepKernel
      (minibatchDrift f Y_n .univ η) (measurable_minibatchDrift f hf1.differentiable Y_n .univ η)
      (scaledNoiseLaw d α σ) θ := fun _ ↦ by
    rw [gdKernel_apply, stepKernel_apply, minibatchDrift_univ]
  rw [hgd X_n, hgd Xhat_n]; exact minibatch_stepKernel_weightedTVDist_div_le hd hn hf1 hf2 hstar
    hD0 hD hα1 hα2 hp0 hp_lt hη hσ hadj (by simp) θ
end OneStepSensitivity

/-! ### 4. Minibatch-Mixture One-Step Sensitivity (`lem:tv_sgd`) -/
section MinibatchMixture
/-- Convex-mixture subadditivity of `weightedTVDist` across `finsetAvgKernel`. -/
theorem weightedTVDist_finsetAvgKernel_le {S ι : Type*} [MeasurableSpace S] (s : Finset ι)
    (hs : s.Nonempty) (κ₁ κ₂ : ι → Kernel S S) {W : S → ℝ} (x : S)
    (hW₁ : ∀ i ∈ s, Integrable W (κ₁ i x)) (hW₂ : ∀ i ∈ s, Integrable W (κ₂ i x)) :
    weightedTVDist W (finsetAvgKernel s κ₁ x) (finsetAvgKernel s κ₂ x) ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, weightedTVDist W (κ₁ i x) (κ₂ i x) := by
  refine (weightedTVDist_le_iff ((integrable_finsetAvgKernel_iff s hs κ₁).mpr hW₁)
    ((integrable_finsetAvgKernel_iff s hs κ₂).mpr hW₂) (mul_nonneg (inv_nonneg.mpr
      (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ weightedTVDist_nonneg W _ _))).mpr
    fun h hm hle ↦ ?_
  rw [integral_finsetAvgKernel s κ₁ (fun i hi ↦ (hW₁ i hi).mono' hm.aestronglyMeasurable
      (ae_of_all _ hle)), integral_finsetAvgKernel s κ₂ (fun i hi ↦ (hW₂ i hi).mono'
      hm.aestronglyMeasurable (ae_of_all _ hle)), smul_eq_mul, smul_eq_mul, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i hi ↦ abs_integral_sub_le_weightedTVDist (hW₁ i hi) (hW₂ i hi) hm hle))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
private lemma card_powersetCard_mem_div_eq {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (i₀ : Fin n) :
    (((Finset.powersetCard b (Finset.univ : Finset (Fin n))).filter (fun Ω ↦ i₀ ∈ Ω)).card : ℝ) /
      ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ) = (b : ℝ) / (n : ℝ) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (hb.trans hbn)
  let s := Finset.powersetCard (b' + 1) (Finset.univ : Finset (Fin (n' + 1)))
  have hnot : s.filter (fun Ω ↦ i₀ ∉ Ω) = Finset.powersetCard (b' + 1) (Finset.univ.erase i₀) := by
    ext Ω; simp [s, Finset.mem_powersetCard, Finset.subset_erase, and_comm]
  have hcard : (s.filter (fun Ω ↦ i₀ ∈ Ω)).card = n'.choose b' := by
    have := Finset.card_filter_add_card_filter_not (s := s) (fun Ω ↦ i₀ ∈ Ω)
    have : s.card = n'.choose b' + n'.choose (b' + 1) := by
      simp [s, Finset.card_powersetCard, Nat.choose_succ_succ]
    have : (s.filter (fun Ω ↦ i₀ ∉ Ω)).card = n'.choose (b' + 1) := by
      simp [hnot, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    omega
  have hpos : (0 : ℝ) < ((n' + 1).choose (b' + 1) : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hid : (((n' + 1 : ℕ) : ℝ) * (n'.choose b' : ℝ)) =
      (((n' + 1).choose (b' + 1) : ℕ) : ℝ) * ((b' + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n' b'
  change ((s.filter (fun Ω ↦ i₀ ∈ Ω)).card : ℝ) / (s.card : ℝ) = _
  rw [hcard, show s.card = (n' + 1).choose (b' + 1) by simp [s, Finset.card_powersetCard],
    div_eq_div_iff hpos.ne' (by positivity : (0 : ℝ) < ↑(n' + 1)).ne']; linarith
/-- Minibatch-mixture one-step $V_p$-norm sensitivity bound (Lemma 20). -/
theorem minibatchMixture_weightedTVDist_div_le {X : Type*} [PseudoMetricSpace X] {n d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) (hbn : b ≤ n) {f : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {K₁ K₂ B m K D η σ α p : ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    (hf1 : IsPseudoLipschitzGrad f K₁ K₂) (hf2 : IsDissipativeLoss f B m K)
    (hstar : HasUniversalStablePoint f θstar) (hD0 : 0 ≤ D) (hD : ∀ x x' : X, dist x x' ≤ D)
    (hα1 : 1 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp_lt : p < min (1 / 2) (α - 1)) (hη : 0 < η)
    (hσ : 0 < σ) {X_n Xhat_n : Fin n → X} (hadj : AdjacentDatasets X_n Xhat_n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    weightedTVDist (lyapunovV θstar p)
        (finsetAvgKernel (Finset.powersetCard b (Finset.univ : Finset (Fin n)))
          (fun Ω ↦ stepKernel (minibatchDrift f X_n Ω η)
            (measurable_minibatchDrift f hf1.differentiable X_n Ω η) (scaledNoiseLaw d α σ)) θ)
        (finsetAvgKernel (Finset.powersetCard b (Finset.univ : Finset (Fin n)))
          (fun Ω ↦ stepKernel (minibatchDrift f Xhat_n Ω η)
            (measurable_minibatchDrift f hf1.differentiable Xhat_n Ω η) (scaledNoiseLaw d α σ)) θ) /
      lyapunovV θstar (1 + p) θ ≤ gdGammaConst d α p K₁ K₂ m K D η σ θstar / n := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff X_n Xhat_n).mp hadj
  have hp_half : p < 1 / 2 := (lt_min_iff.mp hp_lt).1
  have hp_α : p < α - 1 := (lt_min_iff.mp hp_lt).2; have hα0 : 0 < α := zero_lt_one.trans hα1
  let s := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hs : s.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hbn)
  have hint_s := fun (Y_n : Fin n → X) Ω (_ : Ω ∈ s) ↦ integrable_lyapunovV_stepKernel_small_p
    (σ := σ) hd (minibatchDrift f Y_n Ω η) (measurable_minibatchDrift f hf1.differentiable Y_n Ω η)
    θstar hα0 hα2.le hp0.le (by linarith) (by linarith) θ
  rw [div_le_iff₀ (lyapunovV_pos θstar (1 + p) θ)]
  refine (weightedTVDist_finsetAvgKernel_le s hs _ _ θ (hint_s X_n) (hint_s Xhat_n)).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Ω hΩ ↦
      minibatch_stepKernel_weightedTVDist_le hd hb hf1 hf2 hstar hD0 hD hα1 hα2 hp0 hp_half hη hσ
        hi₀ (Finset.mem_powersetCard.mp hΩ).2 θ) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, show (s.card : ℝ)⁻¹ *
      (((s.filter (fun Ω ↦ i₀ ∈ Ω)).card : ℝ) *
        (gdGammaConst d α p K₁ K₂ m K D η σ θstar / b * lyapunovV θstar (1 + p) θ)) =
      (((s.filter (fun Ω ↦ i₀ ∈ Ω)).card : ℝ) / s.card) *
        (gdGammaConst d α p K₁ K₂ m K D η σ θstar / b) * lyapunovV θstar (1 + p) θ by ring,
    card_powersetCard_mem_div_eq hb hbn i₀]
  field_simp [show (b : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
end MinibatchMixture
end Papers.arxiv_2403_02051
end
