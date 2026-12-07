module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v2), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18359.ToyModel2Bessel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Toy Model 2: Gaussian Mass Near the Origin and Wasserstein Convergence

Continues `ToyModel2Bessel.lean` with Gaussian small-ball bounds near the origin and
$1$-Wasserstein convergence $\mu^{(k)} \to \mu$ (`06SL.tex`, SI §2.3.3, §2.4.5,
`arXiv:2409.18359v2`, continued in `ToyModel2Convergence.lean`).

## Main declarations

* `Papers.arxiv_2409_18359.toy2GaussianMeasure`,
  `Papers.arxiv_2409_18359.toy2GaussianConvolution`: $\mathcal{N}(0, \sigma^2 I_2)$ and
  $\mu_\sigma$.
* `Papers.arxiv_2409_18359.lem_circle_dense_sharp`, `Papers.arxiv_2409_18359.lem_circle_dense`:
  sharp and literal SI Lemma 2.26 bounds on $\mathrm{Prob}_{\mu_\sigma}[B_\delta(0)]$.
* `Papers.arxiv_2409_18359.ae_mem_sphere_toy2CircleMeasure`,
  `Papers.arxiv_2409_18359.abs_integral_toy2EmpiricalJointLaw_sub_limit_le`,
  `Papers.arxiv_2409_18359.toy2_wasserstein_empirical_limit_le`: $\mathbb{S}^1$ support and
  $W_1(\mu^{(k)}, \mu) \le 1/k$.

## Source correspondence

* SI Lemma 2.26: `toy2GaussianMeasure`, `toy2GaussianConvolution`,
  `lem_circle_dense_sharp`, `lem_circle_dense`.
* SI Proposition 2.8 (`\label{prop:toy2-prob}`, $W_1$ step): `toy2_wasserstein_empirical_limit_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Real Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### 8. SI Lemma 2.26 (`lem:circle-dense`) and Wasserstein Empirical Convergence -/

/-- Two-dimensional isotropic Gaussian measure `\mathcal{N}(0, \sigma^2 I_2)` on `ℝ²`. -/
def toy2GaussianMeasure (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun z ↦ σ • z)

theorem toy2GaussianMeasure_def (σ : ℝ) :
    toy2GaussianMeasure σ = (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun z ↦ σ • z) := rfl

/-- `toy2GaussianMeasure σ` is a probability measure. -/
instance isProbabilityMeasure_toy2GaussianMeasure (σ : ℝ) :
    IsProbabilityMeasure (toy2GaussianMeasure σ) := by rw [toy2GaussianMeasure_def]; infer_instance

/-- Gaussian convolution `\mu_\sigma = \mu * \mathcal{N}(0, \sigma^2 I_2)` on `ℝ²`. -/
def toy2GaussianConvolution (μ : Measure (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (μ.prod (toy2GaussianMeasure σ)).map (fun p ↦ p.1 + p.2)

theorem toy2GaussianConvolution_def (μ : Measure (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    toy2GaussianConvolution μ σ = (μ.prod (toy2GaussianMeasure σ)).map (fun p ↦ p.1 + p.2) := rfl

/-- `toy2GaussianConvolution μ σ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_toy2GaussianConvolution
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] (σ : ℝ) :
    IsProbabilityMeasure (toy2GaussianConvolution μ σ) := by
  rw [toy2GaussianConvolution_def]; infer_instance

private lemma pi_gt_three_local : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
  rw [Real.sin_pi_div_six] at h; linarith

private lemma volume_ball_euclid2 (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin,
    show Real.Gamma ((2 : ℕ) / 2 + 1) = 1 by norm_num [Real.Gamma_two], div_one,
    Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 2),
    mul_comm]

private lemma toy2GaussianMeasure_shifted_ball_eq_lintegral
    (u : EuclideanSpace ℝ (Fin 2)) (δ σ : ℝ) :
    toy2GaussianMeasure σ {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} =
      ∫⁻ z in (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹'
          {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ},
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)) ∂volume := by
  have hmp : MeasurableSet {η : EuclideanSpace ℝ (Fin 2) |
      u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} :=
    measurableSet_ball.preimage (by fun_prop)
  rw [toy2GaussianMeasure, Measure.map_apply (by fun_prop) hmp,
    TauCeti.Probability.stdGaussian_eq_withDensity,
    withDensity_apply _ (hmp.preimage (by fun_prop))]
  exact setLIntegral_congr_fun (hmp.preimage (by fun_prop)) fun z _ ↦ by
    rw [Fintype.card_fin, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

private lemma shifted_ball_preimage_subset (u : EuclideanSpace ℝ (Fin 2)) {δ σ : ℝ} (hσ : σ ≠ 0) :
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹'
        {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} ⊆
      Metric.ball (-(σ⁻¹ • u)) (δ / |σ|) := fun z hz ↦ by
  have hz' : ‖u + σ • z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  simp only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
  rw [show z + σ⁻¹ • u = σ⁻¹ • (u + σ • z) by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hσ, one_smul, add_comm],
    norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
  exact div_lt_div_of_pos_right hz' (abs_pos.mpr hσ)

private lemma toy2GaussianConvolution_ball_le_of_pointwise
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {δ σ B : ℝ} (hB : 0 ≤ B)
    (hpt : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      toy2GaussianMeasure σ {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} ≤
        ENNReal.ofReal B) :
    ((toy2GaussianConvolution μ σ) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal ≤ B := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 + p.2) := measurable_fst.add measurable_snd
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hB)
  rw [toy2GaussianConvolution, Measure.map_apply hm measurableSet_ball,
    Measure.prod_apply (measurableSet_ball.preimage hm)]
  exact (lintegral_mono_ae (hsupp.mono hpt)).trans_eq (by simp)

private theorem toy2GaussianMeasure_shifted_ball_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {δ σ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ : σ ≠ 0) :
    toy2GaussianMeasure σ {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} ≤
      ENNReal.ofReal ((δ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(1 - δ) ^ 2 / (2 * σ ^ 2))) := by
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  set S := (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹'
    {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ}
  have hS_meas : MeasurableSet S :=
    (measurableSet_ball.preimage (by fun_prop)).preimage (by fun_prop)
  have hS_norm : ∀ z ∈ S, (1 - δ) ^ 2 / σ ^ 2 ≤ ‖z‖ ^ 2 := fun z hz ↦ by
    have hz' : ‖u + σ • z‖ < δ := by simpa [S, Metric.mem_ball, dist_zero_right] using hz
    have htri : 1 ≤ ‖u + σ • z‖ + |σ| * ‖z‖ := by
      have := norm_sub_le (u + σ • z) (σ • z)
      rwa [add_sub_cancel_right, hu_norm, norm_smul, Real.norm_eq_abs] at this
    have h2 : (1 - δ) ^ 2 ≤ (|σ| * ‖z‖) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [mul_pow, sq_abs] at h2; rwa [div_le_iff₀ hσ2_pos, mul_comm]
  set c : ℝ := (2 * Real.pi)⁻¹ * Real.exp (-(1 - δ) ^ 2 / (2 * σ ^ 2))
  have hdens : ∀ z ∈ S,
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)) ≤ ENNReal.ofReal c :=
    fun z hz ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [show -(1 - δ) ^ 2 / (2 * σ ^ 2) = -((1 - δ) ^ 2 / σ ^ 2) / 2 by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg (hS_norm z hz)) zero_le_two)) (by positivity))
  rw [toy2GaussianMeasure_shifted_ball_eq_lintegral]
  refine (setLIntegral_mono' hS_meas hdens).trans ((lintegral_mono_set
    (shifted_ball_preimage_subset u hσ)).trans_eq ?_)
  rw [setLIntegral_const, volume_ball_euclid2 _ (div_nonneg hδ₀.le (abs_pos.mpr hσ).le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [c]; have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  rw [div_pow, sq_abs]; field_simp

/-- **SI Lemma 2.26 (`lem:circle-dense`, sharp `(1 - \delta)^2` exponent)**: For any probability
measure `\mu` on `ℝ²` supported on `\mathbb{S}^1`, `\delta \in (0, 1]`, and `\sigma \ne 0`,
`\mathrm{Prob}_{\mu_\sigma}[B_\delta(0)] \le
  \frac{\delta^2}{2 \sigma^2} e^{-(1 - \delta)^2 / (2 \sigma^2)}`. -/
theorem lem_circle_dense_sharp (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {δ σ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ : σ ≠ 0) :
    ((toy2GaussianConvolution μ σ) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal ≤
      (δ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(1 - δ) ^ 2 / (2 * σ ^ 2)) :=
  toy2GaussianConvolution_ball_le_of_pointwise μ hsupp (by positivity) fun _ hu ↦
    toy2GaussianMeasure_shifted_ball_le hu hδ₀ hδ₁ hσ

private lemma integrable_disk_exp {r c d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hd : 0 < d)
    (q : ℝ × ℝ → ℝ) (hq_cont : Continuous q)
    (hq_nn : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < r ^ 2 → 0 ≤ q p) :
    Integrable (({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r ^ 2}).indicator
      fun p ↦ c * Real.exp (-q p / d)) volume := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r ^ 2} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hbox : MeasurableSet (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) :=
    measurableSet_Icc.prod measurableSet_Icc
  refine ((integrable_indicator_iff hbox).mpr
    (integrableOn_const (C := c) (s := Set.Icc (-r) r ×ˢ Set.Icc (-r) r)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).mono'
    ((continuous_const.mul (Real.continuous_exp.comp
      (hq_cont.neg.div_const d))).measurable.indicator hD).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p.1 ^ 2 + p.2 ^ 2 < r ^ 2
  · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (by positivity),
      Set.indicator_of_mem (show p ∈ Set.Icc (-r) r ×ˢ Set.Icc (-r) r from
        ⟨⟨by nlinarith [sq_nonneg p.2, hr], by nlinarith [sq_nonneg p.2, hr]⟩,
         ⟨by nlinarith [sq_nonneg p.1, hr], by nlinarith [sq_nonneg p.1, hr]⟩⟩)]
    exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq_nn p hp)) hd.le))
  · rw [Set.indicator_of_notMem hp, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ hc) p

private lemma min_half_sq_nonneg {x : ℝ} (hx : -1 ≤ x) : 0 ≤ (1 + min x 0 / 2) ^ 2 - 1 / 4 := by
  nlinarith [le_min hx (by norm_num : (-1 : ℝ) ≤ 0), sq_nonneg (1 + min x 0 / 2 - 1 / 2)]

private lemma euclid2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  rw [← toy2Vec_eq_ofLp u, ← toy2Vec_eq_ofLp v, h0, h1]

private def toy2UnitRefl (u z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toy2Vec (-u.ofLp 0 * z.ofLp 0 - u.ofLp 1 * z.ofLp 1)
    (-u.ofLp 1 * z.ofLp 0 + u.ofLp 0 * z.ofLp 1)

private lemma toy2UnitRefl_idem {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1) (z : EuclideanSpace ℝ (Fin 2)) :
    toy2UnitRefl u (toy2UnitRefl u z) = z := by
  apply euclid2_ext <;> simp only [toy2UnitRefl, toy2Vec_ofLp_zero, toy2Vec_ofLp_one]
  · linear_combination (z.ofLp 0) * hu
  · linear_combination (z.ofLp 1) * hu

private def toy2UnitReflEquiv (u : EuclideanSpace ℝ (Fin 2))
    (hu : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := toy2UnitRefl u; invFun := toy2UnitRefl u
  left_inv := toy2UnitRefl_idem hu; right_inv := toy2UnitRefl_idem hu
  map_add' x y := by apply euclid2_ext <;> simp [toy2UnitRefl, PiLp.add_apply] <;> ring
  map_smul' c x := by apply euclid2_ext <;> simp [toy2UnitRefl, PiLp.smul_apply] <;> ring
  norm_map' z := by
    change ‖toy2UnitRefl u z‖ = ‖z‖
    have hsq : ‖toy2UnitRefl u z‖ ^ 2 = ‖z‖ ^ 2 := by
      dsimp only [toy2UnitRefl]; rw [norm_toy2Vec_sq, ← toy2Vec_eq_ofLp z, norm_toy2Vec_sq]
      simp only [toy2Vec_ofLp_zero, toy2Vec_ofLp_one]
      linear_combination (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) * hu
    nlinarith [norm_nonneg (toy2UnitRefl u z), norm_nonneg z]

private lemma toy2GaussianMeasure_shifted_ball_eq_disk_integral
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {δ σ : ℝ} (hδ₀ : 0 < δ) (hσ : σ ≠ 0) :
    toy2GaussianMeasure σ {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} =
      ENNReal.ofReal (∫ p : ℝ × ℝ, ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < δ ^ 2}).indicator
        (fun p ↦ (2 * Real.pi * σ ^ 2)⁻¹ *
          Real.exp (-((1 + p.1) ^ 2 + p.2 ^ 2) / (2 * σ ^ 2))) p) := by
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  set S := (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ • z) ⁻¹'
    {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ}
  have hS_meas : MeasurableSet S :=
    (measurableSet_ball.preimage (by fun_prop)).preimage (by fun_prop)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)
  have hf_int : Integrable (S.indicator f) volume := by
    refine ((integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const
      (C := (2 * Real.pi)⁻¹) (s := Metric.ball (-(σ⁻¹ • u)) (δ / |σ|))
      measure_ball_lt_top.ne)).mono' ((by fun_prop : Continuous f).measurable.indicator
        hS_meas).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (shifted_ball_preimage_subset u hσ hz),
        Real.norm_of_nonneg (by dsimp only [f]; positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two))
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z
  have hcongr : ∀ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (S.indicator f z) =
      S.indicator (fun z ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2))) z :=
    fun z ↦ by by_cases hz : z ∈ S <;> simp [hz, f]
  rw [toy2GaussianMeasure_shifted_ball_eq_lintegral, ← lintegral_indicator hS_meas,
    ← lintegral_congr hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ by dsimp only [f]; positivity) z)]
  congr 1
  have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h := norm_toy2Vec_sq (u.ofLp 0) (u.ofLp 1)
    rw [toy2Vec_eq_ofLp, hu_norm, one_pow] at h; exact h.symm
  let w : EuclideanSpace ℝ (Fin 2) := toy2Vec (-1) 0; let T := toy2UnitReflEquiv u hu_sq
  have hTw : T w = u := by
    apply euclid2_ext
    · change (toy2UnitRefl u w).ofLp 0 = u.ofLp 0
      simp only [toy2UnitRefl, w, toy2Vec_ofLp_zero, toy2Vec_ofLp_one]; ring
    · change (toy2UnitRefl u w).ofLp 1 = u.ofLp 1
      simp only [toy2UnitRefl, w, toy2Vec_ofLp_zero, toy2Vec_ofLp_one]; ring
  rw [← (T.measurePreserving : MeasurePreserving T volume volume).integral_comp'
    (f := T.toMeasurableEquiv) (S.indicator f)]
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ).indicator
    fun v ↦ (2 * Real.pi)⁻¹ * Real.exp (-‖v - w‖ ^ 2 / (2 * σ ^ 2))
  have hT_eq : (fun z ↦ S.indicator f (T.toMeasurableEquiv z)) = fun z ↦ G (w + σ • z) := by
    funext z
    have hmem : T z ∈ S ↔ w + σ • z ∈ Metric.ball 0 δ := by
      rw [show (T z ∈ S ↔ u + σ • T z ∈ Metric.ball 0 δ) from Iff.rfl,
        show u + σ • T z = T (w + σ • z) by rw [T.map_add, T.map_smul, hTw],
        Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, T.norm_map]
    change S.indicator f (T z) = G (w + σ • z)
    by_cases hz : w + σ • z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ
    · rw [Set.indicator_of_mem (hmem.mpr hz)]; dsimp only [G, f]
      rw [Set.indicator_of_mem hz]; congr 2
      rw [T.norm_map z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
    · rw [Set.indicator_of_notMem (fun h ↦ hz (hmem.mp h))]; dsimp only [G]
      rw [Set.indicator_of_notMem hz]
  rw [hT_eq, Measure.integral_comp_smul volume (fun y ↦ G (w + y)) σ, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity : 0 < (σ ^ 2)⁻¹), smul_eq_mul, integral_add_left_eq_self,
    ← integral_const_mul]
  let e₂ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  rw [← ((PiLp.volume_preserving_toLp (Fin 2)).comp
    (volume_preserving_finTwoArrow ℝ).symm).integral_comp' (f := e₂) (fun v ↦ (σ ^ 2)⁻¹ * G v)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hball_iff : toy2Vec p.1 p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ↔
      p.1 ^ 2 + p.2 ^ 2 < δ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right, ← norm_toy2Vec_sq]
    exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 hδ₀.le h⟩
  have he2 : e₂ p = toy2Vec p.1 p.2 := by
    apply euclid2_ext <;> simp [e₂, MeasurableEquiv.finTwoArrow]
  dsimp only; rw [he2]
  by_cases hp : p.1 ^ 2 + p.2 ^ 2 < δ ^ 2
  · rw [Set.indicator_of_mem hp]; dsimp only [G]
    rw [Set.indicator_of_mem (hball_iff.mpr hp), show toy2Vec p.1 p.2 - w =
      toy2Vec (1 + p.1) p.2 by dsimp only [w]; rw [← toy2Vec_sub]; congr 1 <;> ring,
      norm_toy2Vec_sq]; ring_nf
  · rw [Set.indicator_of_notMem hp]; dsimp only [G]
    rw [Set.indicator_of_notMem (fun h ↦ hp (hball_iff.mp h)), mul_zero]

private lemma exp_neg_le_taylor4_inv {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by
    simpa [Finset.sum_range_succ, Nat.factorial, div_eq_mul_inv] using
      Real.sum_le_exp_of_nonneg hx 4)

private def rectHeightQ (k : Fin 20) : ℚ :=
  ![11 / 25, 3 / 5, 18 / 25, 4 / 5, 22 / 25, 23 / 25, 24 / 25, 49 / 50, 1, 1,
    1, 1, 49 / 50, 24 / 25, 23 / 25, 22 / 25, 4 / 5, 18 / 25, 3 / 5, 11 / 25] k

private def rectMinU (k : Fin 20) : ℚ :=
  if k.1 < 9 then 9 / 10 - (k : ℚ) / 10 else if k.1 ≤ 10 then 0 else (k : ℚ) / 10 - 1

private def rectAQ (k : Fin 20) : ℚ := -1 + (k : ℚ) / 10
private def rectCQ (k : Fin 20) : ℚ := (1 + min (rectAQ k) 0 / 2) ^ 2 - 1 / 4
private def taylor4Q (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6

private def rectBandSumQ (j : Fin 24) : ℚ :=
  ∑ k : Fin 20, (1 / 5 : ℚ) * rectHeightQ k *
    (taylor4Q (rectCQ k / (2 * ((9 + (j : ℚ)) / 32) ^ 2)))⁻¹

private lemma rectHeightQ_pos : ∀ k : Fin 20, (0 : ℚ) < rectHeightQ k := by decide +kernel
private lemma rectHeightQ_sq : ∀ k : Fin 20, 1 - (rectMinU k) ^ 2 ≤ (rectHeightQ k) ^ 2 := by
  decide +kernel
private lemma rectBandSumQ_le : ∀ j : Fin 24, rectBandSumQ j ≤ 3 * ((8 + (j : ℚ)) / 32) := by
  decide +kernel

private lemma rectCQ_nonneg (k : Fin 20) : (0 : ℚ) ≤ rectCQ k := by
  have ha : (-1 : ℚ) ≤ rectAQ k := by
    dsimp only [rectAQ]; linarith [show (0 : ℚ) ≤ (k : ℚ) / 10 by positivity]
  dsimp only [rectCQ]
  nlinarith [le_min ha (by norm_num : (-1 : ℚ) ≤ 0), sq_nonneg (1 + min (rectAQ k) 0 / 2 - 1 / 2)]

private lemma integral_unit_disk_strip_le {s : ℝ} (hs_lo : 1 / 4 ≤ s) (hs_hi : s < 1) :
    ∫ p : ℝ × ℝ, ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}).indicator
      (fun p ↦ Real.exp (-((1 + min p.1 0 / 2) ^ 2 - 1 / 4) / (2 * s ^ 2))) p ≤
      Real.pi * s := by
  have hs_pos : 0 < s := by linarith
  have hH_int : Integrable (({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}).indicator
      (fun p ↦ Real.exp (-((1 + min p.1 0 / 2) ^ 2 - 1 / 4) / (2 * s ^ 2)))) volume := by
    simpa only [one_pow, one_mul] using integrable_disk_exp (r := 1) one_pos zero_le_one
      (by positivity) (fun p ↦ (1 + min p.1 0 / 2) ^ 2 - 1 / 4) (by fun_prop)
      fun p hp ↦ min_half_sq_nonneg (by nlinarith [sq_nonneg p.2])
  let j : Fin 24 := ⟨Nat.floor ((s - 1 / 4) * 32), by rw [Nat.floor_lt (by linarith)]; linarith⟩
  have hs_lo' : (8 + (j : ℝ)) / 32 ≤ s := by
    linarith [Nat.floor_le (by linarith : 0 ≤ (s - 1 / 4) * 32)]
  have hs_hi' : s ≤ (9 + (j : ℝ)) / 32 := by linarith [Nat.lt_floor_add_one ((s - 1 / 4) * 32)]
  let C (k : Fin 20) : ℝ := ((taylor4Q (rectCQ k / (2 * ((9 + (j : ℚ)) / 32) ^ 2)))⁻¹ : ℝ)
  let R (k : Fin 20) : Set (ℝ × ℝ) := Set.Ico (rectAQ k : ℝ) ((rectAQ k : ℝ) + 1 / 10) ×ˢ
    Set.Icc (-(rectHeightQ k : ℝ)) (rectHeightQ k : ℝ)
  have hC_nn (k : Fin 20) : 0 ≤ C k := by
    have := rectCQ_nonneg k; dsimp only [C]
    exact_mod_cast inv_nonneg.mpr (by dsimp only [taylor4Q]; positivity)
  have hr_pos (k : Fin 20) : (0 : ℝ) < (rectHeightQ k : ℝ) := by exact_mod_cast rectHeightQ_pos k
  have hR_int (k : Fin 20) : Integrable ((R k).indicator (fun _ ↦ C k)) volume :=
    (integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Icc)).mpr (integrableOn_const
      (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
  have hpt_le : ∀ p : ℝ × ℝ, ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}).indicator
      (fun p ↦ Real.exp (-((1 + min p.1 0 / 2) ^ 2 - 1 / 4) / (2 * s ^ 2))) p ≤
      ∑ k : Fin 20, (R k).indicator (fun _ ↦ C k) p := fun p ↦ by
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1
    · rw [Set.indicator_of_mem hp]
      have hp1 : -1 < p.1 ∧ p.1 < 1 := ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩
      let k : Fin 20 := ⟨Nat.floor ((p.1 + 1) * 10), by
        rw [Nat.floor_lt (by linarith)]; norm_num; linarith⟩
      have hk_lo : (rectAQ k : ℝ) ≤ p.1 := by
        dsimp only [rectAQ]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ (p.1 + 1) * 10)]
      have hk_hi : p.1 < (rectAQ k : ℝ) + 1 / 10 := by
        dsimp only [rectAQ]; push_cast; linarith [Nat.lt_floor_add_one ((p.1 + 1) * 10)]
      have hmin_sq : (rectMinU k : ℝ) ^ 2 ≤ p.1 ^ 2 := by
        dsimp only [rectAQ] at hk_lo hk_hi; push_cast at hk_lo hk_hi; dsimp only [rectMinU]
        split_ifs with h1 h2
        · have : (k : ℝ) ≤ 8 := by exact_mod_cast Nat.le_pred_of_lt h1
          push_cast; nlinarith [sq_nonneg (p.1 + (9 / 10 - (k : ℝ) / 10))]
        · push_cast; simp only [zero_pow two_ne_zero]; exact sq_nonneg _
        · have : (11 : ℝ) ≤ k := by exact_mod_cast Nat.lt_of_not_ge h2
          push_cast; nlinarith [sq_nonneg (p.1 - ((k : ℝ) / 10 - 1))]
      have hp2_mem : p.2 ∈ Set.Icc (-(rectHeightQ k : ℝ)) (rectHeightQ k : ℝ) := by
        have hsq : 1 - (rectMinU k : ℝ) ^ 2 ≤ (rectHeightQ k : ℝ) ^ 2 := by
          exact_mod_cast rectHeightQ_sq k
        exact abs_le.mp (by rw [← abs_of_pos (hr_pos k), ← sq_le_sq]; linarith)
      have hval_le : Real.exp (-((1 + min p.1 0 / 2) ^ 2 - 1 / 4) / (2 * s ^ 2)) ≤ C k := by
        have ha : (-1 : ℚ) ≤ rectAQ k := by
          dsimp only [rectAQ]; linarith [show (0 : ℚ) ≤ (k : ℚ) / 10 by positivity]
        have hbase : (0 : ℝ) ≤ 1 + min (rectAQ k : ℝ) 0 / 2 := by
          exact_mod_cast (by linarith [le_min ha (by norm_num : (-1 : ℚ) ≤ 0)] :
            (0 : ℚ) ≤ 1 + min (rectAQ k) 0 / 2)
        have hsq_le : (rectCQ k : ℝ) ≤ (1 + min p.1 0 / 2) ^ 2 - 1 / 4 := by
          rw [show (rectCQ k : ℝ) = (1 + min (rectAQ k : ℝ) 0 / 2) ^ 2 - 1 / 4 by
            dsimp only [rectCQ]; push_cast; rfl]
          linarith [pow_le_pow_left₀ hbase (show 1 + min (rectAQ k : ℝ) 0 / 2 ≤
            1 + min p.1 0 / 2 by gcongr) 2]
        have hq_nn : (0 : ℝ) ≤ rectCQ k := by exact_mod_cast rectCQ_nonneg k
        have hq_rat : (0 : ℚ) ≤ rectCQ k / (2 * ((9 + (j : ℚ)) / 32) ^ 2) :=
          div_nonneg (rectCQ_nonneg k) (by positivity)
        have harg_le : ((rectCQ k / (2 * ((9 + (j : ℚ)) / 32) ^ 2) : ℚ) : ℝ) ≤
            ((1 + min p.1 0 / 2) ^ 2 - 1 / 4) / (2 * s ^ 2) := by
          push_cast; exact div_le_div₀ (hq_nn.trans hsq_le) hsq_le (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_hi' 2) zero_le_two)
        refine (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg harg_le)).trans
          ((exp_neg_le_taylor4_inv
            (x := ((rectCQ k / (2 * ((9 + (j : ℚ)) / 32) ^ 2) : ℚ) : ℝ))
            (by exact_mod_cast hq_rat)).trans_eq ?_)
        dsimp only [C, taylor4Q]; push_cast; rfl
      have hmem : p ∈ R k := ⟨⟨hk_lo, hk_hi⟩, hp2_mem⟩
      exact hval_le.trans ((le_of_eq (Set.indicator_of_mem hmem _).symm).trans
        (Finset.single_le_sum (fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ hC_nn m) p)
          (Finset.mem_univ k)))
    · rw [Set.indicator_of_notMem hp]
      exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hC_nn k) p
  have hint_sum : ∫ p : ℝ × ℝ, ∑ k : Fin 20, (R k).indicator (fun _ ↦ C k) p =
      ((rectBandSumQ j : ℚ) : ℝ) := by
    rw [integral_finsetSum _ fun k _ ↦ hR_int k]; dsimp only [rectBandSumQ]; push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (measurableSet_Ico.prod measurableSet_Icc), MeasureTheory.integral_const,
      Measure.real, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ico, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith [hr_pos k]), smul_eq_mul]; dsimp only [C]; ring
  exact (integral_mono hH_int (integrable_finsetSum _ fun k _ ↦ hR_int k) hpt_le).trans
    (hint_sum.le.trans ((by exact_mod_cast rectBandSumQ_le j : ((rectBandSumQ j : ℚ) : ℝ) ≤
      ((3 * ((8 + (j : ℚ)) / 32) : ℚ) : ℝ)).trans
      (by push_cast; nlinarith [pi_gt_three_local, hs_lo'])))

private lemma shifted_ball_literal_small_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {δ σ : ℝ}
    (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hσ : σ ≠ 0) (hσ_small : |σ| ≤ (3 / 4) * δ) :
    toy2GaussianMeasure σ {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} ≤
      ENNReal.ofReal ((δ ^ 2 / (2 * |σ|)) * Real.exp (-1 / (8 * σ ^ 2))) := by
  have hσ_abs_pos : 0 < |σ| := abs_pos.mpr hσ; have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [toy2GaussianMeasure_shifted_ball_eq_disk_integral hu hδ₀ hσ]
  refine ENNReal.ofReal_le_ofReal ?_
  let f₁ : ℝ → ℝ := (Set.Ioo (-δ) δ).indicator fun x ↦ Real.exp (-(x + δ) / (2 * σ ^ 2))
  let f₂ : ℝ → ℝ := fun y ↦ Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)
  have hf₁_int : Integrable f₁ volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    ((by fun_prop : Continuous fun x ↦ Real.exp (-(x + δ) /
      (2 * σ ^ 2))).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have hf₂_int : Integrable f₂ volume :=
    integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ ^ 2))
  set C₀ : ℝ := (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-1 / (8 * σ ^ 2))
  have hdisk_int : Integrable (fun p : ℝ × ℝ ↦
      ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < δ ^ 2}).indicator (fun p ↦ (2 * Real.pi * σ ^ 2)⁻¹ *
        Real.exp (-((1 + p.1) ^ 2 + p.2 ^ 2) / (2 * σ ^ 2))) p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_disk_exp hδ₀ (by positivity) (by positivity)
      (fun p ↦ (1 + p.1) ^ 2 + p.2 ^ 2) (by fun_prop) fun p _ ↦ by positivity
  have hint_mono := integral_mono hdisk_int ((hf₁_int.mul_prod hf₂_int).const_mul C₀) fun p ↦ by
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < δ ^ 2
    · have hp1 : p.1 ∈ Set.Ioo (-δ) δ := abs_lt.mp ((sq_lt_sq.mp
        (by nlinarith [sq_nonneg p.2] : p.1 ^ 2 < δ ^ 2)).trans_eq (abs_of_pos hδ₀))
      rw [Set.indicator_of_mem hp]; dsimp only [C₀, f₁, f₂]
      rw [Set.indicator_of_mem hp1, ← Real.exp_add, mul_assoc _ (Real.exp (-1 / (8 * σ ^ 2))),
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hm_nonneg : 0 ≤ (1 - 2 * δ) * (p.1 + δ) :=
        mul_nonneg (by linarith) (by linarith [hp1.1])
      have h12 : (1 / 4 : ℝ) + (p.1 + δ) ≤ (1 + p.1) ^ 2 := by nlinarith [sq_nonneg (p.1 + δ)]
      rw [show -((1 + p.1) ^ 2 + p.2 ^ 2) / (2 * σ ^ 2) =
          -(1 + p.1) ^ 2 / (2 * σ ^ 2) - p.2 ^ 2 / (2 * σ ^ 2) by ring,
        show -1 / (8 * σ ^ 2) + (-(p.1 + δ) / (2 * σ ^ 2) + -(1 / (2 * σ ^ 2)) * p.2 ^ 2) =
          -(1 / 4 + (p.1 + δ)) / (2 * σ ^ 2) - p.2 ^ 2 / (2 * σ ^ 2) by ring]; gcongr
    · rw [Set.indicator_of_notMem hp]; exact mul_nonneg (by positivity) (mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _) (Real.exp_pos _).le)
  rw [integral_const_mul, integral_prod_mul, ← Measure.volume_eq_prod] at hint_mono
  have hf₁_le : ∫ x : ℝ, f₁ x ≤ 2 * σ ^ 2 := by
    dsimp only [f₁]; rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have hderiv : ∀ x ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun t ↦ -(2 * σ ^ 2) * Real.exp (-(t + δ) / (2 * σ ^ 2)))
          (Real.exp (-(x + δ) / (2 * σ ^ 2))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t ↦ -(t + δ) / (2 * σ ^ 2)) (-1 / (2 * σ ^ 2)) x := by
        simpa using (((hasDerivAt_id x).add_const δ).neg.div_const (2 * σ ^ 2))
      have h2 :=
        ((Real.hasDerivAt_exp (-(x + δ) / (2 * σ ^ 2))).comp x h1).const_mul (-(2 * σ ^ 2))
      refine h2.congr_deriv ?_
      have h2σ : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun x ↦
        Real.exp (-(x + δ) / (2 * σ ^ 2))).intervalIntegrable _ _),
      neg_add_cancel, neg_zero, zero_div, Real.exp_zero, mul_one, sub_neg_eq_add]
    linarith [show 0 < 2 * σ ^ 2 * Real.exp (-(δ + δ) / (2 * σ ^ 2)) by positivity]
  have hf₂_eq : ∫ y : ℝ, f₂ y = Real.sqrt (2 * Real.pi) * |σ| := by
    dsimp only [f₂]; rw [integral_gaussian (1 / (2 * σ ^ 2)), one_div, div_inv_eq_mul,
      show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq_eq_abs]
  have hprod_le : C₀ * ((∫ x : ℝ, f₁ x) * (∫ y : ℝ, f₂ y)) ≤
      (Real.sqrt (2 / Real.pi) * |σ|) * Real.exp (-1 / (8 * σ ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hf₁_le hf₂_eq.le
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)) (by positivity)).trans_eq ?_
    have hsqrt_id : Real.sqrt (2 * Real.pi) / Real.pi = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two, div_eq_div_iff Real.pi_pos.ne'
        (Real.sqrt_ne_zero'.mpr Real.pi_pos), mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    dsimp only [C₀]; have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'; rw [← hsqrt_id]; field_simp
  have hcmp : Real.sqrt (2 / Real.pi) * |σ| ≤ δ ^ 2 / (2 * |σ|) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * |σ|)]
    have hcoeff_le : 9 / 8 * Real.sqrt (2 / Real.pi) ≤ 1 := by
      have hsq : (9 / 8 * Real.sqrt (2 / Real.pi)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), one_pow,
          show (9 / 8 : ℝ) ^ 2 * (2 / Real.pi) = 81 / (32 * Real.pi) by ring,
          div_le_one (by positivity)]; linarith [pi_gt_three_local]
      nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
    have hσ2_le : σ ^ 2 ≤ (9 / 16) * δ ^ 2 := by
      rw [← sq_abs σ]; exact (pow_le_pow_left₀ hσ_abs_pos.le hσ_small 2).trans_eq (by ring)
    calc Real.sqrt (2 / Real.pi) * |σ| * (2 * |σ|)
        = (2 * Real.sqrt (2 / Real.pi)) * σ ^ 2 := by rw [← sq_abs σ]; ring
      _ ≤ (2 * Real.sqrt (2 / Real.pi)) * ((9 / 16) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hσ2_le (by positivity)
      _ = (9 / 8 * Real.sqrt (2 / Real.pi)) * δ ^ 2 := by ring
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  exact hint_mono.trans (hprod_le.trans (mul_le_mul_of_nonneg_right hcmp (Real.exp_pos _).le))

private lemma shifted_ball_literal_mid_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {δ σ : ℝ}
    (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hσ : σ ≠ 0) (hσ_tiny : 1 / 4 ≤ |σ|) (hσ_lt : |σ| < 1) :
    toy2GaussianMeasure σ {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} ≤
      ENNReal.ofReal ((δ ^ 2 / (2 * |σ|)) * Real.exp (-1 / (8 * σ ^ 2))) := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [toy2GaussianMeasure_shifted_ball_eq_disk_integral hu hδ₀ hσ]
  refine ENNReal.ofReal_le_ofReal ?_
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
  let H : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < δ ^ 2}).indicator
    fun p ↦ (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-((1 + p.1) ^ 2 + p.2 ^ 2) / (2 * σ ^ 2))
  let G : ℝ × ℝ → ℝ := D.indicator
    fun p ↦ Real.exp (-((1 + min p.1 0 / 2) ^ 2 - 1 / 4) / (2 * σ ^ 2))
  have hH_int : Integrable H (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_disk_exp hδ₀ (by positivity) (by positivity)
      (fun p ↦ (1 + p.1) ^ 2 + p.2 ^ 2) (by fun_prop) fun p _ ↦ by positivity
  have hH_res_eq : (fun p : ℝ × ℝ ↦ H (δ * p.1, δ * p.2)) = D.indicator (fun p ↦
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-((1 + δ * p.1) ^ 2 + (δ * p.2) ^ 2) / (2 * σ ^ 2))) := by
    funext p
    have hiff : (δ * p.1, δ * p.2) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < δ ^ 2} ↔ p ∈ D := by
      simp only [Set.mem_ofPred_eq, mul_pow, ← mul_add, D]
      exact mul_lt_iff_lt_one_right (sq_pos_of_ne_zero hδ₀.ne')
    dsimp only [H]; by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mpr hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mp hp)]
  have hH_res_int : Integrable (fun p : ℝ × ℝ ↦ H (δ * p.1, δ * p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, hH_res_eq]
    exact (integrable_disk_exp (r := 1) (c := (2 * Real.pi * σ ^ 2)⁻¹) (d := 2 * σ ^ 2)
      one_pos (by positivity) (by positivity) (fun p ↦ (1 + δ * p.1) ^ 2 + (δ * p.2) ^ 2)
      (by fun_prop) (fun p _ ↦ by positivity)).congr
      (ae_of_all _ fun p ↦ by simp only [one_pow, D])
  have hG_int : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; simpa only [one_pow, one_mul] using integrable_disk_exp (r := 1)
      one_pos zero_le_one (by positivity) (fun p ↦ (1 + min p.1 0 / 2) ^ 2 - 1 / 4) (by fun_prop)
      fun p hp ↦ min_half_sq_nonneg (by nlinarith [sq_nonneg p.2])
  have hH_rescale : ∫ p : ℝ × ℝ, H p = δ ^ 2 * ∫ p : ℝ × ℝ, H (δ * p.1, δ * p.2) := by
    rw [Measure.volume_eq_prod, integral_prod _ hH_int]
    have hx (f : ℝ → ℝ) : ∫ x : ℝ, f x = δ * ∫ u : ℝ, f (δ * u) := by
      rw [Measure.integral_comp_mul_left f δ, smul_eq_mul, abs_of_pos (inv_pos.mpr hδ₀),
        ← mul_assoc, mul_inv_cancel₀ hδ₀.ne', one_mul]
    rw [hx fun x ↦ ∫ y : ℝ, H (x, y), show (fun u : ℝ ↦ ∫ y : ℝ, H (δ * u, y)) =
        fun u ↦ δ * ∫ v : ℝ, H (δ * u, δ * v) from funext fun u ↦ hx fun y ↦ H (δ * u, y),
      integral_const_mul, ← mul_assoc, ← sq, integral_prod _ hH_res_int]
  have hmono_G : ∫ p : ℝ × ℝ, H (δ * p.1, δ * p.2) ∂(volume.prod volume) ≤
      ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-1 / (8 * σ ^ 2))) * ∫ p : ℝ × ℝ, G p := by
    rw [← integral_const_mul]; refine integral_mono hH_res_int (hG_int.const_mul _) fun p ↦ ?_
    by_cases hp : p ∈ D
    · rw [congr_fun hH_res_eq p, Set.indicator_of_mem hp]; dsimp only [G]
      rw [Set.indicator_of_mem hp, mul_assoc ((2 * Real.pi * σ ^ 2)⁻¹), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hp1_ge : -1 ≤ p.1 := by nlinarith [sq_nonneg p.2, show p.1 ^ 2 + p.2 ^ 2 < 1 from hp]
      have hcmp_sq : (1 + min p.1 0 / 2) ^ 2 ≤ (1 + δ * p.1) ^ 2 := by
        rcases le_or_gt 0 p.1 with hp1_nn | hp1_neg
        · rw [min_eq_right hp1_nn, zero_div, add_zero]
          exact pow_le_pow_left₀ zero_le_one (by nlinarith) 2
        · rw [min_eq_left hp1_neg.le]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
      have hnum : (1 + min p.1 0 / 2) ^ 2 ≤ (1 + δ * p.1) ^ 2 + (δ * p.2) ^ 2 :=
        hcmp_sq.trans (le_add_of_nonneg_right (sq_nonneg _))
      linarith [div_le_div_of_nonneg_right (neg_le_neg hnum) (by positivity : 0 ≤ 2 * σ ^ 2),
        show -1 / (8 * σ ^ 2) + -((1 + min p.1 0 / 2) ^ 2 - 1 / 4) / (2 * σ ^ 2) =
          -((1 + min p.1 0 / 2) ^ 2) / (2 * σ ^ 2) by ring]
    · rw [congr_fun hH_res_eq p, Set.indicator_of_notMem hp]; dsimp only [G]
      rw [Set.indicator_of_notMem hp, mul_zero]
  have hstrip := integral_unit_disk_strip_le hσ_tiny hσ_lt
  rw [sq_abs] at hstrip; rw [Measure.volume_eq_prod]
  refine (le_of_eq_of_le (by simpa only [← Measure.volume_eq_prod] using hH_rescale)
    (mul_le_mul_of_nonneg_left hmono_G (sq_nonneg δ))).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by simpa only [← Measure.volume_eq_prod] using hstrip)
        (by positivity)) (sq_nonneg δ)).trans_eq ?_)
  have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'; rw [← sq_abs σ]; field_simp

private lemma toy2GaussianMeasure_shifted_ball_literal_le
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {δ σ : ℝ} (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hσ : σ ≠ 0) :
    toy2GaussianMeasure σ {η | u + η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ} ≤
      ENNReal.ofReal ((δ ^ 2 / (2 * |σ|)) * Real.exp (-1 / (8 * σ ^ 2))) := by
  have hσ_abs_pos : 0 < |σ| := abs_pos.mpr hσ; have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  by_cases hσ_ge_one : 1 ≤ |σ|
  · refine (toy2GaussianMeasure_shifted_ball_le hu hδ₀ (hδ_half.trans (by norm_num)) hσ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg δ)
        (by positivity) (by nlinarith [sq_abs σ])) (Real.exp_le_exp.mpr
          ((div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ (by norm_num) (by linarith) 2 :
            (1 / 2 : ℝ) ^ 2 ≤ (1 - δ) ^ 2)) (by positivity)).trans_eq (by ring)))
        (Real.exp_pos _).le (by positivity)))
  · push Not at hσ_ge_one
    by_cases hσ_small : |σ| ≤ (3 / 4) * δ
    · exact shifted_ball_literal_small_le hu hδ₀ hδ_half hσ hσ_small
    · push Not at hσ_small
      by_cases hσ_tiny : |σ| < 1 / 4
      · refine (toy2GaussianMeasure_shifted_ball_le hu hδ₀ (hδ_half.trans (by norm_num)) hσ).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have h23 : (2 / 3 : ℝ) ≤ 1 - δ := by linarith
        have h49 : (1 / 4 : ℝ) + 7 / 36 ≤ (1 - δ) ^ 2 := by
          linarith [pow_le_pow_left₀ (by norm_num) h23 2]
        have hexp_split : -(1 - δ) ^ 2 / (2 * σ ^ 2) ≤ -1 / (8 * σ ^ 2) - 7 / 72 * |σ|⁻¹ ^ 2 := by
          rw [inv_pow, sq_abs]
          exact (div_le_div_of_nonneg_right (neg_le_neg h49) (by positivity)).trans_eq (by ring)
        let x : ℝ := 7 / 72 * (|σ|⁻¹) ^ 2; let t : ℝ := |σ|⁻¹ - 4
        have ht_pos : 0 < t := by
          have h4 : 4 < |σ|⁻¹ := by
            rw [lt_inv_comm₀ (by norm_num) hσ_abs_pos]; norm_num; exact hσ_tiny
          dsimp only [t]; linarith
        have hle_inv : |σ|⁻¹ ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
          rw [← sub_nonneg, show 1 + x + x ^ 2 / 2 + x ^ 3 / 6 - |σ|⁻¹ =
            859 / 2187 + (1406 / 729) * t + (6643 / 5832) * t ^ 2 + (4753 / 17496) * t ^ 3 +
              (3871 / 93312) * t ^ 4 + (343 / 93312) * t ^ 5 + (343 / 2239488) * t ^ 6 by
            dsimp only [x, t]; ring]
          positivity
        have hexp_small : |σ|⁻¹ * Real.exp (-x) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (exp_neg_le_taylor4_inv (by dsimp only [x]; positivity))
            (by positivity)).trans ((mul_le_mul_of_nonneg_right hle_inv (by positivity)).trans_eq
              (mul_inv_cancel₀ (by positivity)))
        calc (δ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(1 - δ) ^ 2 / (2 * σ ^ 2))
            ≤ (δ ^ 2 / (2 * σ ^ 2)) * Real.exp (-1 / (8 * σ ^ 2) - x) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_split) (by positivity)
          _ = (δ ^ 2 / (2 * |σ|)) * (|σ|⁻¹ * Real.exp (-x)) * Real.exp (-1 / (8 * σ ^ 2)) := by
              rw [sub_eq_add_neg, Real.exp_add, ← sq_abs σ]; dsimp only [x]; field_simp
          _ ≤ (δ ^ 2 / (2 * |σ|)) * 1 * Real.exp (-1 / (8 * σ ^ 2)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_small (by positivity)) (Real.exp_pos _).le
          _ = (δ ^ 2 / (2 * |σ|)) * Real.exp (-1 / (8 * σ ^ 2)) := by ring
      · exact shifted_ball_literal_mid_le hu hδ₀ hδ_half hσ (not_lt.mp hσ_tiny) hσ_ge_one

/-- **SI Lemma 2.26 (`lem:circle-dense`)**: For any probability measure `\mu` on `ℝ²` supported on
the unit circle `\mathbb{S}^1`, `\delta \in (0, 1/2]`, and `\sigma \ne 0`,
`\mathrm{Prob}_{\mu_\sigma}[B_\delta(0)] \le \frac{\delta^2}{2 |\sigma|} e^{-1 / (8 \sigma^2)}`. -/
theorem lem_circle_dense (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ u ∂μ, u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {δ σ : ℝ} (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hσ : σ ≠ 0) :
    ((toy2GaussianConvolution μ σ) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal ≤
      (δ ^ 2 / (2 * |σ|)) * Real.exp (-1 / (8 * σ ^ 2)) :=
  toy2GaussianConvolution_ball_le_of_pointwise μ hsupp (by positivity) fun _ hu ↦
    toy2GaussianMeasure_shifted_ball_literal_le hu hδ₀ hδ_half hσ

/-- The uniform measure `toy2CircleMeasure = \mathcal{U}(\mathbb{S}^1)` is supported on the unit
circle. -/
theorem ae_mem_sphere_toy2CircleMeasure :
    ∀ᵐ u ∂toy2CircleMeasure, u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [toy2CircleMeasure_def]
  exact (ae_map_iff (continuous_circleOscillatoryS 1).measurable.aemeasurable
    isClosed_sphere.measurableSet).mpr (ae_of_all _ (circleOscillatoryS_mem_sphere 1))

/-- Period-decomposition bound between empirical `S^{(k)}` and circular average integrals
against any continuous weight `W` with `∫ W dμ = 1`. -/
theorem abs_integral_circleOscillatoryS_sub_limit_le {k : ℕ} (hk : 0 < k) {C : ℝ}
    (hC : 0 ≤ C) {F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F p.1 p.2))
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW_cont : Continuous W)
    (hW_nonneg : ∀ u, 0 ≤ W u) (hW_int : ∫ u, W u ∂toy2CircleMeasure = 1)
    (hF_lip : ∀ h₁ h₂ : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      |F u h₁ - F u h₂| ≤ (C * |h₁ - h₂|) * W u) :
    |(∫ h in (0 : ℝ)..1, F (circleOscillatoryS k h) h) -
        (∫ h in (0 : ℝ)..1, ∫ u, F u h ∂toy2CircleMeasure)| ≤ C / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set Ψ : ℝ → ℝ := fun h ↦ ∫ u, F u h ∂toy2CircleMeasure
  have hc_u (h : ℝ) : Continuous (fun u ↦ F u h) :=
    hF_cont.comp (continuous_id.prodMk continuous_const)
  have hΨ_lip (h₁ h₂ : ℝ) : |Ψ h₁ - Ψ h₂| ≤ C * |h₁ - h₂| := by
    have hc1 : IntervalIntegrable (fun t ↦ F (circleOscillatoryS 1 t) h₁) volume 0 1 :=
      (hF_cont.comp ((continuous_circleOscillatoryS 1).prodMk continuous_const)).intervalIntegrable
        0 1
    have hc2 : IntervalIntegrable (fun t ↦ F (circleOscillatoryS 1 t) h₂) volume 0 1 :=
      (hF_cont.comp ((continuous_circleOscillatoryS 1).prodMk continuous_const)).intervalIntegrable
        0 1
    dsimp only [Ψ]; rw [integral_toy2CircleMeasure (hc_u h₁), integral_toy2CircleMeasure (hc_u h₂),
      ← intervalIntegral.integral_sub hc1 hc2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (ae_of_all _ fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact hF_lip h₁ h₂ _ (norm_circleOscillatoryS 1 t))
      (((hW_cont.comp (continuous_circleOscillatoryS 1)).const_mul _).intervalIntegrable 0 1)
    simp only [Function.comp_apply] at hle
    rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      ← integral_toy2CircleMeasure hW_cont, hW_int, mul_one] at hle
  have hΨ_cont : Continuous Ψ := by
    rw [show Ψ = fun h ↦ ∫ t in (0 : ℝ)..1, F (circleOscillatoryS 1 t) h from
      funext fun h ↦ integral_toy2CircleMeasure (hc_u h)]
    have hFu : Continuous (Function.uncurry fun h t ↦ F (circleOscillatoryS 1 t) h) :=
      hF_cont.comp (((continuous_circleOscillatoryS 1).comp continuous_snd).prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFu 0 1
  have hsum_split (g : ℝ → ℝ) (hg : ∀ a b, IntervalIntegrable g volume a b) :
      ∫ h in (0 : ℝ)..1, g h =
        ∑ m ∈ Finset.range k, ∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), g h := by
    simpa [Nat.cast_zero, zero_div, div_self hk_ne] using
      (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun m : ℕ ↦ (m : ℝ) / k) (n := k) fun m _ ↦ hg _ _).symm
  change |(∫ h in (0 : ℝ)..1, F (circleOscillatoryS k h) h) - (∫ h in (0 : ℝ)..1, Ψ h)| ≤ C / k
  have hFk : ∀ a b, IntervalIntegrable (fun h ↦ F (circleOscillatoryS k h) h) volume a b :=
    fun a b ↦ (hF_cont.comp
      ((continuous_circleOscillatoryS k).prodMk continuous_id)).intervalIntegrable a b
  rw [hsum_split (fun h ↦ F (circleOscillatoryS k h) h) hFk,
    hsum_split Ψ (fun a b ↦ hΨ_cont.intervalIntegrable a b), ← Finset.sum_sub_distrib]
  have hperiod : ∀ m ∈ Finset.range k,
      |(∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), F (circleOscillatoryS k h) h) -
          (∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), Ψ h)| ≤ C / (k : ℝ) ^ 2 := fun m _ ↦ by
    set a_m : ℝ := (m : ℝ) / k; set b_m : ℝ := ((m + 1 : ℕ) : ℝ) / k
    set c_m : ℝ := ((m : ℝ) + 2⁻¹) / k
    have hc_m_eq : (∫ h in a_m..b_m, F (circleOscillatoryS k h) c_m) = ∫ h in a_m..b_m, Ψ c_m := by
      rw [integral_circleOscillatoryS_period_eq hk m (hc_u c_m), smul_eq_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [Ψ, a_m, b_m]; push_cast; congr 1; ring
    have hle : a_m ≤ b_m := div_le_div_of_nonneg_right (by push_cast; linarith) hk_pos.le
    have hmid_dist : ∀ h ∈ Set.Ioc a_m b_m, |h - c_m| ≤ 1 / (2 * (k : ℝ)) := fun h hh ↦ by
      dsimp only [a_m, b_m] at hh; push_cast at hh
      have h1 : (m : ℝ) ≤ h * k := (div_le_iff₀ hk_pos).mp hh.1.le
      have h2 : h * k ≤ (m : ℝ) + 1 := (le_div_iff₀ hk_pos).mp hh.2
      rw [show h - c_m = (2 * (h * k - m) - 1) / (2 * (k : ℝ)) by
          dsimp only [c_m]; field_simp; ring,
        abs_div, abs_of_pos (by positivity : 0 < 2 * (k : ℝ)),
        div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (k : ℝ)), abs_le]
      constructor <;> linarith
    have hpart1 : |(∫ h in a_m..b_m, F (circleOscillatoryS k h) h) -
        (∫ h in a_m..b_m, F (circleOscillatoryS k h) c_m)| ≤ C / (2 * (k : ℝ) ^ 2) := by
      have hi1 : IntervalIntegrable (fun h ↦ F (circleOscillatoryS k h) h) volume a_m b_m :=
        hFk a_m b_m
      have hi2 : IntervalIntegrable (fun h ↦ F (circleOscillatoryS k h) c_m) volume a_m b_m :=
        (hF_cont.comp ((continuous_circleOscillatoryS k).prodMk
          continuous_const)).intervalIntegrable a_m b_m
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hle
        (ae_of_all _ fun h hh ↦ by
          rw [Real.norm_eq_abs]; refine (hF_lip h c_m _ (norm_circleOscillatoryS k h)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmid_dist h hh) hC)
              (hW_nonneg _)).trans_eq (by simp only [Function.comp_apply]; ring)))
        (((hW_cont.comp (continuous_circleOscillatoryS k)).const_mul
          (C / (2 * (k : ℝ)))).intervalIntegrable a_m b_m)
      dsimp only [a_m, b_m] at hnorm
      simp only [Function.comp_apply] at hnorm
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
        integral_circleOscillatoryS_period_eq hk m hW_cont, hW_int, smul_eq_mul, mul_one,
        show (C / (2 * (k : ℝ))) * (1 / k) = C / (2 * (k : ℝ) ^ 2) by ring] at hnorm
    have hpart2 : |(∫ h in a_m..b_m, Ψ c_m) - (∫ h in a_m..b_m, Ψ h)| ≤ C / (2 * (k : ℝ) ^ 2) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_const (c := Ψ c_m))
        (hΨ_cont.intervalIntegrable _ _)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hle
        (ae_of_all _ fun h hh ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (hΨ_lip h c_m).trans (by
            simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hmid_dist h hh) hC))
        (intervalIntegrable_const (c := C / (2 * (k : ℝ))))
      rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hnorm
      exact hnorm.trans_eq (by dsimp only [a_m, b_m]; push_cast; field_simp; ring)
    rw [show (∫ h in a_m..b_m, F (circleOscillatoryS k h) h) - (∫ h in a_m..b_m, Ψ h) =
        ((∫ h in a_m..b_m, F (circleOscillatoryS k h) h) -
          (∫ h in a_m..b_m, F (circleOscillatoryS k h) c_m)) +
        ((∫ h in a_m..b_m, Ψ c_m) - (∫ h in a_m..b_m, Ψ h)) by linarith [hc_m_eq]]
    exact (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hperiod).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

private lemma ae_toy2LimitJointLaw_norm_le_one :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × ℝ ∂toy2LimitJointLaw,
      ‖p.1‖ ≤ 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [toy2LimitJointLaw_def]
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_mem_sphere_toy2CircleMeasure.mono
    fun u hu ↦ (by simpa using hu : ‖u‖ = 1).le)).and (Measure.quasiMeasurePreserving_snd.ae
    (by rw [toy2InputMeasure_def]; exact ae_restrict_mem measurableSet_Icc))

/-- Kantorovich–Rubinstein dual expectation bound between `\mu^{(k)}` and `\mu`: for any `k > 0`
and any `L`-Lipschitz function `\varphi : ℝ² \times ℝ \to ℝ`,
`|\int \varphi d\mu^{(k)} - \int \varphi d\mu| \le L / k`. -/
theorem abs_integral_toy2EmpiricalJointLaw_sub_limit_le {k : ℕ} (hk : 0 < k) {L : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hφ : LipschitzWith L φ) :
    |(∫ p, φ p ∂(toy2EmpiricalJointLaw k)) - (∫ p, φ p ∂toy2LimitJointLaw)| ≤ (L : ℝ) / k := by
  have hm_emp : AEMeasurable (fun h ↦ (circleOscillatoryS k h, h)) toy2InputMeasure :=
    ((continuous_circleOscillatoryS k).measurable.prodMk measurable_id).aemeasurable
  have hemp_eq : (∫ p, φ p ∂(toy2EmpiricalJointLaw k)) =
      ∫ h in (0 : ℝ)..1, φ (circleOscillatoryS k h, h) := by
    rw [toy2EmpiricalJointLaw_def, integral_map hm_emp hφ.continuous.aestronglyMeasurable,
      integral_toy2InputMeasure]
  have hlim_eq : (∫ p, φ p ∂toy2LimitJointLaw) =
      ∫ h in (0 : ℝ)..1, ∫ u, φ (u, h) ∂toy2CircleMeasure := by
    have hae_lim := ae_toy2LimitJointLaw_norm_le_one
    rw [toy2LimitJointLaw_def] at hae_lim
    have hint : Integrable φ (toy2CircleMeasure.prod toy2InputMeasure) := by
      refine Integrable.of_bound hφ.continuous.aestronglyMeasurable (|φ (0, 0)| + (L : ℝ) * 2)
        (hae_lim.mono fun p hp ↦ ?_)
      have hdist : dist p (0, 0) ≤ 2 := by
        rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg hp.2.1]
        exact max_le (hp.1.trans (by norm_num)) (hp.2.2.trans (by norm_num))
      have hlip := hφ.dist_le_mul p (0, 0); rw [Real.dist_eq] at hlip
      rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (φ p) (φ (0, 0)),
        mul_le_mul_of_nonneg_left hdist L.coe_nonneg]
    rw [toy2LimitJointLaw_def, MeasureTheory.integral_prod_symm φ hint, integral_toy2InputMeasure]
  rw [hemp_eq, hlim_eq]
  refine abs_integral_circleOscillatoryS_sub_limit_le hk L.coe_nonneg
    (F := fun u h ↦ φ (u, h)) hφ.continuous (W := fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_le_one) (by simp) fun h₁ h₂ u _ ↦ ?_
  rw [mul_one, ← Real.dist_eq]
  refine (hφ.dist_le_mul (u, h₁) (u, h₂)).trans_eq ?_; simp [Prod.dist_eq, Real.dist_eq]

/-- **1-Wasserstein convergence of the Toy Model 2 empirical joint law**
(`W_1(\mu^{(k)}, \mu) \le 1 / k`, analogous to SI Lemma 2.19 `lem:1d-statlim`). -/
theorem toy2_wasserstein_empirical_limit_le {k : ℕ} (hk : 0 < k) :
    TauCeti.wassersteinEDist 1 (toy2EmpiricalJointLaw k) toy2LimitJointLaw ≤
      ENNReal.ofReal (1 / (k : ℝ)) := by
  have hmom_emp : TauCeti.HasFiniteMoment 1 (toy2EmpiricalJointLaw k) := by
    refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : EuclideanSpace ℝ (Fin 2) × ℝ)
      (s := Metric.closedBall 0 1) Metric.isBounded_closedBall ?_
    have hm_emp : AEMeasurable (fun h ↦ (circleOscillatoryS k h, h)) toy2InputMeasure :=
      ((continuous_circleOscillatoryS k).measurable.prodMk measurable_id).aemeasurable
    rw [toy2EmpiricalJointLaw_def, ae_map_iff (p := fun y ↦ y ∈ Metric.closedBall 0 1) hm_emp
      Metric.isClosed_closedBall.measurableSet, toy2InputMeasure_def]
    exact (ae_restrict_mem measurableSet_Icc).mono fun h hh ↦ by
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right,
        norm_circleOscillatoryS, Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
      exact max_le le_rfl hh.2
  have hmom_lim : TauCeti.HasFiniteMoment 1 toy2LimitJointLaw :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : EuclideanSpace ℝ (Fin 2) × ℝ)
      (s := Metric.closedBall 0 1) Metric.isBounded_closedBall
      (ae_toy2LimitJointLaw_norm_le_one.mono fun p hp ↦ by
        rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right,
          Real.dist_eq, sub_zero, abs_of_nonneg hp.2.1]
        exact max_le hp.1 hp.2.2)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_emp hmom_lim]
  refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal
    (by simpa using (le_abs_self _).trans (abs_integral_toy2EmpiricalJointLaw_sub_limit_le hk hφ))

end Papers.arxiv_2409_18359
