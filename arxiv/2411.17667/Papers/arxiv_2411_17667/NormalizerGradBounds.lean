module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.NormalizerDerivatives

/-!
# First-Derivative Bound for the Log-Normalizer `Z(w)` (Lemma 2, Gradient Bound)

Formalizes the 1D Gaussian projection distribution, truncated first-moment tail estimate, and the
first-derivative bound `|∇Z(w) · u| ≤ ρ \tilde{\sigma} (δ / (1 - δ)) (√(2 log(1 / δ)) + 1)` of
**Lemma 2 (`\label{small_derivatives}`, eq. 459)** in `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 452--460, 863--905).

## Main declarations

- `Papers.«arxiv-2411.17667».abs_fderiv_logCouplingNormConst_le`: **Lemma 2** gradient bound.

## Source correspondence

- Section 4.2 & Appendix Section 7.1, Lemma 2 (`\label{small_derivatives}`, eq. 459).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

theorem setIntegral_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (g : α → ℝ)
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ x in s, (Real.toNNReal (f x) : ℝ) • g x ∂μ := by
  have hdens : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ↑(f x).toNNReal :=
    funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
  rw [hdens]
  exact setIntegral_withDensity_eq_setIntegral_smul hf.real_toNNReal g hs

private theorem intervalIntegral_mul_gaussianPDFReal_zero_one (a b : ℝ) :
    ∫ t in a..b, t * gaussianPDFReal 0 1 t =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hd (t : ℝ) :
      HasDerivAt (fun s ↦ -gaussianPDFReal 0 1 s) (t * gaussianPDFReal 0 1 t) t := by
    convert (hasDerivAt_gaussianPDFReal 0 1 t).neg using 1
    simp
  have hcont : Continuous fun t : ℝ ↦ t * gaussianPDFReal 0 1 t :=
    (by fun_prop : Continuous fun t : ℝ ↦
      t * ((√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)))).congr fun t ↦ by
      rw [gaussianPDFReal_zero_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hcont.intervalIntegrable a b)]
  ring

private theorem tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  have hexp : Tendsto (fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (√(2 * π))⁻¹
  exact hexp.congr fun x ↦ (gaussianPDFReal_zero_one x).symm

private theorem integrableOn_mul_gaussianPDFReal_Ioi (z : ℝ) :
    IntegrableOn (fun t ↦ t * gaussianPDFReal 0 1 t) (Set.Ioi z) := by
  have h0 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 0)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)
  have hmeas : AEStronglyMeasurable (fun t ↦ t * gaussianPDFReal 0 1 t) volume :=
    (measurable_id.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  refine (((h0.add h2).const_mul (√(2 * π))⁻¹).mono' hmeas (ae_of_all _ fun t ↦ ?_)).integrableOn
  simp only [gaussianPDFReal_zero_one, rpow_zero, Real.rpow_two, Pi.add_apply, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_exp]
  have h1 : -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2 / 2) := by ring
  rw [h1]
  have habs : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  calc |t| * ((√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)))
      ≤ (1 + t ^ 2) * ((√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_right habs
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))
    _ = (√(2 * π))⁻¹ * (1 * Real.exp (-(t ^ 2 / 2)) + t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
        ring

private theorem integrableOn_neg_mul_gaussianPDFReal_Iic (z : ℝ) :
    IntegrableOn (fun t ↦ (-t) * gaussianPDFReal 0 1 t) (Set.Iic z) := by
  have h0 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 0)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)
  have hmeas : AEStronglyMeasurable (fun t ↦ (-t) * gaussianPDFReal 0 1 t) volume :=
    (measurable_id.neg.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  refine (((h0.add h2).const_mul (√(2 * π))⁻¹).mono' hmeas (ae_of_all _ fun t ↦ ?_)).integrableOn
  simp only [gaussianPDFReal_zero_one, rpow_zero, Real.rpow_two, Pi.add_apply, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_exp]
  have h1 : -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2 / 2) := by ring
  rw [h1]
  have habs : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  calc |t| * ((√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)))
      ≤ (1 + t ^ 2) * ((√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_right habs
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))
    _ = (√(2 * π))⁻¹ * (1 * Real.exp (-(t ^ 2 / 2)) + t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
        ring

/-! ### 2. Lemma 2 (`\label{small_derivatives}`, eq. 452 & lines 863--1006) -/

theorem hasLaw_inner_sub_forwardGaussianMeasure {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (w u : EuclideanSpace ℝ (Fin K × Fin d)) :
    HasLaw (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
        ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫)
      (gaussianReal 0 ⟨dirNoiseVar x ρ u, dirNoiseVar_nonneg x hρ.le u⟩)
      (forwardGaussianMeasure x ρ w) := by
  let A := dataLinearMap (K := K) x
  let P₀ := Measure.pi fun p : Fin N × Fin K ↦
    gaussianReal (A w p) (Real.toNNReal (1 / ρ))
  have hP₀_ind : iIndepFun (fun p (f : Fin N × Fin K → ℝ) ↦ f p) P₀ :=
    iIndepFun_pi fun p ↦ aemeasurable_id
  have hP₀_law (p : Fin N × Fin K) :
      HasLaw (fun f : Fin N × Fin K → ℝ ↦ f p)
        (gaussianReal (A w p) (Real.toNNReal (1 / ρ))) P₀ :=
    ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval
      (fun q : Fin N × Fin K ↦ gaussianReal (A w q) (Real.toNNReal (1 / ρ))) p).map_eq⟩
  let Y : Fin N × Fin K → (Fin N × Fin K → ℝ) → ℝ :=
    fun p f ↦ A u p * (f p - A w p)
  have hY_ind : iIndepFun Y P₀ :=
    hP₀_ind.comp (fun p t ↦ A u p * (t - A w p)) (fun p ↦ by fun_prop)
  have hY_law (p : Fin N × Fin K) :
      HasLaw (Y p) (gaussianReal 0 (Real.toNNReal (A u p ^ 2) * Real.toNNReal (1 / ρ))) P₀ := by
    let φ₁ : ℝ → ℝ := fun t ↦ t + (-A w p)
    let φ₂ : ℝ → ℝ := fun s ↦ A u p * s
    have hcomp_eq : Y p = φ₂ ∘ (φ₁ ∘ fun f : Fin N × Fin K → ℝ ↦ f p) := by
      ext f; simp [Y, φ₁, φ₂, sub_eq_add_neg]
    rw [hcomp_eq]
    refine ⟨(by fun_prop : Measurable φ₂).comp
      ((by fun_prop : Measurable φ₁).comp (measurable_pi_apply p)) |>.aemeasurable, ?_⟩
    rw [← Measure.map_map (by fun_prop : Measurable φ₂)
      ((by fun_prop : Measurable φ₁).comp (measurable_pi_apply p)),
      ← Measure.map_map (by fun_prop : Measurable φ₁) (measurable_pi_apply p),
      (hP₀_law p).map_eq]
    dsimp only [φ₁, φ₂]
    rw [gaussianReal_map_add_const, add_neg_cancel, gaussianReal_map_const_mul, mul_zero]
    congr 2
    apply NNReal.eq
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  have hsum_law (s : Finset (Fin N × Fin K)) :
      HasLaw (fun f ↦ ∑ p ∈ s, Y p f)
        (gaussianReal 0 (∑ p ∈ s, Real.toNNReal (A u p ^ 2) * Real.toNNReal (1 / ρ))) P₀ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨aemeasurable_const, by simp⟩
    | @insert a s ha ih =>
      have hind_as : IndepFun (Y a) (∑ p ∈ s, Y p) P₀ :=
        (hY_ind.indepFun_finsetSum_of_notMem (fun p ↦ by fun_prop) ha).symm
      have hsum_eq : (fun f ↦ ∑ p ∈ insert a s, Y p f) = Y a + ∑ p ∈ s, Y p := by
        ext f; simp [Finset.sum_insert ha]
      have ih' : HasLaw (∑ p ∈ s, Y p)
          (gaussianReal 0 (∑ p ∈ s, Real.toNNReal (A u p ^ 2) * Real.toNNReal (1 / ρ))) P₀ := by
        convert ih using 1; ext f; simp
      have hadd := hind_as.hasLaw_add (hY_law a) ih'
      rw [gaussianReal_conv_gaussianReal, zero_add] at hadd
      rw [hsum_eq, Finset.sum_insert ha]
      exact hadd
  have huniv_var : (∑ p : Fin N × Fin K, Real.toNNReal (A u p ^ 2) * Real.toNNReal (1 / ρ)) =
      ⟨dirNoiseVar x ρ u, dirNoiseVar_nonneg x hρ.le u⟩ := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
      Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / ρ)]
    rw [← Finset.sum_mul]
    change _ = dirNoiseVar x ρ u
    rw [dirNoiseVar_eq_norm_sq_div, EuclideanSpace.real_norm_sq_eq]
    dsimp only [A]
    ring
  have hmap : HasLaw (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦ ⟪A u, ξ - A w⟫)
      (gaussianReal 0 ⟨dirNoiseVar x ρ u, dirNoiseVar_nonneg x hρ.le u⟩)
      (P₀.map (WithLp.toLp 2)) := by
    have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦ ⟪A u, ξ - A w⟫) :=
      ((innerSL ℝ (A u)).continuous.comp (continuous_id.sub continuous_const)).measurable
    have hcomp : ((fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦ ⟪A u, ξ - A w⟫) ∘
        WithLp.toLp 2) = fun f ↦ ∑ p : Fin N × Fin K, Y p f := by
      ext f
      simp only [Function.comp_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, Y]
      exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm (WithLp.measurable_toLp 2 _), hcomp, ← huniv_var]
    exact (hsum_law Finset.univ).map_eq
  exact hmap

theorem abs_setIntegral_stdGaussian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT_law : HasLaw T (gaussianReal 0 1) P)
    {B : Set Ω} (hB_meas : MeasurableSet B) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hB_ge : 1 - δ ≤ P.real B) :
    |∫ ξ in B, T ξ ∂P| ≤ gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) := by
  have hδ1 : δ < 1 := by linarith
  have hT_int : Integrable T P :=
    (integrable_map_measure aestronglyMeasurable_id hT_law.aemeasurable).mp
      (by rw [hT_law.map_eq]; exact (memLp_id_gaussianReal 1).integrable le_rfl)
  have hT_mean : ∫ ξ, T ξ ∂P = 0 := by
    rw [hT_law.integral_eq]
    exact integral_id_gaussianReal
  have : NullSingletonClass (gaussianReal 0 1) :=
    ⟨fun x ↦ gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)⟩
  set zδ : ℝ := stdGaussianUpperQuantile δ
  have hzδ_nn : 0 ≤ zδ := stdGaussianUpperQuantile_nonneg hδ0 hδ
  let U_pos : Set Ω := {ξ | zδ ≤ T ξ}
  let U_neg : Set Ω := {ξ | T ξ ≤ -zδ}
  have hUpos_meas : MeasurableSet U_pos := measurableSet_Ici.preimage hT_meas
  have hUneg_meas : MeasurableSet U_neg := measurableSet_Iic.preimage hT_meas
  have hUpos_prob : P.real U_pos = δ := by
    have hpre : U_pos = T ⁻¹' Set.Ici zδ := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hT_meas measurableSet_Ici, hT_law.map_eq,
      ← measureReal_def, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
      measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
      cdf_stdGaussianUpperQuantile hδ0 hδ1]
    ring
  have hUneg_prob : P.real U_neg = δ := by
    have hpre : U_neg = T ⁻¹' Set.Iic (-zδ) := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hT_meas measurableSet_Iic, hT_law.map_eq,
      ← measureReal_def]
    change (gaussianReal 0 1).real (Set.Iic (-zδ)) = δ
    rw [← cdf_eq_real, cdf_gaussianReal_zero_one_neg,
      one_sub_cdf_stdGaussianUpperQuantile hδ0 hδ1]
  have hUpos_int : ∫ ξ in U_pos, T ξ ∂P = gaussianPDFReal 0 1 zδ := by
    have hpre : U_pos = T ⁻¹' Set.Ici zδ := rfl
    rw [hpre]
    change ∫ ξ in T ⁻¹' Set.Ici zδ, id (T ξ) ∂P = gaussianPDFReal 0 1 zδ
    rw [← setIntegral_map measurableSet_Ici measurable_id.aestronglyMeasurable
        hT_law.aemeasurable, hT_law.map_eq,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      setIntegral_withDensity_ofReal
        (measurable_gaussianPDFReal 0 1) _ measurableSet_Ici]
    have hlim1 : Tendsto (fun b ↦ ∫ t in zδ..b, t * gaussianPDFReal 0 1 t) atTop
        (𝓝 (∫ t in Set.Ioi zδ, t * gaussianPDFReal 0 1 t)) :=
      intervalIntegral_tendsto_integral_Ioi zδ
        (integrableOn_mul_gaussianPDFReal_Ioi zδ) tendsto_id
    have hlim2 : Tendsto (fun b ↦ gaussianPDFReal 0 1 zδ - gaussianPDFReal 0 1 b) atTop
        (𝓝 (gaussianPDFReal 0 1 zδ)) := by
      simpa using tendsto_const_nhds.sub tendsto_gaussianPDFReal_zero_one_atTop
    have hlim1' : Tendsto (fun b ↦ gaussianPDFReal 0 1 zδ - gaussianPDFReal 0 1 b) atTop
        (𝓝 (∫ t in Set.Ioi zδ, t * gaussianPDFReal 0 1 t)) :=
      hlim1.congr fun b ↦ intervalIntegral_mul_gaussianPDFReal_zero_one zδ b
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul, mul_comm] using
      tendsto_nhds_unique hlim1' hlim2
  have hUneg_int : ∫ ξ in U_neg, -T ξ ∂P = gaussianPDFReal 0 1 zδ := by
    have hpre : U_neg = T ⁻¹' Set.Iic (-zδ) := rfl
    rw [hpre]
    change ∫ ξ in T ⁻¹' Set.Iic (-zδ), (-id) (T ξ) ∂P = gaussianPDFReal 0 1 zδ
    rw [← setIntegral_map measurableSet_Iic measurable_id.neg.aestronglyMeasurable
        hT_law.aemeasurable, hT_law.map_eq,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      setIntegral_withDensity_ofReal (measurable_gaussianPDFReal 0 1) _ measurableSet_Iic]
    have hlim1 : Tendsto (fun a ↦ ∫ t in a..(-zδ), (-t) * gaussianPDFReal 0 1 t) atBot
        (𝓝 (∫ t in Set.Iic (-zδ), (-t) * gaussianPDFReal 0 1 t)) :=
      intervalIntegral_tendsto_integral_Iic (-zδ)
        (integrableOn_neg_mul_gaussianPDFReal_Iic (-zδ)) tendsto_id
    have heval (a : ℝ) : ∫ t in a..(-zδ), (-t) * gaussianPDFReal 0 1 t =
        gaussianPDFReal 0 1 zδ - gaussianPDFReal 0 1 a := by
      simp_rw [neg_mul, intervalIntegral.integral_neg,
        intervalIntegral_mul_gaussianPDFReal_zero_one,
        gaussianPDFReal_zero_neg 1 zδ]
      ring
    have hlim_neg : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
      have h := tendsto_gaussianPDFReal_zero_one_atTop.comp tendsto_neg_atBot_atTop
      exact h.congr fun t ↦ gaussianPDFReal_zero_neg 1 t
    have hlim2 : Tendsto (fun a ↦ gaussianPDFReal 0 1 zδ - gaussianPDFReal 0 1 a) atBot
        (𝓝 (gaussianPDFReal 0 1 zδ)) := by
      simpa using tendsto_const_nhds.sub hlim_neg
    simpa [Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul, mul_comm] using
      tendsto_nhds_unique (hlim1.congr heval) hlim2
  have hBc_le : P.real Bᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hB_meas]
    linarith
  let oneF : Ω → ℝ := fun _ ↦ 1
  have hone : Integrable oneF P := integrable_const (1 : ℝ)
  have hub_pos : ∫ ξ in Bᶜ, T ξ ∂P ≤ gaussianPDFReal 0 1 zδ := by
    have hpt : ∀ ξ, (T ξ - zδ) * (Bᶜ.indicator oneF ξ - U_pos.indicator oneF ξ) ≤ 0 := by
      intro ξ
      by_cases h1 : zδ ≤ T ξ
      · have hU : U_pos.indicator oneF ξ = 1 := Set.indicator_of_mem h1 oneF
        have hB : Bᶜ.indicator oneF ξ ≤ 1 :=
          Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ξ
        rw [hU]; nlinarith
      · push Not at h1
        have hU : U_pos.indicator oneF ξ = 0 := Set.indicator_of_notMem (not_le.mpr h1) oneF
        have hB : 0 ≤ Bᶜ.indicator oneF ξ := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
        rw [hU]; nlinarith
    have hle0 : ∫ ξ, (T ξ - zδ) * (Bᶜ.indicator oneF ξ - U_pos.indicator oneF ξ) ∂P ≤ 0 :=
      integral_nonpos_of_ae (ae_of_all _ hpt)
    have hi1 : ∫ ξ, (Bᶜ.indicator T ξ - U_pos.indicator T ξ) ∂P =
        (∫ ξ in Bᶜ, T ξ ∂P) - ∫ ξ in U_pos, T ξ ∂P := by
      rw [integral_sub (hT_int.indicator hB_meas.compl) (hT_int.indicator hUpos_meas),
        integral_indicator hB_meas.compl, integral_indicator hUpos_meas]
    have hi2 : ∫ ξ, (Bᶜ.indicator oneF ξ - U_pos.indicator oneF ξ) ∂P =
        P.real Bᶜ - P.real U_pos := by
      rw [integral_sub (hone.indicator hB_meas.compl) (hone.indicator hUpos_meas),
        integral_indicator hB_meas.compl, integral_indicator hUpos_meas]
      simp [oneF, Measure.real]
    have hint1 : Integrable (fun ξ ↦ Bᶜ.indicator T ξ - U_pos.indicator T ξ) P :=
      (hT_int.indicator hB_meas.compl).sub (hT_int.indicator hUpos_meas)
    have hint2 : Integrable (fun ξ ↦ zδ • (Bᶜ.indicator oneF ξ - U_pos.indicator oneF ξ)) P :=
      Integrable.smul zδ ((hone.indicator hB_meas.compl).sub (hone.indicator hUpos_meas))
    have heq : (fun ξ ↦ (T ξ - zδ) * (Bᶜ.indicator oneF ξ - U_pos.indicator oneF ξ)) =
        fun ξ ↦ (Bᶜ.indicator T ξ - U_pos.indicator T ξ) -
          zδ • (Bᶜ.indicator oneF ξ - U_pos.indicator oneF ξ) := by
      ext ξ; by_cases hB : ξ ∈ Bᶜ <;> by_cases hU : ξ ∈ U_pos <;> simp [oneF, hB, hU]; ring
    rw [heq, integral_sub hint1 hint2, integral_smul, hi1, hi2,
      smul_eq_mul, hUpos_int, hUpos_prob] at hle0
    nlinarith
  have hub_neg : -∫ ξ in Bᶜ, T ξ ∂P ≤ gaussianPDFReal 0 1 zδ := by
    have hpt : ∀ ξ, (-T ξ - zδ) * (Bᶜ.indicator oneF ξ - U_neg.indicator oneF ξ) ≤ 0 := by
      intro ξ
      by_cases h1 : T ξ ≤ -zδ
      · have hU : U_neg.indicator oneF ξ = 1 := Set.indicator_of_mem h1 oneF
        have hB : Bᶜ.indicator oneF ξ ≤ 1 :=
          Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ξ
        rw [hU]; nlinarith
      · push Not at h1
        have hU : U_neg.indicator oneF ξ = 0 := Set.indicator_of_notMem (not_le.mpr h1) oneF
        have hB : 0 ≤ Bᶜ.indicator oneF ξ := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
        rw [hU]; nlinarith
    have hle0 : ∫ ξ, (-T ξ - zδ) * (Bᶜ.indicator oneF ξ - U_neg.indicator oneF ξ) ∂P ≤ 0 :=
      integral_nonpos_of_ae (ae_of_all _ hpt)
    have hi1 : ∫ ξ, (Bᶜ.indicator (-T) ξ - U_neg.indicator (-T) ξ) ∂P =
        (∫ ξ in Bᶜ, -T ξ ∂P) - ∫ ξ in U_neg, -T ξ ∂P := by
      rw [integral_sub (hT_int.neg.indicator hB_meas.compl) (hT_int.neg.indicator hUneg_meas),
        integral_indicator hB_meas.compl, integral_indicator hUneg_meas]
      rfl
    have hi2 : ∫ ξ, (Bᶜ.indicator oneF ξ - U_neg.indicator oneF ξ) ∂P =
        P.real Bᶜ - P.real U_neg := by
      rw [integral_sub (hone.indicator hB_meas.compl) (hone.indicator hUneg_meas),
        integral_indicator hB_meas.compl, integral_indicator hUneg_meas]
      simp [oneF, Measure.real]
    have hint1 : Integrable (fun ξ ↦ Bᶜ.indicator (-T) ξ - U_neg.indicator (-T) ξ) P :=
      (hT_int.neg.indicator hB_meas.compl).sub (hT_int.neg.indicator hUneg_meas)
    have hint2 : Integrable (fun ξ ↦ zδ • (Bᶜ.indicator oneF ξ - U_neg.indicator oneF ξ)) P :=
      Integrable.smul zδ ((hone.indicator hB_meas.compl).sub (hone.indicator hUneg_meas))
    have heq : (fun ξ ↦ (-T ξ - zδ) * (Bᶜ.indicator oneF ξ - U_neg.indicator oneF ξ)) =
        fun ξ ↦ (Bᶜ.indicator (-T) ξ - U_neg.indicator (-T) ξ) -
          zδ • (Bᶜ.indicator oneF ξ - U_neg.indicator oneF ξ) := by
      ext ξ; by_cases hB : ξ ∈ Bᶜ <;> by_cases hU : ξ ∈ U_neg <;> simp [oneF, hB, hU]; ring
    rw [heq, integral_sub hint1 hint2, integral_smul, hi1, hi2,
      smul_eq_mul, hUneg_int, hUneg_prob, integral_neg] at hle0
    nlinarith
  have hB_eq_neg_Bc : ∫ ξ in B, T ξ ∂P = -∫ ξ in Bᶜ, T ξ ∂P := by
    have hsum := integral_add_compl hB_meas hT_int
    linarith
  rw [hB_eq_neg_Bc, abs_neg, abs_le]
  exact ⟨by linarith, hub_pos⟩

/-- **Lemma 2(a) (`\label{small_derivatives}`, eq. 459)**:
`|u · ∇Z(w)| ≤ ρ * \tilde{σ} * (δ / (1 - δ)) * (√(2 log(1/δ)) + 1)`. -/
theorem abs_fderiv_logCouplingNormConst_le {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ : δ ≤ 0.158)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d)
    (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    |fderiv ℝ (logCouplingNormConst x ρ δ) w u| ≤
      ρ * √(dirNoiseVar x ρ u) * (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1) := by
  have hδ1 : δ < 1 := by linarith
  have hpB_ge : 1 - δ ≤ couplingNormConst x ρ δ w :=
    one_sub_le_couplingNormConst hN hK h₁ hx hρ hδ0 hδ1.le hw
  have hpB_pos : 0 < couplingNormConst x ρ δ w := by linarith
  set σ₂ : ℝ := dirNoiseVar x ρ u
  have hσ₂_nn : 0 ≤ σ₂ := dirNoiseVar_nonneg x hρ.le u
  rcases hσ₂_nn.eq_or_lt with hσ₂0 | hσ₂_pos
  · have hAu0 : dataLinearMap x u = 0 := by
      have : ‖dataLinearMap x u‖ ^ 2 / ρ = 0 := by
        rw [← dirNoiseVar_eq_norm_sq_div]
        change σ₂ = 0; exact hσ₂0.symm
      have : ‖dataLinearMap x u‖ ^ 2 = 0 := (div_eq_zero_iff.mp this).resolve_right hρ.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    rw [fderiv_logCouplingNormConst_apply hN hK h₁ x hρ hδ0 hδ1.le w u, hAu0]
    simp [σ₂, hσ₂0.symm]
  · set sigmaT : ℝ := √σ₂
    have hsigmaT_pos : 0 < sigmaT := Real.sqrt_pos.mpr hσ₂_pos
    let P_w := forwardGaussianMeasure x ρ w
    let T : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun ξ ↦ ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫ / sigmaT
    have hT_meas : Measurable T :=
      (((innerSL ℝ (dataLinearMap x u)).continuous.comp
        (continuous_id.sub continuous_const)).div_const sigmaT).measurable
    have hT_law : HasLaw T (gaussianReal 0 1) P_w := by
      have hmul := HasLaw.comp ⟨by fun_prop, gaussianReal_map_const_mul sigmaT⁻¹⟩
        (hasLaw_inner_sub_forwardGaussianMeasure x hρ w u)
      have hv1 : NNReal.mk (sigmaT⁻¹ ^ 2) (sq_nonneg _) *
          ⟨dirNoiseVar x ρ u, dirNoiseVar_nonneg x hρ.le u⟩ = 1 := by
        apply NNReal.eq
        change sigmaT⁻¹ ^ 2 * σ₂ = 1
        rw [inv_pow, Real.sq_sqrt hσ₂_nn, inv_mul_cancel₀ hσ₂_pos.ne']
      rw [mul_zero, hv1] at hmul
      simpa only [T, div_eq_inv_mul, Function.comp_def] using hmul
    let B := constraintSetB (K := K) x ρ δ
    have hB_meas : MeasurableSet B := measurableSet_constraintSetB (K := K) x ρ δ
    have hB_ge' : 1 - δ ≤ P_w.real B := by
      rwa [← couplingNormConst_eq_measureReal x hρ δ w]
    have habs_T_B : |∫ ξ in B, T ξ ∂P_w| ≤
        gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) :=
      abs_setIntegral_stdGaussian_le hT_meas hT_law hB_meas hδ0 (hδ.trans (by norm_num)) hB_ge'
    have hnum_eq : (∫ ξ in B, ρ * ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫ *
        forwardGaussianDensity x ρ w ξ) = (ρ * sigmaT) * ∫ ξ in B, T ξ ∂P_w := by
      dsimp only [P_w]
      rw [forwardGaussianMeasure_eq_withDensity x hρ w,
        setIntegral_withDensity_ofReal
          (continuous_forwardGaussianDensity_right x hρ w).measurable _ hB_meas,
        ← integral_const_mul]
      refine setIntegral_congr_fun hB_meas fun ξ _ ↦ ?_
      simp only [Real.coe_toNNReal _ (forwardGaussianDensity_nonneg x ρ w ξ), smul_eq_mul, T]
      field_simp [hsigmaT_pos.ne']
    rw [fderiv_logCouplingNormConst_apply hN hK h₁ x hρ hδ0 hδ1.le w u, hnum_eq, abs_div, abs_mul,
      abs_mul, abs_of_pos hρ, abs_of_pos hsigmaT_pos, abs_of_pos hpB_pos]
    set zδ : ℝ := stdGaussianUpperQuantile δ
    have hnum_nn : 0 ≤ ρ * sigmaT * gaussianPDFReal 0 1 zδ :=
      mul_nonneg (mul_nonneg hρ.le hsigmaT_pos.le) (gaussianPDFReal_nonneg 0 1 zδ)
    calc (ρ * sigmaT * |∫ ξ in B, T ξ ∂P_w|) / couplingNormConst x ρ δ w
        ≤ (ρ * sigmaT * gaussianPDFReal 0 1 zδ) / (1 - δ) := by gcongr
      _ ≤ (ρ * sigmaT * (δ * (√(2 * Real.log (1 / δ)) + 1))) / (1 - δ) := by
          gcongr
          exact gaussianPDFReal_stdGaussianUpperQuantile_le hδ0 hδ
      _ = ρ * sigmaT * (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1) := by ring


end Papers.arxiv_2411_17667

end
