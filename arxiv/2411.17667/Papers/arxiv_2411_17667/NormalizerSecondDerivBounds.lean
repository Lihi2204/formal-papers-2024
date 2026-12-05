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

public import Papers.arxiv_2411_17667.NormalizerGradBounds

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Covariance

/-!
# Second-Derivative Bounds for the Log-Normalizer `Z(w)` (Lemma 2, Hessian Bounds)

Formalizes the Hessian lower and upper bounds of **Lemma 2 (`\label{small_derivatives}`,
Section 4.2 eq. 464 & Appendix Section 7.1 lines 915--1006)** in `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`):

- `Papers.«arxiv-2411.17667».fderiv_fderiv_logCouplingNormConst_nonpos`: negative semidefiniteness
  `u^T (∇² Z(w)) u ≤ 0` via the conditional Brascamp–Lieb bound (`line 926`).
- `Papers.«arxiv-2411.17667».fderiv_fderiv_logCouplingNormConst_ge_revHStar`,
  `Papers.«arxiv-2411.17667».fderiv_fderiv_logCouplingNormConst_ge`, and
  `Papers.«arxiv-2411.17667».abs_fderiv_fderiv_logCouplingNormConst_le`: refined quantile lower
  bound for `0 < δ ≤ 1 / 2` (`eq. 1005` / `eq. 1071`) and logarithmic Hessian bound (`eq. 464`).

## Source correspondence

- Section 4.2 & Appendix Section 7.1, Lemma 2 (`\label{small_derivatives}`, eq. 464 &
  lines 915--1006).

## Formalization notes

None for these Hessian bounds.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

private lemma stdGaussian_symm_Icc_prob_and_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT_law : HasLaw T (gaussianReal 0 1) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let z₂ := stdGaussianUpperQuantile (δ / 2)
    P.real (T ⁻¹' Set.Icc (-z₂) z₂) = 1 - δ ∧
      ∫ ξ in T ⁻¹' Set.Icc (-z₂) z₂, T ξ ^ 2 ∂P =
        1 - 2 * z₂ * gaussianPDFReal 0 1 z₂ - δ := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    ⟨fun x ↦ gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)⟩
  set z₂ : ℝ := stdGaussianUpperQuantile (δ / 2)
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_le : δ / 2 ≤ 1 / 2 := by linarith
  have hδ2_lt : δ / 2 < 1 := by linarith
  have hz₂_nn : 0 ≤ z₂ := stdGaussianUpperQuantile_nonneg hδ2_pos hδ2_le
  refine ⟨?_, ?_⟩
  · rw [measureReal_def, ← Measure.map_apply hT_meas measurableSet_Icc, hT_law.map_eq,
      ← measureReal_def, measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
        Set.Ioo_subset_Icc_self Subset.rfl]
    simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one, cdf_gaussianReal_zero_one_neg]
    dsimp only [z₂]
    rw [cdf_stdGaussianUpperQuantile hδ2_pos hδ2_lt]
    ring
  · change ∫ ξ in T ⁻¹' Set.Icc (-z₂) z₂, (id (T ξ)) ^ 2 ∂P =
      1 - 2 * z₂ * gaussianPDFReal 0 1 z₂ - δ
    rw [← setIntegral_map measurableSet_Icc
        (measurable_id.pow_const 2).aestronglyMeasurable hT_law.aemeasurable, hT_law.map_eq,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      setIntegral_withDensity_ofReal (measurable_gaussianPDFReal 0 1) _ measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcongr : ∫ t in (-z₂)..z₂,
        (Real.toNNReal (gaussianPDFReal 0 1 t) : ℝ) • ((id t) ^ 2) =
        ∫ t in (-z₂)..z₂, t ^ 2 * gaussianPDFReal 0 1 t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        simp [Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 t), smul_eq_mul, mul_comm]
    rw [hcongr, intervalIntegral_sq_mul_gaussianPDFReal_zero_one z₂,
      one_sub_cdf_stdGaussianUpperQuantile hδ2_pos hδ2_lt]
    ring

private lemma stdGaussian_setIntegral_sq_div_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT_law : HasLaw T (gaussianReal 0 1) P)
    {B : Set Ω} (hB_meas : MeasurableSet B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB_ge : 1 - δ ≤ P.real B) :
    (1 - 2 * stdGaussianUpperQuantile (δ / 2) *
        gaussianPDFReal 0 1 (stdGaussianUpperQuantile (δ / 2)) - δ) / (1 - δ) ≤
      (∫ ξ in B, T ξ ^ 2 ∂P) / P.real B := by
  have hT2_int : Integrable (fun ξ ↦ T ξ ^ 2) P :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      hT_law.aemeasurable).mp
      (by rw [hT_law.map_eq]; exact (memLp_id_gaussianReal 2).integrable_sq)
  set z₂ : ℝ := stdGaussianUpperQuantile (δ / 2)
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_le : δ / 2 ≤ 1 / 2 := by linarith
  have hz₂_nn : 0 ≤ z₂ := stdGaussianUpperQuantile_nonneg hδ2_pos hδ2_le
  let D_star : Set Ω := T ⁻¹' Set.Icc (-z₂) z₂
  have hD_meas : MeasurableSet D_star := measurableSet_Icc.preimage hT_meas
  obtain ⟨hD_prob, hD_int⟩ := stdGaussian_symm_Icc_prob_and_sq hT_meas hT_law hδ0 hδ1
  let oneF : Ω → ℝ := fun _ ↦ 1
  have hpt : ∀ ξ, 0 ≤
      (T ξ ^ 2 - z₂ ^ 2) * (B.indicator oneF ξ - D_star.indicator oneF ξ) := by
    intro ξ
    by_cases h1 : ξ ∈ D_star
    · have h1' : -z₂ ≤ T ξ ∧ T ξ ≤ z₂ := h1
      have hsq_le : T ξ ^ 2 ≤ z₂ ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hz₂_nn).mpr (abs_le.mpr h1')
      have hD : D_star.indicator oneF ξ = 1 := Set.indicator_of_mem h1 oneF
      have hB : B.indicator oneF ξ ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ξ
      rw [hD]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hsq_le)
        (sub_nonpos.mpr (by simpa [oneF] using hB))
    · have h1' : ¬ (-z₂ ≤ T ξ ∧ T ξ ≤ z₂) := h1
      rw [not_and_or, not_le, not_le] at h1'
      have hsq_gt : z₂ ^ 2 < T ξ ^ 2 := by
        rw [← sq_abs (T ξ)]
        refine (sq_lt_sq₀ hz₂_nn (abs_nonneg (T ξ))).mpr ?_
        rcases h1' with hlt | hgt
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hgt)
      have hD : D_star.indicator oneF ξ = 0 := Set.indicator_of_notMem h1 oneF
      have hB : 0 ≤ B.indicator oneF ξ := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      rw [hD]
      exact mul_nonneg (sub_nonneg.mpr hsq_gt.le) (by simpa [oneF] using hB)
  have hone : Integrable oneF P := integrable_const (1 : ℝ)
  have hge0 : 0 ≤
      ∫ ξ, (T ξ ^ 2 - z₂ ^ 2) * (B.indicator oneF ξ - D_star.indicator oneF ξ) ∂P :=
    integral_nonneg_of_ae (ae_of_all _ hpt)
  have hi1 : ∫ ξ, (B.indicator (fun v ↦ T v ^ 2) ξ - D_star.indicator (fun v ↦ T v ^ 2) ξ) ∂P =
      (∫ ξ in B, T ξ ^ 2 ∂P) - ∫ ξ in D_star, T ξ ^ 2 ∂P := by
    rw [integral_sub (hT2_int.indicator hB_meas) (hT2_int.indicator hD_meas),
      integral_indicator hB_meas, integral_indicator hD_meas]
  have hi2 : ∫ ξ, (B.indicator oneF ξ - D_star.indicator oneF ξ) ∂P =
      P.real B - P.real D_star := by
    rw [integral_sub (hone.indicator hB_meas) (hone.indicator hD_meas),
      integral_indicator hB_meas, integral_indicator hD_meas]
    simp [oneF, Measure.real]
  have hint1 : Integrable (fun ξ ↦
      B.indicator (fun v ↦ T v ^ 2) ξ - D_star.indicator (fun v ↦ T v ^ 2) ξ) P :=
    (hT2_int.indicator hB_meas).sub (hT2_int.indicator hD_meas)
  have hint2 : Integrable (fun ξ ↦
      (z₂ ^ 2) • (B.indicator oneF ξ - D_star.indicator oneF ξ)) P :=
    Integrable.smul (z₂ ^ 2) ((hone.indicator hB_meas).sub (hone.indicator hD_meas))
  have heq : (fun ξ ↦ (T ξ ^ 2 - z₂ ^ 2) * (B.indicator oneF ξ - D_star.indicator oneF ξ)) =
      fun ξ ↦ (B.indicator (fun v ↦ T v ^ 2) ξ - D_star.indicator (fun v ↦ T v ^ 2) ξ) -
        (z₂ ^ 2) • (B.indicator oneF ξ - D_star.indicator oneF ξ) := by
    ext ξ; by_cases hB : ξ ∈ B <;> by_cases hD : ξ ∈ D_star <;> simp [oneF, hB, hD]; ring
  have hD_prob' : P.real D_star = 1 - δ := hD_prob
  have hD_int' : ∫ ξ in D_star, T ξ ^ 2 ∂P =
      1 - 2 * z₂ * gaussianPDFReal 0 1 z₂ - δ := hD_int
  rw [heq, integral_sub hint1 hint2, integral_smul, hi1, hi2,
    smul_eq_mul, hD_prob'] at hge0
  have hD_le_sq : ∫ ξ in D_star, T ξ ^ 2 ∂P ≤ (1 - δ) * z₂ ^ 2 := by
    calc ∫ ξ in D_star, T ξ ^ 2 ∂P
        ≤ ∫ _ in D_star, z₂ ^ 2 ∂P := by
          refine setIntegral_mono_on hT2_int.integrableOn (integrable_const _).integrableOn
            hD_meas fun ξ hξ ↦ ?_
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hz₂_nn).mpr (abs_le.mpr hξ)
      _ = (1 - δ) * z₂ ^ 2 := by rw [setIntegral_const, smul_eq_mul, hD_prob']
  have h1d_pos : 0 < 1 - δ := by linarith
  have hPB_pos : 0 < P.real B := by linarith
  have hdiff_nn : 0 ≤ P.real B - (1 - δ) := sub_nonneg.mpr hB_ge
  have hstep1 : (1 - δ) * ∫ ξ in D_star, T ξ ^ 2 ∂P +
      (1 - δ) * z₂ ^ 2 * (P.real B - (1 - δ)) ≤ (1 - δ) * ∫ ξ in B, T ξ ^ 2 ∂P := by
    nlinarith
  have hstep2 : (∫ ξ in D_star, T ξ ^ 2 ∂P) * (P.real B - (1 - δ)) ≤
      (1 - δ) * z₂ ^ 2 * (P.real B - (1 - δ)) :=
    mul_le_mul_of_nonneg_right hD_le_sq hdiff_nn
  have hcross : (∫ ξ in D_star, T ξ ^ 2 ∂P) * P.real B ≤ (1 - δ) * ∫ ξ in B, T ξ ^ 2 ∂P := by
    linarith
  rw [hD_int'] at hcross
  rw [div_le_div_iff₀ h1d_pos hPB_pos]
  linarith [hcross]

/-- **Lemma 2 (`\label{small_derivatives}`, eq. 926)**: Negative semidefiniteness of the
Hessian of `Z(w) = log P(ξ ∈ B | w)`: `u^T (∇² Z(w)) u ≤ 0` for all `w, u`, proved via the
conditional Brascamp–Lieb variance inequality for the forward Gaussian restricted to convex `B`. -/
theorem fderiv_fderiv_logCouplingNormConst_nonpos {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (w u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u ≤ 0 := by
  let a : EuclideanSpace ℝ (Fin N × Fin K) := dataLinearMap x w
  let v : EuclideanSpace ℝ (Fin N × Fin K) := dataLinearMap x u
  let V : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := fun ξ ↦ (ρ / 2) * ‖ξ - a‖ ^ 2
  have hV : StrongConvexOn Set.univ ρ V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have heq : (fun ξ ↦ V ξ - (ρ / 2) * ‖ξ‖ ^ 2) =
        fun ξ ↦ -ρ * ⟪ξ, a⟫ + (ρ / 2) * ‖a‖ ^ 2 := by
      ext ξ
      dsimp only [V]
      rw [norm_sub_sq_real]
      ring
    rw [heq]
    refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ s t _ _ hst ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    have hconst : (s + t) * ((ρ / 2) * ‖a‖ ^ 2) = (ρ / 2) * ‖a‖ ^ 2 := by rw [hst, one_mul]
    nlinarith
  let c₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hdens (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
      forwardGaussianDensity x ρ w ξ = c₀ * Real.exp (-V ξ) := by
    rw [forwardGaussianDensity_eq_rpow_exp x hρ w ξ]
    have hexp : -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 = -V ξ := by
      dsimp only [V, a]; ring
    rw [hexp]
  have hZ_eq : ∫ ξ, Real.exp (-V ξ) ∂(volume : Measure (EuclideanSpace ℝ (Fin N × Fin K))) =
      c₀⁻¹ := by
    have h1 := integral_forwardGaussianDensity_eq_one x hρ w
    simp_rw [hdens, integral_const_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1
  let P_w := forwardGaussianMeasure x ρ w
  have hmeas_eq : logConcaveMeasure V = P_w := by
    rw [logConcaveMeasure_eq_withDensity_of_integral_eq hZ_eq, inv_inv]
    dsimp only [P_w]
    rw [forwardGaussianMeasure_eq_withDensity x hρ w]
    congr 1; ext ξ
    exact congrArg ENNReal.ofReal (hdens ξ).symm
  let B := constraintSetB (K := K) x ρ δ
  have hB_meas : MeasurableSet B := measurableSet_constraintSetB (K := K) x ρ δ
  have hB_conv : Convex ℝ B := convex_constraintSetB (K := K) x ρ δ
  have hPB_pos : 0 < couplingNormConst x ρ δ w :=
    couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1 w
  have hPB_meas_pos : 0 < P_w B := by
    by_contra hnot
    have h0 : P_w B = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hr0 : P_w.real B = 0 := by simp [Measure.real, h0]
    rw [← couplingNormConst_eq_measureReal x hρ δ w] at hr0
    linarith
  have hbl := hV.condVariance_inner_le hρ hB_meas hB_conv (hmeas_eq ▸ hPB_meas_pos) v
  rw [hmeas_eq] at hbl
  have hP_B_eq : P_w.real B = couplingNormConst x ρ δ w :=
    (couplingNormConst_eq_measureReal x hρ δ w).symm
  have hmem2 : MemLp (id : EuclideanSpace ℝ (Fin N × Fin K) → _) 2 P_w := by
    rw [← hmeas_eq]
    exact hV.memLp_id_two_logConcaveMeasure hρ
  have hint_id : IntegrableOn (id : EuclideanSpace ℝ (Fin N × Fin K) → _) B P_w :=
    (hmem2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn
  let f : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := fun ξ ↦ ⟪v, ξ - a⟫
  have hf_meas : Measurable f :=
    ((innerSL ℝ v).continuous.comp (continuous_id.sub continuous_const)).measurable
  have hint_f : Integrable f P_w := by
    have heq_f : f = fun ξ ↦ (innerSL ℝ v) ξ - ⟪v, a⟫ := by
      ext ξ; simp [f, inner_sub_right]
    rw [heq_f]
    exact ((innerSL ℝ v).integrable_comp
      (hmem2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).sub (integrable_const _)
  have hint_f2 : Integrable (fun ξ ↦ f ξ ^ 2) P_w := by
    have hnorm2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦ ‖ξ‖ ^ 2) P_w :=
      hmem2.norm.integrable_sq
    refine ((hnorm2.const_mul (2 * ‖v‖ ^ 2)).add
      (integrable_const (2 * ‖v‖ ^ 2 * ‖a‖ ^ 2))).mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |⟪v, ξ - a⟫| ≤ ‖v‖ * (‖ξ‖ + ‖a‖) :=
      (abs_real_inner_le_norm v (ξ - a)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le ξ a) (norm_nonneg v))
    have h2 : f ξ ^ 2 ≤ (‖v‖ * (‖ξ‖ + ‖a‖)) ^ 2 := by
      rw [← sq_abs (f ξ)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
    have h3 : (‖ξ‖ + ‖a‖) ^ 2 ≤ 2 * (‖ξ‖ ^ 2 + ‖a‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ξ‖ - ‖a‖)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ‖v‖]
  let b : EuclideanSpace ℝ (Fin N × Fin K) := (P_w.real B)⁻¹ • ∫ ξ in B, ξ ∂P_w
  let m : ℝ := (P_w.real B)⁻¹ * ∫ ξ in B, f ξ ∂P_w
  have hb_inner : ⟪b - a, v⟫ = m := by
    have hcomm : ⟪∫ ξ in B, ξ ∂P_w, v⟫ = ∫ ξ in B, ⟪ξ, v⟫ ∂P_w := by
      have hid : ⟪v, ∫ ξ in B, ξ ∂P_w⟫ = ∫ ξ in B, ⟪v, ξ⟫ ∂P_w :=
        ((innerSL ℝ v).integral_comp_comm hint_id).symm
      rw [real_inner_comm, hid]
      exact setIntegral_congr_fun hB_meas fun ξ _ ↦ real_inner_comm ξ v
    have ha_int : ⟪a, v⟫ = (P_w.real B)⁻¹ * ∫ _ in B, ⟪v, a⟫ ∂P_w := by
      rw [setIntegral_const, smul_eq_mul, hP_B_eq, real_inner_comm,
        inv_mul_cancel_left₀ hPB_pos.ne']
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hcomm, ha_int]
    have hsub_int : ∫ ξ in B, f ξ ∂P_w =
        (∫ ξ in B, ⟪ξ, v⟫ ∂P_w) - ∫ _ in B, ⟪v, a⟫ ∂P_w := by
      have h1 : IntegrableOn (fun ξ ↦ ⟪ξ, v⟫) B P_w :=
        ((innerSL ℝ v).integrable_comp
          (hmem2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).integrableOn.congr_fun
          (fun x _ ↦ real_inner_comm x v) hB_meas
      have heq_f : Set.EqOn f (fun ξ ↦ ⟪ξ, v⟫ - ⟪v, a⟫) B := fun ξ _ ↦ by
        simp [f, inner_sub_right, real_inner_comm]
      rw [setIntegral_congr_fun hB_meas heq_f, integral_sub h1 (integrable_const _).integrableOn]
    dsimp only [b, m]
    change (P_w.real B)⁻¹ * (∫ ξ in B, ⟪ξ, v⟫ ∂P_w) -
        (P_w.real B)⁻¹ * (∫ _ in B, ⟪v, a⟫ ∂P_w) =
      (P_w.real B)⁻¹ * ∫ ξ in B, f ξ ∂P_w
    rw [← mul_sub, hsub_int]
  have hvar_eq :
      (P_w B).toReal⁻¹ * ∫ ξ in B, ⟪ξ - (P_w B).toReal⁻¹ • ∫ y in B, y ∂P_w, v⟫ ^ 2 ∂P_w =
        (∫ ξ in B, f ξ ^ 2 * forwardGaussianDensity x ρ w ξ) / couplingNormConst x ρ δ w -
          ((∫ ξ in B, f ξ * forwardGaussianDensity x ρ w ξ) / couplingNormConst x ρ δ w) ^ 2 := by
    have heq_sub : Set.EqOn
        (fun ξ ↦ ⟪ξ - (P_w B).toReal⁻¹ • ∫ y in B, y ∂P_w, v⟫ ^ 2)
        (fun ξ ↦ f ξ ^ 2 - 2 * m * f ξ + m ^ 2) B := fun ξ _ ↦ by
      have hlin : ⟪ξ - b, v⟫ = f ξ - m := by
        rw [← hb_inner]
        dsimp only [f]
        rw [real_inner_comm (ξ - a) v, ← inner_sub_left]
        congr 1; abel
      change ⟪ξ - b, v⟫ ^ 2 = _
      rw [hlin]; ring
    rw [setIntegral_congr_fun hB_meas heq_sub]
    have hint2 : IntegrableOn (fun ξ ↦ 2 * m * f ξ) B P_w :=
      hint_f.integrableOn.const_mul (2 * m)
    have hint1 : IntegrableOn (fun ξ ↦ f ξ ^ 2 - 2 * m * f ξ) B P_w :=
      hint_f2.integrableOn.sub hint2
    rw [integral_add hint1 (integrable_const (m ^ 2)).integrableOn,
      integral_sub hint_f2.integrableOn hint2,
      integral_const_mul, setIntegral_const, smul_eq_mul]
    have hS1 : ∫ ξ in B, f ξ ∂P_w = ∫ ξ in B, f ξ * forwardGaussianDensity x ρ w ξ := by
      dsimp only [P_w]
      rw [forwardGaussianMeasure_eq_withDensity x hρ w,
        setIntegral_withDensity_ofReal
          (continuous_forwardGaussianDensity_right x hρ w).measurable _ hB_meas]
      refine setIntegral_congr_fun hB_meas fun ξ _ ↦ ?_
      simp [Real.coe_toNNReal _ (forwardGaussianDensity_nonneg x ρ w ξ), mul_comm]
    have hS2 : ∫ ξ in B, f ξ ^ 2 ∂P_w =
        ∫ ξ in B, f ξ ^ 2 * forwardGaussianDensity x ρ w ξ := by
      dsimp only [P_w]
      rw [forwardGaussianMeasure_eq_withDensity x hρ w,
        setIntegral_withDensity_ofReal
          (continuous_forwardGaussianDensity_right x hρ w).measurable _ hB_meas]
      refine setIntegral_congr_fun hB_meas fun ξ _ ↦ ?_
      simp [Real.coe_toNNReal _ (forwardGaussianDensity_nonneg x ρ w ξ), mul_comm]
    change (P_w.real B)⁻¹ * ((∫ ξ in B, f ξ ^ 2 ∂P_w - 2 * m * ∫ ξ in B, f ξ ∂P_w) +
        P_w.real B * m ^ 2) = _
    dsimp only [m]
    rw [hP_B_eq, hS1, hS2]
    field_simp [hPB_pos.ne']
    ring
  rw [hvar_eq, ← dirNoiseVar_eq_norm_sq_div] at hbl
  rw [fderiv_fderiv_logCouplingNormConst_apply hN hK h₁ x hρ hδ0 hδ1 w u]
  dsimp only [v, f] at hbl
  nlinarith [sq_pos_of_pos hρ]

/-- **Lemma 2(b) (`\label{small_derivatives}`, eq. 1005 & line 1071)**:
Refined quantile second-derivative quadratic form lower bound for `Z(w) = log P(ξ ∈ B | w)`
valid for all `0 < δ ≤ 1 / 2` (with no need to impose `z_δ ≥ 1`, matching line 1073). -/
theorem fderiv_fderiv_logCouplingNormConst_ge_revHStar {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d)
    (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    -(ρ ^ 2 * dirNoiseVar x ρ u *
      ((1 / (1 - δ)) * (2 * stdGaussianUpperQuantile (δ / 2) *
          gaussianPDFReal 0 1 (stdGaussianUpperQuantile (δ / 2)) +
        (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2))) ≤
      fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u := by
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
    rw [fderiv_fderiv_logCouplingNormConst_apply hN hK h₁ x hρ hδ0 hδ1.le w u, hAu0]
    simp [σ₂, hσ₂0.symm]
  · set sigmaT : ℝ := √σ₂
    have hsigmaT_pos : 0 < sigmaT := Real.sqrt_pos.mpr hσ₂_pos
    have hsigmaT_sq : sigmaT ^ 2 = σ₂ := Real.sq_sqrt hσ₂_nn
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
    have hP_B_eq : P_w.real B = couplingNormConst x ρ δ w :=
      (couplingNormConst_eq_measureReal x hρ δ w).symm
    have hB_ge' : 1 - δ ≤ P_w.real B := by rwa [hP_B_eq]
    have hS1_eq : (∫ ξ in B, ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫ *
        forwardGaussianDensity x ρ w ξ) = sigmaT * ∫ ξ in B, T ξ ∂P_w := by
      dsimp only [P_w]
      rw [forwardGaussianMeasure_eq_withDensity x hρ w,
        setIntegral_withDensity_ofReal
          (continuous_forwardGaussianDensity_right x hρ w).measurable _ hB_meas,
        ← integral_const_mul]
      refine setIntegral_congr_fun hB_meas fun ξ _ ↦ ?_
      simp only [Real.coe_toNNReal _ (forwardGaussianDensity_nonneg x ρ w ξ), smul_eq_mul, T]
      field_simp [hsigmaT_pos.ne']
    have hS2_eq : (∫ ξ in B, ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫ ^ 2 *
        forwardGaussianDensity x ρ w ξ) = σ₂ * ∫ ξ in B, T ξ ^ 2 ∂P_w := by
      dsimp only [P_w]
      rw [forwardGaussianMeasure_eq_withDensity x hρ w,
        setIntegral_withDensity_ofReal
          (continuous_forwardGaussianDensity_right x hρ w).measurable _ hB_meas,
        ← integral_const_mul]
      refine setIntegral_congr_fun hB_meas fun ξ _ ↦ ?_
      simp only [Real.coe_toNNReal _ (forwardGaussianDensity_nonneg x ρ w ξ), smul_eq_mul, T,
        ← hsigmaT_sq]
      field_simp [hsigmaT_pos.ne']
    have hd2_T : fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u =
        ρ ^ 2 * σ₂ * (-1 + ((∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B -
          ((∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2)) := by
      rw [fderiv_fderiv_logCouplingNormConst_apply hN hK h₁ x hρ hδ0 hδ1.le w u,
        hS1_eq, hS2_eq, ← hP_B_eq]
      calc -ρ ^ 2 * σ₂ + ρ ^ 2 * ((σ₂ * ∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B -
              ((sigmaT * ∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2)
          = -ρ ^ 2 * σ₂ + ρ ^ 2 * ((σ₂ * ∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B -
              (sigmaT ^ 2 * ((∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2)) := by ring
        _ = ρ ^ 2 * σ₂ * (-1 + ((∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B -
              ((∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2)) := by rw [hsigmaT_sq]; ring
    have hmean_T_le : |∫ ξ in B, T ξ ∂P_w| ≤ gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) :=
      abs_setIntegral_stdGaussian_le hT_meas hT_law hB_meas hδ0 hδ hB_ge'
    set z₂ : ℝ := stdGaussianUpperQuantile (δ / 2)
    have hdiv1 : (1 - 2 * z₂ * gaussianPDFReal 0 1 z₂ - δ) / (1 - δ) ≤
        (∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B :=
      stdGaussian_setIntegral_sq_div_ge hT_meas hT_law hB_meas hδ0 hδ1 hB_ge'
    have hdiv2 : ((∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2 ≤
        (gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) / (1 - δ)) ^ 2 := by
      rw [hP_B_eq]
      have habs_div : |(∫ ξ in B, T ξ ∂P_w) / couplingNormConst x ρ δ w| ≤
          gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) / (1 - δ) := by
        rw [abs_div, abs_of_pos hpB_pos]
        exact div_le_div₀ (gaussianPDFReal_nonneg 0 1 _) hmean_T_le (by linarith) hpB_ge
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _)
        (div_nonneg (gaussianPDFReal_nonneg 0 1 _) (by linarith))).mpr habs_div
    have hbracket : -((1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂ +
        (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2)) ≤
        -1 + ((∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B -
          ((∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2) := by
      have hstep1 : -1 + ((1 - 2 * z₂ * gaussianPDFReal 0 1 z₂ - δ) / (1 - δ) -
          (gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) / (1 - δ)) ^ 2) ≤
          -1 + ((∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B -
            ((∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2) := by linarith
      have h1d_ne : (1 - δ) ≠ 0 := by linarith
      have hid : -1 + ((1 - 2 * z₂ * gaussianPDFReal 0 1 z₂ - δ) / (1 - δ) -
          (gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) / (1 - δ)) ^ 2) =
          -((1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂ +
            (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2)) := by
        field_simp [h1d_ne]
        ring
      linarith
    rw [hd2_T]
    calc -(ρ ^ 2 * σ₂ * ((1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂ +
            (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2)))
        = ρ ^ 2 * σ₂ * (-((1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂ +
            (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2))) := by ring
      _ ≤ ρ ^ 2 * σ₂ * (-1 + ((∫ ξ in B, T ξ ^ 2 ∂P_w) / P_w.real B -
            ((∫ ξ in B, T ξ ∂P_w) / P_w.real B) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbracket (by positivity)

/-- **Lemma 2(b) (`\label{small_derivatives}`, eqs. 464, 926, 1005)**:
Second-derivative quadratic form lower bounds for `Z(w) = log P(ξ ∈ B | w)`:
refined quantile lower bound (`eq. 1005`) and explicit logarithmic lower bound (`eq. 464`). -/
theorem fderiv_fderiv_logCouplingNormConst_ge {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ : δ ≤ 0.158)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d)
    (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    -(ρ ^ 2 * dirNoiseVar x ρ u *
      ((1 / (1 - δ)) * (2 * stdGaussianUpperQuantile (δ / 2) *
          gaussianPDFReal 0 1 (stdGaussianUpperQuantile (δ / 2)) +
        (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2))) ≤
      fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u ∧
    -(ρ ^ 2 * dirNoiseVar x ρ u *
      ((δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) +
        (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3))) ≤
        fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u := by
  have href := fderiv_fderiv_logCouplingNormConst_ge_revHStar hN hK h₁ hx hρ hδ0
    (hδ.trans (by norm_num)) hw u
  refine ⟨href, le_trans ?_ href⟩
  set σ₂ : ℝ := dirNoiseVar x ρ u
  have hσ₂_nn : 0 ≤ σ₂ := dirNoiseVar_nonneg x hρ.le u
  set z₂ : ℝ := stdGaussianUpperQuantile (δ / 2)
  have hphi_sq : gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2 ≤
      δ ^ 2 * (2 * Real.log (1 / δ) + 3) := by
    set z := stdGaussianUpperQuantile δ
    have hz1 : 1 ≤ z := one_le_stdGaussianUpperQuantile hδ0 hδ
    have hz_pos : 0 < z := zero_lt_one.trans_le hz1
    have hgor := div_le_one_sub_cdf_gaussianReal hz_pos
    rw [one_sub_cdf_stdGaussianUpperQuantile hδ0 (by linarith)] at hgor
    have hphi_le : gaussianPDFReal 0 1 z ≤ δ * (z + 1 / z) :=
      (div_le_iff₀ (by positivity)).mp hgor
    have hsq_add := add_inv_sq_stdGaussianUpperQuantile_le hδ0 hδ
    calc gaussianPDFReal 0 1 z ^ 2
        ≤ (δ * (z + 1 / z)) ^ 2 :=
          (sq_le_sq₀ (gaussianPDFReal_nonneg 0 1 _) (by positivity)).mpr hphi_le
      _ = δ ^ 2 * (z + 1 / z) ^ 2 := by ring
      _ ≤ δ ^ 2 * (2 * Real.log (1 / δ) + 3) := by gcongr
  have hzphi := mul_gaussianPDFReal_stdGaussianUpperQuantile_half_le hδ0 hδ
  have hcomb : (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂ +
        (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2) ≤
      (δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) +
        (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3) := by
    have h1d_pos : 0 < 1 - δ := by linarith
    have hterm1 : (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂) ≤
        (δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) := by
      have h1d_nn : 0 ≤ 1 / (1 - δ) := by positivity
      calc (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂)
          = (1 / (1 - δ)) * (2 * (z₂ * gaussianPDFReal 0 1 z₂)) := by ring
        _ ≤ (1 / (1 - δ)) * (2 * ((δ / 2) * (2 * Real.log (2 / δ) + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) h1d_nn
        _ = (δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) := by ring
    have hterm2 : (1 / (1 - δ)) ^ 2 *
        gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2 ≤
        (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3) := by
      calc (1 / (1 - δ)) ^ 2 *
              gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2
          ≤ (1 / (1 - δ)) ^ 2 * (δ ^ 2 * (2 * Real.log (1 / δ) + 3)) := by
            gcongr
        _ = (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3) := by
            rw [one_div, inv_pow, div_eq_mul_inv]
            ring
    calc (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂ +
            (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2)
        = (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂) +
            (1 / (1 - δ)) ^ 2 * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2 := by
          ring
      _ ≤ (δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) +
            (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3) := add_le_add hterm1 hterm2
  have hpref_nn : 0 ≤ ρ ^ 2 * σ₂ := by positivity
  exact neg_le_neg (mul_le_mul_of_nonneg_left hcomb hpref_nn)

/-- **Lemma 2(b) (`\label{small_derivatives}`, eq. 464)**:
`|u^T (∇² Z(w)) u| ≤ ρ² \tilde{\sigma}² [(δ/(1-δ))(2 log(2/δ) + 1) +
(δ²/(1-δ)²)(2 log(1/δ) + 3)]`. -/
theorem abs_fderiv_fderiv_logCouplingNormConst_le {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ : δ ≤ 0.158)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d)
    (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    |fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u| ≤
      ρ ^ 2 * dirNoiseVar x ρ u *
        ((δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) +
          (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3)) := by
  have hδ1 : δ ≤ 1 := by linarith
  have hnonpos := fderiv_fderiv_logCouplingNormConst_nonpos hN hK h₁ x hρ hδ0 hδ1 w u
  have hge := (fderiv_fderiv_logCouplingNormConst_ge hN hK h₁ hx hρ hδ0 hδ hw u).2
  have hσ₂_nn : 0 ≤ dirNoiseVar x ρ u := dirNoiseVar_nonneg x hρ.le u
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hlog1 : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hrhs_nn : 0 ≤ ρ ^ 2 * dirNoiseVar x ρ u *
      ((δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) +
        (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3)) := by
    have h1d : 0 < 1 - δ := by linarith
    positivity
  exact abs_le.mpr ⟨hge, hnonpos.trans hrhs_nn⟩


end Papers.arxiv_2411_17667

end
