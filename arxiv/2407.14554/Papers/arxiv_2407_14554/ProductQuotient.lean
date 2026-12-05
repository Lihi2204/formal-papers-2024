module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilma D'Souza, Shantha Kumari Kurumujji,
   Arjun K. Rathie, "On the Distributions of Product and Quotient of two Independent
   $\hat{I}$-function variates", arXiv:2407.14554, https://arxiv.org/abs/2407.14554. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14554.MellinConvolution

/-!
# Distributions of Product and Quotient of Independent $\hat{I}$-Function Variates

Formalization of Theorems 1 and 2 in Section 4 of D'Souza, Kurumujji, and Rathie
(`arXiv:2407.14554`):
- **Theorem 1** (`pdf_mul_eq_hatIPDF`, eq. `(29)`): probability density function of the product
  $Y = X_1 X_2$ of two independent $\hat{I}$-function variates.
- **Theorem 2** (`pdf_div_eq_hatIPDF`, eq. `(34)`): probability density function of the quotient
  $Y = X_1 / X_2$ of two independent $\hat{I}$-function variates.
-/

open Complex Real Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2407_14554

@[expose] public section

section ProductQuotient

/-- Complex Mellin transform of the multiplicative convolution `hatIMulConv` along
$\mathrm{Re}(s) = c_0$ equals the product of the Mellin transforms of the two densities. -/
theorem hasMellin_hatIMulConv {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {c₁ c₂ σ μ z₁ z₂ s₁ s₂ : ℝ}
    (hc₁ : P₁.IsValidAbscissa c₁) (hc₂ : P₂.IsValidAbscissa c₂)
    (hσ : 0 < σ) (hμ : 0 < μ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hreal₁ : ∀ x : ℝ, 0 < x → (hatIPDFComplex P₁ c₁ σ z₁ s₁ x).im = 0)
    (hreal₂ : ∀ x : ℝ, 0 < x → (hatIPDFComplex P₂ c₂ μ z₂ s₂ x).im = 0)
    (hnn₁ : ∀ x : ℝ, 0 < x → 0 ≤ hatIPDF P₁ c₁ σ z₁ s₁ x)
    (hnn₂ : ∀ x : ℝ, 0 < x → 0 ≤ hatIPDF P₂ c₂ μ z₂ s₂ x)
    {s : ℂ} (hs₁ : (P₁.scaleDiv hσ).IsValidAbscissa (s₁ - 1 + s.re))
    (hs₂ : (P₂.scaleDiv hμ).IsValidAbscissa (s₂ - 1 + s.re)) :
    HasMellin (fun y : ℝ ↦ ((hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℂ)) s
      (mellin (fun x : ℝ ↦ ((hatIPDF P₁ c₁ σ z₁ s₁ x : ℝ) : ℂ)) s *
        mellin (fun v : ℝ ↦ ((hatIPDF P₂ c₂ μ z₂ s₂ v : ℝ) : ℂ)) s) := by
  let f₁ := hatIPDF P₁ c₁ σ z₁ s₁
  let f₂ := hatIPDF P₂ c₂ μ z₂ s₂
  have hf₁_meas : Measurable f₁ := hatIPDF_measurable hc₁ σ z₁ s₁
  have hf₂_meas : Measurable f₂ := hatIPDF_measurable hc₂ μ z₂ s₂
  have hm₁ := hasMellin_hatIPDF hP₁ hdelta₁ hc₁ hσ hz₁ hreal₁ hs₁
  have hm₂ := hasMellin_hatIPDF hP₂ hdelta₂ hc₂ hμ hz₂ hreal₂ hs₂
  let G : ℝ → ℝ → ℂ := fun y x ↦
    (y : ℂ) ^ (s - 1) * (((f₁ x : ℝ) : ℂ) * ((f₂ (y / x) : ℝ) : ℂ) * ((x⁻¹ : ℝ) : ℂ))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hpow_y : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      continuousOn_of_forall_continuousAt fun p hp ↦
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hp.1.ne')).comp
          continuous_fst.continuousAt
    have hvol : ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      rw [← Measure.prod_restrict]
    have hm_pow : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [hvol]
      exact hpow_y.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    have hm_rest : Measurable (fun p : ℝ × ℝ ↦
        ((f₁ p.2 : ℝ) : ℂ) * ((f₂ (p.1 / p.2) : ℝ) : ℂ) * ((p.2⁻¹ : ℝ) : ℂ)) :=
      (((Complex.measurable_ofReal.comp (hf₁_meas.comp measurable_snd)).mul
        (Complex.measurable_ofReal.comp
          (hf₂_meas.comp (measurable_fst.div measurable_snd)))).mul
        (Complex.measurable_ofReal.comp (measurable_inv.comp measurable_snd)))
    exact hm_pow.mul hm_rest.aestronglyMeasurable
  have hnorm_y : ∀ x ∈ Ioi (0 : ℝ),
      Integrable (fun y : ℝ ↦ ‖G y x‖) (volume.restrict (Ioi 0)) ∧
      (∫ y : ℝ in Ioi 0, ‖G y x‖) =
        (x ^ (s.re - 1) * f₁ x) * ∫ v : ℝ in Ioi 0, v ^ (s.re - 1) * f₂ v := by
    intro x hx
    have hx0 : 0 < x := hx
    have hnorm_eq : EqOn (fun y : ℝ ↦ ‖G y x‖)
        (fun y : ℝ ↦ x ^ (s.re - 1) * f₁ x * ((y / x) ^ (s.re - 1) * f₂ (y / x) * x⁻¹))
        (Ioi 0) := by
      intro y hy
      have hy0 : 0 < y := hy
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hnn₁ x hx0),
        Real.norm_of_nonneg (hnn₂ (y / x) (div_pos hy0 hx0)),
        Real.norm_of_nonneg (inv_nonneg.mpr hx0.le),
        Real.div_rpow hy0.le hx0.le,
        div_eq_mul_inv (y ^ (s.re - 1))]
      dsimp only [f₁, f₂]
      field_simp [(Real.rpow_pos_of_pos hx0 _).ne']
    have hm2_norm : IntegrableOn (fun v : ℝ ↦ v ^ (s.re - 1) * f₂ v) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun hm₂.1.norm (fun v hv ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (hnn₂ v hv)]
    have hsub_int : IntegrableOn
        (fun y : ℝ ↦ (y / x) ^ (s.re - 1) * f₂ (y / x) * x⁻¹) (Ioi 0) volume := by
      have hmeas_sub : Measurable (fun y : ℝ ↦ (y / x) ^ (s.re - 1) * f₂ (y / x) * x⁻¹) :=
        (((measurable_id.div_const x).pow_const (s.re - 1)).mul
          (hf₂_meas.comp (measurable_id.div_const x))).mul measurable_const
      refine ⟨hmeas_sub.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have himg : (fun v : ℝ ↦ x * v) '' Ioi 0 = Ioi 0 := by
        ext u
        simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨v, hv, hveq⟩ ↦ hveq ▸ mul_pos hx0 hv,
          fun hu ↦ ⟨u / x, div_pos hu hx0, mul_div_cancel₀ u hx0.ne'⟩⟩
      have hsub_enn : (∫⁻ y : ℝ in Ioi 0,
            ‖(y / x) ^ (s.re - 1) * f₂ (y / x) * x⁻¹‖ₑ) =
          ∫⁻ v : ℝ in Ioi 0, ‖v ^ (s.re - 1) * f₂ v‖ₑ := by
        calc (∫⁻ y : ℝ in Ioi 0, ‖(y / x) ^ (s.re - 1) * f₂ (y / x) * x⁻¹‖ₑ)
            = ∫⁻ y : ℝ in (fun v : ℝ ↦ x * v) '' Ioi 0,
                ‖(y / x) ^ (s.re - 1) * f₂ (y / x) * x⁻¹‖ₑ := by rw [himg]
          _ = ∫⁻ v : ℝ in Ioi 0, ENNReal.ofReal |x| *
                ‖((x * v) / x) ^ (s.re - 1) * f₂ ((x * v) / x) * x⁻¹‖ₑ := by
              refine MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
                (f := fun v : ℝ ↦ x * v) (f' := fun _ : ℝ ↦ x) measurableSet_Ioi
                (fun v _ ↦ by simpa using (hasDerivAt_id v).const_mul x |>.hasDerivWithinAt)
                (fun u v _ _ huv ↦ mul_left_cancel₀ hx0.ne' huv)
                (fun y ↦ ‖(y / x) ^ (s.re - 1) * f₂ (y / x) * x⁻¹‖ₑ)
          _ = ∫⁻ v : ℝ in Ioi 0, ‖v ^ (s.re - 1) * f₂ v‖ₑ := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
              have hv0 : 0 < v := hv
              have hnn1 : 0 ≤ (x * v / x) ^ (s.re - 1) * f₂ (x * v / x) * x⁻¹ := by
                rw [mul_div_cancel_left₀ v hx0.ne']
                exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (hnn₂ v hv0))
                  (inv_nonneg.mpr hx0.le)
              have hnn2 : 0 ≤ v ^ (s.re - 1) * f₂ v :=
                mul_nonneg (Real.rpow_nonneg hv0.le _) (hnn₂ v hv0)
              rw [abs_of_pos hx0, ← ofReal_norm, ← ofReal_norm,
                Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2,
                mul_div_cancel_left₀ v hx0.ne',
                ← ENNReal.ofReal_mul hx0.le]
              congr 1
              rw [mul_comm x, mul_assoc, inv_mul_cancel₀ hx0.ne', mul_one]
      rw [hsub_enn]
      exact hasFiniteIntegral_iff_eNorm.mp hm2_norm.2
    refine ⟨IntegrableOn.congr_fun (hsub_int.const_mul (x ^ (s.re - 1) * f₁ x)) hnorm_eq.symm
        measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_mul_const]
    have hdiv_eq : (∫ y : ℝ in Ioi 0, (y / x) ^ (s.re - 1) * f₂ (y / x)) =
        x * ∫ v : ℝ in Ioi 0, v ^ (s.re - 1) * f₂ v := by
      have h1 : EqOn (fun y : ℝ ↦ (y / x) ^ (s.re - 1) * f₂ (y / x))
          (fun y : ℝ ↦ (x⁻¹ * y) ^ (s.re - 1) * f₂ (x⁻¹ * y)) (Ioi 0) := by
        intro y _; simp [div_eq_mul_inv, mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioi h1,
        integral_comp_mul_left_Ioi (fun v : ℝ ↦ v ^ (s.re - 1) * f₂ v) 0 (inv_pos.mpr hx0),
        mul_zero, inv_inv, smul_eq_mul]
    rw [hdiv_eq, mul_comm x (∫ v : ℝ in Ioi 0, v ^ (s.re - 1) * f₂ v),
      mul_assoc (∫ v : ℝ in Ioi 0, v ^ (s.re - 1) * f₂ v), mul_inv_cancel₀ hx0.ne', mul_one]
  have hm1_norm : IntegrableOn (fun x : ℝ ↦ x ^ (s.re - 1) * f₁ x) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun hm₁.1.norm (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_of_nonneg (hnn₁ x hx)]
  have hcpow_meas : Measurable (fun p : ℂ × ℂ ↦ p.1 ^ p.2) := by
    have heq : (fun p : ℂ × ℂ ↦ p.1 ^ p.2) =
        fun p ↦ if p.1 = 0 then (if p.2 = 0 then 1 else 0)
          else Complex.exp (Complex.log p.1 * p.2) := by
      ext ⟨w, z⟩; exact Complex.cpow_def w z
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        measurable_const measurable_const)
      (Complex.measurable_exp.comp
        ((Complex.measurable_log.comp measurable_fst).mul measurable_snd))
  have hGx_meas : ∀ x : ℝ, Measurable (fun y : ℝ ↦ G y x) := fun x ↦
    (hcpow_meas.comp (Complex.measurable_ofReal.prodMk measurable_const)).mul
      ((measurable_const.mul
        (Complex.measurable_ofReal.comp (hf₂_meas.comp (measurable_id.div_const x)))).mul
        measurable_const)
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      dsimp only [Function.uncurry]
      exact (integrable_norm_iff (hGx_meas x).aestronglyMeasurable).mp (hnorm_y x hx).1
    · refine IntegrableOn.congr_fun
        (hm1_norm.mul_const (∫ v : ℝ in Ioi 0, v ^ (s.re - 1) * f₂ v))
        (fun x hx ↦ (hnorm_y x hx).2.symm) measurableSet_Ioi
  have hae_y : ∀ᵐ y : ℝ ∂(volume.restrict (Ioi 0)),
      Integrable (fun x : ℝ ↦ G y x) (volume.restrict (Ioi 0)) :=
    (integrable_prod_iff hG_meas).mp hG_int |>.1
  have hconv_ae : ∀ᵐ y : ℝ ∂(volume.restrict (Ioi 0)),
      (y : ℂ) ^ (s - 1) • ((hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℂ) =
        ∫ x : ℝ in Ioi 0, G y x := by
    filter_upwards [hae_y, ae_restrict_mem measurableSet_Ioi] with y hy hy0
    have hy_pos : 0 < y := hy0
    have hint_real : IntegrableOn (fun x : ℝ ↦ f₁ x * f₂ (y / x) * x⁻¹) (Ioi 0) volume := by
      have hmul := hy.const_mul ((y : ℂ) ^ (-(s - 1)))
      have h_eq_re : EqOn (fun x : ℝ ↦ (((y : ℂ) ^ (-(s - 1))) * G y x).re)
          (fun x : ℝ ↦ f₁ x * f₂ (y / x) * x⁻¹) (Ioi 0) := by
        intro x _
        dsimp only [G]
        rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
          neg_add_cancel, Complex.cpow_zero, one_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hmul) h_eq_re measurableSet_Ioi
    simp only [hatIMulConv_of_pos, hy_pos, smul_eq_mul]
    have hclm := Complex.ofRealCLM.integral_comp_comm hint_real
    change (y : ℂ) ^ (s - 1) *
        Complex.ofRealCLM (∫ x : ℝ in Ioi 0, f₁ x * f₂ (y / x) * x⁻¹) =
      ∫ x : ℝ in Ioi 0, G y x
    rw [← hclm, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [G, Complex.ofRealCLM_apply]
    push_cast
    rfl
  have hmeas_int : AEStronglyMeasurable (fun y : ℝ ↦ ∫ x : ℝ in Ioi 0, G y x)
      (volume.restrict (Ioi 0)) :=
    hG_meas.integral_prod_right'
  refine ⟨⟨hmeas_int.congr (EventuallyEq.symm hconv_ae), ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm]
    have heq_enorm : (fun y : ℝ ↦ ‖(y : ℂ) ^ (s - 1) •
          ((hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℂ)‖ₑ) =ᵐ[volume.restrict (Ioi 0)]
        fun y : ℝ ↦ ‖∫ x : ℝ in Ioi 0, G y x‖ₑ := by
      filter_upwards [hconv_ae] with y hy
      rw [hy]
    rw [lintegral_congr_ae heq_enorm]
    have hfin_norm := hasFiniteIntegral_iff_eNorm.mp
      ((integrable_prod_iff hG_meas).mp hG_int).2.2
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hfin_norm
    dsimp only [Function.uncurry]
    have hle : ‖∫ x : ℝ in Ioi 0, G y x‖ ≤ ∫ x : ℝ in Ioi 0, ‖G y x‖ :=
      norm_integral_le_integral_norm _
    have hnn : 0 ≤ ∫ x : ℝ in Ioi 0, ‖G y x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal hle
  · have hconv_ae' : ∀ᵐ y : ℝ, y ∈ Ioi (0 : ℝ) →
        (y : ℂ) ^ (s - 1) • ((hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℂ) =
          ∫ x : ℝ in Ioi 0, G y x := by
      rw [ae_restrict_iff' measurableSet_Ioi] at hconv_ae
      exact hconv_ae
    rw [mellin, setIntegral_congr_ae measurableSet_Ioi hconv_ae',
      MeasureTheory.integral_integral_swap hG_int]
    have hinner_x : ∀ x ∈ Ioi (0 : ℝ),
        (∫ y : ℝ in Ioi 0, G y x) =
          ((x : ℂ) ^ (s - 1) • ((f₁ x : ℝ) : ℂ)) *
            mellin (fun v : ℝ ↦ ((f₂ v : ℝ) : ℂ)) s := by
      intro x hx
      have hx0 : 0 < x := hx
      have hsplit : EqOn (fun y : ℝ ↦ G y x)
          (fun y : ℝ ↦ ((x : ℂ) ^ (s - 1) • ((f₁ x : ℝ) : ℂ)) *
            (((y / x : ℝ) : ℂ) ^ (s - 1) * ((f₂ (y / x) : ℝ) : ℂ) * ((x⁻¹ : ℝ) : ℂ)))
          (Ioi 0) := by
        intro y hy
        have hy0 : 0 < y := hy
        dsimp only [G]
        rw [smul_eq_mul, div_eq_mul_inv, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hy0.le (inv_nonneg.mpr hx0.le),
          ← Real.rpow_neg_one x, ← Complex.cpow_mul_ofReal_nonneg hx0.le]
        have hexp : (s - 1) + ((-1 : ℝ) : ℂ) * (s - 1) = 0 := by push_cast; ring
        calc (y : ℂ) ^ (s - 1) *
              (((f₁ x : ℝ) : ℂ) * ((f₂ (y * x ^ (-1 : ℝ)) : ℝ) : ℂ) *
                ((x ^ (-1 : ℝ) : ℝ) : ℂ))
            = ((x : ℂ) ^ (s - 1) * (x : ℂ) ^ (((-1 : ℝ) : ℂ) * (s - 1))) *
                (((f₁ x : ℝ) : ℂ) * (y : ℂ) ^ (s - 1) *
                  ((f₂ (y * x ^ (-1 : ℝ)) : ℝ) : ℂ) * ((x ^ (-1 : ℝ) : ℝ) : ℂ)) := by
              rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),
                hexp, Complex.cpow_zero, one_mul]
              ring
          _ = _ := by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
      congr 1
      have hsub : (∫ y : ℝ in Ioi 0,
            ((y / x : ℝ) : ℂ) ^ (s - 1) * ((f₂ (y / x) : ℝ) : ℂ)) =
          (x : ℂ) * mellin (fun v : ℝ ↦ ((f₂ v : ℝ) : ℂ)) s := by
        have h1 : EqOn (fun y : ℝ ↦ ((y / x : ℝ) : ℂ) ^ (s - 1) * ((f₂ (y / x) : ℝ) : ℂ))
            (fun y : ℝ ↦ ((x⁻¹ * y : ℝ) : ℂ) ^ (s - 1) * ((f₂ (x⁻¹ * y) : ℝ) : ℂ)) (Ioi 0) := by
          intro y _; simp [div_eq_mul_inv, mul_comm]
        rw [setIntegral_congr_fun measurableSet_Ioi h1,
          integral_comp_mul_left_Ioi
            (fun v : ℝ ↦ (v : ℂ) ^ (s - 1) * ((f₂ v : ℝ) : ℂ)) 0 (inv_pos.mpr hx0),
          mul_zero, inv_inv, Complex.real_smul, mellin]
        simp [smul_eq_mul]
      rw [hsub, Complex.ofReal_inv, mul_right_comm _ (mellin _ s),
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx0.ne'), one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_x,
      MeasureTheory.integral_mul_const, ← mellin]

/-- Continuity of the $\hat{I}$-function on $(0, \infty)$ at any admissible contour abscissa
`c` when $\Delta > 0$, obtained by restriction of its sectorial holomorphic continuation. -/
theorem continuousOn_hatIFunction {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c : ℝ} (hc : P.IsValidAbscissa c) :
    ContinuousOn (hatIFunction P c) (Ioi 0) := by
  have hvi := verticalIntegrable_hatIKernel_neg hP hdelta hc
  obtain ⟨M, hbd⟩ := norm_hatIKernel_neg_le_exp hP hdelta (le_refl c)
    (fun σ hσ ↦ (Icc_self c ▸ hσ) ▸ hc)
  have h_an : AnalyticOnNhd ℂ (MeasureTheory.holomorphicMellinInv c (fun u ↦ hatIKernel P (-u)))
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * P.delta / 4} :=
    MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay hvi.aestronglyMeasurable
      (fun t ↦ hbd.2 c (left_mem_Icc.mpr (le_refl c)) t)
  have h_cont_c : ContinuousOn
      (MeasureTheory.holomorphicMellinInv c (fun u ↦ hatIKernel P (-u)))
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * P.delta / 4} :=
    h_an.differentiableOn.continuousOn
  have h_sub : MapsTo (fun x : ℝ ↦ (x : ℂ)) (Ioi 0)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * P.delta / 4} := by
    intro x hx
    have hx0 : 0 < x := hx
    refine ⟨Complex.ofReal_mem_slitPlane.mpr hx0, ?_⟩
    rw [Complex.arg_ofReal_of_nonneg hx0.le, abs_zero]
    positivity
  exact (h_cont_c.comp Complex.continuous_ofReal.continuousOn h_sub).congr fun x hx ↦
    (MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv c (fun u ↦ hatIKernel P (-u)) hx).symm

/-- Complex Mellin transform of the target product density in eq. `(29)` equals the product of
the Mellin transforms of the two factor densities. -/
theorem mellin_prodTarget {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {c₁ c₂ σ μ z₁ z₂ s₁ s₂ c_prod : ℝ}
    (hc₁ : P₁.IsValidAbscissa c₁) (hc₂ : P₂.IsValidAbscissa c₂)
    (hσ : 0 < σ) (hμ : 0 < μ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hreal₁ : ∀ x : ℝ, 0 < x → (hatIPDFComplex P₁ c₁ σ z₁ s₁ x).im = 0)
    (hreal₂ : ∀ x : ℝ, 0 < x → (hatIPDFComplex P₂ c₂ μ z₂ s₂ x).im = 0)
    (hc_prod : (P₁.prodParams P₂ hσ hμ s₁ s₂).IsValidAbscissa c_prod)
    (hreal_prod : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
          (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).im = 0)
    {s : ℂ} (hs₁ : (P₁.scaleDiv hσ).IsValidAbscissa (s₁ - 1 + s.re))
    (hs₂ : (P₂.scaleDiv hμ).IsValidAbscissa (s₂ - 1 + s.re))
    (hs_prod : ((P₁.prodParams P₂ hσ hμ s₁ s₂).scaleDiv (mul_pos hμ hσ)).IsValidAbscissa
      (s.re - 1)) :
    HasMellin
      (fun y : ℝ ↦
        if 0 < y then
          ((((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
            hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
              (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).re : ℂ)
        else 0)
      s
      (mellin (fun x : ℝ ↦ ((hatIPDF P₁ c₁ σ z₁ s₁ x : ℝ) : ℂ)) s *
        mellin (fun v : ℝ ↦ ((hatIPDF P₂ c₂ μ z₂ s₂ v : ℝ) : ℂ)) s) := by
  let P_prod := P₁.prodParams P₂ hσ hμ s₁ s₂
  let z_prod : ℝ := z₁ ^ μ * z₂ ^ σ
  have hP_prod : P_prod.IsHatI :=
    (hP₁.shift _ |>.scaleDiv _).concat (hP₂.shift _ |>.scaleDiv _)
  have hdelta_prod : 0 < P_prod.delta :=
    delta_prodParams hP₁ hP₂ hdelta₁ hdelta₂ hσ hμ s₁ s₂
  have hz_prod : 0 < z_prod :=
    mul_pos (Real.rpow_pos_of_pos hz₁ _) (Real.rpow_pos_of_pos hz₂ _)
  have hs_sub_re : (s - 1).re = s.re - 1 := by simp
  have hm_prod := hasMellin_hatIFunction_rpow hP_prod hdelta_prod hc_prod
    (mul_pos hμ hσ) hz_prod (by rwa [hs_sub_re])
  let C : ℂ := ((σ * μ : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂
  have hpt : EqOn
      (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) •
        (if 0 < y then
          ((((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
            hatIFunction P_prod c_prod (z_prod * y ^ (μ * σ))).re : ℂ)
        else 0))
      (fun y : ℝ ↦ C * ((y : ℂ) ^ ((s - 1) - 1) •
        hatIFunction P_prod c_prod (z_prod * y ^ (μ * σ))))
      (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    have hre_c : ((((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
          hatIFunction P_prod c_prod (z_prod * y ^ (μ * σ))).re : ℂ) =
        ((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
          hatIFunction P_prod c_prod (z_prod * y ^ (μ * σ)) :=
      Complex.ext rfl (hreal_prod y hy0).symm
    simp only [hy0, ↓reduceIte, hre_c, smul_eq_mul]
    have hy_div : ((σ * μ / y : ℝ) : ℂ) = ((σ * μ : ℝ) : ℂ) * (y : ℂ) ^ (-1 : ℂ) := by
      rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.cpow_neg_one]
    have hypow : (y : ℂ) ^ (s - 1) * (y : ℂ) ^ (-1 : ℂ) = (y : ℂ) ^ ((s - 1) - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy0.ne')]
      congr 1
    calc (y : ℂ) ^ (s - 1) *
          (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
            hatIFunction P_prod c_prod (z_prod * y ^ (μ * σ)))
        = (((σ * μ : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂) *
            (((y : ℂ) ^ (s - 1) * (y : ℂ) ^ (-1 : ℂ)) *
              hatIFunction P_prod c_prod (z_prod * y ^ (μ * σ))) := by rw [hy_div]; ring
      _ = C * ((y : ℂ) ^ ((s - 1) - 1) * hatIFunction P_prod c_prod (z_prod * y ^ (μ * σ))) := by
          dsimp only [C]
          rw [hypow]
  have hm_prod_conv : MellinConvergent
      (fun x : ℝ ↦ hatIFunction P_prod c_prod (z_prod * x ^ (μ * σ))) (s - 1) := hm_prod.1
  refine ⟨IntegrableOn.congr_fun (hm_prod_conv.const_mul C) hpt.symm measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hpt,
    MeasureTheory.integral_const_mul, ← mellin, hm_prod.2,
    mellin_hatIPDF hP₁ hdelta₁ hc₁ hσ hz₁ hreal₁ hs₁,
    mellin_hatIPDF hP₂ hdelta₂ hc₂ hμ hz₂ hreal₂ hs₂]
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hz_eq : ((z_prod : ℂ) ^ (-(s - 1) / ((μ * σ : ℝ) : ℂ))) =
      ((z₁ : ℂ) ^ ((1 - s) / (σ : ℂ))) * ((z₂ : ℂ) ^ ((1 - s) / (μ : ℂ))) := by
    dsimp only [z_prod]
    rw [Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg hz₁.le _) (Real.rpow_nonneg hz₂.le _),
      ← Complex.cpow_mul_ofReal_nonneg hz₁.le,
      ← Complex.cpow_mul_ofReal_nonneg hz₂.le]
    congr 1
    · congr 1; push_cast; field_simp [hσ_ne, hμ_ne]; ring
    · congr 1; push_cast; field_simp [hσ_ne, hμ_ne]; ring
  have hconst_eq : C * ((1 / (μ * σ) : ℝ) : ℂ) = hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ := by
    dsimp only [C]
    push_cast
    field_simp [hσ_ne, hμ_ne]
  have harg_div : -(s - 1) / ((μ * σ : ℝ) : ℂ) = -((s - 1) / ((μ * σ : ℝ) : ℂ)) :=
    neg_div _ _
  calc C * (((1 / (μ * σ) : ℝ) : ℂ) * ((z_prod : ℂ) ^ (-(s - 1) / ((μ * σ : ℝ) : ℂ))) *
        hatIKernel P_prod (-(s - 1) / ((μ * σ : ℝ) : ℂ)))
      = (C * ((1 / (μ * σ) : ℝ) : ℂ)) * ((z_prod : ℂ) ^ (-(s - 1) / ((μ * σ : ℝ) : ℂ))) *
          hatIKernel (P₁.prodParams P₂ hσ hμ s₁ s₂) (-((s - 1) / ((μ * σ : ℝ) : ℂ))) := by
          rw [harg_div]; ring
    _ = _ := by rw [hconst_eq, hz_eq, hatIKernel_prodParams_neg]; ring

/-- **Theorem 1 (`\label{productrv1}`, eq. `(29)`)**: if $X_1$ and $X_2$ are independent
$\hat{I}$-function variates with densities `hatIPDF P₁ c₁ σ z₁ s₁` and
`hatIPDF P₂ c₂ μ z₂ s₂`, then $Y = X_1 X_2$ has probability density function
$$g(y) = \frac{\sigma \mu}{y} \phi_1(s_1) \phi_2(s_2)
  \hat{I}_{p_1+p_2, q_1+q_2}^{m_1+m_2, n_1+n_2}\!\left[z_1^\mu z_2^\sigma y^{\mu\sigma}
  \;\middle|\; \text{prodParams}\right]$$
on $(0, \infty)$. -/
theorem pdf_mul_eq_hatIPDF {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {X₁ X₂ : Ω → ℝ} (hIndep : IndepFun X₁ X₂ ℙ)
    {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {c₁ c₂ σ μ z₁ z₂ s₁ s₂ c₀ c_prod : ℝ}
    (hc₁ : P₁.IsValidAbscissa c₁) (hc₂ : P₂.IsValidAbscissa c₂)
    (hσ : 0 < σ) (hμ : 0 < μ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hX₁ : IsHatIDistributed ℙ X₁ P₁ c₁ σ z₁ s₁)
    (hX₂ : IsHatIDistributed ℙ X₂ P₂ c₂ μ z₂ s₂)
    (hc₀₁ : (P₁.scaleDiv hσ).IsValidAbscissa (s₁ - 1 + c₀))
    (hc₀₂ : (P₂.scaleDiv hμ).IsValidAbscissa (s₂ - 1 + c₀))
    (hc_prod : (P₁.prodParams P₂ hσ hμ s₁ s₂).IsValidAbscissa c_prod)
    (hs_prod : ((P₁.prodParams P₂ hσ hμ s₁ s₂).scaleDiv (mul_pos hμ hσ)).IsValidAbscissa
      (c₀ - 1))
    (hreal_prod : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
          (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).im = 0)
    (hconv_cont : ContinuousOn (hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂) (Ioi 0)) :
    HasPDF (X₁ * X₂) ℙ volume ∧
      pdf (X₁ * X₂) ℙ volume =ᵐ[volume]
        fun y : ℝ ↦
          ENNReal.ofReal (if 0 < y then
            (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
              hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
                (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).re
          else 0) := by
  obtain ⟨hpdf_mul, hpdf_ae⟩ := map_mul_eq_withDensity hIndep hX₁ hX₂
  refine ⟨hpdf_mul, ?_⟩
  let g_target : ℝ → ℝ := fun y : ℝ ↦
    if 0 < y then
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
          (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).re
    else 0
  have hP_prod : (P₁.prodParams P₂ hσ hμ s₁ s₂).IsHatI :=
    (hP₁.shift _ |>.scaleDiv _).concat (hP₂.shift _ |>.scaleDiv _)
  have hdelta_prod : 0 < (P₁.prodParams P₂ hσ hμ s₁ s₂).delta :=
    delta_prodParams hP₁ hP₂ hdelta₁ hdelta₂ hσ hμ s₁ s₂
  have hg_cont : ContinuousOn g_target (Ioi 0) := by
    have hz_prod : 0 < z₁ ^ μ * z₂ ^ σ :=
      mul_pos (Real.rpow_pos_of_pos hz₁ _) (Real.rpow_pos_of_pos hz₂ _)
    have hhat_cont : ContinuousOn (hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod) (Ioi 0) :=
      continuousOn_hatIFunction hP_prod hdelta_prod hc_prod
    have hcomp : ContinuousOn
        (fun y : ℝ ↦ hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
          (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))) (Ioi 0) :=
      hhat_cont.comp
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (ne_of_gt hy)))
        (fun _ hy ↦ mul_pos hz_prod (Real.rpow_pos_of_pos hy _))
    have hprod_c : ContinuousOn
        (fun y : ℝ ↦ (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
          hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
            (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).re) (Ioi 0) :=
      Complex.continuous_re.comp_continuousOn
        ((((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun _ hy ↦ ne_of_gt hy)).mul
          continuousOn_const).mul continuousOn_const).mul hcomp)
    exact hprod_c.congr fun y hy ↦ by
      have hy0 : 0 < y := hy
      simp [g_target, hy0]
  have hg_cast : (fun y : ℝ ↦ ((g_target y : ℝ) : ℂ)) =
      fun y : ℝ ↦
        if 0 < y then
          ((((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
            hatIFunction (P₁.prodParams P₂ hσ hμ s₁ s₂) c_prod
              (z₁ ^ μ * z₂ ^ σ * y ^ (μ * σ))).re : ℂ)
        else 0 := by
    ext y; by_cases hy : 0 < y <;> simp [g_target, hy]
  have hm_eq : ∀ t : ℝ,
      mellin (fun y : ℝ ↦ ((hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℂ))
        ((c₀ : ℂ) + (t : ℂ) * Complex.I) =
      mellin (fun y : ℝ ↦ ((g_target y : ℝ) : ℂ)) ((c₀ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    let s : ℂ := (c₀ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = c₀ := by simp [s]
    have hm_conv := (hasMellin_hatIMulConv hP₁ hP₂ hdelta₁ hdelta₂ hc₁ hc₂ hσ hμ hz₁ hz₂
      hX₁.complex_im_zero hX₂.complex_im_zero hX₁.pdf_nonneg hX₂.pdf_nonneg
      (by rwa [hs_re]) (by rwa [hs_re])).2
    have hm_targ := (mellin_prodTarget hP₁ hP₂ hdelta₁ hdelta₂ hc₁ hc₂ hσ hμ hz₁ hz₂
      hX₁.complex_im_zero hX₂.complex_im_zero hc_prod hreal_prod
      (by rwa [hs_re]) (by rwa [hs_re]) (by rwa [hs_re])).2
    rw [hm_conv, hg_cast, hm_targ]
  have hm_conv_c0 : MellinConvergent
      (fun y : ℝ ↦ ((hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℂ)) (c₀ : ℂ) :=
    (hasMellin_hatIMulConv hP₁ hP₂ hdelta₁ hdelta₂ hc₁ hc₂ hσ hμ hz₁ hz₂
      hX₁.complex_im_zero hX₂.complex_im_zero hX₁.pdf_nonneg hX₂.pdf_nonneg
      (by simpa using hc₀₁) (by simpa using hc₀₂)).1
  have hm_targ_c0 : MellinConvergent (fun y : ℝ ↦ ((g_target y : ℝ) : ℂ)) (c₀ : ℂ) := by
    rw [hg_cast]
    exact (mellin_prodTarget hP₁ hP₂ hdelta₁ hdelta₂ hc₁ hc₂ hσ hμ hz₁ hz₂
      hX₁.complex_im_zero hX₂.complex_im_zero hc_prod hreal_prod
      (by simpa using hc₀₁) (by simpa using hc₀₂) (by simpa using hs_prod)).1
  have heq_Ioi : EqOn (hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂) g_target (Ioi 0) := by
    have heq_c := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hm_conv_c0 hm_targ_c0
      (Complex.continuous_ofReal.comp_continuousOn hconv_cont)
      (Complex.continuous_ofReal.comp_continuousOn hg_cont)
      hm_eq
    intro y hy
    exact Complex.ofReal_injective (heq_c hy)
  refine hpdf_ae.trans (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : 0 < y
  · change ENNReal.ofReal (hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y) = ENNReal.ofReal (g_target y)
    rw [heq_Ioi hy]
  · simp [hy]

/-! ### Theorem 2: Distribution of the Quotient $Y = X_1 / X_2$ (Eq. `(34)`) -/

/-- Parameter-bundle identity linking `prodParams` of `(P₁, P₂.reflect)` at `(s₁, -s₂)` to
`quotParams` of `(P₁, P₂)` at `(s₁, s₂)`. -/
theorem prodParams_reflect_eq_quotParams {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    P₁.prodParams P₂.reflect hσ hμ s₁ (-s₂) = P₁.quotParams P₂ hσ hμ s₁ s₂ := by
  rw [RathieParams.prodParams_def, RathieParams.quotParams_def]
  congr 1
  ext j <;> simp <;> ring

/-- **Theorem 2 (`\label{quotientrv1}`, eq. `(34)`)**: if $X_1$ and $X_2$ are independent
$\hat{I}$-function variates with densities `hatIPDF P₁ c₁ σ z₁ s₁` and
`hatIPDF P₂ c₂ μ z₂ s₂`, then the quotient $Y = X_1 / X_2$ has probability density function
$$g(y) = \frac{\sigma \mu}{y} \phi_1(s_1) \phi_2(s_2)
  \hat{I}_{p_1+q_2, q_1+p_2}^{m_1+n_2, n_1+m_2}\!\left[z_1^\mu z_2^{-\sigma} y^{\mu\sigma}
  \;\middle|\; \text{quotParams}\right]$$
on $(0, \infty)$. -/
theorem pdf_div_eq_hatIPDF {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {X₁ X₂ : Ω → ℝ} (hIndep : IndepFun X₁ X₂ ℙ)
    {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {c₁ c₂ σ μ z₁ z₂ s₁ s₂ c₀ c_quot : ℝ}
    (hc₁ : P₁.IsValidAbscissa c₁) (hc₂ : P₂.IsValidAbscissa c₂)
    (hσ : 0 < σ) (hμ : 0 < μ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hX₁ : IsHatIDistributed ℙ X₁ P₁ c₁ σ z₁ s₁)
    (hX₂ : IsHatIDistributed ℙ X₂ P₂ c₂ μ z₂ s₂)
    (hc₀₁ : (P₁.scaleDiv hσ).IsValidAbscissa (s₁ - 1 + c₀))
    (hc₀₂ : (P₂.reflect.scaleDiv hμ).IsValidAbscissa (-s₂ - 1 + c₀))
    (hc_quot : (P₁.quotParams P₂ hσ hμ s₁ s₂).IsValidAbscissa c_quot)
    (hs_quot : ((P₁.quotParams P₂ hσ hμ s₁ s₂).scaleDiv (mul_pos hμ hσ)).IsValidAbscissa
      (c₀ - 1))
    (hreal_quot : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
        hatIFunction (P₁.quotParams P₂ hσ hμ s₁ s₂) c_quot
          (z₁ ^ μ * z₂ ^ (-σ) * y ^ (μ * σ))).im = 0)
    (hconv_cont : ContinuousOn (hatIMulConv P₁ P₂.reflect c₁ (-c₂) σ μ z₁ z₂⁻¹ s₁ (-s₂)) (Ioi 0)) :
    HasPDF (X₁ / X₂) ℙ volume ∧
      pdf (X₁ / X₂) ℙ volume =ᵐ[volume]
        fun y : ℝ ↦
          ENNReal.ofReal (if 0 < y then
            (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂ μ s₂ *
              hatIFunction (P₁.quotParams P₂ hσ hμ s₁ s₂) c_quot
                (z₁ ^ μ * z₂ ^ (-σ) * y ^ (μ * σ))).re
          else 0) := by
  have hX₂_inv : IsHatIDistributed ℙ X₂⁻¹ P₂.reflect (-c₂) μ z₂⁻¹ (-s₂) :=
    isHatIDistributed_inv hP₂ hz₂ hX₂
  have hIndep_inv : IndepFun X₁ X₂⁻¹ ℙ := hIndep.comp measurable_id measurable_inv
  have hdelta₂_refl : 0 < P₂.reflect.delta := by
    rw [P₂.reflect.delta_eq_hatIDelta hP₂.reflect]
    rw [P₂.delta_eq_hatIDelta hP₂] at hdelta₂
    simp only [RathieParams.reflect_f, RathieParams.reflect_B, RathieParams.reflect_e,
      RathieParams.reflect_A]
    linarith [hdelta₂]
  have hc₂_refl : P₂.reflect.IsValidAbscissa (-c₂) := validAbscissa_reflect hc₂
  have hparam_eq := prodParams_reflect_eq_quotParams P₁ P₂ hσ hμ s₁ s₂
  have hphi₂_eq : hatIPhi P₂.reflect μ (-s₂) = hatIPhi P₂ μ s₂ := by
    rw [hatIPhi_eq_inv_hatIKernel_neg hP₂.reflect, hatIPhi_eq_inv_hatIKernel_neg hP₂]
    congr 1
    have hu : -(((-s₂ / μ : ℝ) : ℂ)) = ((s₂ / μ : ℝ) : ℂ) := by push_cast; ring
    rw [hu, hatIKernel_reflect]
    congr 1
    ext j <;> simp
  have hz₂_pow : (z₂⁻¹) ^ σ = z₂ ^ (-σ) := by
    rw [Real.inv_rpow hz₂.le, Real.rpow_neg hz₂.le]
  have hreal_prod : ∀ y : ℝ, 0 < y →
      (((σ * μ / y : ℝ) : ℂ) * hatIPhi P₁ σ s₁ * hatIPhi P₂.reflect μ (-s₂) *
        hatIFunction (P₁.prodParams P₂.reflect hσ hμ s₁ (-s₂)) c_quot
          (z₁ ^ μ * (z₂⁻¹) ^ σ * y ^ (μ * σ))).im = 0 := by
    intro y hy
    rw [hparam_eq, hphi₂_eq, hz₂_pow]
    exact hreal_quot y hy
  have hthm1 := pdf_mul_eq_hatIPDF hIndep_inv hP₁ hP₂.reflect hdelta₁ hdelta₂_refl
    hc₁ hc₂_refl hσ hμ hz₁ (inv_pos.mpr hz₂) hX₁ hX₂_inv hc₀₁ hc₀₂
    (by rwa [hparam_eq]) (by rwa [hparam_eq]) hreal_prod hconv_cont
  have hdiv_eq : X₁ / X₂ = X₁ * X₂⁻¹ := div_eq_mul_inv X₁ X₂
  rw [hdiv_eq]
  refine ⟨hthm1.1, hthm1.2.trans (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, hparam_eq, hphi₂_eq, hz₂_pow]
  · simp [hy]

end ProductQuotient

end

end Papers.arxiv_2407_14554
