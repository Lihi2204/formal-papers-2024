module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16441.TwoTurnKernel

/-!
# Gateway Kernel $K_{\mathrm{G}}$, Survival Laws, Scaling, and Breakpoints (Section 5.1)

This module builds on `Papers.«arxiv-2411.16441».TwoTurnKernel` to formalize:
1. **Gateway Kernel `gatewayKernelK` ($K_{\mathrm{G}}$, `eq:KG`)**: nonnegativity, upper bound,
   joint measurability, intensity-integral bridge `ofReal_gatewayKernelK_eq_lintegral`, and outer
   Mecke integral evaluation `lintegral_hitBox_nearestGateway_eq`.
2. **Survival and CDF Formulas (`eq:SG`, `eq:FE`)**: `nearestGatewaySurvival`, `nearestGatewayCDF`,
   `euclideanPalmSurvival`, and `euclideanPalmCDF`, with edge cases at $t = 0$, $\lambda = 0$, and
   $\mu = 0$.
3. **Remark 5.3 (`rem:gateway-scaling`)**: `gatewayUnionLength_scale`, `gatewayKernelK_scale`,
   `nearestGatewaySurvival_scale`, `nearestGatewaySurvival_eq_dimless`, `nearestGatewayCDF_scale`,
   and `nearestGatewayCDF_eq_dimless`.
4. **Remark 5.4 (`rem:gateway-computation`)**: `gatewayUnionLength_dimless_support`,
   `gatewayActiveSet`, `gatewayActiveSet_subset_Icc`, `gatewayBreakpoints`,
   `gatewayActiveSet_eq_intervals`, and `gatewayActiveSet_frontier_subset_breakpoints`.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Gateway Kernel $K_{\mathrm{G}}$ (`eq:KG`) and Intensity Bridges -/

/-- The finite integral kernel $K_{\mathrm{G}}(t; s, \gamma)$ (`arXiv:2411.16441v3`, eq. `eq:KG`):
$K_{\mathrm{G}}(t; s, \gamma) = \int_0^\pi \int_{|p| \ge s\sin\alpha}
\bigl[1 - \exp(-\mu\,\ell_{\mathrm{G}}(t; p, \alpha, s, \gamma))\bigr]\,
\mathrm{d}p\,\mathrm{d}\alpha$. -/
noncomputable def gatewayKernelK (mu t s γ : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..π,
    ∫ p in {p : ℝ | s * sin α ≤ |p|}, (1 - exp (-mu * gatewayUnionLength t p α s γ))

theorem gatewayKernelK_def (mu t s γ : ℝ) :
    gatewayKernelK mu t s γ =
      ∫ α in (0 : ℝ)..π,
        ∫ p in {p : ℝ | s * sin α ≤ |p|}, (1 - exp (-mu * gatewayUnionLength t p α s γ)) := by
  unfold gatewayKernelK; rfl

@[simp]
theorem gatewayKernelK_mu_zero (t s γ : ℝ) : gatewayKernelK 0 t s γ = 0 := by
  simp [gatewayKernelK]

theorem gatewayKernelK_nonneg {mu : ℝ} (hmu : 0 ≤ mu) (t s γ : ℝ) :
    0 ≤ gatewayKernelK mu t s γ := by
  rw [gatewayKernelK_def, intervalIntegral.integral_of_le pi_pos.le]
  refine setIntegral_nonneg measurableSet_Ioc fun α _ ↦
    setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable) fun p _ ↦ ?_
  linarith [exp_le_one_iff.mpr (show -mu * gatewayUnionLength t p α s γ ≤ 0 by
    nlinarith [gatewayUnionLength_nonneg t p α s γ])]

private theorem gatewayIntegrand_indicator_eq {mu t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (α γ p : ℝ) :
    ({p : ℝ | s * sin α ≤ |p|}).indicator
        (fun p ↦ 1 - exp (-mu * gatewayUnionLength t p α s γ)) p =
      ({p : ℝ | s * sin α ≤ |p|} ∩ Icc (-t) t).indicator
        (fun p ↦ 1 - exp (-mu * gatewayUnionLength t p α s γ)) p := by
  by_cases hp1 : s * sin α ≤ |p|
  · by_cases hp2 : p ∈ Icc (-t) t
    · simp [hp1, hp2]
    · have hgt : t < |p| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hp2
        rcases hp2 with hlt | hlt
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs p)
        · exact lt_of_lt_of_le hlt (le_abs_self p)
      simp [hp1, hp2, gatewayUnionLength_eq_zero_of_abs_gt (α := α) (γ := γ) hs hst hgt]
  · simp [hp1]

private theorem integrableOn_gatewayIntegrand_p {mu t s : ℝ} (hmu : 0 ≤ mu)
    (hs : 0 ≤ s) (hst : s ≤ t) (α γ : ℝ) :
    IntegrableOn (fun p : ℝ ↦ 1 - exp (-mu * gatewayUnionLength t p α s γ))
      {p : ℝ | s * sin α ≤ |p|} volume := by
  have hm : Measurable fun p : ℝ ↦ 1 - exp (-mu * gatewayUnionLength t p α s γ) :=
    measurable_const.sub (((measurable_gatewayUnionLength.comp
      (measurable_const.prodMk (measurable_id.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_const))))).const_mul
          (-mu)).exp)
  have hmeas_dom : MeasurableSet {p : ℝ | s * sin α ≤ |p|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hsupp : IntegrableOn (fun p : ℝ ↦ 1 - exp (-mu * gatewayUnionLength t p α s γ))
      ({p : ℝ | s * sin α ≤ |p|} ∩ Icc (-t) t) volume := by
    refine IntegrableOn.of_bound
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
      hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    have hle := exp_le_one_iff.mpr (show -mu * gatewayUnionLength t p α s γ ≤ 0 by
      nlinarith [gatewayUnionLength_nonneg t p α s γ])
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [exp_pos (-mu * gatewayUnionLength t p α s γ)]
  rw [← integrable_indicator_iff hmeas_dom]
  rw [← integrable_indicator_iff (hmeas_dom.inter measurableSet_Icc)] at hsupp
  exact hsupp.congr (ae_of_all _ fun p ↦ (gatewayIntegrand_indicator_eq hs hst α γ p).symm)

private theorem gatewayKernelK_inner_le {mu t s : ℝ} (hmu : 0 ≤ mu)
    (hs : 0 ≤ s) (hst : s ≤ t) (α γ : ℝ) :
    (∫ p in {p : ℝ | s * sin α ≤ |p|}, (1 - exp (-mu * gatewayUnionLength t p α s γ))) ≤ 2 * t := by
  have ht : 0 ≤ t := hs.trans hst
  have hmeas_dom : MeasurableSet {p : ℝ | s * sin α ≤ |p|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [← integral_indicator hmeas_dom,
    show (fun p ↦ ({p : ℝ | s * sin α ≤ |p|}).indicator
      (fun p ↦ 1 - exp (-mu * gatewayUnionLength t p α s γ)) p) =
      ({p : ℝ | s * sin α ≤ |p|} ∩ Icc (-t) t).indicator
        (fun p ↦ 1 - exp (-mu * gatewayUnionLength t p α s γ)) from
      funext (gatewayIntegrand_indicator_eq hs hst α γ),
    integral_indicator (hmeas_dom.inter measurableSet_Icc)]
  have hint1 := (integrableOn_gatewayIntegrand_p hmu hs hst α γ).mono_set
    (inter_subset_left (t := Icc (-t) t))
  have hfin : volume ({p : ℝ | s * sin α ≤ |p|} ∩ Icc (-t) t) < ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  have hle1 := setIntegral_mono_on hint1 (integrableOn_const (C := (1 : ℝ)) hfin.ne)
    (hmeas_dom.inter measurableSet_Icc) fun p _ ↦ by
      linarith [exp_pos (-mu * gatewayUnionLength t p α s γ)]
  rw [setIntegral_const, smul_eq_mul, mul_one] at hle1
  exact hle1.trans ((measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans_eq (by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring))

private theorem integrableOn_gatewayKernelK_inner {mu t s : ℝ} (hmu : 0 ≤ mu)
    (hs : 0 ≤ s) (hst : s ≤ t) (γ : ℝ) :
    IntegrableOn
      (fun α : ℝ ↦ ∫ p in {p : ℝ | s * sin α ≤ |p|},
        (1 - exp (-mu * gatewayUnionLength t p α s γ))) (Ioc 0 π) volume := by
  let F : ℝ × ℝ → ℝ := fun q ↦
    if s * sin q.1 ≤ |q.2| then 1 - exp (-mu * gatewayUnionLength t q.2 q.1 s γ) else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      (measurable_const.sub (((measurable_gatewayUnionLength.comp
        (measurable_const.prodMk (measurable_snd.prodMk
          (measurable_fst.prodMk (measurable_const.prodMk measurable_const))))).const_mul
            (-mu)).exp))
      measurable_const
  have hsm : StronglyMeasurable fun α : ℝ ↦
      ∫ p in {p : ℝ | s * sin α ≤ |p|}, (1 - exp (-mu * gatewayUnionLength t p α s γ)) := by
    have heq : (fun α : ℝ ↦ ∫ p in {p : ℝ | s * sin α ≤ |p|},
        (1 - exp (-mu * gatewayUnionLength t p α s γ))) = fun α ↦ ∫ p : ℝ, F (α, p) := by
      funext α
      rw [← integral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]; rfl
    rw [heq]; exact hF_meas.stronglyMeasurable.integral_prod_right'
  refine IntegrableOn.of_bound measure_Ioc_lt_top hsm.aestronglyMeasurable (2 * t)
    (ae_of_all _ fun α ↦ ?_)
  have hnn : 0 ≤ ∫ p in {p : ℝ | s * sin α ≤ |p|},
      (1 - exp (-mu * gatewayUnionLength t p α s γ)) :=
    setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable) fun p _ ↦ by
      linarith [exp_le_one_iff.mpr (show -mu * gatewayUnionLength t p α s γ ≤ 0 by
        nlinarith [gatewayUnionLength_nonneg t p α s γ])]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact gatewayKernelK_inner_le hmu hs hst α γ

theorem gatewayKernelK_le {mu t s : ℝ} (hmu : 0 ≤ mu) (hs : 0 ≤ s) (hst : s ≤ t) (γ : ℝ) :
    gatewayKernelK mu t s γ ≤ 2 * π * t := by
  rw [gatewayKernelK_def, intervalIntegral.integral_of_le pi_pos.le]
  calc
    (∫ α in Ioc (0 : ℝ) π, ∫ p in {p : ℝ | s * sin α ≤ |p|},
        (1 - exp (-mu * gatewayUnionLength t p α s γ)))
      ≤ ∫ _ in Ioc (0 : ℝ) π, (2 * t) :=
        setIntegral_mono_on (integrableOn_gatewayKernelK_inner hmu hs hst γ)
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
          fun α _ ↦ gatewayKernelK_inner_le hmu hs hst α γ
    _ = 2 * π * t := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal pi_pos.le]; ring

theorem stronglyMeasurable_gatewayKernelK (mu t : ℝ) :
    StronglyMeasurable fun x : ℝ × ℝ ↦ gatewayKernelK mu t x.1 x.2 := by
  let F : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun q ↦
    if q.1.1.1 * sin q.1.2 ≤ |q.2| then
      1 - exp (-mu * gatewayUnionLength t q.2 q.1.2 q.1.1.1 q.1.1.2)
    else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      (measurable_const.sub (((measurable_gatewayUnionLength.comp
        (measurable_const.prodMk (measurable_snd.prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
              (measurable_snd.comp (measurable_fst.comp measurable_fst)))))))).const_mul
                (-mu)).exp))
      measurable_const
  have heq : (fun x : ℝ × ℝ ↦ gatewayKernelK mu t x.1 x.2) =
      fun x : ℝ × ℝ ↦ ∫ α in Ioc (0 : ℝ) π, ∫ r : ℝ, F ((x, α), r) := by
    funext ⟨s, γ⟩
    rw [gatewayKernelK_def, intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun α _ ↦ ?_
    rw [← integral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]; rfl
  rw [heq]; exact hF_meas.stronglyMeasurable.integral_prod_right'.integral_prod_right'

/-- Bridge connecting `ENNReal.ofReal (lam * gatewayKernelK mu t s γ)` to the Lebesgue integral
over `[0, π) × ℝ` with respect to `def1PlpIntensity lam`. -/
theorem ofReal_gatewayKernelK_eq_lintegral {lam mu t s : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hs : 0 ≤ s) (hst : s ≤ t) (γ : ℝ) :
    ENNReal.ofReal (lam * gatewayKernelK mu t s γ) =
      ∫⁻ q : ℝ × ℝ,
        (if s * sin q.1 ≤ |q.2| then
          1 - (ENNReal.expNeg (ENNReal.ofReal (mu * gatewayUnionLength t q.2 q.1 s γ)) : ℝ≥0∞)
        else 0) ∂(def1PlpIntensity lam) := by
  rw [def1PlpIntensity_def, lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hlam]
  congr 1
  have hm : Measurable fun q : ℝ × ℝ ↦
      if s * sin q.1 ≤ |q.2| then
        1 - (ENNReal.expNeg (ENNReal.ofReal (mu * gatewayUnionLength t q.2 q.1 s γ)) : ℝ≥0∞)
      else 0 := by
    have hlen : Measurable fun q : ℝ × ℝ ↦ gatewayUnionLength t q.2 q.1 s γ :=
      measurable_gatewayUnionLength.comp
        (measurable_const.prodMk (measurable_snd.prodMk
          (measurable_fst.prodMk (measurable_const.prodMk measurable_const))))
    refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) ?_ measurable_const
    have hof : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (mu * gatewayUnionLength t q.2 q.1 s γ) :=
      (hlen.const_mul mu).ennreal_ofReal
    exact measurable_const.sub
      (ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hof))
  rw [lintegral_prod _ hm.aemeasurable, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hinner : ∀ α : ℝ,
      (∫⁻ p : ℝ,
        (if s * sin α ≤ |p| then
          1 - (ENNReal.expNeg (ENNReal.ofReal (mu * gatewayUnionLength t p α s γ)) : ℝ≥0∞)
        else 0)) =
      ENNReal.ofReal (∫ p in {p : ℝ | s * sin α ≤ |p|},
        (1 - exp (-mu * gatewayUnionLength t p α s γ))) := fun α ↦ by
    have hmeas_dom : MeasurableSet {p : ℝ | s * sin α ≤ |p|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_gatewayIntegrand_p hmu hs hst α γ)]
    · rw [← lintegral_indicator hmeas_dom]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : s * sin α ≤ |p|
      · simp only [hp, ↓reduceIte, mem_ofPred_eq, indicator_of_mem]
        have hnn := mul_nonneg hmu (gatewayUnionLength_nonneg t p α s γ)
        have hcoe : ENNReal.ofReal (mu * gatewayUnionLength t p α s γ) =
            (((mu * gatewayUnionLength t p α s γ).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
        rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ hnn,
          show -(mu * gatewayUnionLength t p α s γ) = -mu * gatewayUnionLength t p α s γ by ring,
          ← ENNReal.ofReal_one,
          show (((exp (-mu * gatewayUnionLength t p α s γ)).toNNReal : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal (exp (-mu * gatewayUnionLength t p α s γ)) from rfl,
          ← ENNReal.ofReal_sub _ (exp_pos _).le]
      · simp [hp]
    · filter_upwards with p
      change (0 : ℝ) ≤ 1 - exp (-mu * gatewayUnionLength t p α s γ)
      linarith [exp_le_one_iff.mpr (show -mu * gatewayUnionLength t p α s γ ≤ 0 by
        nlinarith [gatewayUnionLength_nonneg t p α s γ])]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_gatewayKernelK_inner hmu hs hst γ)
      (ae_of_all _ fun α ↦ setIntegral_nonneg
        (measurableSet_le measurable_const continuous_abs.measurable) fun p _ ↦ by
          linarith [exp_le_one_iff.mpr (show -mu * gatewayUnionLength t p α s γ ≤ 0 by
            nlinarith [gatewayUnionLength_nonneg t p α s γ])]),
    ← intervalIntegral.integral_of_le pi_pos.le, gatewayKernelK_def]

private theorem lintegral_hitBox_polar_eq {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    {φ : ℝ × ℝ → ℝ} (hφ_sm : StronglyMeasurable φ)
    (hφ_nn : ∀ p, 0 ≤ φ p) (hφ_bd : ∀ s γ, 0 ≤ s → s ≤ t → φ (s, γ) ≤ 1) :
    (∫⁻ q in hitBox t,
      ENNReal.ofReal (φ (|xAxisIntersectionCoord q.1 q.2|, (toPaperParam q).1))
      ∂def1PlpIntensity lam) =
    ENNReal.ofReal (∫ s in (0 : ℝ)..t, 2 * lam * ∫ γ in (0 : ℝ)..π, φ (s, γ) * sin γ) := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 ∈ Ioo 0 π ∧ |p.2| ≤ t * sin p.1 then ENNReal.ofReal (φ (|p.2| / sin p.1, p.1)) else 0
  have hF_meas : Measurable F :=
    Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter
      (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ ↦ |p.2|)
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ t * sin p.1)).measurableSet)
      ((hφ_sm.measurable.comp ((continuous_abs.measurable.comp measurable_snd |>.div
        (continuous_sin.measurable.comp measurable_fst)).prodMk measurable_fst)).ennreal_ofReal)
      measurable_const
  have hmap_eq :
      (∫⁻ q in hitBox t,
        ENNReal.ofReal (φ (|xAxisIntersectionCoord q.1 q.2|, (toPaperParam q).1))
        ∂def1PlpIntensity lam) = ∫⁻ p, F p ∂def1PlpIntensity lam := by
    conv_rhs => rw [← map_toPaperParam_def1PlpIntensity lam,
      lintegral_map hF_meas measurable_toPaperParam]
    rw [← lintegral_indicator (measurableSet_hitBox t)]
    refine lintegral_congr_ae ?_
    have h1 : ∀ᵐ q ∂def1PlpIntensity lam, q.1 ∈ Ico 0 π := by
      rw [ae_iff, def1PlpIntensity_def]
      refine measure_mono_null (t := (Ico (0 : ℝ) π)ᶜ ×ˢ (univ : Set ℝ))
        (fun q hq ↦ ⟨hq, mem_univ _⟩) ?_
      rw [smul_apply, smul_eq_mul, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty,
        zero_mul, mul_zero]
    have h2 : ∀ᵐ q ∂def1PlpIntensity lam, q.1 ≠ π / 2 := by
      rw [ae_iff, def1PlpIntensity_def]
      refine measure_mono_null (t := ({π / 2} : Set ℝ) ×ˢ (univ : Set ℝ))
        (fun q hq ↦ ⟨by simpa using hq, mem_univ _⟩) ?_
      rw [smul_apply, smul_eq_mul, Measure.prod_prod,
        Measure.restrict_apply (measurableSet_singleton _)]
      have h0 : (volume : Measure ℝ) ({π / 2} ∩ Ico 0 π) = 0 :=
        measure_mono_null inter_subset_left (by simp)
      rw [h0, zero_mul, mul_zero]
    filter_upwards [h1, h2] with q hq1 hq2
    have hγ := toPaperParam_fst_mem_Ioo hq1 hq2
    have hsin_pos : 0 < sin (toPaperParam q).1 := sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
    have hcos_ne : cos q.1 ≠ 0 := by
      rw [← abs_pos, ← abs_sin_toPaperParam_fst, abs_of_pos hsin_pos]; exact hsin_pos
    have hhit_iff : q ∈ hitBox t ↔
        (toPaperParam q).1 ∈ Ioo 0 π ∧ |(toPaperParam q).2| ≤ t * sin (toPaperParam q).1 := by
      simp only [mem_hitBox_iff, hq1, hγ, true_and, abs_toPaperParam_snd,
        ← abs_sin_toPaperParam_fst, abs_of_pos hsin_pos]
      exact and_iff_right hcos_ne
    have hx_eq : |xAxisIntersectionCoord q.1 q.2| =
        |(toPaperParam q).2| / sin (toPaperParam q).1 := by
      rw [xAxisIntersectionCoord_eq_toPaperParam, abs_div, abs_neg, abs_of_pos hsin_pos]
    by_cases hq : q ∈ hitBox t
    · rw [indicator_of_mem hq]; dsimp only [F]
      simp only [hhit_iff.mp hq, and_self, ↓reduceIte, hx_eq]
    · rw [indicator_of_notMem hq]; dsimp only [F]; simp only [mt hhit_iff.mpr hq, ↓reduceIte]
  rw [hmap_eq, def1PlpIntensity_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_prod _ hF_meas.aemeasurable,
    Measure.restrict_congr_set (Ico_ae_eq_Ioc.trans Ioo_ae_eq_Ioc.symm)]
  have hinner : ∀ γ ∈ Ioo (0 : ℝ) π,
      (∫⁻ p : ℝ, F (γ, p)) = ENNReal.ofReal (2 * sin γ * ∫ s in (0 : ℝ)..t, φ (s, γ)) := by
    intro γ hγ
    have hsin_pos : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
    have htsin_nn : 0 ≤ t * sin γ := mul_nonneg ht hsin_pos.le
    have hset : (∫⁻ p : ℝ, F (γ, p)) =
        ∫⁻ p in Icc (-(t * sin γ)) (t * sin γ), ENNReal.ofReal (φ (|p| / sin γ, γ)) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun p ↦ ?_
      dsimp only [F]
      by_cases hp : |p| ≤ t * sin γ
      · simp [hγ, hp, abs_le.mp hp]
      · simp [hγ, hp, show p ∉ Icc (-(t * sin γ)) (t * sin γ) from fun h ↦ hp (abs_le.mpr h)]
    rw [hset]
    have hsm_p : StronglyMeasurable fun p : ℝ ↦ φ (|p| / sin γ, γ) :=
      hφ_sm.comp_measurable
        ((continuous_abs.measurable.div_const (sin γ)).prodMk measurable_const)
    have hint_p : IntegrableOn (fun p : ℝ ↦ φ (|p| / sin γ, γ))
        (Icc (-(t * sin γ)) (t * sin γ)) volume := by
      refine IntegrableOn.of_bound measure_Icc_lt_top hsm_p.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
      have hb := hφ_bd (|p| / sin γ) γ (by positivity) ((div_le_iff₀ hsin_pos).mpr (abs_le.mpr hp))
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hb
    rw [← ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all _ fun _ ↦ hφ_nn _),
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -(t * sin γ) ≤ t * sin γ)]
    congr 1
    have hint_l : IntervalIntegrable (fun p : ℝ ↦ φ (|p| / sin γ, γ)) volume (-(t * sin γ)) 0 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hint_p.mono_set (Icc_subset_Icc_right htsin_nn))
    have hint_r : IntervalIntegrable (fun p : ℝ ↦ φ (|p| / sin γ, γ)) volume 0 (t * sin γ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htsin_nn).mpr
        (hint_p.mono_set (Icc_subset_Icc_left (by linarith)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
    have heven := intervalIntegral.integral_comp_neg (a := -(t * sin γ)) (b := 0)
      (fun p : ℝ ↦ φ (|p| / sin γ, γ))
    simp only [abs_neg, neg_zero, neg_neg] at heven
    rw [heven, ← two_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := t) (c := sin γ)
      (fun p : ℝ ↦ φ (|p| / sin γ, γ)) hsin_pos.ne'
    simp only [zero_mul, smul_eq_mul] at hcomp
    have hcongr_s :
        (∫ s in (0 : ℝ)..t, φ (|s * sin γ| / sin γ, γ)) = ∫ s in (0 : ℝ)..t, φ (s, γ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rw [abs_of_nonneg (mul_nonneg hs.1 hsin_pos.le), mul_div_cancel_right₀ s hsin_pos.ne']
    rw [hcongr_s] at hcomp
    have hmul := congrArg (fun x ↦ sin γ * x) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hsin_pos.ne', one_mul] at hmul
    rw [← hmul]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ 2 * sin p.1 * φ (p.2, p.1))
      (Ioc (0 : ℝ) π ×ˢ Ioc (0 : ℝ) t) (volume.prod volume) := by
    have hsm_prod : StronglyMeasurable fun p : ℝ × ℝ ↦ 2 * sin p.1 * φ (p.2, p.1) :=
      (continuous_const.mul (continuous_sin.comp continuous_fst)).stronglyMeasurable.mul
        (hφ_sm.comp_measurable measurable_swap)
    refine IntegrableOn.of_bound
      (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
      hsm_prod.aestronglyMeasurable 2 ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hb := hφ_bd p.2 p.1 hp.2.1.le hp.2.2
    have hsin_nn : 0 ≤ sin p.1 := sin_nonneg_of_mem_Icc ⟨hp.1.1.le, hp.1.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hφ_nn (p.2, p.1)])]
    nlinarith [hb, sin_le_one p.1, hφ_nn (p.2, p.1)]
  have hprod_rest : Integrable (fun p : ℝ × ℝ ↦ 2 * sin p.1 * φ (p.2, p.1))
      ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioc 0 t))) := by
    rwa [Measure.prod_restrict]
  have hγ_int : IntegrableOn (fun γ : ℝ ↦ 2 * sin γ * ∫ s in (0 : ℝ)..t, φ (s, γ))
      (Ioo (0 : ℝ) π) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have heq_f : ∀ γ, (∫ s in Ioc (0 : ℝ) t, 2 * sin γ * φ (s, γ)) =
        2 * sin γ * ∫ s in (0 : ℝ)..t, φ (s, γ) := fun γ ↦ by
      rw [integral_const_mul, intervalIntegral.integral_of_le ht]
    simpa only [heq_f] using hprod_rest.integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal hγ_int ?_,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ENNReal.ofReal_mul hlam]
  · congr 1
    have hfub :
        (∫ γ in Ioc (0 : ℝ) π, ∫ s in Ioc (0 : ℝ) t, 2 * sin γ * φ (s, γ)) =
          ∫ s in Ioc (0 : ℝ) t, ∫ γ in Ioc (0 : ℝ) π, 2 * sin γ * φ (s, γ) :=
      integral_integral_swap hprod_rest
    have hL : (∫ γ in Ioc (0 : ℝ) π, 2 * sin γ * ∫ s in (0 : ℝ)..t, φ (s, γ)) =
        ∫ γ in Ioc (0 : ℝ) π, ∫ s in Ioc (0 : ℝ) t, 2 * sin γ * φ (s, γ) :=
      setIntegral_congr_fun measurableSet_Ioc fun γ _ ↦ by
        rw [integral_const_mul, intervalIntegral.integral_of_le ht]
    rw [hL, hfub, ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← intervalIntegral.integral_of_le pi_pos.le, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun γ _ ↦ by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with γ hγ
    exact mul_nonneg (by positivity [(sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).le])
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ hφ_nn _)

/-- Outer intensity integral over `hitBox t` in the Mecke derivation of `eq:SG`. -/
theorem lintegral_hitBox_nearestGateway_eq {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    (∫⁻ q in hitBox t,
      ENNReal.ofReal
        (exp (-2 * mu * (t - |xAxisIntersectionCoord q.1 q.2|)) *
          exp (-4 * lam * |xAxisIntersectionCoord q.1 q.2|) *
          exp (-lam * gatewayKernelK mu t |xAxisIntersectionCoord q.1 q.2| (toPaperParam q).1))
      ∂def1PlpIntensity lam) =
    ENNReal.ofReal (∫ s in (0 : ℝ)..t,
      4 * lam * exp (-4 * lam * s) *
        ((1 / 2) * ∫ γ in (0 : ℝ)..π,
          exp (-2 * mu * (t - s)) * exp (-lam * gatewayKernelK mu t s γ) * sin γ)) := by
  let φ : ℝ × ℝ → ℝ := fun p ↦
    exp (-2 * mu * (t - p.1)) * exp (-4 * lam * p.1) * exp (-lam * gatewayKernelK mu t p.1 p.2)
  have hφ_sm : StronglyMeasurable φ := by
    have hK := (stronglyMeasurable_gatewayKernelK mu t).measurable
    exact (((measurable_const.sub measurable_fst).const_mul (-2 * mu)).exp.mul
      ((measurable_fst.const_mul (-4 * lam)).exp) |>.mul
        ((hK.const_mul (-lam)).exp)).stronglyMeasurable
  have hφ_nn : ∀ p, 0 ≤ φ p := fun _ ↦ by dsimp only [φ]; positivity
  have hφ_bd : ∀ s γ, 0 ≤ s → s ≤ t → φ (s, γ) ≤ 1 := fun s γ hs hst ↦ by
    dsimp only [φ]
    have h1 := exp_le_one_iff.mpr (show -2 * mu * (t - s) ≤ 0 by nlinarith)
    have h2 := exp_le_one_iff.mpr (show -4 * lam * s ≤ 0 by nlinarith)
    have h3 := exp_le_one_iff.mpr (show -lam * gatewayKernelK mu t s γ ≤ 0 by
      nlinarith [gatewayKernelK_nonneg hmu t s γ])
    calc exp (-2 * mu * (t - s)) * exp (-4 * lam * s) * exp (-lam * gatewayKernelK mu t s γ)
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (exp_pos _).le zero_le_one) h3
          (exp_pos _).le (by norm_num)
      _ = 1 := by ring
  rw [lintegral_hitBox_polar_eq hlam ht hφ_sm hφ_nn hφ_bd]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun γ _ ↦ by dsimp only [φ]; ring

/-! ## Survival Functions $S_{\mathrm{G}}$, $F_{\mathrm{G}}$, and Euclidean Law $F_{\mathrm{E}}$ -/

/-- **Nearest-gateway survival function** $S_{\mathrm{G}}(t)$ (**Theorem 5.1**,
`arXiv:2411.16441v3`, eq. `eq:SG`). -/
noncomputable def nearestGatewaySurvival (lam mu t : ℝ) : ℝ :=
  exp (-4 * lam * t - 2 * mu * t) +
    ∫ s in (0 : ℝ)..t,
      4 * lam * exp (-4 * lam * s) *
        ((1 / 2) * ∫ γ in (0 : ℝ)..π,
          exp (-2 * mu * t - 2 * mu * (t - s)) *
            exp (-lam * gatewayKernelK mu t s γ) * sin γ)

theorem nearestGatewaySurvival_def (lam mu t : ℝ) :
    nearestGatewaySurvival lam mu t =
      exp (-4 * lam * t - 2 * mu * t) +
        ∫ s in (0 : ℝ)..t,
          4 * lam * exp (-4 * lam * s) *
            ((1 / 2) * ∫ γ in (0 : ℝ)..π,
              exp (-2 * mu * t - 2 * mu * (t - s)) *
                exp (-lam * gatewayKernelK mu t s γ) * sin γ) := by
  unfold nearestGatewaySurvival; rfl

/-- **Nearest-gateway distribution function** $F_{\mathrm{G}}(t) = 1 - S_{\mathrm{G}}(t)$
(**Theorem 5.1**, `arXiv:2411.16441v3`, eq. `eq:SG`). -/
noncomputable def nearestGatewayCDF (lam mu t : ℝ) : ℝ :=
  1 - nearestGatewaySurvival lam mu t

theorem nearestGatewayCDF_eq_one_sub (lam mu t : ℝ) :
    nearestGatewayCDF lam mu t = 1 - nearestGatewaySurvival lam mu t := by
  unfold nearestGatewayCDF; rfl

@[simp] theorem nearestGatewaySurvival_zero (lam mu : ℝ) :
    nearestGatewaySurvival lam mu 0 = 1 := by simp [nearestGatewaySurvival]

@[simp] theorem nearestGatewayCDF_zero (lam mu : ℝ) :
    nearestGatewayCDF lam mu 0 = 0 := by simp [nearestGatewayCDF]

@[simp] theorem nearestGatewaySurvival_lam_zero (mu t : ℝ) :
    nearestGatewaySurvival 0 mu t = exp (-2 * mu * t) := by
  simp [nearestGatewaySurvival]

@[simp]
theorem nearestGatewaySurvival_mu_zero (lam t : ℝ) :
    nearestGatewaySurvival lam 0 t = 1 := by
  rw [nearestGatewaySurvival_def]
  simp only [mul_zero, zero_mul, sub_zero, exp_zero, one_mul, gatewayKernelK_mu_zero,
    integral_sin, cos_pi, cos_zero]
  have h1 : (1 / 2 : ℝ) * (1 - -1) = 1 := by norm_num
  simp_rw [h1, mul_one]
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ -exp (-4 * lam * x)) (4 * lam * exp (-4 * lam * s)) s := fun s _ ↦ by
      have hd := ((hasDerivAt_id s).const_mul (-4 * lam)).exp.neg
      simp only [id_eq, mul_one] at hd
      convert hd using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    simp only [mul_zero, exp_zero]; ring

/-- **Euclidean Palm survival function** $\mathbb{P}(R > t) = 1 - F_{\mathrm{E}}(t)$
(**Theorem 5.1**, `arXiv:2411.16441v3`, eq. `eq:FE`). -/
noncomputable def euclideanPalmSurvival (lam mu t : ℝ) : ℝ :=
  exp (-2 * mu * t -
    2 * π * lam * ∫ p in (0 : ℝ)..t, (1 - exp (-2 * mu * Real.sqrt (t ^ 2 - p ^ 2))))

theorem euclideanPalmSurvival_def (lam mu t : ℝ) :
    euclideanPalmSurvival lam mu t =
      exp (-2 * mu * t -
        2 * π * lam * ∫ p in (0 : ℝ)..t, (1 - exp (-2 * mu * Real.sqrt (t ^ 2 - p ^ 2)))) := by
  unfold euclideanPalmSurvival; rfl

/-- **Euclidean Palm distribution function** $F_{\mathrm{E}}(t) = 1 - \mathbb{P}(R > t)$
(**Theorem 5.1**, `arXiv:2411.16441v3`, eq. `eq:FE`). -/
noncomputable def euclideanPalmCDF (lam mu t : ℝ) : ℝ :=
  1 - euclideanPalmSurvival lam mu t

theorem euclideanPalmCDF_eq_one_sub (lam mu t : ℝ) :
    euclideanPalmCDF lam mu t = 1 - euclideanPalmSurvival lam mu t := by
  unfold euclideanPalmCDF; rfl

@[simp] theorem euclideanPalmSurvival_zero (lam mu : ℝ) :
    euclideanPalmSurvival lam mu 0 = 1 := by simp [euclideanPalmSurvival]

@[simp] theorem euclideanPalmCDF_zero (lam mu : ℝ) :
    euclideanPalmCDF lam mu 0 = 0 := by simp [euclideanPalmCDF]

@[simp] theorem euclideanPalmSurvival_lam_zero (mu t : ℝ) :
    euclideanPalmSurvival 0 mu t = exp (-2 * mu * t) := by simp [euclideanPalmSurvival]

@[simp] theorem euclideanPalmSurvival_mu_zero (lam t : ℝ) :
    euclideanPalmSurvival lam 0 t = 1 := by simp [euclideanPalmSurvival]

/-! ## Remark 5.3: Scale Invariance (`rem:gateway-scaling`) -/

/-- **Remark 5.3 (Linear scaling of $\ell_{\mathrm{G}}$)** (`arXiv:2411.16441v3`,
`rem:gateway-scaling`): For $t > 0$,
$\ell_{\mathrm{G}}(t; tz, \alpha, tu, \gamma) = t\,\ell_{\mathrm{G}}(1; z, \alpha, u, \gamma)$. -/
theorem gatewayUnionLength_scale {t : ℝ} (ht : 0 < t) (z α u γ : ℝ) :
    gatewayUnionLength t (t * z) α (t * u) γ = t * gatewayUnionLength 1 z α u γ := by
  simpa only [mul_one] using gatewayUnionLength_scale_mul ht 1 z α u γ

private theorem gatewayKernelK_scale_mul {c : ℝ} (hc : 0 < c) (mu t s γ : ℝ) :
    gatewayKernelK (mu / c) (c * t) (c * s) γ = c * gatewayKernelK mu t s γ := by
  rw [gatewayKernelK_def, gatewayKernelK_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  have hmd : MeasurableSet {p : ℝ | c * s * sin α ≤ |p|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hmd1 : MeasurableSet {p : ℝ | s * sin α ≤ |p|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [← integral_indicator hmd, ← integral_indicator hmd1]
  have hsub := Measure.integral_comp_mul_left
    (fun p : ℝ ↦ ({p : ℝ | c * s * sin α ≤ |p|}).indicator
      (fun p ↦ 1 - exp (-(mu / c) * gatewayUnionLength (c * t) p α (c * s) γ)) p) c
  rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hsub
  have hcongr :
      (∫ z : ℝ, ({p : ℝ | c * s * sin α ≤ |p|}).indicator
        (fun p ↦ 1 - exp (-(mu / c) * gatewayUnionLength (c * t) p α (c * s) γ)) (c * z)) =
      ∫ z : ℝ, ({p : ℝ | s * sin α ≤ |p|}).indicator
        (fun z ↦ 1 - exp (-mu * gatewayUnionLength t z α s γ)) z := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hcond : c * s * sin α ≤ |c * z| ↔ s * sin α ≤ |z| := by
      rw [abs_mul, abs_of_pos hc, mul_assoc]; exact mul_le_mul_iff_right₀ hc
    by_cases hz : s * sin α ≤ |z|
    · simp only [mem_ofPred_eq, hz, hcond.mpr hz, indicator_of_mem,
        gatewayUnionLength_scale_mul hc t z α s γ]
      congr 2; field_simp [hc.ne']
    · have hz' : c * z ∉ {p : ℝ | c * s * sin α ≤ |p|} := mt hcond.mp hz
      have hz1 : z ∉ {p : ℝ | s * sin α ≤ |p|} := hz
      dsimp only
      rw [indicator_of_notMem hz', indicator_of_notMem hz1]
  rw [hcongr] at hsub
  have hmul := congrArg (fun x ↦ c * x) hsub
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul; exact hmul.symm

/-- **Remark 5.3 (Linear scaling of $K_{\mathrm{G}}$)** (`arXiv:2411.16441v3`,
`rem:gateway-scaling`): For $t > 0$,
$K_{\mathrm{G}}(t; tu, \gamma) = t\,K_{\mathrm{G}}(\mu t; 1, u, \gamma)$. -/
theorem gatewayKernelK_scale {t : ℝ} (ht : 0 < t) (mu u γ : ℝ) :
    gatewayKernelK mu t (t * u) γ = t * gatewayKernelK (mu * t) 1 u γ := by
  have h := gatewayKernelK_scale_mul ht (mu * t) 1 u γ
  rwa [mul_div_cancel_right₀ mu ht.ne', mul_one] at h

/-- **Remark 5.3 (Scale invariance of $S_{\mathrm{G}}$)** (`arXiv:2411.16441v3`,
`rem:gateway-scaling`): For any $c > 0$,
$S_{\mathrm{G}}(\lambda / c, \mu / c, c t) = S_{\mathrm{G}}(\lambda, \mu, t)$. -/
theorem nearestGatewaySurvival_scale {c : ℝ} (hc : 0 < c) (lam mu t : ℝ) :
    nearestGatewaySurvival (lam / c) (mu / c) (c * t) = nearestGatewaySurvival lam mu t := by
  rw [nearestGatewaySurvival_def, nearestGatewaySurvival_def]
  have h1 : exp (-4 * (lam / c) * (c * t) - 2 * (mu / c) * (c * t)) =
      exp (-4 * lam * t - 2 * mu * t) := by congr 1; field_simp [hc.ne']
  rw [h1]; congr 1
  let f : ℝ → ℝ := fun s ↦
    4 * (lam / c) * exp (-4 * (lam / c) * s) *
      ((1 / 2) * ∫ γ in (0 : ℝ)..π,
        exp (-2 * (mu / c) * (c * t) - 2 * (mu / c) * (c * t - s)) *
          exp (-(lam / c) * gatewayKernelK (mu / c) (c * t) s γ) * sin γ)
  change (∫ s in (0 : ℝ)..(c * t), f s) = _
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t) (c := c) f hc.ne'
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hmul := congrArg (fun x ↦ c * x) hcomp
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  rw [← hmul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [f]
  have hinner :
      (∫ γ in (0 : ℝ)..π,
        exp (-2 * (mu / c) * (c * t) - 2 * (mu / c) * (c * t - c * s)) *
          exp (-(lam / c) * gatewayKernelK (mu / c) (c * t) (c * s) γ) * sin γ) =
      ∫ γ in (0 : ℝ)..π,
        exp (-2 * mu * t - 2 * mu * (t - s)) * exp (-lam * gatewayKernelK mu t s γ) * sin γ :=
    intervalIntegral.integral_congr fun γ _ ↦ by
      rw [gatewayKernelK_scale_mul hc mu t s γ]
      congr 2 <;> [congr 1; congr 1] <;> field_simp [hc.ne']
  rw [hinner, show exp (-4 * (lam / c) * (c * s)) = exp (-4 * lam * s) by
    congr 1; field_simp [hc.ne']]
  field_simp [hc.ne']

/-- **Remark 5.3 (Dimensionless reduction of $S_{\mathrm{G}}$)** (`arXiv:2411.16441v3`,
`rem:gateway-scaling`): For $t > 0$,
$S_{\mathrm{G}}(\lambda, \mu, t) = S_{\mathrm{G}}(\lambda t, \mu t, 1)$. -/
theorem nearestGatewaySurvival_eq_dimless {t : ℝ} (ht : 0 < t) (lam mu : ℝ) :
    nearestGatewaySurvival lam mu t = nearestGatewaySurvival (lam * t) (mu * t) 1 := by
  have h := nearestGatewaySurvival_scale ht (lam * t) (mu * t) 1
  rwa [mul_div_cancel_right₀ lam ht.ne', mul_div_cancel_right₀ mu ht.ne', mul_one] at h

theorem nearestGatewayCDF_scale {c : ℝ} (hc : 0 < c) (lam mu t : ℝ) :
    nearestGatewayCDF (lam / c) (mu / c) (c * t) = nearestGatewayCDF lam mu t := by
  rw [nearestGatewayCDF_eq_one_sub, nearestGatewayCDF_eq_one_sub, nearestGatewaySurvival_scale hc]

theorem nearestGatewayCDF_eq_dimless {t : ℝ} (ht : 0 < t) (lam mu : ℝ) :
    nearestGatewayCDF lam mu t = nearestGatewayCDF (lam * t) (mu * t) 1 := by
  rw [nearestGatewayCDF_eq_one_sub, nearestGatewayCDF_eq_one_sub,
    nearestGatewaySurvival_eq_dimless ht]

/-! ## Remark 5.4: Dimensionless Support and Breakpoints (`rem:gateway-computation`) -/

/-- **Remark 5.4 (Dimensionless support condition)** (`arXiv:2411.16441v3`,
`rem:gateway-computation`). -/
theorem gatewayUnionLength_dimless_support {z α u γ : ℝ} (hα : α ∈ Ioo 0 π)
    (hne : gatewayUnionLength 1 z α u γ ≠ 0) :
    |z| ≤ sin α ∨ |z + u * sin α| ≤ (1 - u) * |sin (γ - α)| := by
  by_contra h; push Not at h
  have h1 : 1 * |sin α| < |z| := by
    rw [one_mul, abs_of_pos (sin_pos_of_pos_of_lt_pi hα.1 hα.2)]; exact h.1
  exact hne (gatewayUnionLength_eq_zero_of_outside_support h1 h.2)

/-- The active $z$-domain in Remark 5.4 (`rem:gateway-computation`). -/
noncomputable def gatewayActiveSet (u α γ : ℝ) : Set ℝ :=
  {z : ℝ | u * sin α ≤ |z| ∧ (|z| ≤ sin α ∨ |z + u * sin α| ≤ (1 - u) * |sin (γ - α)|)}

/-- **Remark 5.4 (Uniform compact bound)** (`arXiv:2411.16441v3`, `rem:gateway-computation`):
For $u \in [0, 1]$ and $\alpha \in (0, \pi)$, the active $z$-region is contained in $[-1, 1]$. -/
theorem gatewayActiveSet_subset_Icc {u α γ : ℝ} (hu : u ∈ Icc 0 1) (hα : α ∈ Ioo 0 π) :
    gatewayActiveSet u α γ ⊆ Icc (-1) 1 := by
  intro z hz
  unfold gatewayActiveSet at hz
  have hsin_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsin_le : sin α ≤ 1 := sin_le_one α
  have habs_le : |z| ≤ 1 := by
    rcases hz.2 with h1 | h2
    · exact h1.trans hsin_le
    · have htri : |z| - u * sin α ≤ |z + u * sin α| := by
        have h := abs_add_le (z + u * sin α) (-(u * sin α))
        simp only [add_neg_cancel_right, abs_neg,
          abs_of_nonneg (mul_nonneg hu.1 hsin_pos.le)] at h; linarith
      have h1u : (1 - u) * |sin (γ - α)| ≤ 1 - u := by
        simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (γ - α)) (sub_nonneg.mpr hu.2)
      have hu_sin : u * sin α ≤ u := by simpa using mul_le_mul_of_nonneg_left hsin_le hu.1
      linarith
  exact abs_le.mp habs_le

/-- The finite set of six support and conditioning breakpoints from **Remark 5.4**
(`rem:gateway-computation`). -/
noncomputable def gatewayBreakpoints (u α γ : ℝ) : Set ℝ :=
  {-(u * sin α), u * sin α, -sin α, sin α,
    -(u * sin α) - (1 - u) * |sin (γ - α)|, -(u * sin α) + (1 - u) * |sin (γ - α)|}

theorem gatewayBreakpoints_finite (u α γ : ℝ) : (gatewayBreakpoints u α γ).Finite := by
  simp [gatewayBreakpoints]

theorem gatewayActiveSet_eq_intervals (u α γ : ℝ) :
    gatewayActiveSet u α γ =
      (Ioo (-(u * sin α)) (u * sin α))ᶜ ∩
        (Icc (-sin α) (sin α) ∪
          Icc (-(u * sin α) - (1 - u) * |sin (γ - α)|)
            (-(u * sin α) + (1 - u) * |sin (γ - α)|)) := by
  ext z
  simp only [gatewayActiveSet, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_Ioo, mem_union,
    mem_Icc, abs_le]
  have h1 : u * sin α ≤ |z| ↔ ¬(-(u * sin α) < z ∧ z < u * sin α) := by
    rw [not_and_or, not_lt, not_lt, le_abs]
    exact ⟨fun h ↦ by rcases h with h | h <;> [exact Or.inr h; exact Or.inl (by linarith)],
      fun h ↦ by rcases h with h | h <;> [exact Or.inr (by linarith); exact Or.inl h]⟩
  have h2 : (-((1 - u) * |sin (γ - α)|) ≤ z + u * sin α ∧
      z + u * sin α ≤ (1 - u) * |sin (γ - α)|) ↔
      (-(u * sin α) - (1 - u) * |sin (γ - α)| ≤ z ∧
        z ≤ -(u * sin α) + (1 - u) * |sin (γ - α)|) :=
    ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [h1, h2]

private theorem frontier_Icc_subset_pair (a b : ℝ) : frontier (Icc a b) ⊆ {a, b} := by
  intro x hx
  have hcl : x ∈ Icc a b := (isClosed_Icc (a := a) (b := b)).closure_eq ▸ hx.1
  have hni : x ∉ Ioo a b := fun h ↦
    hx.2 (interior_maximal Ioo_subset_Icc_self (isOpen_Ioo (a := a) (b := b)) h)
  simp only [mem_Ioo, not_and_or, not_lt] at hni
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hni with hle | hge
  · exact Or.inl (le_antisymm hle hcl.1)
  · exact Or.inr (le_antisymm hcl.2 hge)

private theorem frontier_Ioo_subset_pair (a b : ℝ) : frontier (Ioo a b) ⊆ {a, b} := by
  intro x hx
  have hcl : x ∈ Icc a b :=
    closure_minimal Ioo_subset_Icc_self (isClosed_Icc (a := a) (b := b)) hx.1
  have hni : x ∉ Ioo a b := fun h ↦ hx.2 ((isOpen_Ioo (a := a) (b := b)).interior_eq.symm ▸ h)
  simp only [mem_Ioo, not_and_or, not_lt] at hni
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hni with hle | hge
  · exact Or.inl (le_antisymm hle hcl.1)
  · exact Or.inr (le_antisymm hcl.2 hge)

theorem gatewayActiveSet_frontier_subset_breakpoints (u α γ : ℝ) :
    frontier (gatewayActiveSet u α γ) ⊆ gatewayBreakpoints u α γ := by
  rw [gatewayActiveSet_eq_intervals]
  let A : Set ℝ := (Ioo (-(u * sin α)) (u * sin α))ᶜ
  let B : Set ℝ := Icc (-sin α) (sin α)
  let C : Set ℝ := Icc (-(u * sin α) - (1 - u) * |sin (γ - α)|)
    (-(u * sin α) + (1 - u) * |sin (γ - α)|)
  have hsub : frontier (A ∩ (B ∪ C)) ⊆ frontier A ∪ (frontier B ∪ frontier C) :=
    (frontier_inter_subset A (B ∪ C)).trans
      (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_right.trans ((frontier_union_subset B C).trans
          (union_subset (inter_subset_left.trans (subset_union_left.trans subset_union_right))
            (inter_subset_right.trans (subset_union_right.trans subset_union_right))))))
  refine hsub.trans fun z hz ↦ ?_
  have hA : frontier A ⊆ {-(u * sin α), u * sin α} := by
    rw [frontier_compl]; exact frontier_Ioo_subset_pair _ _
  have hB : frontier B ⊆ {-sin α, sin α} := frontier_Icc_subset_pair _ _
  have hC : frontier C ⊆ {-(u * sin α) - (1 - u) * |sin (γ - α)|,
      -(u * sin α) + (1 - u) * |sin (γ - α)|} := frontier_Icc_subset_pair _ _
  simp only [gatewayBreakpoints, mem_insert_iff, mem_singleton_iff]
  rcases hz with hzA | (hzB | hzC)
  · rcases hA hzA with rfl | rfl <;> simp
  · rcases hB hzB with rfl | rfl <;> simp
  · rcases hC hzC with rfl | rfl <;> simp

end Papers.arxiv_2411_16441
