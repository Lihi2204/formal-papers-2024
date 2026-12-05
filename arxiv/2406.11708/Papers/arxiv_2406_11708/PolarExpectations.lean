module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2406_11708.TemperedLaplacian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Spherical Beta and Gamma Expectations and Support-Diameter Collapse

This module builds on `Papers.arxiv-2406.11708.TemperedLaplacian` to formalize the Monte Carlo
spherical expectation representations, radial truncation bias, support-diameter exterior collapse,
and parameter-free `Gamma(2 - α_H, 1)` importance-sampling rescaling from Zheyuan Hu, Kenji
Kawaguchi, Zhongqiang Zhang, and George Em Karniadakis, *Tackling the Curse of Dimensionality in
Fractional and Tempered Fractional PDEs with Physics-Informed Neural Networks*
(`arXiv:2406.11708v1`).

## Main declarations

* `Papers.arxiv_2406_11708.ballSingularIntegral_eq_beta_sphere_expectation`,
  `Papers.arxiv_2406_11708.extSingularIntegral_eq_beta_sphere_expectation`:
  joint uniform-sphere and `Beta(2 - α, 1)` / `Beta(α, 1)` expectation identities for the
  MC-fPINN ball/exterior splitting at radius `r₀ > 0`.
* `Papers.arxiv_2406_11708.eq_zero_of_notMem_closedBall_of_diam_le`,
  `Papers.arxiv_2406_11708.eq_zero_of_diam_le_norm_sub_of_isOpen`,
  `Papers.arxiv_2406_11708.extSingularIntegral_eq_of_diam_le`:
  support-diameter exterior collapse (Eq. (20)) when `Metric.diam Ω ≤ r₀`.
* `Papers.arxiv_2406_11708.temperedSingularIntegral_eq_toSphere_Ioi`,
  `Papers.arxiv_2406_11708.temperedSingularIntegral_eq_gamma_sphere_expectation`,
  `Papers.arxiv_2406_11708.abs_temperedSingularIntegral_sub_truncated_le`,
  `Papers.arxiv_2406_11708.temperedSingularIntegral_eq_rescaled_gamma_sphere_expectation`:
  polar representation over `S^{d - 1}`, `Gamma(2 - α, λ)` expectation (Eq. (17)),
  `O(ε^{2 - α})` radial truncation bias bound, and Appendix B.2 `Gamma(2 - α_H, 1)` rescaling.

## Source correspondence

`0_main_tfPINN.tex` (`arXiv:2406.11708v1`):
* Eqs. (13)–(14) (lines 285–295): `ballSingularIntegral_eq_beta_sphere_expectation`,
  `extSingularIntegral_eq_beta_sphere_expectation`.
* `\label{eq:fractional-laplacian-as-expectation}` (lines 328–339):
  `temperedSingularIntegral_eq_toSphere_Ioi`,
  `temperedSingularIntegral_eq_gamma_sphere_expectation`,
  `abs_temperedSingularIntegral_sub_truncated_le`.
* `\label{sec:improved_mc_fpinn}`, Eq. (20) (lines 363–366):
  `eq_zero_of_notMem_closedBall_of_diam_le`, `eq_zero_of_diam_le_norm_sub_of_isOpen`,
  `extSingularIntegral_eq_of_diam_le`.
* `\label{sec:mctfpinn_inverse_detail}`, Appendix B.2 (lines 720–732):
  `temperedSingularIntegral_eq_rescaled_gamma_sphere_expectation`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Polar Pushforward and Beta-Sphere Expectations (Eqs. (13)–(14)) -/

section PolarPushforward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma toSphere_real_univ_pos [Nontrivial E] :
    0 < (volume : Measure E).toSphere.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

private lemma map_polar_uniformSphereMeasure_prod_withDensity [Nontrivial E]
    {q : ℝ → ℝ} (hq_meas : Measurable q) (hq_nonpos : ∀ r ≤ 0, q r = 0) :
    ((TauCeti.Probability.uniformSphereMeasure E).prod
        (volume.withDensity fun r ↦ ENNReal.ofReal (q r))).map
        (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) =
      (volume : Measure E).withDensity fun h : E ↦
        ENNReal.ofReal (by
          classical
          exact if h = 0 then 0 else
            ((volume : Measure E).toSphere.real univ)⁻¹ * q ‖h‖ /
              ‖h‖ ^ (Module.finrank ℝ E - 1)) := by
  classical
  set d := Module.finrank ℝ E
  set μR : Measure ℝ := volume.withDensity fun r ↦ ENNReal.ofReal (q r)
  have _ : SigmaFinite μR := SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  set polar : sphere (0 : E) 1 × ℝ → E := fun p ↦ p.2 • (p.1 : E)
  have hpolar : Measurable polar := measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  have hS_pos : 0 < (volume : Measure E).toSphere.real univ := toSphere_real_univ_pos
  have hS_inv : ((volume : Measure E).toSphere univ)⁻¹ =
      ENNReal.ofReal ((volume : Measure E).toSphere.real univ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hS_pos]; congr 1
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  set w : E → ℝ := fun h ↦
    if h = 0 then 0 else ((volume : Measure E).toSphere.real univ)⁻¹ * q ‖h‖ / ‖h‖ ^ (d - 1)
  have hw_meas : Measurable w :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      ((measurable_const.mul (hq_meas.comp measurable_norm)).div
        (measurable_norm.pow_const (d - 1)))
  ext s hs
  rw [Measure.map_apply hpolar hs, Measure.prod_apply (hpolar hs),
    TauCeti.Probability.uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul, hS_inv,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi ((hw_meas.ennreal_ofReal).indicator hs),
    ← lintegral_const_mul _ (measurable_measure_prodMk_left (hpolar hs))]
  refine lintegral_congr fun ξ ↦ ?_
  have hslice_meas : MeasurableSet {r : ℝ | r • (ξ : E) ∈ s} :=
    hs.preimage (measurable_id.smul measurable_const)
  change ENNReal.ofReal ((volume : Measure E).toSphere.real univ)⁻¹ *
    μR {r : ℝ | r • (ξ : E) ∈ s} = _
  rw [withDensity_apply _ hslice_meas, ← lintegral_indicator hslice_meas]
  have hind_Ioi : ({r : ℝ | r • (ξ : E) ∈ s}.indicator fun r ↦ ENNReal.ofReal (q r)) =
      (Ioi (0 : ℝ)).indicator fun r ↦
        ({r : ℝ | r • (ξ : E) ∈ s}).indicator (fun r ↦ ENNReal.ofReal (q r)) r := by
    ext r
    by_cases hr : 0 < r
    · exact (indicator_of_mem (mem_Ioi.mpr hr) _).symm
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      by_cases hm : r • (ξ : E) ∈ s <;> simp [hm, hq_nonpos r (not_lt.mp hr)]
  rw [hind_Ioi, lintegral_indicator measurableSet_Ioi,
    ← lintegral_const_mul _ (hq_meas.ennreal_ofReal.indicator hslice_meas)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hnorm : ‖r • (ξ : E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.le]
  have hne : r • (ξ : E) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
  have hrpow : 0 < r ^ (d - 1) := pow_pos hr _
  by_cases hmem : r ∈ {r : ℝ | r • (ξ : E) ∈ s}
  · have hmem' : r • (ξ : E) ∈ s := hmem
    rw [indicator_of_mem hmem, indicator_of_mem hmem']
    dsimp only [w]
    rw [ite_eq_right (fun h ↦ (hne h).elim), hnorm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le),
      ← ENNReal.ofReal_mul hrpow.le, mul_div_cancel₀ _ hrpow.ne']
  · have hmem' : r • (ξ : E) ∉ s := hmem
    rw [indicator_of_notMem hmem, indicator_of_notMem hmem', mul_zero, mul_zero]

private lemma integral_prod_map_polar_eq [Nontrivial E]
    {μR : Measure ℝ} [IsProbabilityMeasure μR]
    {T : ℝ → ℝ} (hT_meas : Measurable T)
    {q : ℝ → ℝ} (hq_meas : Measurable q) (hq_nonneg : ∀ r, 0 ≤ q r)
    (hq_nonpos : ∀ r ≤ 0, q r = 0)
    (hT_push : μR.map T = volume.withDensity fun r ↦ ENNReal.ofReal (q r))
    {G : E → ℝ} (hG_meas : AEStronglyMeasurable G volume) :
    (∫ p : sphere (0 : E) 1 × ℝ, G ((T p.2) • (p.1 : E))
        ∂((TauCeti.Probability.uniformSphereMeasure E).prod μR)) =
      ((volume : Measure E).toSphere.real univ)⁻¹ *
        ∫ h : E, (q ‖h‖ / ‖h‖ ^ (Module.finrank ℝ E - 1)) * G h := by
  classical
  have hS_pos : 0 < (volume : Measure E).toSphere.real univ := toSphere_real_univ_pos
  set w : E → ℝ := fun h ↦
    if h = 0 then 0 else
      ((volume : Measure E).toSphere.real univ)⁻¹ * q ‖h‖ / ‖h‖ ^ (Module.finrank ℝ E - 1)
  have hw_meas : Measurable w :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      ((measurable_const.mul (hq_meas.comp measurable_norm)).div
        (measurable_norm.pow_const (Module.finrank ℝ E - 1)))
  have hw_nonneg : ∀ h, 0 ≤ w h := fun h ↦ by
    dsimp only [w]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (inv_nonneg.mpr hS_pos.le) (hq_nonneg ‖h‖))
        (pow_nonneg (norm_nonneg h) _)
  have hmap := map_polar_uniformSphereMeasure_prod_withDensity (E := E) hq_meas hq_nonpos
  have hmap_prod :
      ((TauCeti.Probability.uniformSphereMeasure E).prod μR).map (Prod.map id T) =
        (TauCeti.Probability.uniformSphereMeasure E).prod
          (volume.withDensity fun r ↦ ENNReal.ofReal (q r)) := by
    rw [← Measure.map_prod_map (TauCeti.Probability.uniformSphereMeasure E) μR
      measurable_id hT_meas, Measure.map_id, hT_push]
  have hG_aem : AEStronglyMeasurable G
      (((TauCeti.Probability.uniformSphereMeasure E).prod
        (volume.withDensity fun r ↦ ENNReal.ofReal (q r))).map
          (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E))) := by
    rw [hmap]; exact hG_meas.mono_ac (withDensity_absolutelyContinuous _ _)
  have hpolar : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) :=
    measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  have hpull : (∫ p : sphere (0 : E) 1 × ℝ, G ((T p.2) • (p.1 : E))
        ∂((TauCeti.Probability.uniformSphereMeasure E).prod μR)) =
      ∫ p : sphere (0 : E) 1 × ℝ, G (p.2 • (p.1 : E))
        ∂(((TauCeti.Probability.uniformSphereMeasure E).prod μR).map (Prod.map id T)) := by
    symm
    exact integral_map (measurable_id.prodMap hT_meas).aemeasurable
      (by rw [hmap_prod]; exact hG_aem.comp_measurable hpolar)
  rw [hpull, hmap_prod, ← integral_map hpolar.aemeasurable hG_aem, hmap,
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with h hh
  rw [ENNReal.toReal_ofReal (hw_nonneg h), smul_eq_mul]
  dsimp only [w]; rw [ite_eq_right (fun h0 ↦ (hh h0).elim)]; ring

private lemma map_betaMeasure_one_of_chart {a : ℝ} (ha : 0 < a) {T Tinv Tinv' : ℝ → ℝ}
    {U : Set ℝ} (hU : MeasurableSet U) (hT : Measurable T)
    (himg : Tinv '' U = Ioo (0 : ℝ) 1) (hinj : InjOn Tinv U)
    (hderiv : ∀ r ∈ U, HasDerivWithinAt Tinv (Tinv' r) U r) (hleft : ∀ r ∈ U, T (Tinv r) = r)
    {q : ℝ → ℝ} (hq_out : ∀ r ∉ U, q r = 0)
    (hq_in : ∀ r ∈ U, |Tinv' r| * (a * (Tinv r) ^ (a - 1)) = q r) :
    (betaMeasure a 1).map T = volume.withDensity fun r ↦ ENNReal.ofReal (q r) := by
  ext s hs
  rw [Measure.map_apply hT hs, TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo,
    withDensity_apply _ (hT hs), withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.restrict_restrict (hT hs)]
  have hmap : ∫⁻ t in T ⁻¹' s ∩ Ioo 0 1, betaPDF a 1 t =
      ∫⁻ t in Ioo 0 1, (T ⁻¹' s).indicator (betaPDF a 1) t := by
    rw [← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator ((hT hs).inter measurableSet_Ioo)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> by_cases hm : t ∈ T ⁻¹' s <;> simp [ht, hm]
  rw [hmap, ← himg, lintegral_image_eq_lintegral_abs_deriv_mul hU hderiv hinj]
  have hind_U : (s.indicator fun r ↦ ENNReal.ofReal (q r)) =
      U.indicator fun r ↦ s.indicator (fun r ↦ ENNReal.ofReal (q r)) r := by
    ext r
    by_cases hr : r ∈ U
    · exact (indicator_of_mem hr _).symm
    · rw [indicator_of_notMem hr]; by_cases hm : r ∈ s <;> simp [hm, hq_out r hr]
  rw [hind_U, lintegral_indicator hU]
  refine setLIntegral_congr_fun hU fun r hr ↦ ?_
  have ht_mem : Tinv r ∈ Ioo (0 : ℝ) 1 := himg ▸ mem_image_of_mem Tinv hr
  have hpdf : betaPDF a 1 (Tinv r) = ENNReal.ofReal (a * (Tinv r) ^ (a - 1)) := by
    rw [betaPDF_of_pos_lt_one ht_mem.1 ht_mem.2, ProbabilityTheory.beta_one_right ha,
      one_div_one_div, sub_self, Real.rpow_zero, mul_one]
  by_cases hmem : r ∈ s
  · have hpre : Tinv r ∈ T ⁻¹' s := by simpa [mem_preimage, hleft r hr] using hmem
    rw [indicator_of_mem hpre, indicator_of_mem hmem, hpdf,
      ← ENNReal.ofReal_mul (abs_nonneg _), hq_in r hr]
  · have hpre : Tinv r ∉ T ⁻¹' s := by simpa [mem_preimage, hleft r hr] using hmem
    rw [indicator_of_notMem hpre, indicator_of_notMem hmem, mul_zero]

private lemma map_const_mul_betaMeasure_one {r₀ a : ℝ} (hr₀ : 0 < r₀) (ha : 0 < a) :
    (betaMeasure a 1).map (r₀ * ·) =
      volume.withDensity fun r ↦
        ENNReal.ofReal (if 0 < r ∧ r < r₀ then a * r₀ ^ (-a) * r ^ (a - 1) else 0) := by
  refine map_betaMeasure_one_of_chart ha (U := Ioo 0 r₀) measurableSet_Ioo
    (measurable_const_mul r₀) (Tinv := fun r ↦ r / r₀) (Tinv' := fun _ ↦ r₀⁻¹)
    ?_ ?_ ?_ ?_ ?_ ?_
  · ext t; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨r, ⟨hr0, hrr⟩, htr⟩ ↦ htr ▸ ⟨div_pos hr0 hr₀, (div_lt_one hr₀).mpr hrr⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨r₀ * t, ⟨mul_pos hr₀ ht0, by nlinarith⟩, mul_div_cancel_left₀ t hr₀.ne'⟩⟩
  · exact fun _ _ _ _ h ↦ (div_left_inj₀ hr₀.ne').mp h
  · exact fun r _ ↦ by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id r).div_const r₀).hasDerivWithinAt
  · exact fun r _ ↦ mul_div_cancel₀ r hr₀.ne'
  · intro r hr; exact ite_eq_right fun h ↦ (hr ⟨h.1, h.2⟩).elim
  · intro r hr
    rw [ite_eq_left ⟨hr.1, hr.2⟩, abs_of_pos (inv_pos.mpr hr₀), Real.div_rpow hr.1.le hr₀.le,
      div_eq_mul_inv, ← Real.rpow_neg hr₀.le]
    have hpow : r₀⁻¹ * r₀ ^ (-(a - 1)) = r₀ ^ (-a) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr₀]; congr 1; ring
    calc r₀⁻¹ * (a * (r ^ (a - 1) * r₀ ^ (-(a - 1))))
        = a * (r₀⁻¹ * r₀ ^ (-(a - 1))) * r ^ (a - 1) := by ring
      _ = a * r₀ ^ (-a) * r ^ (a - 1) := by rw [hpow]

private lemma map_const_div_betaMeasure_one {r₀ a : ℝ} (hr₀ : 0 < r₀) (ha : 0 < a) :
    (betaMeasure a 1).map (fun t ↦ r₀ / t) =
      volume.withDensity fun r ↦
        ENNReal.ofReal (if r₀ < r then a * r₀ ^ a * r ^ (-1 - a) else 0) := by
  refine map_betaMeasure_one_of_chart ha (U := Ioi r₀) measurableSet_Ioi
    (measurable_const.div measurable_id) (Tinv := fun r ↦ r₀ / r) (Tinv' := fun r ↦ -r₀ / r ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨r, hrr, htr⟩ ↦ htr ▸ ⟨div_pos hr₀ (lt_trans hr₀ hrr),
        (div_lt_one (lt_trans hr₀ hrr)).mpr hrr⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨r₀ / t, (lt_div_iff₀ ht0).mpr (by nlinarith), div_div_cancel₀ hr₀.ne'⟩⟩
  · intro r₁ hr₁ r₂ hr₂ h
    have hr₁0 := (lt_trans hr₀ hr₁).ne'; have hr₂0 := (lt_trans hr₀ hr₂).ne'
    field_simp at h; linarith
  · intro r hr
    have hd := ((hasDerivAt_inv (lt_trans hr₀ hr).ne').const_mul r₀).hasDerivWithinAt (s := Ioi r₀)
    have heq : (fun x : ℝ ↦ r₀ * x⁻¹) = fun x : ℝ ↦ r₀ / x := by ext x; ring
    have hval : r₀ * -(r ^ 2)⁻¹ = -r₀ / r ^ 2 := by ring
    rwa [heq, hval] at hd
  · exact fun _ _ ↦ div_div_cancel₀ hr₀.ne'
  · intro r hr; exact ite_eq_right fun h ↦ (hr h).elim
  · intro r (hr : r₀ < r)
    have hr_pos : 0 < r := lt_trans hr₀ hr
    rw [ite_eq_left hr, neg_div, abs_neg, abs_of_pos (by positivity),
      Real.div_rpow hr₀.le hr_pos.le]
    have hpow_r₀ : r₀ * r₀ ^ (a - 1) = r₀ ^ a := by
      rw [mul_comm, ← Real.rpow_add_one hr₀.ne', sub_add_cancel]
    have hpow_r : (r ^ 2)⁻¹ * (r ^ (a - 1))⁻¹ = r ^ (-1 - a) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hr_pos.le, ← Real.rpow_neg hr_pos.le,
        ← Real.rpow_add hr_pos]
      congr 1; ring
    calc (r₀ / r ^ 2) * (a * (r₀ ^ (a - 1) / r ^ (a - 1)))
        = a * (r₀ * r₀ ^ (a - 1)) * ((r ^ 2)⁻¹ * (r ^ (a - 1))⁻¹) := by ring
      _ = a * r₀ ^ a * r ^ (-1 - a) := by rw [hpow_r₀, hpow_r]

/-- Beta-sphere expectation representation of `ballSingularIntegral r₀ α u x` under uniform
sampling on the unit sphere and `Beta(2 - α, 1)` radial sampling on `(0, r₀)`. -/
theorem ballSingularIntegral_eq_beta_sphere_expectation [Nontrivial E]
    {r₀ α : ℝ} {u : E → ℝ} {x : E}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) (hα2 : α < 2)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    ballSingularIntegral r₀ α u x =
      ((volume : Measure E).toSphere.real Set.univ * r₀ ^ (2 - α) / (2 * (2 - α))) *
        ∫ p : sphere (0 : E) 1 × ℝ,
          secondDiff u x ((r₀ * p.2) • (p.1 : E)) / (r₀ * p.2) ^ 2
          ∂((TauCeti.Probability.uniformSphereMeasure E).prod (betaMeasure (2 - α) 1)) := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have ha : 0 < 2 - α := sub_pos.mpr hα2
  have _ : IsProbabilityMeasure (betaMeasure (2 - α) 1) := isProbabilityMeasureBeta ha one_pos
  have hS_pos : 0 < (volume : Measure E).toSphere.real univ := toSphere_real_univ_pos
  set G : E → ℝ := fun h ↦ secondDiff u x h / ‖h‖ ^ 2
  have hG_meas : AEStronglyMeasurable G volume :=
    ((aestronglyMeasurable_secondDiff hu_meas x).aemeasurable.div
      (measurable_norm.pow_const 2).aemeasurable).aestronglyMeasurable
  set q : ℝ → ℝ := fun r ↦ if 0 < r ∧ r < r₀ then (2 - α) * r₀ ^ (-(2 - α)) * r ^ (1 - α) else 0
  have hq_meas : Measurable q := Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  have hq_nonneg : ∀ r, 0 ≤ q r := fun r ↦ by
    dsimp only [q]; split_ifs with hr
    · exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hr₀.le _)) (Real.rpow_nonneg hr.1.le _)
    · exact le_rfl
  have hq_nonpos : ∀ r ≤ 0, q r = 0 := fun r hr ↦ ite_eq_right fun h ↦ (hr.not_gt h.1).elim
  have hT_push : (betaMeasure (2 - α) 1).map (r₀ * ·) =
      volume.withDensity fun r ↦ ENNReal.ofReal (q r) := by
    simpa [q, show (2 - α) - 1 = 1 - α by ring] using map_const_mul_betaMeasure_one hr₀ ha
  have hG_eq : EventuallyEq
      (ae ((TauCeti.Probability.uniformSphereMeasure E).prod (betaMeasure (2 - α) 1)))
      (fun p : sphere (0 : E) 1 × ℝ ↦ secondDiff u x ((r₀ * p.2) • (p.1 : E)) / (r₀ * p.2) ^ 2)
      (fun p ↦ G ((r₀ * p.2) • (p.1 : E))) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure (2 - α) 1)).mono fun _ h ↦ h.1] with p hp
    simp [G, norm_smul, norm_eq_of_mem_sphere p.1, Real.norm_of_nonneg (mul_pos hr₀ hp).le]
  rw [integral_congr_ae hG_eq, integral_prod_map_polar_eq (measurable_const_mul r₀) hq_meas
    hq_nonneg hq_nonpos hT_push hG_meas]
  have hint_ae :
      (fun h : E ↦ (q ‖h‖ / ‖h‖ ^ (Module.finrank ℝ E - 1)) * G h) =ᵐ[volume]
        (closedBall (0 : E) r₀).indicator
          (fun h : E ↦ ((2 - α) * r₀ ^ (-(2 - α))) *
            (secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) := by
    have hae_sph : ∀ᵐ h : E, h ∉ sphere (0 : E) r₀ :=
      compl_mem_ae_iff.mpr (Measure.addHaar_sphere_of_ne_zero volume 0 hr₀.ne')
    filter_upwards [(volume : Measure E).ae_ne 0, hae_sph] with h hh0 hhsph
    by_cases hhr : ‖h‖ < r₀
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      rw [indicator_of_mem (by simpa [mem_closedBall] using hhr.le),
        show q ‖h‖ = (2 - α) * r₀ ^ (-(2 - α)) * ‖h‖ ^ (1 - α) by simp [q, hh_pos, hhr]]
      dsimp only [G]
      have hpow1 : ‖h‖ ^ (Module.finrank ℝ E - 1) * ‖h‖ ^ 2 =
          ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 1) := by
        rw [← pow_add, show Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ E + 1 by omega,
          ← Real.rpow_natCast]; push_cast; rfl
      have hpow2 : ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) * ‖h‖ ^ (1 - α) =
          ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 1) := by
        rw [← Real.rpow_add hh_pos]; congr 1; ring
      have hne1 : ‖h‖ ^ (Module.finrank ℝ E - 1) ≠ 0 := (pow_pos hh_pos _).ne'
      have hne2 : ‖h‖ ^ 2 ≠ 0 := (pow_pos hh_pos 2).ne'
      have hne3 : ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hh_pos _).ne'
      rw [div_mul_div_comm, hpow1, ← hpow2]; field_simp
    · have hne : ‖h‖ ≠ r₀ := by simpa [mem_sphere_zero_iff_norm] using hhsph
      rw [indicator_of_notMem (by
        simp only [mem_closedBall, dist_zero_right, not_le]
        exact lt_of_le_of_ne (not_lt.mp hhr) hne.symm)]
      simp [q, hhr]
  rw [integral_congr_ae hint_ae, integral_indicator isClosed_closedBall.measurableSet,
    integral_const_mul, ballSingularIntegral_def]
  set S := (volume : Measure E).toSphere.real univ
  have hrpow_mul : r₀ ^ (2 - α) * r₀ ^ (-(2 - α)) = 1 := by
    rw [← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero]
  have hconst : (S * r₀ ^ (2 - α) / (2 * (2 - α))) * (S⁻¹ * ((2 - α) * r₀ ^ (-(2 - α)))) =
      (1 / 2 : ℝ) := by
    have h1 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS_pos.ne'
    have h2 : (2 - α) / (2 - α) = 1 := div_self ha.ne'
    calc (S * r₀ ^ (2 - α) / (2 * (2 - α))) * (S⁻¹ * ((2 - α) * r₀ ^ (-(2 - α))))
        = (S * S⁻¹) * ((2 - α) / (2 - α)) * (r₀ ^ (2 - α) * r₀ ^ (-(2 - α))) / 2 := by
            field_simp [ha.ne']
      _ = 1 / 2 := by rw [h1, h2, hrpow_mul]; ring
  have _ := integrable_secondDiff_tempered (lam := 0) hu_diff hu_meas hu_bdd hα0 hα2 le_rfl
  set I := ∫ h in closedBall (0 : E) r₀, secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)
  change (1 / 2 : ℝ) * I = (S * r₀ ^ (2 - α) / (2 * (2 - α))) *
    (S⁻¹ * ((2 - α) * r₀ ^ (-(2 - α)) * I))
  linear_combination -I * hconst

/-- Beta-sphere expectation representation of `extSingularIntegral r₀ α u x` under uniform
sampling on the unit sphere and `Beta(α, 1)` radial sampling via `r = r₀ / t` on `(r₀, ∞)`. -/
theorem extSingularIntegral_eq_beta_sphere_expectation [Nontrivial E]
    {r₀ α : ℝ} {u : E → ℝ} {x : E}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) (hα2 : α < 2)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    extSingularIntegral r₀ α u x =
      ((volume : Measure E).toSphere.real Set.univ * r₀ ^ (-α) / (2 * α)) *
        ∫ p : sphere (0 : E) 1 × ℝ,
          secondDiff u x ((r₀ / p.2) • (p.1 : E))
          ∂((TauCeti.Probability.uniformSphereMeasure E).prod (betaMeasure α 1)) := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have _ : IsProbabilityMeasure (betaMeasure α 1) := isProbabilityMeasureBeta hα0 one_pos
  have hS_pos : 0 < (volume : Measure E).toSphere.real univ := toSphere_real_univ_pos
  have hG_meas : AEStronglyMeasurable (secondDiff u x) volume :=
    aestronglyMeasurable_secondDiff hu_meas x
  set q : ℝ → ℝ := fun r ↦ if r₀ < r then α * r₀ ^ α * r ^ (-1 - α) else 0
  have hq_meas : Measurable q := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hq_nonneg : ∀ r, 0 ≤ q r := fun r ↦ by
    dsimp only [q]; split_ifs with hr
    · exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hr₀.le _))
        (Real.rpow_nonneg (lt_trans hr₀ hr).le _)
    · exact le_rfl
  have hq_nonpos : ∀ r ≤ 0, q r = 0 := fun r hr ↦
    ite_eq_right fun h ↦ (hr.not_gt (lt_trans hr₀ h)).elim
  have hT_meas : Measurable (fun t : ℝ ↦ r₀ / t) := measurable_const.div measurable_id
  rw [integral_prod_map_polar_eq (T := fun t : ℝ ↦ r₀ / t) hT_meas hq_meas hq_nonneg hq_nonpos
    (map_const_div_betaMeasure_one hr₀ hα0) hG_meas]
  have hint_eq :
      (fun h : E ↦ (q ‖h‖ / ‖h‖ ^ (Module.finrank ℝ E - 1)) * secondDiff u x h) =
        ((closedBall (0 : E) r₀)ᶜ).indicator
          (fun h : E ↦ (α * r₀ ^ α) *
            (secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) := by
    ext h
    by_cases hh : h ∈ (closedBall (0 : E) r₀)ᶜ
    · have hhr : r₀ < ‖h‖ := by simpa [mem_closedBall] using hh
      have hh_pos : 0 < ‖h‖ := lt_trans hr₀ hhr
      have hpow_mul : ‖h‖ ^ (-1 - α) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) =
          ‖h‖ ^ (Module.finrank ℝ E - 1) := by
        rw [← Real.rpow_add hh_pos, ← Real.rpow_natCast ‖h‖ (Module.finrank ℝ E - 1),
          Nat.cast_sub hd, Nat.cast_one]; congr 1; ring
      have hne1 : ‖h‖ ^ (Module.finrank ℝ E - 1) ≠ 0 := (pow_pos hh_pos _).ne'
      have hne2 : ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hh_pos _).ne'
      rw [indicator_of_mem hh, show q ‖h‖ = α * r₀ ^ α * ‖h‖ ^ (-1 - α) by simp [q, hhr]]
      calc (α * r₀ ^ α * ‖h‖ ^ (-1 - α) / ‖h‖ ^ (Module.finrank ℝ E - 1)) * secondDiff u x h
          = α * r₀ ^ α *
              ((‖h‖ ^ (-1 - α) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) /
                ‖h‖ ^ (Module.finrank ℝ E - 1)) *
              (secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by field_simp
        _ = (α * r₀ ^ α) * (secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by
              rw [hpow_mul, div_self hne1, mul_one]
    · rw [indicator_of_notMem hh]; simp [q, show ‖h‖ ≤ r₀ by simpa [mem_closedBall] using hh]
  rw [hint_eq, integral_indicator isClosed_closedBall.measurableSet.compl, integral_const_mul,
    extSingularIntegral_eq_half_integral_secondDiff hr₀ hα0 hu_meas hu_bdd]
  set S := (volume : Measure E).toSphere.real univ
  have hrpow_mul : r₀ ^ (-α) * r₀ ^ α = 1 := by
    rw [← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero]
  have hconst : (S * r₀ ^ (-α) / (2 * α)) * (S⁻¹ * (α * r₀ ^ α)) = (1 / 2 : ℝ) := by
    calc (S * r₀ ^ (-α) / (2 * α)) * (S⁻¹ * (α * r₀ ^ α))
        = (S * S⁻¹) * (α / α) * (r₀ ^ (-α) * r₀ ^ α) * (1 / 2) := by ring
      _ = 1 / 2 := by rw [mul_inv_cancel₀ hS_pos.ne', div_self hα0.ne', hrpow_mul]; ring
  have _ := integrable_secondDiff_tempered (lam := 0) hu_diff hu_meas hu_bdd hα0 hα2 le_rfl
  set I := ∫ h in (closedBall (0 : E) r₀)ᶜ,
    secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)
  change (1 / 2 : ℝ) * I = (S * r₀ ^ (-α) / (2 * α)) * (S⁻¹ * (α * r₀ ^ α * I))
  linear_combination -I * hconst

end PolarPushforward

/-! ### 2. Support-Diameter Exterior Collapse (Eq. (20)) -/

section SupportDiameterCollapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `u` vanishes outside a bounded set `Ω` containing `x` with `Metric.diam Ω ≤ r₀`, then
`u y = 0` for all `y ∉ closedBall x r₀`. -/
theorem eq_zero_of_notMem_closedBall_of_diam_le {Ω : Set E} {u : E → ℝ} {x y : E} {r₀ : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hx : x ∈ Ω) (hu : ∀ z ∉ Ω, u z = 0)
    (hr₀ : Metric.diam Ω ≤ r₀) (hy : y ∉ closedBall x r₀) : u y = 0 := by
  refine hu y fun hyΩ ↦ hy ?_
  rw [mem_closedBall, dist_comm]
  exact (Metric.dist_le_diam_of_mem hΩ_bdd hx hyΩ).trans hr₀

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- When `Ω` is open and bounded with `x ∈ Ω` and `Metric.diam Ω ≤ r₀`, `u y = 0` for all `y`
satisfying `r₀ ≤ ‖x - y‖` in any nontrivial space `E`. -/
theorem eq_zero_of_diam_le_norm_sub_of_isOpen [Nontrivial E]
    {Ω : Set E} {u : E → ℝ} {x y : E} {r₀ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hx : x ∈ Ω)
    (hu : ∀ z ∉ Ω, u z = 0) (hr₀ : Metric.diam Ω ≤ r₀) (hy : r₀ ≤ ‖x - y‖) : u y = 0 := by
  refine hu y fun hyΩ ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open y hyΩ
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨v, hv⟩ := exists_norm_eq E (half_pos hε).le
    have hv_mem : x + v ∈ Ω := hball (by simpa [mem_ball, dist_eq_norm, hv] using half_lt_self hε)
    have hv_diam := Metric.dist_le_diam_of_mem hΩ_bdd hx hv_mem
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hv] at hv_diam
    have hnorm0 : ‖x - x‖ = 0 := by simp
    linarith
  · have hdir : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    let z : E := y + ((ε / 2) / ‖y - x‖) • (y - x)
    have hzy : z - y = ((ε / 2) / ‖y - x‖) • (y - x) := add_sub_cancel_left _ _
    have hz_ball : z ∈ ball y ε := by
      rw [mem_ball, dist_eq_norm, hzy, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdir]
      exact half_lt_self hε
    have hzx : z - x = (1 + (ε / 2) / ‖y - x‖) • (y - x) := by
      dsimp only [z]; rw [add_sub_right_comm, add_smul, one_smul]
    have hz_dist : dist x z = ‖y - x‖ + ε / 2 := by
      rw [dist_comm, dist_eq_norm, hzx, norm_smul, Real.norm_of_nonneg (by positivity),
        add_mul, one_mul, div_mul_cancel₀ _ hdir]
    have hz_diam := Metric.dist_le_diam_of_mem hΩ_bdd hx (hball hz_ball)
    rw [hz_dist, norm_sub_rev] at hz_diam
    linarith

/-- Support-diameter exterior collapse (Eq. (20)): when `u` vanishes outside a bounded domain `Ω`
containing `x` with `Metric.diam Ω ≤ r₀`, the exterior singular integral simplifies to
`(|S^{d - 1}| * r₀ ^ (-α) / α) * u x`. -/
theorem extSingularIntegral_eq_of_diam_le [Nontrivial E]
    {Ω : Set E} {u : E → ℝ} {x : E} {r₀ α : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hx : x ∈ Ω) (hu : ∀ z ∉ Ω, u z = 0)
    (hr₀ : Metric.diam Ω ≤ r₀) (hr₀_pos : 0 < r₀) (hα : 0 < α) :
    extSingularIntegral r₀ α u x =
      ((volume : Measure E).toSphere.real Set.univ * r₀ ^ (-α) / α) * u x := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hcongr : ∀ y ∈ (closedBall x r₀)ᶜ,
      (u x - u y) / ‖x - y‖ ^ ((d : ℝ) + α) = u x * ‖x - y‖ ^ (-((d : ℝ) + α)) := fun y hy ↦ by
    rw [eq_zero_of_notMem_closedBall_of_diam_le hΩ_bdd hx hu hr₀ hy, sub_zero,
      div_eq_mul_inv, Real.rpow_neg (norm_nonneg _)]
  rw [extSingularIntegral_def, setIntegral_congr_fun isClosed_closedBall.measurableSet.compl hcongr,
    integral_const_mul]
  have hpres := Measure.measurePreserving_sub_left (volume : Measure E) x
  have hemb := (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding
  have hpre : (fun h : E ↦ x - h) ⁻¹' (closedBall x r₀)ᶜ = (closedBall (0 : E) r₀)ᶜ := by
    ext h; simp [mem_closedBall, dist_eq_norm]
  have hshift : (∫ y in (closedBall x r₀)ᶜ, ‖x - y‖ ^ (-((d : ℝ) + α))) =
      ∫ h in (closedBall (0 : E) r₀)ᶜ, ‖h‖ ^ (-((d : ℝ) + α)) := by
    rw [← hpres.setIntegral_preimage_emb hemb, hpre]
    exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun h _ ↦ by simp
  have hint : Integrable ((closedBall (0 : E) r₀)ᶜ.indicator
      fun h : E ↦ ‖h‖ ^ (-((d : ℝ) + α))) volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
    exact (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hr₀_pos).mpr
      (by linarith)
  have hpol : (∫ h in (closedBall (0 : E) r₀)ᶜ, ‖h‖ ^ (-((d : ℝ) + α))) =
      (volume : Measure E).toSphere.real univ * r₀ ^ (-α) / α := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl,
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
    have hray : ∀ ξ : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (d - 1) •
          ((closedBall (0 : E) r₀)ᶜ).indicator (fun h : E ↦ ‖h‖ ^ (-((d : ℝ) + α)))
            (r • (ξ : E))) = r₀ ^ (-α) / α := fun ξ ↦ by
      have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) •
            ((closedBall (0 : E) r₀)ᶜ).indicator (fun h : E ↦ ‖h‖ ^ (-((d : ℝ) + α)))
              (r • (ξ : E)))
          ((Ioi r₀).indicator fun r : ℝ ↦ r ^ (-1 - α)) (Ioi 0) := fun r (hr : 0 < r) ↦ by
        dsimp only
        have hnorm : ‖r • (ξ : E)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.le]
        by_cases hmem : r₀ < r
        · have hm : r • (ξ : E) ∈ (closedBall (0 : E) r₀)ᶜ := by
            simpa [mem_closedBall, hnorm] using hmem
          rw [indicator_of_mem hm, indicator_of_mem hmem, smul_eq_mul, hnorm,
            ← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
          congr 1; ring
        · have hm : r • (ξ : E) ∉ (closedBall (0 : E) r₀)ᶜ := by
            simpa [mem_closedBall, hnorm] using hmem
          rw [indicator_of_notMem hm, indicator_of_notMem hmem, smul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hr₀_pos.le),
        integral_Ioi_rpow_of_lt (by linarith) hr₀_pos, show -1 - α + 1 = -α by ring]
      field_simp [hα.ne']
    rw [integral_congr_ae (ae_of_all _ hray), integral_const, smul_eq_mul,
      Measure.toSphere_real_apply_univ]
    ring
  rw [hshift, hpol]; ring

end SupportDiameterCollapse

/-! ### 3. Gamma-Sphere Expectations, Radial Truncation, and Rescaling (Eq. (17) & Appendix B.2) -/

section GammaSphereAndRescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polar coordinate representation over the unit sphere and `(0, ∞)` (lines 331–332). -/
theorem temperedSingularIntegral_eq_toSphere_Ioi [Nontrivial E]
    {lam α : ℝ} {u : E → ℝ} {x : E}
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 ≤ lam)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    temperedSingularIntegral lam α u x =
      (1 / 2 : ℝ) * ∫ ξ : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ),
          (secondDiff u x (r • (ξ : E)) / r ^ 2) * Real.exp (-lam * r) * r ^ (1 - α))
        ∂(volume : Measure E).toSphere := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hint := integrable_secondDiff_tempered hu_diff hu_meas hu_bdd hα0 hα2 hlam
  rw [temperedSingularIntegral_def, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
  have hnorm : ‖r • (ξ : E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.le]
  rw [smul_eq_mul, hnorm]
  have hexp : (Real.exp (lam * r))⁻¹ = Real.exp (-lam * r) := by rw [← Real.exp_neg, neg_mul]
  have hpow : r ^ (d - 1) / r ^ ((d : ℝ) + α) = r ^ (1 - α) / r ^ 2 := by
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one,
      ← Real.rpow_sub hr, ← Real.rpow_two, ← Real.rpow_sub hr]
    congr 1; ring
  calc r ^ (d - 1) * (secondDiff u x (r • (ξ : E)) / (Real.exp (lam * r) * r ^ ((d : ℝ) + α)))
      = secondDiff u x (r • (ξ : E)) * (Real.exp (lam * r))⁻¹ *
          (r ^ (d - 1) / r ^ ((d : ℝ) + α)) := by ring
    _ = secondDiff u x (r • (ξ : E)) * Real.exp (-lam * r) * (r ^ (1 - α) / r ^ 2) := by
          rw [hexp, hpow]
    _ = (secondDiff u x (r • (ξ : E)) / r ^ 2) * Real.exp (-lam * r) * r ^ (1 - α) := by ring

private lemma gammaMeasure_eq_withDensity_Ioi_ofReal {a r : ℝ} :
    gammaMeasure a r = volume.withDensity fun t ↦
      ENNReal.ofReal (if 0 < t then gammaPDFReal a r t else 0) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    ← restrict_withDensity measurableSet_Ioi]
  ext s hs
  rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Ioi),
    withDensity_apply _ hs, ← lintegral_indicator (hs.inter measurableSet_Ioi),
    ← lintegral_indicator hs]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : 0 < t
  · by_cases hm : t ∈ s <;> simp [ht, mem_Ioi, hm, gammaPDF]
  · rw [indicator_of_notMem (fun h : t ∈ s ∩ Ioi 0 ↦ ht h.2)]
    by_cases hm : t ∈ s
    · rw [indicator_of_mem hm, ite_eq_right (fun h ↦ (ht h).elim), ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hm]

/-- Radial `ε`-truncation bias bound (line 339): if `|secondDiff u x h| ≤ M * ‖h‖²` on
`Metric.ball 0 ε`, then the truncation error is at most
`(M * |S^{d - 1}| / (2 * (2 - α))) * ε^{2 - α}`. -/
theorem abs_temperedSingularIntegral_sub_truncated_le [Nontrivial E]
    {ε lam α M : ℝ} {u : E → ℝ} {x : E}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hα0 : 0 < α) (hα2 : α < 2) (hM : 0 ≤ M)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hbound : ∀ h ∈ ball (0 : E) ε, |secondDiff u x h| ≤ M * ‖h‖ ^ 2) :
    |temperedSingularIntegral lam α u x - truncatedTemperedSingularIntegral ε lam α u x| ≤
      (M * (volume : Measure E).toSphere.real Set.univ / (2 * (2 - α))) * ε ^ (2 - α) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hint := integrable_secondDiff_tempered hu_diff hu_meas hu_bdd hα0 hα2 hlam
  set F : E → ℝ := fun h ↦ secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α))
  have hsplit : ∫ h : E, F h =
      (∫ h in ball (0 : E) ε, F h) + ∫ h in (ball (0 : E) ε)ᶜ, F h :=
    (integral_add_compl (s := ball (0 : E) ε) measurableSet_ball hint).symm
  have hdiff_eq : temperedSingularIntegral lam α u x -
      truncatedTemperedSingularIntegral ε lam α u x =
      (1 / 2 : ℝ) * ∫ h in ball (0 : E) ε, F h := by
    rw [temperedSingularIntegral_def, truncatedTemperedSingularIntegral_def]
    change (1 / 2 : ℝ) * (∫ h : E, F h) - (1 / 2 : ℝ) * (∫ h in (ball (0 : E) ε)ᶜ, F h) = _
    rw [hsplit]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hexp_gt : -(d : ℝ) < 2 - ((d : ℝ) + α) := by linarith
  have hdom_ball : IntegrableOn (fun h : E ↦ M * ‖h‖ ^ (2 - ((d : ℝ) + α)))
      (ball (0 : E) ε) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (mu := volume) (R := ε) hexp_gt).const_mul M
  have hle_int : |∫ h in ball (0 : E) ε, F h| ≤
      ∫ h in ball (0 : E) ε, M * ‖h‖ ^ (2 - ((d : ℝ) + α)) :=
    (Real.norm_eq_abs _).symm.trans_le <| (norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_on hint.integrableOn.norm hdom_ball measurableSet_ball fun h hh ↦
        norm_secondDiff_div_le_on_ball hlam hM hbound hh d
  have hball_val : ∫ h in ball (0 : E) ε, M * ‖h‖ ^ (2 - ((d : ℝ) + α)) =
      (M * (volume : Measure E).toSphere.real univ / (2 - α)) * ε ^ (2 - α) := by
    rw [integral_const_mul, TauCeti.integral_norm_rpow_ball hexp_gt hε.le]
    have hball_vol : (d : ℝ) * (volume : Measure E).real (ball (0 : E) 1) =
        (volume : Measure E).toSphere.real univ := by
      have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := (volume : Measure E)) (R := 1)
      have hint1 : ∫ s in Ioo (0 : ℝ) 1, s ^ (d - 1) = (d : ℝ)⁻¹ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_pow, Nat.sub_add_cancel hd, zero_pow (Nat.pos_iff_ne_zero.mp hd), one_pow,
          sub_zero, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel, one_div]
      rw [hint1] at h
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
      rw [← h]; field_simp
    rw [show (d : ℝ) + (2 - ((d : ℝ) + α)) = 2 - α by ring, ← mul_assoc, hball_vol]; ring
  calc (1 / 2 : ℝ) * |∫ h in ball (0 : E) ε, F h|
      ≤ (1 / 2 : ℝ) * ((M * (volume : Measure E).toSphere.real univ / (2 - α)) * ε ^ (2 - α)) := by
        gcongr; exact hle_int.trans_eq hball_val
    _ = (M * (volume : Measure E).toSphere.real Set.univ / (2 * (2 - α))) * ε ^ (2 - α) := by
        field_simp

/-- Appendix B.2 (lines 727–730): parameter-free `Gamma(2 - α_H, 1)` importance-sampling
representation of `temperedSingularIntegral lam α u x` for `0 < α_H < 2`. -/
theorem temperedSingularIntegral_eq_rescaled_gamma_sphere_expectation [Nontrivial E]
    {lam α α_H : ℝ} {u : E → ℝ} {x : E}
    (hα0 : 0 < α) (hα2 : α < 2) (hαH0 : 0 < α_H) (hαH2 : α_H < 2) (hlam : 0 < lam)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    temperedSingularIntegral lam α u x =
      (1 / 2 : ℝ) * lam ^ α * (volume : Measure E).toSphere.real Set.univ * Real.Gamma (2 - α_H) *
        ∫ p : sphere (0 : E) 1 × ℝ,
          (secondDiff u x ((p.2 / lam) • (p.1 : E)) / p.2 ^ 2) * p.2 ^ (α_H - α)
          ∂((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α_H) 1)) := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have haH : 0 < 2 - α_H := sub_pos.mpr hαH2
  have _ : IsProbabilityMeasure (gammaMeasure (2 - α_H) 1) :=
    isProbabilityMeasure_gammaMeasure haH one_pos
  have hS_pos : 0 < (volume : Measure E).toSphere.real univ := toSphere_real_univ_pos
  set G : E → ℝ := fun h ↦ secondDiff u x h * ‖h‖ ^ (α_H - α - 2)
  have hG_meas : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_secondDiff hu_meas x).mul
      (measurable_norm.pow_const _).aestronglyMeasurable
  set q : ℝ → ℝ := fun r ↦ if 0 < r then lam * gammaPDFReal (2 - α_H) 1 (lam * r) else 0
  have hq_meas : Measurable q :=
    Measurable.ite measurableSet_Ioi
      (measurable_const.mul
        ((ProbabilityTheory.measurable_gammaPDFReal (2 - α_H) 1).comp (measurable_const_mul lam)))
      measurable_const
  have hq_nonneg : ∀ r, 0 ≤ q r := fun r ↦ by
    dsimp only [q]; split_ifs
    · exact mul_nonneg hlam.le (ProbabilityTheory.gammaPDFReal_nonneg haH one_pos _)
    · exact le_rfl
  have hq_nonpos : ∀ r ≤ 0, q r = 0 := fun r hr ↦ ite_eq_right fun h ↦ (hr.not_gt h).elim
  have hq_formula : ∀ r > 0, q r =
      lam ^ (2 - α_H) / Real.Gamma (2 - α_H) * r ^ (1 - α_H) * Real.exp (-(lam * r)) := by
    intro r hr
    have hlr : 0 < lam * r := mul_pos hlam hr
    dsimp only [q]
    rw [ite_eq_left hr, gammaPDFReal, ite_eq_left hlr.le, Real.one_rpow, one_mul,
      Real.mul_rpow hlam.le hr.le, show (2 - α_H) - 1 = 1 - α_H by ring]
    have hpow : lam * lam ^ (1 - α_H) = lam ^ (2 - α_H) := by
      rw [mul_comm, ← Real.rpow_add_one hlam.ne']; congr 1; ring
    calc lam * (1 / Real.Gamma (2 - α_H) * (lam ^ (1 - α_H) * r ^ (1 - α_H)) *
            Real.exp (-(lam * r)))
        = (lam * lam ^ (1 - α_H)) / Real.Gamma (2 - α_H) * r ^ (1 - α_H) *
            Real.exp (-(lam * r)) := by ring
      _ = lam ^ (2 - α_H) / Real.Gamma (2 - α_H) * r ^ (1 - α_H) *
            Real.exp (-(lam * r)) := by rw [hpow]
  have hscale : (gammaMeasure (2 - α_H) 1).map (lam⁻¹ * ·) =
      volume.withDensity fun r ↦ ENNReal.ofReal (q r) := by
    have h1 := TauCeti.Probability.gammaMeasure_map_const_mul (a := 2 - α_H) (r := 1)
      (inv_pos.mpr hlam)
    rw [div_inv_eq_mul, one_mul] at h1
    rw [h1, gammaMeasure_eq_withDensity_Ioi_ofReal]
    congr 1; ext r; congr 1
    by_cases hr : 0 < r
    · rw [ite_eq_left hr, hq_formula r hr, gammaPDFReal, ite_eq_left hr.le,
        show (2 - α_H) - 1 = 1 - α_H by ring]
    · simp [q, hr]
  have hG_eq : EventuallyEq
      (ae ((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α_H) 1)))
      (fun p : sphere (0 : E) 1 × ℝ ↦
        (secondDiff u x ((p.2 / lam) • (p.1 : E)) / p.2 ^ 2) * p.2 ^ (α_H - α))
      (fun p ↦ lam ^ (α_H - α - 2) * G ((lam⁻¹ * p.2) • (p.1 : E))) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_gammaMeasure (2 - α_H) 1)] with p hp
    have hr_pos : 0 < p.2 / lam := div_pos hp hlam
    have hnorm : ‖(p.2 / lam) • (p.1 : E)‖ = p.2 / lam := by
      rw [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg hr_pos.le]
    dsimp only [G]
    rw [show lam⁻¹ * p.2 = p.2 / lam by ring, hnorm, Real.div_rpow hp.le hlam.le,
      div_eq_mul_inv (secondDiff u x ((p.2 / lam) • (p.1 : E))), ← Real.rpow_two p.2,
      ← Real.rpow_neg hp.le]
    have hlam_ne : lam ^ (α_H - α - 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    have hp_pow : p.2 ^ (-2 : ℝ) * p.2 ^ (α_H - α) = p.2 ^ (α_H - α - 2) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    calc (secondDiff u x ((p.2 / lam) • (p.1 : E)) * p.2 ^ (-2 : ℝ)) * p.2 ^ (α_H - α)
        = secondDiff u x ((p.2 / lam) • (p.1 : E)) * (p.2 ^ (-2 : ℝ) * p.2 ^ (α_H - α)) := by ring
      _ = secondDiff u x ((p.2 / lam) • (p.1 : E)) * p.2 ^ (α_H - α - 2) := by rw [hp_pow]
      _ = lam ^ (α_H - α - 2) *
            (secondDiff u x ((p.2 / lam) • (p.1 : E)) *
              (p.2 ^ (α_H - α - 2) / lam ^ (α_H - α - 2))) := by field_simp [hlam_ne]
  rw [integral_congr_ae hG_eq, integral_const_mul,
    integral_prod_map_polar_eq (measurable_const_mul lam⁻¹) hq_meas hq_nonneg hq_nonpos
      hscale hG_meas]
  have hcongr_vol :
      (fun h : E ↦ (q ‖h‖ / ‖h‖ ^ (Module.finrank ℝ E - 1)) * G h) =ᵐ[volume]
        fun h : E ↦ (lam ^ (2 - α_H) / Real.Gamma (2 - α_H)) *
          (secondDiff u x h /
            (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) := by
    filter_upwards [(volume : Measure E).ae_ne 0] with h hh
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    rw [hq_formula ‖h‖ hh_pos, Real.exp_neg, ← one_div]
    dsimp only [G]
    have hpow : ‖h‖ ^ (1 - α_H) * ‖h‖ ^ (α_H - α - 2) *
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) = ‖h‖ ^ (Module.finrank ℝ E - 1) := by
      rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos,
        ← Real.rpow_natCast ‖h‖ (Module.finrank ℝ E - 1), Nat.cast_sub hd, Nat.cast_one]
      congr 1; ring
    have hne1 : ‖h‖ ^ (Module.finrank ℝ E - 1) ≠ 0 := (pow_pos hh_pos _).ne'
    have hne2 : ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hh_pos _).ne'
    have hexp_ne : Real.exp (lam * ‖h‖) ≠ 0 := Real.exp_ne_zero _
    calc (lam ^ (2 - α_H) / Real.Gamma (2 - α_H) * ‖h‖ ^ (1 - α_H) * (1 / Real.exp (lam * ‖h‖)) /
            ‖h‖ ^ (Module.finrank ℝ E - 1)) * (secondDiff u x h * ‖h‖ ^ (α_H - α - 2))
        = (lam ^ (2 - α_H) / Real.Gamma (2 - α_H)) *
            ((‖h‖ ^ (1 - α_H) * ‖h‖ ^ (α_H - α - 2) *
              ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) / ‖h‖ ^ (Module.finrank ℝ E - 1)) *
            (secondDiff u x h /
              (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) := by field_simp
      _ = (lam ^ (2 - α_H) / Real.Gamma (2 - α_H)) *
            (secondDiff u x h /
              (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) := by
            rw [hpow, div_self hne1, mul_one]
  rw [integral_congr_ae hcongr_vol, integral_const_mul, temperedSingularIntegral_def]
  set S := (volume : Measure E).toSphere.real univ
  have hΓ_ne : Real.Gamma (2 - α_H) ≠ 0 := (Real.Gamma_pos_of_pos haH).ne'
  have hlam_pow : lam ^ α * lam ^ (α_H - α - 2) * lam ^ (2 - α_H) = 1 := by
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam,
      show α + (α_H - α - 2) + (2 - α_H) = 0 by ring, Real.rpow_zero]
  have hconst : ((1 / 2 : ℝ) * lam ^ α * S * Real.Gamma (2 - α_H)) *
      (lam ^ (α_H - α - 2) * (S⁻¹ * (lam ^ (2 - α_H) / Real.Gamma (2 - α_H)))) = (1 / 2 : ℝ) := by
    calc ((1 / 2 : ℝ) * lam ^ α * S * Real.Gamma (2 - α_H)) *
          (lam ^ (α_H - α - 2) * (S⁻¹ * (lam ^ (2 - α_H) / Real.Gamma (2 - α_H))))
        = (1 / 2 : ℝ) * (S * S⁻¹) * (Real.Gamma (2 - α_H) / Real.Gamma (2 - α_H)) *
            (lam ^ α * lam ^ (α_H - α - 2) * lam ^ (2 - α_H)) := by ring
      _ = 1 / 2 := by rw [mul_inv_cancel₀ hS_pos.ne', div_self hΓ_ne, hlam_pow]; ring
  have _ := integrable_secondDiff_tempered hu_diff hu_meas hu_bdd hα0 hα2 hlam.le
  have _ := hαH0
  set I := ∫ h : E,
    secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))
  change (1 / 2 : ℝ) * I = ((1 / 2 : ℝ) * lam ^ α * S * Real.Gamma (2 - α_H)) *
    (lam ^ (α_H - α - 2) * (S⁻¹ * (lam ^ (2 - α_H) / Real.Gamma (2 - α_H) * I)))
  linear_combination -I * hconst

/-- Eq. (17): Gamma-sphere expectation representation of `temperedSingularIntegral lam α u x`
under uniform sampling on `S^{d - 1}` and `Gamma(2 - α, lam)` radial sampling. -/
theorem temperedSingularIntegral_eq_gamma_sphere_expectation [Nontrivial E]
    {lam α : ℝ} {u : E → ℝ} {x : E}
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    temperedSingularIntegral lam α u x =
      (1 / 2 : ℝ) * (volume : Measure E).toSphere.real Set.univ *
        (Real.Gamma (2 - α) / lam ^ (2 - α)) *
          ∫ p : sphere (0 : E) 1 × ℝ,
            secondDiff u x (p.2 • (p.1 : E)) / p.2 ^ 2
            ∂((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) lam)) := by
  have ha : 0 < 2 - α := sub_pos.mpr hα2
  have _ : IsProbabilityMeasure (gammaMeasure (2 - α) 1) :=
    isProbabilityMeasure_gammaMeasure ha one_pos
  have _ : IsProbabilityMeasure (gammaMeasure (2 - α) lam) :=
    isProbabilityMeasure_gammaMeasure ha hlam
  rw [temperedSingularIntegral_eq_rescaled_gamma_sphere_expectation hα0 hα2 hα0 hα2 hlam
    hu_diff hu_meas hu_bdd]
  have hscale : (gammaMeasure (2 - α) 1).map (lam⁻¹ * ·) = gammaMeasure (2 - α) lam := by
    simpa [div_inv_eq_mul] using
      TauCeti.Probability.gammaMeasure_map_const_mul (a := 2 - α) (r := 1) (inv_pos.mpr hlam)
  have hmap_prod :
      ((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) 1)).map
          (Prod.map id (lam⁻¹ * ·)) =
        (TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) lam) := by
    rw [← Measure.map_prod_map (TauCeti.Probability.uniformSphereMeasure E)
      (gammaMeasure (2 - α) 1) measurable_id (measurable_const_mul lam⁻¹), Measure.map_id, hscale]
  set F : sphere (0 : E) 1 × ℝ → ℝ := fun p ↦ secondDiff u x (p.2 • (p.1 : E)) / p.2 ^ 2
  have hF_aem : AEStronglyMeasurable F
      ((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) lam)) := by
    set q : ℝ → ℝ := fun r ↦ if 0 < r then gammaPDFReal (2 - α) lam r else 0
    have hq_meas : Measurable q :=
      Measurable.ite measurableSet_Ioi (ProbabilityTheory.measurable_gammaPDFReal (2 - α) lam)
        measurable_const
    have hq_nonpos : ∀ r ≤ 0, q r = 0 := fun r hr ↦ ite_eq_right fun h ↦ (hr.not_gt h).elim
    have hG_meas : AEStronglyMeasurable (fun h : E ↦ secondDiff u x h / ‖h‖ ^ 2) volume :=
      ((aestronglyMeasurable_secondDiff hu_meas x).aemeasurable.div
        (measurable_norm.pow_const 2).aemeasurable).aestronglyMeasurable
    have hpolar : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) :=
      measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
    have hG_prod : AEStronglyMeasurable (fun p : sphere (0 : E) 1 × ℝ ↦
        secondDiff u x (p.2 • (p.1 : E)) / ‖p.2 • (p.1 : E)‖ ^ 2)
        ((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) lam)) := by
      rw [gammaMeasure_eq_withDensity_Ioi_ofReal]
      exact (by rw [map_polar_uniformSphereMeasure_prod_withDensity hq_meas hq_nonpos]
                exact hG_meas.mono_ac (withDensity_absolutelyContinuous _ _) :
        AEStronglyMeasurable (fun h : E ↦ secondDiff u x h / ‖h‖ ^ 2) _).comp_measurable hpolar
    refine hG_prod.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_pos_gammaMeasure (2 - α) lam)] with p hp
    simp [F, norm_smul, norm_eq_of_mem_sphere p.1, Real.norm_of_nonneg hp.le]
  have hint_pull :
      (∫ p : sphere (0 : E) 1 × ℝ, F p
          ∂((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) lam))) =
        lam ^ 2 *
          ∫ p : sphere (0 : E) 1 × ℝ,
            (secondDiff u x ((p.2 / lam) • (p.1 : E)) / p.2 ^ 2) * p.2 ^ (α - α)
            ∂((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) 1)) := by
    have h1 := integral_map
      (μ := (TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) 1))
      (measurable_id.prodMap (measurable_const_mul lam⁻¹)).aemeasurable
      (by rwa [hmap_prod])
    rw [hmap_prod] at h1
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    change secondDiff u x ((lam⁻¹ * p.2) • (p.1 : E)) / (lam⁻¹ * p.2) ^ 2 =
      lam ^ 2 * ((secondDiff u x ((p.2 / lam) • (p.1 : E)) / p.2 ^ 2) * p.2 ^ (α - α))
    rw [sub_self, Real.rpow_zero, mul_one, show lam⁻¹ * p.2 = p.2 / lam by ring]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
  rw [hint_pull]
  have hlam_pow : lam ^ (2 - α) = lam ^ 2 * lam ^ (-α) := by
    rw [show (2 : ℝ) - α = 2 + (-α) by ring, Real.rpow_add hlam, Real.rpow_two]
  have hmul : lam ^ α * lam ^ (-α) = 1 := by
    rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
  have hlam_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  have hlam_neg_ne : lam ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  rw [hlam_pow]
  set J := ∫ p : sphere (0 : E) 1 × ℝ,
    (secondDiff u x ((p.2 / lam) • (p.1 : E)) / p.2 ^ 2) * p.2 ^ (α - α)
    ∂((TauCeti.Probability.uniformSphereMeasure E).prod (gammaMeasure (2 - α) 1))
  set S := (volume : Measure E).toSphere.real Set.univ
  have hcancel : lam ^ α * (lam ^ 2 * lam ^ (-α)) / lam ^ 2 = 1 := by
    calc lam ^ α * (lam ^ 2 * lam ^ (-α)) / lam ^ 2
        = (lam ^ α * lam ^ (-α)) * (lam ^ 2 / lam ^ 2) := by ring
      _ = 1 * 1 := by rw [hmul, div_self hlam_ne]
      _ = 1 := one_mul 1
  calc (1 / 2 : ℝ) * lam ^ α * S * Real.Gamma (2 - α) * J
      = ((1 / 2 : ℝ) * S * (Real.Gamma (2 - α) / (lam ^ 2 * lam ^ (-α))) * (lam ^ 2 * J)) *
          (lam ^ α * (lam ^ 2 * lam ^ (-α)) / lam ^ 2) := by field_simp [hlam_ne, hlam_neg_ne]
    _ = (1 / 2 : ℝ) * S * (Real.Gamma (2 - α) / (lam ^ 2 * lam ^ (-α))) * (lam ^ 2 * J) := by
          rw [hcancel, mul_one]

end GammaSphereAndRescaling

end Papers.arxiv_2406_11708
