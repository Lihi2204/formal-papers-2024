module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián H. Zanette, Inés Samengo, "The
   Emergence of the Normal Distribution in Deterministic Chaotic Maps", arXiv:2404.03808 (v1),
   https://arxiv.org/abs/2404.03808v1, DOI: https://doi.org/10.3390/e26010051. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Papers.arxiv_2404_03808.Definitions
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Arcsine.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# The Logistic Map: Full Chaos and Intermittency

Formalizes Section 4 and the logistic-map part of Appendix A of
Zanette and Samengo, *The Emergence of the Normal Distribution in Deterministic Chaotic Maps*
(`arXiv:2404.03808v1`).

## Main results

- `densityMeasure_arcsinePDFReal`, `densityMean_arcsinePDFReal`, `densityVariance_arcsinePDFReal`:
  `arcsinePDFReal` induces `arcsineMeasure` with mean `1 / 2` and variance `1 / 8`
  (`\ref{rhologistic}`).
- `measurePreserving_tentMap_uniformMeasure`, `map_uniformMeasure_ulamVonNeumannMap`,
  `measurePreserving_fullLogisticMap_arcsineMeasure`,
  `isInvariantDensity_fullLogisticMap_arcsinePDFReal`: invariance of `arcsineMeasure` and
  `arcsinePDFReal` under `fullLogisticMap` (`\ref{logistic}`, `\ref{rhologistic}`).
- `fullLogisticMap_iterate_sin_sq`, `fullLogisticMap_iterate_of_mem_Icc`: exact solution
  `f^{[t]}(\sin^2 \xi_0) = \sin^2(2^t \xi_0)` (`\ref{appA4}`).
- `integral_sin_sq_mul_sin_sq`, `integral_sqrt_div_one_sub_mul_sin_sq_arcsin`: exact
  trigonometric and `arcsin` integrals (`\ref{appA5}`).
- `autocovariance_fullLogisticMap_arcsineMeasure_eq_zero`,
  `sumVariance_fullLogisticMap_arcsineMeasure`,
  `tendsto_sumVariance_fullLogisticMap_arcsineMeasure`: zero lag-`k` autocovariances (`k ≥ 1`) and
  constant `sumVariance = 1 / 8` (`\ref{appA6}`).
- `twoTermSum_not_even_about_half`, `twoTermSum_not_odd_about_half`,
  `integral_cubed_normalizedSum_two_fullLogisticMap_arcsineMeasure`,
  `map_neg_normalizedSum_two_ne_self`: asymmetry of `s_2` and nonzero third moment `-3/(64√2)`.
- `periodThreeThreshold`, `periodThreeThreshold_sq_sub`, `periodThreeThreshold_bounds`: period-3
  saddle-node parameter `λ₃ = 1 + 2√2` (Section 4).

## Source correspondence

- `(\ref{logistic})`–`(\ref{rhologistic})`: `Dynamics.logisticMap`, `Dynamics.fullLogisticMap`,
  `TauCeti.Probability.arcsinePDFReal`, `isInvariantDensity_fullLogisticMap_arcsinePDFReal`.
- `(\ref{appA4})`–`(\ref{appA6})`: `fullLogisticMap_iterate_sin_sq`,
  `integral_sin_sq_mul_sin_sq`, `integral_sqrt_div_one_sub_mul_sin_sq_arcsin`,
  `autocovariance_fullLogisticMap_arcsineMeasure_eq_zero`,
  `sumVariance_fullLogisticMap_arcsineMeasure`.
-/

public section

namespace Papers.arxiv_2404_03808

open MeasureTheory ProbabilityTheory Filter Topology Set Dynamics TauCeti.Probability
open scoped ENNReal BigOperators

section ArcsineDensityAndMoments

/-- The `densityMeasure` induced by `TauCeti.Probability.arcsinePDFReal` equals
`TauCeti.Probability.arcsineMeasure` (`\ref{rhologistic}`). -/
theorem densityMeasure_arcsinePDFReal : densityMeasure arcsinePDFReal = arcsineMeasure := by
  rw [densityMeasure_def, arcsineMeasure_eq_withDensity]
  congr 1
  ext x
  exact (arcsinePDF_eq_ofReal x).symm

/-- `TauCeti.Probability.arcsinePDFReal` is Lebesgue integrable on `ℝ`. -/
theorem integrable_arcsinePDFReal : Integrable arcsinePDFReal :=
  integrable_of_eq_withDensity (ν := arcsineMeasure) densityMeasure_arcsinePDFReal.symm
    measurable_arcsinePDFReal.aemeasurable (Filter.Eventually.of_forall arcsinePDFReal_nonneg)

/-- The arcsine density integrates to `1` over `ℝ`. -/
theorem integral_arcsinePDFReal : ∫ x, arcsinePDFReal x = 1 := by
  have h := integral_withDensity_ofReal (μ := volume) measurable_arcsinePDFReal.aemeasurable
    (Filter.Eventually.of_forall arcsinePDFReal_nonneg) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← densityMeasure_def, densityMeasure_arcsinePDFReal,
    integral_const, probReal_univ] at h
  exact h.symm

/-- The mean of the arcsine density (`\ref{rhologistic}`) is `1 / 2`. -/
theorem densityMean_arcsinePDFReal : densityMean arcsinePDFReal = 1 / 2 := by
  rw [← integral_id_densityMeasure arcsinePDFReal_nonneg measurable_arcsinePDFReal,
    densityMeasure_arcsinePDFReal, integral_id_arcsineMeasure]

/-- The identity random variable has finite second moment under `arcsineMeasure`. -/
theorem memLp_id_two_arcsineMeasure : MemLp id 2 arcsineMeasure :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_pow_arcsineMeasure 2)

/-- The variance of the arcsine density (`\ref{rhologistic}`) is `1 / 8`. -/
theorem densityVariance_arcsinePDFReal : densityVariance arcsinePDFReal = 1 / 8 := by
  rw [← variance_id_densityMeasure arcsinePDFReal_nonneg measurable_arcsinePDFReal
      integrable_arcsinePDFReal integral_arcsinePDFReal
      (densityMeasure_arcsinePDFReal.symm ▸ memLp_id_two_arcsineMeasure),
    densityMeasure_arcsinePDFReal, variance_id_arcsineMeasure]

/-- Reflection symmetry `\rho_x(1 - x) = \rho_x(x)` of the arcsine density around `1 / 2`. -/
theorem arcsinePDFReal_one_sub (x : ℝ) : arcsinePDFReal (1 - x) = arcsinePDFReal x := by
  have hmem : (1 - x ∈ Ioo (0 : ℝ) 1) ↔ (x ∈ Ioo (0 : ℝ) 1) := by
    simp only [mem_Ioo]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [arcsinePDFReal_of_mem (hmem.mpr hx), arcsinePDFReal_of_mem hx,
      show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring]
  · rw [arcsinePDFReal_of_notMem (fun h ↦ hx (hmem.mp h)), arcsinePDFReal_of_notMem hx]

/-- Symmetry of the arcsine density around `\bar x = 1 / 2`: `\rho_x(1/2 + δ) = \rho_x(1/2 - δ)`. -/
theorem arcsinePDFReal_symm_half (δ : ℝ) :
    arcsinePDFReal (1 / 2 + δ) = arcsinePDFReal (1 / 2 - δ) := by
  rw [show (1 / 2 + δ : ℝ) = 1 - (1 / 2 - δ) by ring, arcsinePDFReal_one_sub]

end ArcsineDensityAndMoments

section UlamVonNeumannPushforwardAndInvariance

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private lemma map_tentMap_branch {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ} (hc : |c| = 2)
    (hderiv : ∀ x ∈ s, HasDerivWithinAt tentMap c s x) (hinj : InjOn tentMap s)
    (him : tentMap '' s = Ioo (0 : ℝ) 1) :
    (volume.restrict s).map tentMap = (2⁻¹ : ℝ≥0∞) • volume.restrict (Ioo (0 : ℝ) 1) := by
  have h1 : ENNReal.ofReal |c| * (2⁻¹ : ℝ≥0∞) = 1 := by
    rw [hc, ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hdens : (volume.restrict s).withDensity
      (fun t ↦ ENNReal.ofReal |c| * (fun _ : ℝ ↦ (2⁻¹ : ℝ≥0∞)) (tentMap t)) =
      volume.restrict s := by
    rw [withDensity_const, h1, one_smul]
  rw [← hdens,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (φ := tentMap) (φ' := fun _ ↦ c)
      (f := fun _ ↦ 2⁻¹) hs hderiv hinj,
    him, withDensity_const]

private lemma hasDerivAt_ulamVonNeumannMap (u : ℝ) :
    HasDerivAt ulamVonNeumannMap
      (Real.pi * Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2)) u := by
  have harg : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) u := by
    simpa using ((hasDerivAt_id u).const_mul Real.pi).div_const 2
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t / 2))
      (Real.cos (Real.pi * u / 2) * (Real.pi / 2)) u := (Real.hasDerivAt_sin _).comp u harg
  have hder : 2 * Real.sin (Real.pi * u / 2) ^ (2 - 1) *
      (Real.cos (Real.pi * u / 2) * (Real.pi / 2)) =
      Real.pi * Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2) := by
    norm_num; ring
  rw [ulamVonNeumannMap_def]
  exact hder ▸ hsin.pow 2

private lemma image_ulamVonNeumannMap_Ioo : ulamVonNeumannMap '' Ioo 0 1 = Ioo 0 1 := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    exact ⟨ulamVonNeumannMap_zero ▸
        strictMonoOn_ulamVonNeumannMap ⟨le_rfl, zero_le_one⟩ hu01 hu.1,
      ulamVonNeumannMap_one ▸
        strictMonoOn_ulamVonNeumannMap hu01 ⟨zero_le_one, le_rfl⟩ hu.2⟩
  · intro hx
    obtain ⟨u, hu, rfl⟩ := image_ulamVonNeumannMap_unitInterval.symm ▸ Ioo_subset_Icc_self hx
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩
    · intro h0; rw [← h0, ulamVonNeumannMap_zero] at hx; exact lt_irrefl 0 hx.1
    · intro h1; rw [h1, ulamVonNeumannMap_one] at hx; exact lt_irrefl 1 hx.2

/-- The standard tent map `Dynamics.tentMap` preserves `uniformMeasure 0 1`. -/
theorem measurePreserving_tentMap_uniformMeasure :
    MeasurePreserving tentMap (uniformMeasure 0 1) (uniformMeasure 0 1) := by
  refine ⟨continuous_tentMap.measurable, ?_⟩
  have hdiff : Ioo (0 : ℝ) 1 \ {1 / 2} = Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 := by
    ext x
    simp only [Set.mem_sdiff, mem_Ioo, Set.mem_singleton_iff, mem_union]
    refine ⟨fun ⟨⟨h0, h1⟩, hne⟩ ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr ⟨hgt, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨⟨h0, by linarith⟩, by linarith⟩
      · exact ⟨⟨by linarith, h1⟩, by linarith⟩
  have hIoo_ae : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 := by
    rw [← hdiff]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (by simp))).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hsplit : uniformMeasure 0 1 =
      volume.restrict (Ioo (0 : ℝ) (1 / 2)) + volume.restrict (Ioo (1 / 2 : ℝ) 1) := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.restrict_congr_set hIoo_ae,
      Measure.restrict_union hdisj measurableSet_Ioo]
  have hleft_im : tentMap '' Ioo (0 : ℝ) (1 / 2) = Ioo (0 : ℝ) 1 := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ?_, fun hy ↦ ⟨y / 2, ⟨by linarith [hy.1],
      by linarith [hy.2]⟩, by rw [tentMap_of_le_half (by linarith [hy.2])]; ring⟩⟩
    rw [tentMap_of_le_half hx.2.le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hright_im : tentMap '' Ioo (1 / 2 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ?_, fun hy ↦ ⟨1 - y / 2, ⟨by linarith [hy.2],
      by linarith [hy.1]⟩, by rw [tentMap_of_half_le (by linarith [hy.2])]; ring⟩⟩
    rw [tentMap_of_half_le hx.1.le]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hleft_deriv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivWithinAt tentMap 2 (Ioo (0 : ℝ) (1 / 2)) x := fun x hx ↦ by
    have hev : tentMap =ᶠ[nhds x] fun t : ℝ ↦ 2 * t := by
      filter_upwards [isOpen_Iio.mem_nhds hx.2] with t ht
      exact tentMap_of_le_half (le_of_lt ht)
    exact ((by simpa using (hasDerivAt_id x).const_mul 2 :
      HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x).congr_of_eventuallyEq hev).hasDerivWithinAt
  have hright_deriv : ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivWithinAt tentMap (-2) (Ioo (1 / 2 : ℝ) 1) x := fun x hx ↦ by
    have hev : tentMap =ᶠ[nhds x] fun t : ℝ ↦ 2 * (1 - t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx.1] with t ht
      exact tentMap_of_half_le (le_of_lt ht)
    exact ((by simpa using ((hasDerivAt_id x).const_sub 1).const_mul 2 :
      HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) x).congr_of_eventuallyEq hev).hasDerivWithinAt
  have hleft := map_tentMap_branch measurableSet_Ioo (by norm_num : |(2 : ℝ)| = 2) hleft_deriv
    (strictMonoOn_tentMap_left.injOn.mono Ioo_subset_Icc_self) hleft_im
  have hright := map_tentMap_branch measurableSet_Ioo (by norm_num : |(-2 : ℝ)| = 2) hright_deriv
    (strictAntiOn_tentMap_right.injOn.mono Ioo_subset_Icc_self) hright_im
  conv_lhs => rw [hsplit]
  rw [Measure.map_add _ _ continuous_tentMap.measurable, hleft, hright, ← add_smul,
    ENNReal.inv_two_add_inv_two, one_smul, uniformMeasure_zero_one_eq_restrict_Ioo]

/-- Pushing forward `uniformMeasure 0 1` along `Dynamics.ulamVonNeumannMap` yields
`TauCeti.Probability.arcsineMeasure`. -/
theorem map_uniformMeasure_ulamVonNeumannMap :
    (uniformMeasure 0 1).map ulamVonNeumannMap = arcsineMeasure := by
  let φ' : ℝ → ℝ := fun u ↦ Real.pi * Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ulamVonNeumannMap (φ' u) (Ioo (0 : ℝ) 1) u :=
    fun u _ ↦ (hasDerivAt_ulamVonNeumannMap u).hasDerivWithinAt
  have hinj : InjOn ulamVonNeumannMap (Ioo (0 : ℝ) 1) :=
    injOn_ulamVonNeumannMap_unitInterval.mono Ioo_subset_Icc_self
  have hweight : (fun u : ℝ ↦ ENNReal.ofReal |φ' u| * arcsinePDF (ulamVonNeumannMap u)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have harg_pos : 0 < Real.pi * u / 2 := by positivity [Real.pi_pos, hu.1]
    have harg_lt : Real.pi * u / 2 < Real.pi / 2 := by
      have : Real.pi * u < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hu.2
      linarith
    have hsin_pos : 0 < Real.sin (Real.pi * u / 2) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos (Real.pi * u / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
    have hφ'_pos : 0 < φ' u := by dsimp only [φ']; positivity [Real.pi_pos]
    have hx_mem : ulamVonNeumannMap u ∈ Ioo (0 : ℝ) 1 :=
      image_ulamVonNeumannMap_Ioo ▸ mem_image_of_mem ulamVonNeumannMap hu
    have hprod : ulamVonNeumannMap u * (1 - ulamVonNeumannMap u) =
        (Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2)) ^ 2 := by
      rw [ulamVonNeumannMap_apply]
      linear_combination
        -(Real.sin (Real.pi * u / 2) ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * u / 2)
    have hsqrt : √(ulamVonNeumannMap u * (1 - ulamVonNeumannMap u)) =
        Real.sin (Real.pi * u / 2) * Real.cos (Real.pi * u / 2) := by
      rw [hprod, Real.sqrt_sq (mul_pos hsin_pos hcos_pos).le]
    rw [abs_of_pos hφ'_pos, arcsinePDF_eq_ofReal, arcsinePDFReal_of_mem hx_mem,
      ← ENNReal.ofReal_mul hφ'_pos.le, hsqrt]
    have hcancel : φ' u * (1 / (Real.pi * (Real.sin (Real.pi * u / 2) *
        Real.cos (Real.pi * u / 2)))) = 1 := by
      dsimp only [φ']; field_simp [Real.pi_pos.ne', hsin_pos.ne', hcos_pos.ne']
    rw [hcancel, ENNReal.ofReal_one]
  have hind : (Ioo (0 : ℝ) 1).indicator arcsinePDF = arcsinePDF := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp [hx]
    · simp [hx, arcsinePDF_eq_ofReal]
  calc (uniformMeasure 0 1).map ulamVonNeumannMap
      = (volume.restrict (Ioo (0 : ℝ) 1)).map ulamVonNeumannMap := by
        rw [uniformMeasure_zero_one_eq_restrict_Ioo]
    _ = ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
          fun u ↦ ENNReal.ofReal |φ' u| * arcsinePDF (ulamVonNeumannMap u)).map
            ulamVonNeumannMap := by rw [withDensity_congr_ae hweight, withDensity_const, one_smul]
    _ = (volume.restrict (ulamVonNeumannMap '' Ioo (0 : ℝ) 1)).withDensity arcsinePDF :=
        TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (φ := ulamVonNeumannMap)
          (φ' := φ') (f := arcsinePDF) measurableSet_Ioo hderiv hinj
    _ = arcsineMeasure := by
        rw [image_ulamVonNeumannMap_Ioo, ← withDensity_indicator measurableSet_Ioo, hind,
          arcsineMeasure_eq_withDensity]

/-- The fully chaotic logistic map `Dynamics.fullLogisticMap` (`\lambda = 4`) preserves
`TauCeti.Probability.arcsineMeasure` (`\ref{logistic}`, `\ref{rhologistic}`). -/
theorem measurePreserving_fullLogisticMap_arcsineMeasure :
    MeasurePreserving fullLogisticMap arcsineMeasure arcsineMeasure := by
  refine ⟨continuous_fullLogisticMap.measurable, ?_⟩
  have hcomp : fullLogisticMap ∘ ulamVonNeumannMap = ulamVonNeumannMap ∘ tentMap :=
    funext fun u ↦ (ulamVonNeumannMap_tentMap u).symm
  rw [← map_uniformMeasure_ulamVonNeumannMap,
    Measure.map_map continuous_fullLogisticMap.measurable continuous_ulamVonNeumannMap.measurable,
    hcomp,
    ← Measure.map_map continuous_ulamVonNeumannMap.measurable continuous_tentMap.measurable,
    measurePreserving_tentMap_uniformMeasure.map_eq]

/-- `TauCeti.Probability.arcsinePDFReal` is an invariant probability density for
`Dynamics.fullLogisticMap` (`\ref{rhologistic}`). -/
theorem isInvariantDensity_fullLogisticMap_arcsinePDFReal :
    IsInvariantDensity fullLogisticMap arcsinePDFReal := by
  refine ⟨arcsinePDFReal_nonneg, integrable_arcsinePDFReal, integral_arcsinePDFReal,
    continuous_fullLogisticMap.measurable, ?_⟩
  rw [densityMeasure_arcsinePDFReal]
  exact measurePreserving_fullLogisticMap_arcsineMeasure.map_eq

end UlamVonNeumannPushforwardAndInvariance

section ExactSolutionAndTrigIntegrals

/-- **Exact solution of the fully chaotic logistic map** (`\ref{appA4}`): for all `t : ℕ` and
`ξ₀ : ℝ`, `f^{[t]}(\sin^2 \xi_0) = \sin^2(2^t \xi_0)`. -/
theorem fullLogisticMap_iterate_sin_sq (t : ℕ) (ξ₀ : ℝ) :
    (fullLogisticMap^[t]) (Real.sin ξ₀ ^ 2) = Real.sin ((2 : ℝ) ^ t * ξ₀) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, fullLogisticMap_apply]
    have hsin2 : Real.sin ((2 : ℝ) ^ (t + 1) * ξ₀) =
        2 * Real.sin ((2 : ℝ) ^ t * ξ₀) * Real.cos ((2 : ℝ) ^ t * ξ₀) := by
      rw [show (2 : ℝ) ^ (t + 1) * ξ₀ = 2 * ((2 : ℝ) ^ t * ξ₀) by rw [pow_succ']; ring,
        Real.sin_two_mul]
    rw [hsin2]
    have hpyth := Real.sin_sq_add_cos_sq ((2 : ℝ) ^ t * ξ₀)
    linear_combination -(4 * Real.sin ((2 : ℝ) ^ t * ξ₀) ^ 2) * hpyth

/-- Exact solution of `Dynamics.fullLogisticMap` in `[0, 1]` via `ξ₀ = \arcsin \sqrt{x_0}`
(`\ref{appA4}`, `\ref{appA5}`). -/
theorem fullLogisticMap_iterate_of_mem_Icc {t : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    (fullLogisticMap^[t]) x₀ = Real.sin ((2 : ℝ) ^ t * Real.arcsin (Real.sqrt x₀)) ^ 2 := by
  have hsq : Real.sin (Real.arcsin (Real.sqrt x₀)) ^ 2 = x₀ := by
    have hle : Real.sqrt x₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hx₀.2
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg x₀]) hle, Real.sq_sqrt hx₀.1]
  conv_lhs => rw [← hsq]
  exact fullLogisticMap_iterate_sin_sq t (Real.arcsin (Real.sqrt x₀))

private lemma integral_cos_even_mul_zero_pi_div_two {m : ℕ} (hm : 1 ≤ m) :
    ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ((2 * (m : ℝ)) * ξ) = 0 := by
  have hc : (2 * (m : ℝ)) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hc, integral_cos,
    show 2 * (m : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi by ring, mul_zero,
    Real.sin_nat_mul_pi, Real.sin_zero, sub_self, smul_zero]

private lemma sin_sq_mul_sin_sq_eq (K ξ : ℝ) :
    Real.sin ξ ^ 2 * Real.sin (K * ξ) ^ 2 =
      (1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.cos (2 * ξ) - (1 / 4 : ℝ) * Real.cos (2 * K * ξ) +
        (1 / 8 : ℝ) * Real.cos (2 * (K + 1) * ξ) +
        (1 / 8 : ℝ) * Real.cos (2 * (K - 1) * ξ) := by
  have h1 : Real.sin ξ ^ 2 = (1 - Real.cos (2 * ξ)) / 2 := by
    linarith [Real.cos_two_mul ξ, Real.sin_sq_add_cos_sq ξ]
  have h2 : Real.sin (K * ξ) ^ 2 = (1 - Real.cos (2 * K * ξ)) / 2 := by
    have hcos := Real.cos_two_mul (K * ξ)
    rw [show 2 * (K * ξ) = 2 * K * ξ by ring] at hcos
    linarith [hcos, Real.sin_sq_add_cos_sq (K * ξ)]
  have hadd : Real.cos (2 * (K + 1) * ξ) =
      Real.cos (2 * K * ξ) * Real.cos (2 * ξ) - Real.sin (2 * K * ξ) * Real.sin (2 * ξ) := by
    rw [show 2 * (K + 1) * ξ = 2 * K * ξ + 2 * ξ by ring, Real.cos_add]
  have hsub : Real.cos (2 * (K - 1) * ξ) =
      Real.cos (2 * K * ξ) * Real.cos (2 * ξ) + Real.sin (2 * K * ξ) * Real.sin (2 * ξ) := by
    rw [show 2 * (K - 1) * ξ = 2 * K * ξ - 2 * ξ by ring, Real.cos_sub]
  rw [h1, h2, hadd, hsub]
  ring

/-- **Trigonometric integral in Appendix A** (`\ref{appA5}`): for every integer `K ≥ 2`,
`\int_0^{\pi/2} \sin^2 \xi \sin^2(K \xi)\,d\xi = \pi / 8`. -/
theorem integral_sin_sq_mul_sin_sq {K : ℕ} (hK : 2 ≤ K) :
    ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.sin ξ ^ 2 * Real.sin ((K : ℝ) * ξ) ^ 2 = Real.pi / 8 := by
  have hfun :
      (fun ξ : ℝ ↦ Real.sin ξ ^ 2 * Real.sin ((K : ℝ) * ξ) ^ 2) =
        fun ξ ↦ (1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.cos ((2 * ((1 : ℕ) : ℝ)) * ξ) -
          (1 / 4 : ℝ) * Real.cos ((2 * (K : ℝ)) * ξ) +
          (1 / 8 : ℝ) * Real.cos ((2 * (((K + 1 : ℕ) : ℝ))) * ξ) +
          (1 / 8 : ℝ) * Real.cos ((2 * (((K - 1 : ℕ) : ℝ))) * ξ) := by
    ext ξ; rw [sin_sq_mul_sin_sq_eq, Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast; simp only [mul_one]
  rw [hfun]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have hint_cos : ∀ (c a : ℝ), IntervalIntegrable (fun ξ : ℝ ↦ c * Real.cos (a * ξ))
      volume 0 (Real.pi / 2) := fun c a ↦
    (by fun_prop : Continuous fun ξ ↦ c * Real.cos (a * ξ)).intervalIntegrable _ _
  have hzero : ∀ (c : ℝ) {m : ℕ}, 1 ≤ m →
      ∫ ξ in (0 : ℝ)..(Real.pi / 2), c * Real.cos ((2 * (m : ℝ)) * ξ) = 0 := fun c {_} hm ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cos_even_mul_zero_pi_div_two hm, mul_zero]
  rw [intervalIntegral.integral_add
      (((hint_c.sub (hint_cos _ _)).sub (hint_cos _ _)).add (hint_cos _ _)) (hint_cos _ _),
    intervalIntegral.integral_add ((hint_c.sub (hint_cos _ _)).sub (hint_cos _ _)) (hint_cos _ _),
    intervalIntegral.integral_sub (hint_c.sub (hint_cos _ _)) (hint_cos _ _),
    intervalIntegral.integral_sub hint_c (hint_cos _ _), intervalIntegral.integral_const,
    hzero _ le_rfl, hzero _ (by omega : 1 ≤ K), hzero _ (by omega : 1 ≤ K + 1),
    hzero _ (by omega : 1 ≤ K - 1)]
  simp only [sub_zero, smul_eq_mul, add_zero]; ring

/-- Dyadic specialization of `integral_sin_sq_mul_sin_sq` for `K = 2 ^ k`, `k ≥ 1`
(`\ref{appA5}`). -/
theorem integral_sin_sq_mul_sin_sq_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ∫ ξ in (0 : ℝ)..(Real.pi / 2),
      Real.sin ξ ^ 2 * Real.sin ((2 : ℝ) ^ k * ξ) ^ 2 = Real.pi / 8 := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  simpa using integral_sin_sq_mul_sin_sq h2k

private lemma intervalIntegral_sqrt_div_one_sub_eq_pi_mul_integral_arcsineMeasure (h : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, Real.sqrt (x / (1 - x)) * h x) =
      Real.pi * ∫ x, x * h x ∂arcsineMeasure := by
  have hcongr : EqOn (fun x : ℝ ↦ Real.sqrt (x / (1 - x)) * h x)
      (fun x ↦ Real.pi * (arcsinePDFReal x * (x * h x))) (Ioo 0 1) := fun x hx ↦ by
    dsimp only
    rw [arcsinePDFReal_of_mem hx, Real.sqrt_div hx.1.le (1 - x), Real.sqrt_mul hx.1.le (1 - x)]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hx.1).ne', (Real.sqrt_pos.mpr h1x).ne']
    rw [Real.sq_sqrt hx.1.le]
  have hcompl : ∀ x : ℝ, x ∉ Ioo (0 : ℝ) 1 → Real.pi * (arcsinePDFReal x * (x * h x)) = 0 :=
    fun x hx ↦ by rw [arcsinePDFReal_of_notMem hx, zero_mul, mul_zero]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_const_mul,
    ← densityMeasure_arcsinePDFReal, densityMeasure_def,
    integral_withDensity_ofReal measurable_arcsinePDFReal.aemeasurable
      (Filter.Eventually.of_forall arcsinePDFReal_nonneg)]
  simp only [smul_eq_mul]

/-- **Exact `arcsin` integral in Equation `(\ref{appA5})`**: for every integer `K ≥ 2`,
`\int_0^1 \sqrt{x / (1 - x)} \sin^2(K \arcsin \sqrt{x})\,dx = \pi / 4`. -/
theorem integral_sqrt_div_one_sub_mul_sin_sq_arcsin_nat {K : ℕ} (hK : 2 ≤ K) :
    ∫ x in (0 : ℝ)..1,
      Real.sqrt (x / (1 - x)) * Real.sin ((K : ℝ) * Real.arcsin (Real.sqrt x)) ^ 2 =
        Real.pi / 4 := by
  let h : ℝ → ℝ := fun x ↦ Real.sin ((K : ℝ) * Real.arcsin (Real.sqrt x)) ^ 2
  have hg_meas : Measurable (fun x : ℝ ↦ x * h x) := by fun_prop
  rw [intervalIntegral_sqrt_div_one_sub_eq_pi_mul_integral_arcsineMeasure h,
    ← map_uniformMeasure_ulamVonNeumannMap,
    MeasureTheory.integral_map continuous_ulamVonNeumannMap.measurable.aemeasurable
      hg_meas.aestronglyMeasurable,
    integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  have hu_eq :
      EqOn (fun u : ℝ ↦ ulamVonNeumannMap u * h (ulamVonNeumannMap u))
        (fun u : ℝ ↦ Real.sin ((Real.pi / 2) * u) ^ 2 *
          Real.sin ((K : ℝ) * ((Real.pi / 2) * u)) ^ 2) (uIcc 0 1) := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have harg0 : 0 ≤ Real.pi * u / 2 := by positivity [Real.pi_pos, hu.1]
    have harg1 : Real.pi * u / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hu.2]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * u / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
    dsimp only [h]
    rw [ulamVonNeumannMap_apply, Real.sqrt_sq hsin_nn,
      Real.arcsin_sin (by linarith [Real.pi_pos]) harg1,
      show Real.pi * u / 2 = (Real.pi / 2) * u by ring]
  rw [intervalIntegral.integral_congr hu_eq, intervalIntegral.integral_comp_mul_left
      (fun ξ ↦ Real.sin ξ ^ 2 * Real.sin ((K : ℝ) * ξ) ^ 2) (by positivity : (Real.pi / 2) ≠ 0)]
  simp only [mul_zero, mul_one, smul_eq_mul, inv_div]
  rw [integral_sin_sq_mul_sin_sq hK]; field_simp [Real.pi_pos.ne']; norm_num

/-- Dyadic case (`K = 2 ^ k`, `k ≥ 1`) of the `arcsin` integral in Equation `(\ref{appA5})`. -/
theorem integral_sqrt_div_one_sub_mul_sin_sq_arcsin {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1,
      Real.sqrt (x / (1 - x)) * Real.sin ((2 : ℝ) ^ k * Real.arcsin (Real.sqrt x)) ^ 2 =
        Real.pi / 4 := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  simpa using integral_sqrt_div_one_sub_mul_sin_sq_arcsin_nat h2k

end ExactSolutionAndTrigIntegrals

section AutocovarianceAndGreenKubo

private lemma integral_iterate_fullLogisticMap_arcsineMeasure (k : ℕ) :
    ∫ x, (fullLogisticMap^[k]) x ∂arcsineMeasure = 1 / 2 := by
  have hmp := measurePreserving_fullLogisticMap_arcsineMeasure.iterate k
  have him := MeasureTheory.integral_map (μ := arcsineMeasure) (φ := fullLogisticMap^[k])
    hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact measurable_id.aestronglyMeasurable)
  simp only [id_eq] at him
  rw [hmp.map_eq, integral_id_arcsineMeasure] at him
  exact him.symm

/-- Integral representation of the lag-`k` autocovariance `c_k` of `Dynamics.fullLogisticMap`
under `TauCeti.Probability.arcsineMeasure` (`\ref{appA5}`). -/
theorem autocovariance_fullLogisticMap_arcsineMeasure_eq_integral (k : ℕ) :
    autocovariance fullLogisticMap arcsineMeasure k =
      -(1 / 4 : ℝ) +
        Real.pi⁻¹ *
          ∫ x in (0 : ℝ)..1,
            Real.sqrt (x / (1 - x)) * Real.sin ((2 : ℝ) ^ k * Real.arcsin (Real.sqrt x)) ^ 2 := by
  have hmp_k := measurePreserving_fullLogisticMap_arcsineMeasure.iterate k
  have hid_mem : MemLp id 2 arcsineMeasure := memLp_id_two_arcsineMeasure
  have hfk_mem : MemLp (fun x ↦ (fullLogisticMap^[k]) x) 2 arcsineMeasure :=
    hid_mem.comp_measurePreserving hmp_k
  have hid_int : Integrable (fun x : ℝ ↦ x) arcsineMeasure := hid_mem.integrable one_le_two
  have hfk_int : Integrable (fun x ↦ (fullLogisticMap^[k]) x) arcsineMeasure :=
    hfk_mem.integrable one_le_two
  have hprod_int : Integrable (fun x ↦ x * (fullLogisticMap^[k]) x) arcsineMeasure :=
    hid_mem.integrable_mul hfk_mem
  have hcov_split :
      autocovariance fullLogisticMap arcsineMeasure k =
        -(1 / 4 : ℝ) + ∫ x, x * (fullLogisticMap^[k]) x ∂arcsineMeasure := by
    rw [autocovariance_def, integral_id_arcsineMeasure]
    have hfun :
        (fun x : ℝ ↦ (x - 1 / 2) * ((fullLogisticMap^[k]) x - 1 / 2)) =
          fun x ↦ (x * (fullLogisticMap^[k]) x - (1 / 2 : ℝ) * (fullLogisticMap^[k]) x) -
            ((1 / 2 : ℝ) * x - (1 / 4 : ℝ)) := by ext x; ring
    let f₁ : ℝ → ℝ := fun x ↦ x * (fullLogisticMap^[k]) x - (1 / 2 : ℝ) * (fullLogisticMap^[k]) x
    let f₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x - (1 / 4 : ℝ)
    have h1 : ∫ x, (f₁ x - f₂ x) ∂arcsineMeasure =
        (∫ x, f₁ x ∂arcsineMeasure) - ∫ x, f₂ x ∂arcsineMeasure :=
      integral_sub (hprod_int.sub (hfk_int.const_mul _))
        ((hid_int.const_mul _).sub (integrable_const _))
    have h2 : ∫ x, f₁ x ∂arcsineMeasure =
        (∫ x, x * (fullLogisticMap^[k]) x ∂arcsineMeasure) -
          ∫ x, (1 / 2 : ℝ) * (fullLogisticMap^[k]) x ∂arcsineMeasure :=
      integral_sub hprod_int (hfk_int.const_mul _)
    have h3 : ∫ x, f₂ x ∂arcsineMeasure =
        (∫ x, (1 / 2 : ℝ) * x ∂arcsineMeasure) - ∫ _ : ℝ, (1 / 4 : ℝ) ∂arcsineMeasure :=
      integral_sub (hid_int.const_mul _) (integrable_const _)
    rw [hfun, h1, h2, h3, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul, integral_iterate_fullLogisticMap_arcsineMeasure k, integral_id_arcsineMeasure]
    ring
  let h : ℝ → ℝ := fun x ↦ Real.sin ((2 : ℝ) ^ k * Real.arcsin (Real.sqrt x)) ^ 2
  have hae : (fun x : ℝ ↦ x * (fullLogisticMap^[k]) x) =ᵐ[arcsineMeasure] fun x ↦ x * h x := by
    filter_upwards [ae_mem_Ioo_arcsineMeasure] with x hx
    rw [fullLogisticMap_iterate_of_mem_Icc (Ioo_subset_Icc_self hx)]
  rw [hcov_split, integral_congr_ae hae,
    intervalIntegral_sqrt_div_one_sub_eq_pi_mul_integral_arcsineMeasure h]
  field_simp [Real.pi_pos.ne']

/-- **Vanishing autocovariances** (`\ref{appA6}`): successive iterations of `fullLogisticMap` are
linearly uncorrelated at every positive lag `k ≥ 1`. -/
theorem autocovariance_fullLogisticMap_arcsineMeasure_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    autocovariance fullLogisticMap arcsineMeasure k = 0 := by
  rw [autocovariance_fullLogisticMap_arcsineMeasure_eq_integral k,
    integral_sqrt_div_one_sub_mul_sin_sq_arcsin hk]
  field_simp [Real.pi_pos.ne']
  ring

/-- **Constant finite-`N` Green–Kubo variance** (`\ref{appA6}`): for every `N ≥ 1`,
`\mathrm{Var}_{\mu}(s_N) = 1 / 8`. -/
theorem sumVariance_fullLogisticMap_arcsineMeasure {N : ℕ} (hN : 1 ≤ N) :
    sumVariance fullLogisticMap arcsineMeasure N = 1 / 8 := by
  rw [greenKubo_finite measurePreserving_fullLogisticMap_arcsineMeasure
      memLp_id_two_arcsineMeasure hN,
    variance_id_arcsineMeasure]
  have hsum : ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) *
      autocovariance fullLogisticMap arcsineMeasure k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [autocovariance_fullLogisticMap_arcsineMeasure_eq_zero (Finset.mem_Ico.mp hk).1, mul_zero]
  rw [hsum, mul_zero, add_zero]

/-- **Asymptotic variance limit** (`\ref{appA6}`): `\sigma_{s_N}^2 \to \sigma_s^2 = 1 / 8` as
`N \to \infty`. -/
theorem tendsto_sumVariance_fullLogisticMap_arcsineMeasure :
    Tendsto (sumVariance fullLogisticMap arcsineMeasure) atTop (nhds (1 / 8)) := by
  have hev : ∀ᶠ N in atTop, sumVariance fullLogisticMap arcsineMeasure N = 1 / 8 :=
    eventually_atTop.mpr ⟨1, fun _ hN ↦ sumVariance_fullLogisticMap_arcsineMeasure hN⟩
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end AutocovarianceAndGreenKubo

section AsymmetryAndPeriodThreeThreshold

/-- Reflection symmetry of `fullLogisticMap` around `\bar x = 1 / 2` (`f(1/2 + δ) = f(1/2 - δ)`). -/
theorem fullLogisticMap_symm_half (δ : ℝ) :
    fullLogisticMap (1 / 2 + δ) = fullLogisticMap (1 / 2 - δ) := by
  rw [show (1 / 2 + δ : ℝ) = 1 - (1 / 2 - δ) by ring, fullLogisticMap_one_sub]

/-- Despite the symmetry of `f` and `\rho_x` around `1 / 2`, the two-term normalized sum `s_2` is
not even about `1 / 2` (witness `δ = 1 / 4`). -/
theorem twoTermSum_not_even_about_half :
    ∃ δ : ℝ, normalizedSum fullLogisticMap (1 / 2) 2 (1 / 2 + δ) ≠
      normalizedSum fullLogisticMap (1 / 2) 2 (1 / 2 - δ) := by
  refine ⟨1 / 4, ?_⟩
  simp only [normalizedSum_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Function.iterate_zero_apply, Function.iterate_one, fullLogisticMap_apply]
  intro heq
  have h := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two)) heq
  norm_num at h

/-- The two-term normalized sum `s_2` is also not odd about `1 / 2` (witness `δ = 1 / 4`). -/
theorem twoTermSum_not_odd_about_half :
    ∃ δ : ℝ, normalizedSum fullLogisticMap (1 / 2) 2 (1 / 2 + δ) ≠
      -normalizedSum fullLogisticMap (1 / 2) 2 (1 / 2 - δ) := by
  refine ⟨1 / 4, ?_⟩
  simp only [normalizedSum_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Function.iterate_zero_apply, Function.iterate_one, fullLogisticMap_apply]
  intro heq
  rw [← mul_neg] at heq
  have h := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two)) heq
  norm_num at h

/-- The unnormalized centered two-term sum `(x - 1/2) + (f x - 1/2) = x + f x - 1` is neither
even nor odd about `\bar x = 1 / 2` (witness `δ = 1 / 4`, Section 4). -/
theorem twoTermUnnormalizedSum_not_symm_about_half :
    ∃ δ : ℝ, (1 / 2 + δ) + fullLogisticMap (1 / 2 + δ) - 1 ≠
        -((1 / 2 - δ) + fullLogisticMap (1 / 2 - δ) - 1) ∧
      (1 / 2 + δ) + fullLogisticMap (1 / 2 + δ) - 1 ≠
        (1 / 2 - δ) + fullLogisticMap (1 / 2 - δ) - 1 :=
  ⟨1 / 4, by norm_num [fullLogisticMap_apply], by norm_num [fullLogisticMap_apply]⟩

/-- Every normalized sum `s_N` of `fullLogisticMap` centered at `1 / 2` has zero expectation under
`arcsineMeasure`. -/
theorem integral_normalizedSum_fullLogisticMap_arcsineMeasure (N : ℕ) :
    ∫ x, normalizedSum fullLogisticMap (1 / 2) N x ∂arcsineMeasure = 0 := by
  simp only [normalizedSum_apply, integral_const_mul]
  have hid_mem : MemLp id 2 arcsineMeasure := memLp_id_two_arcsineMeasure
  have hint_term : ∀ k ∈ Finset.range N,
      Integrable (fun x ↦ (fullLogisticMap^[k]) x - 1 / 2) arcsineMeasure := fun k _ ↦
    ((hid_mem.comp_measurePreserving
      (measurePreserving_fullLogisticMap_arcsineMeasure.iterate k)).integrable one_le_two).sub
      (integrable_const _)
  rw [integral_finsetSum _ hint_term]
  have hzero : ∀ k ∈ Finset.range N,
      ∫ x, ((fullLogisticMap^[k]) x - 1 / 2) ∂arcsineMeasure = 0 := fun k _ ↦ by
    have hfk_int : Integrable (fun x ↦ (fullLogisticMap^[k]) x) arcsineMeasure :=
      (hid_mem.comp_measurePreserving
        (measurePreserving_fullLogisticMap_arcsineMeasure.iterate k)).integrable one_le_two
    rw [integral_sub hfk_int (integrable_const _),
      integral_iterate_fullLogisticMap_arcsineMeasure k, integral_const, probReal_univ, one_smul]
    norm_num
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma integral_cos_nat_mul_zero_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hm0, integral_cos, mul_zero,
    Real.sin_nat_mul_pi, Real.sin_zero, sub_self, smul_zero]

private lemma cos_add_cos_two_mul_cube (θ : ℝ) :
    (Real.cos θ + Real.cos (2 * θ)) ^ 3 =
      (3 / 4 : ℝ) + (9 / 4 : ℝ) * Real.cos θ + (9 / 4 : ℝ) * Real.cos (2 * θ) +
        Real.cos (3 * θ) + (3 / 4 : ℝ) * Real.cos (4 * θ) +
        (3 / 4 : ℝ) * Real.cos (5 * θ) + (1 / 4 : ℝ) * Real.cos (6 * θ) := by
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, h2, Real.sin_two_mul]
    linear_combination -2 * Real.cos θ * Real.sin_sq θ
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  have h5 : Real.cos (5 * θ) = Real.cos (4 * θ) * Real.cos θ - Real.sin (4 * θ) * Real.sin θ := by
    rw [show 5 * θ = 4 * θ + θ by ring, Real.cos_add]
  have h6 : Real.cos (6 * θ) = 4 * Real.cos (2 * θ) ^ 3 - 3 * Real.cos (2 * θ) := by
    rw [show 6 * θ = 2 * (2 * θ) + 2 * θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -2 * Real.cos (2 * θ) * Real.sin_sq (2 * θ)
  have hs4 : Real.sin (4 * θ) * Real.sin θ =
      4 * Real.cos θ * Real.cos (2 * θ) * Real.sin θ ^ 2 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul]; ring
  rw [h5, hs4, h4, h6, h3, h2, Real.sin_sq θ]
  ring

private lemma measurable_normalizedSum_two_fullLogisticMap :
    Measurable (normalizedSum fullLogisticMap (1 / 2) 2) := by
  rw [normalizedSum_def]
  exact Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦
    ((continuous_fullLogisticMap.iterate k).measurable).sub measurable_const) _

/-- **Exact nonzero third central moment of `s_2`** (Section 4):
`\int s^3\,d\rho_{s_2}(s) = -3 / (64 \sqrt{2})`. -/
theorem integral_cubed_normalizedSum_two_fullLogisticMap_arcsineMeasure :
    ∫ s, s ^ 3 ∂(arcsineMeasure.map (normalizedSum fullLogisticMap (1 / 2) 2)) =
      -3 / (64 * Real.sqrt 2) := by
  have hs2_meas := measurable_normalizedSum_two_fullLogisticMap
  rw [MeasureTheory.integral_map hs2_meas.aemeasurable
      (continuous_pow 3).measurable.aestronglyMeasurable,
    ← map_uniformMeasure_ulamVonNeumannMap,
    MeasureTheory.integral_map continuous_ulamVonNeumannMap.measurable.aemeasurable
      (hs2_meas.pow_const 3).aestronglyMeasurable,
    integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  have hu_eq :
      (fun u : ℝ ↦ (normalizedSum fullLogisticMap (1 / 2) 2 (ulamVonNeumannMap u)) ^ 3) =
        fun u ↦ -((16 * Real.sqrt 2)⁻¹) *
          (Real.cos (Real.pi * u) + Real.cos (2 * (Real.pi * u))) ^ 3 := by
    ext u
    simp only [normalizedSum_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Function.iterate_zero_apply, Function.iterate_one, Nat.cast_ofNat]
    rw [← ulamVonNeumannMap_tentMap]
    have h0 : ulamVonNeumannMap u - 1 / 2 = -(1 / 2 : ℝ) * Real.cos (Real.pi * u) := by
      rw [ulamVonNeumannMap_eq_one_sub_cos]; ring
    have h1 : ulamVonNeumannMap (tentMap u) - 1 / 2 =
        -(1 / 2 : ℝ) * Real.cos (2 * (Real.pi * u)) := by
      rw [ulamVonNeumannMap_eq_one_sub_cos, tentMap_apply]
      rcases le_total (2 * u - 1) 0 with h | h
      · rw [abs_of_nonpos h, show Real.pi * (1 - -(2 * u - 1)) = 2 * (Real.pi * u) by ring]; ring
      · rw [abs_of_nonneg h,
          show Real.pi * (1 - (2 * u - 1)) = 2 * Real.pi - 2 * (Real.pi * u) by ring,
          Real.cos_two_pi_sub]; ring
    have hcoeff : (-((2 * Real.sqrt 2)⁻¹)) ^ 3 = -((16 * Real.sqrt 2)⁻¹) := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]; norm_num
    rw [h0, h1, show (Real.sqrt 2)⁻¹ * (-(1 / 2 : ℝ) * Real.cos (Real.pi * u) +
        -(1 / 2 : ℝ) * Real.cos (2 * (Real.pi * u))) =
        -((2 * Real.sqrt 2)⁻¹) * (Real.cos (Real.pi * u) + Real.cos (2 * (Real.pi * u))) by ring,
      mul_pow, hcoeff]
  rw [hu_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun θ ↦ (Real.cos θ + Real.cos (2 * θ)) ^ 3) Real.pi_pos.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  have hpoly : (fun θ : ℝ ↦ (Real.cos θ + Real.cos (2 * θ)) ^ 3) =
      fun θ ↦ (3 / 4 : ℝ) + (9 / 4 : ℝ) * Real.cos ((1 : ℕ) * θ) +
        (9 / 4 : ℝ) * Real.cos ((2 : ℕ) * θ) + (1 : ℝ) * Real.cos ((3 : ℕ) * θ) +
        (3 / 4 : ℝ) * Real.cos ((4 : ℕ) * θ) + (3 / 4 : ℝ) * Real.cos ((5 : ℕ) * θ) +
        (1 / 4 : ℝ) * Real.cos ((6 : ℕ) * θ) := by
    ext θ; rw [cos_add_cos_two_mul_cube]; norm_num
  have hc : IntervalIntegrable (fun _ : ℝ ↦ (3 / 4 : ℝ)) volume 0 Real.pi :=
    intervalIntegrable_const
  have hcos : ∀ (c : ℝ) (m : ℕ),
      IntervalIntegrable (fun θ : ℝ ↦ c * Real.cos ((m : ℝ) * θ)) volume 0 Real.pi := fun c m ↦
    (by fun_prop : Continuous fun θ ↦ c * Real.cos ((m : ℝ) * θ)).intervalIntegrable _ _
  have hzero : ∀ (c : ℝ) {m : ℕ}, 1 ≤ m →
      ∫ θ in (0 : ℝ)..Real.pi, c * Real.cos ((m : ℝ) * θ) = 0 := fun c {_} hm ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_zero_pi hm, mul_zero]
  rw [hpoly,
    intervalIntegral.integral_add
      (((((hc.add (hcos _ 1)).add (hcos _ 2)).add (hcos _ 3)).add (hcos _ 4)).add (hcos _ 5))
      (hcos _ 6),
    intervalIntegral.integral_add
      ((((hc.add (hcos _ 1)).add (hcos _ 2)).add (hcos _ 3)).add (hcos _ 4)) (hcos _ 5),
    intervalIntegral.integral_add
      (((hc.add (hcos _ 1)).add (hcos _ 2)).add (hcos _ 3)) (hcos _ 4),
    intervalIntegral.integral_add ((hc.add (hcos _ 1)).add (hcos _ 2)) (hcos _ 3),
    intervalIntegral.integral_add (hc.add (hcos _ 1)) (hcos _ 2),
    intervalIntegral.integral_add hc (hcos _ 1), intervalIntegral.integral_const,
    hzero _ (by decide), hzero _ (by decide), hzero _ (by decide), hzero _ (by decide),
    hzero _ (by decide), hzero _ (by decide)]
  simp only [sub_zero, smul_eq_mul, add_zero]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  ring

/-- The pushforward distribution of `s_2` under `arcsineMeasure` has strictly nonzero third
moment (Section 4). -/
theorem integral_cubed_normalizedSum_two_ne_zero :
    ∫ s, s ^ 3 ∂(arcsineMeasure.map (normalizedSum fullLogisticMap (1 / 2) 2)) ≠ 0 := by
  rw [integral_cubed_normalizedSum_two_fullLogisticMap_arcsineMeasure]
  exact div_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr zero_lt_two).ne')

/-- The distribution `\rho_{s_2}` of the two-term normalized sum is not symmetric around `0`
(Section 4). -/
theorem map_neg_normalizedSum_two_ne_self :
    (arcsineMeasure.map (normalizedSum fullLogisticMap (1 / 2) 2)).map Neg.neg ≠
      arcsineMeasure.map (normalizedSum fullLogisticMap (1 / 2) 2) := by
  intro hsymm
  let ν := arcsineMeasure.map (normalizedSum fullLogisticMap (1 / 2) 2)
  have hneg : ∫ s, s ^ 3 ∂ν = -∫ s, s ^ 3 ∂ν := by
    calc ∫ s, s ^ 3 ∂ν = ∫ s, s ^ 3 ∂(ν.map Neg.neg) := by rw [hsymm]
      _ = ∫ s, (-s) ^ 3 ∂ν := MeasureTheory.integral_map measurable_neg.aemeasurable
          (continuous_pow 3).measurable.aestronglyMeasurable
      _ = ∫ s, -(s ^ 3) ∂ν := integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
      _ = -∫ s, s ^ 3 ∂ν := integral_neg _
  exact integral_cubed_normalizedSum_two_ne_zero (by linarith)

/-- Saddle-node / period-3 stability threshold parameter `\lambda_3 = 1 + 2\sqrt{2}` from
Section 4. -/
@[expose] noncomputable def periodThreeThreshold : ℝ := 1 + 2 * Real.sqrt 2

/-- Unfolding identity for `periodThreeThreshold`. -/
theorem periodThreeThreshold_def : periodThreeThreshold = 1 + 2 * Real.sqrt 2 := rfl

/-- Defining quadratic equation `(\lambda_3 - 1)^2 - 4 = 4` of the period-3 saddle-node
threshold. -/
theorem periodThreeThreshold_sub_one_sq : (periodThreeThreshold - 1) ^ 2 - 4 = 4 := by
  rw [periodThreeThreshold_def]
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  linarith [show (1 + 2 * Real.sqrt 2 - 1) ^ 2 = (2 * Real.sqrt 2) ^ 2 by ring]

/-- Expanded quadratic identity `\lambda_3^2 - 2\lambda_3 - 7 = 0` for the period-3 threshold. -/
theorem periodThreeThreshold_sq_sub :
    periodThreeThreshold ^ 2 - 2 * periodThreeThreshold - 7 = 0 := by
  linarith [periodThreeThreshold_sub_one_sq]

/-- Numerical enclosure `3.828 < \lambda_3 < 3.8285`, locating `\lambda = 3.828` strictly below
the period-3 stability window `\lambda_3` (Section 4). -/
theorem periodThreeThreshold_bounds :
    (3828 / 1000 : ℝ) < periodThreeThreshold ∧ periodThreeThreshold < 38285 / 10000 := by
  rw [periodThreeThreshold_def]
  have hlo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < 141425 / 100000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- At `\lambda = \lambda_3`, the logistic map preserves `[0, 1]`. -/
theorem mapsTo_logisticMap_periodThreeThreshold :
    MapsTo (logisticMap periodThreeThreshold) (Icc 0 1) (Icc 0 1) :=
  mapsTo_logisticMap_unitInterval (by linarith [periodThreeThreshold_bounds.1])
    (by linarith [periodThreeThreshold_bounds.2])

end AsymmetryAndPeriodThreeThreshold

end Papers.arxiv_2404_03808
