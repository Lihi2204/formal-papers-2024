module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_22703.Defs
public import Papers.arxiv_2410_22703.MainTheorems
public import Papers.arxiv_2410_22703.WeightPickandsCLT

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2410_22703.OrderAlignment
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile

/-!
# Concrete Non-Vacuity Witness for Joint Satisfaction of All Paper Hypotheses

Constructs a Burr XII weight distribution `burr3Measure` with tail index `α = 3`, survival
function `1 - F(x) = (1 + x^3)⁻¹` for `x ≥ 0`, tail quantile function `U(t) = (t - 1)^{1/3}`,
second-order parameter `ρ = -1`, auxiliary rate `A(t) = (3 t)⁻¹`, and intermediate threshold
sequence `k(n) = ⌊n^{1/15}⌋`, proving that all standing hypotheses of Theorems 1, 2, 3, and 5
and Lemmas 4, 5, 7, 8, 9, 10, 12, 13, and 14 hold jointly on a single non-degenerate model.

## Main declarations

* `Papers.«arxiv-2410.22703».burr3Measure`: Burr XII probability distribution with `α = 3`.
* `Papers.«arxiv-2410.22703».hasRegularlyVaryingTailQuantile_burr3Measure`: verification of
  `\eqref{eq:rv}`.
* `Papers.«arxiv-2410.22703».hasLowerQuantileSpacing_burr3Measure`: verification of
  `\eqref{eq:Ulower}` with `η = 0`, `t₀ = 2`.
* `Papers.«arxiv-2410.22703».hasSecondOrderRegularVariation_burr3Measure`: verification of
  `\eqref{eq:2rv}` with `ρ = -1`, `A(t) = (3 t)⁻¹`.
* `Papers.«arxiv-2410.22703».exists_joint_paper_theorems_witness`: joint instantiation of
  Theorems 1, 2, and 3 (ordered & unordered Norros-Reittu and Chung-Lu).

## Source correspondence

Corresponds to the Burr XII example in Section 2.2 (`\label{sec:scalefree}`, `1 - F(x) =
(1 + x^{-ρ/γ})^{1/ρ}` with `α = 3, γ = 1/3, ρ = -1`) of
`InhomogeneousMRV2.tex` (`arXiv:2410.22703`), verifying joint
realizability of all main theorems (`thm:order`, `thm:hill`, `thm:pwm_norm`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

/-! ### 1. Burr XII (`α = 3`) Probability Measure, CDF, and Tail Quantile -/

section BurrWitness

/-- Pushforward map from `(0, 1)` producing the Burr XII (`α = 3`) distribution
`U(1 / (1 - u)) = (u⁻¹ - 1)^{1/3}`. -/
noncomputable def burrWeightMap (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then (u⁻¹ - 1) ^ (1 / 3 : ℝ) else 1

private lemma measurable_burrWeightMap : Measurable burrWeightMap :=
  Measurable.ite measurableSet_Ioo
    ((measurable_inv.sub measurable_const).pow_const (1 / 3 : ℝ)) measurable_const

private lemma burrWeightMap_pos (u : ℝ) : 0 < burrWeightMap u := by
  dsimp only [burrWeightMap]
  split_ifs with hu
  · have hinv : 1 < u⁻¹ := (one_lt_inv₀ hu.1).mpr hu.2
    exact Real.rpow_pos_of_pos (sub_pos.mpr hinv) _
  · exact one_pos

/-- Burr XII probability measure with tail index `α = 3` and survival `(1 + x^3)⁻¹` on `[0, ∞)`. -/
noncomputable def burr3Measure : Measure ℝ :=
  (uniformMeasure 0 1).map burrWeightMap

/-- `burr3Measure` is a probability measure. -/
instance instIsProbabilityMeasureBurr3 : IsProbabilityMeasure burr3Measure :=
  (Measure.isProbabilityMeasure_map_iff measurable_burrWeightMap.aemeasurable).mpr inferInstance

/-- `burr3Measure` is strictly positively supported: `μ((-∞, 0]) = 0`. -/
theorem burr3Measure_Iic_zero : burr3Measure (Set.Iic 0) = 0 := by
  rw [burr3Measure, Measure.map_apply measurable_burrWeightMap measurableSet_Iic]
  have hempty : burrWeightMap ⁻¹' Set.Iic 0 = ∅ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact burrWeightMap_pos u
  rw [hempty, measure_empty]

/-- Closed-form CDF of `burr3Measure`: `F(x) = 1 - (1 + x^3)⁻¹` for `x > 0` and `0` for
`x ≤ 0`. -/
theorem cdf_burr3Measure (x : ℝ) :
    cdf burr3Measure x = if x ≤ 0 then 0 else 1 - (1 + x ^ 3)⁻¹ := by
  rw [burr3Measure, Measure.cdf_map (uniformMeasure 0 1) burrWeightMap
    measurable_burrWeightMap.aemeasurable x]
  split_ifs with hx
  · have hempty : burrWeightMap ⁻¹' Set.Iic x = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_lt (burrWeightMap_pos u)
    rw [hempty, measureReal_empty]
  · have hx_pos : 0 < x := lt_of_not_ge hx
    let a : ℝ := (1 + x ^ 3)⁻¹
    have hden_gt1 : 1 < 1 + x ^ 3 := lt_add_of_pos_right 1 (pow_pos hx_pos 3)
    have ha_pos : 0 < a := inv_pos.mpr (zero_lt_one.trans hden_gt1)
    have ha_lt1 : a < 1 := inv_lt_one_of_one_lt₀ hden_gt1
    have hae_ioo : ∀ᵐ u ∂uniformMeasure 0 1, u ∈ Set.Ioo (0 : ℝ) 1 := by
      have hioc := ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)
      have hne1 : ∀ᵐ u : ℝ ∂uniformMeasure 0 1, u ≠ 1 := by
        rw [ae_iff]; simp [uniformMeasure_eq_smul]
      exact (hioc.and hne1).mono fun u ⟨hu, h1⟩ ↦ ⟨hu.1, lt_of_le_of_ne hu.2 h1⟩
    have hae_eq : (burrWeightMap ⁻¹' Set.Iic x) =ᵐ[uniformMeasure 0 1] Set.Ici a := by
      filter_upwards [hae_ioo] with u hu
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      dsimp only [burrWeightMap]
      simp only [hu, ↓reduceIte]
      have hsub_nn : 0 ≤ u⁻¹ - 1 := sub_nonneg.mpr ((one_lt_inv₀ hu.1).mpr hu.2).le
      have hpow_iff : (u⁻¹ - 1) ^ (1 / 3 : ℝ) ≤ x ↔ u⁻¹ - 1 ≤ x ^ 3 := by
        rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hsub_nn _) hx_pos.le
            (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_mul hsub_nn, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow_iff, sub_le_iff_le_add']
      exact ⟨fun hle ↦ (inv_le_comm₀ (zero_lt_one.trans hden_gt1) hu.1).mpr hle,
        fun hle ↦ (inv_le_comm₀ (zero_lt_one.trans hden_gt1) hu.1).mp hle⟩
    rw [measureReal_congr hae_eq, measureReal_def, uniformMeasure_Ici zero_lt_one ha_pos.le,
      sub_zero, div_one, ENNReal.toReal_ofReal (sub_nonneg.mpr ha_lt1.le)]

/-- Continuity of the CDF of `burr3Measure`. -/
theorem continuous_cdf_burr3Measure : Continuous (cdf burr3Measure) := by
  rw [show (⇑(cdf burr3Measure) : ℝ → ℝ) = fun x : ℝ ↦ if x ≤ 0 then 0 else 1 - (1 + x ^ 3)⁻¹ from
    funext cdf_burr3Measure]
  refine continuous_if (fun x hx ↦ ?_) continuousOn_const ?_
  · rw [show {x : ℝ | x ≤ 0} = Set.Iic 0 from rfl, frontier_Iic, Set.mem_singleton_iff] at hx
    subst hx; norm_num
  · rw [show closure {x : ℝ | ¬x ≤ 0} = Set.Ici (0 : ℝ) from by
      rw [show {x : ℝ | ¬x ≤ 0} = Set.Ioi 0 from Set.ext fun _ ↦ not_le, closure_Ioi]]
    refine continuousOn_const.sub ((continuousOn_const.add (continuousOn_id.pow 3)).inv₀ ?_)
    intro x hx
    exact (add_pos_of_pos_of_nonneg one_pos (pow_nonneg (Set.mem_Ici.mp hx) 3)).ne'

private lemma strictMonoOn_cdf_burr3Measure :
    StrictMonoOn (cdf burr3Measure) (cdf burr3Measure ⁻¹' Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hcdf_pos {z : ℝ} (hz : z ∈ cdf burr3Measure ⁻¹' Set.Ioo 0 1) : 0 < z := by
    by_contra! hle
    rw [Set.mem_preimage] at hz
    have h0 := hz.1
    simp only [cdf_burr3Measure, hle, ↓reduceIte] at h0
    exact lt_irrefl 0 h0
  have hx0 := hcdf_pos hx
  have hy0 := hcdf_pos hy
  simp only [cdf_burr3Measure, not_le.mpr hx0, not_le.mpr hy0, ↓reduceIte]
  have hden : 1 + x ^ 3 < 1 + y ^ 3 := by
    linarith [pow_lt_pow_left₀ hxy hx0.le (by norm_num : 3 ≠ 0)]
  have hinv : (1 + y ^ 3)⁻¹ < (1 + x ^ 3)⁻¹ :=
    inv_strictAnti₀ (add_pos one_pos (pow_pos hx0 3)) hden
  linarith

/-- Explicit tail quantile function of `burr3Measure`: `U(t) = (t - 1)^{1/3}` for `t > 1`. -/
theorem tailQuantile_burr3Measure {t : ℝ} (ht : 1 < t) :
    tailQuantile burr3Measure t = (t - 1) ^ (1 / 3 : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hx_pos : 0 < (t - 1) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  have hx_cube : ((t - 1) ^ (1 / 3 : ℝ)) ^ 3 = t - 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr ht.le),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hcdf_eq : cdf burr3Measure ((t - 1) ^ (1 / 3 : ℝ)) = 1 - 1 / t := by
    simp only [cdf_burr3Measure, not_le.mpr hx_pos, ↓reduceIte, hx_cube]
    simp [add_sub_cancel, one_div]
  have ht_mem : 1 - 1 / t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one ht0).mpr ht), sub_lt_self 1 (one_div_pos.mpr ht0)⟩
  rw [tailQuantile_apply]
  exact burr3Measure.quantile_eq_of_cdf_eq strictMonoOn_cdf_burr3Measure hcdf_eq ht_mem

end BurrWitness

/-! ### 2. Regular Variation, Lower Quantile Spacing, and Second-Order RV -/

section WitnessConditions

/-- First-order regular variation (`\eqref{eq:rv}`) for `burr3Measure` with tail index `α = 3`. -/
theorem hasRegularlyVaryingTailQuantile_burr3Measure :
    HasRegularlyVaryingTailQuantile burr3Measure 3 := by
  refine hasRegularlyVaryingTailQuantile_iff.mpr ⟨by norm_num, ?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [tailQuantile_burr3Measure ht]
    exact Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  · have h_quot : Tendsto (fun t : ℝ ↦ (c * t - 1) / (t - 1)) atTop (𝓝 c) := by
      have hnum : Tendsto (fun t : ℝ ↦ c - t⁻¹) atTop (𝓝 c) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := c)).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have hden : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have h_lim : Tendsto (fun t : ℝ ↦ (c - t⁻¹) / (1 - t⁻¹)) atTop (𝓝 (c / 1)) :=
        hnum.div hden one_ne_zero
      rw [div_one] at h_lim
      refine h_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
      field_simp [ht0]
    have hrpow := ((Real.continuousAt_rpow_const c (3 : ℝ)⁻¹ (Or.inl hc.ne')).tendsto).comp h_quot
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (1 / c))] with t ht
    have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
    have hct1 : 1 < c * t := (div_lt_iff₀' hc).mp ((le_max_right _ _).trans_lt ht)
    dsimp only [Function.comp_apply]
    rw [tailQuantile_burr3Measure hct1, tailQuantile_burr3Measure ht1,
      ← Real.div_rpow (sub_nonneg.mpr hct1.le) (sub_nonneg.mpr ht1.le),
      show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num]

/-- Lower quantile spacing (`\eqref{eq:Ulower}`) for `burr3Measure` with `α = 3`, `η = 0`,
and `t₀ = 2`. -/
theorem hasLowerQuantileSpacing_burr3Measure :
    HasLowerQuantileSpacing burr3Measure 3 0 2 := by
  rw [hasLowerQuantileSpacing_def]
  refine ⟨by norm_num, le_rfl, zero_lt_one, two_pos, fun t ht x hx ↦ ?_⟩
  have ht1 : 1 < t := by linarith
  have htx1 : 1 < t * x := by nlinarith
  rw [tailQuantile_burr3Measure htx1, tailQuantile_burr3Measure ht1, sub_zero, one_mul, add_zero,
    ← Real.div_rpow (sub_nonneg.mpr htx1.le) (sub_nonneg.mpr ht1.le),
    show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num]
  refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
  rw [le_div_iff₀ (sub_pos.mpr ht1)]
  nlinarith

/-- Second-order regular variation (`\eqref{eq:2rv}`) for `burr3Measure` with `α = 3`, `ρ = -1`,
and `A(t) = (3 t)⁻¹`. -/
theorem hasSecondOrderRegularVariation_burr3Measure :
    HasSecondOrderRegularVariation burr3Measure 3 (-1) (fun t ↦ (3 * t)⁻¹) := by
  rw [hasSecondOrderRegularVariation_def]
  refine ⟨by norm_num, by norm_num, Or.inl ?_, ?_, fun x hx ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; positivity
  · exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  · by_cases hx1 : x = 1
    · subst hx1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : tailQuantile burr3Measure t ≠ 0 := by
        rw [tailQuantile_burr3Measure ht]
        exact (Real.rpow_pos_of_pos (sub_pos.mpr ht) _).ne'
      rw [mul_one, div_self ht0, Real.one_rpow, sub_self, zero_div, secondOrderLimit_apply]
      norm_num
    · let r : ℝ → ℝ := fun t ↦ (t * x - 1) / (t - 1)
      have hr_lim : Tendsto r atTop (𝓝 x) := by
        have hnum : Tendsto (fun t : ℝ ↦ x - t⁻¹) atTop (𝓝 x) := by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := x)).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
        have hden : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝 (1 : ℝ)) := by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
        have h_lim : Tendsto (fun t : ℝ ↦ (x - t⁻¹) / (1 - t⁻¹)) atTop (𝓝 (x / 1)) :=
          hnum.div hden one_ne_zero
        rw [div_one] at h_lim
        refine h_lim.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
        dsimp only [r]; field_simp [ht0]
      have hr_ne : ∀ᶠ t in atTop, r t ≠ x := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne'
        intro heq
        have hsub : (x - 1) / (t - 1) = 0 := by
          have : r t - x = (x - 1) / (t - 1) := by dsimp only [r]; field_simp [ht1]; ring
          linarith
        exact hx1 (sub_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right ht1))
      have hr_within : Tendsto r atTop (𝓝[≠] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim hr_ne
      have hderiv : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 3 : ℝ))
          ((1 / 3 : ℝ) * x ^ (1 / 3 - 1 : ℝ)) x := by
        simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
      have hslope : Tendsto (fun t ↦ (r t ^ (1 / 3 : ℝ) - x ^ (1 / 3 : ℝ)) / (r t - x))
          atTop (𝓝 ((1 / 3 : ℝ) * x ^ (1 / 3 - 1 : ℝ))) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp hr_within
        refine hs.congr fun t ↦ ?_
        simp only [Function.comp_apply, slope_def_field]
      have hpre : Tendsto (fun t : ℝ ↦ 3 * (t / (t - 1)) * (x - 1))
          atTop (𝓝 (3 * 1 * (x - 1))) := by
        have ht_div : Tendsto (fun t : ℝ ↦ t / (t - 1)) atTop (𝓝 (1 : ℝ)) := by
          have hden : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝 (1 : ℝ)) := by
            simpa only [sub_zero] using
              (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
          have h_div_lim : Tendsto (fun t : ℝ ↦ (1 : ℝ) / (1 - t⁻¹)) atTop (𝓝 ((1 : ℝ) / 1)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
          rw [div_one] at h_div_lim
          refine h_div_lim.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
          have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
          field_simp [ht0]
        exact (ht_div.const_mul 3).mul_const (x - 1)
      have hlim_eq : 3 * 1 * (x - 1) * ((1 / 3 : ℝ) * x ^ (1 / 3 - 1 : ℝ)) =
          secondOrderLimit (3 : ℝ)⁻¹ (-1) x := by
        rw [secondOrderLimit_apply, ite_eq_right (by norm_num : ¬(-1 : ℝ) = 0),
          show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num, Real.rpow_sub hx, Real.rpow_one,
          Real.rpow_neg hx.le, Real.rpow_one]
        field_simp [hx.ne']; ring
      rw [← hlim_eq]
      refine (hpre.mul hslope).congr' ?_
      filter_upwards [eventually_gt_atTop (max 1 (1 / x))] with t ht
      have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
      have htx1 : 1 < t * x := by
        rw [mul_comm]; exact (div_lt_iff₀' hx).mp ((le_max_right _ _).trans_lt ht)
      have ht1_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1.ne'
      have hrx_ne : r t - x ≠ 0 := by
        have : r t - x = (x - 1) / (t - 1) := by dsimp only [r]; field_simp [ht1_ne]; ring
        rw [this]; exact div_ne_zero (sub_ne_zero.mpr hx1) ht1_ne
      rw [tailQuantile_burr3Measure htx1, tailQuantile_burr3Measure ht1,
        ← Real.div_rpow (sub_nonneg.mpr htx1.le) (sub_nonneg.mpr ht1.le),
        show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num, div_inv_eq_mul, mul_comm _ (3 * t)]
      have hrx_eq : t / (t - 1) * (x - 1) / (r t - x) = t := by
        have h1 : r t - x = (x - 1) / (t - 1) := by dsimp only [r]; field_simp [ht1_ne]; ring
        rw [h1]; field_simp [ht1_ne, sub_ne_zero.mpr hx1]
      calc 3 * (t / (t - 1)) * (x - 1) * ((r t ^ (1 / 3 : ℝ) - x ^ (1 / 3 : ℝ)) / (r t - x))
          = 3 * (t / (t - 1) * (x - 1) / (r t - x)) * (r t ^ (1 / 3 : ℝ) - x ^ (1 / 3 : ℝ)) := by
            ring
        _ = 3 * t * ((t * x - 1) / (t - 1)) ^ (1 / 3 : ℝ) - 3 * t * x ^ (1 / 3 : ℝ) := by
            rw [hrx_eq]; dsimp only [r]; ring
        _ = 3 * t * (((t * x - 1) / (t - 1)) ^ (1 / 3 : ℝ) - x ^ (1 / 3 : ℝ)) := by ring

end WitnessConditions

/-! ### 3. Intermediate Threshold Growth Rate and Joint Paper-Theorems Witness -/

section JointWitness

/-- Canonical intermediate threshold sequence `k(n) = ⌊n^{1/15}⌋` satisfying all growth
conditions for `α = 3` (`k(n) → ∞`, `k(n) (log n)^3 / n^{1/13} → 0`, `k(n) A(n / k(n)) → 0`). -/
noncomputable def burr3Threshold (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) ^ (1 / 15 : ℝ))

private lemma tendsto_burr3Threshold_atTop : Tendsto burr3Threshold atTop atTop := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 15 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  rw [← eventually_atTop]
  filter_upwards [hrpow.eventually_ge_atTop (b : ℝ)] with n hn
  exact Nat.le_floor hn

private lemma tendsto_burr3Threshold_rate :
    Tendsto (fun n : ℕ ↦
      (burr3Threshold n : ℝ) * (Real.log n) ^ (3 : ℝ) / (n : ℝ) ^ ((4 * (3 : ℝ) + 1)⁻¹))
      atTop (𝓝 0) := by
  have hlog_littleO : (fun x : ℝ ↦ (Real.log x) ^ (3 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (2 / 195 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 585)).pow (n := 3)
      (by norm_num)
    refine h1.congr' (Eventually.of_forall fun x ↦ ?_) ?_
    · exact (Real.rpow_natCast (Real.log x) 3).symm
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1; norm_num
  have hbound_zero : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ)) ^ (3 : ℝ) / (n : ℝ) ^ (2 / 195 : ℝ)) atTop (𝓝 0) :=
    hlog_littleO.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hbound_zero
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hk_le : (burr3Threshold n : ℝ) ≤ (n : ℝ) ^ (1 / 15 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hsplit : (n : ℝ) ^ ((4 * (3 : ℝ) + 1)⁻¹) =
      (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (2 / 195 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; norm_num
  rw [hsplit]
  calc (burr3Threshold n : ℝ) * (Real.log n) ^ (3 : ℝ) /
        ((n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (2 / 195 : ℝ))
      ≤ (n : ℝ) ^ (1 / 15 : ℝ) * (Real.log n) ^ (3 : ℝ) /
          ((n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (2 / 195 : ℝ)) := by gcongr
    _ = (Real.log (n : ℝ)) ^ (3 : ℝ) / (n : ℝ) ^ (2 / 195 : ℝ) := by
        have hnp : (n : ℝ) ^ (1 / 15 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hnp]

private lemma tendsto_burr3Threshold_A :
    Tendsto (fun n : ℕ ↦ (burr3Threshold n : ℝ) * (3 * ((n : ℝ) / (burr3Threshold n : ℝ)))⁻¹)
      atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(13 / 15 : ℝ)) / 3) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 15)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, zero_div] using hpow.div_const (3 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim0
  filter_upwards [eventually_ge_atTop 1, tendsto_burr3Threshold_atTop.eventually_ge_atTop 1]
    with n hn1 hk1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < burr3Threshold n := by positivity
  have hk_le : (burr3Threshold n : ℝ) ≤ (n : ℝ) ^ (1 / 15 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  rw [show (burr3Threshold n : ℝ) * (3 * ((n : ℝ) / (burr3Threshold n : ℝ)))⁻¹ =
      ((burr3Threshold n : ℝ) ^ 2 / (n : ℝ)) / 3 by field_simp [hk_pos.ne', hn_pos.ne']]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc (burr3Threshold n : ℝ) ^ 2 / (n : ℝ)
      ≤ ((n : ℝ) ^ (1 / 15 : ℝ)) ^ 2 / (n : ℝ) := by gcongr
    _ = (n : ℝ) ^ (-(13 / 15 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
        congr 1; norm_num

/-- **Joint non-vacuity witness**: the Burr XII (`α = 3`) distribution with `ρ = -1`,
`A(t) = (3 t)⁻¹`, `η = 0`, `t₀ = 2`, and `k(n) = ⌊n^{1/15}⌋` satisfies all hypotheses and
conclusions of Theorem 1 (`thm_order_*`), Theorem 2 (`thm_hill_*`, `thm_pickands_*`, ordered &
unordered), and Theorem 3 (`tendstoInDistribution_pwmMoments_*`, `thm_pwm_norm_*`, ordered &
unordered) simultaneously for both Norros-Reittu and Chung-Lu models. -/
theorem exists_joint_paper_theorems_witness :
    ∃ (μ : Measure ℝ) (α η t₀ ρ : ℝ) (A : ℝ → ℝ) (k : ℕ → ℕ),
      ∃ (_ : IsProbabilityMeasure μ),
        μ (Set.Iic 0) = 0 ∧ Continuous (cdf μ) ∧ 2 < α ∧
        HasRegularlyVaryingTailQuantile μ α ∧ HasLowerQuantileSpacing μ α η t₀ ∧
        HasSecondOrderRegularVariation μ α ρ A ∧
        Tendsto k atTop atTop ∧
        Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
          {p | IsAlignedUpperDegrees n (k n) (adjDegree n p.2)}) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
          {p | IsAlignedUpperDegrees n (k n) (adjDegree n p.2)}) atTop (𝓝 1) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ unorderedNorrosReittuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ unorderedChungLuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ unorderedNorrosReittuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) ∧
        TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
            (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
          atTop (id : ℝ → ℝ) (fun n ↦ unorderedChungLuMeasure μ n)
          (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) ∧
        TendstoInDistribution
          (fun n (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
            let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
            let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
            (WithLp.toLp 2
              ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) Dvec / a_n - (1 - α⁻¹)⁻¹),
                Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) Dvec / a_n - (2 * (2 - α⁻¹))⁻¹)] :
              EuclideanSpace ℝ (Fin 2)))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun n ↦ orderedNorrosReittuMeasure μ n) (multivariateGaussian 0 (pwmCovMatrix α⁻¹)) ∧
        TendstoInDistribution
          (fun n (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
            let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
            let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
            (WithLp.toLp 2
              ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) Dvec / a_n - (1 - α⁻¹)⁻¹),
                Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) Dvec / a_n - (2 * (2 - α⁻¹))⁻¹)] :
              EuclideanSpace ℝ (Fin 2)))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun n ↦ orderedChungLuMeasure μ n) (multivariateGaussian 0 (pwmCovMatrix α⁻¹)) := by
  refine ⟨burr3Measure, 3, 0, 2, -1, (fun t ↦ (3 * t)⁻¹), burr3Threshold,
    instIsProbabilityMeasureBurr3, burr3Measure_Iic_zero, continuous_cdf_burr3Measure,
    by norm_num, hasRegularlyVaryingTailQuantile_burr3Measure,
    hasLowerQuantileSpacing_burr3Measure, hasSecondOrderRegularVariation_burr3Measure,
    tendsto_burr3Threshold_atTop, tendsto_burr3Threshold_rate, tendsto_burr3Threshold_A, ?_⟩
  refine ⟨thm_order_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      tendsto_burr3Threshold_atTop tendsto_burr3Threshold_rate,
    thm_order_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      tendsto_burr3Threshold_atTop tendsto_burr3Threshold_rate,
    thm_hill_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_hill_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_hill_unordered_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_hill_unordered_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_pickands_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_pickands_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_pickands_unordered_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_pickands_unordered_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    tendstoInDistribution_pwmMoments_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      (by norm_num) hasRegularlyVaryingTailQuantile_burr3Measure
      hasLowerQuantileSpacing_burr3Measure hasSecondOrderRegularVariation_burr3Measure
      tendsto_burr3Threshold_atTop tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    tendstoInDistribution_pwmMoments_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      (by norm_num) hasRegularlyVaryingTailQuantile_burr3Measure
      hasLowerQuantileSpacing_burr3Measure hasSecondOrderRegularVariation_burr3Measure
      tendsto_burr3Threshold_atTop tendsto_burr3Threshold_rate tendsto_burr3Threshold_A⟩

/-- **Joint non-vacuity witness for Theorem 3 PWM asymptotic normality**: instantiates
`thm_pwm_norm_norrosReittu`, `thm_pwm_norm_chungLu`, `thm_pwm_norm_unordered_norrosReittu`, and
`thm_pwm_norm_unordered_chungLu` on the same Burr XII (`α = 3`) model. -/
theorem exists_joint_pwm_norm_witness :
    let μ := burr3Measure
    let α : ℝ := 3
    let k := burr3Threshold
    TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
        (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr (by norm_num : 2 < α) |>.trans_eq
            (one_div 2).symm)))) ∧
    TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
        (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr (by norm_num : 2 < α) |>.trans_eq
            (one_div 2).symm)))) ∧
    TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
        (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr (by norm_num : 2 < α) |>.trans_eq
            (one_div 2).symm)))) ∧
    TendstoInDistribution (fun n p ↦ Real.sqrt (k n : ℝ) *
        (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr (by norm_num : 2 < α) |>.trans_eq
            (one_div 2).symm)))) :=
  ⟨thm_pwm_norm_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_pwm_norm_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_pwm_norm_unordered_norrosReittu burr3Measure_Iic_zero continuous_cdf_burr3Measure
      (by norm_num) hasRegularlyVaryingTailQuantile_burr3Measure
      hasLowerQuantileSpacing_burr3Measure hasSecondOrderRegularVariation_burr3Measure
      tendsto_burr3Threshold_atTop tendsto_burr3Threshold_rate tendsto_burr3Threshold_A,
    thm_pwm_norm_unordered_chungLu burr3Measure_Iic_zero continuous_cdf_burr3Measure (by norm_num)
      hasRegularlyVaryingTailQuantile_burr3Measure hasLowerQuantileSpacing_burr3Measure
      hasSecondOrderRegularVariation_burr3Measure tendsto_burr3Threshold_atTop
      tendsto_burr3Threshold_rate tendsto_burr3Threshold_A⟩

end JointWitness

end Papers.arxiv_2410_22703
