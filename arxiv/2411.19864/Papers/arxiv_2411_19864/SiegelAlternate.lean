module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "An Elementary Proof of a Remarkable Relation Between the Squircle and
   Lemniscate", arXiv:2411.19864 (v1), https://arxiv.org/abs/2411.19864, DOI:
   https://doi.org/10.1080/0025570X.2026.2649689. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2411_19864.Defs
public import Papers.arxiv_2411_19864.PolarAndMain

/-!
# Siegel's Integral Transformation and Alternate Geometric Proof

This module formalizes Section 4 (and the tangent sector-area equations `\label{hyperbolic_area1}`,
`\label{hyperbolic_area2}` of Section 3) of Z. Fiedorowicz and M. V. Ramalingam, *An Elementary
Proof of a Remarkable Relation Between the Squircle and Lemniscate* (`arXiv:2411.19864v1`).

## Main definitions and results

* `Papers.arxiv_2411_19864.siegelSub`: Siegel's rational-radical substitution
  `v ↦ √2 v / √(1 + v⁴)`.
* `Papers.arxiv_2411_19864.siegel_integral_relation`: Siegel's integral identity
  `∫₀^{R'} (1 - r⁴)⁻¹/² dr = √2 ∫₀^T (1 + v⁴)⁻¹/² dv`.
* `Papers.arxiv_2411_19864.squircleSectorArea_eq_tangent_integral`: tangent substitution formula
  `2 a(α) = ∫₀^{tan α} (1 + v⁴)⁻¹/² dv`.
* `Papers.arxiv_2411_19864.alternate_result`: `Theorem \ref{alternate_result}`, proving
  `l = 2 a √2` where `l` is the lemniscate arc length from `O` to `D` with
  `OD² = (1 - OB⁴) / (1 + OB⁴)`.
* `Papers.arxiv_2411_19864.arc_equality`: `Proposition \ref{arc_equality}`, proving
  `arc(O, D) = arc(C, P)`.
* `Papers.arxiv_2411_19864.main_result_from_alternate`: alternative proof of
  `Theorem \ref{main_result}` deduced from `alternate_result` and `arc_equality`.
* `Papers.arxiv_2411_19864.direct_substitution_integral`: direct substitution identity
  `∫_{R²}^1 (1 - r⁴)⁻¹/² dr = √2 ∫₀^T (1 + v⁴)⁻¹/² dv` (`T = √((1 - R²) / (1 + R²))`).

## Source correspondence

* `lemni_squircle_v7.tex`, Equations `(\ref{hyperbolic_area1})`, `(\ref{hyperbolic_area2})`,
  `(\ref{Siegel_relation})`, `(\ref{Siegel_substitution})`, `(\ref{Siegel_relation2})`,
  `Theorem \ref{alternate_result}`, `Proposition \ref{arc_equality}`, and final remark.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2411_19864

/-! ### Siegel's substitution -/

/-- Siegel's substitution `r(v) = √2 v / √(1 + v⁴)`. -/
noncomputable def siegelSub (v : ℝ) : ℝ :=
  √2 * v / √(1 + v ^ 4)

theorem siegelSub_def (v : ℝ) : siegelSub v = √2 * v / √(1 + v ^ 4) := rfl

@[simp]
theorem siegelSub_zero : siegelSub 0 = 0 := by
  simp [siegelSub_def]

@[simp]
theorem siegelSub_one : siegelSub 1 = 1 := by
  rw [siegelSub_def]
  have h1 : (1 : ℝ) + 1 ^ 4 = 2 := by norm_num
  rw [h1, mul_one, div_self (by positivity)]

theorem siegelSub_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ siegelSub v := by
  rw [siegelSub_def]
  positivity

theorem siegelSub_lt_one {v : ℝ} (hv : v ≠ 1) : siegelSub v < 1 := by
  rw [siegelSub_def, div_lt_one (Real.sqrt_pos.mpr (by positivity))]
  rcases le_or_gt v 0 with hv0 | hv0
  · have h1 : √2 * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv0
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + v ^ 4 by positivity)]
  · have hsq : √2 * v = √(2 * v ^ 2) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hv0.le]
    rw [hsq]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1mv : 1 - v ^ 2 ≠ 0 := by
      rw [show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hv.symm) (by linarith)
    have hdiff : 0 < (1 - v ^ 2) ^ 2 := sq_pos_of_ne_zero h1mv
    linarith [show (1 - v ^ 2) ^ 2 = 1 - 2 * v ^ 2 + v ^ 4 by ring]

theorem siegelSub_le_one (v : ℝ) : siegelSub v ≤ 1 := by
  rcases eq_or_ne v 1 with rfl | hv
  · simp
  · exact (siegelSub_lt_one hv).le

/-- Algebraic identity `1 - (siegelSub v)⁴ = ((1 - v⁴) / (1 + v⁴))²`. -/
theorem one_sub_siegelSub_pow_four (v : ℝ) :
    1 - siegelSub v ^ 4 = ((1 - v ^ 4) / (1 + v ^ 4)) ^ 2 := by
  rw [siegelSub_def, div_pow]
  have h1 : (√2 * v) ^ 4 = 4 * v ^ 4 := by
    calc
      (√2 * v) ^ 4 = (√2 ^ 2) ^ 2 * v ^ 4 := by ring
      _ = 4 * v ^ 4 := by rw [Real.sq_sqrt zero_le_two]; ring
  have h2 : √(1 + v ^ 4) ^ 4 = (1 + v ^ 4) ^ 2 := by
    calc
      √(1 + v ^ 4) ^ 4 = (√(1 + v ^ 4) ^ 2) ^ 2 := by ring
      _ = (1 + v ^ 4) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have hden : 1 + v ^ 4 ≠ 0 := by positivity
  rw [h1, h2]
  field_simp
  ring

/-- Derivative `d/dv (siegelSub v) = √2 (1 - v⁴) / ((1 + v⁴) √(1 + v⁴))`. -/
theorem hasDerivAt_siegelSub (v : ℝ) :
    HasDerivAt siegelSub (√2 * (1 - v ^ 4) / ((1 + v ^ 4) * √(1 + v ^ 4))) v := by
  have h1 : 0 < 1 + v ^ 4 := by positivity
  have hd_num : HasDerivAt (fun t : ℝ ↦ √2 * t) (√2 * 1) v :=
    (hasDerivAt_id' v).const_mul √2
  have hd_pow4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * v ^ 3) v := by
    have h := (hasDerivAt_id' v).pow 4
    norm_num at h
    exact h
  have hd_den : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 4)) (4 * v ^ 3 / (2 * √(1 + v ^ 4))) v :=
    HasDerivAt.sqrt (hd_pow4.const_add 1) h1.ne'
  have hq := hd_num.div hd_den (Real.sqrt_pos.mpr h1).ne'
  rw [funext siegelSub_def]
  convert hq using 1
  have hsq : √(1 + v ^ 4) ^ 2 = 1 + v ^ 4 := Real.sq_sqrt h1.le
  have hs_ne : √(1 + v ^ 4) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hd_ne : 1 + v ^ 4 ≠ 0 := h1.ne'
  field_simp
  rw [hsq]
  ring

private lemma measurable_inv_sqrt_one_sub_pow_four :
    Measurable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) :=
  measurable_const.div (Continuous.measurable (by fun_prop))

/-- Siegel's integral transformation:
for every `T ∈ [0, 1]`, `∫₀^{siegelSub T} (1 - r⁴)⁻¹/² dr = √2 ∫₀^T (1 + v⁴)⁻¹/² dv`. -/
theorem siegel_integral_relation {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ r in (0 : ℝ)..siegelSub T, 1 / √(1 - r ^ 4) =
      √2 * ∫ v in (0 : ℝ)..T, 1 / √(1 + v ^ 4) := by
  have h_lt : ∀ t ∈ Ico (0 : ℝ) 1,
      (∫ r in (0 : ℝ)..siegelSub t, 1 / √(1 - r ^ 4)) -
        √2 * ∫ v in (0 : ℝ)..t, 1 / √(1 + v ^ 4) = 0 := by
    intro t ht
    have hcont_rhs : Continuous (fun v : ℝ ↦ 1 / √(1 + v ^ 4)) := by
      refine Continuous.div continuous_const ?_ fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
      exact Continuous.sqrt (continuous_const.add (continuous_id.pow 4))
    have h_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun x ↦
          (∫ r in (0 : ℝ)..siegelSub x, 1 / √(1 - r ^ 4)) -
            √2 * ∫ v in (0 : ℝ)..x, 1 / √(1 + v ^ 4)) 0 u := by
      intro u hu
      have hsu0 : 0 ≤ siegelSub u := siegelSub_nonneg hu.1.le
      have hsu1 : siegelSub u < 1 := siegelSub_lt_one hu.2.ne
      have hcont_lhs : ContinuousOn (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) (uIcc 0 (siegelSub u)) := by
        rw [uIcc_of_le hsu0]
        refine ContinuousOn.div continuousOn_const ?_ fun r hr ↦ ?_
        · exact ContinuousOn.sqrt (continuous_const.sub (continuous_id.pow 4)).continuousOn
        · have hr4 : r ^ 4 < 1 := pow_lt_one₀ hr.1 (lt_of_le_of_lt hr.2 hsu1) (by norm_num)
          exact (Real.sqrt_pos.mpr (by linarith)).ne'
      have hftc1 : HasDerivAt (fun y ↦ ∫ r in (0 : ℝ)..y, 1 / √(1 - r ^ 4))
          (1 / √(1 - siegelSub u ^ 4)) (siegelSub u) := by
        refine intervalIntegral.integral_hasDerivAt_right
          hcont_lhs.intervalIntegrable
          measurable_inv_sqrt_one_sub_pow_four.stronglyMeasurable.stronglyMeasurableAtFilter ?_
        have hu4 : siegelSub u ^ 4 < 1 := pow_lt_one₀ hsu0 hsu1 (by norm_num)
        refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr (by linarith)).ne'
        exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 4))
      have hd1 := hftc1.comp u (hasDerivAt_siegelSub u)
      have hftc2 : HasDerivAt (fun x ↦ √2 * ∫ v in (0 : ℝ)..x, 1 / √(1 + v ^ 4))
          (√2 * (1 / √(1 + u ^ 4))) u :=
        (intervalIntegral.integral_hasDerivAt_right (hcont_rhs.intervalIntegrable 0 u)
          hcont_rhs.stronglyMeasurable.stronglyMeasurableAtFilter
          hcont_rhs.continuousAt).const_mul √2
      have hsub := hd1.sub hftc2
      have h1mu : 0 ≤ (1 - u ^ 4) / (1 + u ^ 4) := by
        have : u ^ 4 ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
        exact div_nonneg (by linarith) (by positivity)
      have hval : 1 / √(1 - siegelSub u ^ 4) *
          (√2 * (1 - u ^ 4) / ((1 + u ^ 4) * √(1 + u ^ 4))) -
          √2 * (1 / √(1 + u ^ 4)) = 0 := by
        rw [one_sub_siegelSub_pow_four, Real.sqrt_sq h1mu]
        have hu_num : 1 - u ^ 4 ≠ 0 := by
          have : u ^ 4 < 1 := pow_lt_one₀ hu.1.le hu.2 (by norm_num)
          linarith
        have hu_den : 1 + u ^ 4 ≠ 0 := by positivity
        have hu_sq : √(1 + u ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
        ring
      rw [hval] at hsub
      exact hsub
    have hcont_diff : ContinuousOn (fun x ↦
        (∫ r in (0 : ℝ)..siegelSub x, 1 / √(1 - r ^ 4)) -
          √2 * ∫ v in (0 : ℝ)..x, 1 / √(1 + v ^ 4)) (Icc 0 t) := by
      refine ContinuousOn.sub ?_ ?_
      · intro x hx
        have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht.2
        have hsx0 : 0 ≤ siegelSub x := siegelSub_nonneg hx.1
        have hsx1 : siegelSub x < 1 := siegelSub_lt_one hx1.ne
        have hcont_inner : ContinuousOn (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) (uIcc 0 (siegelSub x)) := by
          rw [uIcc_of_le hsx0]
          refine ContinuousOn.div continuousOn_const ?_ fun r hr ↦ ?_
          · exact ContinuousOn.sqrt (continuous_const.sub (continuous_id.pow 4)).continuousOn
          · have hr4 : r ^ 4 < 1 := pow_lt_one₀ hr.1 (lt_of_le_of_lt hr.2 hsx1) (by norm_num)
            exact (Real.sqrt_pos.mpr (by linarith)).ne'
        have hftc : HasDerivAt (fun y ↦ ∫ r in (0 : ℝ)..y, 1 / √(1 - r ^ 4))
            (1 / √(1 - siegelSub x ^ 4)) (siegelSub x) := by
          refine intervalIntegral.integral_hasDerivAt_right
            hcont_inner.intervalIntegrable
            measurable_inv_sqrt_one_sub_pow_four.stronglyMeasurable.stronglyMeasurableAtFilter ?_
          have hx4 : siegelSub x ^ 4 < 1 := pow_lt_one₀ hsx0 hsx1 (by norm_num)
          refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr (by linarith)).ne'
          exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 4))
        have hcont_s : Continuous siegelSub := by
          rw [funext siegelSub_def]
          refine Continuous.div (continuous_const.mul continuous_id) ?_
            fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
          exact Continuous.sqrt (continuous_const.add (continuous_id.pow 4))
        exact (hftc.continuousAt.comp hcont_s.continuousAt).continuousWithinAt
      · have hftc2 : ∀ x : ℝ, HasDerivAt (fun y ↦ √2 * ∫ v in (0 : ℝ)..y, 1 / √(1 + v ^ 4))
            (√2 * (1 / √(1 + x ^ 4))) x := fun x ↦
          (intervalIntegral.integral_hasDerivAt_right (hcont_rhs.intervalIntegrable 0 x)
            hcont_rhs.stronglyMeasurable.stronglyMeasurableAtFilter
            hcont_rhs.continuousAt).const_mul √2
        exact (continuous_iff_continuousAt.mpr fun x ↦ (hftc2 x).continuousAt).continuousOn
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun x ↦ (∫ r in (0 : ℝ)..siegelSub x, 1 / √(1 - r ^ 4)) -
          √2 * ∫ v in (0 : ℝ)..x, 1 / √(1 + v ^ 4))
        (fun _ ↦ 0) ht_pos hcont_diff
        (fun x hx ↦ h_deriv x ⟨hx.1, lt_trans hx.2 ht.2⟩)
      have ht_ne : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
      rw [eq_comm, div_eq_iff ht_ne, zero_mul, siegelSub_zero, intervalIntegral.integral_same,
        intervalIntegral.integral_same, mul_zero, sub_zero] at hslope
      rwa [sub_zero] at hslope
  rcases lt_or_eq_of_le hT1 with hT_lt | rfl
  · exact sub_eq_zero.mp (h_lt T ⟨hT0, hT_lt⟩)
  · rw [siegelSub_one]
    have hcont_rhs : Continuous (fun v : ℝ ↦ 1 / √(1 + v ^ 4)) := by
      refine Continuous.div continuous_const ?_ fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
      exact Continuous.sqrt (continuous_const.add (continuous_id.pow 4))
    have h_lim_rhs : Tendsto (fun t ↦ √2 * ∫ v in (0 : ℝ)..t, 1 / √(1 + v ^ 4))
        (𝓝[<] 1) (𝓝 (√2 * ∫ v in (0 : ℝ)..1, 1 / √(1 + v ^ 4))) := by
      have hcont_int : Continuous (fun t : ℝ ↦ √2 * ∫ v in (0 : ℝ)..t, 1 / √(1 + v ^ 4)) :=
        continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦
          (intervalIntegral.integral_hasDerivAt_right (hcont_rhs.intervalIntegrable 0 x)
            hcont_rhs.stronglyMeasurable.stronglyMeasurableAtFilter
            hcont_rhs.continuousAt).continuousAt)
      exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_lim_lhs : Tendsto (fun t ↦ ∫ r in (0 : ℝ)..siegelSub t, 1 / √(1 - r ^ 4))
        (𝓝[<] 1) (𝓝 (∫ r in (0 : ℝ)..1, 1 / √(1 - r ^ 4))) := by
      rw [← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral zero_le_one]
      have heq_f : ∀ᶠ t in 𝓝[<] (1 : ℝ),
          (∫ r in (0 : ℝ)..siegelSub t, 1 / √(1 - r ^ 4)) =
            ∫ r in Ioo (0 : ℝ) 1, (Ioo 0 (siegelSub t)).indicator
              (fun r ↦ 1 / √(1 - r ^ 4)) r := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hst0 : 0 ≤ siegelSub t := siegelSub_nonneg ht.1.le
        have hst1 : siegelSub t ≤ 1 := siegelSub_le_one t
        rw [← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral hst0,
          MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hst1)]
      have hdom : Tendsto (fun t ↦ ∫ r in Ioo (0 : ℝ) 1,
          (Ioo 0 (siegelSub t)).indicator (fun r ↦ 1 / √(1 - r ^ 4)) r)
          (𝓝[<] 1) (𝓝 (∫ r in Ioo (0 : ℝ) 1, 1 / √(1 - r ^ 4))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun r ↦ 1 / √(1 - r ^ 4)) ?_ ?_ integrableOn_Ioo_lemniscate_radial ?_
        · filter_upwards with t
          exact (measurable_inv_sqrt_one_sub_pow_four.indicator
            measurableSet_Ioo).aestronglyMeasurable
        · filter_upwards with t
          filter_upwards with r
          by_cases hr : r ∈ Ioo 0 (siegelSub t)
          · rw [indicator_of_mem hr, Real.norm_of_nonneg (by positivity)]
          · rw [indicator_of_notMem hr, norm_zero]
            positivity
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hs_t : Tendsto siegelSub (𝓝[<] 1) (𝓝 1) := by
            have hcont_s : Continuous siegelSub := by
              rw [funext siegelSub_def]
              refine Continuous.div (continuous_const.mul continuous_id) ?_
                fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
              exact Continuous.sqrt (continuous_const.add (continuous_id.pow 4))
            have hlim : Tendsto siegelSub (𝓝[<] 1) (𝓝 (siegelSub 1)) :=
              hcont_s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            rwa [siegelSub_one] at hlim
          refine Filter.tendsto_iff_eventually.mpr fun s hs ↦ ?_
          filter_upwards [hs_t.eventually (lt_mem_nhds hr.2)] with t ht
          rw [indicator_of_mem (show r ∈ Ioo 0 (siegelSub t) from ⟨hr.1, ht⟩)]
          exact mem_of_mem_nhds hs
      exact hdom.congr' (heq_f.mono fun t ht ↦ ht.symm)
    have h_zero : Tendsto (fun t ↦
        (∫ r in (0 : ℝ)..siegelSub t, 1 / √(1 - r ^ 4)) -
          √2 * ∫ v in (0 : ℝ)..t, 1 / √(1 + v ^ 4)) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact (h_lt t ⟨ht.1.le, ht.2⟩).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique (h_lim_lhs.sub h_lim_rhs) h_zero)

/-! ### Tangent integral for squircle sector area -/

/-- Tangent substitution identity:
for every `α ∈ (-π / 2, π / 2)`, `2 a(α) = ∫₀^{tan α} (1 + v⁴)⁻¹/² dv`. -/
theorem squircleSectorArea_eq_tangent_integral {α : ℝ} (hα0 : -π / 2 < α) (hα1 : α < π / 2) :
    2 * squircleSectorArea α = ∫ v in (0 : ℝ)..Real.tan α, 1 / √(1 + v ^ 4) := by
  have hcont_v : Continuous (fun v : ℝ ↦ 1 / √(1 + v ^ 4)) := by
    refine Continuous.div continuous_const ?_ fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Continuous.sqrt (continuous_const.add (continuous_id.pow 4))
  have hcont_θ : Continuous (fun θ : ℝ ↦ 1 / √(1 + Real.cos (2 * θ) ^ 2)) := by
    refine Continuous.div continuous_const ?_ fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Continuous.sqrt (continuous_const.add
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2))
  have h_deriv : ∀ u ∈ Ioo (-π / 2) (π / 2),
      HasDerivAt (fun x ↦
        2 * squircleSectorArea x - ∫ v in (0 : ℝ)..Real.tan x, 1 / √(1 + v ^ 4)) 0 u := by
    intro u hu
    have hcos_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
    have hd1 : HasDerivAt (fun x ↦ 2 * squircleSectorArea x)
        (2 * ((1 / √2) * (1 / √(1 + Real.cos (2 * u) ^ 2)))) u := by
      rw [funext squircleSectorArea_def]
      exact ((intervalIntegral.integral_hasDerivAt_right (hcont_θ.intervalIntegrable 0 u)
        hcont_θ.stronglyMeasurable.stronglyMeasurableAtFilter
        hcont_θ.continuousAt).const_mul (1 / √2)).const_mul 2
    have hftc2 : HasDerivAt (fun y ↦ ∫ v in (0 : ℝ)..y, 1 / √(1 + v ^ 4))
        (1 / √(1 + Real.tan u ^ 4)) (Real.tan u) :=
      intervalIntegral.integral_hasDerivAt_right (hcont_v.intervalIntegrable 0 (Real.tan u))
        hcont_v.stronglyMeasurable.stronglyMeasurableAtFilter hcont_v.continuousAt
    have hd2 := hftc2.comp u (Real.hasDerivAt_tan hcos_pos.ne')
    have hsub := hd1.sub hd2
    have htan_id : √(1 + Real.tan u ^ 4) * Real.cos u ^ 2 =
        √(1 + Real.cos (2 * u) ^ 2) / √2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hcos4 : 0 < Real.cos u ^ 4 := by positivity
      have hnum : 1 + Real.sin u ^ 4 / Real.cos u ^ 4 =
          (Real.cos u ^ 4 + Real.sin u ^ 4) / Real.cos u ^ 4 := by
        field_simp
      have hsum4 : Real.cos u ^ 4 + Real.sin u ^ 4 = (1 + Real.cos (2 * u) ^ 2) / 2 := by
        have hc2 : Real.cos u ^ 2 = (1 + Real.cos (2 * u)) / 2 := by
          rw [Real.cos_two_mul]
          linarith [Real.cos_sq_add_sin_sq u]
        have hs2 : Real.sin u ^ 2 = (1 - Real.cos (2 * u)) / 2 := by
          rw [Real.cos_two_mul]
          linarith [Real.cos_sq_add_sin_sq u]
        calc
          Real.cos u ^ 4 + Real.sin u ^ 4 = (Real.cos u ^ 2) ^ 2 + (Real.sin u ^ 2) ^ 2 := by ring
          _ = ((1 + Real.cos (2 * u)) / 2) ^ 2 + ((1 - Real.cos (2 * u)) / 2) ^ 2 := by
                rw [hc2, hs2]
          _ = (1 + Real.cos (2 * u) ^ 2) / 2 := by ring
      rw [hnum, hsum4, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        show Real.cos u ^ 4 = (Real.cos u ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg (Real.cos u))]
      have hc_ne : Real.cos u ^ 2 ≠ 0 := by positivity
      field_simp
    have hval : 2 * ((1 / √2) * (1 / √(1 + Real.cos (2 * u) ^ 2))) -
        1 / √(1 + Real.tan u ^ 4) * (1 / Real.cos u ^ 2) = 0 := by
      have h2_ne : (√2 : ℝ) ≠ 0 := by positivity
      have h1_ne : √(1 + Real.cos (2 * u) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have ht_ne : √(1 + Real.tan u ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hc_ne : Real.cos u ^ 2 ≠ 0 := by positivity
      have hcross : 2 * √(1 + Real.tan u ^ 4) * Real.cos u ^ 2 =
          √2 * √(1 + Real.cos (2 * u) ^ 2) := by
        rw [mul_assoc, htan_id]
        field_simp
        rw [Real.sq_sqrt zero_le_two]
      rw [sub_eq_zero]
      field_simp
      exact hcross
    rw [hval] at hsub
    exact hsub
  have hcont_diff : ContinuousOn (fun x ↦
      2 * squircleSectorArea x - ∫ v in (0 : ℝ)..Real.tan x, 1 / √(1 + v ^ 4))
      (Ioo (-π / 2) (π / 2)) := by
    refine ContinuousOn.sub ?_ ?_
    · have hcont_area : Continuous squircleSectorArea := by
        rw [funext squircleSectorArea_def]
        exact continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦
          (intervalIntegral.integral_hasDerivAt_right (hcont_θ.intervalIntegrable 0 x)
            hcont_θ.stronglyMeasurable.stronglyMeasurableAtFilter
            hcont_θ.continuousAt).continuousAt)
      exact (continuous_const.mul hcont_area).continuousOn
    · intro x hx
      have hcos_ne : Real.cos x ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩).ne'
      have hftc2 : HasDerivAt (fun y ↦ ∫ v in (0 : ℝ)..y, 1 / √(1 + v ^ 4))
          (1 / √(1 + Real.tan x ^ 4)) (Real.tan x) :=
        intervalIntegral.integral_hasDerivAt_right (hcont_v.intervalIntegrable 0 (Real.tan x))
          hcont_v.stronglyMeasurable.stronglyMeasurableAtFilter hcont_v.continuousAt
      exact (hftc2.continuousAt.comp (Real.hasDerivAt_tan hcos_ne).continuousAt).continuousWithinAt
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x ↦ 2 * squircleSectorArea x - ∫ v in (0 : ℝ)..Real.tan x, 1 / √(1 + v ^ 4))
      (fun _ ↦ 0) hα_neg (hcont_diff.mono (Icc_subset_Ioo hα0 (by linarith [Real.pi_pos])))
      (fun x hx ↦ h_deriv x ⟨lt_trans hα0 hx.1, lt_trans hx.2 (by linarith [Real.pi_pos])⟩)
    have hne : 0 - α ≠ 0 := sub_ne_zero.mpr hα_neg.ne'
    rw [eq_comm, div_eq_iff hne, zero_mul, Real.tan_zero, squircleSectorArea_zero,
      intervalIntegral.integral_same, mul_zero] at hslope
    linarith
  · simp
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x ↦ 2 * squircleSectorArea x - ∫ v in (0 : ℝ)..Real.tan x, 1 / √(1 + v ^ 4))
      (fun _ ↦ 0) hα_pos (hcont_diff.mono (Icc_subset_Ioo (by linarith [Real.pi_pos]) hα1))
      (fun x hx ↦ h_deriv x ⟨lt_trans (by linarith [Real.pi_pos]) hx.1, lt_trans hx.2 hα1⟩)
    have hne : α - 0 ≠ 0 := sub_ne_zero.mpr hα_pos.ne'
    rw [eq_comm, div_eq_iff hne, zero_mul, Real.tan_zero, squircleSectorArea_zero,
      intervalIntegral.integral_same, mul_zero, sub_zero, sub_zero] at hslope
    exact sub_eq_zero.mp hslope

/-! ### Alternate geometric relation (`Theorem \ref{alternate_result}`) &
  `Proposition \ref{arc_equality}` -/

/-- `Theorem \ref{alternate_result}`: given a point `B` in the first quadrant of the lemniscate
with polar angle `α ∈ [0, π / 4]` and a point `D` in the first quadrant of the lemniscate at
radial distance `γ ∈ [0, 1]` satisfying `OD² = (1 - OB⁴) / (1 + OB⁴)`, the lemniscate arc
length `l` from `O` to `D` and squircular sector area `a` of `OPB'` satisfy `l = 2 a √2`. -/
theorem alternate_result {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π / 4) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hOD : γ ^ 2 = (1 - ‖lemniscatePolarParam α‖ ^ 4) / (1 + ‖lemniscatePolarParam α‖ ^ 4)) :
    lemniscateArcLengthFromO γ - 2 * squircleSectorArea α * √2 = 0 := by
  have _ := hγ1
  have h2α_nn : 0 ≤ Real.cos (2 * α) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨hα0, by linarith [Real.pi_pos]⟩
  have htan0 : 0 ≤ Real.tan α := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα0 (by linarith)
  have htan1 : Real.tan α ≤ 1 := by
    rw [Real.tan_eq_sin_div_cos, div_le_one hcos_pos, ← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hR4 : ‖lemniscatePolarParam α‖ ^ 4 = Real.cos (2 * α) ^ 2 := by
    rw [norm_lemniscatePolarParam hα0 hα1]
    calc
      √(Real.cos (2 * α)) ^ 4 = (√(Real.cos (2 * α)) ^ 2) ^ 2 := by ring
      _ = Real.cos (2 * α) ^ 2 := by rw [Real.sq_sqrt h2α_nn]
  have htan_sq : Real.tan α ^ 2 = (1 - Real.cos (2 * α)) / (1 + Real.cos (2 * α)) := by
    rw [Real.tan_eq_sin_div_cos, div_pow, Real.cos_two_mul]
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hsin2 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith
    have hc_ne : Real.cos α ^ 2 ≠ 0 := by positivity
    have hden_ne : 1 + (2 * Real.cos α ^ 2 - 1) ≠ 0 := by linarith [sq_pos_of_pos hcos_pos]
    rw [hsin2]
    field_simp
    ring
  have hs_sq : siegelSub (Real.tan α) ^ 2 = γ ^ 2 := by
    rw [siegelSub_def, div_pow, Real.sq_sqrt (by positivity), hOD, hR4,
      show (√2 * Real.tan α) ^ 2 = 2 * Real.tan α ^ 2 by
        calc
          (√2 * Real.tan α) ^ 2 = √2 ^ 2 * Real.tan α ^ 2 := by ring
          _ = 2 * Real.tan α ^ 2 := by rw [Real.sq_sqrt zero_le_two],
      show Real.tan α ^ 4 = (Real.tan α ^ 2) ^ 2 by ring, htan_sq]
    have h1p : 1 + Real.cos (2 * α) ≠ 0 := by positivity
    have h1p2 : 1 + Real.cos (2 * α) ^ 2 ≠ 0 := by positivity
    have hden_t : 1 + ((1 - Real.cos (2 * α)) / (1 + Real.cos (2 * α))) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hs_eq : siegelSub (Real.tan α) = γ := by
    have h1 := congr_arg Real.sqrt hs_sq
    rwa [Real.sqrt_sq (siegelSub_nonneg htan0), Real.sqrt_sq hγ0] at h1
  rw [lemniscateArcLengthFromO_def, setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral hγ0,
    ← hs_eq, siegel_integral_relation htan0 htan1,
    ← squircleSectorArea_eq_tangent_integral
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

/-- Direct substitution identity (Remark 12, Eq. 17): for every `R ∈ [0, 1]`,
`∫_{R²}^1 (1 - r⁴)⁻¹/² dr = √2 ∫₀^T (1 + v⁴)⁻¹/² dv` where `T = √((1 - R²) / (1 + R²))`. -/
theorem direct_substitution_integral {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ∫ r in R ^ 2..1, 1 / √(1 - r ^ 4) =
      √2 * ∫ v in (0 : ℝ)..√((1 - R ^ 2) / (1 + R ^ 2)), 1 / √(1 + v ^ 4) := by
  let T : ℝ := √((1 - R ^ 2) / (1 + R ^ 2))
  have hR2_le : R ^ 2 ≤ 1 := pow_le_one₀ hR0 hR1
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT_sq : T ^ 2 = (1 - R ^ 2) / (1 + R ^ 2) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hT1 : T ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by rw [div_le_one (by positivity)]; linarith [sq_nonneg R])
  let rmap : ℝ → ℝ := fun v ↦ (1 - v ^ 2) / (1 + v ^ 2)
  have hrmap_0 : rmap 0 = 1 := by simp [rmap]
  have hrmap_T : rmap T = R ^ 2 := by
    dsimp [rmap]
    rw [hT_sq]
    have h1p : 1 + R ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont_v : Continuous (fun v : ℝ ↦ 1 / √(1 + v ^ 4)) := by
    refine Continuous.div continuous_const ?_ fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Continuous.sqrt (continuous_const.add (continuous_id.pow 4))
  have h_interval : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
      (∫ r in rmap b..rmap a, 1 / √(1 - r ^ 4)) =
        √2 * ∫ v in a..b, 1 / √(1 + v ^ 4) := by
    intro a b ha0 hab hb1
    have h_deriv : ∀ u ∈ Ioo a b,
        HasDerivAt (fun x ↦
          (∫ r in rmap x..rmap a, 1 / √(1 - r ^ 4)) -
            √2 * ∫ v in a..x, 1 / √(1 + v ^ 4)) 0 u := by
      intro u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      have hru_pos : 0 < rmap u := by
        dsimp [rmap]
        have : u ^ 2 < 1 := pow_lt_one₀ hu0.le (lt_of_lt_of_le hu.2 hb1) (by norm_num)
        exact div_pos (by linarith) (by positivity)
      have hru_lt1 : rmap u < 1 := by
        dsimp [rmap]
        rw [div_lt_one (by positivity)]
        linarith [sq_pos_of_pos hu0]
      have hcont_lhs : ContinuousOn (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) (uIcc (rmap u) (rmap a)) := by
        have hle : rmap u ≤ rmap a := by
          dsimp [rmap]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha0.le hu.1.le 2
          nlinarith
        rw [uIcc_of_le hle]
        refine ContinuousOn.div continuousOn_const ?_ fun r hr ↦ ?_
        · exact ContinuousOn.sqrt (continuous_const.sub (continuous_id.pow 4)).continuousOn
        · have hra_lt1 : rmap a < 1 := by
            dsimp [rmap]
            rw [div_lt_one (by positivity)]
            linarith [sq_pos_of_pos ha0]
          have hr4 : r ^ 4 < 1 :=
            pow_lt_one₀ (le_trans hru_pos.le hr.1) (lt_of_le_of_lt hr.2 hra_lt1) (by norm_num)
          exact (Real.sqrt_pos.mpr (by linarith)).ne'
      have hftc_left : HasDerivAt (fun y ↦ ∫ r in y..rmap a, 1 / √(1 - r ^ 4))
          (-(1 / √(1 - rmap u ^ 4))) (rmap u) := by
        refine intervalIntegral.integral_hasDerivAt_left
          hcont_lhs.intervalIntegrable
          measurable_inv_sqrt_one_sub_pow_four.stronglyMeasurable.stronglyMeasurableAtFilter ?_
        have hu4 : rmap u ^ 4 < 1 := pow_lt_one₀ hru_pos.le hru_lt1 (by norm_num)
        refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr (by linarith)).ne'
        exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 4))
      have hd_rmap : HasDerivAt rmap (-4 * u / (1 + u ^ 2) ^ 2) u := by
        have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
          have h := (hasDerivAt_id' u).pow 2
          norm_num at h
          exact h
        have hq := (hd_sq.const_sub 1).div (hd_sq.const_add 1) (by positivity : 1 + u ^ 2 ≠ 0)
        convert hq using 1
        have h1p : 1 + u ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      have hd1 := hftc_left.comp u hd_rmap
      have hftc2 : HasDerivAt (fun x ↦ √2 * ∫ v in a..x, 1 / √(1 + v ^ 4))
          (√2 * (1 / √(1 + u ^ 4))) u :=
        (intervalIntegral.integral_hasDerivAt_right (hcont_v.intervalIntegrable a u)
          hcont_v.stronglyMeasurable.stronglyMeasurableAtFilter
          hcont_v.continuousAt).const_mul √2
      have hsub := hd1.sub hftc2
      have h1mr4 : 1 - rmap u ^ 4 =
          (2 * √2 * u * √(1 + u ^ 4) / (1 + u ^ 2) ^ 2) ^ 2 := by
        dsimp [rmap]
        rw [div_pow, div_pow]
        have h1p : 1 + u ^ 2 ≠ 0 := by positivity
        field_simp
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have hsq4 : √(1 + u ^ 4) ^ 2 = 1 + u ^ 4 := Real.sq_sqrt (by positivity)
        calc
          (1 + u ^ 2) ^ 4 - (1 - u ^ 2) ^ 4 = 8 * u ^ 2 * (1 + u ^ 4) := by ring
          _ = 4 * (√2 ^ 2) * u ^ 2 * (√(1 + u ^ 4) ^ 2) := by rw [hsq2, hsq4]; ring
          _ = u ^ 2 * 2 ^ 2 * √2 ^ 2 * √(1 + u ^ 4) ^ 2 := by ring
      have hden_pos : 0 ≤ 2 * √2 * u * √(1 + u ^ 4) / (1 + u ^ 2) ^ 2 := by positivity
      have hval : -(1 / √(1 - rmap u ^ 4)) * (-4 * u / (1 + u ^ 2) ^ 2) -
          √2 * (1 / √(1 + u ^ 4)) = 0 := by
        rw [h1mr4, Real.sqrt_sq hden_pos]
        have hu_ne : u ≠ 0 := hu0.ne'
        have h2_ne : (√2 : ℝ) ≠ 0 := by positivity
        have h1p_ne : 1 + u ^ 2 ≠ 0 := by positivity
        have h14_ne : √(1 + u ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
        rw [Real.sq_sqrt zero_le_two]
        ring
      rw [hval] at hsub
      exact hsub
    have hcont_diff : ContinuousOn (fun x ↦
        (∫ r in rmap x..rmap a, 1 / √(1 - r ^ 4)) -
          √2 * ∫ v in a..x, 1 / √(1 + v ^ 4)) (Icc a b) := by
      refine ContinuousOn.sub ?_ ?_
      · intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
        have hrx_nn : 0 ≤ rmap x := by
          dsimp [rmap]
          have : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le (le_trans hx.2 hb1)
          exact div_nonneg (by linarith) (by positivity)
        have hrx_lt1 : rmap x < 1 := by
          dsimp [rmap]
          rw [div_lt_one (by positivity)]
          linarith [sq_pos_of_pos hx0]
        have hle : rmap x ≤ rmap a := by
          dsimp [rmap]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha0.le hx.1 2
          nlinarith
        have hcont_lhs : ContinuousOn (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) (uIcc (rmap x) (rmap a)) := by
          rw [uIcc_of_le hle]
          refine ContinuousOn.div continuousOn_const ?_ fun r hr ↦ ?_
          · exact ContinuousOn.sqrt (continuous_const.sub (continuous_id.pow 4)).continuousOn
          · have hra_lt1 : rmap a < 1 := by
              dsimp [rmap]
              rw [div_lt_one (by positivity)]
              linarith [sq_pos_of_pos ha0]
            have hr4 : r ^ 4 < 1 :=
              pow_lt_one₀ (le_trans hrx_nn hr.1) (lt_of_le_of_lt hr.2 hra_lt1) (by norm_num)
            exact (Real.sqrt_pos.mpr (by linarith)).ne'
        have hftc_left : HasDerivAt (fun y ↦ ∫ r in y..rmap a, 1 / √(1 - r ^ 4))
            (-(1 / √(1 - rmap x ^ 4))) (rmap x) := by
          refine intervalIntegral.integral_hasDerivAt_left
            hcont_lhs.intervalIntegrable
            measurable_inv_sqrt_one_sub_pow_four.stronglyMeasurable.stronglyMeasurableAtFilter ?_
          have hx4 : rmap x ^ 4 < 1 := pow_lt_one₀ hrx_nn hrx_lt1 (by norm_num)
          refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr (by linarith)).ne'
          exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 4))
        have hcont_r : Continuous rmap := by
          rw [funext fun v ↦ show rmap v = (1 - v ^ 2) / (1 + v ^ 2) from rfl]
          exact Continuous.div (continuous_const.sub (continuous_id.pow 2))
            (continuous_const.add (continuous_id.pow 2)) fun v ↦ by positivity
        exact (hftc_left.continuousAt.comp hcont_r.continuousAt).continuousWithinAt
      · have hftc2 : ∀ x : ℝ, HasDerivAt (fun y ↦ √2 * ∫ v in a..y, 1 / √(1 + v ^ 4))
            (√2 * (1 / √(1 + x ^ 4))) x := fun x ↦
          (intervalIntegral.integral_hasDerivAt_right (hcont_v.intervalIntegrable a x)
            hcont_v.stronglyMeasurable.stronglyMeasurableAtFilter
            hcont_v.continuousAt).const_mul √2
        exact (continuous_iff_continuousAt.mpr fun x ↦ (hftc2 x).continuousAt).continuousOn
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun x ↦ (∫ r in rmap x..rmap a, 1 / √(1 - r ^ 4)) -
          √2 * ∫ v in a..x, 1 / √(1 + v ^ 4))
        (fun _ ↦ 0) hab_lt hcont_diff h_deriv
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'
      rw [eq_comm, div_eq_iff hne, zero_mul, intervalIntegral.integral_same,
        intervalIntegral.integral_same, mul_zero, sub_zero] at hslope
      exact sub_eq_zero.mp (sub_eq_zero.mp hslope)
  rcases eq_or_lt_of_le hT0 with hT_eq0 | hT_pos
  · have hT0' : T = 0 := hT_eq0.symm
    have hR_eq1 : R = 1 := by
      have h1 : R ^ 2 = 1 := by
        rw [← hrmap_T, hT0', hrmap_0]
      nlinarith
    simp [hR_eq1]
  · have h_lim_rhs : Tendsto (fun a ↦ √2 * ∫ v in a..T, 1 / √(1 + v ^ 4))
        (𝓝[>] 0) (𝓝 (√2 * ∫ v in (0 : ℝ)..T, 1 / √(1 + v ^ 4))) := by
      have hcont_int : Continuous (fun a : ℝ ↦ √2 * ∫ v in a..T, 1 / √(1 + v ^ 4)) :=
        continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦
          (intervalIntegral.integral_hasDerivAt_left (hcont_v.intervalIntegrable x T)
            hcont_v.stronglyMeasurable.stronglyMeasurableAtFilter
            hcont_v.continuousAt).continuousAt)
      exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_lim_lhs : Tendsto (fun a ↦ ∫ r in R ^ 2..rmap a, 1 / √(1 - r ^ 4))
        (𝓝[>] 0) (𝓝 (∫ r in R ^ 2..1, 1 / √(1 - r ^ 4))) := by
      rw [← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral hR2_le]
      have heq_f : ∀ᶠ a in 𝓝[>] (0 : ℝ),
          (∫ r in R ^ 2..rmap a, 1 / √(1 - r ^ 4)) =
            ∫ r in Ioo (R ^ 2) 1, (Ioo (R ^ 2) (rmap a)).indicator
              (fun r ↦ 1 / √(1 - r ^ 4)) r := by
        filter_upwards [Ioo_mem_nhdsGT hT_pos] with a ha
        have hle : R ^ 2 ≤ rmap a := by
          rw [← hrmap_T]
          dsimp [rmap]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : a ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ha.1.le ha.2.le 2
          nlinarith
        have hle1 : rmap a ≤ 1 := by
          dsimp [rmap]
          rw [div_le_one (by positivity)]
          linarith [sq_nonneg a]
        rw [← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral hle,
          MeasureTheory.setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hle1)]
      have hdom : Tendsto (fun a ↦ ∫ r in Ioo (R ^ 2) 1,
          (Ioo (R ^ 2) (rmap a)).indicator (fun r ↦ 1 / √(1 - r ^ 4)) r)
          (𝓝[>] 0) (𝓝 (∫ r in Ioo (R ^ 2) 1, 1 / √(1 - r ^ 4))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun r ↦ 1 / √(1 - r ^ 4)) ?_ ?_
          (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_left (sq_nonneg R))) ?_
        · filter_upwards with a
          exact (measurable_inv_sqrt_one_sub_pow_four.indicator
            measurableSet_Ioo).aestronglyMeasurable
        · filter_upwards with a
          filter_upwards with r
          by_cases hr : r ∈ Ioo (R ^ 2) (rmap a)
          · rw [indicator_of_mem hr, Real.norm_of_nonneg (by positivity)]
          · rw [indicator_of_notMem hr, norm_zero]
            positivity
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hr_t : Tendsto rmap (𝓝[>] 0) (𝓝 1) := by
            rw [← hrmap_0]
            have hcont_r : Continuous rmap := by
              rw [funext fun v ↦ show rmap v = (1 - v ^ 2) / (1 + v ^ 2) from rfl]
              exact Continuous.div (continuous_const.sub (continuous_id.pow 2))
                (continuous_const.add (continuous_id.pow 2)) fun v ↦ by positivity
            exact hcont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          refine Filter.tendsto_iff_eventually.mpr fun s hs ↦ ?_
          filter_upwards [hr_t.eventually (lt_mem_nhds hr.2)] with a ha
          rw [indicator_of_mem (show r ∈ Ioo (R ^ 2) (rmap a) from ⟨hr.1, ha⟩)]
          exact mem_of_mem_nhds hs
      exact hdom.congr' (heq_f.mono fun a ha ↦ ha.symm)
    have heq_lim : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (∫ r in R ^ 2..rmap a, 1 / √(1 - r ^ 4)) =
          √2 * ∫ v in a..T, 1 / √(1 + v ^ 4) := by
      filter_upwards [Ioo_mem_nhdsGT hT_pos] with a ha
      rw [← hrmap_T]
      exact h_interval ha.1 ha.2.le hT1
    exact tendsto_nhds_unique h_lim_lhs (h_lim_rhs.congr' (heq_lim.mono fun a ha ↦ ha.symm))

/-- Integral form of `Proposition \ref{arc_equality}`: when `γ² = (1 - R⁴) / (1 + R⁴)` with
`R, γ ∈ [0, 1]`, `∫₀^γ (1 - r⁴)⁻¹/² dr = ∫_{R²}^1 (1 - r⁴)⁻¹/² dr`. -/
theorem arc_equality_integral {R γ : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    (hγ : γ ^ 2 = (1 - R ^ 4) / (1 + R ^ 4)) :
    ∫ r in (0 : ℝ)..γ, 1 / √(1 - r ^ 4) = ∫ r in R ^ 2..1, 1 / √(1 - r ^ 4) := by
  let T : ℝ := √((1 - R ^ 2) / (1 + R ^ 2))
  have hR2_le : R ^ 2 ≤ 1 := pow_le_one₀ hR0 hR1
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT_sq : T ^ 2 = (1 - R ^ 2) / (1 + R ^ 2) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hT1 : T ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by rw [div_le_one (by positivity)]; linarith [sq_nonneg R])
  have hs_sq : siegelSub T ^ 2 = γ ^ 2 := by
    rw [siegelSub_def, div_pow, Real.sq_sqrt (by positivity), hγ,
      show (√2 * T) ^ 2 = 2 * T ^ 2 by
        calc
          (√2 * T) ^ 2 = √2 ^ 2 * T ^ 2 := by ring
          _ = 2 * T ^ 2 := by rw [Real.sq_sqrt zero_le_two],
      show T ^ 4 = (T ^ 2) ^ 2 by ring, hT_sq]
    have h1p : 1 + R ^ 2 ≠ 0 := by positivity
    have h1p4 : 1 + R ^ 4 ≠ 0 := by positivity
    have hden : 1 + ((1 - R ^ 2) / (1 + R ^ 2)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hs_eq : siegelSub T = γ := by
    have h1 := congr_arg Real.sqrt hs_sq
    rwa [Real.sqrt_sq (siegelSub_nonneg hT0), Real.sqrt_sq hγ0] at h1
  rw [← hs_eq, siegel_integral_relation hT0 hT1, direct_substitution_integral hR0 hR1]

/-- `Proposition \ref{arc_equality}`: the arc length of the lemniscate from `O` to `D` equals
the arc length from `C` to `P`, where `‖C‖ = ‖B‖²` and `‖D‖² = (1 - ‖B‖⁴) / (1 + ‖B‖⁴)`. -/
theorem arc_equality {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π / 4) (hβ0 : 0 ≤ β) (hβ1 : β ≤ π / 4)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hOC : ‖lemniscatePolarParam β‖ = ‖lemniscatePolarParam α‖ ^ 2)
    (hOD : γ ^ 2 = (1 - ‖lemniscatePolarParam α‖ ^ 4) / (1 + ‖lemniscatePolarParam α‖ ^ 4)) :
    lemniscateArcLengthFromO γ = lemniscateArcLengthFromP β := by
  have h2β : 0 ≤ Real.cos (2 * β) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ ‖lemniscatePolarParam α‖ := norm_nonneg _
  have hB1 : ‖lemniscatePolarParam α‖ ≤ 1 := by
    rw [norm_lemniscatePolarParam hα0 hα1, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Real.cos_le_one _)
  have hC_sq : √(Real.cos (2 * β)) = ‖lemniscatePolarParam α‖ ^ 2 := by
    rwa [norm_lemniscatePolarParam hβ0 hβ1] at hOC
  rw [lemniscateArcLengthFromO_def, setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral hγ0,
    lemniscateArcLengthFromP_eq_radial hβ0 hβ1,
    setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral (a := √(Real.cos (2 * β))) (b := 1)
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Real.cos_le_one _)),
    hC_sq]
  exact arc_equality_integral hB0 hB1 hγ0 hγ1 hOD

/-- Alternative proof of `Theorem \ref{main_result}` deduced directly from
`Theorem \ref{alternate_result}` and `Proposition \ref{arc_equality}`. -/
theorem main_result_from_alternate {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ π / 4)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ π / 4) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hOC : ‖lemniscatePolarParam β‖ = ‖lemniscatePolarParam α‖ ^ 2)
    (hOD : γ ^ 2 = (1 - ‖lemniscatePolarParam α‖ ^ 4) / (1 + ‖lemniscatePolarParam α‖ ^ 4)) :
    lemniscateArcLengthFromP β - 2 * squircleSectorArea α * √2 = 0 := by
  rw [← arc_equality hα0 hα1 hβ0 hβ1 hγ0 hγ1 hOC hOD]
  exact alternate_result hα0 hα1 hγ0 hγ1 hOD

end Papers.arxiv_2411_19864
