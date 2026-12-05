module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3ViscousRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.Compact

/-!
# Section 3 (Part III-D2): Pointwise Initial Trace for Viscous Solutions

This module establishes the pointwise initial trace at any continuity point `x₀ > 0` of `u₀`
(`robinHeatSolution_viscous_initial_trace`) for the viscous Hopf–Cole elastodynamics pair
`(u^ε, σ^ε)` constructed from `robinHeatSolution`, re-exporting `Section3ViscousRegularity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### Pointwise initial trace at continuity points of `u₀` -/

private lemma continuous_halfLineHeatKernel_x (ε t : ℝ) :
    Continuous (fun u : ℝ ↦ halfLineHeatKernel ε u t) := by
  rw [show (fun u : ℝ ↦ halfLineHeatKernel ε u t) = fun u ↦
      (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-u ^ 2 / (4 * ε * t)) from
    funext fun u ↦ halfLineHeatKernel_def ε u t]
  exact continuous_const.mul (Real.continuous_exp.comp
    ((continuous_id.pow 2).neg.div_const (4 * ε * t)))

private lemma abs_exp_sub_one_le (r : ℝ) : |Real.exp r - 1| ≤ |r| * Real.exp |r| := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hr)), abs_of_nonneg hr]
    have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos r).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos r).ne'] at h2; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hr.le)), abs_of_neg hr, neg_sub]
    have h1 : 1 - Real.exp r ≤ -r := by linarith [Real.add_one_le_exp r]
    exact h1.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (neg_nonneg.mpr hr.le)))

private lemma clampedKernelTerm_1_1_le {ε a x r : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hx : 0 < x) (hr : 0 < r) (hr1 : r ≤ 1) (hax : a ≤ x ^ 2 / (4 * ε)) :
    clampedKernelTerm ε 1 1 x r ≤ x * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (6 / a ^ 3) * r := by
  have hsqrt_le : (Real.sqrt (4 * Real.pi * ε * r))⁻¹ ≤
      (Real.sqrt (4 * Real.pi * ε))⁻¹ * r⁻¹ := by
    rw [Real.sqrt_mul (by positivity), mul_inv_rev, mul_comm (Real.sqrt r)⁻¹]
    refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.sqrt_pos.mpr hr) hr).mpr ?_)
      (by positivity)
    exact (Real.sqrt_sq hr.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hexp_le : Real.exp (-x ^ 2 / (4 * ε * r)) ≤ 6 * (r / a) ^ 3 := by
    have ha_le : a / r ≤ x ^ 2 / (4 * ε * r) := by
      calc a / r ≤ (x ^ 2 / (4 * ε)) / r := div_le_div_of_nonneg_right hax hr.le
        _ = x ^ 2 / (4 * ε * r) := by ring
    have hpow := Real.pow_div_factorial_le_exp (x := a / r) (by positivity) 3
    have hrec := (inv_le_inv₀ (Real.exp_pos _) (by positivity :
      0 < (a / r) ^ 3 / ((3 : ℕ).factorial : ℝ))).mpr hpow
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    calc Real.exp (-x ^ 2 / (4 * ε * r))
        ≤ Real.exp (-(a / r)) := by
          rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg ha_le)
      _ = (Real.exp (a / r))⁻¹ := Real.exp_neg _
      _ ≤ ((a / r) ^ 3 / ((3 : ℕ).factorial : ℝ))⁻¹ := hrec
      _ = 6 * (r / a) ^ 3 := by
          rw [hfac, inv_div, div_pow, div_div_eq_mul_div, mul_div_assoc, ← div_pow]
  simp only [clampedKernelTerm_def, hr, ↓reduceIte, pow_one, halfLineHeatKernel_def]
  have hprod := mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by positivity)
  refine (mul_le_mul_of_nonneg_left hprod (mul_nonneg (inv_nonneg.mpr hr.le) hx.le)).trans_eq ?_
  rw [div_pow, show r⁻¹ * x * ((Real.sqrt (4 * Real.pi * ε))⁻¹ * r⁻¹ * (6 * (r ^ 3 / a ^ 3))) =
    x * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (6 / a ^ 3) * (r⁻¹ * r⁻¹ * r ^ 3) by ring,
    show r⁻¹ * r⁻¹ * r ^ 3 = r by field_simp [hr.ne']]

private lemma continuous_clampedKernelTerm_1_1 {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Continuous (fun r : ℝ ↦ clampedKernelTerm ε 1 1 x r) := by
  rw [continuous_iff_continuousAt]; intro r₀
  rcases lt_trichotomy r₀ 0 with hr_neg | rfl | hr_pos
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (by filter_upwards [Iio_mem_nhds hr_neg] with r hr
          simp [clampedKernelTerm_def, not_lt.mpr hr.le])
  · let a : ℝ := x ^ 2 / (4 * ε)
    have ha : 0 < a := by positivity
    let C : ℝ := x * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (6 / a ^ 3)
    have hC : 0 ≤ C := by positivity
    have hbd : ∀ᶠ r in 𝓝 (0 : ℝ), ‖clampedKernelTerm ε 1 1 x r‖ ≤ C * |r| := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with r hr
      rcases le_or_gt r 0 with hr0 | hr_pos
      · simp [clampedKernelTerm_def, not_lt.mpr hr0, mul_nonneg hC (abs_nonneg _)]
      · have hk_nn : 0 ≤ clampedKernelTerm ε 1 1 x r := by
          simp only [clampedKernelTerm_def, hr_pos, ↓reduceIte, pow_one]
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hr_pos.le) hx.le)
            (halfLineHeatKernel_nonneg hε.le hr_pos.le x)
        have hr1 : r ≤ 1 := (le_abs_self r).trans (mem_ball_zero_iff.mp hr).le
        rw [Real.norm_of_nonneg hk_nn, abs_of_pos hr_pos]
        exact clampedKernelTerm_1_1_le hε ha hx hr_pos hr1 le_rfl
    have h0 : clampedKernelTerm ε 1 1 x 0 = 0 := by simp [clampedKernelTerm_def]
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm' hbd
      (by simpa only [mul_zero, abs_zero] using
        ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto).const_mul C)
  · have hc : ContinuousAt (fun r : ℝ ↦ r⁻¹ ^ 1 * x ^ 1 * halfLineHeatKernel ε x r) r₀ := by
      simp only [halfLineHeatKernel_def, pow_one]
      exact ((continuousAt_id.inv₀ hr_pos.ne').mul continuousAt_const).mul
        (((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_id)).inv₀
          (Real.sqrt_pos.mpr (mul_pos (by positivity) hr_pos)).ne').mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
            (continuousAt_const.mul continuousAt_id) (mul_pos (by positivity) hr_pos).ne')))
    refine hc.congr ?_
    filter_upwards [Ioi_mem_nhds hr_pos] with r hr
    simp only [clampedKernelTerm_def, mem_Ioi.mp hr, ↓reduceIte, pow_one]

private lemma boundaryLayerPotential_deriv_x_joint_zero {ε x₀ : ℝ} (hε : 0 < ε) (hx₀ : 0 < x₀)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ 2 * ε * deriv (fun z ↦ boundaryLayerPotential ε h z p.2) p.1)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hh.norm.mono Icc_subset_Ici_self)
  let M_h : ℝ := ‖h s₀‖
  let a : ℝ := (x₀ / 2) ^ 2 / (4 * ε)
  have ha : 0 < a := by positivity
  let C_B : ℝ := (3 * x₀ / 2) * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (6 / a ^ 3) * M_h
  have hCB : 0 ≤ C_B := by positivity
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ C_B * p.2) (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ C_B * p.2) (x₀, (0 : ℝ)) :=
      continuousAt_const.mul continuousAt_snd
    simpa only [mul_zero] using h1.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hmem : (Ioo (x₀ / 2) (3 * x₀ / 2)) ×ˢ Iio (1 : ℝ) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    (isOpen_Ioo.prod isOpen_Iio).mem_nhds ⟨⟨by linarith, by linarith⟩, zero_lt_one⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with p hp hbox
  rcases p with ⟨x, t⟩
  obtain ⟨hx, ht⟩ := mem_quarterPlane_iff.mp hp
  obtain ⟨hx_box, ht1⟩ := hbox
  dsimp only at hx_box ht1
  have hdx := (boundaryLayerPotential_smooth_and_heat hε hh).2 x hx t ht
  have h_eq : 2 * ε * deriv (fun z ↦ boundaryLayerPotential ε h z t) x =
      -layerKernelMoment ε h 1 1 x t := by
    rw [hdx.2.1.deriv]; field_simp [hε.ne']
  rw [Real.norm_eq_abs, h_eq, abs_neg, layerKernelMoment_def]
  have h_pt : ∀ s ∈ Icc (0 : ℝ) t, |clampedKernelTerm ε 1 1 x (t - s) * h s| ≤ C_B := fun s hs ↦ by
    rcases le_or_gt (t - s) 0 with hr0 | hr_pos
    · simp [clampedKernelTerm_def, not_lt.mpr hr0, hCB]
    · have hr1 : t - s ≤ 1 := by linarith [hs.1, mem_Iio.mp ht1]
      have hax : a ≤ x ^ 2 / (4 * ε) := div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith) hx_box.1.le) (by positivity)
      have hk_nn : 0 ≤ clampedKernelTerm ε 1 1 x (t - s) := by
        simp only [clampedKernelTerm_def, hr_pos, ↓reduceIte, pow_one]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hr_pos.le) hx.le)
          (halfLineHeatKernel_nonneg hε.le hr_pos.le x)
      have hk_le : clampedKernelTerm ε 1 1 x (t - s) ≤
          (3 * x₀ / 2) * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (6 / a ^ 3) := by
        calc clampedKernelTerm ε 1 1 x (t - s)
            ≤ x * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (6 / a ^ 3) * (t - s) :=
              clampedKernelTerm_1_1_le hε ha hx hr_pos hr1 hax
          _ ≤ (3 * x₀ / 2) * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (6 / a ^ 3) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hx_box.2.le (by positivity)) (by positivity))
                hr1 hr_pos.le (by positivity)
          _ = _ := mul_one _
      rw [abs_mul, abs_of_nonneg hk_nn]
      exact mul_le_mul hk_le (hs₀ ⟨hs.1, hs.2.trans (mem_Iio.mp ht1).le⟩) (abs_nonneg _)
        (by positivity)
  have hint_c : ContinuousOn (fun s : ℝ ↦ clampedKernelTerm ε 1 1 x (t - s)) (Icc 0 t) :=
    (continuous_clampedKernelTerm_1_1 hε hx).comp (continuous_const.sub continuous_id)
      |>.continuousOn
  have hint : IntervalIntegrable (fun s ↦ clampedKernelTerm ε 1 1 x (t - s) * h s) volume 0 t :=
    ((hint_c.mul (hh.mono Icc_subset_Ici_self)).mono (by rw [uIcc_of_le ht.le])).intervalIntegrable
  calc |∫ s in (0 : ℝ)..t, clampedKernelTerm ε 1 1 x (t - s) * h s|
      = ‖∫ s in (0 : ℝ)..t, clampedKernelTerm ε 1 1 x (t - s) * h s‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..t, ‖clampedKernelTerm ε 1 1 x (t - s) * h s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ _ in (0 : ℝ)..t, C_B :=
        intervalIntegral.integral_mono_on ht.le hint.norm intervalIntegrable_const
          (fun s hs ↦ by rw [Real.norm_eq_abs]; exact h_pt s hs)
    _ = C_B * t := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

private lemma integrable_halfLineHeatKernel_mul_exp {ε t L : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hL : 0 ≤ L) (m : ℕ) :
    Integrable (fun u : ℝ ↦ (1 + |u|) ^ m * halfLineHeatKernel ε u t * Real.exp (L * |u|)) := by
  have hint := (integrable_pow_abs_mul_exp_neg (by positivity : 0 < (4 * ε * t)⁻¹) hL m).const_mul
    (Real.sqrt (4 * Real.pi * ε * t))⁻¹
  refine hint.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [halfLineHeatKernel_def]
  calc (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
        ((1 + |u|) ^ m * Real.exp (-(4 * ε * t)⁻¹ * u ^ 2 + L * |u|))
      = (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
          ((1 + |u|) ^ m * (Real.exp (-u ^ 2 / (4 * ε * t)) * Real.exp (L * |u|))) := by
        rw [← Real.exp_add, show -u ^ 2 / (4 * ε * t) + L * |u| =
          -(4 * ε * t)⁻¹ * u ^ 2 + L * |u| by ring]
    _ = _ := by ring

private lemma linear_drift_gaussian_moment_zero {ε t α : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    Integrable (fun u : ℝ ↦ (u / t - α) * halfLineHeatKernel ε u t * Real.exp (α * u / (2 * ε))) ∧
    ∫ u : ℝ, (u / t - α) * halfLineHeatKernel ε u t * Real.exp (α * u / (2 * ε)) = 0 := by
  let f : ℝ → ℝ := fun u ↦ (u / t - α) * halfLineHeatKernel ε u t * Real.exp (α * u / (2 * ε))
  have hint : Integrable f := by
    have hcont : Continuous f :=
      (((continuous_id.div_const t).sub continuous_const).mul
        (continuous_halfLineHeatKernel_x ε t)).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const (2 * ε)))
    have hdom := (integrable_halfLineHeatKernel_mul_exp hε ht (div_nonneg (abs_nonneg α)
      (by positivity) : 0 ≤ |α| / (2 * ε)) 1).const_mul (t⁻¹ + |α|)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have h1 : |u / t - α| ≤ (t⁻¹ + |α|) * (1 + |u|) := by
      have htri : |u / t - α| ≤ t⁻¹ * |u| + |α| :=
        (abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos ht, div_eq_inv_mul])
      nlinarith [abs_nonneg u, inv_nonneg.mpr ht.le, abs_nonneg α]
    have h2 : Real.exp (α * u / (2 * ε)) ≤ Real.exp ((|α| / (2 * ε)) * |u|) := by
      refine Real.exp_le_exp.mpr ?_
      calc α * u / (2 * ε) ≤ |α * u| / (2 * ε) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ = (|α| / (2 * ε)) * |u| := by rw [abs_mul]; ring
    have hk_nn := halfLineHeatKernel_nonneg hε.le ht.le u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk_nn, abs_of_pos (Real.exp_pos _)]
    calc |u / t - α| * halfLineHeatKernel ε u t * Real.exp (α * u / (2 * ε))
        ≤ ((t⁻¹ + |α|) * (1 + |u|)) * (halfLineHeatKernel ε u t * Real.exp (α * u / (2 * ε))) := by
          rw [mul_assoc (|u / t - α|)]
          exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hk_nn (Real.exp_pos _).le)
      _ ≤ ((t⁻¹ + |α|) * (1 + |u|)) *
            (halfLineHeatKernel ε u t * Real.exp ((|α| / (2 * ε)) * |u|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hk_nn) (by positivity)
      _ = (t⁻¹ + |α|) * ((1 + |u|) ^ 1 * halfLineHeatKernel ε u t *
            Real.exp ((|α| / (2 * ε)) * |u|)) := by rw [pow_one]; ring
  refine ⟨hint, ?_⟩
  have hshift := (integral_add_left_eq_self (μ := volume) f (α * t)).symm
  have hid : (fun z : ℝ ↦ f (α * t + z)) =
      fun z ↦ Real.exp (α ^ 2 * t / (4 * ε)) * ((z / t) * halfLineHeatKernel ε z t) := by
    ext z
    dsimp only [f]; rw [halfLineHeatKernel_def, halfLineHeatKernel_def]
    have hlin : (α * t + z) / t - α = z / t := by field_simp [ht.ne']; ring
    have hexp : -(α * t + z) ^ 2 / (4 * ε * t) + α * (α * t + z) / (2 * ε) =
        α ^ 2 * t / (4 * ε) + -z ^ 2 / (4 * ε * t) := by field_simp [hε.ne', ht.ne']; ring
    rw [hlin]
    calc z / t * ((Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
            Real.exp (-(α * t + z) ^ 2 / (4 * ε * t))) *
          Real.exp (α * (α * t + z) / (2 * ε))
        = z / t * (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
            (Real.exp (-(α * t + z) ^ 2 / (4 * ε * t)) *
              Real.exp (α * (α * t + z) / (2 * ε))) := by ring
      _ = z / t * (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
            (Real.exp (α ^ 2 * t / (4 * ε)) * Real.exp (-z ^ 2 / (4 * ε * t))) := by
          rw [← Real.exp_add, hexp, Real.exp_add]
      _ = _ := by ring
  have hodd : (∫ z : ℝ, (z / t) * halfLineHeatKernel ε z t) = 0 := by
    have hneg : (∫ z : ℝ, (z / t) * halfLineHeatKernel ε z t) =
        -(∫ z : ℝ, (z / t) * halfLineHeatKernel ε z t) := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]; congr 1; ext z; rw [halfLineHeatKernel_neg_x]; ring
    linarith
  change (∫ u : ℝ, f u) = 0
  rw [hshift, hid, integral_const_mul, hodd, mul_zero]

private lemma gaussian_abs_and_sq_moments {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ t > 0,
      Integrable (fun u : ℝ ↦ |u| * halfLineHeatKernel ε u t) ∧
      Integrable (fun u : ℝ ↦ (u ^ 2 / t) * halfLineHeatKernel ε u t) ∧
      (∫ u : ℝ, |u| * halfLineHeatKernel ε u t) = Real.sqrt t * K₁ ∧
      (∫ u : ℝ, (u ^ 2 / t) * halfLineHeatKernel ε u t) = K₂ := by
  let I₁ := ∫ z : ℝ, |z| * Real.exp (-z ^ 2)
  let I₂ := ∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun z ↦ mul_nonneg (abs_nonneg z) (Real.exp_pos _).le
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg z) (Real.exp_pos _).le
  let K₁ := Real.sqrt (4 * ε) * (Real.sqrt Real.pi)⁻¹ * I₁
  let K₂ := 4 * ε * (Real.sqrt Real.pi)⁻¹ * I₂
  refine ⟨K₁, K₂, by positivity, by positivity, fun t ht ↦ ?_⟩
  have h_int1 : Integrable (fun u : ℝ ↦ |u| * halfLineHeatKernel ε u t) := by
    have hcont : Continuous (fun u : ℝ ↦ |u| * halfLineHeatKernel ε u t) :=
      continuous_abs.mul (continuous_halfLineHeatKernel_x ε t)
    refine (integrable_halfLineHeatKernel_mul_exp hε ht le_rfl 1).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg u) (halfLineHeatKernel_nonneg hε.le ht.le u)),
      zero_mul, Real.exp_zero, mul_one, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (halfLineHeatKernel_nonneg hε.le ht.le u)
  have h_int2 : Integrable (fun u : ℝ ↦ (u ^ 2 / t) * halfLineHeatKernel ε u t) := by
    have hcont : Continuous (fun u : ℝ ↦ (u ^ 2 / t) * halfLineHeatKernel ε u t) :=
      ((continuous_id.pow 2).div_const t).mul (continuous_halfLineHeatKernel_x ε t)
    refine ((integrable_halfLineHeatKernel_mul_exp hε ht le_rfl 2).const_mul t⁻¹).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg u) ht.le)
      (halfLineHeatKernel_nonneg hε.le ht.le u)), zero_mul, Real.exp_zero, mul_one, div_eq_inv_mul]
    have hsq : u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    rw [mul_assoc t⁻¹]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq
      (halfLineHeatKernel_nonneg hε.le ht.le u)) (inv_nonneg.mpr ht.le)
  let σ : ℝ := Real.sqrt (4 * ε * t)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 4 * ε * t := Real.sq_sqrt (by positivity)
  have hσ_eq : Real.sqrt (4 * Real.pi * ε * t) = Real.sqrt Real.pi * σ := by
    dsimp only [σ]; rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  have h_ker_sc : ∀ z : ℝ, σ * halfLineHeatKernel ε (σ * z) t =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) := fun z ↦ by
    rw [halfLineHeatKernel_def, hσ_eq, mul_inv_rev, mul_pow, hσ_sq,
      show -((4 * ε * t) * z ^ 2) / (4 * ε * t) = -z ^ 2 by field_simp [hε.ne', ht.ne']]
    field_simp [hσ_pos.ne']
  have hsqt : σ = Real.sqrt t * Real.sqrt (4 * ε) := by
    dsimp only [σ]; rw [mul_comm (4 * ε) t, Real.sqrt_mul ht.le]
  refine ⟨h_int1, h_int2, ?_, ?_⟩
  · have hsc := Measure.integral_comp_mul_left (fun u : ℝ ↦ |u| * halfLineHeatKernel ε u t) σ
    rw [abs_of_pos (inv_pos.mpr hσ_pos), smul_eq_mul] at hsc
    have h1 : (∫ u : ℝ, |u| * halfLineHeatKernel ε u t) =
        σ * ∫ z : ℝ, |σ * z| * halfLineHeatKernel ε (σ * z) t := by
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    have h2 : (fun z : ℝ ↦ |σ * z| * halfLineHeatKernel ε (σ * z) t) =
        fun z ↦ (Real.sqrt Real.pi)⁻¹ * (|z| * Real.exp (-z ^ 2)) := by
      ext z; rw [abs_mul, abs_of_pos hσ_pos,
        show σ * |z| * halfLineHeatKernel ε (σ * z) t =
          |z| * (σ * halfLineHeatKernel ε (σ * z) t) by ring, h_ker_sc z]; ring
    rw [h1, h2, integral_const_mul, hsqt]; dsimp only [K₁, I₁]; ring
  · have hsc := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (u ^ 2 / t) * halfLineHeatKernel ε u t) σ
    rw [abs_of_pos (inv_pos.mpr hσ_pos), smul_eq_mul] at hsc
    have h1 : (∫ u : ℝ, (u ^ 2 / t) * halfLineHeatKernel ε u t) =
        ∫ z : ℝ, σ * (((σ * z) ^ 2 / t) * halfLineHeatKernel ε (σ * z) t) := by
      rw [integral_const_mul, hsc, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    have h2 : (fun z : ℝ ↦ σ * (((σ * z) ^ 2 / t) * halfLineHeatKernel ε (σ * z) t)) =
        fun z ↦ (4 * ε * (Real.sqrt Real.pi)⁻¹) * (z ^ 2 * Real.exp (-z ^ 2)) := by
      ext z
      rw [mul_pow, hσ_sq, show 4 * ε * t * z ^ 2 / t = 4 * ε * z ^ 2 by field_simp [ht.ne'],
        show σ * (4 * ε * z ^ 2 * halfLineHeatKernel ε (σ * z) t) =
          4 * ε * z ^ 2 * (σ * halfLineHeatKernel ε (σ * z) t) by ring, h_ker_sc z]
      ring
    rw [h1, h2, integral_const_mul]

private lemma integrable_drift_initialHeatExtension {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (α : ℝ) :
    let φ := initialHeatExtension k j u₀ ε
    Integrable (fun u : ℝ ↦ halfLineHeatKernel ε u t * (φ (x - u) / φ x)) ∧
    Integrable (fun u : ℝ ↦ (u / t) * halfLineHeatKernel ε u t * (φ (x - u) / φ x)) ∧
    Integrable (fun u : ℝ ↦ (u / t - α) * halfLineHeatKernel ε u t * (φ (x - u) / φ x)) := by
  intro φ
  let L₀ : ℝ := (M₀ + |k|) / (2 * ε)
  have hL₀ : 0 ≤ L₀ := div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
  have hφ_pos : 0 < φ x := initialHeatExtension_pos k j u₀ ε x
  have hφ_cont : Continuous (fun u : ℝ ↦ φ (x - u) / φ x) :=
    ((continuous_initialHeatExtension hu₀ ε).comp (continuous_const.sub continuous_id)).div_const _
  have hrat : ∀ u : ℝ, φ (x - u) / φ x ≤ Real.exp (L₀ * |u|) := fun u ↦ by
    have h1 := (div_le_iff₀ hφ_pos).mpr (initialHeatExtension_ratio_le hu₀ hε (x - u) x)
    rwa [show x - u - x = -u by ring, abs_neg] at h1
  have h_int_ker : Integrable (fun u : ℝ ↦ halfLineHeatKernel ε u t * (φ (x - u) / φ x)) := by
    refine (integrable_halfLineHeatKernel_mul_exp hε ht hL₀ 0).mono'
      ((continuous_halfLineHeatKernel_x ε t).mul hφ_cont).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (halfLineHeatKernel_nonneg hε.le ht.le u)
      (div_nonneg (initialHeatExtension_pos _ _ _ _ _).le hφ_pos.le)), pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (hrat u) (halfLineHeatKernel_nonneg hε.le ht.le u)
  have h_int_u : Integrable (fun u : ℝ ↦ (u / t) * halfLineHeatKernel ε u t * (φ (x -
    u) / φ x)) := by
    have hcont : Continuous (fun u : ℝ ↦ (u / t) * halfLineHeatKernel ε u t * (φ (x - u) / φ x)) :=
      ((continuous_id.div_const t).mul (continuous_halfLineHeatKernel_x ε t)).mul hφ_cont
    refine ((integrable_halfLineHeatKernel_mul_exp hε ht hL₀ 1).const_mul t⁻¹).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have h1u : |u| ≤ (1 + |u|) ^ 1 := by rw [pow_one]; linarith [abs_nonneg u]
    have hk_nn := halfLineHeatKernel_nonneg hε.le ht.le u
    have hφ_u_nn : 0 ≤ φ (x - u) / φ x :=
      div_nonneg (initialHeatExtension_pos _ _ _ _ _).le hφ_pos.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos ht, abs_of_nonneg hk_nn,
      abs_of_nonneg hφ_u_nn, div_eq_inv_mul]
    calc t⁻¹ * |u| * halfLineHeatKernel ε u t * (φ (x - u) / φ x)
        ≤ t⁻¹ * (1 + |u|) ^ 1 * halfLineHeatKernel ε u t * Real.exp (L₀ * |u|) := by
          gcongr; exact hrat u
      _ = t⁻¹ * ((1 + |u|) ^ 1 * halfLineHeatKernel ε u t * Real.exp (L₀ * |u|)) := by ring
  exact ⟨h_int_ker, h_int_u, (h_int_u.sub (h_int_ker.const_mul α)).congr
    (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)⟩

private lemma initialNeumannHeatSol_drift_residual {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (α : ℝ) :
    let φ := initialHeatExtension k j u₀ ε
    let w₀ := initialNeumannHeatSol k j u₀ ε
    (-2 * ε * deriv (fun z ↦ w₀ z t) x - α * w₀ x t) / φ x =
      ∫ u : ℝ, (u / t - α) * halfLineHeatKernel ε u t * (φ (x - u) / φ x -
        Real.exp (α * u / (2 * ε))) := by
  intro φ w₀
  obtain ⟨h_int_ker, h_int_u, h_int_diff⟩ :=
    integrable_drift_initialHeatExtension hu₀ hε x ht α
  have hw_eq : w₀ x t / φ x = ∫ u : ℝ, halfLineHeatKernel ε u t * (φ (x - u) / φ x) := by
    dsimp only [w₀]; rw [initialNeumannHeatSol_of_pos ht, ← integral_div]
    rw [← integral_sub_left_eq_self (fun u ↦ halfLineHeatKernel ε u t * (φ (x - u) / φ x)) volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel]; ring)
  have hdx_eq : (-2 * ε * deriv (fun z ↦ w₀ z t) x) / φ x =
      ∫ u : ℝ, (u / t) * halfLineHeatKernel ε u t * (φ (x - u) / φ x) := by
    have hdx := (initialNeumannHeatSol_smooth_heat_and_neumann (k := k) (j := j) hu₀ hε).2.1 x t ht
    rw [hdx.2.1.deriv, gaussConvMoment_def]
    have h1 : -2 * ε * (-(1 / (2 * ε)) * ∫ y : ℝ, gaussConvIntegrand φ ε 1 1 (x, t) y) =
        ∫ y : ℝ, ((x - y) / t) * halfLineHeatKernel ε (x - y) t * φ y := by
      have hfac : -2 * ε * (-(1 / (2 * ε))) = 1 := by field_simp [hε.ne']
      rw [← mul_assoc, hfac, one_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [gaussConvIntegrand_def, pow_one, div_eq_mul_inv]; ring)
    rw [h1, ← integral_div,
      ← integral_sub_left_eq_self (fun u ↦ (u / t) * halfLineHeatKernel ε u t * (φ (x - u) / φ x))
        volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel]; ring)
  have h_lhs : (-2 * ε * deriv (fun z ↦ w₀ z t) x - α * w₀ x t) / φ x =
      ∫ u : ℝ, (u / t - α) * halfLineHeatKernel ε u t * (φ (x - u) / φ x) := by
    rw [sub_div, hdx_eq, mul_div_assoc, hw_eq, ← integral_const_mul, ← integral_sub h_int_u
      (h_int_ker.const_mul α)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)
  have hlin := linear_drift_gaussian_moment_zero (α := α) hε ht
  rw [h_lhs, ← sub_zero (∫ u : ℝ, (u / t - α) * halfLineHeatKernel ε u t * (φ (x - u) / φ x)),
    ← hlin.2, ← integral_sub h_int_diff hlin.1]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma local_drift_ratio_bound {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε x x₀ u δ δ₁ η₁ α : ℝ} (hε : 0 < ε)
    (hx₀ : 0 < x₀) (hδ_δ₁ : δ ≤ δ₁) (hδ_x₀ : δ ≤ x₀ / 2) (hδ_le1 : δ ≤ 1)
    (_hη₁ : 0 ≤ η₁) (hη₁_le1 : η₁ ≤ 1) (hx_box : |x - x₀| < δ / 2) (hu : |u| ≤ δ / 2)
    (hα_eq : α = u₀ x₀ + (-1 : ℝ) ^ j * k)
    (h_cont_bd : ∀ z : ℝ, |z - x₀| < δ₁ → |u₀ z - u₀ x₀| ≤ η₁) :
    |initialHeatExtension k j u₀ ε (x - u) / initialHeatExtension k j u₀ ε x -
        Real.exp (α * u / (2 * ε))| ≤
      (Real.exp ((|α| + 1) / (4 * ε)) / (2 * ε)) * η₁ * |u| := by
  let φ := initialHeatExtension k j u₀ ε
  have hx_pos : 0 < x := by linarith [(abs_lt.mp hx_box).1, hδ_x₀, hx₀]
  have hxu_pos : 0 < x - u := by linarith [(abs_lt.mp hx_box).1, (abs_le.mp hu).2, hδ_x₀, hx₀]
  have h_u0_bd : ∀ z ∈ uIcc x (x - u), |u₀ z - u₀ x₀| ≤ η₁ := fun z hz ↦ by
    have hz_x : |z - x| ≤ |u| := by
      rcases Set.mem_uIcc.mp hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
      · exact abs_le.mpr ⟨by linarith [abs_nonneg u], by linarith [neg_le_abs u]⟩
      · exact abs_le.mpr ⟨by linarith [le_abs_self u], by linarith [abs_nonneg u]⟩
    refine h_cont_bd z (calc |z - x₀| ≤ |z - x| + |x - x₀| := abs_sub_le z x x₀
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hz_x.trans hu) hx_box
      _ ≤ δ₁ := by linarith)
  have hint_u0 : IntervalIntegrable u₀ volume x (x - u) := by
    rcases le_total x (x - u) with hle | hle
    · exact hu₀.2.1 x (x - u) hx_pos.le hle
    · exact (hu₀.2.1 (x - u) x hxu_pos.le hle).symm
  have hint_diff_eq : (initialPotential k j u₀ (x - u) - initialPotential k j u₀ x) - α * (-u) =
      ∫ z in x..(x - u), (u₀ z - u₀ x₀) := by
    have hsub_u0 : (∫ z in (0 : ℝ)..(x - u), u₀ z) - (∫ z in (0 : ℝ)..x, u₀ z) =
        ∫ z in x..(x - u), u₀ z := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hu₀.2.1 0 x le_rfl hx_pos.le)
        hint_u0]
      ring
    rw [initialPotential_def, initialPotential_def, hα_eq,
      intervalIntegral.integral_sub hint_u0 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← hsub_u0]
    ring
  have h_rem_abs :
      |(initialPotential k j u₀ (x - u) - initialPotential k j u₀ x) - α * (-u)| ≤ η₁ * |u| := by
    rw [hint_diff_eq]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x - u)
      (C := η₁) (f := fun z ↦ u₀ z - u₀ x₀) fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact h_u0_bd z ⟨hz.1.le, hz.2⟩
    simpa only [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg] using h1
  let r : ℝ := -((initialPotential k j u₀ (x - u) - initialPotential k j u₀ x) -
    α * (-u)) / (2 * ε)
  have hr_abs : |r| ≤ (η₁ / (2 * ε)) * |u| := by
    dsimp only [r]; rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * ε),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h_rem_abs (by positivity)
  have hphi_eq : φ (x - u) / φ x = Real.exp (α * u / (2 * ε)) * Real.exp r := by
    dsimp only [φ]; rw [initialHeatExtension_def, initialHeatExtension_def,
      abs_of_pos hxu_pos, abs_of_pos hx_pos, ← Real.exp_sub, ← Real.exp_add]
    congr 1; dsimp only [r]; field_simp [hε.ne']; ring
  have hr_bd : |r| ≤ 1 / (4 * ε) := hr_abs.trans (calc
    (η₁ / (2 * ε)) * |u| ≤ (1 / (2 * ε)) * (1 / 2) :=
      mul_le_mul (div_le_div_of_nonneg_right hη₁_le1 (by positivity)) (by linarith)
        (abs_nonneg _) (by positivity)
    _ = 1 / (4 * ε) := by ring)
  have hau_bd : α * u / (2 * ε) ≤ |α| / (4 * ε) := calc
    α * u / (2 * ε) ≤ |α * u| / (2 * ε) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    _ = |α| * |u| / (2 * ε) := by rw [abs_mul]
    _ ≤ |α| * (1 / 2) / (2 * ε) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α))
        (by positivity)
    _ = |α| / (4 * ε) := by ring
  change |φ (x - u) / φ x - Real.exp (α * u / (2 * ε))| ≤
    (Real.exp ((|α| + 1) / (4 * ε)) / (2 * ε)) * η₁ * |u|
  rw [hphi_eq, show Real.exp (α * u / (2 * ε)) * Real.exp r - Real.exp (α * u / (2 * ε)) =
      Real.exp (α * u / (2 * ε)) * (Real.exp r - 1) by ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (α * u / (2 * ε)) * |Real.exp r - 1|
      ≤ Real.exp (|α| / (4 * ε)) * (|r| * Real.exp |r|) :=
        mul_le_mul (Real.exp_le_exp.mpr hau_bd) (abs_exp_sub_one_le r)
          (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (|α| / (4 * ε)) * (((η₁ / (2 * ε)) * |u|) * Real.exp (1 / (4 * ε))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hr_abs (Real.exp_le_exp.mpr hr_bd) (Real.exp_pos _).le (by positivity))
          (Real.exp_pos _).le
    _ = (Real.exp (|α| / (4 * ε)) * Real.exp (1 / (4 * ε))) / (2 * ε) * η₁ * |u| := by ring
    _ = (Real.exp ((|α| + 1) / (4 * ε)) / (2 * ε)) * η₁ * |u| := by
        rw [← Real.exp_add, show |α| / (4 * ε) + 1 / (4 * ε) = (|α| + 1) / (4 * ε) by ring]

private lemma tail_drift_integrand_bound {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε x u t δ α L c_δ : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ) (hL0 : (M₀ + |k|) / (2 * ε) ≤ L)
    (hLα : |α| / (2 * ε) ≤ L) (hcδ : c_δ = δ ^ 2 / (32 * ε)) (hu_gt : δ / 2 < |u|) :
    |(u / t - α) * halfLineHeatKernel ε u t *
        (initialHeatExtension k j u₀ ε (x - u) / initialHeatExtension k j u₀ ε x -
          Real.exp (α * u / (2 * ε)))| ≤
      (2 * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (1 + |α|) * (2 / c_δ ^ 2) * Real.sqrt t) *
        ((1 + |u|) ^ 1 * Real.exp (-(8 * ε)⁻¹ * u ^ 2 + L * |u|)) := by
  let φ := initialHeatExtension k j u₀ ε
  have hc_δ_pos : 0 < c_δ := by rw [hcδ]; positivity
  have hrat_le : φ (x - u) / φ x ≤ Real.exp (L * |u|) := by
    have h1 := (div_le_iff₀ (initialHeatExtension_pos k j u₀ ε x)).mpr
      (initialHeatExtension_ratio_le hu₀ hε (x - u) x)
    rw [show x - u - x = -u by ring, abs_neg] at h1
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL0 (abs_nonneg u)))
  have hexp_le : Real.exp (α * u / (2 * ε)) ≤ Real.exp (L * |u|) := Real.exp_le_exp.mpr (calc
    α * u / (2 * ε) ≤ |α * u| / (2 * ε) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    _ = (|α| / (2 * ε)) * |u| := by rw [abs_mul]; ring
    _ ≤ L * |u| := mul_le_mul_of_nonneg_right hLα (abs_nonneg u))
  have hdiff_le : |φ (x - u) / φ x - Real.exp (α * u / (2 * ε))| ≤ 2 * Real.exp (L * |u|) := calc
    |φ (x - u) / φ x - Real.exp (α * u / (2 * ε))|
        ≤ |φ (x - u) / φ x| + |Real.exp (α * u / (2 * ε))| := abs_sub _ _
    _ = φ (x - u) / φ x + Real.exp (α * u / (2 * ε)) := by
        rw [abs_of_pos (div_pos (initialHeatExtension_pos _ _ _ _ _)
          (initialHeatExtension_pos _ _ _ _ _)), abs_of_pos (Real.exp_pos _)]
    _ ≤ 2 * Real.exp (L * |u|) := by linarith
  have hker_split : halfLineHeatKernel ε u t =
      (Real.sqrt t)⁻¹ * (Real.sqrt (4 * Real.pi * ε))⁻¹ *
        Real.exp (-u ^ 2 / (8 * ε * t)) * Real.exp (-u ^ 2 / (8 * ε * t)) := by
    rw [halfLineHeatKernel_def, show 4 * Real.pi * ε * t = t * (4 * Real.pi * ε) by ring,
      Real.sqrt_mul ht.le, mul_inv_rev,
      show -u ^ 2 / (4 * ε * t) = -u ^ 2 / (8 * ε * t) + -u ^ 2 / (8 * ε * t) by ring,
      Real.exp_add]
    ring
  have hcd_le : Real.exp (-u ^ 2 / (8 * ε * t)) ≤ 2 * (t / c_δ) ^ 2 := by
    have hu2 : (δ / 2) ^ 2 ≤ u ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hu_gt.le 2).trans_eq (sq_abs u)
    have h1 : -u ^ 2 / (8 * ε * t) ≤ -(c_δ / t) := by
      rw [hcδ, div_div, neg_div, neg_le_neg_iff,
        show δ ^ 2 / (32 * ε * t) = (δ / 2) ^ 2 / (8 * ε * t) by ring]
      exact div_le_div_of_nonneg_right hu2 (by positivity)
    have hpow := Real.pow_div_factorial_le_exp (x := c_δ / t) (by positivity) 2
    have hrec := (inv_le_inv₀ (Real.exp_pos _) (by positivity :
      0 < (c_δ / t) ^ 2 / ((2 : ℕ).factorial : ℝ))).mpr hpow
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    calc Real.exp (-u ^ 2 / (8 * ε * t)) ≤ (Real.exp (c_δ / t))⁻¹ :=
          (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_neg _)
      _ ≤ ((c_δ / t) ^ 2 / ((2 : ℕ).factorial : ℝ))⁻¹ := hrec
      _ = 2 * (t / c_δ) ^ 2 := by
          rw [hfac, inv_div, div_pow, div_div_eq_mul_div, mul_div_assoc, ← div_pow]
  have he_u_le : Real.exp (-u ^ 2 / (8 * ε * t)) ≤ Real.exp (-(8 * ε)⁻¹ * u ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -(8 * ε)⁻¹ * u ^ 2 = -u ^ 2 / (8 * ε * 1) by ring, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by nlinarith)
  have hut_le : |u / t - α| ≤ t⁻¹ * (1 + |α|) * (1 + |u|) := by
    have htri : |u / t - α| ≤ t⁻¹ * |u| + |α| :=
      (abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos ht, div_eq_inv_mul])
    have hα_le : |α| ≤ t⁻¹ * |α| :=
      le_mul_of_one_le_left (abs_nonneg α) (((one_le_div ht).mpr ht1).trans_eq (one_div t))
    calc |u / t - α| ≤ t⁻¹ * (|u| + |α|) := by linarith
      _ ≤ t⁻¹ * ((1 + |α|) * (1 + |u|)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg u, abs_nonneg α])
            (inv_nonneg.mpr ht.le)
      _ = t⁻¹ * (1 + |α|) * (1 + |u|) := by ring
  have hsqrt_t : (Real.sqrt t)⁻¹ * t⁻¹ * (2 * (t / c_δ) ^ 2) = (2 / c_δ ^ 2) * Real.sqrt t := by
    have h1 : (Real.sqrt t)⁻¹ * t = Real.sqrt t := by
      calc (Real.sqrt t)⁻¹ * t
          = (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht.le]
        _ = Real.sqrt t := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_mul]
    rw [div_pow, show (Real.sqrt t)⁻¹ * t⁻¹ * (2 * (t ^ 2 / c_δ ^ 2)) =
      (2 / c_δ ^ 2) * (((Real.sqrt t)⁻¹ * t) * (t⁻¹ * t)) by ring, h1,
      inv_mul_cancel₀ ht.ne', mul_one]
  have hker_le : halfLineHeatKernel ε u t ≤
      (Real.sqrt t)⁻¹ * (Real.sqrt (4 * Real.pi * ε))⁻¹ *
        (2 * (t / c_δ) ^ 2) * Real.exp (-(8 * ε)⁻¹ * u ^ 2) := by
    rw [hker_split]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcd_le (by positivity))
      he_u_le (Real.exp_pos _).le (by positivity)
  have hprod := mul_le_mul
    (mul_le_mul hut_le hker_le (halfLineHeatKernel_nonneg hε.le ht.le u) (by positivity))
    hdiff_le (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg (halfLineHeatKernel_nonneg hε.le ht.le u)]
  refine hprod.trans_eq ?_
  rw [Real.exp_add, pow_one]
  calc t⁻¹ * (1 + |α|) * (1 + |u|) *
          ((Real.sqrt t)⁻¹ * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (2 * (t / c_δ) ^ 2) *
            Real.exp (-(8 * ε)⁻¹ * u ^ 2)) * (2 * Real.exp (L * |u|))
      = 2 * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (1 + |α|) *
          ((Real.sqrt t)⁻¹ * t⁻¹ * (2 * (t / c_δ) ^ 2)) *
          ((1 + |u|) * (Real.exp (-(8 * ε)⁻¹ * u ^ 2) * Real.exp (L * |u|))) := by ring
    _ = _ := by rw [hsqrt_t]; ring

private lemma tendsto_initialNeumannHeatSol_hopfCole_at_continuousAt {k M₀ : ℝ} {j : ℕ}
    {u₀ : ℝ → ℝ} (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε x₀ : ℝ} (hε : 0 < ε)
    (hx₀ : 0 < x₀) (hcont : ContinuousAt u₀ x₀) :
    Tendsto (fun p : ℝ × ℝ ↦
        (-2 * ε * deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z p.2) p.1) /
          initialNeumannHeatSol k j u₀ ε p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (shiftedBurgersVel k j (u₀ x₀))) := by
  let φ := initialHeatExtension k j u₀ ε
  let w₀ := initialNeumannHeatSol k j u₀ ε
  let α : ℝ := shiftedBurgersVel k j (u₀ x₀)
  have hα_eq : α = u₀ x₀ + (-1 : ℝ) ^ j * k := shiftedBurgersVel_eq_add_sign k j (u₀ x₀)
  let L₀ : ℝ := (M₀ + |k|) / (2 * ε)
  have hL₀ : 0 ≤ L₀ := div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
  let L : ℝ := max L₀ (|α| / (2 * ε))
  have hL : 0 ≤ L := le_max_of_le_left hL₀
  obtain ⟨K₁, K₂, hK₁, hK₂, hmom⟩ := gaussian_abs_and_sq_moments hε
  let C_loc : ℝ := Real.exp ((|α| + 1) / (4 * ε)) / (2 * ε) * (K₂ + |α| * K₁)
  have hC_loc : 0 ≤ C_loc := by positivity
  have hφ_pos : 0 < φ x₀ := initialHeatExtension_pos k j u₀ ε x₀
  have hφ_lim : Tendsto (fun p : ℝ × ℝ ↦ φ p.1) (𝓝[quarterPlane] (x₀, 0)) (𝓝 (φ x₀)) :=
    ((continuous_initialHeatExtension hu₀ ε).continuousAt.tendsto.comp
      continuousAt_fst.tendsto).mono_left nhdsWithin_le_nhds
  have hw0_lim : Tendsto (fun p : ℝ × ℝ ↦ w₀ p.1 p.2) (𝓝[quarterPlane] (x₀, 0)) (𝓝 (φ x₀)) := by
    have hc := (continuousOn_initialNeumannHeatSol (k := k) (j := j) hu₀ hε (x₀, 0)
      ⟨mem_univ _, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono (x₀, 0) fun p hp ↦ ⟨mem_univ _, (mem_quarterPlane_iff.mp hp).2.le⟩)
    rwa [Function.uncurry, initialNeumannHeatSol_of_nonpos le_rfl] at hc
  have h_res : Tendsto (fun p : ℝ × ℝ ↦
      (-2 * ε * deriv (fun z ↦ w₀ z p.2) p.1 - α * w₀ p.1 p.2) / φ p.1)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η_goal hη_goal
    let η₁ : ℝ := min 1 ((η_goal / 2) / (C_loc + 1))
    have hη₁ : 0 < η₁ := lt_min zero_lt_one (div_pos (by positivity) (by linarith))
    have hη₁_le1 : η₁ ≤ 1 := min_le_left _ _
    have hη₁_loc : η₁ * C_loc < η_goal / 2 := by
      have hle := mul_le_mul_of_nonneg_right (min_le_right 1 ((η_goal / 2) / (C_loc + 1))) hC_loc
      have hlt : ((η_goal / 2) / (C_loc + 1)) * C_loc < η_goal / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C_loc + 1)]; nlinarith
      exact hle.trans_lt hlt
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.continuousAt_iff.mp hcont η₁ hη₁
    let δ : ℝ := min (min δ₁ (x₀ / 2)) 1
    have hδ : 0 < δ := lt_min (lt_min hδ₁ (by positivity)) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_x₀ : δ ≤ x₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    let c_δ : ℝ := δ ^ 2 / (32 * ε)
    have hc_δ : 0 < c_δ := by positivity
    let I_tail := ∫ u : ℝ, (1 + |u|) ^ 1 * Real.exp (-(8 * ε)⁻¹ * u ^ 2 + L * |u|)
    have hI_tail_int : Integrable (fun u : ℝ ↦ (1 + |u|) ^ 1 * Real.exp (-(8 * ε)⁻¹ * u ^ 2 +
      L * |u|)) :=
      integrable_pow_abs_mul_exp_neg (by positivity : 0 < (8 * ε)⁻¹) hL 1
    let C_tail : ℝ := 2 * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (1 + |α|) * (2 / c_δ ^ 2) * I_tail
    have hC_tail : 0 ≤ C_tail := by
      have : 0 ≤ I_tail := integral_nonneg fun u ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
      positivity
    let t₁ : ℝ := min 1 ((η_goal / 2 / (C_tail + 1)) ^ 2)
    have ht₁_pos : 0 < t₁ :=
      lt_min zero_lt_one (sq_pos_of_pos (div_pos (by positivity) (by linarith)))
    have ht₁_bnd : ∀ t ∈ Ioo 0 t₁, C_tail * Real.sqrt t < η_goal / 2 := fun t ht ↦ by
      have hsq_le : Real.sqrt t ≤ η_goal / 2 / (C_tail + 1) :=
        (Real.sqrt_le_sqrt (ht.2.le.trans (min_le_right _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      calc C_tail * Real.sqrt t ≤ C_tail * (η_goal / 2 / (C_tail + 1)) :=
            mul_le_mul_of_nonneg_left hsq_le hC_tail
        _ < η_goal / 2 := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    have hmem : (Ioo (x₀ - δ / 2) (x₀ + δ / 2)) ×ˢ Iio t₁ ∈ 𝓝 (x₀, (0 : ℝ)) :=
      (isOpen_Ioo.prod isOpen_Iio).mem_nhds ⟨⟨by linarith, by linarith⟩, ht₁_pos⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with p hp hbox
    rcases p with ⟨x, t⟩
    obtain ⟨_, ht⟩ := mem_quarterPlane_iff.mp hp
    obtain ⟨hx_box, htt₁⟩ := hbox
    dsimp only at hx_box htt₁
    rw [Real.dist_eq, sub_zero, initialNeumannHeatSol_drift_residual hu₀ hε x ht α]
    have ht1 : t ≤ 1 := htt₁.le.trans (min_le_left _ _)
    let c₁ : ℝ := Real.exp ((|α| + 1) / (4 * ε)) / (2 * ε)
    let f_loc : ℝ → ℝ := fun u ↦ (c₁ * η₁) * ((u ^ 2 / t) * halfLineHeatKernel ε u t +
      |α| * (|u| * halfLineHeatKernel ε u t))
    let c_t : ℝ := 2 * (Real.sqrt (4 * Real.pi * ε))⁻¹ * (1 + |α|) * (2 / c_δ ^ 2) * Real.sqrt t
    let f_tail : ℝ → ℝ := fun u ↦ c_t * ((1 + |u|) ^ 1 * Real.exp (-(8 * ε)⁻¹ * u ^ 2 + L * |u|))
    obtain ⟨hint_abs, hint_sq, hmom_abs, hmom_sq⟩ := hmom t ht
    have h_loc_int : Integrable f_loc := (hint_sq.add (hint_abs.const_mul |α|)).const_mul _
    have h_tail_int : Integrable f_tail := hI_tail_int.const_mul c_t
    have h_int_loc : ∫ u : ℝ, f_loc u ≤ η₁ * C_loc := by
      rw [integral_const_mul, integral_add hint_sq (hint_abs.const_mul |α|),
        integral_const_mul, hmom_sq, hmom_abs]
      calc c₁ * η₁ * (K₂ + |α| * (Real.sqrt t * K₁))
          ≤ c₁ * η₁ * (K₂ + |α| * (1 * K₁)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht1) hK₁) (abs_nonneg α)))
              (by positivity)
        _ = η₁ * C_loc := by dsimp only [C_loc, c₁]; ring
    have h_int_tail : ∫ u : ℝ, f_tail u = C_tail * Real.sqrt t := by
      dsimp only [f_tail, c_t, C_tail]; rw [integral_const_mul]; ring
    have h_pt : ∀ u : ℝ, ‖(u / t - α) * halfLineHeatKernel ε u t * (φ (x - u) / φ x -
        Real.exp (α * u / (2 * ε)))‖ ≤ f_loc u + f_tail u := fun u ↦ by
      have hk_nn := halfLineHeatKernel_nonneg hε.le ht.le u
      have h_loc_nn : 0 ≤ f_loc u := mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (div_nonneg (sq_nonneg u) ht.le) hk_nn)
          (mul_nonneg (abs_nonneg α) (mul_nonneg (abs_nonneg u) hk_nn)))
      have h_tail_nn : 0 ≤ f_tail u := mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.exp_pos _).le)
      by_cases hu : |u| ≤ δ / 2
      · have hratio := local_drift_ratio_bound (x := x) (u := u) (α := α) hu₀ hε hx₀ hδ_δ₁ hδ_x₀
          hδ_le1 hη₁.le hη₁_le1 (abs_lt.mpr ⟨by linarith [hx_box.1], by linarith [hx_box.2]⟩)
          hu hα_eq fun z hz ↦ by
            simpa [Real.dist_eq] using (hδ₁_sub (by simpa [Real.dist_eq] using hz)).le
        have hut_le : |u / t - α| ≤ |u| / t + |α| :=
          (abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos ht])
        have hloc_le : ‖(u / t - α) * halfLineHeatKernel ε u t *
            (φ (x - u) / φ x - Real.exp (α * u / (2 * ε)))‖ ≤ f_loc u := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk_nn]
          calc |u / t - α| * halfLineHeatKernel ε u t *
                |φ (x - u) / φ x - Real.exp (α * u / (2 * ε))|
              ≤ (|u| / t + |α|) * halfLineHeatKernel ε u t * (c₁ * η₁ * |u|) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hut_le hk_nn) hratio (abs_nonneg _)
                  (mul_nonneg (by positivity) hk_nn)
            _ = c₁ * η₁ * (|u| ^ 2 / t * halfLineHeatKernel ε u t +
                  |α| * (|u| * halfLineHeatKernel ε u t)) := by ring
            _ = f_loc u := by dsimp only [f_loc]; rw [sq_abs]
        linarith
      · have htail_le := tail_drift_integrand_bound (j := j) hu₀ hε ht ht1 hδ
          (le_max_left L₀ (|α| / (2 * ε))) (le_max_right L₀ (|α| / (2 * ε))) rfl
          (lt_of_not_ge hu) (x := x)
        rw [Real.norm_eq_abs]
        exact htail_le.trans (le_add_of_nonneg_left h_loc_nn)
    have h_int_res : Integrable (fun u : ℝ ↦ (u / t - α) * halfLineHeatKernel ε u t *
        (φ (x - u) / φ x - Real.exp (α * u / (2 * ε)))) := by
      have h_diff := (integrable_drift_initialHeatExtension (k := k) (j := j)
        hu₀ hε x ht α).2.2
      exact (h_diff.sub (linear_drift_gaussian_moment_zero (α := α) hε ht).1).congr
        (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)
    have hnorm := (norm_integral_le_integral_norm _).trans
      (integral_mono h_int_res.norm (h_loc_int.add h_tail_int) h_pt)
    simp only [Real.norm_eq_abs, Pi.add_apply] at hnorm
    rw [integral_add h_loc_int h_tail_int, h_int_tail] at hnorm
    linarith [ht₁_bnd t ⟨ht, mem_Iio.mp htt₁⟩]
  have h1 := ((hφ_lim.div hw0_lim hφ_pos.ne').mul h_res).add
    ((hw0_lim.div hw0_lim hφ_pos.ne').const_mul α)
  simp only [Pi.div_apply] at h1
  rw [div_self hφ_pos.ne', one_mul, zero_add, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨_, ht⟩ := mem_quarterPlane_iff.mp hp
  have hw0_pos := initialNeumannHeatSol_pos (k := k) (j := j) hu₀ hε p.1 ht.le
  have hφ_x_pos := initialHeatExtension_pos k j u₀ ε p.1
  dsimp only [w₀, φ]
  field_simp [hw0_pos.ne', hφ_x_pos.ne']; ring

/-- Pointwise initial trace at any continuity point `x₀ > 0` of `u₀`: as `(x, t) → (x₀, 0)` in
`quarterPlane`, `(u^ε(x, t), σ^ε(x, t)) → (u₀(x₀), levelSetStress k c j (u₀(x₀)))`. -/
theorem robinHeatSolution_viscous_initial_trace {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) {c x₀ : ℝ} (hx₀ : 0 < x₀) (hcont : ContinuousAt u₀ x₀) :
    Tendsto
      (fun p : ℝ × ℝ ↦ viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (u₀ x₀)) ∧
    Tendsto
      (fun p : ℝ × ℝ ↦ viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (levelSetStress k c j (u₀ x₀))) := by
  let w := robinHeatSolution k j u₀ u_b ε
  let w₀ := initialNeumannHeatSol k j u₀ ε
  let B := boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε)
  have hphi_pos : 0 < initialHeatExtension k j u₀ ε x₀ := initialHeatExtension_pos k j u₀ ε x₀
  have hw0_lim : Tendsto (fun p : ℝ × ℝ ↦ w₀ p.1 p.2) (𝓝[quarterPlane] (x₀, 0))
      (𝓝 (initialHeatExtension k j u₀ ε x₀)) := by
    have hc := (continuousOn_initialNeumannHeatSol (k := k) (j := j) hu₀ hε (x₀, 0)
      ⟨mem_univ _, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono (x₀, 0) fun p hp ↦ ⟨mem_univ _, (mem_quarterPlane_iff.mp hp).2.le⟩)
    rwa [Function.uncurry, initialNeumannHeatSol_of_nonpos le_rfl] at hc
  have hw_lim : Tendsto (fun p : ℝ × ℝ ↦ w p.1 p.2) (𝓝[quarterPlane] (x₀, 0))
      (𝓝 (initialHeatExtension k j u₀ ε x₀)) := by
    have hc := (continuousOn_robinHeatSolution (k := k) (j := j) hu₀ hub hε (x₀, 0)
      ⟨hx₀.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono (x₀, 0) fun p hp ↦
        let ⟨hx, ht⟩ := mem_quarterPlane_iff.mp hp; ⟨hx.le, ht.le⟩)
    rwa [Function.uncurry, robinHeatSolution_initial k j u₀ u_b ε x₀ hx₀.le] at hc
  have hB_dx := boundaryLayerPotential_deriv_x_joint_zero hε hx₀
    (continuousOn_robinBoundaryDensity (k := k) (j := j) hu₀ hub hε)
  have hv0_lim := tendsto_initialNeumannHeatSol_hopfCole_at_continuousAt (k := k) (j := j)
    hu₀ hε hx₀ hcont
  have hv_lim : Tendsto (fun p : ℝ × ℝ ↦ hopfColeVelocity ε w p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (shiftedBurgersVel k j (u₀ x₀))) := by
    have h_comb := (hv0_lim.mul (hw0_lim.div hw_lim hphi_pos.ne')).sub
      (hB_dx.div hw_lim hphi_pos.ne')
    rw [div_self hphi_pos.ne', mul_one, zero_div, sub_zero] at h_comb
    refine h_comb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨hx, ht⟩ := mem_quarterPlane_iff.mp hp
    have hw0_pos := initialNeumannHeatSol_pos (k := k) (j := j) hu₀ hε p.1 ht.le
    have hw_pos := robinHeatSolution_pos (k := k) (j := j) hu₀ hub hε hx.le ht.le
    dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, hopfColeVelocity_def, w, w₀, B]
    rw [robinHeatSolution_deriv_x_split hu₀ hub hε hx ht]
    field_simp [hw0_pos.ne', hw_pos.ne']; ring
  have hu_lim : Tendsto (fun p : ℝ × ℝ ↦ viscousLevelSetVelocity ε k j w p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (u₀ x₀)) := by
    have h1 := hv_lim.add_const ((-1 : ℝ) ^ (j + 1) * k)
    rw [shiftedBurgersVel_def, sub_add_cancel] at h1
    exact h1.congr (fun p ↦ by dsimp only [viscousLevelSetVelocity_def])
  exact ⟨hu_lim, (continuous_levelSetStress k c j).continuousAt.tendsto.comp hu_lim⟩

end Papers.arxiv_2408_08748
