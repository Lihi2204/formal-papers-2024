module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2406_13328.QuotientSubordinationNumerator

/-!
# Boundary-Ray Split Estimates for $\mathcal{G}(\alpha)$ ($1 < \alpha \le 2$)

Lower-order ($p \le 1/2$, $p = 1$) and piecewise ray-splitting lemmas for
`QuotientSubordinationBoundary.lean`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2406_13328

section RayBoundary

lemma re_pos_of_mem_ball_one {w : ℂ} (hw : w ∈ Metric.ball (1 : ℂ) 1) :
    0 < w.re := by
  have h1 : ‖w - 1‖ < 1 := mem_ball_iff_norm.mp hw
  have h2 : 1 - w.re ≤ ‖1 - w‖ := by simpa using Complex.re_le_norm (1 - w)
  rw [norm_sub_rev] at h2
  linarith

lemma ball_one_sq_lt {w : ℂ} (hw : w ∈ Metric.ball (1 : ℂ) 1) :
    (w.re - 1) ^ 2 + w.im ^ 2 < 1 := by
  have h1 : ‖w - 1‖ < 1 := mem_ball_iff_norm.mp hw
  have hns : (w.re - 1) ^ 2 + w.im ^ 2 = ‖w - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  nlinarith [norm_nonneg (w - 1)]

lemma continuousOn_segment_cpow {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1)
    (hv : v ∈ Metric.ball (1 : ℂ) 1) (p : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)) (Set.Icc 0 1) := by
  have hure := re_pos_of_mem_ball_one hu
  have hvre := re_pos_of_mem_ball_one hv
  refine ContinuousOn.cpow ?_ continuousOn_const fun t ht ↦ ?_
  · exact ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul
      continuousOn_const).add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  · refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hure
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
      · simpa using hvre
      · exact add_pos (mul_pos (sub_pos.mpr ht_lt1) hure) (mul_pos ht_pos hvre)

lemma continuousOn_rayN_cpow {u : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (p : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ))
      (Set.Icc 0 1) := by
  have hure := re_pos_of_mem_ball_one hu
  refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn ?_
  refine ContinuousOn.cpow ?_ continuousOn_const fun t ht ↦ Complex.mem_slitPlane_iff.mpr ?_
  · exact (continuousOn_const.sub Complex.continuous_ofReal.continuousOn).add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  · refine Or.inl ?_
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · norm_num
    · linarith [ht.2, mul_pos ht_pos hure]

lemma re_D_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u v : ℂ}
    (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1) :
    0 < (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re := by
  have hure := re_pos_of_mem_ball_one hu
  have hvre := re_pos_of_mem_ball_one hv
  have hcont := continuousOn_segment_cpow hu hv p
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  simp only [Complex.reCLM_apply]
  refine intervalIntegral.integral_pos zero_lt_one
    (Complex.reCLM.continuous.comp_continuousOn hcont) ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · intro t ht
    have hre : 0 < ((1 - (t : ℂ)) * u + (t : ℂ) * v).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ht.1.le with rfl | ht_pos
      · simpa using hure
      · linarith [ht.2, mul_nonneg (sub_nonneg.mpr ht.2) hure.le, mul_pos ht_pos hvre]
    exact (re_cpow_pos_and_abs_im_le_tan hp0 hp1 hre).1.le
  · simpa using (re_cpow_pos_and_abs_im_le_tan hp0 hp1 hure).1

private lemma abs_im_cpow_lt_re_of_le_half {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {z : ℂ} (hz : 0 < z.re) :
    |(z ^ (p : ℂ)).im| < (z ^ (p : ℂ)).re := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hparg_lt : |p * z.arg| < Real.pi / 4 := by
    rw [abs_mul, abs_of_pos hp0]
    calc
      p * |z.arg| ≤ (1 / 2) * |z.arg| := mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
      _ < (1 / 2) * (Real.pi / 2) := mul_lt_mul_of_pos_left harg (by norm_num)
      _ = Real.pi / 4 := by ring
  have hparg_pi2 : |p * z.arg| < Real.pi / 2 := hparg_lt.trans (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (p * z.arg) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hparg_pi2)
  have ⟨harg_neg, harg_pos⟩ := abs_lt.mp hparg_pi2
  have hsin_abs : |Real.sin (p * z.arg)| = Real.sin |p * z.arg| := by
    rcases le_total 0 (p * z.arg) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos, harg_pos])
    · have hle_pi : -(p * z.arg) ≤ Real.pi := by linarith [Real.pi_pos, harg_neg]
      have hsin_le0 : Real.sin (p * z.arg) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) hle_pi
        rw [Real.sin_neg] at this
        linarith
      rw [abs_of_nonpos hsin_le0, abs_of_nonpos h, Real.sin_neg]
  have htan_lt : Real.tan |p * z.arg| < Real.tan (Real.pi / 4) :=
    Real.strictMonoOn_tan ⟨by linarith [abs_nonneg (p * z.arg), Real.pi_pos], hparg_pi2⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hparg_lt
  rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos] at htan_lt
  have hcos_abs_pos : 0 < Real.cos |p * z.arg| := by rwa [Real.cos_abs]
  have hsin_lt_cos : Real.sin |p * z.arg| < Real.cos |p * z.arg| :=
    (div_lt_one hcos_abs_pos).mp htan_lt
  rw [cpow_re_eq hz_ne p, cpow_im_eq hz_ne p, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) p), hsin_abs, ← Real.cos_abs]
  exact mul_lt_mul_of_pos_left hsin_lt_cos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) p)

lemma case_one_half_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1) :
    0 < ((∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) *
      star (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ))).re := by
  have hure := re_pos_of_mem_ball_one hu
  have hvre := re_pos_of_mem_ball_one hv
  set N : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)
  set D : ℂ := ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)
  have hN_cont := continuousOn_rayN_cpow hu p
  have hD_cont := continuousOn_segment_cpow hu hv p
  have hN_int := hN_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hD_int := hD_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hN_abs_lt : |N.im| < N.re := by
    have hN_re_eq : N.re = ∫ t in (0 : ℝ)..1,
        t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hN_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.reCLM_apply]
    have hN_im_eq : N.im = ∫ t in (0 : ℝ)..1,
        t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hN_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.imCLM_apply]
    have him_le : |N.im| ≤ ∫ t in (0 : ℝ)..1,
        t * |(((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im| := by
      rw [hN_im_eq]
      have h0 : ‖∫ t in (0 : ℝ)..1, t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im‖ ≤
          ∫ t in (0 : ℝ)..1, ‖t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im‖ :=
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      have h : |∫ t in (0 : ℝ)..1, t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im| ≤
          ∫ t in (0 : ℝ)..1, |t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im| := by
        simpa only [Real.norm_eq_abs] using h0
      refine h.trans_eq (intervalIntegral.integral_congr fun t ht ↦ ?_)
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [abs_mul, abs_of_nonneg ht.1]
    have hc1 : ContinuousOn
        (fun t : ℝ ↦ t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).re) (Set.Icc 0 1) := by
      have heq : (fun t : ℝ ↦ t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).re) =
          fun t : ℝ ↦ Complex.reCLM ((t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)) := by
        ext t; simp [Complex.reCLM_apply]
      rw [heq]; exact Complex.reCLM.continuous.comp_continuousOn hN_cont
    have hc2 : ContinuousOn
        (fun t : ℝ ↦ t * |(((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im|) (Set.Icc 0 1) := by
      have hcp : ContinuousOn (fun t : ℝ ↦ ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ))
          (Set.Icc 0 1) := by
        refine ContinuousOn.cpow
          ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).add
            (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          continuousOn_const fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by
            simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
              Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · norm_num
            · linarith [ht.2, mul_pos ht_pos hure]))
      exact continuousOn_id.mul (Complex.continuous_im.comp_continuousOn hcp).abs
    have hpos_int : 0 < ∫ t in (0 : ℝ)..1,
        (t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).re -
          t * |(((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im|) := by
      refine intervalIntegral.integral_pos zero_lt_one (hc1.sub hc2) ?_
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      · intro t ht
        have hre : 0 < ((1 - (t : ℂ)) + (t : ℂ) * u).re := by
          simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
          linarith [ht.2, mul_pos ht.1 hure]
        have hlt := abs_im_cpow_lt_re_of_le_half hp0 hp1 hre
        nlinarith [ht.1]
      · have hre : 0 < ((1 - ((1 / 2 : ℝ) : ℂ)) + ((1 / 2 : ℝ) : ℂ) * u).re := by
          simp; linarith
        have hlt := abs_im_cpow_lt_re_of_le_half hp0 hp1 hre
        linarith
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one), ← hN_re_eq] at hpos_int
    linarith
  have hD_abs_lt : |D.im| < D.re := by
    have hD_re_eq : D.re = ∫ t in (0 : ℝ)..1,
        (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hD_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.reCLM_apply]
    have hD_im_eq : D.im = ∫ t in (0 : ℝ)..1,
        (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hD_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.imCLM_apply]
    have him_le : |D.im| ≤ ∫ t in (0 : ℝ)..1,
        |(((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im| := by
      rw [hD_im_eq]
      have h0 : ‖∫ t in (0 : ℝ)..1, (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im‖ ≤
          ∫ t in (0 : ℝ)..1, ‖(((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im‖ :=
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      simpa only [Real.norm_eq_abs] using h0
    have hc1 : ContinuousOn
        (fun t : ℝ ↦ (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re) (Set.Icc 0 1) :=
      Complex.reCLM.continuous.comp_continuousOn hD_cont
    have hc2 : ContinuousOn
        (fun t : ℝ ↦ |(((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im|) (Set.Icc 0 1) :=
      (Complex.imCLM.continuous.comp_continuousOn hD_cont).abs
    have hpos_int : 0 < ∫ t in (0 : ℝ)..1,
        ((((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re -
          |(((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im|) := by
      refine intervalIntegral.integral_pos zero_lt_one (hc1.sub hc2) ?_
        ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      · intro t ht
        have hre : 0 < ((1 - (t : ℂ)) * u + (t : ℂ) * v).re := by
          simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
            zero_mul, sub_zero]
          rcases eq_or_lt_of_le ht.1.le with rfl | ht_pos
          · simpa using hure
          · linarith [ht.2, mul_nonneg (sub_nonneg.mpr ht.2) hure.le, mul_pos ht_pos hvre]
        linarith [abs_im_cpow_lt_re_of_le_half hp0 hp1 hre]
      · simpa using sub_pos.mpr (abs_im_cpow_lt_re_of_le_half hp0 hp1 hure)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one), ← hD_re_eq] at hpos_int
    linarith
  have hmul_abs : |N.im * D.im| < N.re * D.re := by
    rw [abs_mul]
    exact mul_lt_mul' hN_abs_lt.le hD_abs_lt (abs_nonneg _)
      (lt_of_le_of_lt (abs_nonneg _) hN_abs_lt)
  have hre_eq : (N * star D).re = N.re * D.re + N.im * D.im := by
    simp [Complex.mul_re]
  rw [hre_eq]
  linarith [(abs_lt.mp hmul_abs).1]

lemma case_one {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1)
    (hv : v ∈ Metric.ball (1 : ℂ) 1) :
    0 < ((∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (1 : ℂ)) *
      star (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (1 : ℂ))).re := by
  have hure := re_pos_of_mem_ball_one hu
  have hvre := re_pos_of_mem_ball_one hv
  have hNu : (∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (1 : ℂ)) =
      (1 + 2 * u) / 6 := by
    have hanti : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ((s ^ 2 / 2 - s ^ 3 / 3 : ℝ) : ℂ) +
          ((s ^ 3 / 3 : ℝ) : ℂ) * u)
          ((t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (1 : ℂ)) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) (t - t ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
          ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp)
        have hb : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
          ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by simp)
        exact ha.sub hb
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by simp)
      refine (hd1.ofReal_comp.add (hd2.ofReal_comp.mul_const u)).congr_deriv ?_
      rw [Complex.cpow_one]
      push_cast; ring
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (1 : ℂ)) (Set.Icc 0 1) := by
      refine ContinuousOn.congr ?_ fun t _ ↦ by rw [Complex.cpow_one]
      exact Complex.continuous_ofReal.continuousOn.mul
        ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).add
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hanti t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hanti t (Ioo_subset_Icc_self ht))
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [hftc]
    push_cast; ring
  have hDv : (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (1 : ℂ)) =
      (u + v) / 2 := by
    have hanti : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ((s - s ^ 2 / 2 : ℝ) : ℂ) * u + ((s ^ 2 / 2 : ℝ) : ℂ) * v)
          (((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (1 : ℂ)) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
        (hasDerivAt_id' t).sub (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp))
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp)
      refine ((hd1.ofReal_comp.mul_const u).add (hd2.ofReal_comp.mul_const v)).congr_deriv ?_
      rw [Complex.cpow_one]
      push_cast; ring
    have hcont : ContinuousOn
        (fun t : ℝ ↦ ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (1 : ℂ)) (Set.Icc 0 1) := by
      refine ContinuousOn.congr ?_ fun t _ ↦ by rw [Complex.cpow_one]
      exact ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul
        continuousOn_const).add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hanti t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hanti t (Ioo_subset_Icc_self ht))
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [hftc]
    push_cast; ring
  rw [hNu, hDv]
  have hu_sq : ‖u‖ ^ 2 < 2 * u.re := by
    have h1 := ball_one_sq_lt hu
    have h2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  have hv_sq : ‖v‖ ^ 2 < 2 * v.re := by
    have h1 := ball_one_sq_lt hv
    have h2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  have huv_bd : -(‖u‖ * ‖v‖) ≤ (u * star v).re := by
    have hneg : (-(u * star v)).re ≤ ‖-(u * star v)‖ := Complex.re_le_norm (-(u * star v))
    rw [norm_neg, norm_mul, Complex.star_def, Complex.norm_conj, ← Complex.star_def] at hneg
    simp only [Complex.neg_re] at hneg
    linarith
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hure (Complex.re_le_norm u)
  have hprod : ((1 + 2 * u) / 6 * star ((u + v) / 2)).re =
      (u.re + v.re + 2 * ‖u‖ ^ 2 + 2 * (u * star v).re) / 12 := by
    have hns : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h6 : (1 + 2 * u) / 6 * star ((u + v) / 2) =
        ((1 + 2 * u) * (star u + star v)) / 12 := by
      simp only [Complex.star_def, map_div₀, map_add, Complex.conj_ofNat]
      ring
    rw [h6, Complex.div_ofNat_re]
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.mul_im, Complex.add_im, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    linarith [hns]
  rw [hprod]
  refine div_pos ?_ (by norm_num)
  nlinarith [sq_nonneg (‖v‖ - 2 * ‖u‖)]

lemma zstar_lt_norm_u {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1)
    (hv : v ∈ Metric.ball (1 : ℂ) 1) (huy : 0 < u.im) (hy : 0 < -v.im)
    (hvx : v.re < 2 * u.im * (-v.im)) :
    ((-v.im) * u.re + u.im * v.re) / (u.im + (-v.im)) < ‖u‖ := by
  set y : ℝ := -v.im
  have hu_sq : (u.re - 1) ^ 2 + u.im ^ 2 < 1 := ball_one_sq_lt hu
  have hv_sq : (v.re - 1) ^ 2 + y ^ 2 < 1 := by simpa [y] using ball_one_sq_lt hv
  have huy1 : u.im < 1 := by nlinarith [sq_nonneg (u.re - 1)]
  have hy1 : y < 1 := by nlinarith [sq_nonneg (v.re - 1)]
  have hure : 0 < u.re := re_pos_of_mem_ball_one hu
  have hvre : 0 < v.re := re_pos_of_mem_ball_one hv
  have hvx_tan : v.re < 9 / 4 - y ^ 2 := by nlinarith [sq_nonneg (2 * v.re - 3)]
  have hvy_ineq : v.re ^ 2 < u.im * (u.im + 2 * y) := by
    rcases le_or_gt (4 * u.im * y ^ 2) (u.im + 2 * y) with hle | hgt
    · have h1 : v.re ^ 2 < (2 * u.im * y) ^ 2 := by nlinarith [hvre, hvx]
      have h2 : (2 * u.im * y) ^ 2 = u.im * (4 * u.im * y ^ 2) := by ring
      have h3 : u.im * (4 * u.im * y ^ 2) ≤ u.im * (u.im + 2 * y) :=
        mul_le_mul_of_nonneg_left hle huy.le
      linarith
    · have hy2_gt : 0 < 4 * y ^ 2 - 1 := by nlinarith [huy1, huy]
      have huy_lb : 2 * y < u.im * (4 * y ^ 2 - 1) := by linarith
      have hsum_lb : 8 * y ^ 3 < (u.im + 2 * y) * (4 * y ^ 2 - 1) := by nlinarith
      have hprod_lb : 16 * y ^ 4 < u.im * (u.im + 2 * y) * (4 * y ^ 2 - 1) ^ 2 := by
        have h1 : (2 * y) * (8 * y ^ 3) <
            (u.im * (4 * y ^ 2 - 1)) * ((u.im + 2 * y) * (4 * y ^ 2 - 1)) :=
          mul_lt_mul' huy_lb.le hsum_lb (by positivity) (by positivity)
        linarith
      have hsq_id : 4 * y ^ 2 ≥ (9 / 4 - y ^ 2) * (4 * y ^ 2 - 1) := by
        nlinarith [sq_nonneg (4 * y ^ 2 - 3)]
      have hvx_mul : v.re * (4 * y ^ 2 - 1) < 4 * y ^ 2 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hvx_tan hy2_gt) hsq_id
      have hvx_sq : (v.re * (4 * y ^ 2 - 1)) ^ 2 < 16 * y ^ 4 := by
        have h1 : 0 < v.re * (4 * y ^ 2 - 1) := mul_pos hvre hy2_gt
        nlinarith only [hvx_mul, h1]
      have hden : 0 < (4 * y ^ 2 - 1) ^ 2 := sq_pos_of_pos hy2_gt
      have hmul_lt : v.re ^ 2 * (4 * y ^ 2 - 1) ^ 2 <
          u.im * (u.im + 2 * y) * (4 * y ^ 2 - 1) ^ 2 := by
        nlinarith only [hvx_sq, hprod_lb]
      exact lt_of_mul_lt_mul_right hmul_lt hden.le
  have hnorm_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq_lt : (y * u.re + u.im * v.re) ^ 2 < ‖u‖ ^ 2 * (u.im + y) ^ 2 := by
    have hcoeff : 0 < u.im + 2 * y := by linarith
    have hid : (u.im + 2 * y) * ((u.re ^ 2 + u.im ^ 2) * (u.im + y) ^ 2 -
          (y * u.re + u.im * v.re) ^ 2) =
        u.im * (((u.im + 2 * y) * u.re - y * v.re) ^ 2 +
          (u.im + y) ^ 2 * (u.im * (u.im + 2 * y) - v.re ^ 2)) := by ring
    have hrhs_pos : 0 < u.im * (((u.im + 2 * y) * u.re - y * v.re) ^ 2 +
        (u.im + y) ^ 2 * (u.im * (u.im + 2 * y) - v.re ^ 2)) := by
      refine mul_pos huy (add_pos_of_nonneg_of_pos (sq_nonneg _) ?_)
      exact mul_pos (sq_pos_of_pos (by linarith)) (sub_pos.mpr hvy_ineq)
    rw [← hid] at hrhs_pos
    have hsub : 0 < (u.re ^ 2 + u.im ^ 2) * (u.im + y) ^ 2 - (y * u.re + u.im * v.re) ^ 2 :=
      pos_of_mul_pos_right hrhs_pos hcoeff.le
    rw [hnorm_sq]
    linarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [norm_nonneg u, mul_nonneg (norm_nonneg u) (show 0 ≤ u.im + y by linarith)]

private lemma integral_affine_subinterval {a0 b0 t1 t2 : ℝ} (h12 : t1 ≤ t2) :
    ∫ t in t1..t2, (a0 + b0 * t) = (t2 - t1) * (a0 + b0 * (t1 + t2) / 2) := by
  have hd : ∀ t ∈ Set.Icc t1 t2,
      HasDerivAt (fun s : ℝ ↦ a0 * s + b0 * s ^ 2 / 2) (a0 + b0 * t) t := fun t _ ↦ by
    have h1 := (hasDerivAt_id' t).const_mul a0
    have h2 := ((hasDerivAt_pow 2 t).const_mul b0).div_const 2
    refine (h1.add h2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ a0 + b0 * t) (Set.Icc t1 t2) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
    (hcont.intervalIntegrable_of_Icc h12)]
  ring

lemma ray_combo_split_lower {p K : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hK : 0 ≤ K)
    {u v : ℂ} (hu : u ∈ Metric.ball (1 : ℂ) 1) (hv : v ∈ Metric.ball (1 : ℂ) 1)
    (huy : 0 < u.im) (hv_im : v.im < 0) (hK_le : K ≤ 2 * u.im) (hLv : v.re < K * (-v.im)) :
    let y := -v.im
    let zstar := (y * u.re + u.im * v.re) / (u.im + y)
    let D0 := zstar + K * y - v.re
    let Pos0 := (u.im / (u.im + y)) * (zstar + u.re + p * K * u.im) / 2
    let Pos1 := (y / (u.im + y)) * zstar ^ 2 / (2 * D0)
    let Neg := (y / (u.im + y)) * (K * y - v.re) ^ 2 / (2 * D0)
    let mneg := zstar * y / D0
    let M := max ‖u‖ (mneg * Real.sqrt (1 + K ^ 2))
    M ^ (p - 1) * (Pos0 + Pos1) - mneg ^ (p - 1) * Neg ≤
      (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).re +
        K * (∫ t in (0 : ℝ)..1, ((1 - (t : ℂ)) * u + (t : ℂ) * v) ^ (p : ℂ)).im := by
  intro y zstar D0 Pos0 Pos1 Neg mneg M
  have hy : 0 < y := neg_pos.mpr hv_im
  have hure := re_pos_of_mem_ball_one hu
  have hvre := re_pos_of_mem_ball_one hv
  have hzstar_pos : 0 < zstar := by dsimp [zstar]; positivity
  have hD0_pos : 0 < D0 := by dsimp [D0]; linarith
  have hmneg_pos : 0 < mneg := by dsimp [mneg]; positivity
  have hzstar_lt_u : zstar < ‖u‖ :=
    zstar_lt_norm_u hu hv huy hy (lt_of_lt_of_le hLv (mul_le_mul_of_nonneg_right hK_le hy.le))
  have hM_pos : 0 < M := lt_of_lt_of_le (lt_trans hzstar_pos hzstar_lt_u) (le_max_left _ _)
  let t0 : ℝ := u.im / (u.im + y)
  let s0 : ℝ := zstar / D0
  let t1 : ℝ := t0 + s0 * (1 - t0)
  have ht0_pos : 0 < t0 := by dsimp [t0]; positivity
  have ht0_lt1 : t0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1t0 : 1 - t0 = y / (u.im + y) := by
    dsimp [t0]; field_simp [show u.im + y ≠ 0 by linarith]; ring
  have hs0_pos : 0 < s0 := by dsimp [s0]; positivity
  have hs0_lt1 : s0 < 1 := (div_lt_one hD0_pos).mpr (by dsimp [D0]; linarith)
  have h1s0 : 1 - s0 = (K * y - v.re) / D0 := by
    rw [show 1 - s0 = (D0 - zstar) / D0 by dsimp [s0]; field_simp [hD0_pos.ne'],
      show D0 - zstar = K * y - v.re by dsimp [D0]; ring]
  have ht0_lt_t1 : t0 < t1 := by dsimp [t1]; nlinarith
  have ht1_lt1 : t1 < 1 := by dsimp [t1]; nlinarith
  let z : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * u + (t : ℂ) * v
  have hz_re : ∀ t : ℝ, (z t).re = (1 - t) * u.re + t * v.re := fun t ↦ by
    simp [z, Complex.add_re, Complex.mul_re]
  have hz_im : ∀ t : ℝ, (z t).im = (1 - t) * u.im - t * y := fun t ↦ by
    simp only [z, y, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.one_im,
      Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re, zero_mul, sub_zero,
      add_zero]
    ring
  have hz_re_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (z t).re := fun t ht ↦ by
    rw [hz_re]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hure
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
      · simpa using hvre
      · exact add_pos (mul_pos (sub_pos.mpr ht_lt1) hure) (mul_pos ht_pos hvre)
  have hzt0_eq : z t0 = (zstar : ℂ) := by
    apply Complex.ext
    · rw [hz_re]; dsimp [t0, zstar]; field_simp [show u.im + y ≠ 0 by linarith]; ring
    · rw [hz_im]; dsimp [t0]; field_simp [show u.im + y ≠ 0 by linarith]; ring
  have hzt0_re : (1 - t0) * u.re + t0 * v.re = zstar := by
    rw [← hz_re, hzt0_eq]; simp
  have hzt0_im : (1 - t0) * u.im - t0 * y = 0 := by
    rw [← hz_im, hzt0_eq]; simp
  have hzt1_im : (z t1).im = -mneg := by
    rw [hz_im, show (1 - t1) * u.im - t1 * y = (1 - s0) * ((1 - t0) * u.im - t0 * y) -
      s0 * y by dsimp [t1]; ring, hzt0_im]
    dsimp [s0, mneg]; ring
  have hzt1_re : (z t1).re = K * mneg := by
    rw [hz_re, show (1 - t1) * u.re + t1 * v.re = (1 - s0) * ((1 - t0) * u.re + t0 * v.re) +
      s0 * v.re by dsimp [t1]; ring, hzt0_re, h1s0]
    dsimp [s0, mneg]; ring
  have hzt1_norm : ‖z t1‖ = mneg * Real.sqrt (1 + K ^ 2) := by
    have hsq : ‖z t1‖ ^ 2 = (mneg * Real.sqrt (1 + K ^ 2)) ^ 2 := by
      have hns : ‖z t1‖ ^ 2 = (z t1).re ^ 2 + (z t1).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hns, hzt1_re, hzt1_im, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hz_cont := continuousOn_segment_cpow hu hv p
  have hz_int := hz_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  let φ : ℝ → ℝ := fun t ↦ ((z t) ^ (p : ℂ)).re + K * ((z t) ^ (p : ℂ)).im
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    (Complex.reCLM.continuous.comp_continuousOn hz_cont).add
      (continuousOn_const.mul (Complex.imCLM.continuous.comp_continuousOn hz_cont))
  have hsum_eq : (∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ))).re +
      K * (∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ))).im = ∫ t in (0 : ℝ)..1, φ t := by
    have h1 : (∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ))).re =
        ∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hz_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [z, Complex.reCLM_apply]
    have h2 : (∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ))).im =
        ∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ)).im := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hz_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [z, Complex.imCLM_apply]
    rw [h1, h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · exact (Complex.reCLM.continuous.comp_continuousOn hz_cont).intervalIntegrable_of_Icc
        zero_le_one
    · exact (continuousOn_const.mul
        (Complex.imCLM.continuous.comp_continuousOn hz_cont)).intervalIntegrable_of_Icc
        zero_le_one
  have hsplit1 : ∫ t in (0 : ℝ)..1, φ t =
      (∫ t in (0 : ℝ)..t0, φ t) + (∫ t in t0..1, φ t) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hφ_cont.mono (Set.Icc_subset_Icc_right ht0_lt1.le)).intervalIntegrable_of_Icc
        (μ := volume) ht0_pos.le)
      ((hφ_cont.mono (Set.Icc_subset_Icc_left ht0_pos.le)).intervalIntegrable_of_Icc
        (μ := volume) ht0_lt1.le)).symm
  have hsplit2 : ∫ t in t0..1, φ t = (∫ t in t0..t1, φ t) + (∫ t in t1..1, φ t) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hφ_cont.mono (Set.Icc_subset_Icc ht0_pos.le ht1_lt1.le)).intervalIntegrable_of_Icc
        (μ := volume) ht0_lt_t1.le)
      ((hφ_cont.mono (Set.Icc_subset_Icc_left
        (ht0_pos.trans ht0_lt_t1).le)).intervalIntegrable_of_Icc
        (μ := volume) ht1_lt1.le)).symm
  have hpt0 : ∀ t ∈ Set.Icc (0 : ℝ) t0, M ^ (p - 1) * ((z t).re + p * K * (z t).im) ≤ φ t := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht0_lt1.le⟩
    have hre_t := hz_re_pos t ht01
    have him_t : 0 ≤ (z t).im := by
      rw [hz_im]
      have ht_mul : t * (u.im + y) ≤ t0 * (u.im + y) :=
        mul_le_mul_of_nonneg_right ht.2 (by linarith)
      have h0 : t0 * (u.im + y) = u.im := by
        dsimp [t0]; field_simp [show u.im + y ≠ 0 by linarith]
      linarith
    have hcomb := cpow_comb_ge_of_nonneg hp0 hp1 hK hre_t him_t
    have hz_eq : z t = ((z t).re : ℂ) + ((z t).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [← hz_eq] at hcomb
    have hnorm_le : ‖z t‖ ≤ M := by
      let lam : ℝ := t / t0
      have hlam0 : 0 ≤ lam := div_nonneg ht.1 ht0_pos.le
      have hlam1 : lam ≤ 1 := (div_le_one ht0_pos).mpr ht.2
      have hrep : z t = ((1 - lam : ℝ) : ℂ) * u + (lam : ℂ) * (zstar : ℂ) := by
        rw [← hzt0_eq]
        have ht0_eq_z : (t : ℂ) = (lam : ℂ) * (t0 : ℂ) := by
          exact_mod_cast (show t = lam * t0 by dsimp [lam]; field_simp [ht0_pos.ne'])
        simp only [z]
        rw [ht0_eq_z, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      have htri : ‖z t‖ ≤ (1 - lam) * ‖u‖ + lam * ‖(zstar : ℂ)‖ := by
        rw [hrep]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hlam1),
          Real.norm_of_nonneg hlam0, le_refl]
      have hzn : ‖(zstar : ℂ)‖ = zstar := by
        rw [Complex.norm_real, Real.norm_of_nonneg hzstar_pos.le]
      rw [hzn] at htri
      have h1 : ‖u‖ ≤ M := le_max_left _ _
      have h2 : zstar ≤ M := hzstar_lt_u.le.trans h1
      nlinarith only [htri, h1, h2, hlam0, hlam1]
    have hrp : M ^ (p - 1) ≤ ‖z t‖ ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr fun h ↦ by simp [h] at hre_t)
        hnorm_le (by linarith)
    have hlin_nn : 0 ≤ (z t).re + p * K * (z t).im := by positivity
    exact (mul_le_mul_of_nonneg_right hrp hlin_nn).trans hcomb
  have hpt1 : ∀ t ∈ Set.Icc t0 t1, M ^ (p - 1) * ((z t).re + K * (z t).im) ≤ φ t := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0_pos.le.trans ht.1, ht.2.trans ht1_lt1.le⟩
    have hre_t := hz_re_pos t ht01
    have him_t : 0 ≤ -(z t).im := by
      rw [hz_im]
      have ht_mul : t0 * (u.im + y) ≤ t * (u.im + y) :=
        mul_le_mul_of_nonneg_right ht.1 (by linarith)
      have h0 : t0 * (u.im + y) = u.im := by
        dsimp [t0]; field_simp [show u.im + y ≠ 0 by linarith]
      linarith
    have hcomb := cpow_comb_ge_of_nonpos hp0 hp1 hK hre_t him_t
    have hz_eq : z t = ((z t).re : ℂ) - ((-(z t).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [← hz_eq] at hcomb
    have hnorm_le : ‖z t‖ ≤ M := by
      let lam : ℝ := (t - t0) / (t1 - t0)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr ht0_lt_t1).le
      have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr ht0_lt_t1)).mpr (sub_le_sub_right ht.2 _)
      have hrep : z t = ((1 - lam : ℝ) : ℂ) * (zstar : ℂ) + (lam : ℂ) * z t1 := by
        rw [← hzt0_eq]
        have ht_eq : (t : ℂ) = ((1 - lam : ℝ) : ℂ) * (t0 : ℂ) + (lam : ℂ) * (t1 : ℂ) := by
          exact_mod_cast (show t = (1 - lam) * t0 + lam * t1 by
            dsimp [lam]; field_simp [(sub_pos.mpr ht0_lt_t1).ne']; ring)
        simp only [z]
        rw [ht_eq, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      have htri : ‖z t‖ ≤ (1 - lam) * ‖(zstar : ℂ)‖ + lam * ‖z t1‖ := by
        rw [hrep]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hlam1),
          Real.norm_of_nonneg hlam0, le_refl]
      have hzn : ‖(zstar : ℂ)‖ = zstar := by
        rw [Complex.norm_real, Real.norm_of_nonneg hzstar_pos.le]
      rw [hzn, hzt1_norm] at htri
      have h1 : zstar ≤ M := hzstar_lt_u.le.trans (le_max_left _ _)
      have h2 : mneg * Real.sqrt (1 + K ^ 2) ≤ M := le_max_right _ _
      nlinarith only [htri, h1, h2, hlam0, hlam1]
    have hrp : M ^ (p - 1) ≤ ‖z t‖ ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr fun h ↦ by simp [h] at hre_t)
        hnorm_le (by linarith)
    have hlin_nn : 0 ≤ (z t).re + K * (z t).im := by
      have h0 : (z t0).re + K * (z t0).im = zstar := by rw [hzt0_eq]; simp
      have h1 : (z t1).re + K * (z t1).im = 0 := by rw [hzt1_re, hzt1_im]; ring
      let lam : ℝ := (t - t0) / (t1 - t0)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr ht0_lt_t1).le
      have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr ht0_lt_t1)).mpr (sub_le_sub_right ht.2 _)
      have heq : (z t).re + K * (z t).im = (1 - lam) * zstar := by
        have ht_eq : t = (1 - lam) * t0 + lam * t1 := by
          dsimp [lam]; field_simp [(sub_pos.mpr ht0_lt_t1).ne']; ring
        have hlin_t1 : (1 - t1) * u.re + t1 * v.re + K * ((1 - t1) * u.im - t1 * y) = 0 := by
          rw [← hz_re, ← hz_im]; exact h1
        have hlin_t0 : (1 - t0) * u.re + t0 * v.re + K * ((1 - t0) * u.im - t0 * y) = zstar := by
          rw [← hz_re, ← hz_im]; exact h0
        rw [hz_re, hz_im, ht_eq]
        calc
          (1 - ((1 - lam) * t0 + lam * t1)) * u.re + ((1 - lam) * t0 + lam * t1) * v.re +
              K * ((1 - ((1 - lam) * t0 + lam * t1)) * u.im - ((1 - lam) * t0 + lam * t1) * y) =
              (1 - lam) * ((1 - t0) * u.re + t0 * v.re + K * ((1 - t0) * u.im - t0 * y)) +
              lam * ((1 - t1) * u.re + t1 * v.re + K * ((1 - t1) * u.im - t1 * y)) := by ring
          _ = (1 - lam) * zstar := by rw [hlin_t0, hlin_t1]; ring
      rw [heq]
      exact mul_nonneg (sub_nonneg.mpr hlam1) hzstar_pos.le
    calc
      M ^ (p - 1) * ((z t).re + K * (z t).im) ≤ ‖z t‖ ^ (p - 1) * ((z t).re + K * (z t).im) :=
        mul_le_mul_of_nonneg_right hrp hlin_nn
      _ = ‖((z t).re : ℂ) - ((-(z t).im : ℝ) : ℂ) * Complex.I‖ ^ (p - 1) *
            ((z t).re - K * (-(z t).im)) := by rw [← hz_eq]; ring_nf
      _ ≤ φ t := by simpa [φ, ← hz_eq] using hcomb
  have hpt2 : ∀ t ∈ Set.Icc t1 1, mneg ^ (p - 1) * ((z t).re + K * (z t).im) ≤ φ t := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(ht0_pos.trans ht0_lt_t1).le.trans ht.1, ht.2⟩
    have hre_t := hz_re_pos t ht01
    have hsub_prod : 0 ≤ (t - t1) * (u.im + y) :=
      mul_nonneg (sub_nonneg.mpr ht.1) (by linarith)
    have him_diff : (z t).im - (z t1).im = -((t - t1) * (u.im + y)) := by
      rw [hz_im, hz_im]; ring
    have him_neg : mneg ≤ -(z t).im := by linarith [hzt1_im]
    have him_t : 0 ≤ -(z t).im := hmneg_pos.le.trans him_neg
    have hcomb := cpow_comb_ge_of_nonpos hp0 hp1 hK hre_t him_t
    have hz_eq : z t = ((z t).re : ℂ) - ((-(z t).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [← hz_eq] at hcomb
    have hnorm_ge : mneg ≤ ‖z t‖ := by
      have habs : |(-(z t).im)| ≤ ‖z t‖ := by
        rw [abs_neg]; exact Complex.abs_im_le_norm (z t)
      rw [abs_of_nonneg him_t] at habs
      exact him_neg.trans habs
    have hrp : ‖z t‖ ^ (p - 1) ≤ mneg ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos hmneg_pos hnorm_ge (by linarith)
    have hlin_np : (z t).re + K * (z t).im ≤ 0 := by
      have h1 : (z t1).re + K * (z t1).im = 0 := by rw [hzt1_re, hzt1_im]; ring
      have h2 : v.re - K * y < 0 := by dsimp [y]; linarith [hLv]
      have h3 : 0 < u.re + K * u.im := by positivity
      have hprod : (t - t1) * ((v.re - K * y) - (u.re + K * u.im)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (by linarith)
      have hdiff : ((z t).re + K * (z t).im) - ((z t1).re + K * (z t1).im) =
          (t - t1) * ((v.re - K * y) - (u.re + K * u.im)) := by
        rw [hz_re, hz_im, hz_re, hz_im]; ring
      linarith
    calc
      mneg ^ (p - 1) * ((z t).re + K * (z t).im) ≤ ‖z t‖ ^ (p - 1) * ((z t).re + K * (z t).im) :=
        mul_le_mul_of_nonpos_right hrp hlin_np
      _ = ‖((z t).re : ℂ) - ((-(z t).im : ℝ) : ℂ) * Complex.I‖ ^ (p - 1) *
            ((z t).re - K * (-(z t).im)) := by rw [← hz_eq]; ring_nf
      _ ≤ φ t := by simpa [φ, ← hz_eq] using hcomb
  have hl0_cont : ContinuousOn (fun t : ℝ ↦ M ^ (p - 1) * ((z t).re + p * K * (z t).im))
      (Set.Icc 0 t0) := by
    refine continuousOn_const.mul ?_
    have heq : (fun t : ℝ ↦ (z t).re + p * K * (z t).im) =
        fun t ↦ (u.re + p * K * u.im) + (v.re - u.re - p * K * (u.im + y)) * t := by
      ext t; rw [hz_re, hz_im]; ring
    rw [heq]; exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hl1_cont : ContinuousOn (fun t : ℝ ↦ M ^ (p - 1) * ((z t).re + K * (z t).im))
      (Set.Icc t0 t1) := by
    refine continuousOn_const.mul ?_
    have heq : (fun t : ℝ ↦ (z t).re + K * (z t).im) =
        fun t ↦ (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t := by
      ext t; rw [hz_re, hz_im]; ring
    rw [heq]; exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hl2_cont : ContinuousOn (fun t : ℝ ↦ mneg ^ (p - 1) * ((z t).re + K * (z t).im))
      (Set.Icc t1 1) := by
    refine continuousOn_const.mul ?_
    have heq : (fun t : ℝ ↦ (z t).re + K * (z t).im) =
        fun t ↦ (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t := by
      ext t; rw [hz_re, hz_im]; ring
    rw [heq]; exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hi0 := intervalIntegral.integral_mono_on (μ := volume) ht0_pos.le
    (hl0_cont.intervalIntegrable_of_Icc (μ := volume) ht0_pos.le)
    ((hφ_cont.mono (Set.Icc_subset_Icc_right ht0_lt1.le)).intervalIntegrable_of_Icc
      (μ := volume) ht0_pos.le) hpt0
  have hi1 := intervalIntegral.integral_mono_on (μ := volume) ht0_lt_t1.le
    (hl1_cont.intervalIntegrable_of_Icc (μ := volume) ht0_lt_t1.le)
    ((hφ_cont.mono (Set.Icc_subset_Icc ht0_pos.le ht1_lt1.le)).intervalIntegrable_of_Icc
      (μ := volume) ht0_lt_t1.le) hpt1
  have hi2 := intervalIntegral.integral_mono_on (μ := volume) ht1_lt1.le
    (hl2_cont.intervalIntegrable_of_Icc (μ := volume) ht1_lt1.le)
    ((hφ_cont.mono (Set.Icc_subset_Icc_left (ht0_pos.trans ht0_lt_t1).le)).intervalIntegrable_of_Icc
      (μ := volume) ht1_lt1.le) hpt2
  have heval0 : ∫ t in (0 : ℝ)..t0, M ^ (p - 1) * ((z t).re + p * K * (z t).im) =
      M ^ (p - 1) * Pos0 := by
    rw [intervalIntegral.integral_const_mul]
    have heq : (fun t : ℝ ↦ (z t).re + p * K * (z t).im) =
        fun t ↦ (u.re + p * K * u.im) + (v.re - u.re - p * K * (u.im + y)) * t := by
      ext t; rw [hz_re, hz_im]; ring
    rw [heq, integral_affine_subinterval ht0_pos.le]
    congr 1
    dsimp [Pos0, t0, zstar]
    field_simp [show u.im + y ≠ 0 by linarith]; ring
  have heval1 : ∫ t in t0..t1, M ^ (p - 1) * ((z t).re + K * (z t).im) = M ^ (p - 1) * Pos1 := by
    rw [intervalIntegral.integral_const_mul]
    have heq : (fun t : ℝ ↦ (z t).re + K * (z t).im) =
        fun t ↦ (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t := by
      ext t; rw [hz_re, hz_im]; ring
    rw [heq, integral_affine_subinterval ht0_lt_t1.le]
    congr 1
    have h0 : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t0 = zstar := by
      have heq0 : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t0 =
          (z t0).re + K * (z t0).im := by rw [hz_re, hz_im]; ring
      rw [heq0, hzt0_eq]; simp
    have h1 : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t1 = 0 := by
      have heq1 : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t1 =
          (z t1).re + K * (z t1).im := by rw [hz_re, hz_im]; ring
      rw [heq1, hzt1_re, hzt1_im]; ring
    have ht10 : t1 - t0 = (y / (u.im + y)) * (zstar / D0) := by
      dsimp [t1, s0]; rw [h1t0]; ring
    have havg : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * ((t0 + t1) / 2) =
        zstar / 2 := by linarith
    calc
      (t1 - t0) * ((u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * (t0 + t1) / 2) =
          (t1 - t0) * ((u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * ((t0 + t1) / 2)) := by
        ring
      _ = ((y / (u.im + y)) * (zstar / D0)) * (zstar / 2) := by rw [ht10, havg]
      _ = Pos1 := by dsimp [Pos1]; field_simp [hD0_pos.ne', show u.im + y ≠ 0 by linarith]
  have heval2 : ∫ t in t1..1, mneg ^ (p - 1) * ((z t).re + K * (z t).im) =
      -(mneg ^ (p - 1) * Neg) := by
    rw [intervalIntegral.integral_const_mul]
    have heq : (fun t : ℝ ↦ (z t).re + K * (z t).im) =
        fun t ↦ (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t := by
      ext t; rw [hz_re, hz_im]; ring
    rw [heq, integral_affine_subinterval ht1_lt1.le]
    have h1 : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t1 = 0 := by
      have heq1 : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * t1 =
          (z t1).re + K * (z t1).im := by rw [hz_re, hz_im]; ring
      rw [heq1, hzt1_re, hzt1_im]; ring
    have h2 : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * 1 = -(K * y - v.re) := by
      ring
    have h1t1 : 1 - t1 = (y / (u.im + y)) * ((K * y - v.re) / D0) := by
      dsimp [t1]; rw [show 1 - (t0 + s0 * (1 - t0)) = (1 - s0) * (1 - t0) by ring, h1t0, h1s0]
      ring
    have havg : (u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * ((t1 + 1) / 2) =
        -(K * y - v.re) / 2 := by linarith
    have heval : (1 - t1) * ((u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * (t1 + 1) / 2) =
        -Neg := by
      calc
        (1 - t1) * ((u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * (t1 + 1) / 2) =
            (1 - t1) * ((u.re + K * u.im) + (v.re - u.re - K * (u.im + y)) * ((t1 + 1) / 2)) := by
          ring
        _ = ((y / (u.im + y)) * ((K * y - v.re) / D0)) * (-(K * y - v.re) / 2) := by
          rw [h1t1, havg]
        _ = -Neg := by dsimp [Neg]; field_simp [hD0_pos.ne', show u.im + y ≠ 0 by linarith]
    rw [heval]
    ring
  rw [heval0] at hi0
  rw [heval1] at hi1
  rw [heval2] at hi2
  change M ^ (p - 1) * (Pos0 + Pos1) - mneg ^ (p - 1) * Neg ≤
    (∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ))).re + K * (∫ t in (0 : ℝ)..1, ((z t) ^ (p : ℂ))).im
  linarith [hsum_eq, hsplit1, hsplit2, hi0, hi1, hi2]

lemma im_N_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℂ}
    (hu : u ∈ Metric.ball (1 : ℂ) 1) (huy : 0 ≤ u.im) :
    0 ≤ (∫ t in (0 : ℝ)..1, (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im := by
  have hcont := continuousOn_rayN_cpow hu p
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have him_eq : (∫ t in (0 : ℝ)..1,
      (t : ℂ) * ((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im =
      ∫ t in (0 : ℝ)..1, t * (((1 - (t : ℂ)) + (t : ℂ) * u) ^ (p : ℂ)).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.imCLM_apply]
  rw [him_eq]
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ mul_nonneg ht.1 ?_
  set w : ℂ := (1 - (t : ℂ)) + (t : ℂ) * u
  have hure := re_pos_of_mem_ball_one hu
  have hw_re : 0 < w.re := by
    simp only [w, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · norm_num
    · linarith [ht.2, mul_pos htp hure]
  have hw_im : 0 ≤ w.im := by
    simp only [w, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, sub_zero, zero_add, add_zero, zero_mul]
    exact mul_nonneg ht.1 huy
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have harg0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im
  have harg_pi : w.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))).2
  rw [cpow_im_eq hw_ne p]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg w) p)
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp0.le harg0) (by nlinarith [Real.pi_pos]))

end RayBoundary

end Papers.arxiv_2406_13328
