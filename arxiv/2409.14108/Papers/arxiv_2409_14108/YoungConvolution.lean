module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_14108.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Young's Convolution Inequality and Exponential Kernel Convolution Bounds

This module proves Young's convolution inequality on $\mathbb{R}$ for non-negative
$\mathbb{R}_{\ge 0}\cup\{\infty\}$-valued and real-valued functions, and derives the half-line
$L^p$ estimates for the forward and backward exponential convolution operators used in the proof of
Theorem 1 of `arXiv:2409.14108`.

## Main declarations

- `Papers.arxiv_2409_14108.lintegral_conv_eLpNorm_le`: Young's convolution inequality
  $\|K \star g\|_{L^p(\mathbb{R})} \le \|K\|_{L^r(\mathbb{R})} \|g\|_{L^q(\mathbb{R})}$ for
  measurable $K, g : \mathbb{R} \to \mathbb{R}_{\ge 0}\cup\{\infty\}$ with
  $1 \le q \le p \le \infty$ and $p^{-1} + 1 = q^{-1} + r^{-1}$.
- `Papers.arxiv_2409_14108.eLpNorm_real_conv_le`: real-valued Young's convolution inequality
  with a.e. integrability and `MemLp` membership.
- `Papers.arxiv_2409_14108.fwdExpConv`, `Papers.arxiv_2409_14108.bwdExpConv`: forward and
  backward exponential convolution operators on $[0, \infty)$.
- `Papers.arxiv_2409_14108.integrableOn_exp_mul_Ioi`,
  `Papers.arxiv_2409_14108.memLp_fwdExpConv`, `Papers.arxiv_2409_14108.eLpNorm_fwdExpConv_le`,
  `Papers.arxiv_2409_14108.memLp_bwdExpConv`, `Papers.arxiv_2409_14108.eLpNorm_bwdExpConv_le`:
  integrability, $L^p([0, \infty))$ membership, and $(\lambda r)^{-1/r}$ kernel bounds.

## Source correspondence

Corresponds to the convolution estimates in the proof of Theorem 1 (`\label{main:thm}`, equations
`(z1)` and `(z2)`) of `arXiv:2409.14108`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2409_14108

/-! ### 1. Young's convolution inequality for `ℝ≥0∞`-valued functions on `ℝ` -/

section ENNRealYoung

private lemma eLpNorm_ennreal_eq_lintegral_rpow {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm f p volume = (∫⁻ x : ℝ, f x ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]

private lemma eLpNorm_sub_left_ennreal {K : ℝ → ℝ≥0∞} (hK : Measurable K) (r : ℝ≥0∞) (t : ℝ) :
    eLpNorm (fun s : ℝ ↦ K (t - s)) r volume = eLpNorm K r volume :=
  eLpNorm_comp_measurePreserving hK.aestronglyMeasurable
    (Measure.measurePreserving_sub_left volume t)

private lemma holder_lintegral_mul_le {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hinv : r⁻¹ + q⁻¹ = 1) {u v : ℝ → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ s : ℝ, u s * v s ∂volume ≤ eLpNorm u r volume * eLpNorm v q volume := by
  rcases eq_or_ne q 1 with rfl | hq1
  · have hr_top : r = ∞ := by
      have h1 : r⁻¹ + 1 = 1 := by simpa using hinv
      have hr_inv0 : r⁻¹ = 0 := by
        by_contra hne
        have hpos : (0 : ℝ≥0∞) < r⁻¹ := pos_iff_ne_zero.mpr hne
        have hgt : (1 : ℝ≥0∞) < r⁻¹ + 1 := by
          simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hpos
        exact hgt.ne' h1
      exact ENNReal.inv_eq_zero.mp hr_inv0
    subst hr_top
    rw [eLpNorm_exponent_top hu.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    calc ∫⁻ s : ℝ, u s * v s ∂volume
        ≤ ∫⁻ s : ℝ, eLpNormEssSup u volume * v s ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume)] with s hs
          simp only [eNorm_eq_self] at hs
          gcongr
      _ = eLpNormEssSup u volume * ∫⁻ s : ℝ, v s ∂volume :=
          lintegral_const_mul _ hv
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hr1 : r = 1 := by
      have : r⁻¹ = 1 := by simpa using hinv
      exact ENNReal.inv_eq_one.mp this
    subst hr1
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
      eLpNorm_exponent_top hv.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    calc ∫⁻ s : ℝ, u s * v s ∂volume
        ≤ ∫⁻ s : ℝ, u s * eLpNormEssSup v volume ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume)] with s hs
          simp only [eNorm_eq_self] at hs
          gcongr
      _ = (∫⁻ s : ℝ, u s ∂volume) * eLpNormEssSup v volume :=
          lintegral_mul_const _ hu
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_gt1 : 1 < q.toReal := by
      have h1 : (1 : ℝ≥0∞) < q := lt_of_le_of_ne hq (Ne.symm hq1)
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr h1
    have hr_top : r ≠ ∞ := by
      rintro rfl
      have : q⁻¹ = 1 := by simpa using hinv
      exact hq1 (ENNReal.inv_eq_one.mp this)
    have hr1_ne : r ≠ 1 := by
      rintro rfl
      have h1 : 1 + q⁻¹ = 1 := by simpa using hinv
      have hq_inv0 : q⁻¹ = 0 := by
        by_contra hne
        have hpos : (0 : ℝ≥0∞) < q⁻¹ := pos_iff_ne_zero.mpr hne
        have hgt : (1 : ℝ≥0∞) < 1 + q⁻¹ := by
          simpa using ENNReal.add_lt_add_left ENNReal.one_ne_top hpos
        exact hgt.ne' h1
      exact hq_top (ENNReal.inv_eq_zero.mp hq_inv0)
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hr_gt1 : 1 < r.toReal := by
      have h1 : (1 : ℝ≥0∞) < r := lt_of_le_of_ne hr (Ne.symm hr1_ne)
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).mpr h1
    have hinv_real : (r.toReal)⁻¹ + (q.toReal)⁻¹ = 1 := by
      have h1 := congrArg ENNReal.toReal hinv
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hr0) (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h1
      exact h1
    have hconj : r.toReal.HolderConjugate q.toReal :=
      Real.holderConjugate_iff.mpr ⟨hr_gt1, hinv_real⟩
    rw [eLpNorm_ennreal_eq_lintegral_rpow hu hr0 hr_top,
      eLpNorm_ennreal_eq_lintegral_rpow hv hq0 hq_top]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hu.aemeasurable hv.aemeasurable

private lemma ennreal_rpow_factor_two (a : ℝ≥0∞) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂)
    (hsum : θ₁ + θ₂ = 1) :
    a ^ θ₁ * a ^ θ₂ = a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [hθ₁]
  rcases eq_or_ne a ∞ with rfl | hatop
  · rcases hθ₂.eq_or_lt with rfl | hθ₂_pos
    · simp [hθ₁]
    · simp [hθ₁, hθ₂_pos]
  rw [← ENNReal.rpow_add _ _ ha0 hatop, hsum, ENNReal.rpow_one]

private lemma ennreal_rpow_factor_three (a b : ℝ≥0∞) {r' q' θ₁ θ₂ θ₃ : ℝ}
    (hr' : 0 < r') (hq' : 0 < q') (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) (hθ₃ : 0 < θ₃)
    (hsum_r : r' * (θ₁ + θ₂) = 1) (hsum_q : q' * (θ₁ + θ₃) = 1) :
    a * b = (a ^ r' * b ^ q') ^ θ₁ * (a ^ r') ^ θ₂ * (b ^ q') ^ θ₃ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul, ENNReal.zero_rpow_of_pos hr', zero_mul, ENNReal.zero_rpow_of_pos hθ₁,
      zero_mul, zero_mul]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [mul_zero, ENNReal.zero_rpow_of_pos hq', mul_zero, ENNReal.zero_rpow_of_pos hθ₁,
      ENNReal.zero_rpow_of_pos hθ₃, zero_mul, mul_zero]
  rcases eq_or_ne a ∞ with rfl | hatop
  · have hbq : b ^ q' ≠ 0 := by simp [hb0, hq'.le]
    have hbq3 : (b ^ q') ^ θ₃ ≠ 0 := by simp [hbq, hθ₃.le]
    have hinf2 : ∞ ^ θ₂ ≠ 0 := by
      rcases hθ₂.eq_or_lt with rfl | hpos
      · simp
      · rw [ENNReal.top_rpow_of_pos hpos]; exact ENNReal.top_ne_zero
    rw [ENNReal.top_mul hb0, ENNReal.top_rpow_of_pos hr', ENNReal.top_mul hbq,
      ENNReal.top_rpow_of_pos hθ₁, ENNReal.top_mul hinf2, ENNReal.top_mul hbq3]
  rcases eq_or_ne b ∞ with rfl | hbtop
  · have har : a ^ r' ≠ 0 := by simp [ha0, hr'.le]
    have har2 : (a ^ r') ^ θ₂ ≠ 0 := by simp [har, hθ₂]
    rw [ENNReal.mul_top ha0, ENNReal.top_rpow_of_pos hq', ENNReal.mul_top har,
      ENNReal.top_rpow_of_pos hθ₁, ENNReal.top_rpow_of_pos hθ₃, ENNReal.top_mul har2,
      ENNReal.mul_top ENNReal.top_ne_zero]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  calc a * b = a ^ (1 : ℝ) * b ^ (1 : ℝ) := by simp
    _ = a ^ (r' * θ₁ + r' * θ₂) * b ^ (q' * θ₁ + q' * θ₃) := by
          rw [← mul_add, hsum_r, ← mul_add, hsum_q]
    _ = (a ^ (r' * θ₁) * a ^ (r' * θ₂)) * (b ^ (q' * θ₁) * b ^ (q' * θ₃)) := by
          rw [ENNReal.rpow_add _ _ ha0 hatop, ENNReal.rpow_add _ _ hb0 hbtop]
    _ = a ^ (r' * θ₁) * b ^ (q' * θ₁) * a ^ (r' * θ₂) * b ^ (q' * θ₃) := by ring

private lemma lintegral_conv_eLpNorm_le_eq_exp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g) :
    eLpNorm (fun t : ℝ ↦ ∫⁻ s : ℝ, K (t - s) * g s ∂volume) p volume ≤
      eLpNorm K 1 volume * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp'_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp'_pos : 0 < p.toReal := zero_lt_one.trans_le hp'_ge1
  let p' : ℝ := p.toReal
  have hC_meas : Measurable (fun t : ℝ ↦ ∫⁻ s : ℝ, K (t - s) * g s ∂volume) :=
    ((hK.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).lintegral_prod_right'
  rw [eLpNorm_ennreal_eq_lintegral_rpow hC_meas hp0 hp_top,
    eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable,
    eLpNorm_ennreal_eq_lintegral_rpow hg hp0 hp_top]
  simp only [eNorm_eq_self]
  let IK : ℝ≥0∞ := ∫⁻ u : ℝ, K u ∂volume
  let Ig : ℝ≥0∞ := ∫⁻ s : ℝ, g s ^ p' ∂volume
  have hIK_sub : ∀ s : ℝ, ∫⁻ t : ℝ, K (t - s) ∂volume = IK :=
    fun s ↦ lintegral_sub_right_eq_self K s
  have hIK_sub_l : ∀ t : ℝ, ∫⁻ s : ℝ, K (t - s) ∂volume = IK :=
    fun t ↦ lintegral_sub_left_eq_self K t
  rcases eq_or_ne IK 0 with hIK0 | hIK0
  · have hC0 : ∀ t : ℝ, ∫⁻ s : ℝ, K (t - s) * g s ∂volume = 0 := fun t ↦ by
      have hae : (fun s : ℝ ↦ K (t - s)) =ᵐ[volume] 0 :=
        (lintegral_eq_zero_iff (hK.comp (measurable_const.sub measurable_id))).mp
          ((hIK_sub_l t).trans hIK0)
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae] with s hs
      simp [hs]
    have hzero : (∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume) ^ (1 / p') = 0 := by
      simp_rw [hC0]
      rw [ENNReal.zero_rpow_of_pos hp'_pos, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp'_pos)]
    exact hzero.trans_le bot_le
  rcases eq_or_ne Ig 0 with hIg0 | hIg0
  · have hg0 : g =ᵐ[volume] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp'_pos.le hg.aemeasurable hIg0
    have hC0 : ∀ t : ℝ, ∫⁻ s : ℝ, K (t - s) * g s ∂volume = 0 := fun t ↦ by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hg0] with s hs
      simp [hs]
    have hzero : (∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume) ^ (1 / p') = 0 := by
      simp_rw [hC0]
      rw [ENNReal.zero_rpow_of_pos hp'_pos, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp'_pos)]
    exact hzero.trans_le bot_le
  rcases eq_or_ne IK ∞ with hIK_top | hIK_top
  · have hIg_pow_ne : Ig ^ (1 / p') ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      push Not
      exact ⟨fun h ↦ False.elim (hIg0 h), fun _ ↦ (one_div_pos.mpr hp'_pos).le⟩
    have htop : IK * Ig ^ (1 / p') = ∞ := by
      rw [hIK_top]
      exact ENNReal.top_mul hIg_pow_ne
    exact htop ▸ le_top
  rcases eq_or_ne Ig ∞ with hIg_top | hIg_top
  · have htop : IK * Ig ^ (1 / p') = ∞ := by
      rw [hIg_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp'_pos)]
      exact ENNReal.mul_top hIK0
    exact htop ▸ le_top
  let θ₁ : ℝ := 1 / p'
  let θ₂ : ℝ := 1 - 1 / p'
  have hθ₁ : 0 < θ₁ := one_div_pos.mpr hp'_pos
  have hθ₂ : 0 ≤ θ₂ := sub_nonneg.mpr (div_le_one_of_le₀ hp'_ge1 hp'_pos.le)
  have hθ_sum : θ₁ + θ₂ = 1 := add_sub_cancel _ _
  have hpt : ∀ t : ℝ,
      (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ≤
        (∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) * IK ^ (p' - 1) := by
    intro t
    have hprod : ∀ s : ℝ,
        K (t - s) * g s = (K (t - s) * g s ^ p') ^ θ₁ * K (t - s) ^ θ₂ := by
      intro s
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁.le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp'_pos.ne', ENNReal.rpow_one]
      calc K (t - s) * g s
          = (K (t - s) ^ θ₁ * K (t - s) ^ θ₂) * g s := by
            rw [ennreal_rpow_factor_two (K (t - s)) hθ₁ hθ₂ hθ_sum]
        _ = K (t - s) ^ θ₁ * g s * K (t - s) ^ θ₂ := by ring
    have hhol : ∫⁻ s : ℝ, K (t - s) * g s ∂volume ≤
        (∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) ^ θ₁ * IK ^ θ₂ := by
      calc ∫⁻ s : ℝ, K (t - s) * g s ∂volume
          = ∫⁻ s : ℝ, (K (t - s) * g s ^ p') ^ θ₁ * K (t - s) ^ θ₂ ∂volume := by
            simp_rw [hprod]
        _ ≤ (∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) ^ θ₁ *
              (∫⁻ s : ℝ, K (t - s) ∂volume) ^ θ₂ :=
            ENNReal.lintegral_mul_norm_pow_le
              ((hK.comp (measurable_const.sub measurable_id)).mul (hg.pow_const p')).aemeasurable
              (hK.comp (measurable_const.sub measurable_id)).aemeasurable hθ₁.le hθ₂ hθ_sum
        _ = (∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) ^ θ₁ * IK ^ θ₂ := by
            rw [hIK_sub_l t]
    calc (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p'
        ≤ ((∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) ^ θ₁ * IK ^ θ₂) ^ p' :=
          ENNReal.rpow_le_rpow hhol hp'_pos.le
      _ = (∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) ^ (θ₁ * p') * IK ^ (θ₂ * p') := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp'_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      _ = (∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) * IK ^ (p' - 1) := by
          have h1 : θ₁ * p' = 1 := one_div_mul_cancel hp'_pos.ne'
          have h2 : θ₂ * p' = p' - 1 := by
            dsimp [θ₂]; rw [sub_mul, one_mul, one_div_mul_cancel hp'_pos.ne']
          rw [h1, h2, ENNReal.rpow_one]
  have hint : ∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume ≤ IK ^ p' * Ig := by
    calc ∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume
        ≤ ∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume) * IK ^ (p' - 1) ∂volume :=
          lintegral_mono hpt
      _ = (∫⁻ t : ℝ, ∫⁻ s : ℝ, K (t - s) * g s ^ p' ∂volume ∂volume) * IK ^ (p' - 1) :=
          lintegral_mul_const _
            ((hK.comp (measurable_fst.sub measurable_snd)).mul
              (hg.pow_const p' |>.comp measurable_snd)).lintegral_prod_right'
      _ = (∫⁻ s : ℝ, ∫⁻ t : ℝ, K (t - s) * g s ^ p' ∂volume ∂volume) * IK ^ (p' - 1) := by
          rw [lintegral_lintegral_swap
            ((hK.comp (measurable_fst.sub measurable_snd)).mul
              (hg.pow_const p' |>.comp measurable_snd)).aemeasurable]
      _ = (∫⁻ s : ℝ, IK * g s ^ p' ∂volume) * IK ^ (p' - 1) := by
          congr 1
          refine lintegral_congr fun s ↦ ?_
          have h1 : (∫⁻ t : ℝ, K (t - s) * g s ^ p' ∂volume) =
              (∫⁻ t : ℝ, K (t - s) ∂volume) * g s ^ p' :=
            lintegral_mul_const (g s ^ p') (hK.comp (measurable_id.sub measurable_const))
          rw [h1, hIK_sub s]
      _ = (IK * Ig) * IK ^ (p' - 1) := by
          rw [lintegral_const_mul IK (hg.pow_const p')]
      _ = (IK ^ (1 : ℝ) * IK ^ (p' - 1)) * Ig := by
          rw [ENNReal.rpow_one]; ring
      _ = IK ^ p' * Ig := by
          rw [← ENNReal.rpow_add _ _ hIK0 hIK_top, add_sub_cancel]
  calc (∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume) ^ (1 / p')
      ≤ (IK ^ p' * Ig) ^ (1 / p') :=
        ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hp'_pos.le)
    _ = IK * Ig ^ (1 / p') := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp'_pos.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp'_pos.ne', ENNReal.rpow_one]

private lemma lintegral_conv_eLpNorm_le_lt {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q < p) (hp_top : p ≠ ∞)
    {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g) :
    eLpNorm (fun t : ℝ ↦ ∫⁻ s : ℝ, K (t - s) * g s ∂volume) p volume ≤
      eLpNorm K (youngExp p q) volume * eLpNorm g q volume := by
  let r : ℝ≥0∞ := youngExp p q
  have hr1 : 1 ≤ r := one_le_youngExp hqp.le
  have hr_top : r ≠ ∞ := by
    dsimp [r]
    rw [youngExp_eq_top_iff hq hqp.le]
    exact fun h ↦ hp_top h.1
  have hq_top : q ≠ ∞ := (lt_of_lt_of_le hqp le_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hq.trans hqp.le)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  let p' : ℝ := p.toReal
  let q' : ℝ := q.toReal
  let r' : ℝ := r.toReal
  have hp'_pos : 0 < p' := ENNReal.toReal_pos hp0 hp_top
  have hq'_pos : 0 < q' := ENNReal.toReal_pos hq0 hq_top
  have hr'_pos : 0 < r' := ENNReal.toReal_pos hr0 hr_top
  have hqp' : q' < p' := (ENNReal.toReal_lt_toReal hq_top hp_top).mpr hqp
  have hinv_real : 1 / r' + 1 / q' = 1 + 1 / p' := by
    have h1 := congrArg ENNReal.toReal (youngExp_inv_add_inv (p := p) hq)
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hr0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hp0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h1
    simpa only [one_div] using h1
  have hrp' : r' ≤ p' := by
    have hq'_ge1 : 1 ≤ q' := by
      have h1 : (1 : ℝ≥0∞).toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hq
      simpa only [ENNReal.toReal_one] using h1
    have h1 : 1 / p' ≤ 1 / r' := by
      have : 1 / q' ≤ 1 := div_le_one_of_le₀ hq'_ge1 hq'_pos.le
      linarith
    exact (one_div_le_one_div hp'_pos hr'_pos).mp h1
  have hC_meas : Measurable (fun t : ℝ ↦ ∫⁻ s : ℝ, K (t - s) * g s ∂volume) :=
    ((hK.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).lintegral_prod_right'
  rw [eLpNorm_ennreal_eq_lintegral_rpow hC_meas hp0 hp_top,
    eLpNorm_ennreal_eq_lintegral_rpow hK hr0 hr_top,
    eLpNorm_ennreal_eq_lintegral_rpow hg hq0 hq_top]
  let IK : ℝ≥0∞ := ∫⁻ u : ℝ, K u ^ r' ∂volume
  let Ig : ℝ≥0∞ := ∫⁻ s : ℝ, g s ^ q' ∂volume
  have hIK_sub : ∀ s : ℝ, ∫⁻ t : ℝ, K (t - s) ^ r' ∂volume = IK :=
    fun s ↦ lintegral_sub_right_eq_self (fun u ↦ K u ^ r') s
  have hIK_sub_l : ∀ t : ℝ, ∫⁻ s : ℝ, K (t - s) ^ r' ∂volume = IK :=
    fun t ↦ lintegral_sub_left_eq_self (fun u ↦ K u ^ r') t
  rcases eq_or_ne IK 0 with hIK0 | hIK0
  · have hC0 : ∀ t : ℝ, ∫⁻ s : ℝ, K (t - s) * g s ∂volume = 0 := fun t ↦ by
      have hae : (fun s : ℝ ↦ K (t - s) ^ r') =ᵐ[volume] 0 :=
        (lintegral_eq_zero_iff ((hK.pow_const r').comp (measurable_const.sub measurable_id))).mp
          ((hIK_sub_l t).trans hIK0)
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae] with s hs
      have hKs : K (t - s) = 0 := by
        rcases ENNReal.rpow_eq_zero_iff.mp hs with ⟨h1, _⟩ | ⟨_, hneg⟩
        · exact h1
        · linarith
      simp [hKs]
    have hzero : (∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume) ^ (1 / p') = 0 := by
      simp_rw [hC0]
      rw [ENNReal.zero_rpow_of_pos hp'_pos, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp'_pos)]
    exact hzero.trans_le bot_le
  rcases eq_or_ne Ig 0 with hIg0 | hIg0
  · have hg0 : g =ᵐ[volume] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hq'_pos.le hg.aemeasurable hIg0
    have hC0 : ∀ t : ℝ, ∫⁻ s : ℝ, K (t - s) * g s ∂volume = 0 := fun t ↦ by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hg0] with s hs
      simp [hs]
    have hzero : (∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume) ^ (1 / p') = 0 := by
      simp_rw [hC0]
      rw [ENNReal.zero_rpow_of_pos hp'_pos, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp'_pos)]
    exact hzero.trans_le bot_le
  rcases eq_or_ne IK ∞ with hIK_top | hIK_top
  · have htop : IK ^ (1 / r') * Ig ^ (1 / q') = ∞ := by
      rw [hIK_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr'_pos)]
      exact ENNReal.top_mul (by simp [hIg0, hq'_pos.le])
    exact htop ▸ le_top
  rcases eq_or_ne Ig ∞ with hIg_top | hIg_top
  · have htop : IK ^ (1 / r') * Ig ^ (1 / q') = ∞ := by
      rw [hIg_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq'_pos)]
      exact ENNReal.mul_top (by simp [hIK0, hr'_pos.le])
    exact htop ▸ le_top
  let θ₁ : ℝ := 1 / p'
  let θ₂ : ℝ := 1 / r' - 1 / p'
  let θ₃ : ℝ := 1 / q' - 1 / p'
  have hθ₁ : 0 < θ₁ := one_div_pos.mpr hp'_pos
  have hθ₂ : 0 ≤ θ₂ := sub_nonneg.mpr ((one_div_le_one_div hp'_pos hr'_pos).mpr hrp')
  have hθ₃ : 0 < θ₃ := sub_pos.mpr ((one_div_lt_one_div hp'_pos hq'_pos).mpr hqp')
  have hθ_sum : θ₁ + θ₂ + θ₃ = 1 := by dsimp [θ₁, θ₂, θ₃]; linarith
  have hsum_r : r' * (θ₁ + θ₂) = 1 := by
    have : θ₁ + θ₂ = 1 / r' := by dsimp [θ₁, θ₂]; ring
    rw [this, mul_one_div_cancel hr'_pos.ne']
  have hsum_q : q' * (θ₁ + θ₃) = 1 := by
    have : θ₁ + θ₃ = 1 / q' := by dsimp [θ₁, θ₃]; ring
    rw [this, mul_one_div_cancel hq'_pos.ne']
  have hpt : ∀ t : ℝ,
      (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ≤
        (∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) * IK ^ (p' * θ₂) * Ig ^ (p' * θ₃) := by
    intro t
    let f3 : Fin 3 → ℝ → ℝ≥0∞ := ![
      fun s ↦ K (t - s) ^ r' * g s ^ q',
      fun s ↦ K (t - s) ^ r',
      fun s ↦ g s ^ q']
    let w3 : Fin 3 → ℝ := ![θ₁, θ₂, θ₃]
    have hprod : ∀ s : ℝ, K (t - s) * g s = ∏ i ∈ Finset.univ, f3 i s ^ w3 i := by
      intro s
      rw [Fin.prod_univ_three]
      exact ennreal_rpow_factor_three (K (t - s)) (g s) hr'_pos hq'_pos
        hθ₁ hθ₂ hθ₃ hsum_r hsum_q
    have hhol : ∫⁻ s : ℝ, K (t - s) * g s ∂volume ≤
        (∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) ^ θ₁ * IK ^ θ₂ * Ig ^ θ₃ := by
      calc ∫⁻ s : ℝ, K (t - s) * g s ∂volume
          = ∫⁻ s : ℝ, ∏ i ∈ Finset.univ, f3 i s ^ w3 i ∂volume := by simp_rw [hprod]
        _ ≤ ∏ i ∈ Finset.univ, (∫⁻ s : ℝ, f3 i s ∂volume) ^ w3 i := by
            refine ENNReal.lintegral_prod_norm_pow_le Finset.univ ?_ ?_ ?_
            · intro i _
              fin_cases i
              · exact (((hK.pow_const r').comp (measurable_const.sub measurable_id)).mul
                  (hg.pow_const q')).aemeasurable
              · exact ((hK.pow_const r').comp (measurable_const.sub measurable_id)).aemeasurable
              · exact (hg.pow_const q').aemeasurable
            · simp [w3, Fin.sum_univ_three, hθ_sum]
            · intro i _
              fin_cases i <;> simp [w3, hθ₁.le, hθ₂, hθ₃.le]
        _ = (∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) ^ θ₁ *
              (∫⁻ s : ℝ, K (t - s) ^ r' ∂volume) ^ θ₂ * (∫⁻ s : ℝ, g s ^ q' ∂volume) ^ θ₃ := by
            simp [f3, w3, Fin.prod_univ_three, mul_assoc]
        _ = (∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) ^ θ₁ * IK ^ θ₂ * Ig ^ θ₃ := by
            rw [hIK_sub_l t]
    calc (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p'
        ≤ ((∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) ^ θ₁ * IK ^ θ₂ * Ig ^ θ₃) ^ p' :=
          ENNReal.rpow_le_rpow hhol hp'_pos.le
      _ = (∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) ^ (θ₁ * p') *
            IK ^ (θ₂ * p') * Ig ^ (θ₃ * p') := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp'_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp'_pos.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      _ = (∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) * IK ^ (p' * θ₂) * Ig ^ (p' * θ₃) := by
          have h1 : θ₁ * p' = 1 := one_div_mul_cancel hp'_pos.ne'
          rw [h1, ENNReal.rpow_one, mul_comm θ₂ p', mul_comm θ₃ p']
  have hint : ∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume ≤
      IK ^ (p' / r') * Ig ^ (p' / q') := by
    have hmeas_prod : Measurable (fun z : ℝ × ℝ ↦ K (z.1 - z.2) ^ r' * g z.2 ^ q') :=
      ((hK.pow_const r').comp (measurable_fst.sub measurable_snd)).mul
        ((hg.pow_const q').comp measurable_snd)
    calc ∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume
        ≤ ∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) *
            IK ^ (p' * θ₂) * Ig ^ (p' * θ₃) ∂volume :=
          lintegral_mono hpt
      _ = (∫⁻ t : ℝ, ∫⁻ s : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume ∂volume) *
            (IK ^ (p' * θ₂) * Ig ^ (p' * θ₃)) := by
          simp_rw [mul_assoc]
          exact lintegral_mul_const _ hmeas_prod.lintegral_prod_right'
      _ = (∫⁻ s : ℝ, ∫⁻ t : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume ∂volume) *
            (IK ^ (p' * θ₂) * Ig ^ (p' * θ₃)) := by
          rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      _ = (∫⁻ s : ℝ, IK * g s ^ q' ∂volume) * (IK ^ (p' * θ₂) * Ig ^ (p' * θ₃)) := by
          congr 1
          refine lintegral_congr fun s ↦ ?_
          have h1 : (∫⁻ t : ℝ, K (t - s) ^ r' * g s ^ q' ∂volume) =
              (∫⁻ t : ℝ, K (t - s) ^ r' ∂volume) * g s ^ q' :=
            lintegral_mul_const (g s ^ q')
              ((hK.pow_const r').comp (measurable_id.sub measurable_const))
          rw [h1, hIK_sub s]
      _ = (IK * Ig) * (IK ^ (p' * θ₂) * Ig ^ (p' * θ₃)) := by
          rw [lintegral_const_mul IK (hg.pow_const q')]
      _ = (IK ^ (1 : ℝ) * IK ^ (p' * θ₂)) * (Ig ^ (1 : ℝ) * Ig ^ (p' * θ₃)) := by
          rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
      _ = IK ^ (1 + p' * θ₂) * Ig ^ (1 + p' * θ₃) := by
          rw [← ENNReal.rpow_add _ _ hIK0 hIK_top, ← ENNReal.rpow_add _ _ hIg0 hIg_top]
      _ = IK ^ (p' / r') * Ig ^ (p' / q') := by
          have h1 : 1 + p' * θ₂ = p' / r' := by
            dsimp [θ₂]
            rw [mul_sub, mul_one_div, mul_one_div_cancel hp'_pos.ne', add_sub_cancel]
          have h2 : 1 + p' * θ₃ = p' / q' := by
            dsimp [θ₃]
            rw [mul_sub, mul_one_div, mul_one_div_cancel hp'_pos.ne', add_sub_cancel]
          rw [h1, h2]
  calc (∫⁻ t : ℝ, (∫⁻ s : ℝ, K (t - s) * g s ∂volume) ^ p' ∂volume) ^ (1 / p')
      ≤ (IK ^ (p' / r') * Ig ^ (p' / q')) ^ (1 / p') :=
        ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hp'_pos.le)
    _ = IK ^ (1 / r') * Ig ^ (1 / q') := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp'_pos.le),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have h1 : p' / r' * (1 / p') = 1 / r' := by field_simp
        have h2 : p' / q' * (1 / p') = 1 / q' := by field_simp
        rw [h1, h2]

/-- **Young's convolution inequality** on `ℝ` for measurable `ℝ≥0∞`-valued functions: if
`1 ≤ q ≤ p ≤ ∞` and `r = youngExp p q` (so `r⁻¹ + q⁻¹ = 1 + p⁻¹`), then
`‖K ⋆ g‖_{L^p(ℝ)} ≤ ‖K‖_{L^r(ℝ)} ‖g‖_{L^q(ℝ)}`. -/
theorem lintegral_conv_eLpNorm_le {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g) :
    eLpNorm (fun t : ℝ ↦ ∫⁻ s : ℝ, K (t - s) * g s ∂volume) p volume ≤
      eLpNorm K (youngExp p q) volume * eLpNorm g q volume := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · let r : ℝ≥0∞ := youngExp ∞ q
    have hr1 : 1 ≤ r := one_le_youngExp hqp
    have hinv : r⁻¹ + q⁻¹ = 1 := by
      simpa using youngExp_inv_add_inv (p := ∞) hq
    have hC_meas : Measurable (fun t : ℝ ↦ ∫⁻ s : ℝ, K (t - s) * g s ∂volume) :=
      ((hK.comp (measurable_fst.sub measurable_snd)).mul
        (hg.comp measurable_snd)).lintegral_prod_right'
    rw [eLpNorm_exponent_top hC_meas.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun t : ℝ ↦ ?_)
    calc ∫⁻ s : ℝ, K (t - s) * g s ∂volume
        ≤ eLpNorm (fun s : ℝ ↦ K (t - s)) r volume * eLpNorm g q volume :=
          holder_lintegral_mul_le hq hr1 hinv
            (hK.comp (measurable_const.sub measurable_id)) hg
      _ = eLpNorm K r volume * eLpNorm g q volume := by
          rw [eLpNorm_sub_left_ennreal hK r t]
  · rcases eq_or_lt_of_le hqp with rfl | hqp_lt
    · have hr_eq : youngExp q q = 1 := by
        rw [youngExp_def]
        have hq_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq).ne'
        rw [ENNReal.add_sub_cancel_right hq_top, inv_one]
      rw [hr_eq]
      exact lintegral_conv_eLpNorm_le_eq_exp hq hp_top hK hg
    · exact lintegral_conv_eLpNorm_le_lt hq hqp_lt hp_top hK hg

end ENNRealYoung

/-! ### 2. Real-valued Young's convolution inequality on `ℝ` -/

section RealYoung

private lemma ae_lintegral_lt_top_of_eLpNorm_lt_top {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hfin : eLpNorm f p volume < ∞) :
    ∀ᵐ t ∂volume, f t < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hfin
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with t ht
    simp only [eNorm_eq_self] at ht
    exact lt_of_le_of_lt ht hfin
  · rw [eLpNorm_ennreal_eq_lintegral_rpow hf hp0 hp_top] at hfin
    have hp'_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hint_lt : ∫⁻ t : ℝ, f t ^ p.toReal ∂volume < ∞ := by
      have h1 : ((∫⁻ t : ℝ, f t ^ p.toReal ∂volume) ^ (1 / p.toReal)) ^ p.toReal < ∞ ^ p.toReal :=
        ENNReal.rpow_lt_rpow hfin hp'_pos
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'_pos.ne', ENNReal.rpow_one,
        ENNReal.top_rpow_of_pos hp'_pos] at h1
      exact h1
    filter_upwards [ae_lt_top (hf.pow_const p.toReal) hint_lt.ne] with t ht
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos hp'_pos] at ht
    exact lt_irrefl ∞ ht

/-- **Young's convolution inequality** on `ℝ` for non-negative measurable real-valued functions:
if `1 ≤ q ≤ p ≤ ∞`, `K ∈ L^r(ℝ)` with `r = youngExp p q`, and `g ∈ L^q(ℝ)`, then
`s ↦ K(t - s) g(s)` is integrable for a.e. `t ∈ ℝ`, `t ↦ ∫ s, K(t - s) g(s) ds` belongs to
`L^p(ℝ)`, and `‖K ⋆ g‖_{L^p(ℝ)} ≤ ‖K‖_{L^r(ℝ)} ‖g‖_{L^q(ℝ)}`. -/
theorem eLpNorm_real_conv_le {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {K g : ℝ → ℝ} (hK_meas : Measurable K) (hg_meas : Measurable g)
    (hK_nonneg : 0 ≤ K) (hg_nonneg : 0 ≤ g)
    (hK_mem : MemLp K (youngExp p q) volume) (hg_mem : MemLp g q volume) :
    (∀ᵐ t ∂volume, Integrable (fun s : ℝ ↦ K (t - s) * g s) volume) ∧
      MemLp (fun t : ℝ ↦ ∫ s : ℝ, K (t - s) * g s) p volume ∧
      eLpNorm (fun t : ℝ ↦ ∫ s : ℝ, K (t - s) * g s) p volume ≤
        eLpNorm K (youngExp p q) volume * eLpNorm g q volume := by
  set r : ℝ≥0∞ := youngExp p q
  let Kₑ : ℝ → ℝ≥0∞ := ENNReal.ofReal ∘ K
  let gₑ : ℝ → ℝ≥0∞ := ENNReal.ofReal ∘ g
  have hKₑ_meas : Measurable Kₑ := ENNReal.measurable_ofReal.comp hK_meas
  have hgₑ_meas : Measurable gₑ := ENNReal.measurable_ofReal.comp hg_meas
  have hKₑ_norm : eLpNorm Kₑ r volume = eLpNorm K r volume :=
    eLpNorm_ofReal K (Filter.Eventually.of_forall hK_nonneg)
  have hgₑ_norm : eLpNorm gₑ q volume = eLpNorm g q volume :=
    eLpNorm_ofReal g (Filter.Eventually.of_forall hg_nonneg)
  let Cₑ : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s : ℝ, Kₑ (t - s) * gₑ s ∂volume
  have hCₑ_meas : Measurable Cₑ :=
    ((hKₑ_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hgₑ_meas.comp measurable_snd)).lintegral_prod_right'
  have hCₑ_le : eLpNorm Cₑ p volume ≤ eLpNorm K r volume * eLpNorm g q volume := by
    rw [← hKₑ_norm, ← hgₑ_norm]
    exact lintegral_conv_eLpNorm_le hq hqp hKₑ_meas hgₑ_meas
  have hCₑ_fin : eLpNorm Cₑ p volume < ∞ :=
    lt_of_le_of_lt hCₑ_le (ENNReal.mul_lt_top hK_mem.eLpNorm_lt_top hg_mem.eLpNorm_lt_top)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hq.trans hqp)).ne'
  have hae_fin : ∀ᵐ t ∂volume, Cₑ t < ∞ :=
    ae_lintegral_lt_top_of_eLpNorm_lt_top hCₑ_meas hp0 hCₑ_fin
  have hae_int : ∀ᵐ t ∂volume, Integrable (fun s : ℝ ↦ K (t - s) * g s) volume := by
    filter_upwards [hae_fin] with t ht
    refine ⟨((hK_meas.comp (measurable_const.sub measurable_id)).mul hg_meas).aestronglyMeasurable,
      ?_⟩
    have h_enorm : (fun s : ℝ ↦ ‖K (t - s) * g s‖ₑ) = fun s : ℝ ↦ Kₑ (t - s) * gₑ s := by
      ext s
      rw [Real.eNorm_eq_ofReal (mul_nonneg (hK_nonneg _) (hg_nonneg _)),
        ENNReal.ofReal_mul (hK_nonneg _)]
      rfl
    rw [hasFiniteIntegral_def, h_enorm]
    exact ht
  let convReal : ℝ → ℝ := fun t ↦ ∫ s : ℝ, K (t - s) * g s
  have hae_enorm : ∀ᵐ t ∂volume, ‖convReal t‖ₑ = Cₑ t := by
    filter_upwards [hae_int] with t ht
    have hnonneg : ∀ s : ℝ, 0 ≤ K (t - s) * g s := fun s ↦ mul_nonneg (hK_nonneg _) (hg_nonneg _)
    rw [Real.eNorm_eq_ofReal (integral_nonneg hnonneg),
      ofReal_integral_eq_lintegral_ofReal ht (Filter.Eventually.of_forall hnonneg)]
    refine lintegral_congr fun s ↦ ?_
    rw [ENNReal.ofReal_mul (hK_nonneg _)]
    rfl
  have hconv_meas : AEStronglyMeasurable convReal volume :=
    AEStronglyMeasurable.integral_prod_right'
      ((hK_meas.comp (measurable_fst.sub measurable_snd)).mul
        (hg_meas.comp measurable_snd)).aestronglyMeasurable
  have hconv_norm : eLpNorm convReal p volume = eLpNorm Cₑ p volume :=
    eLpNorm_congr_eNorm_ae hconv_meas hCₑ_meas.aestronglyMeasurable <| by
      filter_upwards [hae_enorm] with t ht
      simpa only [eNorm_eq_self] using ht
  have hconv_le : eLpNorm convReal p volume ≤ eLpNorm K r volume * eLpNorm g q volume := by
    rw [hconv_norm]
    exact hCₑ_le
  have hconv_mem : MemLp convReal p volume :=
    lt_of_le_of_lt hconv_le
      (ENNReal.mul_lt_top hK_mem.eLpNorm_lt_top hg_mem.eLpNorm_lt_top)
  exact ⟨hae_int, hconv_mem, hconv_le⟩

end RealYoung

/-! ### 3. Half-line forward and backward exponential kernel convolutions -/

section ExponentialConvolutions

/-- Forward exponential convolution `t ↦ ∫_{0}^{t} e^{-λ(t - s)} h(s) ds`. -/
noncomputable def fwdExpConv (lam : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * h s

lemma fwdExpConv_def (lam : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    fwdExpConv lam h t = ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * h s := rfl

/-- Backward exponential convolution `t ↦ ∫_{t}^{∞} e^{-λ(s - t)} h(s) ds`. -/
noncomputable def bwdExpConv (lam : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (-lam * (s - t)) * h s

lemma bwdExpConv_def (lam : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    bwdExpConv lam h t = ∫ s in Ioi t, Real.exp (-lam * (s - t)) * h s := rfl

lemma fwdExpConv_nonneg (lam : ℝ) {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fwdExpConv lam h t := by
  rw [fwdExpConv_def, intervalIntegral.integral_of_le ht]
  refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
  exact mul_nonneg (Real.exp_pos _).le (hh_nonneg s hs.1.le)

lemma bwdExpConv_nonneg (lam : ℝ) {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ bwdExpConv lam h t := by
  rw [bwdExpConv_def]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
  exact mul_nonneg (Real.exp_pos _).le (hh_nonneg s (ht.trans hs.le))

/-- For every `t ≥ 0`, `s ↦ e^{-λ(s - t)} h(s)` is integrable on `(t, ∞)` whenever `λ > 0` and
`h ∈ L^q([0, ∞))` (`1 ≤ q ≤ ∞`). -/
theorem integrableOn_exp_mul_Ioi {lam : ℝ} (hlam : 0 < lam) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {h : ℝ → ℝ} (hh_mem : MemLp h q halfLineVol) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * (s - t)) * h s) (Ioi t) volume := by
  have hsub : Ioi t ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht.trans hs.le
  have hh_sub : MemLp h q (volume.restrict (Ioi t)) :=
    hh_mem.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hexp_meas : Measurable (fun s : ℝ ↦ Real.exp (-lam * (s - t))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.sub measurable_const))
  have h_meas : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-lam * (s - t)) * h s)
      (volume.restrict (Ioi t)) :=
    hexp_meas.aestronglyMeasurable.mul hh_sub.aestronglyMeasurable
  refine ⟨h_meas, ?_⟩
  let b : ℝ → ℝ := fun u ↦ if 0 ≤ u then Real.exp (-lam * u) else 0
  have hb_meas : Measurable b :=
    Measurable.ite measurableSet_Ici
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      measurable_const
  let c₀ : ℝ → ℝ := hh_sub.aestronglyMeasurable.mk h
  have hc₀_meas : Measurable c₀ := hh_sub.aestronglyMeasurable.measurable_mk
  have hc₀_ae : h =ᵐ[volume.restrict (Ioi t)] c₀ := hh_sub.aestronglyMeasurable.ae_eq_mk
  let c : ℝ → ℝ := Set.indicator (Ioi t) c₀
  have hc_meas : Measurable c := hc₀_meas.indicator measurableSet_Ioi
  have hc_norm : eLpNorm c q volume = eLpNorm h q (volume.restrict (Ioi t)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet]
    exact eLpNorm_congr_ae hc₀_ae.symm
  set r₀ : ℝ≥0∞ := youngExp ∞ q
  have hr₀_ge1 : 1 ≤ r₀ := one_le_youngExp le_top
  have hinv : r₀⁻¹ + q⁻¹ = 1 := by
    simpa using youngExp_inv_add_inv (p := ∞) hq
  have hb_norm : eLpNorm b r₀ volume = ENNReal.ofReal (expKernelNorm lam r₀) :=
    eLpNorm_exp_Ici_eq hlam hr₀_ge1
  have hb_inv_norm : eLpNorm (fun s : ℝ ↦ b (s - t)) r₀ volume = eLpNorm b r₀ volume :=
    eLpNorm_comp_measurePreserving hb_meas.aestronglyMeasurable
      (measurePreserving_sub_right volume t)
  have h_lint : ∫⁻ s in Ioi t, ‖Real.exp (-lam * (s - t)) * h s‖ₑ ∂volume ≤
      eLpNorm b r₀ volume * eLpNorm h q (volume.restrict (Ioi t)) := by
    calc ∫⁻ s in Ioi t, ‖Real.exp (-lam * (s - t)) * h s‖ₑ ∂volume
        = ∫⁻ s in Ioi t, ENNReal.ofReal (b (s - t)) * ‖c₀ s‖ₑ ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hc₀_ae, ae_restrict_mem measurableSet_Ioi] with s hs hst
          have hst0 : 0 ≤ s - t := sub_nonneg.mpr hst.le
          have hbs : b (s - t) = Real.exp (-lam * (s - t)) := by simp [b, hst0]
          rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.exp_pos _).le, hbs, hs]
      _ = ∫⁻ s : ℝ, ENNReal.ofReal (b (s - t)) * ‖c s‖ₑ ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun s ↦ ?_
          by_cases hst : s ∈ Ioi t <;> simp [c, hst]
      _ ≤ eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (b (s - t))) r₀ volume *
            eLpNorm (fun s : ℝ ↦ ‖c s‖ₑ) q volume :=
          holder_lintegral_mul_le hq hr₀_ge1 hinv
            (ENNReal.measurable_ofReal.comp (hb_meas.comp (measurable_id.sub measurable_const)))
            hc_meas.eNorm
      _ = eLpNorm (fun s : ℝ ↦ b (s - t)) r₀ volume * eLpNorm c q volume := by
          have h1 : (fun s : ℝ ↦ ENNReal.ofReal (b (s - t))) =
              ENNReal.ofReal ∘ (fun s : ℝ ↦ b (s - t)) := rfl
          rw [h1, eLpNorm_ofReal _ (Filter.Eventually.of_forall fun s ↦ by
                dsimp [b]; split_ifs <;> positivity),
            eLpNorm_eNorm c hc_meas.aestronglyMeasurable]
      _ = eLpNorm b r₀ volume * eLpNorm h q (volume.restrict (Ioi t)) := by
          rw [hb_inv_norm, hc_norm]
  rw [hasFiniteIntegral_def]
  refine lt_of_le_of_lt h_lint (ENNReal.mul_lt_top ?_ hh_sub.eLpNorm_lt_top)
  rw [hb_norm]
  exact ENNReal.ofReal_lt_top

private lemma exists_measurable_nonneg_indicator_Ici {q : ℝ≥0∞} {h : ℝ → ℝ}
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (hh_mem : MemLp h q halfLineVol) :
    ∃ c : ℝ → ℝ, Measurable c ∧ 0 ≤ c ∧ c =ᵐ[volume] Set.indicator (Ici (0 : ℝ)) h ∧
      MemLp c q volume ∧ eLpNorm c q volume = eLpNorm h q halfLineVol := by
  have hh_ind : MemLp (Set.indicator (Ici (0 : ℝ)) h) q volume :=
    memLp_halfLineVol_iff_indicator.mp hh_mem
  let c₀ : ℝ → ℝ := hh_ind.aestronglyMeasurable.mk (Set.indicator (Ici (0 : ℝ)) h)
  have hc₀_meas : Measurable c₀ := hh_ind.aestronglyMeasurable.measurable_mk
  have hc₀_ae : Set.indicator (Ici (0 : ℝ)) h =ᵐ[volume] c₀ := hh_ind.aestronglyMeasurable.ae_eq_mk
  let c : ℝ → ℝ := Set.indicator (Ici (0 : ℝ)) (fun s ↦ max (c₀ s) 0)
  have hc_meas : Measurable c := (hc₀_meas.max measurable_const).indicator measurableSet_Ici
  have hc_nonneg : 0 ≤ c := fun s ↦ by
    dsimp [c]
    by_cases hs : s ∈ Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hs]
      exact le_max_right _ _
    · rw [Set.indicator_of_notMem hs]
  have hc_ae : c =ᵐ[volume] Set.indicator (Ici (0 : ℝ)) h := by
    filter_upwards [hc₀_ae] with s hs
    dsimp [c]
    by_cases hmem : s ∈ Ici (0 : ℝ)
    · simp only [Set.indicator_of_mem hmem] at hs ⊢
      rw [← hs, max_eq_left (hh_nonneg s hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hc_mem : MemLp c q volume := hh_ind.ae_eq hc_ae.symm
  have hc_norm : eLpNorm c q volume = eLpNorm h q halfLineVol := by
    rw [eLpNorm_congr_ae hc_ae, eLpNorm_indicator_Ici_eq]
  exact ⟨c, hc_meas, hc_nonneg, hc_ae, hc_mem, hc_norm⟩

private lemma fwdExpConv_memLp_and_bound {lam : ℝ} (hlam : 0 < lam) {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    (hh_mem : MemLp h q halfLineVol) :
    MemLp (fwdExpConv lam h) p halfLineVol ∧
      eLpNorm (fwdExpConv lam h) p halfLineVol ≤
        ENNReal.ofReal (expKernelNorm lam (youngExp p q)) * eLpNorm h q halfLineVol := by
  let r : ℝ≥0∞ := youngExp p q
  have hr1 : 1 ≤ r := one_le_youngExp hqp
  let b : ℝ → ℝ := fun u ↦ if 0 ≤ u then Real.exp (-lam * u) else 0
  have hb_meas : Measurable b :=
    Measurable.ite measurableSet_Ici
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      measurable_const
  have hb_nonneg : 0 ≤ b := fun u ↦ by dsimp [b]; split_ifs <;> positivity
  have hb_norm : eLpNorm b r volume = ENNReal.ofReal (expKernelNorm lam r) :=
    eLpNorm_exp_Ici_eq hlam hr1
  have hb_mem : MemLp b r volume := by
    change eLpNorm b r volume < ∞
    rw [hb_norm]
    exact ENNReal.ofReal_lt_top
  obtain ⟨c, hc_meas, hc_nonneg, hc_ae, hc_mem, hc_norm⟩ :=
    exists_measurable_nonneg_indicator_Ici hh_nonneg hh_mem
  obtain ⟨_, hbc_mem, hbc_le⟩ :=
    eLpNorm_real_conv_le hq hqp hb_meas hc_meas hb_nonneg hc_nonneg hb_mem hc_mem
  let bc : ℝ → ℝ := fun t ↦ ∫ s : ℝ, b (t - s) * c s
  have h_eqOn : EqOn (fwdExpConv lam h) bc (Ici (0 : ℝ)) := by
    intro t ht
    rw [fwdExpConv_def, intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [hc_ae, h0] with s hs hs0
    by_cases hmem : s ∈ Ioc (0 : ℝ) t
    · have hs_nonneg : 0 ≤ s := hmem.1.le
      have hts_nonneg : 0 ≤ t - s := sub_nonneg.mpr hmem.2
      have hbs : b (t - s) = Real.exp (-lam * (t - s)) := by simp [b, hts_nonneg]
      have hcs : c s = h s := by
        simpa [Set.indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs_nonneg)] using hs
      rw [Set.indicator_of_mem hmem, hbs, hcs]
    · rw [Set.indicator_of_notMem hmem]
      rcases lt_or_ge t s with hts | hst
      · have hbs : b (t - s) = 0 := by simp [b, not_le.mpr (sub_neg.mpr hts)]
        simp [hbs]
      · have hs_le0 : s ≤ 0 := by
          by_contra hs_gt
          exact hmem ⟨not_le.mp hs_gt, hst⟩
        have hs_lt0 : s < 0 := lt_of_le_of_ne hs_le0 (by simpa using hs0)
        have hcs : c s = 0 := by
          simpa [Set.indicator_of_notMem (show s ∉ Ici (0 : ℝ) from not_le.mpr hs_lt0)] using hs
        simp [hcs]
  have hae_half : fwdExpConv lam h =ᵐ[halfLineVol] bc :=
    ae_restrict_of_forall_mem measurableSet_Ici h_eqOn
  have hmem_half : MemLp (fwdExpConv lam h) p halfLineVol :=
    (hbc_mem.restrict (Ici (0 : ℝ))).ae_eq hae_half.symm
  have hnorm_le : eLpNorm (fwdExpConv lam h) p halfLineVol ≤
      ENNReal.ofReal (expKernelNorm lam r) * eLpNorm h q halfLineVol := by
    calc eLpNorm (fwdExpConv lam h) p halfLineVol
        = eLpNorm bc p halfLineVol := eLpNorm_congr_ae hae_half
      _ ≤ eLpNorm bc p volume := eLpNorm_mono_measure bc Measure.restrict_le_self
      _ ≤ eLpNorm b r volume * eLpNorm c q volume := hbc_le
      _ = ENNReal.ofReal (expKernelNorm lam r) * eLpNorm h q halfLineVol := by
          rw [hb_norm, hc_norm]
  exact ⟨hmem_half, hnorm_le⟩

/-- For `λ > 0`, `1 ≤ q ≤ p ≤ ∞`, and non-negative `h ∈ L^q([0, ∞))`, the forward exponential
convolution `t ↦ ∫_{0}^{t} e^{-λ(t - s)} h(s) ds` lies in `L^p([0, ∞))`. -/
theorem memLp_fwdExpConv {lam : ℝ} (hlam : 0 < lam) {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (hh_mem : MemLp h q halfLineVol) :
    MemLp (fwdExpConv lam h) p halfLineVol :=
  (fwdExpConv_memLp_and_bound hlam hq hqp hh_nonneg hh_mem).1

/-- For `λ > 0`, `1 ≤ q ≤ p ≤ ∞`, and non-negative `h ∈ L^q([0, ∞))`,
`‖fwdExpConv λ h‖_{L^p([0, ∞))} ≤ (λ r)^{-1/r} ‖h‖_{L^q([0, ∞))}` with `r = youngExp p q`. -/
theorem eLpNorm_fwdExpConv_le {lam : ℝ} (hlam : 0 < lam) {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (hh_mem : MemLp h q halfLineVol) :
    eLpNorm (fwdExpConv lam h) p halfLineVol ≤
      ENNReal.ofReal (expKernelNorm lam (youngExp p q)) * eLpNorm h q halfLineVol :=
  (fwdExpConv_memLp_and_bound hlam hq hqp hh_nonneg hh_mem).2

private lemma bwdExpConv_memLp_and_bound {lam : ℝ} (hlam : 0 < lam) {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    (hh_mem : MemLp h q halfLineVol) :
    MemLp (bwdExpConv lam h) p halfLineVol ∧
      eLpNorm (bwdExpConv lam h) p halfLineVol ≤
        ENNReal.ofReal (expKernelNorm lam (youngExp p q)) * eLpNorm h q halfLineVol := by
  let r : ℝ≥0∞ := youngExp p q
  have hr1 : 1 ≤ r := one_le_youngExp hqp
  let b_bar : ℝ → ℝ := fun u ↦ if u ≤ 0 then Real.exp (lam * u) else 0
  have hb_bar_meas : Measurable b_bar :=
    Measurable.ite measurableSet_Iic
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      measurable_const
  have hb_bar_nonneg : 0 ≤ b_bar := fun u ↦ by dsimp [b_bar]; split_ifs <;> positivity
  have hb_bar_norm : eLpNorm b_bar r volume = ENNReal.ofReal (expKernelNorm lam r) :=
    eLpNorm_exp_Iic_eq hlam hr1
  have hb_bar_mem : MemLp b_bar r volume := by
    change eLpNorm b_bar r volume < ∞
    rw [hb_bar_norm]
    exact ENNReal.ofReal_lt_top
  obtain ⟨c, hc_meas, hc_nonneg, hc_ae, hc_mem, hc_norm⟩ :=
    exists_measurable_nonneg_indicator_Ici hh_nonneg hh_mem
  obtain ⟨_, hbc_mem, hbc_le⟩ :=
    eLpNorm_real_conv_le hq hqp hb_bar_meas hc_meas hb_bar_nonneg hc_nonneg hb_bar_mem hc_mem
  let bc_bar : ℝ → ℝ := fun t ↦ ∫ s : ℝ, b_bar (t - s) * c s
  have h_eqOn : EqOn (bwdExpConv lam h) bc_bar (Ici (0 : ℝ)) := by
    intro t ht
    rw [bwdExpConv_def, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have ht_sing : ({t} : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [hc_ae, ht_sing] with s hs hst_ne
    by_cases hmem : s ∈ Ioi t
    · have hts_nonpos : t - s ≤ 0 := sub_nonpos.mpr hmem.le
      have hs_nonneg : 0 ≤ s := ht.trans hmem.le
      have hbs : b_bar (t - s) = Real.exp (-lam * (s - t)) := by
        simp only [b_bar, hts_nonpos, ↓reduceIte]
        congr 1; ring
      have hcs : c s = h s := by
        simpa [Set.indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs_nonneg)] using hs
      rw [Set.indicator_of_mem hmem, hbs, hcs]
    · rw [Set.indicator_of_notMem hmem]
      have hst_le : s ≤ t := not_lt.mp hmem
      have hst_lt : s < t := lt_of_le_of_ne hst_le (by simpa using hst_ne)
      have hbs : b_bar (t - s) = 0 := by simp [b_bar, not_le.mpr (sub_pos.mpr hst_lt)]
      simp [hbs]
  have hae_half : bwdExpConv lam h =ᵐ[halfLineVol] bc_bar :=
    ae_restrict_of_forall_mem measurableSet_Ici h_eqOn
  have hmem_half : MemLp (bwdExpConv lam h) p halfLineVol :=
    (hbc_mem.restrict (Ici (0 : ℝ))).ae_eq hae_half.symm
  have hnorm_le : eLpNorm (bwdExpConv lam h) p halfLineVol ≤
      ENNReal.ofReal (expKernelNorm lam r) * eLpNorm h q halfLineVol := by
    calc eLpNorm (bwdExpConv lam h) p halfLineVol
        = eLpNorm bc_bar p halfLineVol := eLpNorm_congr_ae hae_half
      _ ≤ eLpNorm bc_bar p volume := eLpNorm_mono_measure bc_bar Measure.restrict_le_self
      _ ≤ eLpNorm b_bar r volume * eLpNorm c q volume := hbc_le
      _ = ENNReal.ofReal (expKernelNorm lam r) * eLpNorm h q halfLineVol := by
          rw [hb_bar_norm, hc_norm]
  exact ⟨hmem_half, hnorm_le⟩

/-- For `λ > 0`, `1 ≤ q ≤ p ≤ ∞`, and non-negative `h ∈ L^q([0, ∞))`, the backward exponential
convolution `t ↦ ∫_{t}^{∞} e^{-λ(s - t)} h(s) ds` lies in `L^p([0, ∞))`. -/
theorem memLp_bwdExpConv {lam : ℝ} (hlam : 0 < lam) {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (hh_mem : MemLp h q halfLineVol) :
    MemLp (bwdExpConv lam h) p halfLineVol :=
  (bwdExpConv_memLp_and_bound hlam hq hqp hh_nonneg hh_mem).1

/-- For `λ > 0`, `1 ≤ q ≤ p ≤ ∞`, and non-negative `h ∈ L^q([0, ∞))`,
`‖bwdExpConv λ h‖_{L^p([0, ∞))} ≤ (λ r)^{-1/r} ‖h‖_{L^q([0, ∞))}` with `r = youngExp p q`. -/
theorem eLpNorm_bwdExpConv_le {lam : ℝ} (hlam : 0 < lam) {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {h : ℝ → ℝ} (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (hh_mem : MemLp h q halfLineVol) :
    eLpNorm (bwdExpConv lam h) p halfLineVol ≤
      ENNReal.ofReal (expKernelNorm lam (youngExp p q)) * eLpNorm h q halfLineVol :=
  (bwdExpConv_memLp_and_bound hlam hq hqp hh_nonneg hh_mem).2

end ExponentialConvolutions

end Papers.arxiv_2409_14108
