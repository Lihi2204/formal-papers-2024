module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.DeconvKernel

import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Asymptotic Mellin Constants and Kernel Integral Limits

This module proves positivity and ordering of the asymptotic Mellin constants $C_1 \le C_2$ under
`AssumptionB1`, together with the asymptotic $\liminf$ and $\limsup$ kernel integral limits at
continuity points $x > 0$ of $f_Y$ (Section 5.1, Lemma 1, `\label{lem1}`, lines 420–437).

## Main declarations

- `Papers.«arxiv-2403.13410».mellinLowerConst_pos_and_le_mellinUpperConst`: $0 < C_1 \le C_2$
  from `AssumptionB1`.
- `Papers.«arxiv-2403.13410».lemma1_asymptotic_kernel_integral`: asymptotic $\liminf$ and
  $\limsup$ limits of $b_n^{-1} \int_0^\infty \phi_n((\ln x - \ln y)/b_n) f_Y(y)\,dy$
  (`\label{lem1}`).

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 5.1 (`\label{lem1}`,
  lines 420–437 and 440–618).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open scoped Topology

section KernelAsymptotics

/-- Under `AssumptionB1`, the asymptotic Mellin constants satisfy $0 < C_1 \le C_2$. -/
lemma mellinLowerConst_pos_and_le_mellinUpperConst {g : ℝ → ℝ} {κ c C D : ℝ}
    (hB1 : AssumptionB1 g κ c C D) :
    0 < mellinLowerConst g κ ∧ mellinLowerConst g κ ≤ mellinUpperConst g κ := by
  let S_inf : ℝ → ℝ := fun u ↦ sInf {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}
  let S_sup : ℝ → ℝ := fun u ↦ sSup {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}
  have h_pt_ub : ∀ p : ℝ, ‖mellinOne g p‖ * |p| ^ κ ≤ C := fun p ↦ by
    calc ‖mellinOne g p‖ * |p| ^ κ
        ≤ (C * (1 + |p|) ^ (-κ)) * |p| ^ κ :=
          mul_le_mul_of_nonneg_right (hB1.hg_upper p) (Real.rpow_nonneg (abs_nonneg p) κ)
      _ = C * ((1 + |p|) ^ (-κ) * |p| ^ κ) := by ring
      _ ≤ C * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (hB1.hc.le.trans hB1.hcC)
          rw [Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
          exact Real.rpow_le_rpow (abs_nonneg p) (by linarith) hB1.hκ.le
      _ = C := mul_one C
  have h_bdd_above : ∀ u : ℝ,
      BddAbove {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ} :=
    fun u ↦ ⟨C, fun r ⟨p, _, hr⟩ ↦ hr ▸ h_pt_ub p⟩
  have h_bdd_below : ∀ u : ℝ,
      BddBelow {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ} :=
    fun u ↦ ⟨0, fun r ⟨p, _, hr⟩ ↦ hr ▸ by positivity⟩
  have h_nonempty : ∀ u : ℝ,
      {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}.Nonempty :=
    fun u ↦ ⟨‖mellinOne g (max u 0)‖ * |max u 0| ^ κ, max u 0,
      (le_max_left u 0).trans (le_abs_self _), rfl⟩
  have h_lower_u1 : ∀ u : ℝ, 1 ≤ u → c * (2 : ℝ) ^ (-κ) ≤ S_inf u := by
    intro u hu
    refine le_csInf (h_nonempty u) ?_
    rintro r ⟨p, hp, rfl⟩
    have hp1 : 1 ≤ |p| := hu.trans hp
    calc c * (2 : ℝ) ^ (-κ)
        ≤ c * (1 + |p|) ^ (-κ) * |p| ^ κ := by
          have h1 : (2 * |p|) ^ (-κ) ≤ (1 + |p|) ^ (-κ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [hB1.hκ])
          rw [Real.mul_rpow (by norm_num) (abs_nonneg p)] at h1
          have h2 : (2 : ℝ) ^ (-κ) ≤ (1 + |p|) ^ (-κ) * |p| ^ κ := by
            calc (2 : ℝ) ^ (-κ) = ((2 : ℝ) ^ (-κ) * |p| ^ (-κ)) * |p| ^ κ := by
                  rw [mul_assoc, ← Real.rpow_add (by positivity)]; simp
              _ ≤ (1 + |p|) ^ (-κ) * |p| ^ κ :=
                  mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg p) κ)
          nlinarith [hB1.hc]
      _ ≤ ‖mellinOne g p‖ * |p| ^ κ :=
          mul_le_mul_of_nonneg_right (hB1.hg_lower p) (Real.rpow_nonneg (abs_nonneg p) κ)
  have hS_inf_le_sup : ∀ u : ℝ, S_inf u ≤ S_sup u := fun u ↦ by
    obtain ⟨r, hr⟩ := h_nonempty u
    exact (csInf_le (h_bdd_below u) hr).trans (le_csSup (h_bdd_above u) hr)
  have hS_inf_bdd_above : atTop.IsBoundedUnder (· ≤ ·) S_inf :=
    ⟨C, Filter.eventually_atTop.mpr ⟨1, fun u _ ↦
      (hS_inf_le_sup u).trans (csSup_le (h_nonempty u) fun r ⟨p, _, hr⟩ ↦ hr ▸ h_pt_ub p)⟩⟩
  have hS_inf_bdd_below : atTop.IsBoundedUnder (· ≥ ·) S_inf :=
    ⟨c * (2 : ℝ) ^ (-κ), Filter.eventually_atTop.mpr ⟨1, h_lower_u1⟩⟩
  have hS_sup_bdd_above : atTop.IsBoundedUnder (· ≤ ·) S_sup :=
    ⟨C, Filter.eventually_atTop.mpr ⟨1, fun u _ ↦
      csSup_le (h_nonempty u) fun r ⟨p, _, hr⟩ ↦ hr ▸ h_pt_ub p⟩⟩
  have hpos : 0 < mellinLowerConst g κ := by
    have hle : c * (2 : ℝ) ^ (-κ) ≤ mellinLowerConst g κ := by
      rw [mellinLowerConst_def]
      exact le_liminf_of_le hS_inf_bdd_above.isCoboundedUnder_ge
        (Filter.eventually_atTop.mpr ⟨1, h_lower_u1⟩)
    have : 0 < c * (2 : ℝ) ^ (-κ) := mul_pos hB1.hc (by positivity)
    linarith
  have hle : mellinLowerConst g κ ≤ mellinUpperConst g κ := by
    rw [mellinLowerConst_def, mellinUpperConst_def]
    exact liminf_le_limsup_of_frequently_le
      (Filter.Eventually.of_forall hS_inf_le_sup).frequently
      hS_inf_bdd_below hS_sup_bdd_above
  exact ⟨hpos, hle⟩

private lemma integrable_scaled_deconvIntegrand_sq {K g : ℝ → ℝ} {m : ℕ} {κ c C D b : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D) (hb : 0 < b) :
    Integrable (fun p : ℝ ↦
      ‖(b : ℂ) ^ (κ : ℂ) * kernelFourier K p / starRingEnd ℂ (mellinOne g (p / b))‖ ^ 2)
      volume := by
  have hc_pos : 0 < c := hB1.hc
  have hκ_nn : 0 ≤ κ := hB1.hκ.le
  refine ((integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul
    (c⁻¹ ^ 2 * (max 1 (b⁻¹) ^ κ) ^ 2 * (b ^ κ) ^ 2)).mono' ?_ ?_
  · have hcont : Continuous (fun p : ℝ ↦
        ‖(b : ℂ) ^ (κ : ℂ) * kernelFourier K p /
          starRingEnd ℂ (mellinOne g (p / b))‖ ^ 2) := by
      have hg_ne : ∀ p : ℝ, starRingEnd ℂ (mellinOne g (p / b)) ≠ 0 := fun p ↦
        (map_ne_zero (starRingEnd ℂ)).mpr (mellinOne_ne_zero_of_assumptionB1 hB1 (p / b))
      have hkf := continuous_kernelFourier (integrable_kernel_of_assumptionA hA)
      have hmg : Continuous (fun p : ℝ ↦ starRingEnd ℂ (mellinOne g (p / b))) :=
        Complex.continuous_conj.comp
          (hB1.hg_diff.continuous.comp (continuous_id.div_const b))
      exact ((continuous_const.mul hkf).div hmg hg_ne).norm.pow 2
    exact hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_div, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hb, Complex.ofReal_re,
      Complex.norm_conj, div_eq_mul_inv, mul_pow, mul_pow]
    have hlow := hB1.hg_lower (p / b)
    rw [Real.rpow_neg (by positivity)] at hlow
    have hinv : ‖mellinOne g (p / b)‖⁻¹ ≤ c⁻¹ * (1 + |p / b|) ^ κ := by
      have hg_pos := norm_pos_iff.mpr (mellinOne_ne_zero_of_assumptionB1 hB1 (p / b))
      rw [inv_le_comm₀ hg_pos (by positivity)]
      calc (c⁻¹ * (1 + |p / b|) ^ κ)⁻¹ = c * ((1 + |p / b|) ^ κ)⁻¹ := by
            rw [mul_inv, inv_inv]
        _ ≤ ‖mellinOne g (p / b)‖ := hlow
    have hpb : 1 + |p / b| ≤ max 1 (b⁻¹) * (1 + |p|) := by
      rw [abs_div, abs_of_pos hb, div_eq_mul_inv]
      rcases le_or_gt 1 b with h1' | h1'
      · have hp1 : |p| * b⁻¹ ≤ |p| :=
          mul_le_of_le_one_right (abs_nonneg p) ((inv_le_one₀ hb).mpr h1')
        have h1m : 1 + |p| ≤ max 1 (b⁻¹) * (1 + |p|) :=
          le_mul_of_one_le_left (by positivity) (le_max_left 1 _)
        linarith
      · have hbinv : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr h1'.le
        calc 1 + |p| * b⁻¹ ≤ b⁻¹ + |p| * b⁻¹ := by linarith
          _ = b⁻¹ * (1 + |p|) := by ring
          _ ≤ max 1 (b⁻¹) * (1 + |p|) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hrpow : ((1 + |p / b|) ^ κ) ^ 2 ≤ (max 1 (b⁻¹) ^ κ) ^ 2 * (1 + |p|) ^ (2 * κ) := by
      calc ((1 + |p / b|) ^ κ) ^ 2 = (1 + |p / b|) ^ (2 * κ) := by
            rw [sq, ← Real.rpow_add (by positivity)]; congr 1; ring
        _ ≤ (max 1 (b⁻¹) * (1 + |p|)) ^ (2 * κ) :=
            Real.rpow_le_rpow (by positivity) hpb (by positivity)
        _ = max 1 (b⁻¹) ^ (2 * κ) * (1 + |p|) ^ (2 * κ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (max 1 (b⁻¹) ^ κ) ^ 2 * (1 + |p|) ^ (2 * κ) := by
            rw [sq, ← Real.rpow_add (by positivity)]; congr 2; ring
    have hinv2 : (‖mellinOne g (p / b)‖⁻¹) ^ 2 ≤
        c⁻¹ ^ 2 * (max 1 (b⁻¹) ^ κ) ^ 2 * (1 + |p|) ^ (2 * κ) := by
      calc (‖mellinOne g (p / b)‖⁻¹) ^ 2 ≤ (c⁻¹ * (1 + |p / b|) ^ κ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv 2
        _ = c⁻¹ ^ 2 * ((1 + |p / b|) ^ κ) ^ 2 := by ring
        _ ≤ c⁻¹ ^ 2 * ((max 1 (b⁻¹) ^ κ) ^ 2 * (1 + |p|) ^ (2 * κ)) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = _ := by ring
    calc ((b ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2) * (‖mellinOne g (p / b)‖⁻¹) ^ 2
        ≤ ((b ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2) *
            (c⁻¹ ^ 2 * (max 1 (b⁻¹) ^ κ) ^ 2 * (1 + |p|) ^ (2 * κ)) := by gcongr
      _ = (c⁻¹ ^ 2 * (max 1 (b⁻¹) ^ κ) ^ 2 * (b ^ κ) ^ 2) *
            ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by ring

private lemma tendsto_integral_indicator_kernelFourier {K : ℝ → ℝ} {m : ℕ} {κ U₁ : ℝ}
    (hA : AssumptionA K m κ) (hU₁_pos : 0 < U₁) {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n)
    (hb_tendsto : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ p : ℝ, Set.indicator {p : ℝ | U₁ * b n ≤ |p|}
      (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) p) atTop
      (𝓝 (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) := by
  have hκ_pos : 0 < κ := hA.hκ
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)
    (Filter.Eventually.of_forall fun n ↦
      (hA.hKft_L2.indicator
        (measurableSet_le measurable_const continuous_abs.measurable)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun p ↦ by
      have hnn : 0 ≤ |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2 := by positivity
      have hpos : 0 ≤ Set.indicator {p : ℝ | U₁ * b n ≤ |p|}
          (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) p :=
        Set.indicator_apply_nonneg fun _ ↦ hnn
      rw [Real.norm_of_nonneg hpos]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hnn))
    hA.hKft_L2 (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp0 : p = 0
  · subst hp0
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
    have hnot : (0 : ℝ) ∉ {p : ℝ | U₁ * b n ≤ |p|} := by
      simp only [Set.mem_ofPred_eq, abs_zero, not_le]; exact mul_pos hU₁_pos (hb_pos n)
    have hκ2_ne : 2 * κ ≠ 0 := by positivity
    rw [Set.indicator_of_notMem hnot, abs_zero, Real.zero_rpow hκ2_ne, zero_mul]
  · have hp_pos : 0 < |p| := abs_pos.mpr hp0
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hb_tendsto) (|p| / U₁) (div_pos hp_pos hU₁_pos)
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
    have hbn_lt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hb_pos n)] at hbn_lt
    have hmem : U₁ * b n ≤ |p| := by
      have := (lt_div_iff₀' hU₁_pos).mp hbn_lt
      linarith
    exact Set.indicator_of_mem hmem _

private lemma tendsto_integral_inner_indicator_kernelFourier_zero {K : ℝ → ℝ} {m : ℕ}
    {κ c U₁ : ℝ} (hA : AssumptionA K m κ) (hc : 0 < c) (hU₁_pos : 0 < U₁)
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ p : ℝ, Set.indicator {p : ℝ | |p| < U₁ * b n}
      (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) p) atTop (𝓝 0) := by
  have hκ_pos : 0 < κ := hA.hκ
  have hdom : Integrable (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2))
      volume :=
    (integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul (c⁻¹ ^ 2)
  have hne0 : ∀ᵐ p : ℝ ∂volume, p ≠ 0 := by
    rw [ae_iff]
    simp
  have h0_int : (∫ _ : ℝ, (0 : ℝ)) = 0 := integral_zero ℝ ℝ
  rw [← h0_int]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2))
    (Filter.Eventually.of_forall fun n ↦
      (hdom.indicator
        (measurableSet_lt continuous_abs.measurable measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun p ↦ by
      have hnn : 0 ≤ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by positivity
      have hpos : 0 ≤ Set.indicator {p : ℝ | |p| < U₁ * b n}
          (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) p :=
        Set.indicator_apply_nonneg fun _ ↦ hnn
      rw [Real.norm_of_nonneg hpos]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hnn))
    hdom ?_
  filter_upwards [hne0] with p hp0
  have hp_pos : 0 < |p| := abs_pos.mpr hp0
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hb_tendsto) (|p| / U₁) (div_pos hp_pos hU₁_pos)
  refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
  have hbn_lt := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (hb_pos n)] at hbn_lt
  have hnot : p ∉ {p : ℝ | |p| < U₁ * b n} := by
    simp only [Set.mem_ofPred_eq, not_lt]
    have := (lt_div_iff₀' hU₁_pos).mp hbn_lt
    linarith
  exact Set.indicator_of_notMem hnot _

private lemma liminf_I_spec_ge {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hC₂_pos : 0 < mellinUpperConst g κ)
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hI_bdd_le : atTop.IsBoundedUnder (· ≤ ·) fun n : ℕ ↦
      ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2) :
    (mellinUpperConst g κ ^ 2)⁻¹ * (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) ≤
      liminf (fun n : ℕ ↦ ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2) atTop := by
  let I_spec : ℕ → ℝ := fun n ↦
    ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
      starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2
  let C₂ : ℝ := mellinUpperConst g κ
  let K_int : ℝ := ∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
  have hK_int_nn : 0 ≤ K_int := integral_nonneg fun _ ↦ by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ε', hε'_pos, hε'_lt⟩ : ∃ ε' : ℝ, 0 < ε' ∧
      (C₂ ^ 2)⁻¹ * K_int ≤ ((C₂ + ε') ^ 2)⁻¹ * K_int + ε := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ((C₂ + t) ^ 2)⁻¹ * K_int) 0 := by
      have hne : (C₂ + 0) ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp hcont ε hε
    refine ⟨δ' / 2, by positivity, ?_⟩
    have hdist := hδ' (show dist (δ' / 2) 0 < δ' by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq, add_zero, abs_lt] at hdist
    linarith [hdist.2]
  let S_sup : ℝ → ℝ := fun u ↦ sSup {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}
  have hS_sup_bdd : atTop.IsBoundedUnder (· ≤ ·) S_sup :=
    ⟨C, Filter.eventually_atTop.mpr ⟨1, fun u _ ↦ by
      have hne : {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}.Nonempty :=
        ⟨‖mellinOne g (max u 0)‖ * |max u 0| ^ κ, max u 0,
          (le_max_left u 0).trans (le_abs_self _), rfl⟩
      refine csSup_le hne ?_
      rintro r ⟨p, _, rfl⟩
      calc ‖mellinOne g p‖ * |p| ^ κ
          ≤ C * (1 + |p|) ^ (-κ) * |p| ^ κ :=
            mul_le_mul_of_nonneg_right (hB1.hg_upper p) (by positivity)
        _ ≤ C * 1 := by
            rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hB1.hc.le.trans hB1.hcC)
            rw [Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
            exact Real.rpow_le_rpow (abs_nonneg p) (by linarith) hB1.hκ.le
        _ = C := mul_one C⟩⟩
  have hlt_sup : limsup S_sup atTop < C₂ + ε' := by
    change limsup S_sup atTop < mellinUpperConst g κ + ε'
    rw [mellinUpperConst_def]
    exact lt_add_of_pos_right _ hε'_pos
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (eventually_lt_of_limsup_lt hlt_sup hS_sup_bdd)
  let U₁ : ℝ := max U 1
  have hU₁_pos : 0 < U₁ := by positivity
  have h_tail_lim := tendsto_integral_indicator_kernelFourier hA hU₁_pos hb_pos hb_tendsto
  have h_low_n : ∀ n : ℕ,
      ((C₂ + ε') ^ 2)⁻¹ * (∫ p : ℝ, Set.indicator {p : ℝ | U₁ * b n ≤ |p|}
        (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) p) ≤ I_spec n := by
    intro n
    have hbn_pos := hb_pos n
    rw [← integral_const_mul]
    refine integral_mono
      ((hA.hKft_L2.indicator
        (measurableSet_le measurable_const continuous_abs.measurable)).const_mul _)
      (integrable_scaled_deconvIntegrand_sq hA hB1 hbn_pos)
      fun p ↦ ?_
    by_cases hp : U₁ * b n ≤ |p|
    · rw [Set.indicator_of_mem hp]
      have hpb_ge : U ≤ |p / b n| := by
        rw [abs_div, abs_of_pos hbn_pos]
        exact (le_max_left U 1).trans ((le_div_iff₀ hbn_pos).mpr hp)
      have hg_sup : ‖mellinOne g (p / b n)‖ * |p / b n| ^ κ ≤ C₂ + ε' := by
        have hlt := hU U le_rfl
        have hmem : ‖mellinOne g (p / b n)‖ * |p / b n| ^ κ ∈
            {r : ℝ | ∃ q : ℝ, U ≤ |q| ∧ r = ‖mellinOne g q‖ * |q| ^ κ} :=
          ⟨p / b n, hpb_ge, rfl⟩
        have hbdd : BddAbove {r : ℝ | ∃ q : ℝ, U ≤ |q| ∧ r = ‖mellinOne g q‖ * |q| ^ κ} := by
          refine ⟨C, ?_⟩
          rintro r ⟨q, _, rfl⟩
          calc ‖mellinOne g q‖ * |q| ^ κ ≤ C * (1 + |q|) ^ (-κ) * |q| ^ κ :=
                mul_le_mul_of_nonneg_right (hB1.hg_upper q) (by positivity)
            _ ≤ C * 1 := by
                rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hB1.hc.le.trans hB1.hcC)
                rw [Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
                exact Real.rpow_le_rpow (abs_nonneg q) (by linarith) hB1.hκ.le
            _ = C := mul_one C
        exact (le_csSup hbdd hmem).trans hlt.le
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hbn_pos, Complex.ofReal_re,
        Complex.norm_conj, div_pow, mul_pow]
      have hg_ne : ‖mellinOne g (p / b n)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (mellinOne_ne_zero_of_assumptionB1 hB1 (p / b n))
      have hpb_pow : |p / b n| ^ (2 * κ) = |p| ^ (2 * κ) * ((b n) ^ κ)⁻¹ ^ 2 := by
        rw [abs_div, abs_of_pos hbn_pos, div_eq_mul_inv,
          Real.mul_rpow (abs_nonneg p) (by positivity), Real.inv_rpow hbn_pos.le]
        congr 1
        rw [sq, ← mul_inv, ← Real.rpow_add hbn_pos]
        congr 2; ring
      have hsq_g : (‖mellinOne g (p / b n)‖ * |p / b n| ^ κ) ^ 2 ≤ (C₂ + ε') ^ 2 :=
        pow_le_pow_left₀ (by positivity) hg_sup 2
      rw [mul_pow, show (|p / b n| ^ κ) ^ 2 = |p / b n| ^ (2 * κ) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
          mul_comm], hpb_pow] at hsq_g
      have hden_pos : 0 < ‖mellinOne g (p / b n)‖ ^ 2 := sq_pos_of_ne_zero hg_ne
      have hden2_pos : 0 < (C₂ + ε') ^ 2 := by positivity
      rw [inv_mul_eq_div, div_le_div_iff₀ hden2_pos hden_pos]
      have hb_ne : (b n) ^ κ ≠ 0 := by positivity
      calc |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2 * ‖mellinOne g (p / b n)‖ ^ 2
          = (‖mellinOne g (p / b n)‖ ^ 2 * (|p| ^ (2 * κ) * ((b n) ^ κ)⁻¹ ^ 2)) *
              (((b n) ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2) := by
            field_simp [hb_ne]
        _ ≤ (C₂ + ε') ^ 2 * (((b n) ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_g (by positivity)
        _ = (((b n) ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2) * (C₂ + ε') ^ 2 := by ring
    · rw [Set.indicator_of_notMem hp, mul_zero]; positivity
  have h_liminf_ge : ((C₂ + ε') ^ 2)⁻¹ * K_int ≤ liminf I_spec atTop := by
    have h_lhs_tendsto := h_tail_lim.const_mul (((C₂ + ε') ^ 2)⁻¹)
    rw [← h_lhs_tendsto.liminf_eq]
    exact liminf_le_liminf (Filter.Eventually.of_forall h_low_n)
      h_lhs_tendsto.isBoundedUnder_ge hI_bdd_le.isCoboundedUnder_ge
  linarith

private lemma limsup_I_spec_le {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hC₁_pos : 0 < mellinLowerConst g κ)
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hI_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) fun n : ℕ ↦
      ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2) :
    limsup (fun n : ℕ ↦ ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
      starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2) atTop ≤
      (mellinLowerConst g κ ^ 2)⁻¹ * (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
  let I_spec : ℕ → ℝ := fun n ↦
    ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
      starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2
  let C₁ : ℝ := mellinLowerConst g κ
  let K_int : ℝ := ∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
  let J_spec : ℝ := ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
  have hK_int_nn : 0 ≤ K_int := integral_nonneg fun _ ↦ by positivity
  have hJ_spec_nn : 0 ≤ J_spec := integral_nonneg fun _ ↦ by positivity
  have hc_pos : 0 < c := hB1.hc
  have hb_ev_le1 : ∀ᶠ n : ℕ in atTop, b n ≤ 1 := hb_tendsto.eventually (Iic_mem_nhds zero_lt_one)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ε', hε'_pos, hε'_lt_C₁, hε'_bound⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' < C₁ ∧
      ((C₁ - ε') ^ 2)⁻¹ * K_int ≤ (C₁ ^ 2)⁻¹ * K_int + ε := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ((C₁ - t) ^ 2)⁻¹ * K_int) 0 := by
      have hne : (C₁ - 0) ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp hcont ε hε
    refine ⟨min (C₁ / 2) (δ' / 2), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have hdist := hδ' (show dist (min (C₁ / 2) (δ' / 2)) 0 < δ' by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact (min_le_right _ _).trans_lt (by linarith))
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith [hdist.2]
  let S_inf : ℝ → ℝ := fun u ↦ sInf {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}
  have hS_inf_bdd : atTop.IsBoundedUnder (· ≥ ·) S_inf := by
    refine ⟨c * (2 : ℝ) ^ (-κ), Filter.eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩⟩
    have hne : {r : ℝ | ∃ p : ℝ, u ≤ |p| ∧ r = ‖mellinOne g p‖ * |p| ^ κ}.Nonempty :=
      ⟨‖mellinOne g (max u 0)‖ * |max u 0| ^ κ, max u 0,
        (le_max_left u 0).trans (le_abs_self _), rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨p, hp, rfl⟩
    have hp1 : 1 ≤ |p| := hu.trans hp
    calc c * (2 : ℝ) ^ (-κ)
        ≤ c * (1 + |p|) ^ (-κ) * |p| ^ κ := by
          have h1 : (2 * |p|) ^ (-κ) ≤ (1 + |p|) ^ (-κ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [hB1.hκ])
          rw [Real.mul_rpow (by norm_num) (abs_nonneg p)] at h1
          have h2 : (2 : ℝ) ^ (-κ) ≤ (1 + |p|) ^ (-κ) * |p| ^ κ := by
            calc (2 : ℝ) ^ (-κ) = ((2 : ℝ) ^ (-κ) * |p| ^ (-κ)) * |p| ^ κ := by
                  rw [mul_assoc, ← Real.rpow_add (by positivity)]; simp
              _ ≤ (1 + |p|) ^ (-κ) * |p| ^ κ :=
                  mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg p) κ)
          nlinarith [hB1.hc]
      _ ≤ ‖mellinOne g p‖ * |p| ^ κ :=
          mul_le_mul_of_nonneg_right (hB1.hg_lower p) (Real.rpow_nonneg (abs_nonneg p) κ)
  have hlt_inf : C₁ - ε' < liminf S_inf atTop := by
    change mellinLowerConst g κ - ε' < liminf S_inf atTop
    rw [mellinLowerConst_def]
    exact sub_lt_self _ hε'_pos
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (eventually_lt_of_lt_liminf hlt_inf hS_inf_bdd)
  let U₁ : ℝ := max U 1
  have hU₁_pos : 0 < U₁ := by positivity
  let tail_int : ℕ → ℝ := fun n ↦ ∫ p : ℝ, Set.indicator {p : ℝ | |p| < U₁ * b n}
    (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) p
  have h_up_n : ∀ᶠ n : ℕ in atTop,
      I_spec n ≤ ((C₁ - ε') ^ 2)⁻¹ * K_int + tail_int n := by
    filter_upwards [hb_ev_le1] with n hb1
    have hbn_pos := hb_pos n
    let F_n : ℝ → ℝ := fun p ↦
      ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2
    have hFn_int : Integrable F_n volume :=
      integrable_scaled_deconvIntegrand_sq hA hB1 hbn_pos
    let G_n : ℝ → ℝ := fun p ↦
      ((C₁ - ε') ^ 2)⁻¹ * (|p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) +
      Set.indicator {p : ℝ | |p| < U₁ * b n}
        (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) p
    have h_ind_int : Integrable (fun p : ℝ ↦ Set.indicator {p : ℝ | |p| < U₁ * b n}
        (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) p) volume :=
      ((integrable_rpow_two_mul_norm_sq_kernelFourier hA).const_mul (c⁻¹ ^ 2)).indicator
        (measurableSet_lt continuous_abs.measurable measurable_const)
    have hGn_int : Integrable G_n volume := (hA.hKft_L2.const_mul _).add h_ind_int
    have hpt_n : ∀ p : ℝ, F_n p ≤ G_n p := by
      intro p
      dsimp only [F_n, G_n]
      by_cases hp : U₁ * b n ≤ |p|
      · have hpb_ge : U ≤ |p / b n| := by
          rw [abs_div, abs_of_pos hbn_pos]
          exact (le_max_left U 1).trans ((le_div_iff₀ hbn_pos).mpr hp)
        have hg_inf : C₁ - ε' ≤ ‖mellinOne g (p / b n)‖ * |p / b n| ^ κ := by
          have hlt := hU U le_rfl
          have hmem : ‖mellinOne g (p / b n)‖ * |p / b n| ^ κ ∈
              {r : ℝ | ∃ q : ℝ, U ≤ |q| ∧ r = ‖mellinOne g q‖ * |q| ^ κ} :=
            ⟨p / b n, hpb_ge, rfl⟩
          exact hlt.le.trans (csInf_le ⟨0, by rintro r ⟨q, _, rfl⟩; positivity⟩ hmem)
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hbn_pos, Complex.ofReal_re,
          Complex.norm_conj, div_pow, mul_pow]
        have hg_ne : ‖mellinOne g (p / b n)‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (mellinOne_ne_zero_of_assumptionB1 hB1 (p / b n))
        have hpb_pow : |p / b n| ^ (2 * κ) = |p| ^ (2 * κ) * ((b n) ^ κ)⁻¹ ^ 2 := by
          rw [abs_div, abs_of_pos hbn_pos, div_eq_mul_inv,
            Real.mul_rpow (abs_nonneg p) (by positivity), Real.inv_rpow hbn_pos.le]
          congr 1
          rw [sq, ← mul_inv, ← Real.rpow_add hbn_pos]
          congr 2; ring
        have hsq_g : (C₁ - ε') ^ 2 ≤ (‖mellinOne g (p / b n)‖ * |p / b n| ^ κ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hg_inf 2
        rw [mul_pow, show (|p / b n| ^ κ) ^ 2 = |p / b n| ^ (2 * κ) by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
            mul_comm], hpb_pow] at hsq_g
        have hden_pos : 0 < ‖mellinOne g (p / b n)‖ ^ 2 := sq_pos_of_ne_zero hg_ne
        have hden2_pos : 0 < (C₁ - ε') ^ 2 := by nlinarith
        have h1 : (((b n) ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2) / ‖mellinOne g (p / b n)‖ ^ 2 ≤
            ((C₁ - ε') ^ 2)⁻¹ * (|p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
          rw [inv_mul_eq_div, div_le_div_iff₀ hden_pos hden2_pos]
          have hb_ne : (b n) ^ κ ≠ 0 := by positivity
          calc ((b n) ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2 * (C₁ - ε') ^ 2
              ≤ ((b n) ^ κ) ^ 2 * ‖kernelFourier K p‖ ^ 2 *
                  (‖mellinOne g (p / b n)‖ ^ 2 * (|p| ^ (2 * κ) * ((b n) ^ κ)⁻¹ ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq_g (by positivity)
            _ = (|p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) * ‖mellinOne g (p / b n)‖ ^ 2 := by
                field_simp [hb_ne]
        have h_term2_nn : 0 ≤ Set.indicator {p : ℝ | |p| < U₁ * b n}
            (fun p : ℝ ↦ c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) p :=
          Set.indicator_apply_nonneg fun _ ↦ by positivity
        linarith
      · have hlt_p : p ∈ {p : ℝ | |p| < U₁ * b n} := lt_of_not_ge hp
        have hdeconv_sq : F_n p = (b n) ^ (2 * κ) * ‖deconvIntegrand K g (b n) p‖ ^ 2 := by
          dsimp only [F_n]
          rw [deconvIntegrand_apply, norm_div, norm_div, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hbn_pos, Complex.ofReal_re,
            Complex.norm_conj, mul_div_assoc, mul_pow]
          have hb_sq : ((b n) ^ κ) ^ 2 = (b n) ^ (2 * κ) := by
            rw [sq, ← Real.rpow_add hbn_pos]; congr 1; ring
          rw [hb_sq]
        change F_n p ≤ _
        rw [hdeconv_sq, Set.indicator_of_mem hlt_p]
        have h1 : ‖deconvIntegrand K g (b n) p‖ ^ 2 ≤
            c⁻¹ ^ 2 * (b n) ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
          calc ‖deconvIntegrand K g (b n) p‖ ^ 2
              ≤ (c⁻¹ * (b n) ^ (-κ) * ((1 + |p|) ^ κ * ‖kernelFourier K p‖)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_deconvIntegrand_le hB1 hbn_pos hb1 p) 2
            _ = c⁻¹ ^ 2 * ((b n) ^ (-κ) * (b n) ^ (-κ)) *
                  (((1 + |p|) ^ κ * (1 + |p|) ^ κ) * ‖kernelFourier K p‖ ^ 2) := by ring
            _ = c⁻¹ ^ 2 * (b n) ^ (-2 * κ) * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
                rw [← Real.rpow_add hbn_pos, ← Real.rpow_add (by positivity)]
                congr 2 <;> congr 1 <;> ring
        have h2 : (b n) ^ (2 * κ) * ‖deconvIntegrand K g (b n) p‖ ^ 2 ≤
            c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
          calc (b n) ^ (2 * κ) * ‖deconvIntegrand K g (b n) p‖ ^ 2
              ≤ (b n) ^ (2 * κ) * (c⁻¹ ^ 2 * (b n) ^ (-2 * κ) *
                  ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = c⁻¹ ^ 2 * ((b n) ^ (2 * κ) * (b n) ^ (-2 * κ)) *
                  ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by ring
            _ = c⁻¹ ^ 2 * ((1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by
                rw [← Real.rpow_add hbn_pos]; simp
        have h_term1_nn : 0 ≤
            ((C₁ - ε') ^ 2)⁻¹ * (|p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) := by positivity
        linarith
    calc I_spec n = ∫ p : ℝ, F_n p := rfl
      _ ≤ ∫ p : ℝ, G_n p := integral_mono hFn_int hGn_int hpt_n
      _ = ((C₁ - ε') ^ 2)⁻¹ * K_int + tail_int n := by
          dsimp only [G_n, K_int, tail_int]
          rw [integral_add (hA.hKft_L2.const_mul _) h_ind_int, integral_const_mul]
  have h_tail0 : Tendsto tail_int atTop (𝓝 0) :=
    tendsto_integral_inner_indicator_kernelFourier_zero hA hc_pos hU₁_pos hb_pos hb_tendsto
  have h_rhs_tendsto : Tendsto (fun n : ℕ ↦ ((C₁ - ε') ^ 2)⁻¹ * K_int + tail_int n) atTop
      (𝓝 (((C₁ - ε') ^ 2)⁻¹ * K_int)) := by
    simpa using tendsto_const_nhds.add h_tail0
  have h_rhs_bdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ ↦ ((C₁ - ε') ^ 2)⁻¹ * K_int + tail_int n) :=
    h_rhs_tendsto.isBoundedUnder_le
  calc limsup I_spec atTop
      ≤ limsup (fun n : ℕ ↦ ((C₁ - ε') ^ 2)⁻¹ * K_int + tail_int n) atTop :=
        limsup_le_limsup h_up_n hI_bdd_ge.isCoboundedUnder_le h_rhs_bdd
    _ = ((C₁ - ε') ^ 2)⁻¹ * K_int := h_rhs_tendsto.limsup_eq
    _ ≤ (C₁ ^ 2)⁻¹ * K_int + ε := hε'_bound

/-- Asymptotic $\liminf$ and $\limsup$ kernel integral limits (`\label{lem1}`, lines 420–437)
at continuity points $x > 0$ of $f_Y$. -/
theorem lemma1_asymptotic_kernel_integral {K g fY : ℝ → ℝ} {m : ℕ} {κ c C D M_1 : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (_hfY_int : (∫ y in Set.Ioi (0 : ℝ), fY y) = 1)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) (hfY_cont : ContinuousAt fY x) :
    let φ : ℕ → ℝ → ℝ := fun n u ↦
      ‖∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) *
        ((b n : ℂ) ^ (κ : ℂ) * kernelFourier K p / mellinOne g (p / b n))‖ ^ 2
    let I_spec : ℕ → ℝ := fun n ↦
      ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2
    let C₁ : ℝ := mellinLowerConst g κ
    let C₂ : ℝ := mellinUpperConst g κ
    (liminf (fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) atTop =
      2 * Real.pi * x * fY x * liminf I_spec atTop) ∧
    ((2 * Real.pi / C₂ ^ 2) * x * fY x *
        (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2) ≤
      liminf (fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) atTop) ∧
    (limsup (fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) atTop =
      2 * Real.pi * x * fY x * limsup I_spec atTop) ∧
    (limsup (fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) atTop ≤
      (2 * Real.pi / C₁ ^ 2) * x * fY x *
        (∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2)) := by
  intro φ I_spec C₁ C₂
  obtain ⟨D₁, hD₁_pos, hD₁⟩ := norm_deconvKernel_le hA hB1
  obtain ⟨D₂, hD₂_pos, hD₂⟩ := abs_log_mul_norm_deconvKernel_le hA hB1
  obtain ⟨hC₁_pos, hC₁_le_C₂⟩ := mellinLowerConst_pos_and_le_mellinUpperConst hB1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hC₁_pos hC₁_le_C₂
  have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    norm_cast; exact abs_of_pos (by positivity)
  have hb_ev_le1 : ∀ᶠ n : ℕ in atTop, b n ≤ 1 :=
    (hb_tendsto.eventually (Iic_mem_nhds zero_lt_one))
  have hφ_eq_W : ∀ n : ℕ, ∀ u : ℝ,
      φ n u = (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * ‖deconvKernel K g (b n) u‖ ^ 2 := by
    intro n u
    dsimp only [φ]
    have hbn_pos := hb_pos n
    have h_int_pull : (∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) *
        ((b n : ℂ) ^ (κ : ℂ) * kernelFourier K p / mellinOne g (p / b n))) =
        (b n : ℂ) ^ (κ : ℂ) * ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) *
          (kernelFourier K p / mellinOne g (p / b n)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
    let A : ℝ := ‖∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) *
      (kernelFourier K p / mellinOne g (p / b n))‖
    have h1 : (b n ^ κ * A) ^ 2 =
        (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * ((2 * Real.pi)⁻¹ * A) ^ 2 := by
      have hb_sq : ((b n) ^ κ) ^ 2 = (b n) ^ (2 * κ) := by
        rw [sq, ← Real.rpow_add hbn_pos]; congr 1; ring
      rw [mul_pow, hb_sq]; field_simp [Real.pi_ne_zero]
    rw [h_int_pull, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hbn_pos, Complex.ofReal_re,
      deconvKernel_def, norm_mul, norm_inv, hpi_norm]
    exact h1
  have hφ_bdd : ∀ n : ℕ, b n ≤ 1 → ∀ u : ℝ, φ n u ≤ (2 * Real.pi * D₁) ^ 2 := by
    intro n hb1 u
    rw [hφ_eq_W]
    have hbn_pos := hb_pos n
    have h1 : ‖deconvKernel K g (b n) u‖ ^ 2 ≤ (D₁ * (b n) ^ (-κ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hD₁ (b n) hbn_pos hb1 u) 2
    calc (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * ‖deconvKernel K g (b n) u‖ ^ 2
        ≤ (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * (D₁ * (b n) ^ (-κ)) ^ 2 := by gcongr
      _ = (2 * Real.pi * D₁) ^ 2 * ((b n) ^ (2 * κ) * ((b n) ^ (-κ) * (b n) ^ (-κ))) := by ring
      _ = (2 * Real.pi * D₁) ^ 2 := by
          rw [← Real.rpow_add hbn_pos, ← Real.rpow_add hbn_pos]
          have : (2 * κ) + (-κ + -κ) = 0 := by ring
          rw [this, Real.rpow_zero, mul_one]
  have hφ_tail : ∀ n : ℕ, b n ≤ 1 → ∀ u : ℝ, u ^ 2 * φ n u ≤ (2 * Real.pi * D₂) ^ 2 := by
    intro n hb1 u
    rw [hφ_eq_W]
    have hbn_pos := hb_pos n
    have h1 : (|u| * ‖deconvKernel K g (b n) u‖) ^ 2 ≤ (D₂ * (b n) ^ (-κ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hD₂ (b n) hbn_pos hb1 u) 2
    rw [mul_pow, sq_abs] at h1
    calc u ^ 2 * ((2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * ‖deconvKernel K g (b n) u‖ ^ 2)
        = (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * (u ^ 2 * ‖deconvKernel K g (b n) u‖ ^ 2) := by ring
      _ ≤ (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * (D₂ * (b n) ^ (-κ)) ^ 2 := by gcongr
      _ = (2 * Real.pi * D₂) ^ 2 * ((b n) ^ (2 * κ) * ((b n) ^ (-κ) * (b n) ^ (-κ))) := by ring
      _ = (2 * Real.pi * D₂) ^ 2 := by
          rw [← Real.rpow_add hbn_pos, ← Real.rpow_add hbn_pos]
          have : (2 * κ) + (-κ + -κ) = 0 := by ring
          rw [this, Real.rpow_zero, mul_one]
  let J_spec : ℝ := ∫ p : ℝ, (1 + |p|) ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
  have hJ_spec_nn : 0 ≤ J_spec := integral_nonneg fun _ ↦ by positivity
  have hφ_plancherel : ∀ n : ℕ, b n ≤ 1 →
      Integrable (φ n) volume ∧
      (∫ u : ℝ, φ n u) = 2 * Real.pi * I_spec n ∧
      I_spec n ≤ c⁻¹ ^ 2 * J_spec := by
    intro n hb1
    have hbn_pos := hb_pos n
    obtain ⟨hF_L2, hF_sq⟩ := memLp_two_and_integral_norm_sq_deconvIntegrand hA hB1 hbn_pos hb1
    obtain ⟨hW_sq_int, hW_sq⟩ := plancherel_inv_two_pi_integral_norm_sq
      (integrable_deconvIntegrand hA hB1 hbn_pos) hF_L2
    have hW_fn_eq : (fun u : ℝ ↦ ‖deconvKernel K g (b n) u‖ ^ 2) =
        fun u : ℝ ↦ ‖(2 * Real.pi : ℂ)⁻¹ *
          ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (u : ℂ)) * deconvIntegrand K g (b n) p‖ ^ 2 := by
      ext u; rw [deconvKernel_def]; simp_rw [deconvIntegrand_apply]
    have hW_sq_int' : Integrable (fun u : ℝ ↦ ‖deconvKernel K g (b n) u‖ ^ 2) volume := by
      rw [hW_fn_eq]; exact hW_sq_int
    have hW_sq' : (∫ u : ℝ, ‖deconvKernel K g (b n) u‖ ^ 2) =
        (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖deconvIntegrand K g (b n) p‖ ^ 2 := by
      rw [hW_fn_eq]; exact hW_sq
    have hI_eq : I_spec n = (b n) ^ (2 * κ) * ∫ p : ℝ, ‖deconvIntegrand K g (b n) p‖ ^ 2 := by
      dsimp only [I_spec]
      simp_rw [deconvIntegrand_apply]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [norm_div, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hbn_pos,
        Complex.ofReal_re, Complex.norm_conj, mul_div_assoc, mul_pow]
      have hb_sq : ((b n) ^ κ) ^ 2 = (b n) ^ (2 * κ) := by
        rw [sq, ← Real.rpow_add hbn_pos]; congr 1; ring
      rw [hb_sq]
    have hφ_int : Integrable (φ n) volume := by
      rw [show φ n = fun u : ℝ ↦
          (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * ‖deconvKernel K g (b n) u‖ ^ 2 from
        funext (hφ_eq_W n)]
      exact hW_sq_int'.const_mul ((2 * Real.pi) ^ 2 * (b n) ^ (2 * κ))
    have hφ_val : (∫ u : ℝ, φ n u) = 2 * Real.pi * I_spec n := by
      rw [show φ n = fun u : ℝ ↦
          (2 * Real.pi) ^ 2 * (b n) ^ (2 * κ) * ‖deconvKernel K g (b n) u‖ ^ 2 from
        funext (hφ_eq_W n)]
      rw [integral_const_mul, hW_sq', hI_eq]
      field_simp [Real.pi_ne_zero]
    have hI_le : I_spec n ≤ c⁻¹ ^ 2 * J_spec := by
      rw [hI_eq]
      calc (b n) ^ (2 * κ) * ∫ p : ℝ, ‖deconvIntegrand K g (b n) p‖ ^ 2
          ≤ (b n) ^ (2 * κ) * (c⁻¹ ^ 2 * J_spec * (b n) ^ (-2 * κ)) :=
            mul_le_mul_of_nonneg_left (by simpa only [J_spec] using hF_sq) (by positivity)
        _ = (c⁻¹ ^ 2 * J_spec) * ((b n) ^ (2 * κ) * (b n) ^ (-2 * κ)) := by ring
        _ = c⁻¹ ^ 2 * J_spec := by
            rw [← Real.rpow_add hbn_pos]; simp
    exact ⟨hφ_int, hφ_val, hI_le⟩
  let h : ℝ → ℝ := fun z ↦ Real.exp z * fY (Real.exp z)
  have hh_meas : Measurable h := Real.measurable_exp.mul (hfY_meas.comp Real.measurable_exp)
  have hh_nn : ∀ z : ℝ, 0 ≤ h z := fun z ↦ mul_nonneg (Real.exp_nonneg z) (hfY_nonneg _)
  have hh_bdd : ∀ z : ℝ, h z ≤ M_1 := fun z ↦ hfY_log_bdd (Real.exp z) (Real.exp_pos z)
  have hM1_nn : 0 ≤ M_1 := (hh_nn 0).trans (hh_bdd 0)
  have hh_cont : ContinuousAt h (Real.log x) := by
    have hexp_cont : ContinuousAt Real.exp (Real.log x) := Real.continuous_exp.continuousAt
    have hf_comp : ContinuousAt (fun z : ℝ ↦ fY (Real.exp z)) (Real.log x) := by
      have h1 := hfY_cont
      rw [← Real.exp_log hx] at h1
      exact h1.comp hexp_cont
    exact hexp_cont.mul hf_comp
  have hh_x : h (Real.log x) = x * fY x := by dsimp only [h]; rw [Real.exp_log hx]
  have h_cov : ∀ n : ℕ, b n ≤ 1 →
      (b n)⁻¹ * (∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) =
        ∫ u : ℝ, φ n u * h (Real.log x - b n * u) := by
    intro n hb1
    have hbn_pos := hb_pos n
    let G : ℝ → ℝ := fun y ↦ φ n ((Real.log x - Real.log y) / b n) * fY y
    have h_lhs : (∫ y in Set.Ioi (0 : ℝ), G y) =
        ∫ z : ℝ, Real.exp (-z) * G (Real.exp (-z)) := by
      have hG_rw : (∫ y in Set.Ioi (0 : ℝ), G y) = ∫ y in Set.Ioi (0 : ℝ), y⁻¹ * (y * G y) :=
        setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ (Set.mem_Ioi.mp hy).ne', one_mul]
      rw [hG_rw]
      simpa [smul_eq_mul] using integral_Ioi_inv_smul_eq_integral_exp_neg (fun y : ℝ ↦ y * G y)
    have h_neg : (∫ z : ℝ, Real.exp (-z) * G (Real.exp (-z))) =
        ∫ z : ℝ, φ n ((Real.log x - z) / b n) * h z := by
      rw [← integral_neg_eq_self (fun z : ℝ ↦ Real.exp (-z) * G (Real.exp (-z))) volume]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [G, h]; rw [neg_neg, Real.log_exp]; ring
    have h_shift : (∫ z : ℝ, φ n ((Real.log x - z) / b n) * h z) =
        ∫ v : ℝ, φ n (v / b n) * h (Real.log x - v) := by
      rw [← integral_add_right_eq_self (fun z : ℝ ↦ φ n ((Real.log x - z) / b n) * h z)
          (Real.log x),
        ← integral_neg_eq_self
          (fun z : ℝ ↦ φ n ((Real.log x - (z + Real.log x)) / b n) * h (z + Real.log x)) volume]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [show Real.log x - (-v + Real.log x) = v by ring,
        show -v + Real.log x = Real.log x - v by ring]
    have h_scale := Measure.integral_comp_mul_left
      (fun v : ℝ ↦ φ n (v / b n) * h (Real.log x - v)) (b n)
    rw [abs_inv, abs_of_pos hbn_pos, smul_eq_mul] at h_scale
    rw [h_lhs, h_neg, h_shift, ← h_scale]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [mul_div_cancel_left₀ u hbn_pos.ne']
  -- Step 1: Error term tends to 0 as n → ∞
  let err : ℕ → ℝ := fun n ↦
    ∫ u : ℝ, φ n u * (h (Real.log x - b n * u) - h (Real.log x))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C_L2 : ℝ := 2 * Real.pi * (c⁻¹ ^ 2 * J_spec) + 1
    have hCL2_pos : 0 < C_L2 := by positivity
    let η : ℝ := ε / (2 * C_L2)
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont η hη_pos
    let M_tail : ℝ := 8 * (2 * Real.pi * D₂) ^ 2 * (M_1 + 1) / δ
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hb_tendsto) (min 1 (ε / (2 * M_tail + 1)))
      (by positivity)
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hbn_pos := hb_pos n
    have hbn_dist := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos hbn_pos] at hbn_dist
    have hbn_le1 : b n ≤ 1 := hbn_dist.le.trans (min_le_left _ _)
    have hbn_small : b n < ε / (2 * M_tail + 1) := lt_of_lt_of_le hbn_dist (min_le_right _ _)
    obtain ⟨hφ_int, hφ_val, hI_le⟩ := hφ_plancherel n hbn_le1
    have h_diff_bdd : ∀ u : ℝ, |h (Real.log x - b n * u) - h (Real.log x)| ≤ 2 * M_1 :=
      fun u ↦ by
        rw [abs_le]
        constructor <;>
          linarith [hh_nn (Real.log x - b n * u), hh_bdd (Real.log x - b n * u),
            hh_nn (Real.log x), hh_bdd (Real.log x)]
    have herr_meas : AEStronglyMeasurable
        (fun u : ℝ ↦ φ n u * (h (Real.log x - b n * u) - h (Real.log x))) volume :=
      hφ_int.aestronglyMeasurable.mul
        ((hh_meas.comp (measurable_const.sub (measurable_const.mul measurable_id))).sub
          measurable_const).aestronglyMeasurable
    let B_u : ℝ → ℝ := fun u ↦
      η * φ n u + Set.indicator {u : ℝ | (δ / 2) / b n < |u|}
        (fun u ↦ (2 * Real.pi * D₂) ^ 2 * (2 * M_1) * (u ^ 2)⁻¹) u
    have h_sq_inv_eq : ∀ u : ℝ, 0 < u → u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := fun u hu ↦ by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast]
    have htail_int : Integrable (fun u : ℝ ↦
        Set.indicator {u : ℝ | (δ / 2) / b n < |u|}
          (fun u ↦ (2 * Real.pi * D₂) ^ 2 * (2 * M_1) * (u ^ 2)⁻¹) u) volume := by
      let R : ℝ := (δ / 2) / b n
      have hR_pos : 0 < R := div_pos (half_pos hδ_pos) hbn_pos
      have hsub : {u : ℝ | R < |u|} = Set.Iio (-R) ∪ Set.Ioi R := by
        ext u; simp [lt_abs, or_comm, lt_neg]
      have hIoi_int : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Ioi R) volume := by
        have h1 := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := R) (by norm_num) hR_pos
        exact h1.congr_fun
          (fun u hu ↦ by dsimp only; exact h_sq_inv_eq u (hR_pos.trans (Set.mem_Ioi.mp hu)))
          measurableSet_Ioi
      have hIio_int : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Iio (-R)) volume := by
        have hpre : (Neg.neg ⁻¹' Set.Ioi R) = Set.Iio (-R) := by ext u; simp [lt_neg]
        rw [← hpre]
        exact (hIoi_int.comp_neg).congr_fun (fun u _ ↦ by simp)
          (measurableSet_Ioi.preimage measurable_neg)
      have hunion : IntegrableOn
          (fun u : ℝ ↦ (2 * Real.pi * D₂) ^ 2 * (2 * M_1) * (u ^ 2)⁻¹)
          {u : ℝ | R < |u|} volume := by
        rw [hsub]; exact (hIio_int.union hIoi_int).const_mul _
      exact hunion.integrable_indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    have hBu_int : Integrable B_u volume := (hφ_int.const_mul η).add htail_int
    have hpt_u : ∀ u : ℝ, ‖φ n u * (h (Real.log x - b n * u) - h (Real.log x))‖ ≤ B_u u := by
      intro u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp only [φ]; positivity)]
      dsimp only [B_u]
      by_cases hu : (δ / 2) / b n < |u|
      · rw [Set.indicator_of_mem hu]
        have hu_pos : 0 < u ^ 2 :=
          sq_pos_of_ne_zero (abs_pos.mp (lt_trans (div_pos (half_pos hδ_pos) hbn_pos) hu))
        have hφ_u : φ n u ≤ (2 * Real.pi * D₂) ^ 2 * (u ^ 2)⁻¹ :=
          (le_mul_inv_iff₀ hu_pos).mpr (by rw [mul_comm]; exact hφ_tail n hbn_le1 u)
        have h1 : φ n u * |h (Real.log x - b n * u) - h (Real.log x)| ≤
            ((2 * Real.pi * D₂) ^ 2 * (u ^ 2)⁻¹) * (2 * M_1) :=
          mul_le_mul hφ_u (h_diff_bdd u) (abs_nonneg _) (by positivity)
        have h2 : 0 ≤ η * φ n u := mul_nonneg hη_pos.le (by dsimp only [φ]; positivity)
        linarith [show ((2 * Real.pi * D₂) ^ 2 * (u ^ 2)⁻¹) * (2 * M_1) =
          (2 * Real.pi * D₂) ^ 2 * (2 * M_1) * (u ^ 2)⁻¹ by ring]
      · rw [Set.indicator_of_notMem hu, add_zero]
        push Not at hu
        have hdist : dist (Real.log x - b n * u) (Real.log x) < δ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hbn_pos]
          calc b n * |u| ≤ b n * ((δ / 2) / b n) := mul_le_mul_of_nonneg_left hu hbn_pos.le
            _ = δ / 2 := mul_div_cancel₀ (δ / 2) hbn_pos.ne'
            _ < δ := half_lt_self hδ_pos
        have hdiff_le : |h (Real.log x - b n * u) - h (Real.log x)| ≤ η := by
          have := hδ hdist; rw [Real.dist_eq] at this; exact this.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hdiff_le (by dsimp only [φ]; positivity)
    have herr_int : Integrable
        (fun u : ℝ ↦ φ n u * (h (Real.log x - b n * u) - h (Real.log x))) volume :=
      hBu_int.mono' herr_meas (Filter.Eventually.of_forall hpt_u)
    have htail_val : (∫ u : ℝ, Set.indicator {u : ℝ | (δ / 2) / b n < |u|}
        (fun u ↦ (2 * Real.pi * D₂) ^ 2 * (2 * M_1) * (u ^ 2)⁻¹) u) ≤ M_tail * b n := by
      let R : ℝ := (δ / 2) / b n
      have hR_pos : 0 < R := div_pos (half_pos hδ_pos) hbn_pos
      have hsub : {u : ℝ | R < |u|} = Set.Iio (-R) ∪ Set.Ioi R := by
        ext u; simp [lt_abs, or_comm, lt_neg]
      have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) :=
        Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
          linarith [Set.mem_Iio.mp hu1, Set.mem_Ioi.mp hu2]
      have hIoi_val : (∫ u in Set.Ioi R, (u ^ 2)⁻¹) = R⁻¹ := by
        have h1 := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := R) (by norm_num) hR_pos
        have hcongr : (∫ u in Set.Ioi R, (u ^ 2)⁻¹) = ∫ u in Set.Ioi R, u ^ (-2 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
            (h_sq_inv_eq u (hR_pos.trans (Set.mem_Ioi.mp hu))).symm
        rw [hcongr, h1]
        have hr1 : (-2 : ℝ) + 1 = -(1 : ℝ) := by norm_num
        rw [hr1, Real.rpow_neg_one]; ring
      have hIio_val : (∫ u in Set.Iio (-R), (u ^ 2)⁻¹) = R⁻¹ := by
        have hcomp := integral_neg_eq_self
          (fun u : ℝ ↦ Set.indicator (Set.Ioi R) (fun v : ℝ ↦ (v ^ 2)⁻¹) u) volume
        rw [integral_indicator measurableSet_Ioi, hIoi_val] at hcomp
        have heq : (∫ u : ℝ, Set.indicator (Set.Ioi R) (fun v : ℝ ↦ (v ^ 2)⁻¹) (-u)) =
            ∫ u in Set.Iio (-R), (u ^ 2)⁻¹ := by
          rw [← integral_indicator measurableSet_Iio]
          congr 1 with u
          by_cases hu : u ∈ Set.Iio (-R)
          · have hmem : -u ∈ Set.Ioi R := Set.mem_Ioi.mpr (by linarith [Set.mem_Iio.mp hu])
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem, neg_sq]
          · have hmem : -u ∉ Set.Ioi R :=
              Set.mem_Ioi.not.mpr (by linarith [Set.mem_Iio.not.mp hu])
            rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hmem]
        linarith
      have hIoi_int : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Ioi R) volume := by
        have h1 := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := R) (by norm_num) hR_pos
        exact h1.congr_fun
          (fun u hu ↦ by dsimp only; exact h_sq_inv_eq u (hR_pos.trans (Set.mem_Ioi.mp hu)))
          measurableSet_Ioi
      have hIio_int : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Iio (-R)) volume := by
        have hpre : (Neg.neg ⁻¹' Set.Ioi R) = Set.Iio (-R) := by ext u; simp [lt_neg]
        rw [← hpre]
        exact (hIoi_int.comp_neg).congr_fun (fun u _ ↦ by simp)
          (measurableSet_Ioi.preimage measurable_neg)
      rw [integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
        integral_const_mul, hsub,
        setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int,
        hIio_val, hIoi_val]
      have hR_inv : R⁻¹ = 2 * b n / δ := by dsimp only [R]; field_simp [hδ_pos.ne', hbn_pos.ne']
      rw [hR_inv]
      dsimp only [M_tail]
      have h_alg : (2 * Real.pi * D₂) ^ 2 * (2 * M_1) * (2 * b n / δ + 2 * b n / δ) =
          (8 * (2 * Real.pi * D₂) ^ 2 * M_1 / δ) * b n := by ring
      rw [h_alg]
      have h8_nn : 0 ≤ 8 * (2 * Real.pi * D₂) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith) hδ_pos.le) hbn_pos.le
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc ‖err n‖ ≤ ∫ u : ℝ, ‖φ n u * (h (Real.log x - b n * u) - h (Real.log x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, B_u u := integral_mono herr_int.norm hBu_int hpt_u
      _ = η * (∫ u : ℝ, φ n u) + ∫ u : ℝ, Set.indicator {u : ℝ | (δ / 2) / b n < |u|}
            (fun u ↦ (2 * Real.pi * D₂) ^ 2 * (2 * M_1) * (u ^ 2)⁻¹) u := by
          dsimp only [B_u]; rw [integral_add (hφ_int.const_mul η) htail_int, integral_const_mul]
      _ ≤ η * C_L2 + M_tail * b n := by
          have hφ_le : (∫ u : ℝ, φ n u) ≤ C_L2 := by
            rw [hφ_val]; dsimp only [C_L2]; nlinarith [Real.pi_pos]
          linarith [mul_le_mul_of_nonneg_left hφ_le hη_pos.le]
      _ < ε / 2 + ε / 2 := by
          have h1 : η * C_L2 = ε / 2 := by dsimp only [η]; field_simp [hCL2_pos.ne']
          have h2 : M_tail * b n < ε / 2 := by
            have hMt_nn : 0 ≤ M_tail := by dsimp only [M_tail]; positivity
            calc M_tail * b n ≤ M_tail * (ε / (2 * M_tail + 1)) :=
                  mul_le_mul_of_nonneg_left hbn_small.le hMt_nn
              _ < ε / 2 := by
                  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith
          linarith
      _ = ε := add_halves ε
  -- Decompose target sequence into err n + (2 * π * x * fY x) * I_spec n
  have h_decomp : ∀ᶠ n : ℕ in atTop,
      (b n)⁻¹ * (∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) =
        err n + (2 * Real.pi * x * fY x) * I_spec n := by
    filter_upwards [hb_ev_le1] with n hb1
    obtain ⟨hφ_int, hφ_val, _⟩ := hφ_plancherel n hb1
    rw [h_cov n hb1]
    have hsub : (∫ u : ℝ, φ n u * h (Real.log x - b n * u)) -
        (∫ u : ℝ, φ n u * h (Real.log x)) = err n := by
      have h_rhs_int : Integrable (fun u : ℝ ↦ φ n u * h (Real.log x)) volume :=
        hφ_int.mul_const _
      have h_lhs_int : Integrable (fun u : ℝ ↦ φ n u * h (Real.log x - b n * u)) volume := by
        refine (hφ_int.const_mul M_1).mono'
          (hφ_int.aestronglyMeasurable.mul
            (hh_meas.comp
              (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp only [φ]; positivity),
          abs_of_nonneg (hh_nn _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hh_bdd _) (by dsimp only [φ]; positivity)
      rw [← integral_sub h_lhs_int h_rhs_int]
      dsimp only [err]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)
    have hconst_val : (∫ u : ℝ, φ n u * h (Real.log x)) =
        (2 * Real.pi * x * fY x) * I_spec n := by
      rw [integral_mul_const, hφ_val, hh_x]; ring
    linarith
  have hI_mem : ∀ᶠ n : ℕ in atTop, I_spec n ∈ Set.Icc (0 : ℝ) (c⁻¹ ^ 2 * J_spec) := by
    filter_upwards [hb_ev_le1] with n hb1
    exact ⟨integral_nonneg fun _ ↦ sq_nonneg _, (hφ_plancherel n hb1).2.2⟩
  have hI_bdd_le : atTop.IsBoundedUnder (· ≤ ·) I_spec :=
    ⟨c⁻¹ ^ 2 * J_spec, hI_mem.mono fun _ h ↦ h.2⟩
  have hI_bdd_ge : atTop.IsBoundedUnder (· ≥ ·) I_spec :=
    ⟨0, hI_mem.mono fun _ h ↦ h.1⟩
  have h_const_nn : 0 ≤ 2 * Real.pi * x * fY x :=
    mul_nonneg (mul_nonneg (by positivity) hx.le) (hfY_nonneg x)
  have h_liminf_eq :
      liminf (fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) atTop =
      2 * Real.pi * x * fY x * liminf I_spec atTop := by
    rw [liminf_congr h_decomp]
    have herr_mem : ∀ᶠ n : ℕ in atTop, err n ∈ Set.Icc (-1 : ℝ) 1 :=
      (herr_tendsto.eventually (Icc_mem_nhds (by norm_num) (by norm_num)))
    have hmain_mem : ∀ᶠ n : ℕ in atTop,
        (2 * Real.pi * x * fY x) * I_spec n ∈
          Set.Icc (0 : ℝ) ((2 * Real.pi * x * fY x) * (c⁻¹ ^ 2 * J_spec)) :=
      hI_mem.mono fun _ h ↦ ⟨mul_nonneg h_const_nn h.1, mul_le_mul_of_nonneg_left h.2 h_const_nn⟩
    have hle1 := le_liminf_add_of_eventually_mem_Icc herr_mem hmain_mem
    have hle2 := liminf_add_le_liminf_add_limsup_of_eventually_mem_Icc hmain_mem herr_mem
    simp only [herr_tendsto.liminf_eq, herr_tendsto.limsup_eq, zero_add, add_zero] at hle1 hle2
    have heq1 : liminf (fun n : ℕ ↦ err n + (2 * Real.pi * x * fY x) * I_spec n) atTop =
        liminf (fun n : ℕ ↦ (2 * Real.pi * x * fY x) * I_spec n) atTop := by
      have hcomm : (fun n : ℕ ↦ err n + (2 * Real.pi * x * fY x) * I_spec n) =
          fun n : ℕ ↦ (2 * Real.pi * x * fY x) * I_spec n + err n :=
        funext fun _ ↦ add_comm _ _
      rw [← hcomm] at hle2; exact le_antisymm hle2 hle1
    rw [heq1, liminf_const_mul_of_nonneg h_const_nn hI_bdd_ge hI_bdd_le.isCoboundedUnder_ge]
  have h_limsup_eq :
      limsup (fun n : ℕ ↦ (b n)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), φ n ((Real.log x - Real.log y) / b n) * fY y) atTop =
      2 * Real.pi * x * fY x * limsup I_spec atTop := by
    rw [limsup_congr h_decomp]
    have herr_mem : ∀ᶠ n : ℕ in atTop, err n ∈ Set.Icc (-1 : ℝ) 1 :=
      (herr_tendsto.eventually (Icc_mem_nhds (by norm_num) (by norm_num)))
    have hmain_mem : ∀ᶠ n : ℕ in atTop,
        (2 * Real.pi * x * fY x) * I_spec n ∈
          Set.Icc (0 : ℝ) ((2 * Real.pi * x * fY x) * (c⁻¹ ^ 2 * J_spec)) :=
      hI_mem.mono fun _ h ↦ ⟨mul_nonneg h_const_nn h.1, mul_le_mul_of_nonneg_left h.2 h_const_nn⟩
    have hle1 := limsup_add_le_of_eventually_mem_Icc herr_mem hmain_mem
    have hle2 := liminf_add_limsup_le_limsup_add_of_eventually_mem_Icc herr_mem hmain_mem
    simp only [herr_tendsto.liminf_eq, herr_tendsto.limsup_eq, zero_add] at hle1 hle2
    rw [le_antisymm hle1 hle2,
      limsup_const_mul_of_nonneg h_const_nn hI_bdd_le hI_bdd_ge.isCoboundedUnder_le]
  -- Step 2: Bounds on liminf I_spec and limsup I_spec via C₁ and C₂
  let K_int : ℝ := ∫ p : ℝ, |p| ^ (2 * κ) * ‖kernelFourier K p‖ ^ 2
  have hK_int_nn : 0 ≤ K_int := integral_nonneg fun _ ↦ by positivity
  have h_liminf_I : (C₂ ^ 2)⁻¹ * K_int ≤ liminf I_spec atTop :=
    liminf_I_spec_ge hA hB1 hC₂_pos hb_pos hb_tendsto hI_bdd_le
  have h_limsup_I : limsup I_spec atTop ≤ (C₁ ^ 2)⁻¹ * K_int :=
    limsup_I_spec_le hA hB1 hC₁_pos hb_pos hb_tendsto hI_bdd_ge
  refine ⟨h_liminf_eq, ?_, h_limsup_eq, ?_⟩
  · rw [h_liminf_eq]
    have h1 : (2 * Real.pi / C₂ ^ 2) * x * fY x * K_int =
        (2 * Real.pi * x * fY x) * ((C₂ ^ 2)⁻¹ * K_int) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_liminf_I h_const_nn
  · rw [h_limsup_eq]
    have h1 : (2 * Real.pi / C₁ ^ 2) * x * fY x * K_int =
        (2 * Real.pi * x * fY x) * ((C₁ ^ 2)⁻¹ * K_int) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_limsup_I h_const_nn

end KernelAsymptotics

end Papers.arxiv_2403_13410
