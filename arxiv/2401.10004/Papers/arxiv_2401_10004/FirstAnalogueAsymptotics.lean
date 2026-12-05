module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2401_10004.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3: Stirling Asymptotics for `r(x, y, z)` and `\widetilde{r}(x, y, z)`

This module formalizes the Stirling asymptotic equivalence for the continuous Pochhammer symbol
`r(x, y, z)` (lines 406–410) and all five asymptotic regimes of Theorem `\label{30124b}`
(lines 414–450) for the first continuous analogue `\widetilde{r}(x, y, z)` from Section 3 of
Rafael Díaz, *Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`).

## Main declarations

* `Papers.«arxiv-2401.10004».isEquivalent_Gamma_stirling`: Stirling's asymptotic equivalence
  `\Gamma(z) \sim \sqrt{2\pi} e^{-z} z^{z - 1/2}` as `z \to \infty`.
* `Papers.«arxiv-2401.10004».isEquivalent_pochhammerCont`: Stirling asymptotic for `r(x, y, z)`
  as `z \to \infty` (lines 406–410).
* `Papers.«arxiv-2401.10004».isEquivalent_rTildeCont_a`,
  `Papers.«arxiv-2401.10004».isEquivalent_rTildeCont_b`,
  `Papers.«arxiv-2401.10004».isEquivalent_rTildeCont_c`,
  `Papers.«arxiv-2401.10004».isEquivalent_rTildeCont_d`,
  `Papers.«arxiv-2401.10004».isEquivalent_rTildeCont_e`: five asymptotic regimes of
  `\widetilde{r}(x, y, z)` (Theorem `\label{30124b}`(a)–(e)).

## Source correspondence

* Formalizes Section 3 (Stirling asymptotics and Theorem 14) of `main.tex` (`arXiv:2401.10004v2`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Asymptotics Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Stirling Asymptotics for `pochhammerCont` and Theorem `\label{30124b}` -/

/-- Stirling's asymptotic equivalence `\Gamma(z) \sim \sqrt{2\pi} e^{-z} z^{z - 1/2}` as
`z \to \infty`. -/
theorem isEquivalent_Gamma_stirling :
    Real.Gamma ~[atTop] fun z : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z - 1 / 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun z : ℝ ↦ Real.exp (1 / (12 * z))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun z : ℝ ↦ 1 / (12 * z)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hden : 0 < Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z - 1 / 2) := by positivity
    rw [Pi.div_apply, le_div_iff₀ hden, one_mul]
    have hlo := Real.sqrt_two_pi_mul_rpow_lt_Gamma hz
    linarith [show Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z - 1 / 2) =
      Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z) by ring]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hden : 0 < Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z - 1 / 2) := by positivity
    rw [Pi.div_apply, div_le_iff₀ hden]
    have hhi := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hz
    linarith [show Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z) *
        Real.exp (1 / (12 * z)) =
      Real.exp (1 / (12 * z)) * (Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z - 1 / 2)) by ring]

private lemma yGamma_eq_rpow_mul_Gamma {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    yGamma y a = y ^ (a / y - 1) * Real.Gamma (a / y) := by
  rw [yGamma_def]
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ (a / y - 1) * Real.exp (-((1 / y) * u))) hy
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(t ^ y / y)) =
      (1 / y) * ∫ t in Ioi (0 : ℝ),
        (y * t ^ (y - 1)) • ((t ^ y) ^ (a / y - 1) * Real.exp (-((1 / y) * t ^ y))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [smul_eq_mul, ← Real.rpow_mul ht.le]
    have hpow : t ^ (y * (a / y - 1)) * t ^ (y - 1) = t ^ (a - 1) := by
      rw [← Real.rpow_add ht]; congr 1; field_simp [hy.ne']; ring
    calc t ^ (a - 1) * Real.exp (-(t ^ y / y))
        = (1 / y * y) * (t ^ (y * (a / y - 1)) * t ^ (y - 1)) * Real.exp (-(1 / y * t ^ y)) := by
          rw [one_div_mul_cancel hy.ne', one_mul, hpow]; congr 2; ring
      _ = 1 / y * (y * t ^ (y - 1) * (t ^ (y * (a / y - 1)) * Real.exp (-(1 / y * t ^ y)))) := by
          ring
  rw [hcongr, hsub,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (div_pos ha hy) (one_div_pos.mpr hy),
    ← mul_assoc, one_div, Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv,
    ← Real.rpow_neg_one y, ← Real.rpow_add hy]
  congr 2; ring

private lemma tendsto_add_div_rpow_atTop (c : ℝ) :
    Tendsto (fun z : ℝ ↦ ((c + z) / z) ^ (z + c - 1 / 2)) atTop (𝓝 (Real.exp c)) := by
  have hlog_deriv : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hslope : Tendsto (fun h : ℝ ↦ Real.log (1 + h) / h) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using hlog_deriv.tendsto_slope_zero
  have hinv : Tendsto (fun z : ℝ ↦ c / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_add, add_zero, Real.exp_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; rw [div_self hz.ne', Real.one_rpow]
  · have hinv_ne : Tendsto (fun z : ℝ ↦ c / z) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz using div_ne_zero hc hz.ne')
    have h1 : Tendsto (fun z : ℝ ↦ (c + z - 1 / 2) * (c / z)) atTop (𝓝 c) := by
      have hlin : Tendsto (fun z : ℝ ↦ c * (1 + (c - 1 / 2) / z)) atTop (𝓝 c) := by
        have h0 : Tendsto (fun z : ℝ ↦ (c - 1 / 2) / z) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul c
      refine hlin.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; field_simp [hz.ne']; ring
    have hprod :
        Tendsto (fun z : ℝ ↦ (Real.log (1 + c / z) / (c / z)) * ((c + z - 1 / 2) * (c / z)))
          atTop (𝓝 (1 * c)) := (hslope.comp hinv_ne).mul h1
    rw [one_mul] at hprod
    refine ((Real.continuous_exp.tendsto c).comp hprod).congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-c))] with z hz
    have hz_pos : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz
    have hcz_pos : 0 < c + z := by linarith [lt_of_le_of_lt (le_max_right _ _) hz]
    have h1cz : 1 + c / z = (c + z) / z := by field_simp [hz_pos.ne']; ring
    dsimp only [Function.comp_def]
    rw [Real.rpow_def_of_pos (div_pos hcz_pos hz_pos), ← h1cz]
    congr 1; field_simp [div_ne_zero hc hz_pos.ne']; ring

/-- Stirling asymptotic for the continuous Pochhammer symbol
`r(x, y, z) \sim \frac{\sqrt{2\pi}}{\Gamma(x/y)} y^z e^{-z} z^{z + x/y - 1/2}` as `z \to \infty`
for `0 < x` and `0 < y`. -/
theorem isEquivalent_pochhammerCont {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (fun z : ℝ ↦ pochhammerCont x y z) ~[atTop]
      (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi) / Real.Gamma (x / y)) *
        y ^ z * Real.exp (-z) * z ^ (z + x / y - 1 / 2)) := by
  have hshift : Tendsto (fun z : ℝ ↦ x / y + z) atTop atTop :=
    tendsto_atTop_add_const_left atTop (x / y) tendsto_id
  have hst := isEquivalent_Gamma_stirling.comp_tendsto hshift
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hxyz : 0 < x / y + z := by positivity
    dsimp only [Function.comp_def]; positivity)).mp hst
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto
      (fun z : ℝ ↦ (Real.Gamma (x / y + z) /
        (Real.sqrt (2 * Real.pi) * Real.exp (-(x / y + z)) *
          (x / y + z) ^ (x / y + z - 1 / 2))) *
        (Real.exp (-(x / y)) * ((x / y + z) / z) ^ (z + x / y - 1 / 2)))
      atTop (𝓝 (1 * (Real.exp (-(x / y)) * Real.exp (x / y)))) :=
    hratio.mul ((tendsto_add_div_rpow_atTop (x / y)).const_mul _)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hxyz : 0 < x + y * z := by positivity
  have hxy_div : 0 < x / y + z := by positivity
  dsimp only [Pi.div_apply, Function.comp_def]
  rw [pochhammerCont_def, yGamma_eq_rpow_mul_Gamma hy hxyz, yGamma_eq_rpow_mul_Gamma hy hx,
    show (x + y * z) / y = x / y + z by field_simp [hy.ne'],
    show Real.exp (-(x / y + z)) = Real.exp (-(x / y)) * Real.exp (-z) by
      rw [← Real.exp_add]; congr 1; ring,
    show ((x / y + z) / z) ^ (z + x / y - 1 / 2) =
      (x / y + z) ^ (x / y + z - 1 / 2) / z ^ (z + x / y - 1 / 2) by
      rw [Real.div_rpow hxy_div.le hz.le, add_comm z (x / y)],
    show y ^ (x / y + z - 1) * Real.Gamma (x / y + z) /
        (y ^ (x / y - 1) * Real.Gamma (x / y)) =
      y ^ z * (Real.Gamma (x / y + z) / Real.Gamma (x / y)) by
      rw [mul_div_mul_comm, ← Real.rpow_sub hy]; congr 2; ring]
  have hG0 : Real.Gamma (x / y) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hx hy)).ne'
  have hyz0 : y ^ z ≠ 0 := (Real.rpow_pos_of_pos hy z).ne'
  have hsq0 : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hexpz0 : Real.exp (-z) ≠ 0 := (Real.exp_pos _).ne'
  have hexpxy0 : Real.exp (-(x / y)) ≠ 0 := (Real.exp_pos _).ne'
  have hzz0 : z ^ (z + x / y - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
  have hxyzpow0 : (x / y + z) ^ (x / y + z - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hxy_div _).ne'
  field_simp [hG0, hyz0, hsq0, hexpz0, hexpxy0, hzz0, hxyzpow0]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨max 0 (b ^ 2), fun _ hz ↦
    le_trans (Real.le_sqrt_of_sq_le (le_max_right _ _)) (Real.sqrt_le_sqrt hz)⟩

private lemma tendsto_rpow_div_Gamma_atTop (y : ℝ) (hy : 0 ≤ y) :
    Tendsto (fun z : ℝ ↦ y ^ z / Real.Gamma z) atTop (𝓝 0) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; simp [Real.zero_rpow hz.ne']
  · have hlim : Tendsto (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-z * (Real.log z - Real.log y - 1)) * Real.sqrt z) atTop (𝓝 0) := by
      have h_inner : Tendsto (fun z : ℝ ↦ Real.exp (-(z / 2)) * Real.sqrt z) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun z : ℝ ↦ (z / 2) * Real.exp (-(z / 2))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_id.atTop_div_const zero_lt_two)
        refine squeeze_zero' ?_ ?_ hcomp
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _; positivity
        · filter_upwards [eventually_ge_atTop (4 : ℝ)] with z hz
          have hsq : Real.sqrt z ≤ z / 2 := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ z / 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
          rw [mul_comm (z / 2)]; exact mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
      have h_outer : Tendsto (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(z / 2)) * Real.sqrt z)) atTop (𝓝 0) := by
        simpa using h_inner.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      refine squeeze_zero' ?_ ?_ h_outer
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _; positivity
      · filter_upwards [eventually_gt_atTop (Real.exp (Real.log y + 2))] with z hz
        have hz_pos : 0 < z := lt_trans (Real.exp_pos _) hz
        have hlog : Real.log y + 2 < Real.log z := by
          rwa [← Real.log_exp (Real.log y + 2), Real.log_lt_log_iff (Real.exp_pos _) hz_pos]
        have hexp_le : Real.exp (-z * (Real.log z - Real.log y - 1)) ≤ Real.exp (-(z / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-z * (Real.log z - Real.log y - 1)) * Real.sqrt z
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z / 2)) * Real.sqrt z := by gcongr
          _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(z / 2)) * Real.sqrt z) := by ring
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact div_nonneg (Real.rpow_nonneg hy_pos.le _) (Real.Gamma_pos_of_pos hz).le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
      have hz_pos : 0 < z := zero_lt_one.trans hz
      have hG := Real.sqrt_two_pi_mul_rpow_le_Gamma hz_pos
      have hden_pos : 0 < Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z) := by positivity
      calc y ^ z / Real.Gamma z
          ≤ y ^ z / (Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hy_pos.le _) hden_pos hG
        _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-z * (Real.log z - Real.log y - 1)) * Real.sqrt z := by
            rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hz_pos, Real.sqrt_eq_rpow z,
              Real.rpow_def_of_pos hz_pos, mul_assoc (Real.sqrt (2 * Real.pi)), ← Real.exp_add,
              div_eq_mul_inv, mul_inv, ← Real.exp_neg, mul_left_comm,
              mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add, ← Real.exp_add]
            congr 2; ring

private lemma tendsto_regularizedUpperGamma_fixed_right {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun z : ℝ ↦ Real.regularizedUpperGamma z y) atTop (𝓝 1) := by
  have hlim : Tendsto (fun z : ℝ ↦ 1 - TauCeti.regularizedGamma z y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub <| show Tendsto (fun z : ℝ ↦ TauCeti.regularizedGamma z y)
        atTop (𝓝 0) from by
      refine squeeze_zero' ?_ ?_ (tendsto_rpow_div_Gamma_atTop y hy)
      · exact Filter.Eventually.of_forall fun z ↦ TauCeti.regularizedGamma_nonneg z y
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hy]
        have hz_pos : 0 < z := zero_lt_one.trans_le hz
        refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hz_pos).le
        rcases hy.eq_or_lt with rfl | hy_pos
        · simp [Real.zero_rpow hz_pos.ne']
        · have hint : ∫ t in (0 : ℝ)..y, t ^ (z - 1) * Real.exp (-t) ≤
              ∫ _ in (0 : ℝ)..y, y ^ (z - 1) := by
            refine intervalIntegral.integral_mono_on hy_pos.le
              (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 y)
              intervalIntegrable_const fun t ht ↦ ?_
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
              (Real.rpow_nonneg ht.1 _)).trans
              (by rw [mul_one]; exact Real.rpow_le_rpow ht.1 ht.2 (by linarith))
          refine hint.trans_eq ?_
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            show y * y ^ (z - 1) = y ^ (1 + (z - 1)) by rw [Real.rpow_add hy_pos, Real.rpow_one],
            add_sub_cancel]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (Real.regularizedUpperGamma_eq_one_sub hz y).symm

private lemma isEquivalent_regularizedUpperGamma_sub_one_sub {y : ℝ} (hy : 0 ≤ y) :
    (fun z : ℝ ↦ Real.regularizedUpperGamma z y) ~[atTop]
      (fun z : ℝ ↦ 1 - Real.exp (-y) * (y ^ z / Real.Gamma (z + 1))) := by
  have hQ : (fun z : ℝ ↦ Real.regularizedUpperGamma z y) ~[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr
      (tendsto_regularizedUpperGamma_fixed_right hy)
  have hG1 : Tendsto (fun z : ℝ ↦ y ^ z / Real.Gamma (z + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_div_Gamma_atTop y hy)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact div_nonneg (Real.rpow_nonneg hy _) (Real.Gamma_pos_of_pos (by linarith)).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      have hz_pos : 0 < z := zero_lt_one.trans_le hz
      rw [Real.Gamma_add_one hz_pos.ne',
        show y ^ z / (z * Real.Gamma z) = z⁻¹ * (y ^ z / Real.Gamma z) by ring]
      simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hz)
        (div_nonneg (Real.rpow_nonneg hy _) (Real.Gamma_pos_of_pos hz_pos).le)
  have hsub_lim : Tendsto (fun z : ℝ ↦ 1 - Real.exp (-y) * (y ^ z / Real.Gamma (z + 1)))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hG1.const_mul (Real.exp (-y)))
  exact hQ.trans ((Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr hsub_lim).symm

/-- Theorem `\label{30124b}`(a):
`\widetilde{r}((z - 1)^2, 2y, z) \sim (z - 1)^{2z}(e^y - y^z / \Gamma(z + 1))` as `z \to \infty`. -/
theorem isEquivalent_rTildeCont_a {y : ℝ} (hy : 0 ≤ y) :
    (fun z : ℝ ↦ rTildeCont ((z - 1) ^ 2) (2 * y) z) ~[atTop]
      (fun z : ℝ ↦ (z - 1) ^ (2 * z) * (Real.exp y - y ^ z / Real.Gamma (z + 1))) := by
  have hmul := (Asymptotics.IsEquivalent.refl
    (u := fun z : ℝ ↦ (z - 1) ^ (2 * z) * Real.exp y) (l := atTop)).mul
    (isEquivalent_regularizedUpperGamma_sub_one_sub hy)
  have hv : ∀ᶠ z : ℝ in atTop,
      (((fun z : ℝ ↦ (z - 1) ^ (2 * z) * Real.exp y) *
        (fun z : ℝ ↦ 1 - Real.exp (-y) * (y ^ z / Real.Gamma (z + 1)))) z) =
      (z - 1) ^ (2 * z) * (Real.exp y - y ^ z / Real.Gamma (z + 1)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z _
    calc (((fun z : ℝ ↦ (z - 1) ^ (2 * z) * Real.exp y) *
            (fun z : ℝ ↦ 1 - Real.exp (-y) * (y ^ z / Real.Gamma (z + 1)))) z)
      _ = (z - 1) ^ (2 * z) *
            (Real.exp y * (1 - Real.exp (-y) * (y ^ z / Real.Gamma (z + 1)))) := by
          dsimp only [Pi.mul_apply]; ring
      _ = (z - 1) ^ (2 * z) *
            (Real.exp y - y ^ z / Real.Gamma (z + 1)) := by
          rw [mul_sub, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine hmul.congr' ?_ hv
  filter_upwards [eventually_gt_atTop (1 : ℝ), hv] with z hz hzv
  have hsq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz.ne')
  have hpow : ((z - 1) ^ 2) ^ z = (z - 1) ^ (2 * z) := by
    rw [← Real.rpow_two (z - 1), ← Real.rpow_mul (by linarith)]
  have harg : 2 * y * (z - 1) ^ 2 / (2 * (z - 1) ^ 2) = y := by field_simp [hsq]
  dsimp only [Pi.mul_apply, Pi.sub_apply] at hzv ⊢
  rw [hzv, rTildeCont_def, hpow, harg]

private lemma isEquivalent_upperIncompleteGamma_atTop (z : ℝ) :
    (fun y : ℝ ↦ Real.upperIncompleteGamma z y) ~[atTop]
      (fun y : ℝ ↦ y ^ (z - 1) * Real.exp (-y)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiff : Tendsto (fun y : ℝ ↦
      Real.upperIncompleteGamma z y / (y ^ (z - 1) * Real.exp (-y)) - 1) atTop (𝓝 0) := by
    have hbound : Tendsto (fun y : ℝ ↦ |z - 1| / (y - |z - 1|)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-|z - 1|) tendsto_id)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_gt_atTop (|z - 1| + 1)] with y hy
    have hy_pos : 0 < y := by linarith [abs_nonneg (z - 1)]
    have hy_sub : 0 < y - |z - 1| := by linarith
    have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (z - 1) hy_pos
    rw [sub_add_cancel] at hrec
    have htail_le : Real.upperIncompleteGamma (z - 1) y ≤ y⁻¹ * Real.upperIncompleteGamma z y := by
      rw [Real.upperIncompleteGamma_eq_integral hy_pos.le,
        Real.upperIncompleteGamma_eq_integral hy_pos.le, ← integral_const_mul]
      refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hy_pos)
        ((Real.integrableOn_rpow_mul_exp_neg_Ioi hy_pos).const_mul _) measurableSet_Ioi
        fun t (ht : y < t) ↦ ?_
      have ht_pos : 0 < t := hy_pos.trans ht
      have hpow : t ^ (z - 1 - 1) = t⁻¹ * t ^ (z - 1) := by
        rw [show z - 1 - 1 = (-1 : ℝ) + (z - 1) by ring, Real.rpow_add ht_pos, Real.rpow_neg_one]
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hy_pos ht.le) (by positivity)
    have hden_pos : 0 < y ^ (z - 1) * Real.exp (-y) := by positivity
    have hG_nonneg : 0 ≤ Real.upperIncompleteGamma (z - 1) y :=
      Real.upperIncompleteGamma_nonneg (z - 1) y
    have h1 : Real.upperIncompleteGamma z y / (y ^ (z - 1) * Real.exp (-y)) - 1 =
        (z - 1) * Real.upperIncompleteGamma (z - 1) y / (y ^ (z - 1) * Real.exp (-y)) := by
      rw [hrec, add_div, div_self hden_pos.ne', add_sub_cancel_right]
    have h2 : |z - 1| * Real.upperIncompleteGamma (z - 1) y ≤
        |z - 1| * y⁻¹ * Real.upperIncompleteGamma z y := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htail_le (abs_nonneg _)
    have h3 : (1 - |z - 1| * y⁻¹) * Real.upperIncompleteGamma z y ≤
        y ^ (z - 1) * Real.exp (-y) := by
      have habs1 : (z - 1) * Real.upperIncompleteGamma (z - 1) y ≤
          |z - 1| * Real.upperIncompleteGamma (z - 1) y := by have := le_abs_self (z - 1); nlinarith
      calc (1 - |z - 1| * y⁻¹) * Real.upperIncompleteGamma z y
          = Real.upperIncompleteGamma z y - |z - 1| * y⁻¹ * Real.upperIncompleteGamma z y := by
            ring
        _ = ((z - 1) * Real.upperIncompleteGamma (z - 1) y + y ^ (z - 1) * Real.exp (-y)) -
              |z - 1| * y⁻¹ * Real.upperIncompleteGamma z y := by rw [hrec]
        _ ≤ y ^ (z - 1) * Real.exp (-y) := by linarith
    have hfactor_pos : 0 < 1 - |z - 1| * y⁻¹ := by
      have : |z - 1| * y⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hy_pos]; linarith
      linarith
    have h4 : Real.upperIncompleteGamma z y / (y ^ (z - 1) * Real.exp (-y)) ≤
        (1 - |z - 1| * y⁻¹)⁻¹ := by
      rw [div_le_iff₀ hden_pos, mul_comm]
      have hmul := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hfactor_pos.le)
      rwa [inv_mul_cancel_left₀ hfactor_pos.ne', mul_comm (1 - |z - 1| * y⁻¹)⁻¹] at hmul
    rw [Real.norm_eq_abs, h1, abs_div, abs_mul, abs_of_nonneg hG_nonneg, abs_of_pos hden_pos]
    calc |z - 1| * Real.upperIncompleteGamma (z - 1) y / (y ^ (z - 1) * Real.exp (-y))
        ≤ (|z - 1| * y⁻¹ * Real.upperIncompleteGamma z y) / (y ^ (z - 1) * Real.exp (-y)) :=
          div_le_div_of_nonneg_right h2 hden_pos.le
      _ = (|z - 1| * y⁻¹) * (Real.upperIncompleteGamma z y / (y ^ (z - 1) * Real.exp (-y))) := by
          ring
      _ ≤ (|z - 1| * y⁻¹) * (1 - |z - 1| * y⁻¹)⁻¹ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = |z - 1| / (y - |z - 1|) := by field_simp [hy_pos.ne', hy_sub.ne']
  have hlim := hdiff.add_const (1 : ℝ); simp only [sub_add_cancel, zero_add] at hlim; exact hlim

/-- Theorem `\label{30124b}`(b):
`\widetilde{r}((z - 1)^2, 2y, z) \sim y^{z - 1} ((z - 1)^2)^z / \Gamma(z)` as `y \to \infty`
for `0 < z` and `z ≠ 1` (note `((z - 1)^2)^z = (z - 1)^{2z}` for `1 < z`). -/
theorem isEquivalent_rTildeCont_b {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    (fun y : ℝ ↦ rTildeCont ((z - 1) ^ 2) (2 * y) z) ~[atTop]
      (fun y : ℝ ↦ y ^ (z - 1) * ((z - 1) ^ 2) ^ z / Real.Gamma z) := by
  have hsq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz1)
  let f : ℝ → ℝ := fun y ↦ ((z - 1) ^ 2) ^ z * Real.exp y / Real.Gamma z
  let g : ℝ → ℝ := fun y ↦ y ^ (z - 1) * Real.exp (-y)
  have hmul := (Asymptotics.IsEquivalent.refl (u := f) (l := atTop)).mul
    (isEquivalent_upperIncompleteGamma_atTop z)
  have hv : ∀ᶠ y : ℝ in atTop, (f * g) y = y ^ (z - 1) * ((z - 1) ^ 2) ^ z / Real.Gamma z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    calc (f * g) y = (((z - 1) ^ 2) ^ z * y ^ (z - 1) * (Real.exp y * Real.exp (-y))) /
          Real.Gamma z := by dsimp only [f, g, Pi.mul_apply]; ring
      _ = y ^ (z - 1) * ((z - 1) ^ 2) ^ z / Real.Gamma z := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
  refine hmul.congr' ?_ hv
  filter_upwards [eventually_gt_atTop (0 : ℝ), hv] with y _ hyv
  have harg : 2 * y * (z - 1) ^ 2 / (2 * (z - 1) ^ 2) = y := by field_simp [hsq]
  dsimp only [f, g, Pi.mul_apply, Pi.sub_apply] at hyv ⊢
  rw [hyv, rTildeCont_def, Real.regularizedUpperGamma_of_pos_left hz, harg]; ring

/-- Theorem `\label{30124b}`(c):
`x^z \widetilde{r}(x^{-1}, 2(z - 1)^{-2}, z) \sim e^x - x^z / \Gamma(z + 1)` as `z \to \infty`
for `0 < x`. -/
theorem isEquivalent_rTildeCont_c {x : ℝ} (hx : 0 < x) :
    (fun z : ℝ ↦ x ^ z * rTildeCont x⁻¹ (2 / (z - 1) ^ 2) z) ~[atTop]
      (fun z : ℝ ↦ Real.exp x - x ^ z / Real.Gamma (z + 1)) := by
  have hmul := (Asymptotics.IsEquivalent.refl
    (u := fun _ : ℝ ↦ Real.exp x) (l := atTop)).mul
    (isEquivalent_regularizedUpperGamma_sub_one_sub hx.le)
  have hv : ∀ᶠ z : ℝ in atTop,
      (((fun _ : ℝ ↦ Real.exp x) *
        (fun z : ℝ ↦ 1 - Real.exp (-x) * (x ^ z / Real.Gamma (z + 1)))) z) =
      Real.exp x - x ^ z / Real.Gamma (z + 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z _; dsimp only [Pi.mul_apply]
    rw [mul_sub, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine hmul.congr' ?_ hv
  filter_upwards [eventually_gt_atTop (1 : ℝ), hv] with z hz hzv
  have hsq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz.ne')
  have harg : 2 / (z - 1) ^ 2 * (z - 1) ^ 2 / (2 * x⁻¹) = x := by field_simp [hx.ne', hsq]
  have hxz : x ^ z * (x⁻¹) ^ z = 1 := by
    rw [← Real.mul_rpow hx.le (inv_nonneg.mpr hx.le), mul_inv_cancel₀ hx.ne', Real.one_rpow]
  dsimp only [Pi.mul_apply, Pi.sub_apply] at hzv ⊢
  rw [hzv, rTildeCont_def, harg, ← mul_assoc, ← mul_assoc, hxz, one_mul]

/-- Theorem `\label{30124b}`(d):
`x \widetilde{r}(x^{-1}, 2(z - 1)^{-2}, z) \sim (\Gamma(z))^{-1}` as `x \to \infty` for `0 < z`. -/
theorem isEquivalent_rTildeCont_d {z : ℝ} (hz : 0 < z) :
    (fun x : ℝ ↦ x * rTildeCont x⁻¹ (2 / (z - 1) ^ 2) z) ~[atTop]
      (fun _ : ℝ ↦ (Real.Gamma z)⁻¹) := by
  rcases eq_or_ne z 1 with rfl | hz1
  · refine Asymptotics.isEquivalent_of_tendsto_one ?_
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_apply]; rw [rTildeCont_def]; simp [hx.ne']
  · have hsq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz1)
    have hmul := (Asymptotics.IsEquivalent.refl
      (u := fun x : ℝ ↦ x * (x⁻¹) ^ z * Real.exp x / Real.Gamma z) (l := atTop)).mul
      (isEquivalent_upperIncompleteGamma_atTop z)
    have hv : ∀ᶠ x : ℝ in atTop,
        (((fun x : ℝ ↦ x * (x⁻¹) ^ z * Real.exp x / Real.Gamma z) *
          (fun y : ℝ ↦ y ^ (z - 1) * Real.exp (-y))) x) = (Real.Gamma z)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hpow : x * (x⁻¹) ^ z * x ^ (z - 1) = 1 := by
        rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, mul_assoc, ← Real.rpow_add hx,
          show -z + (z - 1) = -1 by ring, Real.rpow_neg_one, mul_inv_cancel₀ hx.ne']
      calc (((fun x : ℝ ↦ x * (x⁻¹) ^ z * Real.exp x / Real.Gamma z) *
              (fun y : ℝ ↦ y ^ (z - 1) * Real.exp (-y))) x)
          = ((x * x⁻¹ ^ z * x ^ (z - 1)) * (Real.exp x * Real.exp (-x))) / Real.Gamma z := by
            dsimp only [Pi.mul_apply]; ring
        _ = (Real.Gamma z)⁻¹ := by
            rw [hpow, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div]
    refine hmul.congr' ?_ hv
    filter_upwards [eventually_gt_atTop (0 : ℝ), hv] with x hx hxv
    have harg : 2 / (z - 1) ^ 2 * (z - 1) ^ 2 / (2 * x⁻¹) = x := by field_simp [hx.ne', hsq]
    dsimp only [Pi.mul_apply, Pi.sub_apply] at hxv ⊢
    rw [hxv, rTildeCont_def, Real.regularizedUpperGamma_of_pos_left hz, harg]; ring

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f : ℝ → ℝ} {a w : ℝ} (haw : a ≤ w) (hfa : 0 ≤ f a)
    (hc : ContinuousOn f (Ici a)) (hd : ∀ t ∈ Ici a, ∃ f', HasDerivAt f f' t ∧ 0 ≤ f') :
    0 ≤ f w := by
  have hm : MonotoneOn f (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) hc (fun t ht ↦ ?_) fun t ht ↦ ?_
    · obtain ⟨_, hdt, _⟩ := hd t (interior_subset ht)
      exact hdt.differentiableAt.differentiableWithinAt
    · obtain ⟨f', hdt, hf'⟩ := hd t (interior_subset ht); rwa [hdt.deriv]
  exact hfa.trans (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr haw) haw)

private lemma log_one_add_quad_bounds {w : ℝ} (hw0 : 0 ≤ w) :
    w - w ^ 2 / 2 ≤ Real.log (1 + w) ∧ Real.log (1 + w) ≤ w - w ^ 2 / 2 + w ^ 3 / 3 := by
  have hlog_c : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) := fun t (ht : 0 ≤ t) ↦
    ((Real.continuousAt_log (by linarith : 1 + t ≠ 0)).comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  refine ⟨?_, ?_⟩
  · have h := nonneg_of_hasDerivAt_nonneg_Ici hw0 (by simp)
      (hlog_c.sub (continuous_id.sub (continuous_pow 2 |>.div_const 2)).continuousOn)
      fun t (ht : 0 ≤ t) ↦ ⟨t ^ 2 / (1 + t), ?_, by positivity⟩
    · simp only [Pi.sub_apply, id_eq] at h; linarith
    · have h1t : 1 + t ≠ 0 := by linarith
      refine (((hasDerivAt_id t).const_add 1).log h1t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)) |>.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [h1t]; ring
  · have h := nonneg_of_hasDerivAt_nonneg_Ici hw0 (by simp)
      (((continuous_id.sub (continuous_pow 2 |>.div_const 2)).add
        (continuous_pow 3 |>.div_const 3)).continuousOn.sub hlog_c)
      fun t (ht : 0 ≤ t) ↦ ⟨t ^ 3 / (1 + t), ?_, by positivity⟩
    · simp only [Pi.sub_apply, Pi.add_apply, id_eq] at h; linarith
    · have h1t : 1 + t ≠ 0 := by linarith
      refine ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 3)).sub
        (((hasDerivAt_id t).const_add 1).log h1t)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [h1t]; ring

private lemma log_one_add_le_three_fourths_mul {w : ℝ} (hw1 : 1 ≤ w) :
    Real.log (1 + w) ≤ (3 / 4 : ℝ) * w := by
  have hlog_c : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 1) := fun t (ht : 1 ≤ t) ↦
    ((Real.continuousAt_log (by linarith : 1 + t ≠ 0)).comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have hf1 : 0 ≤ (3 / 4 : ℝ) * 1 - Real.log (1 + 1) := by
    norm_num; rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he3 : (16 : ℝ) < Real.exp 1 ^ 3 := by
      have hp := pow_lt_pow_left₀ he (by norm_num) (by decide : 3 ≠ 0)
      linarith [show (16 : ℝ) < (2.7182818283 : ℝ) ^ 3 by norm_num]
    have hexp : Real.exp 1 ^ 3 = Real.exp (3 / 4 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have h2 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
      by_contra hlt; push Not at hlt
      have hpos := (Real.exp_pos (3 / 4 : ℝ)).le
      have hsq : Real.exp (3 / 4 : ℝ) ^ 2 < 4 := by nlinarith
      have h4 : Real.exp (3 / 4 : ℝ) ^ 4 < 16 := by nlinarith [sq_nonneg (Real.exp (3 / 4 : ℝ))]
      linarith [hexp, h4, he3]
    linarith
  have h := nonneg_of_hasDerivAt_nonneg_Ici hw1 hf1
    ((continuous_const.mul continuous_id).continuousOn.sub hlog_c)
    fun t (ht : 1 ≤ t) ↦ ⟨3 / 4 - 1 / (1 + t), ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h; linarith
  · have h1t : 1 + t ≠ 0 := by linarith
    refine (((hasDerivAt_id t).const_mul (3 / 4 : ℝ)).sub
      (((hasDerivAt_id t).const_add 1).log h1t)).congr_deriv ?_
    simp only [id_eq, one_div, mul_one]
  · have : 1 / (1 + t) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith

private lemma upperIncompleteGamma_self_div_rpow_eq_integral {z : ℝ} (hz : 0 < z) :
    Real.upperIncompleteGamma z z / (z ^ (z - 1 / 2) * Real.exp (-z)) =
      ∫ u in Ioi (0 : ℝ), (1 + u / Real.sqrt z) ^ (z - 1) * Real.exp (-(Real.sqrt z * u)) := by
  rw [Real.upperIncompleteGamma_eq_integral hz.le]
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hadd := integral_add_right_eq_self (μ := volume)
    ((Ioi z).indicator (fun t : ℝ ↦ t ^ (z - 1) * Real.exp (-t))) z
  have hshift : ∫ t in Ioi z, t ^ (z - 1) * Real.exp (-t) =
      ∫ v in Ioi (0 : ℝ), (v + z) ^ (z - 1) * Real.exp (-(v + z)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← hadd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : 0 < x
    · rw [indicator_of_mem (by simp [mem_Ioi]; linarith : x + z ∈ Ioi z),
        indicator_of_mem (mem_Ioi.mpr hx)]
    · rw [indicator_of_notMem (by simp [mem_Ioi]; linarith : x + z ∉ Ioi z),
        indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
  have hscale := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (v + z) ^ (z - 1) * Real.exp (-(v + z))) 0 hsqrt_pos
  rw [mul_zero, smul_eq_mul] at hscale
  have hscale' : ∫ x in Ioi (0 : ℝ), (x + z) ^ (z - 1) * Real.exp (-(x + z)) =
      Real.sqrt z * ∫ x in Ioi (0 : ℝ),
        (Real.sqrt z * x + z) ^ (z - 1) * Real.exp (-(Real.sqrt z * x + z)) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  rw [hshift, hscale',
    show z ^ (z - 1 / 2) * Real.exp (-z) = Real.sqrt z * (z ^ (z - 1) * Real.exp (-z)) by
      rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hz]; congr 2; ring,
    mul_div_mul_left _ _ hsqrt_pos.ne', ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz.le
  have hbase : Real.sqrt z * u + z = z * (1 + u / Real.sqrt z) := by
    calc Real.sqrt z * u + z = Real.sqrt z * u + Real.sqrt z * Real.sqrt z := by rw [hsq]
      _ = Real.sqrt z * (u + Real.sqrt z) := by ring
      _ = (Real.sqrt z * Real.sqrt z) * (1 + u / Real.sqrt z) := by
          field_simp [hsqrt_pos.ne']; ring
      _ = z * (1 + u / Real.sqrt z) := by rw [hsq]
  rw [show (Real.sqrt z * u + z) ^ (z - 1) * Real.exp (-(Real.sqrt z * u + z)) /
        (z ^ (z - 1) * Real.exp (-z)) =
      ((Real.sqrt z * u + z) ^ (z - 1) / z ^ (z - 1)) *
        (Real.exp (-(Real.sqrt z * u + z)) / Real.exp (-z)) by ring,
    hbase, Real.mul_rpow hz.le (by positivity),
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hz _).ne', ← Real.exp_sub]
  congr 2
  calc -(z * (1 + u / Real.sqrt z)) - -z
      = -(z * (u / Real.sqrt z)) := by ring
    _ = -((Real.sqrt z * Real.sqrt z) * (u / Real.sqrt z)) := by rw [hsq]
    _ = -(Real.sqrt z * u) := by field_simp [hsqrt_pos.ne']

private lemma tendsto_upperIncompleteGamma_self_div_Gamma :
    Tendsto (fun z : ℝ ↦ Real.upperIncompleteGamma z z / Real.Gamma z) atTop (𝓝 (1 / 2)) := by
  let F : ℝ → ℝ → ℝ := fun z u ↦ (1 + u / Real.sqrt z) ^ (z - 1) * Real.exp (-(Real.sqrt z * u))
  let B : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2 / 8)) + Real.exp (-(u / 2))
  have hzw : ∀ z u : ℝ, 0 < z → z * (u / Real.sqrt z) ^ 2 = u ^ 2 := fun z u hz ↦ by
    rw [div_pow, Real.sq_sqrt hz.le]; field_simp [hz.ne']
  have hB_int : IntegrableOn B (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * u ^ 2)) (Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).integrableOn
    have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * u))) (Ioi (0 : ℝ)) := by
      simpa using Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := 1 / 2) (a := 0)
        zero_lt_one (by norm_num) le_rfl
    refine (h1.add h2).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [B, Pi.add_apply]; congr 1 <;> congr 1 <;> ring
  have hF_meas : ∀ᶠ z in atTop, AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    have hcont : ContinuousOn (F z) (Ioi (0 : ℝ)) := fun u (hu : 0 < u) ↦ by
      have hpos : 0 < 1 + u / Real.sqrt z := by positivity
      have hbase : Continuous (fun s : ℝ ↦ 1 + s / Real.sqrt z) :=
        continuous_const.add (continuous_id.div_const (Real.sqrt z))
      exact ((Real.continuousAt_rpow_const (1 + u / Real.sqrt z) (z - 1) (Or.inl hpos.ne')).comp
        (f := fun s : ℝ ↦ 1 + s / Real.sqrt z) hbase.continuousAt).mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousAt |>.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_exp_eq : ∀ z u : ℝ, 0 < z → 0 < u →
      F z u = Real.exp ((z - 1) * Real.log (1 + u / Real.sqrt z) - z * (u / Real.sqrt z)) := by
    intro z u hz hu
    have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
    dsimp only [F]; rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; congr 1
    have hzu : Real.sqrt z * u = z * (u / Real.sqrt z) := by
      have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz.le
      field_simp [hsqrt_pos.ne']; linarith
    rw [hzu]; ring
  have hF_bound : ∀ᶠ z in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F z u‖ ≤ B u := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hz_pos : 0 < z := by linarith
    have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
    have hsqrt_ge2 : 2 ≤ Real.sqrt z := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num; linarith)
    set w : ℝ := u / Real.sqrt z
    have hw_pos : 0 < w := div_pos hu hsqrt_pos
    rw [Real.norm_of_nonneg (by dsimp only [F]; positivity), hF_exp_eq z u hz_pos hu]
    dsimp only [B]
    rcases le_or_gt w 1 with hw1 | hw1
    · have hlog_hi := (log_one_add_quad_bounds hw_pos.le).2
      have hcube : w ^ 3 ≤ w ^ 2 := by nlinarith
      have hzw_u := hzw z u hz_pos
      have hexp_le : (z - 1) * Real.log (1 + w) - z * w ≤ -(u ^ 2 / 8) := by
        have h1 : (z - 1) * Real.log (1 + w) - z * w ≤
            (z - 1) * (w - w ^ 2 / 2 + w ^ 3 / 3) - z * w := by nlinarith
        nlinarith [sq_nonneg w]
      exact (Real.exp_le_exp.mpr hexp_le).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have hlog := log_one_add_le_three_fourths_mul hw1.le
      have hzw_u : z * w = Real.sqrt z * u := by
        dsimp only [w]; have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz_pos.le
        field_simp [hsqrt_pos.ne']; linarith
      have hexp_le : (z - 1) * Real.log (1 + w) - z * w ≤ -(u / 2) := by
        have h1 : (z - 1) * Real.log (1 + w) - z * w ≤
            (z - 1) * ((3 / 4 : ℝ) * w) - z * w := by nlinarith
        nlinarith
      exact (Real.exp_le_exp.mpr hexp_le).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  have hF_lim : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun z : ℝ ↦ F z u) atTop (𝓝 (Real.exp (-((1 / 2 : ℝ) * u ^ 2)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hw_top : Tendsto (fun z : ℝ ↦ u / Real.sqrt z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    have hexp_lim : Tendsto
        (fun z : ℝ ↦ (z - 1) * Real.log (1 + u / Real.sqrt z) - z * (u / Real.sqrt z))
        atTop (𝓝 (-((1 / 2 : ℝ) * u ^ 2))) := by
      have hlo_lim : Tendsto
          (fun z : ℝ ↦ -((1 / 2 : ℝ) * u ^ 2) - (u / Real.sqrt z - (u / Real.sqrt z) ^ 2 / 2))
          atTop (𝓝 (-((1 / 2 : ℝ) * u ^ 2))) := by
        simpa using tendsto_const_nhds.sub (hw_top.sub ((hw_top.pow 2).div_const 2))
      have hhi_lim : Tendsto
          (fun z : ℝ ↦ -((1 / 2 : ℝ) * u ^ 2) +
            ((z - 1) / z) * (u ^ 3 / (3 * Real.sqrt z)) -
            (u / Real.sqrt z - (u / Real.sqrt z) ^ 2 / 2))
          atTop (𝓝 (-((1 / 2 : ℝ) * u ^ 2))) := by
        have hzz : Tendsto (fun z : ℝ ↦ (z - 1) / z) atTop (𝓝 1) := by
          have h1 : Tendsto (fun z : ℝ ↦ (1 : ℝ) - (1 : ℝ) / z) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; field_simp [hz.ne']
        have hc : Tendsto (fun z : ℝ ↦ u ^ 3 / (3 * Real.sqrt z)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.const_mul_atTop (by norm_num))
        simpa using ((tendsto_const_nhds.add (hzz.mul hc)).sub
          (hw_top.sub ((hw_top.pow 2).div_const 2)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
        have hz_pos : 0 < z := zero_lt_one.trans hz
        set w : ℝ := u / Real.sqrt z
        have hlo := (log_one_add_quad_bounds (div_pos hu (Real.sqrt_pos.mpr hz_pos)).le).1
        have hzw_u := hzw z u hz_pos
        have h1 : (z - 1) * (w - w ^ 2 / 2) - z * w ≤ (z - 1) * Real.log (1 + w) - z * w := by
          nlinarith
        nlinarith
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
        have hz_pos : 0 < z := zero_lt_one.trans hz
        have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
        set w : ℝ := u / Real.sqrt z
        have hhi := (log_one_add_quad_bounds (div_pos hu hsqrt_pos).le).2
        have hzw_u := hzw z u hz_pos
        have hcube : (z - 1) * (w ^ 3 / 3) = ((z - 1) / z) * (u ^ 3 / (3 * Real.sqrt z)) := by
          dsimp only [w]; have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz_pos.le
          field_simp [hz_pos.ne', hsqrt_pos.ne']; exact hsq.symm
        have h1 : (z - 1) * Real.log (1 + w) - z * w ≤
            (z - 1) * (w - w ^ 2 / 2 + w ^ 3 / 3) - z * w := by nlinarith
        nlinarith
    refine ((Real.continuous_exp.tendsto _).comp hexp_lim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; exact (hF_exp_eq z u hz hu).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence B hF_meas hF_bound hB_int hF_lim
  have hg_val : ∫ a : ℝ in Ioi (0 : ℝ), Real.exp (-((1 / 2 : ℝ) * a ^ 2)) =
      Real.sqrt (2 * Real.pi) / 2 := by
    simpa [one_div, div_inv_eq_mul, mul_comm Real.pi 2] using integral_gaussian_Ioi (1 / 2 : ℝ)
  rw [hg_val] at hdct
  have hst_inv : Tendsto
      (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z - 1 / 2)) / Real.Gamma z)
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact (Real.Gamma_pos_of_pos hz).ne')).mp isEquivalent_Gamma_stirling.symm
  have hprod := (hdct.mul hst_inv).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) / 2 * 1) = 1 / 2 by
      field_simp [hpi_ne]] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [← upperIncompleteGamma_self_div_rpow_eq_integral hz]
  have hG0 : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
  have hrp0 : z ^ (z - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
  have hexp0 : Real.exp (-z) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hpi_ne, hG0, hrp0, hexp0]

/-- Theorem `\label{30124b}`(e):
`\widetilde{r}(1, 2z / (z - 1)^2, z) \sim \frac{1}{2} e^z` as `z \to \infty`. -/
theorem isEquivalent_rTildeCont_e :
    (fun z : ℝ ↦ rTildeCont 1 (2 * z / (z - 1) ^ 2) z) ~[atTop]
      (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.exp z) := by
  have hQ : (fun z : ℝ ↦ Real.regularizedUpperGamma z z) ~[atTop] (fun _ : ℝ ↦ (1 / 2 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto (by norm_num)).mpr
      (tendsto_upperIncompleteGamma_self_div_Gamma.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz using
          (Real.regularizedUpperGamma_of_pos_left hz z).symm))
  have hmul := (Asymptotics.IsEquivalent.refl
    (u := fun z : ℝ ↦ Real.exp z) (l := atTop)).mul hQ
  have hv : ∀ᶠ z : ℝ in atTop,
      ((fun z : ℝ ↦ Real.exp z) * fun _ : ℝ ↦ (1 / 2 : ℝ)) z = (1 / 2 : ℝ) * Real.exp z :=
    Filter.Eventually.of_forall fun z ↦ by dsimp only [Pi.mul_apply]; ring
  refine hmul.congr' ?_ hv
  filter_upwards [eventually_gt_atTop (1 : ℝ), hv] with z hz hzv
  have hsq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz.ne')
  have harg : 2 * z / (z - 1) ^ 2 * (z - 1) ^ 2 / (2 * 1) = z := by field_simp [hsq]
  dsimp only [Pi.mul_apply, Pi.sub_apply] at hzv ⊢
  rw [hzv, rTildeCont_def, Real.one_rpow, one_mul, harg]

end Papers.arxiv_2401_10004

end
