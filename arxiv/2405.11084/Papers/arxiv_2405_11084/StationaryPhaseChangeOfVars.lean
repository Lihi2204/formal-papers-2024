module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_11084.StationaryPhaseProfiles

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Amplitude Perturbation and Change-of-Variables Profile Estimates for Gonek's Integral

This module provides the amplitude-perturbation, endpoint-truncation, and change-of-variables
profile derivative estimates needed for Lemma 2.8 of
`arXiv:2405.11084v2` (Gonek 1984, Lemmas 2 and 3).

## Main declarations

* `Papers.arxiv_2405_11084.rpow_sub_half_mul_self`
* `Papers.arxiv_2405_11084.rpow_le_ten_pow_mul`
* `Papers.arxiv_2405_11084.continuousOn_exp_gonekPhase`
* `Papers.arxiv_2405_11084.continuousOn_gonekIntegrand`
* `Papers.arxiv_2405_11084.norm_integral_gonekAmp_sub_const_le`
* `Papers.arxiv_2405_11084.norm_integral_gonekAmp_near_left_le`
* `Papers.arxiv_2405_11084.norm_integral_gonekAmp_near_right_le`
* `Papers.arxiv_2405_11084.profileQuotientDeriv`
* `Papers.arxiv_2405_11084.hasDerivAt_profileQuotient_and_bound`

## Source correspondence

All references are to `arXiv:2405.11084v2`:

* `\label{lem:gonekLem8}`: amplitude perturbation and profile quotient derivative bounds.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral
open scoped Real

namespace Papers.arxiv_2405_11084

lemma rpow_sub_half_mul_self {x σ : ℝ} (hx : 0 < x) :
    x ^ (σ - 1 / 2) * x = x ^ (σ + 1 / 2) := by
  conv_lhs => arg 2; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; ring

lemma rpow_le_ten_pow_mul {a b σ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 10 * a)
    (hσ : 1 / 10 ≤ σ) : a ^ (σ - 1 / 2) ≤ 10 ^ 10 * b ^ (σ - 1 / 2) := by
  have hb : 0 < b := ha.trans_le hab
  have heq : a = (a / b) * b := by field_simp [hb.ne']
  rw [heq, Real.mul_rpow (by positivity) hb.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb.le _)
  calc (a / b) ^ (σ - 1 / 2) ≤ (a / b) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hb).mpr hab) (by linarith)
    _ = b / a := by rw [Real.rpow_neg_one, inv_div]
    _ ≤ 10 := (div_le_iff₀ ha).mpr hba
    _ ≤ 10 ^ 10 := by norm_num

lemma continuousOn_exp_gonekPhase {u p q : ℝ} (hu : 0 < u) (hp : 0 < p) :
    ContinuousOn (fun t : ℝ ↦ Complex.exp (I * (gonekPhase u t : ℂ))) (Icc p q) :=
  Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn fun _ ht ↦
      (hasDerivAt_gonekPhase hu (hp.trans_le ht.1)).continuousAt.continuousWithinAt))

lemma continuousOn_gonekIntegrand {a u σ b : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1)
    (hu : 0 < u) (hba : b ≤ 20 * a) :
    ContinuousOn (fun t : ℝ ↦
      ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))) (Icc a b) :=
  ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
    (gonekAmp_props ha hσ1 hσ2 hm (by linarith [ht.1])
      (by linarith [ht.2])).2.1.continuousAt.continuousWithinAt)
    (continuousOn_exp_gonekPhase hu (by linarith))

private lemma norm_integral_exp_gonekPhase_le_len {u p q : ℝ} (hpq : p ≤ q) :
    ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤ q - p := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun t : ℝ ↦ Complex.exp (I * (gonekPhase u t : ℂ))) (a := p) (b := q) fun t _ ↦ by
      rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
  rwa [abs_of_nonneg (sub_nonneg.mpr hpq), one_mul] at hb

private lemma abs_log_div_ge_of_lt {t u D : ℝ} (ht0 : 0 < t) (hu0 : 0 < u) (htu : t < u)
    (huD : u ≤ D) : (u - t) / D ≤ |-Real.log (t / u)| := by
  rw [abs_neg, abs_of_neg (Real.log_neg (by positivity) ((div_lt_one hu0).mpr htu))]
  have hup := Real.log_le_sub_one_of_pos (div_pos ht0 hu0)
  have hsub : 1 - t / u = (u - t) / u := by field_simp [hu0.ne']
  have hdiv : (u - t) / D ≤ (u - t) / u :=
    div_le_div_of_nonneg_left (by linarith) hu0 huD
  linarith

private lemma abs_log_div_ge_of_gt {t u D : ℝ} (hu0 : 0 < u) (hut : u < t)
    (htD : t ≤ D) : (t - u) / D ≤ |-Real.log (t / u)| := by
  have ht0 : 0 < t := hu0.trans hut
  rw [abs_neg, abs_of_pos (Real.log_pos ((one_lt_div hu0).mpr hut))]
  have hinv := Real.one_sub_inv_le_log_of_pos (div_pos ht0 hu0)
  have hsub : 1 - (t / u)⁻¹ = (t - u) / t := by field_simp [ht0.ne', hu0.ne']
  have hdiv : (t - u) / D ≤ (t - u) / t :=
    div_le_div_of_nonneg_left (by linarith) ht0 htD
  linarith

private lemma gonekAmp_sub_const_linear_error_le {a u σ : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1)
    (hu1 : a / 2 ≤ u) (hu2 : u ≤ 20 * a) {t : ℝ} (ht1 : a / 2 ≤ t) (ht2 : t ≤ 20 * a) :
    |gonekAmp σ m t - gonekAmp σ m u - gonekAmpDeriv σ m u * (t - u)| ≤
      3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * (Real.log a) ^ m * |t - u| ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hloga_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hM2_nn : 0 ≤ 3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * (Real.log a) ^ m := by positivity
  have hsub : uIcc u t ⊆ Icc (a / 2) (20 * a) := fun x hx ↦ by
    rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ ↦ gonekAmp σ m x - gonekAmp σ m u - gonekAmpDeriv σ m u * (x - u))
    (f' := fun x : ℝ ↦ gonekAmpDeriv σ m x - gonekAmpDeriv σ m u)
    (C := 3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * (Real.log a) ^ m * |t - u|)
    (fun x (hx : x ∈ uIcc u t) ↦ by
      have hd1 := ((gonekAmp_props (t := x) ha hσ1 hσ2 hm (hsub hx).1 (hsub hx).2).2.1).sub_const
        (gonekAmp σ m u)
      have hd2 : HasDerivAt (fun y : ℝ ↦ gonekAmpDeriv σ m u * (y - u))
          (gonekAmpDeriv σ m u) x :=
        (((hasDerivAt_id x).sub_const u).const_mul (gonekAmpDeriv σ m u)).congr_deriv (by simp)
      exact (hd1.sub hd2).hasDerivWithinAt)
    (fun x (hx : x ∈ uIcc u t) ↦ by
      rw [Real.norm_eq_abs]
      have hxu : |x - u| ≤ |t - u| := by
        rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact ((gonekAmp_props (t := x) ha hσ1 hσ2 hm
        (hsub hx).1 (hsub hx).2).2.2.2 u ⟨hu1, hu2⟩).trans
        (mul_le_mul_of_nonneg_left hxu hM2_nn))
    (convex_uIcc u t) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hz : gonekAmp σ m u - gonekAmp σ m u - gonekAmpDeriv σ m u * (u - u) = 0 := by ring
  rw [hz, sub_zero] at hmv
  exact hmv.trans_eq (by ring)

private lemma abs_gonek_quotient_deriv_le {a u σ b' : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1)
    (hu1 : a / 2 < u) (hu2 : u ≤ 20 * a) (hb'u : b' ≤ 2 * u) (hb'a : b' ≤ 10 * a)
    {t : ℝ} (ht_lo : a ≤ t) (ht_hi : t ≤ b') (htfar : 1 ≤ |t - u|)
    (hl : |t - u| / (800 * a) ≤ |Real.log (t / u)|) (hln : Real.log (t / u) ≠ 0) :
    |-gonekAmpDeriv σ m t / Real.log (t / u) +
        (gonekAmp σ m t - gonekAmp σ m u) / (t * (Real.log (t / u)) ^ 2)| ≤
      (10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hpos : 0 < |t - u| := by linarith
  have hloga_nn : 0 ≤ (Real.log a) ^ m := pow_nonneg (Real.log_nonneg (by linarith)) m
  have ha_pow2 : a * a ^ (σ - 5 / 2) = a ^ (σ - 3 / 2) := by
    rw [mul_comm]; convert rpow_sub_half_mul_self (σ := σ - 2) ha0 using 2 <;> ring_nf
  let M1 : ℝ := 42 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m
  let M2 : ℝ := 3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * (Real.log a) ^ m
  have hM1_nn : 0 ≤ M1 := by dsimp [M1]; positivity
  let R : ℝ := gonekAmp σ m t - gonekAmp σ m u - gonekAmpDeriv σ m u * (t - u)
  let R' : ℝ := gonekAmpDeriv σ m t - gonekAmpDeriv σ m u
  have hR_le : |R| ≤ M2 * |t - u| ^ 2 :=
    gonekAmp_sub_const_linear_error_le ha hσ1 hσ2 hm hu1.le hu2 (by linarith) (by linarith)
  have hR'_le : |R'| ≤ M2 * |t - u| :=
    (gonekAmp_props (t := t) ha hσ1 hσ2 hm (by linarith) (by linarith)).2.2.2 u ⟨hu1.le, hu2⟩
  have heq : -gonekAmpDeriv σ m t / Real.log (t / u) +
        (gonekAmp σ m t - gonekAmp σ m u) / (t * (Real.log (t / u)) ^ 2) =
      -R' / Real.log (t / u) + R / (t * (Real.log (t / u)) ^ 2) -
        gonekAmpDeriv σ m u * (phaseProfile (t / u) / ((t / u) * (Real.log (t / u)) ^ 2)) := by
    dsimp [R, R']; rw [phaseProfile_def]; field_simp [ht0.ne', hu0.ne', hln]; ring
  have ht1 : |(-R') / Real.log (t / u)| ≤
      2400000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by
    rw [abs_div, abs_neg]
    calc |R'| / |Real.log (t / u)| ≤ (M2 * |t - u|) / (|t - u| / (800 * a)) :=
          div_le_div₀ (by positivity) hR'_le (by positivity) hl
      _ = 800 * a * M2 := by field_simp [hpos.ne', ha0.ne']
      _ = 2400000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by
          dsimp [M2]; rw [← ha_pow2]; ring
  have ht2 : |R / (t * (Real.log (t / u)) ^ 2)| ≤
      3840000000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by
    rw [abs_div, abs_mul, abs_of_pos ht0, abs_pow]
    have hden : (a / 2) * (|t - u| / (800 * a)) ^ 2 ≤ t * |Real.log (t / u)| ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hl 2)
        (by positivity) (by positivity)
    calc |R| / (t * |Real.log (t / u)| ^ 2)
        ≤ (M2 * |t - u| ^ 2) / ((a / 2) * (|t - u| / (800 * a)) ^ 2) :=
          div_le_div₀ (by positivity) hR_le (by positivity) hden
      _ = 1280000 * a * M2 := by field_simp [hpos.ne', ha0.ne']; ring
      _ = 3840000000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by
          dsimp [M2]; rw [← ha_pow2]; ring
  have ht3 :
      |gonekAmpDeriv σ m u * (phaseProfile (t / u) / ((t / u) * (Real.log (t / u)) ^ 2))| ≤
      107520000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by
    have hr0 : 0 < t / u := div_pos ht0 hu0
    have hq_le : phaseProfile (t / u) ≤ 40 * (t / u - 1) ^ 2 := by
      have hup := Real.log_le_sub_one_of_pos hr0
      rw [phaseProfile_def]
      have h1 : (t / u) * Real.log (t / u) - t / u + 1 ≤ (t / u) * (t / u - 1) - t / u + 1 := by
        linarith [mul_le_mul_of_nonneg_left hup hr0.le]
      have h2 : (t / u) * (t / u - 1) - t / u + 1 = (t / u - 1) ^ 2 := by ring
      linarith [sq_nonneg (t / u - 1)]
    have hq_nn : 0 ≤ phaseProfile (t / u) := by
      by_cases hr1 : t / u = 1
      · rw [phaseProfile_def, hr1]; norm_num
      · exact (phaseProfile_pos_of_ne_one hr0 hr1).le
    have hr_lo : (1 / 40 : ℝ) ≤ t / u := (le_div_iff₀ hu0).mpr (by linarith)
    have hden3 : (1 / 40 : ℝ) * ((t / u - 1) / 40) ^ 2 ≤ (t / u) * |Real.log (t / u)| ^ 2 := by
      have h1 : |t / u - 1| / 40 ≤ |Real.log (t / u)| := by
        have hdiv_eq : |t / u - 1| / 40 = |t - u| / (40 * u) := by
          rw [show t / u - 1 = (t - u) / u by field_simp [hu0.ne'], abs_div, abs_of_pos hu0]; ring
        rw [hdiv_eq]
        rcases lt_trichotomy t u with hlt | rfl | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
          have hle := abs_log_div_ge_of_lt ht0 hu0 hlt le_rfl
          rw [abs_neg] at hle
          exact (div_le_div_of_nonneg_left (by linarith) hu0 (by linarith)).trans hle
        · simp
        · rw [abs_of_pos (sub_pos.mpr hgt)]
          have hle := abs_log_div_ge_of_gt (D := 40 * u) hu0 hgt (by linarith)
          rw [abs_neg] at hle
          exact hle
      calc (1 / 40 : ℝ) * ((t / u - 1) / 40) ^ 2
          = (1 / 40) * (|t / u - 1| / 40) ^ 2 := by simp [div_pow, sq_abs]
        _ ≤ (t / u) * |Real.log (t / u)| ^ 2 :=
          mul_le_mul hr_lo (pow_le_pow_left₀ (by positivity) h1 2) (by positivity) (by positivity)
    have htu_ne : t - u ≠ 0 :=
      sub_ne_zero.mpr (by intro h; rw [h, sub_self, abs_zero] at htfar; linarith)
    have hpos_den : 0 < (1 / 40 : ℝ) * ((t / u - 1) / 40) ^ 2 := by
      have : t / u - 1 ≠ 0 := fun h ↦
        htu_ne (sub_eq_zero.mpr ((div_eq_one_iff_eq hu0.ne').mp (sub_eq_zero.mp h)))
      positivity
    have hratio : ((40 * (t / u - 1) ^ 2) / ((1 / 40 : ℝ) * ((t / u - 1) / 40) ^ 2)) = 2560000 := by
      field_simp [hu0.ne', htu_ne]; ring
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hr0, abs_pow, abs_of_nonneg hq_nn]
    calc |gonekAmpDeriv σ m u| * (phaseProfile (t / u) / ((t / u) * |Real.log (t / u)| ^ 2))
        ≤ M1 * ((40 * (t / u - 1) ^ 2) / ((1 / 40 : ℝ) * ((t / u - 1) / 40) ^ 2)) :=
          mul_le_mul (gonekAmp_props (t := u) ha hσ1 hσ2 hm hu1.le hu2).2.2.1
            (div_le_div₀ (by positivity) hq_le hpos_den hden3) (by positivity) hM1_nn
      _ = 2560000 * M1 := by rw [hratio]; ring
      _ = 107520000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by dsimp [M1]; ring
  rw [heq]
  have htri : |-R' / Real.log (t / u) + R / (t * (Real.log (t / u)) ^ 2) -
        gonekAmpDeriv σ m u * (phaseProfile (t / u) / ((t / u) * (Real.log (t / u)) ^ 2))| ≤
      |(-R') / Real.log (t / u)| + |R / (t * (Real.log (t / u)) ^ 2)| +
      |gonekAmpDeriv σ m u * (phaseProfile (t / u) / ((t / u) * (Real.log (t / u)) ^ 2))| := by
    refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
    ring_nf
  have hsum_coeff : 2400000 * (10 : ℝ) ^ 10 + 3840000000 * (10 : ℝ) ^ 10 +
      107520000 * (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 20 := by norm_num
  have ha35 : 0 ≤ a ^ (σ - 3 / 2) * (Real.log a) ^ m :=
    mul_nonneg (Real.rpow_nonneg ha0.le _) hloga_nn
  calc _ ≤ (2400000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m +
            3840000000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m) +
            107520000 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m :=
          htri.trans (add_le_add (add_le_add ht1 ht2) ht3)
    _ = (2400000 * (10 : ℝ) ^ 10 + 3840000000 * (10 : ℝ) ^ 10 + 107520000 * (10 : ℝ) ^ 10) *
          (a ^ (σ - 3 / 2) * (Real.log a) ^ m) := by ring
    _ ≤ (10 : ℝ) ^ 20 * (a ^ (σ - 3 / 2) * (Real.log a) ^ m) :=
          mul_le_mul_of_nonneg_right hsum_coeff ha35
    _ = (10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by ring

private lemma norm_integral_gonekAmp_sub_const_away_le {a u σ b' p q : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1)
    (hu1 : a / 2 < u) (hu2 : u ≤ 20 * a) (hb'u : b' ≤ 2 * u) (hb'a : b' ≤ 10 * a)
    (hap : a ≤ p) (hpq : p ≤ q) (hqb' : q ≤ b') (hfar : ∀ t ∈ Icc p q, 1 ≤ |t - u|) :
    ‖∫ t in p..q, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  have hloga_nn : 0 ≤ (Real.log a) ^ m := pow_nonneg (Real.log_nonneg (by linarith)) m
  let M1 : ℝ := 42 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m
  let M2 : ℝ := 3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * (Real.log a) ^ m
  have hM1_nn : 0 ≤ M1 := by dsimp [M1]; positivity
  have hM2_nn : 0 ≤ M2 := by dsimp [M2]; positivity
  have ha_pow : a * a ^ (σ - 3 / 2) = a ^ (σ - 1 / 2) := by
    rw [mul_comm]; convert rpow_sub_half_mul_self (σ := σ - 1) ha0 using 2 <;> ring_nf
  have hG_lip : ∀ t ∈ Icc (a / 2) (20 * a), |gonekAmp σ m t - gonekAmp σ m u| ≤ M1 * |t - u| := by
    intro t ht
    simpa [Real.norm_eq_abs, M1] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (hx : x ∈ Icc (a / 2) (20 * a)) ↦
        (gonekAmp_props (t := x) ha hσ1 hσ2 hm hx.1 hx.2).2.1.hasDerivWithinAt)
      (fun x (hx : x ∈ Icc (a / 2) (20 * a)) ↦ by
        rw [Real.norm_eq_abs]; exact (gonekAmp_props (t := x) ha hσ1 hσ2 hm hx.1 hx.2).2.2.1)
      (convex_Icc (a / 2) (20 * a)) ⟨hu1.le, hu2⟩ ht
  let H : ℝ → ℝ := fun t ↦ -(gonekAmp σ m t - gonekAmp σ m u) / Real.log (t / u)
  let H' : ℝ → ℝ := fun t ↦ -gonekAmpDeriv σ m t / Real.log (t / u) +
    (gonekAmp σ m t - gonekAmp σ m u) / (t * (Real.log (t / u)) ^ 2)
  have hlog_lo : ∀ t ∈ Icc p q,
      |t - u| / (800 * a) ≤ |Real.log (t / u)| ∧ Real.log (t / u) ≠ 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hne : t ≠ u := fun h ↦ by
      have := hfar t ht; rw [h, sub_self, abs_zero] at this; linarith
    have h1 : |t - u| / (800 * a) ≤ |Real.log (t / u)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt), show -(t - u) = u - t by ring]
        simpa [abs_neg] using abs_log_div_ge_of_lt ht0 hu0 hlt (by linarith)
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        simpa [abs_neg] using abs_log_div_ge_of_gt hu0 hgt (by linarith [ht.2])
    refine ⟨h1, fun h0 ↦ ?_⟩
    rw [h0, abs_zero] at h1
    have : 0 < |t - u| / (800 * a) := div_pos (by linarith [hfar t ht]) (by positivity)
    linarith
  have hH_bd : ∀ t ∈ Icc p q,
      |H t| ≤ 33600 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    intro t ht
    have hl := (hlog_lo t ht).1
    have hpos : 0 < |t - u| := by linarith [hfar t ht]
    dsimp [H]; rw [abs_div, abs_neg]
    calc |gonekAmp σ m t - gonekAmp σ m u| / |Real.log (t / u)|
        ≤ (M1 * |t - u|) / (|t - u| / (800 * a)) :=
          div_le_div₀ (by positivity) (hG_lip t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            (by positivity) hl
      _ = 800 * a * M1 := by field_simp [hpos.ne', ha0.ne']
      _ = 33600 * (10 : ℝ) ^ 10 * (a * a ^ (σ - 3 / 2)) * (Real.log a) ^ m := by dsimp [M1]; ring
      _ = 33600 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by rw [ha_pow]
  have hH'_bd : ∀ t ∈ Icc p q, |H' t| ≤ (10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m :=
    fun t ht ↦ abs_gonek_quotient_deriv_le ha hσ1 hσ2 hm hu1 hu2 hb'u hb'a
      (hap.trans ht.1) (ht.2.trans hqb') (hfar t ht) (hlog_lo t ht).1 (hlog_lo t ht).2
  have hH_hd : ∀ t ∈ Icc p q, HasDerivAt H (H' t) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    have hln := (hlog_lo t ht).2
    have hg_hd := (gonekAmp_props (t := t) ha hσ1 hσ2 hm
      (by linarith [ht.1]) (by linarith [ht.2])).2.1
    have h2 := (Real.hasDerivAt_log (div_pos ht0 hu0).ne').comp t ((hasDerivAt_id t).div_const u)
    refine (((hg_hd.sub_const (gonekAmp σ m u)).neg).div h2 hln).congr_deriv ?_
    dsimp [H']; field_simp [ht0.ne', hu0.ne', hln]; ring
  have he_hd : ∀ t ∈ Icc p q,
      HasDerivAt (fun x : ℝ ↦ (-I) * Complex.exp (I * (gonekPhase u x : ℂ)))
      ((-Real.log (t / u) : ℝ) * Complex.exp (I * (gonekPhase u t : ℂ))) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 := ((hasDerivAt_gonekPhase hu0 ht0).ofReal_comp.const_mul I).cexp.const_mul (-I)
    refine h1.congr_deriv ?_
    simp only [ofReal_neg]
    calc -I * (Complex.exp (I * (gonekPhase u t : ℂ)) * (I * -((Real.log (t / u) : ℝ) : ℂ)))
        = (-(I * I)) * (-((Real.log (t / u) : ℝ) : ℂ) *
            Complex.exp (I * (gonekPhase u t : ℂ))) := by ring
      _ = -((Real.log (t / u) : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)) := by
          rw [I_mul_I, neg_neg, one_mul]
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ Real.log (x / u)) (Icc p q) :=
    Real.continuousOn_log.comp (continuousOn_id.div_const u) fun x hx ↦
      (div_pos (by linarith [hx.1]) hu0).ne'
  have hgd_cont : ContinuousOn (gonekAmpDeriv σ m) (Icc p q) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (M2 + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    have hlip := (gonekAmp_props (t := y) ha hσ1 hσ2 hm
      (by linarith [hy.1]) (by linarith [hy.2])).2.2.2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |gonekAmpDeriv σ m y - gonekAmpDeriv σ m x|
        ≤ M2 * |y - x| := hlip
      _ ≤ M2 * (ε / (M2 + 1)) := mul_le_mul_of_nonneg_left hxy.le hM2_nn
      _ < (M2 + 1) * (ε / (M2 + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hH'_cont : ContinuousOn H' (Icc p q) :=
    ContinuousOn.add (hgd_cont.neg.div hlog_cont fun x hx ↦ (hlog_lo x hx).2)
      (((ContinuousOn.sub (fun x hx ↦ (gonekAmp_props (t := x) ha hσ1 hσ2 hm
        (by linarith [hx.1]) (by linarith [hx.2])).2.1.continuousAt.continuousWithinAt)
        continuousOn_const)).div (continuousOn_id.mul (hlog_cont.pow 2)) fun x hx ↦
        mul_ne_zero (by linarith [hx.1]) (pow_ne_zero 2 (hlog_lo x hx).2))
  have hexp_pq : ContinuousOn (fun x : ℝ ↦ Complex.exp (I * (gonekPhase u x : ℂ))) (Icc p q) :=
    continuousOn_exp_gonekPhase hu0 (by linarith)
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (u := fun x : ℝ ↦ (H x : ℂ)) (v := fun x : ℝ ↦ (-I) * Complex.exp (I * (gonekPhase u x : ℂ)))
    (u' := fun x : ℝ ↦ (H' x : ℂ))
    (v' := fun x : ℝ ↦ ((-Real.log (x / u) : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u x : ℂ)))
    (fun x hx ↦ by
      rw [Set.uIcc_of_le hpq] at hx
      exact (hH_hd x hx).ofReal_comp.continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [Set.uIcc_of_le hpq] at hx; exact (he_hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [min_eq_left hpq, max_eq_right hpq] at hx
      exact (hH_hd x (Ioo_subset_Icc_self hx)).ofReal_comp)
    (fun x hx ↦ by
      rw [min_eq_left hpq, max_eq_right hpq] at hx
      exact he_hd x (Ioo_subset_Icc_self hx))
    ((Complex.continuous_ofReal.comp_continuousOn hH'_cont).intervalIntegrable_of_Icc hpq)
    (((Complex.continuous_ofReal.comp_continuousOn hlog_cont.neg).mul
      hexp_pq).intervalIntegrable_of_Icc hpq)
  have hsplit_int : ∫ x in p..q, ((gonekAmp σ m x - gonekAmp σ m u : ℝ) : ℂ) *
      Complex.exp (I * (gonekPhase u x : ℂ)) =
      ((H q : ℂ) * (-I * Complex.exp (I * (gonekPhase u q : ℂ))) -
        (H p : ℂ) * (-I * Complex.exp (I * (gonekPhase u p : ℂ)))) -
        ∫ x in p..q, (H' x : ℂ) * (-I * Complex.exp (I * (gonekPhase u x : ℂ))) := by
    have hcongr : (∫ x in p..q, ((gonekAmp σ m x - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u x : ℂ))) =
        ∫ x in p..q, (H x : ℂ) * (((-Real.log (x / u) : ℝ) : ℂ) *
          Complex.exp (I * (gonekPhase u x : ℂ))) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hpq] at hx
      have hmul : H x * (-Real.log (x / u)) = gonekAmp σ m x - gonekAmp σ m u := by
        dsimp [H]; field_simp [(hlog_lo x hx).2]
      calc ((gonekAmp σ m x - gonekAmp σ m u : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u x : ℂ))
          = (((H x * (-Real.log (x / u)) : ℝ) : ℂ)) * Complex.exp (I * (gonekPhase u x : ℂ)) := by
              rw [hmul]
        _ = (H x : ℂ) *
              (((-Real.log (x / u) : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u x : ℂ))) := by
              push_cast; ring
    have hadd := intervalIntegral.integral_add (μ := volume)
      (ContinuousOn.intervalIntegrable_of_Icc hpq
        ((Complex.continuous_ofReal.comp_continuousOn hH'_cont).mul
          (hexp_pq.const_mul (-I))))
      (ContinuousOn.intervalIntegrable_of_Icc hpq
        ((show ContinuousOn (fun x : ℝ ↦ (H x : ℂ)) (Icc p q) from
            fun x hx ↦ (hH_hd x hx).ofReal_comp.continuousAt.continuousWithinAt).mul
          ((Complex.continuous_ofReal.comp_continuousOn hlog_cont.neg).mul
            hexp_pq)))
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply] at hadd
    rw [hcongr, ← hibp, hadd]; ring
  have hnorm_e : ∀ x : ℝ, ‖-I * Complex.exp (I * (gonekPhase u x : ℂ))‖ = 1 := fun x ↦ by
    rw [norm_mul, norm_neg, norm_I, one_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have hint_H' : ‖∫ x in p..q, (H' x : ℂ) * (-I * Complex.exp (I * (gonekPhase u x : ℂ)))‖ ≤
      ((10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m) * (q - p) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m)
      (f := fun x : ℝ ↦ (H' x : ℂ) * (-I * Complex.exp (I * (gonekPhase u x : ℂ))))
      (a := p) (b := q) fun x hx ↦ by
        rw [Set.uIoc_of_le hpq] at hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one]
        exact hH'_bd x (Set.Ioc_subset_Icc_self hx)
    rwa [abs_of_nonneg (sub_nonneg.mpr hpq)] at hb
  rw [hsplit_int]
  have htri : ‖(H q : ℂ) * (-I * Complex.exp (I * (gonekPhase u q : ℂ))) -
      (H p : ℂ) * (-I * Complex.exp (I * (gonekPhase u p : ℂ))) -
      ∫ x in p..q, (H' x : ℂ) * (-I * Complex.exp (I * (gonekPhase u x : ℂ)))‖ ≤
      ‖(H q : ℂ) * (-I * Complex.exp (I * (gonekPhase u q : ℂ)))‖ +
      ‖(H p : ℂ) * (-I * Complex.exp (I * (gonekPhase u p : ℂ)))‖ +
      ((10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m) * (q - p) :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hint_H')
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one] at htri
  have hHq := hH_bd q (right_mem_Icc.mpr hpq)
  have hHp := hH_bd p (left_mem_Icc.mpr hpq)
  have hqp_le : q - p ≤ 10 * a := by linarith
  have ha12_nn : 0 ≤ a ^ (σ - 1 / 2) * (Real.log a) ^ m :=
    mul_nonneg (Real.rpow_nonneg ha0.le _) hloga_nn
  have hprod_le : ((10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m) * (q - p) ≤
      (10 : ℝ) ^ 21 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    calc ((10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m) * (q - p)
        ≤ ((10 : ℝ) ^ 20 * a ^ (σ - 3 / 2) * (Real.log a) ^ m) * (10 * a) :=
          mul_le_mul_of_nonneg_left hqp_le (by positivity)
      _ = (10 : ℝ) ^ 21 * (a * a ^ (σ - 3 / 2)) * (Real.log a) ^ m := by ring
      _ = (10 : ℝ) ^ 21 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by rw [ha_pow]
  have hbd_sum : 33600 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m +
      33600 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m +
      (10 : ℝ) ^ 21 * a ^ (σ - 1 / 2) * (Real.log a) ^ m ≤
      (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    have hcoeff : 33600 * (10 : ℝ) ^ 10 + 33600 * (10 : ℝ) ^ 10 + (10 : ℝ) ^ 21 ≤
        (10 : ℝ) ^ 22 := by norm_num
    calc _ = (33600 * (10 : ℝ) ^ 10 + 33600 * (10 : ℝ) ^ 10 + (10 : ℝ) ^ 21) *
            (a ^ (σ - 1 / 2) * (Real.log a) ^ m) := by ring
      _ ≤ (10 : ℝ) ^ 22 * (a ^ (σ - 1 / 2) * (Real.log a) ^ m) :=
            mul_le_mul_of_nonneg_right hcoeff ha12_nn
      _ = (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by ring
  exact (htri.trans (add_le_add (add_le_add hHq hHp) hprod_le)).trans hbd_sum

lemma norm_integral_gonekAmp_sub_const_le {a u σ b' : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1)
    (hu1 : a / 2 < u) (hu2 : u ≤ 20 * a) (hab' : a ≤ b') (hb'u : b' ≤ 2 * u) (hb'a : b' ≤ 10 * a) :
    ‖∫ t in a..b', ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      (10 : ℝ) ^ 23 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  have hloga_nn : 0 ≤ (Real.log a) ^ m := pow_nonneg (Real.log_nonneg (by linarith)) m
  let M1 : ℝ := 42 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m
  have hM1_nn : 0 ≤ M1 := by dsimp [M1]; positivity
  have ha_pow : a * a ^ (σ - 3 / 2) = a ^ (σ - 1 / 2) := by
    rw [mul_comm]; convert rpow_sub_half_mul_self (σ := σ - 1) ha0 using 2 <;> ring_nf
  have hG_lip : ∀ t ∈ Icc (a / 2) (20 * a), |gonekAmp σ m t - gonekAmp σ m u| ≤ M1 * |t - u| := by
    intro t ht
    simpa [Real.norm_eq_abs, M1] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (hx : x ∈ Icc (a / 2) (20 * a)) ↦
        (gonekAmp_props (t := x) ha hσ1 hσ2 hm hx.1 hx.2).2.1.hasDerivWithinAt)
      (fun x (hx : x ∈ Icc (a / 2) (20 * a)) ↦ by
        rw [Real.norm_eq_abs]; exact (gonekAmp_props (t := x) ha hσ1 hσ2 hm hx.1 hx.2).2.2.1)
      (convex_Icc (a / 2) (20 * a)) ⟨hu1.le, hu2⟩ ht
  have haway_piece : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ b' → (∀ t ∈ Icc p q, 1 ≤ |t - u|) →
      ‖∫ t in p..q, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
          Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
        (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m :=
    fun hap hpq hqb' hfar ↦
      norm_integral_gonekAmp_sub_const_away_le ha hσ1 hσ2 hm hu1 hu2 hb'u hb'a hap hpq hqb' hfar
  have hnear_piece : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ b' →
      (∀ t ∈ Icc p q, |t - u| ≤ 2) → q - p ≤ 2 →
      ‖∫ t in p..q, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
          Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
        168 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    intro p q hap hpq hqb' hnear hlen
    have ha_inv_le : a ^ (σ - 3 / 2) ≤ a ^ (σ - 1 / 2) := by
      rw [← ha_pow]; exact le_mul_of_one_le_left (Real.rpow_nonneg ha0.le _) (by linarith)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 84 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m)
      (f := fun t : ℝ ↦ ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))) (a := p) (b := q) fun t ht ↦ by
        rw [Set.uIoc_of_le hpq] at ht
        have ht' := Set.Ioc_subset_Icc_self ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        calc |gonekAmp σ m t - gonekAmp σ m u| ≤ M1 * |t - u| :=
              hG_lip t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
          _ ≤ M1 * 2 := mul_le_mul_of_nonneg_left (hnear t ht') hM1_nn
          _ = 84 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m := by dsimp [M1]; ring
          _ ≤ 84 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_inv_le (by positivity)) hloga_nn
    rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at hb
    calc ‖∫ t in p..q, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
            Complex.exp (I * (gonekPhase u t : ℂ))‖
        ≤ (84 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m) * (q - p) := hb
      _ ≤ (84 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m) * 2 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 168 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by ring
  set c₁ : ℝ := max a (min b' (u - 1))
  set c₂ : ℝ := max a (min b' (u + 1))
  have hac1 : a ≤ c₁ := le_max_left a _
  have hc1c2 : c₁ ≤ c₂ := max_le_max_left a (min_le_min_left b' (by linarith))
  have hc2b : c₂ ≤ b' := max_le hab' (min_le_left b' _)
  have hc2c1_len : c₂ - c₁ ≤ 2 := by
    have hc2_le : c₂ ≤ c₁ + 2 := by
      refine max_le (by linarith) ?_
      rcases le_total b' (u - 1) with hb1 | hb1
      · have hle : b' ≤ c₁ := (min_eq_left hb1) ▸ le_max_right a _
        exact (min_le_left b' _).trans (by linarith)
      · have hle : u - 1 ≤ c₁ := (min_eq_right hb1) ▸ le_max_right a _
        exact (min_le_right b' _).trans (by linarith)
    linarith
  have hint_cont : ContinuousOn (fun t : ℝ ↦
      ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))) (Icc a b') :=
    ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.sub (fun t ht ↦ (gonekAmp_props (t := t) ha hσ1 hσ2 hm (by linarith [ht.1])
        (by linarith [ht.2])).2.1.continuousAt.continuousWithinAt) continuousOn_const))
      (continuousOn_exp_gonekPhase hu0 ha0)
  have h1_bd : ‖∫ t in a..c₁, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
      Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    rcases eq_or_lt_of_le hac1 with h_eq | h_lt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ha0.le _)) hloga_nn
    · refine haway_piece le_rfl hac1 (hc1c2.trans hc2b) fun t ht ↦ ?_
      have hlt_min : a < min b' (u - 1) := by
        by_contra hle; push Not at hle; dsimp [c₁] at h_lt; rw [max_eq_left hle] at h_lt
        exact lt_irrefl _ h_lt
      have hc1_eq : c₁ = min b' (u - 1) := max_eq_right hlt_min.le
      have ht_le : t ≤ u - 1 := ht.2.trans (hc1_eq ▸ min_le_right b' (u - 1))
      rw [abs_of_nonpos (by linarith)]; linarith
  have h2_bd : ‖∫ t in c₁..c₂, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
      Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      168 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    rcases eq_or_lt_of_le hc1c2 with h_eq | h_lt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · refine hnear_piece hac1 hc1c2 hc2b (fun t ht ↦ ?_) hc2c1_len
      have hbu : u - 1 ≤ b' := by
        by_contra hlt_b; push Not at hlt_b
        dsimp [c₁, c₂] at h_lt
        rw [min_eq_left hlt_b.le, min_eq_left (by linarith : b' ≤ u + 1)] at h_lt
        exact lt_irrefl _ h_lt
      have hlo : u - 1 ≤ c₁ := (le_min hbu le_rfl).trans (le_max_right a _)
      have ha_u1 : a ≤ u + 1 := by
        by_contra hgt; push Not at hgt
        have hc2_eq : c₂ = a := max_eq_left ((min_le_right b' (u + 1)).trans hgt.le)
        linarith [hac1, hc1c2]
      have hhi : c₂ ≤ u + 1 := max_le ha_u1 (min_le_right b' (u + 1))
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h3_bd : ‖∫ t in c₂..b', ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
      Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    rcases eq_or_lt_of_le hc2b with h_eq | h_lt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · refine haway_piece (hac1.trans hc1c2) hc2b le_rfl fun t ht ↦ ?_
      have hmin_lt : min b' (u + 1) < b' := by
        by_contra hge; push Not at hge
        have : min b' (u + 1) = b' := le_antisymm (min_le_left _ _) hge
        dsimp [c₂] at h_lt; rw [this, max_eq_right hab'] at h_lt; exact lt_irrefl _ h_lt
      have hc2_ge : u + 1 ≤ c₂ := by
        have hu1_lt : u + 1 < b' := (min_lt_iff.mp hmin_lt).resolve_left (lt_irrefl b')
        have hmin_eq : min b' (u + 1) = u + 1 := min_eq_right hu1_lt.le
        dsimp [c₂]; rw [hmin_eq]; exact le_max_right a _
      rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hint_cont.mono (Icc_subset_Icc_right (hc1c2.trans hc2b))).intervalIntegrable_of_Icc hac1)
    ((hint_cont.mono (Icc_subset_Icc hac1 hc2b)).intervalIntegrable_of_Icc hc1c2)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hint_cont.mono (Icc_subset_Icc_right hc2b)).intervalIntegrable_of_Icc (hac1.trans hc1c2))
    ((hint_cont.mono (Icc_subset_Icc_left (hac1.trans hc1c2))).intervalIntegrable_of_Icc hc2b)
  rw [← hsplit2, ← hsplit1]
  have htri : ‖(∫ t in a..c₁, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))) +
      (∫ t in c₁..c₂, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))) +
      (∫ t in c₂..b', ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ)))‖ ≤
      ‖∫ t in a..c₁, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))‖ +
      ‖∫ t in c₁..c₂, ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))‖ +
      ‖∫ t in c₂..b', ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
        Complex.exp (I * (gonekPhase u t : ℂ))‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have ha_nn : 0 ≤ a ^ (σ - 1 / 2) * (Real.log a) ^ m := by positivity
  have hsum_le : (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m +
      168 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m +
      (10 : ℝ) ^ 22 * a ^ (σ - 1 / 2) * (Real.log a) ^ m ≤
      (10 : ℝ) ^ 23 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
    have hcoeff : (10 : ℝ) ^ 22 + 168 * (10 : ℝ) ^ 10 + (10 : ℝ) ^ 22 ≤ (10 : ℝ) ^ 23 := by
      norm_num
    calc _ = ((10 : ℝ) ^ 22 + 168 * (10 : ℝ) ^ 10 + (10 : ℝ) ^ 22) *
            (a ^ (σ - 1 / 2) * (Real.log a) ^ m) := by ring
      _ ≤ (10 : ℝ) ^ 23 * (a ^ (σ - 1 / 2) * (Real.log a) ^ m) :=
            mul_le_mul_of_nonneg_right hcoeff ha_nn
      _ = (10 : ℝ) ^ 23 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by ring
  exact (htri.trans (add_le_add (add_le_add h1_bd h2_bd) h3_bd)).trans hsum_le

private lemma norm_integral_exp_gonekPhase_of_log_ge {u p q m : ℝ} (hu0 : 0 < u) (hp : 0 < p)
    (hpq : p ≤ q) (hm : 0 < m) (hlog : ∀ t ∈ Icc p q, m ≤ |-Real.log (t / u)|) :
    ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤ 2 * m⁻¹ := by
  have hanti : AntitoneOn (fun t : ℝ ↦ -Real.log (t / u)) (Icc p q) :=
    fun t₁ ht₁ t₂ ht₂ h12 ↦ neg_le_neg (Real.log_le_log (div_pos (hp.trans_le ht₁.1) hu0)
      (div_le_div_of_nonneg_right h12 hu0.le))
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log (t / u)) (Icc p q) :=
    ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_id.div_const u) fun t ht ↦
      (div_pos (hp.trans_le ht.1) hu0).ne')
  have hvd := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hpq
    (fun t ht ↦ hasDerivAt_gonekPhase hu0 (hp.trans_le ht.1)) hcont (Or.inr hanti)
    (fun t ht h0 ↦ by have := hlog t ht; rw [h0, abs_zero] at this; linarith)
  refine hvd.trans (mul_le_mul_of_nonneg_left (max_le
    (inv_anti₀ hm (hlog p (left_mem_Icc.mpr hpq)))
    (inv_anti₀ hm (hlog q (right_mem_Icc.mpr hpq)))) zero_le_two)

lemma norm_integral_gonekAmp_near_left_le {a u σ b : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1)
    (hu1 : a / 2 < u) (hua : u ≤ a) (hab : a ≤ b) (hba : b ≤ 10 * a) :
    ‖∫ t in a..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      320 * (10 : ℝ) ^ 10 * (a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ))) *
        (Real.log a) ^ m := by
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  set δ : ℝ := |a - u| + a ^ (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hhalf_sq : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
    rw [← Real.rpow_add ha0]; norm_num
  have h_elim : (a / δ) * a ^ (σ - 1 / 2) = a ^ (σ + 1 / 2) / δ := by
    rw [div_mul_eq_mul_div, mul_comm, rpow_sub_half_mul_self ha0]
  set c : ℝ := min b (a + a ^ (1 / 2 : ℝ))
  have hac : a ≤ c := le_min hab (by linarith [Real.rpow_nonneg ha0.le (1 / 2 : ℝ)])
  have hcb : c ≤ b := min_le_left b _
  have hc_len : c - a ≤ a ^ (1 / 2 : ℝ) := by linarith [min_le_right b (a + a ^ (1 / 2 : ℝ))]
  have hI1 : ‖∫ t in a..c, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      160 * (10 : ℝ) ^ 10 * (a ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by
    refine (norm_integral_gonekAmp_of_osc_bound ha hσ1 hσ2 hm hu0 (B := 40 * a / δ)
      (by positivity) le_rfl hac (hcb.trans (by linarith)) fun {p q} hap hpq hqc ↦ ?_).trans ?_
    · rcases le_or_gt (a - u) (a ^ (1 / 2 : ℝ)) with hsmall | hbig
      · have hδ_le : δ ≤ 2 * a ^ (1 / 2 : ℝ) := by
          dsimp [δ]; rw [abs_of_nonneg (by linarith)]; linarith
        calc ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖
            ≤ q - p := norm_integral_exp_gonekPhase_le_len hpq
          _ ≤ a ^ (1 / 2 : ℝ) := by linarith [hc_len]
          _ ≤ 40 * a / δ := by
              rw [le_div_iff₀ hδ_pos]
              calc a ^ (1 / 2 : ℝ) * δ ≤ a ^ (1 / 2 : ℝ) * (2 * a ^ (1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hδ_le (Real.rpow_nonneg ha0.le _)
                _ = 2 * a := by linarith [hhalf_sq]
                _ ≤ 40 * a := by linarith
      · have hau_pos : 0 < a - u := lt_of_le_of_lt (Real.rpow_nonneg ha0.le _) hbig
        have hδ_le : δ ≤ 2 * (a - u) := by
          dsimp [δ]; rw [abs_of_nonneg hau_pos.le]; linarith
        have hlog_ge : ∀ t ∈ Icc p q, (a - u) / (10 * a) ≤ |-Real.log (t / u)| := fun t ht ↦
          (div_le_div₀ (by linarith [ht.1, hap, hau_pos]) (by linarith [ht.1, hap])
            (by linarith [ht.1, hap]) (by linarith [ht.2, hqc, hcb, hba])).trans
            (abs_log_div_ge_of_gt hu0 (by linarith [ht.1, hap, hau_pos]) le_rfl)
        calc ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖
            ≤ 2 * ((a - u) / (10 * a))⁻¹ :=
              norm_integral_exp_gonekPhase_of_log_ge hu0 (by linarith) hpq (by positivity) hlog_ge
          _ = 20 * a / (a - u) := by field_simp [hau_pos.ne', ha0.ne']; ring
          _ ≤ 40 * a / δ := by rw [div_le_div_iff₀ hau_pos hδ_pos]; nlinarith
    · calc 4 * (40 * a / δ) * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m
          = 160 * (10 : ℝ) ^ 10 * ((a / δ) * a ^ (σ - 1 / 2)) * (Real.log a) ^ m := by ring
        _ ≤ 160 * (10 : ℝ) ^ 10 * (a ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by rw [h_elim]
  have hI2 : ‖∫ t in c..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      160 * (10 : ℝ) ^ 10 * (a ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by
    rcases eq_or_lt_of_le hcb with h_eq | h_lt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (Real.rpow_nonneg ha0.le _) hδ_pos.le))
        (pow_nonneg (Real.log_nonneg (by linarith)) m)
    · have hc_eq : c = a + a ^ (1 / 2 : ℝ) := by
        by_contra hne
        have : c = b := le_antisymm hcb (by
          rcases min_cases b (a + a ^ (1 / 2 : ℝ)) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1.ge
          · exact absurd h1 hne)
        linarith
      have hc_gt_a : a < c := by linarith [hc_eq, Real.rpow_pos_of_pos ha0 (1 / 2 : ℝ)]
      refine (norm_integral_gonekAmp_of_osc_bound ha hσ1 hσ2 hm hu0 (B := 40 * a / δ)
        (by positivity) hac hcb (by linarith) fun {p q} hcp hpq hqb ↦ ?_).trans ?_
      · have hlog_ge : ∀ t ∈ Icc p q, δ / (10 * a) ≤ |-Real.log (t / u)| := fun t ht ↦ by
          have htu : δ ≤ t - u := by
            dsimp [δ]; rw [abs_of_nonneg (by linarith)]; linarith [ht.1, hc_eq]
          exact (div_le_div₀ (hδ_pos.le.trans htu) htu (by linarith [ht.1, hcp, hc_gt_a, hua])
            (by linarith [ht.2, hqb, hba])).trans
            (abs_log_div_ge_of_gt hu0 (by linarith [ht.1, hcp, hc_gt_a, hua]) le_rfl)
        calc ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖
            ≤ 2 * (δ / (10 * a))⁻¹ :=
              norm_integral_exp_gonekPhase_of_log_ge hu0 (by linarith) hpq (by positivity) hlog_ge
          _ = 20 * a / δ := by field_simp [hδ_pos.ne', ha0.ne']; norm_num
          _ ≤ 40 * a / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      · calc 4 * (40 * a / δ) * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m
            = 160 * (10 : ℝ) ^ 10 * ((a / δ) * a ^ (σ - 1 / 2)) * (Real.log a) ^ m := by ring
          _ ≤ 160 * (10 : ℝ) ^ 10 * (a ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by rw [h_elim]
  have hint_cont := continuousOn_gonekIntegrand ha hσ1 hσ2 hm hu0 (hba.trans (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hint_cont.mono (Icc_subset_Icc_right hcb)).intervalIntegrable_of_Icc hac)
    ((hint_cont.mono (Icc_subset_Icc_left hac)).intervalIntegrable_of_Icc hcb)]
  have htri : ‖(∫ t in a..c, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))) +
      (∫ t in c..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)))‖ ≤
      ‖∫ t in a..c, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ +
      ‖∫ t in c..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ :=
    norm_add_le _ _
  exact (htri.trans (add_le_add hI1 hI2)).trans_eq (by dsimp [δ]; ring)

lemma norm_integral_gonekAmp_near_right_le {a u σ b : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1)
    (hbu : b ≤ u) (hu2 : u < 2 * b) (hab : a ≤ b) (hba : b ≤ 10 * a) :
    ‖∫ t in a..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      320 * (10 : ℝ) ^ 20 * (b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ))) *
        (Real.log a) ^ m := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hu0 : 0 < u := by linarith
  set δ : ℝ := |b - u| + b ^ (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hhalf_sq : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by
    rw [← Real.rpow_add hb0]; norm_num
  have hapow_b : a ^ (σ - 1 / 2) ≤ 10 ^ 10 * b ^ (σ - 1 / 2) :=
    rpow_le_ten_pow_mul ha0 hab hba hσ1
  have h_elim : (b / δ) * b ^ (σ - 1 / 2) = b ^ (σ + 1 / 2) / δ := by
    rw [div_mul_eq_mul_div, mul_comm, rpow_sub_half_mul_self hb0]
  set c : ℝ := max a (b - b ^ (1 / 2 : ℝ))
  have hac : a ≤ c := le_max_left a _
  have hcb : c ≤ b := max_le hab (by linarith [Real.rpow_nonneg hb0.le (1 / 2 : ℝ)])
  have hbc_len : b - c ≤ b ^ (1 / 2 : ℝ) := by linarith [le_max_right a (b - b ^ (1 / 2 : ℝ))]
  have hloga_nn : 0 ≤ (Real.log a) ^ m := pow_nonneg (Real.log_nonneg (by linarith)) m
  have h20 : (10 : ℝ) ^ 10 * 10 ^ 10 = (10 : ℝ) ^ 20 := by norm_num
  have hI2 : ‖∫ t in c..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      160 * (10 : ℝ) ^ 20 * (b ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by
    refine (norm_integral_gonekAmp_of_osc_bound ha hσ1 hσ2 hm hu0 (B := 40 * b / δ)
      (by positivity) hac hcb (by linarith) fun {p q} hcp hpq hqb ↦ ?_).trans ?_
    · rcases le_or_gt (u - b) (b ^ (1 / 2 : ℝ)) with hsmall | hbig
      · have hδ_le : δ ≤ 2 * b ^ (1 / 2 : ℝ) := by
          dsimp [δ]; rw [abs_of_nonpos (by linarith)]; linarith
        calc ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖
            ≤ q - p := norm_integral_exp_gonekPhase_le_len hpq
          _ ≤ b ^ (1 / 2 : ℝ) := by linarith [hbc_len]
          _ ≤ 40 * b / δ := by
              rw [le_div_iff₀ hδ_pos]
              calc b ^ (1 / 2 : ℝ) * δ ≤ b ^ (1 / 2 : ℝ) * (2 * b ^ (1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hδ_le (Real.rpow_nonneg hb0.le _)
                _ = 2 * b := by linarith [hhalf_sq]
                _ ≤ 40 * b := by linarith
      · have hub_pos : 0 < u - b := lt_of_le_of_lt (Real.rpow_nonneg hb0.le _) hbig
        have hδ_le : δ ≤ 2 * (u - b) := by
          dsimp [δ]; rw [abs_of_nonpos (by linarith)]; linarith
        have hlog_ge : ∀ t ∈ Icc p q, (u - b) / (2 * b) ≤ |-Real.log (t / u)| := fun t ht ↦
          (div_le_div₀ (by linarith [ht.2, hqb, hub_pos]) (by linarith [ht.2, hqb]) hu0
            (by linarith)).trans
            (abs_log_div_ge_of_lt (by linarith [ht.1]) hu0
              (by linarith [ht.2, hqb, hub_pos]) le_rfl)
        calc ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖
            ≤ 2 * ((u - b) / (2 * b))⁻¹ :=
              norm_integral_exp_gonekPhase_of_log_ge hu0 (by linarith) hpq (by positivity) hlog_ge
          _ = 4 * b / (u - b) := by field_simp [hub_pos.ne', hb0.ne']; norm_num
          _ ≤ 40 * b / δ := by rw [div_le_div_iff₀ hub_pos hδ_pos]; nlinarith
    · calc 4 * (40 * b / δ) * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m
          ≤ 4 * (40 * b / δ) * (10 : ℝ) ^ 10 * (10 ^ 10 * b ^ (σ - 1 / 2)) * (Real.log a) ^ m := by
            gcongr
        _ = 160 * ((10 : ℝ) ^ 10 * 10 ^ 10) * ((b / δ) * b ^ (σ - 1 / 2)) *
              (Real.log a) ^ m := by ring
        _ ≤ 160 * (10 : ℝ) ^ 20 * (b ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by rw [h20, h_elim]
  have hI1 : ‖∫ t in a..c, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      160 * (10 : ℝ) ^ 20 * (b ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by
    rcases eq_or_lt_of_le hac with h_eq | h_lt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (Real.rpow_nonneg hb0.le _) hδ_pos.le)) hloga_nn
    · have hc_eq : c = b - b ^ (1 / 2 : ℝ) := by
        by_contra hne
        have : c = a := le_antisymm (by
          rcases max_cases a (b - b ^ (1 / 2 : ℝ)) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1.le
          · exact absurd h1 hne) hac
        linarith
      have hc_lt_b : c < b := by linarith [hc_eq, Real.rpow_pos_of_pos hb0 (1 / 2 : ℝ)]
      refine (norm_integral_gonekAmp_of_osc_bound ha hσ1 hσ2 hm hu0 (B := 40 * b / δ)
        (by positivity) le_rfl hac (hcb.trans (by linarith)) fun {p q} hap hpq hqc ↦ ?_).trans ?_
      · have hlog_ge : ∀ t ∈ Icc p q, δ / (2 * b) ≤ |-Real.log (t / u)| := fun t ht ↦ by
          have hut : δ ≤ u - t := by
            dsimp [δ]; rw [abs_of_nonpos (by linarith)]; linarith [ht.2, hc_eq]
          exact (div_le_div₀ (hδ_pos.le.trans hut) hut hu0 (by linarith [hbu])).trans
            (abs_log_div_ge_of_lt (by linarith [ht.1]) hu0
              (by linarith [ht.2, hqc, hc_lt_b, hbu]) le_rfl)
        calc ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖
            ≤ 2 * (δ / (2 * b))⁻¹ :=
              norm_integral_exp_gonekPhase_of_log_ge hu0 (by linarith) hpq (by positivity) hlog_ge
          _ = 4 * b / δ := by field_simp; norm_num
          _ ≤ 40 * b / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      · calc 4 * (40 * b / δ) * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m
            ≤ 4 * (40 * b / δ) * (10 : ℝ) ^ 10 * (10 ^ 10 * b ^ (σ - 1 / 2)) *
                (Real.log a) ^ m := by
              gcongr
          _ = 160 * ((10 : ℝ) ^ 10 * 10 ^ 10) * ((b / δ) * b ^ (σ - 1 / 2)) *
              (Real.log a) ^ m := by ring
          _ = 160 * (10 : ℝ) ^ 20 * (b ^ (σ + 1 / 2) / δ) * (Real.log a) ^ m := by rw [h20, h_elim]
  have hint_cont := continuousOn_gonekIntegrand ha hσ1 hσ2 hm hu0 (hba.trans (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hint_cont.mono (Icc_subset_Icc_right hcb)).intervalIntegrable_of_Icc hac)
    ((hint_cont.mono (Icc_subset_Icc_left hac)).intervalIntegrable_of_Icc hcb)]
  have htri : ‖(∫ t in a..c, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))) +
      (∫ t in c..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)))‖ ≤
      ‖∫ t in a..c, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ +
      ‖∫ t in c..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ :=
    norm_add_le _ _
  exact (htri.trans (add_le_add hI1 hI2)).trans_eq (by dsimp [δ]; ring)

/-- Explicit derivative of the change-of-variables profile quotient away from `r = 1`. -/
noncomputable def profileQuotientDeriv (r : ℝ) : ℝ :=
  -2 / (r * (Real.log r) ^ 2) +
    Real.sqrt 2 * Real.log r / (2 * signedSqrtProfile r * phaseProfile r)

private lemma abs_log_taylor_bounds {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) (hne : r ≠ 1) :
    (1 / 2) * |r - 1| ≤ |Real.log r| ∧
      |r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3| ≤ (10 : ℝ) ^ 14 * |r - 1| ^ 8 := by
  have hr0 : 0 < r := by linarith
  have hq_pos : 0 < phaseProfile r := phaseProfile_pos_of_ne_one hr0 hne
  set x : ℝ := r - 1
  have hx_le : |x| ≤ 1 := by dsimp [x]; rw [abs_le]; constructor <;> linarith
  have hsub_icc : ∀ {t : ℝ}, t ∈ uIcc 1 r → t ∈ Icc (1 / 20 : ℝ) 2 := fun ht ↦ by
    rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hlog_lo : (1 / 2) * |x| ≤ |Real.log r| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg (Real.log_neg hr0 hlt)]
      have hup := Real.log_le_sub_one_of_pos hr0; linarith
    · rw [abs_of_pos (sub_pos.mpr hgt), abs_of_pos (Real.log_pos hgt)]
      have hinv := Real.one_sub_inv_le_log_of_pos hr0
      have h1 : (1 / 2) * (r - 1) ≤ 1 - r⁻¹ := by
        rw [show 1 - r⁻¹ = (r - 1) / r by field_simp [hr0.ne']]
        exact (le_div_iff₀ hr0).mpr (by nlinarith)
      linarith
  have htx_of : ∀ {t : ℝ}, t ∈ uIcc 1 r → |t - 1| ≤ |x| := fun ht ↦ by
    rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; dsimp [x]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; dsimp [x]; linarith
  have hlog1 : |Real.log r| ≤ 20 * |x| := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 20)
      (fun t (ht : t ∈ uIcc 1 r) ↦
        (Real.hasDerivAt_log (by linarith [(hsub_icc ht).1])).hasDerivWithinAt)
      (fun t (ht : t ∈ uIcc 1 r) ↦ by
        rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [(hsub_icc ht).1])]
        calc t⁻¹ ≤ (1 / 20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (hsub_icc ht).1
          _ = 20 := by norm_num)
      (convex_uIcc 1 r) right_mem_uIcc left_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.log_one, zero_sub, abs_neg,
      abs_sub_comm 1 r] at hmv
    exact hmv
  let L2 : ℝ := x - x ^ 2 / 2 + x ^ 3 / 3
  have hlog4 : |Real.log r - L2| ≤ 160000 * |x| ^ 4 := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ Real.log t - ((t - 1) - (t - 1) ^ 2 / 2 + (t - 1) ^ 3 / 3))
      (f' := fun t : ℝ ↦ t⁻¹ - 1 + (t - 1) - (t - 1) ^ 2) (C := 160000 * |x| ^ 3)
      (fun t (ht : t ∈ uIcc 1 r) ↦ by
        have hd2 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 2) (t - 1) t := by
          refine ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2).congr_deriv ?_; simp
        have hd3 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 3 / 3) ((t - 1) ^ 2) t := by
          refine ((((hasDerivAt_id t).sub_const 1).pow 3).div_const 3).congr_deriv ?_; simp
        exact ((Real.hasDerivAt_log (by linarith [(hsub_icc ht).1])).sub
          ((((hasDerivAt_id t).sub_const 1).sub hd2).add hd3)).hasDerivWithinAt.congr_deriv
            (by ring))
      (fun t (ht : t ∈ uIcc 1 r) ↦ by
        rw [Real.norm_eq_abs]
        have ht0 : 0 < t := by linarith [(hsub_icc ht).1]
        rw [show t⁻¹ - 1 + (t - 1) - (t - 1) ^ 2 = -(t - 1) ^ 3 / t by
          field_simp [ht0.ne']; ring, abs_div, abs_neg, abs_pow, abs_of_pos ht0]
        calc |t - 1| ^ 3 / t ≤ |x| ^ 3 / (1 / 20) :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (htx_of ht) 3)
                (by norm_num) (hsub_icc ht).1
          _ ≤ 160000 * |x| ^ 3 := by
              rw [show |x| ^ 3 / (1 / 20) = 20 * |x| ^ 3 by ring]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (convex_uIcc 1 r) right_mem_uIcc left_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.log_one, abs_sub_comm 1 r] at hmv
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, zero_sub, abs_neg] at hmv
    calc |Real.log r - L2| ≤ 160000 * |x| ^ 3 * |r - 1| := hmv
      _ = 160000 * |x| ^ 4 := by dsimp [x]; ring
  have hL2_bd : |L2| ≤ 2 * |x| := by
    dsimp [L2]
    have hx2 : |x| ^ 2 ≤ |x| := by nlinarith [abs_nonneg x]
    have hx3 : |x| ^ 3 ≤ |x| := by nlinarith [abs_nonneg x]
    have htri : |x - x ^ 2 / 2 + x ^ 3 / 3| ≤ |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 := by
      calc |x - x ^ 2 / 2 + x ^ 3 / 3|
          ≤ |x - x ^ 2 / 2| + |x ^ 3 / 3| := abs_add_le _ _
        _ ≤ (|x| + |x ^ 2 / 2|) + |x ^ 3 / 3| := add_le_add (abs_sub _ _) le_rfl
        _ = |x| + |x| ^ 2 / 2 + |x| ^ 3 / 3 := by
            rw [abs_div, abs_pow, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_div, abs_pow,
              abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [htri, hx2, hx3, abs_nonneg x]
  have hq_hi : phaseProfile r ≤ 20 * x ^ 2 := (phaseProfile_bounds hr1 hr2).2
  let Q2 : ℝ := r * L2 - r + 1
  have hQ2_diff : |phaseProfile r - Q2| ≤ 320000 * |x| ^ 4 := by
    rw [phaseProfile_def]; dsimp [Q2]
    rw [show r * Real.log r - r + 1 - (r * L2 - r + 1) = r * (Real.log r - L2) by ring,
      abs_mul, abs_of_pos hr0]
    calc r * |Real.log r - L2| ≤ 2 * (160000 * |x| ^ 4) :=
          mul_le_mul hr2 hlog4 (abs_nonneg _) zero_le_two
      _ = 320000 * |x| ^ 4 := by ring
  have hQ2_bd : |Q2| ≤ 2 * |x| ^ 2 := by
    have hr_eq : r = 1 + x := by dsimp [x]; ring
    dsimp [Q2, L2]; rw [hr_eq]
    rw [show (1 + x) * (x - x ^ 2 / 2 + x ^ 3 / 3) - (1 + x) + 1 =
      x ^ 2 * (1 / 2 - x / 6 + x ^ 2 / 3) by ring, abs_mul, abs_pow]
    have hfac : |1 / 2 - x / 6 + x ^ 2 / 3| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [abs_le.mp hx_le, sq_nonneg x]
    exact (mul_le_mul_of_nonneg_left hfac (sq_nonneg |x|)).trans_eq (mul_comm _ _)
  have hpoly_diff : |r ^ 2 * L2 ^ 6 - 8 * Q2 ^ 3| ≤ 12000 * |x| ^ 8 := by
    let A : ℝ → ℝ := fun t ↦
      (1 + t) ^ 2 * (1 - t / 2 + t ^ 2 / 3) ^ 6 - (1 - t / 3 + (2 / 3) * t ^ 2) ^ 3
    let A' : ℝ → ℝ := fun t ↦
      2 * (1 + t) * (1 - t / 2 + t ^ 2 / 3) ^ 6 +
      6 * (1 + t) ^ 2 * (1 - t / 2 + t ^ 2 / 3) ^ 5 * (-1 / 2 + (2 / 3) * t) -
      3 * (1 - t / 3 + (2 / 3) * t ^ 2) ^ 2 * (-1 / 3 + (4 / 3) * t)
    let A'' : ℝ → ℝ := fun t ↦
      2 * (1 - t / 2 + t ^ 2 / 3) ^ 6 +
      24 * (1 + t) * (1 - t / 2 + t ^ 2 / 3) ^ 5 * (-1 / 2 + (2 / 3) * t) +
      30 * (1 + t) ^ 2 * (1 - t / 2 + t ^ 2 / 3) ^ 4 * (-1 / 2 + (2 / 3) * t) ^ 2 +
      4 * (1 + t) ^ 2 * (1 - t / 2 + t ^ 2 / 3) ^ 5 -
      6 * (1 - t / 3 + (2 / 3) * t ^ 2) * (-1 / 3 + (4 / 3) * t) ^ 2 -
      4 * (1 - t / 3 + (2 / 3) * t ^ 2) ^ 2
    have h2 : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y / 2 + y ^ 2 / 3) (-1 / 2 + (2 / 3) * t) t :=
      fun t ↦ (((hasDerivAt_const t 1).sub ((hasDerivAt_id t).div_const 2)).add
        (((hasDerivAt_id t).pow 2).div_const 3)).congr_deriv (by simp; ring)
    have h3 : ∀ t : ℝ,
        HasDerivAt (fun y : ℝ ↦ 1 - y / 3 + (2 / 3) * y ^ 2) (-1 / 3 + (4 / 3) * t) t :=
      fun t ↦ (((hasDerivAt_const t 1).sub ((hasDerivAt_id t).div_const 3)).add
        (((hasDerivAt_id t).pow 2).const_mul (2 / 3))).congr_deriv (by simp; ring)
    have hA_hd : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) (2 * (1 + t)) t :=
        (((hasDerivAt_id t).const_add 1).pow 2).congr_deriv (by simp)
      refine ((h1.mul ((h2 t).pow 6)).sub ((h3 t).pow 3)).congr_deriv ?_; dsimp [A']; ring
    have hA'_hd : ∀ t : ℝ, HasDerivAt A' (A'' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have h2' : HasDerivAt (fun y : ℝ ↦ -1 / 2 + (2 / 3) * y) (2 / 3) t :=
        ((hasDerivAt_const t (-1 / 2 : ℝ)).add ((hasDerivAt_id t).const_mul (2 / 3))).congr_deriv
          (by simp)
      have h3' : HasDerivAt (fun y : ℝ ↦ -1 / 3 + (4 / 3) * y) (4 / 3) t :=
        ((hasDerivAt_const t (-1 / 3 : ℝ)).add ((hasDerivAt_id t).const_mul (4 / 3))).congr_deriv
          (by simp)
      refine ((((h1.const_mul 2).mul ((h2 t).pow 6)).add
        ((((h1.pow 2).const_mul 6).mul ((h2 t).pow 5)).mul h2')).sub
        (((h3 t).pow 2).const_mul 3 |>.mul h3')).congr_deriv ?_; dsimp [A'']; ring
    have hA''_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |A'' t| ≤ 12000 := fun t ht ↦ by
      have hb1 : |1 + t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hb2 : |1 - t / 2 + t ^ 2 / 3| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
      have hb3 : |-1 / 2 + (2 / 3) * t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hb4 : |1 - t / 3 + (2 / 3) * t ^ 2| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
      have hb5 : |-1 / 3 + (4 / 3) * t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      dsimp [A'']
      have p1 : |2 * (1 - t / 2 + t ^ 2 / 3) ^ 6| ≤ 2 * 2 ^ 6 := by
        rw [abs_mul, abs_of_pos zero_lt_two, abs_pow]; gcongr
      have p2 : |24 * (1 + t) * (1 - t / 2 + t ^ 2 / 3) ^ 5 * (-1 / 2 + (2 / 3) * t)| ≤
          24 * 2 * 2 ^ 5 * 2 := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; gcongr
      have p3 : |30 * (1 + t) ^ 2 * (1 - t / 2 + t ^ 2 / 3) ^ 4 *
          (-1 / 2 + (2 / 3) * t) ^ 2| ≤ 30 * 2 ^ 2 * 2 ^ 4 * 2 ^ 2 := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 30)]; gcongr
      have p4 : |4 * (1 + t) ^ 2 * (1 - t / 2 + t ^ 2 / 3) ^ 5| ≤ 4 * 2 ^ 2 * 2 ^ 5 := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr
      have p5 : |6 * (1 - t / 3 + (2 / 3) * t ^ 2) * (-1 / 3 + (4 / 3) * t) ^ 2| ≤
          6 * 2 * 2 ^ 2 := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; gcongr
      have p6 : |4 * (1 - t / 3 + (2 / 3) * t ^ 2) ^ 2| ≤ 4 * 2 ^ 2 := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr
      exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add p1 p2)) p3)) p4)) p5)) p6)).trans (by norm_num)
    have hA'_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |A' t| ≤ 12000 * |t| := fun t ht ↦ by
      have hsub : uIcc 0 t ⊆ Icc (-1 : ℝ) 1 := fun y hy ↦ by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y (_ : y ∈ uIcc 0 t) ↦ (hA'_hd y).hasDerivWithinAt)
        (fun y (hy : y ∈ uIcc 0 t) ↦ by rw [Real.norm_eq_abs]; exact hA''_bd y (hsub hy))
        (convex_uIcc 0 t) right_mem_uIcc left_mem_uIcc
      have hA'0 : A' 0 = 0 := by dsimp [A']; norm_num
      simpa [Real.norm_eq_abs, hA'0] using hmv
    have hAx : |A x| ≤ 12000 * |x| ^ 2 := by
      have hsub : uIcc 0 x ⊆ Icc (-1 : ℝ) 1 := fun y hy ↦ by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [(abs_le.mp hx_le).1], by linarith [(abs_le.mp hx_le).2]⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y (_ : y ∈ uIcc 0 x) ↦ (hA_hd y).hasDerivWithinAt)
        (fun y (hy : y ∈ uIcc 0 x) ↦ by
          rw [Real.norm_eq_abs]
          have hyx : |y| ≤ |x| := by
            rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
            · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
          exact (hA'_bd y (hsub hy)).trans (mul_le_mul_of_nonneg_left hyx (by norm_num)))
        (convex_uIcc 0 x) right_mem_uIcc left_mem_uIcc
      have hA0 : A 0 = 0 := by dsimp [A]; norm_num
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hA0, zero_sub, zero_sub, abs_neg, abs_neg] at hmv
      calc |A x| ≤ 12000 * |x| * |x| := hmv
        _ = 12000 * |x| ^ 2 := by ring
    have hr_eq : r = 1 + x := by dsimp [x]; ring
    have hid : r ^ 2 * L2 ^ 6 - 8 * Q2 ^ 3 = x ^ 6 * A x := by dsimp [Q2, L2, A]; rw [hr_eq]; ring
    rw [hid, abs_mul, abs_pow]
    calc |x| ^ 6 * |A x| ≤ |x| ^ 6 * (12000 * |x| ^ 2) :=
          mul_le_mul_of_nonneg_left hAx (pow_nonneg (abs_nonneg _) 6)
      _ = 12000 * |x| ^ 8 := by ring
  have hp1 : |r ^ 2 * ((Real.log r) ^ 6 - L2 ^ 6)| ≤ 5 * (10 : ℝ) ^ 13 * |x| ^ 8 := by
    rw [show (Real.log r) ^ 6 - L2 ^ 6 = (Real.log r - L2) *
      ((Real.log r) ^ 5 + (Real.log r) ^ 4 * L2 + (Real.log r) ^ 3 * L2 ^ 2 +
        (Real.log r) ^ 2 * L2 ^ 3 + Real.log r * L2 ^ 4 + L2 ^ 5) by ring,
      abs_mul, abs_mul, abs_pow, abs_of_pos hr0]
    have hL2_20 : |L2| ≤ 20 * |x| := hL2_bd.trans (by linarith [abs_nonneg x])
    have hterm : ∀ j ≤ 5, |Real.log r| ^ j * |L2| ^ (5 - j) ≤ (20 * |x|) ^ 5 := fun j hj ↦ by
      calc |Real.log r| ^ j * |L2| ^ (5 - j)
          ≤ (20 * |x|) ^ j * (20 * |x|) ^ (5 - j) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlog1 j)
              (pow_le_pow_left₀ (abs_nonneg _) hL2_20 (5 - j)) (by positivity) (by positivity)
        _ = (20 * |x|) ^ (j + (5 - j)) := (pow_add _ _ _).symm
        _ = (20 * |x|) ^ 5 := by rw [Nat.add_sub_of_le hj]
    have hsum : |(Real.log r) ^ 5 + (Real.log r) ^ 4 * L2 + (Real.log r) ^ 3 * L2 ^ 2 +
        (Real.log r) ^ 2 * L2 ^ 3 + Real.log r * L2 ^ 4 + L2 ^ 5| ≤ 6 * (20 * |x|) ^ 5 := by
      have t0 : |(Real.log r) ^ 5| ≤ (20 * |x|) ^ 5 := by simpa [abs_pow] using hterm 5 le_rfl
      have t1 : |(Real.log r) ^ 4 * L2| ≤ (20 * |x|) ^ 5 := by
        simpa [abs_mul, abs_pow] using hterm 4 (by norm_num)
      have t2 : |(Real.log r) ^ 3 * L2 ^ 2| ≤ (20 * |x|) ^ 5 := by
        simpa [abs_mul, abs_pow] using hterm 3 (by norm_num)
      have t3 : |(Real.log r) ^ 2 * L2 ^ 3| ≤ (20 * |x|) ^ 5 := by
        simpa [abs_mul, abs_pow] using hterm 2 (by norm_num)
      have t4 : |Real.log r * L2 ^ 4| ≤ (20 * |x|) ^ 5 := by
        simpa [abs_mul, abs_pow] using hterm 1 (by norm_num)
      have t5 : |L2 ^ 5| ≤ (20 * |x|) ^ 5 := by simpa [abs_pow] using hterm 0 (by norm_num)
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add t0 t1)) t2)) t3)) t4)) t5)
      linarith [htri, t0, t1, t2, t3, t4, t5]
    have hx9 : |x| ^ 9 ≤ |x| ^ 8 := by
      calc |x| ^ 9 = |x| ^ 8 * |x| := by ring
        _ ≤ |x| ^ 8 * 1 := mul_le_mul_of_nonneg_left hx_le (by positivity)
        _ = |x| ^ 8 := mul_one _
    calc r ^ 2 * (|Real.log r - L2| *
          |(Real.log r) ^ 5 + (Real.log r) ^ 4 * L2 + (Real.log r) ^ 3 * L2 ^ 2 +
            (Real.log r) ^ 2 * L2 ^ 3 + Real.log r * L2 ^ 4 + L2 ^ 5|)
        ≤ 2 ^ 2 * ((160000 * |x| ^ 4) * (6 * (20 * |x|) ^ 5)) := by gcongr
      _ = 12288000000000 * |x| ^ 9 := by ring
      _ ≤ 5 * (10 : ℝ) ^ 13 * |x| ^ 8 :=
          mul_le_mul (by norm_num) hx9 (by positivity) (by norm_num)
  have hp3 : |8 * (Q2 ^ 3 - phaseProfile r ^ 3)| ≤ 4 * (10 : ℝ) ^ 9 * |x| ^ 8 := by
    rw [show Q2 ^ 3 - phaseProfile r ^ 3 =
      (Q2 - phaseProfile r) * (Q2 ^ 2 + Q2 * phaseProfile r + phaseProfile r ^ 2) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hq_20 : |phaseProfile r| ≤ 20 * |x| ^ 2 := by
      rw [abs_of_pos hq_pos, sq_abs]; exact hq_hi
    have hQ2_20 : |Q2| ≤ 20 * |x| ^ 2 := hQ2_bd.trans (by linarith [sq_nonneg |x|])
    have hsum : |Q2 ^ 2 + Q2 * phaseProfile r + phaseProfile r ^ 2| ≤ 3 * (20 * |x| ^ 2) ^ 2 := by
      have s1 : |Q2 ^ 2| ≤ (20 * |x| ^ 2) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hQ2_20 2
      have s2 : |Q2 * phaseProfile r| ≤ (20 * |x| ^ 2) ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul hQ2_20 hq_20 (abs_nonneg _) (by positivity)
      have s3 : |phaseProfile r ^ 2| ≤ (20 * |x| ^ 2) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hq_20 2
      have htri :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s1 s2)) s3)
      linarith [htri, s1, s2, s3]
    have hdiff_qp : |Q2 - phaseProfile r| ≤ 320000 * |x| ^ 4 := by rw [abs_sub_comm]; exact hQ2_diff
    calc 8 * (|Q2 - phaseProfile r| * |Q2 ^ 2 + Q2 * phaseProfile r + phaseProfile r ^ 2|)
        ≤ 8 * ((320000 * |x| ^ 4) * (3 * (20 * |x| ^ 2) ^ 2)) := by gcongr
      _ = 3072000000 * |x| ^ 8 := by ring
      _ ≤ 4 * (10 : ℝ) ^ 9 * |x| ^ 8 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨hlog_lo, ?_⟩
  rw [show r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3 =
    r ^ 2 * ((Real.log r) ^ 6 - L2 ^ 6) + (r ^ 2 * L2 ^ 6 - 8 * Q2 ^ 3) +
      8 * (Q2 ^ 3 - phaseProfile r ^ 3) by ring]
  have htri :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hpoly_diff)) hp3)
  linarith [htri, hp1, hpoly_diff, hp3, pow_nonneg (abs_nonneg x) 8]

lemma hasDerivAt_profileQuotient_and_bound {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2)
    (hne : r ≠ 1) :
    HasDerivAt profileQuotient (profileQuotientDeriv r) r ∧
      ContinuousAt profileQuotientDeriv r ∧ |profileQuotientDeriv r| ≤ (10 : ℝ) ^ 18 := by
  have hr0 : 0 < r := by linarith
  have hlog_ne : Real.log r ≠ 0 := fun h ↦ hne ((Real.log_eq_zero.mp h).resolve_left
    (by linarith) |>.resolve_right (by linarith))
  have hq_pos : 0 < phaseProfile r := phaseProfile_pos_of_ne_one hr0 hne
  have hs_sq : signedSqrtProfile r ^ 2 = phaseProfile r := signedSqrtProfile_sq hr1 hr2
  have hs_ne : signedSqrtProfile r ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hs_sq; linarith
  have hd_q : HasDerivAt phaseProfile (Real.log r) r := by
    have hfn : phaseProfile = fun y : ℝ ↦ y * Real.log y - y + 1 := funext fun _ ↦ rfl
    rw [hfn]
    refine ((((hasDerivAt_id r).mul (Real.hasDerivAt_log hr0.ne')).sub
      (hasDerivAt_id r)).add_const 1).congr_deriv ?_
    simp only [id_eq]; field_simp [hr0.ne']; ring
  have hd_quot : HasDerivAt profileQuotient (profileQuotientDeriv r) r := by
    have hev : profileQuotient =ᶠ[𝓝 r]
        fun y : ℝ ↦ 2 / Real.log y - Real.sqrt 2 / signedSqrtProfile y := by
      filter_upwards [Filter.inter_mem (Ioi_mem_nhds hr0)
        (compl_singleton_mem_nhds hne)] with y hy
      have hy1 : y ≠ 1 := hy.2
      rw [profileQuotient_def, ite_eq_right hy1, profileWeight_def, ite_eq_right hy1]
      have hsy : signedSqrtProfile y ≠ 0 := fun h ↦ by
        have hqy := phaseProfile_pos_of_ne_one hy.1 hy1
        rw [signedSqrtProfile_def] at h; split_ifs at h <;> simp [hqy.le] at h <;> linarith
      field_simp [hsy]
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 / Real.log y) (-2 / (r * (Real.log r) ^ 2)) r := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (Real.log y)⁻¹)
          (2 * (-r⁻¹ / (Real.log r) ^ 2)) r :=
        ((Real.hasDerivAt_log hr0.ne').inv hlog_ne).const_mul 2
      have hfn : (fun y : ℝ ↦ 2 / Real.log y) = fun y : ℝ ↦ 2 * (Real.log y)⁻¹ :=
        funext fun _ ↦ div_eq_mul_inv _ _
      rw [hfn]; refine h1.congr_deriv ?_; field_simp [hr0.ne', hlog_ne]
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 / signedSqrtProfile y)
        (-Real.sqrt 2 * Real.log r / (2 * signedSqrtProfile r * phaseProfile r)) r := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 * (signedSqrtProfile y)⁻¹)
          (Real.sqrt 2 * (-(Real.log r / (2 * signedSqrtProfile r)) / signedSqrtProfile r ^ 2)) r :=
        ((hasDerivAt_signedSqrtProfile hr1 hr2 hne).inv hs_ne).const_mul (Real.sqrt 2)
      have hfn : (fun y : ℝ ↦ Real.sqrt 2 / signedSqrtProfile y) =
          fun y : ℝ ↦ Real.sqrt 2 * (signedSqrtProfile y)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
      rw [hfn]; refine h1.congr_deriv ?_; rw [hs_sq]; field_simp [hs_ne, hq_pos.ne']
    exact ((hd1.sub hd2).congr_of_eventuallyEq hev).congr_deriv (by
      have hfn : profileQuotientDeriv = fun y : ℝ ↦ -2 / (y * (Real.log y) ^ 2) +
          Real.sqrt 2 * Real.log y / (2 * signedSqrtProfile y * phaseProfile y) :=
        funext fun _ ↦ rfl
      rw [hfn]; ring)
  have hcont_s : ContinuousAt signedSqrtProfile r := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : signedSqrtProfile =ᶠ[𝓝 r] fun y : ℝ ↦ -Real.sqrt (phaseProfile y) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        rw [signedSqrtProfile_def, ite_eq_right (not_le.mpr hy)]
      exact (hd_q.continuousAt.sqrt.neg).congr_of_eventuallyEq hev
    · have hev : signedSqrtProfile =ᶠ[𝓝 r] fun y : ℝ ↦ Real.sqrt (phaseProfile y) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        rw [signedSqrtProfile_def, ite_eq_left hy.le]
      exact hd_q.continuousAt.sqrt.congr_of_eventuallyEq hev
  have hcont_d : ContinuousAt profileQuotientDeriv r := by
    have hfn : profileQuotientDeriv = fun y : ℝ ↦ -2 / (y * (Real.log y) ^ 2) +
        Real.sqrt 2 * Real.log y / (2 * signedSqrtProfile y * phaseProfile y) := funext fun _ ↦ rfl
    rw [hfn]
    refine ContinuousAt.add ?_ ?_
    · exact continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log hr0.ne').pow 2))
        (mul_ne_zero hr0.ne' (pow_ne_zero 2 hlog_ne))
    · exact (continuousAt_const.mul (Real.continuousAt_log hr0.ne')).div
        ((continuousAt_const.mul hcont_s).mul hd_q.continuousAt)
        (mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) hq_pos.ne')
  have hbd : |profileQuotientDeriv r| ≤ (10 : ℝ) ^ 18 := by
    set x : ℝ := r - 1
    have hx_ne : x ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨hlog_lo, hnum_bd⟩ := abs_log_taylor_bounds hr1 hr2 hne
    have hprod_nn : 0 ≤ signedSqrtProfile r * Real.log r := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs_neg : signedSqrtProfile r < 0 := by
          rw [signedSqrtProfile_def, ite_eq_right (not_le.mpr hlt)]
          linarith [Real.sqrt_pos.mpr hq_pos]
        have hl_neg : Real.log r < 0 := Real.log_neg hr0 hlt
        nlinarith
      · have hs_pos : 0 < signedSqrtProfile r := by
          rw [signedSqrtProfile_def, ite_eq_left hgt.le]
          exact Real.sqrt_pos.mpr hq_pos
        have hl_pos : 0 < Real.log r := Real.log_pos hgt
        positivity
    have hconj_ge : 4 * phaseProfile r ^ 2 ≤
        Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 + 4 * phaseProfile r ^ 2 := by
      have hterm : 0 ≤ Real.sqrt 2 * r * (signedSqrtProfile r * Real.log r) * (Real.log r) ^ 2 :=
        by positivity
      linarith [show Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 =
        Real.sqrt 2 * r * (signedSqrtProfile r * Real.log r) * (Real.log r) ^ 2 by ring]
    have hconj_eq : (Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 -
        4 * phaseProfile r ^ 2) *
        (Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 + 4 * phaseProfile r ^ 2) =
        2 * phaseProfile r * (r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3) := by
      calc (Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 - 4 * phaseProfile r ^ 2) *
            (Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 + 4 * phaseProfile r ^ 2)
          = (Real.sqrt 2 ^ 2) * r ^ 2 * (signedSqrtProfile r ^ 2) * (Real.log r) ^ 6 -
              16 * phaseProfile r ^ 4 := by ring
        _ = 2 * r ^ 2 * phaseProfile r * (Real.log r) ^ 6 - 16 * phaseProfile r ^ 4 := by
            rw [Real.sq_sqrt zero_le_two, hs_sq]
        _ = 2 * phaseProfile r * (r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3) := by ring
    have hN_bd : |Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 -
        4 * phaseProfile r ^ 2| ≤
        |r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3| / (2 * phaseProfile r) := by
      rw [le_div_iff₀ (by positivity)]
      calc |Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 -
              4 * phaseProfile r ^ 2| * (2 * phaseProfile r)
          ≤ |Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 -
              4 * phaseProfile r ^ 2| *
              ((Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 +
                4 * phaseProfile r ^ 2) / (2 * phaseProfile r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (phaseProfile r)]
        _ = (|Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 -
              4 * phaseProfile r ^ 2| *
              |Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 +
                4 * phaseProfile r ^ 2|) / (2 * phaseProfile r) := by
            have hconj_pos : 0 < Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 +
                4 * phaseProfile r ^ 2 := by
              have h4 : 0 < 4 * phaseProfile r ^ 2 := by positivity
              exact lt_of_lt_of_le h4 hconj_ge
            rw [abs_of_pos hconj_pos, mul_div_assoc]
        _ = |2 * phaseProfile r * (r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3)| /
              (2 * phaseProfile r) := by rw [← abs_mul, hconj_eq]
        _ = |r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * phaseProfile r),
              mul_div_cancel_left₀ _ (by positivity)]
    have hD_eq : profileQuotientDeriv r =
        (Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 - 4 * phaseProfile r ^ 2) /
          (2 * r * (Real.log r) ^ 2 * phaseProfile r ^ 2) := by
      have hfn : profileQuotientDeriv = fun y : ℝ ↦ -2 / (y * (Real.log y) ^ 2) +
          Real.sqrt 2 * Real.log y / (2 * signedSqrtProfile y * phaseProfile y) :=
        funext fun _ ↦ rfl
      rw [hfn]; field_simp [hr0.ne', hlog_ne, hs_ne]
      calc phaseProfile r * (-(2 ^ 2 * signedSqrtProfile r * phaseProfile r) +
              r * (Real.log r) ^ 3 * Real.sqrt 2)
          = r * (Real.log r) ^ 3 * Real.sqrt 2 * phaseProfile r -
              4 * signedSqrtProfile r * phaseProfile r ^ 2 := by ring
        _ = r * (Real.log r) ^ 3 * Real.sqrt 2 * signedSqrtProfile r ^ 2 -
              4 * signedSqrtProfile r * phaseProfile r ^ 2 := by rw [hs_sq]
        _ = signedSqrtProfile r * (r * (Real.log r) ^ 3 * Real.sqrt 2 * signedSqrtProfile r -
              phaseProfile r ^ 2 * 4) := by ring
    have hden_lo : (1 / 1280 : ℝ) * |x| ^ 8 ≤ 4 * r * (Real.log r) ^ 2 * phaseProfile r ^ 3 := by
      have hlog2_lo : (1 / 4) * |x| ^ 2 ≤ (Real.log r) ^ 2 := by
        calc (1 / 4) * |x| ^ 2 = ((1 / 2) * |x|) ^ 2 := by ring
          _ ≤ |Real.log r| ^ 2 := pow_le_pow_left₀ (by positivity) hlog_lo 2
          _ = (Real.log r) ^ 2 := sq_abs _
      have hq3_lo : (1 / 64) * |x| ^ 6 ≤ phaseProfile r ^ 3 := by
        have hq_lo' : (1 / 4) * |x| ^ 2 ≤ phaseProfile r := by
          rw [sq_abs]; exact (phaseProfile_bounds hr1 hr2).1
        calc (1 / 64) * |x| ^ 6 = ((1 / 4) * |x| ^ 2) ^ 3 := by ring
          _ ≤ phaseProfile r ^ 3 := pow_le_pow_left₀ (by positivity) hq_lo' 3
      calc (1 / 1280 : ℝ) * |x| ^ 8
          = 4 * (1 / 20) * ((1 / 4) * |x| ^ 2) * ((1 / 64) * |x| ^ 6) := by ring
        _ ≤ 4 * r * (Real.log r) ^ 2 * phaseProfile r ^ 3 := by gcongr
    rw [hD_eq, abs_div,
      abs_of_pos (by positivity : 0 < 2 * r * (Real.log r) ^ 2 * phaseProfile r ^ 2)]
    calc |Real.sqrt 2 * r * signedSqrtProfile r * (Real.log r) ^ 3 - 4 * phaseProfile r ^ 2| /
          (2 * r * (Real.log r) ^ 2 * phaseProfile r ^ 2)
        ≤ (|r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3| / (2 * phaseProfile r)) /
            (2 * r * (Real.log r) ^ 2 * phaseProfile r ^ 2) :=
          div_le_div_of_nonneg_right hN_bd (by positivity)
      _ = |r ^ 2 * (Real.log r) ^ 6 - 8 * phaseProfile r ^ 3| /
            (4 * r * (Real.log r) ^ 2 * phaseProfile r ^ 3) := by field_simp [hq_pos.ne']; ring
      _ ≤ ((10 : ℝ) ^ 14 * |x| ^ 8) / ((1 / 1280 : ℝ) * |x| ^ 8) :=
          div_le_div₀ (by positivity) hnum_bd (by positivity) hden_lo
      _ = 1280 * (10 : ℝ) ^ 14 := by field_simp [abs_ne_zero.mpr hx_ne]
      _ ≤ (10 : ℝ) ^ 18 := by norm_num
  exact ⟨hd_quot, hcont_d, hbd⟩


end Papers.arxiv_2405_11084
