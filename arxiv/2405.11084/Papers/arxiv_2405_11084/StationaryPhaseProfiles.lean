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

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stationary-Phase Profile Functions and Monotone Amplitude Estimates

This internal helper module provides the Fresnel tail bounds, phase-profile change-of-variables
functions, and monotone-amplitude van der Corput bounds used in `StationaryPhaseIntegral` to
prove Gonek's stationary-phase estimate (Lemma 2.8 of `arXiv:2405.11084v2`).

## Main declarations

- `Papers.arxiv_2405_11084.fresnelNegLimit`: limiting value `(√(π/2)/2)(1 - i)` of
  `∫_0^∞ exp(-i η^2) dη`.
- `Papers.arxiv_2405_11084.norm_integral_exp_neg_I_sq_sub_fresnelNegLimit_le`:
  explicit `O((Y + 1)⁻¹)` Fresnel tail bound.
- `Papers.arxiv_2405_11084.gonekPhase`, `Papers.arxiv_2405_11084.gonekAmp`:
  phase `-t (log(t / u) - 1)` and amplitude `(t / (2π))^{σ - 1/2} (log(t / (2π)))^m`.
- `Papers.arxiv_2405_11084.norm_integral_gonekAmp_of_osc_bound`:
  partial-integration bound on `∫_x^y gonekAmp(t) exp(i gonekPhase(u, t)) dt` from an
  oscillatory subinterval bound.

## Source correspondence

All references are to `arXiv:2405.11084v2`:

- Lemma 2.8: supporting lemmas for `gonek_stationary_phase_integral`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral
open scoped Real

namespace Papers.arxiv_2405_11084

/-- Limiting value `∫_0^∞ exp(-i η^2) dη = (√π / 2) exp(-iπ / 4)`. -/
@[expose] noncomputable def fresnelNegLimit : ℂ :=
  ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) - I * ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ)

lemma fresnelNegLimit_eq :
    fresnelNegLimit = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * I / 4) := by
  have hexp : Complex.exp (-(Real.pi : ℂ) * I / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
    rw [show -(Real.pi : ℂ) * I / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hsqrt : Real.sqrt (Real.pi / 2) / 2 = (Real.sqrt Real.pi / 2) * (Real.sqrt 2 / 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt Real.pi_div_two_pos.le, mul_pow, div_pow, div_pow,
      Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt zero_le_two]
    ring
  rw [fresnelNegLimit, hexp, hsqrt]
  push_cast; ring

lemma norm_fresnelNegLimit_le_one : ‖fresnelNegLimit‖ ≤ 1 := by
  rw [fresnelNegLimit_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity),
    show -(Real.pi : ℂ) * I / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]; linarith [Real.pi_le_four]
  linarith

private lemma tendsto_intervalIntegral_exp_neg_I_sq_atTop (a : ℝ) :
    Tendsto (fun b : ℝ ↦ ∫ η in a..b, Complex.exp (-I * (η : ℂ) ^ 2)) atTop
      (𝓝 ((Real.fresnelCosTail a : ℂ) - I * (Real.fresnelSinTail a : ℂ))) := by
  have hconj := (Complex.conjCLE.continuous.tendsto _).comp
    (Real.tendsto_intervalIntegral_exp_I_sq_atTop a)
  have hlim : Complex.conjCLE
      ((Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ)) =
      (Real.fresnelCosTail a : ℂ) - I * (Real.fresnelSinTail a : ℂ) := by
    simp [sub_eq_add_neg]
  rw [hlim] at hconj
  refine hconj.congr fun b ↦ ?_
  have hcont : Continuous (fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)) := by fun_prop
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    Complex.conjCLE.toContinuousLinearMap (hcont.intervalIntegrable a b)
  dsimp at hcomm
  rw [Function.comp_apply, Complex.conjCLE_apply, ← hcomm]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  simp [← Complex.exp_conj]

lemma norm_integral_exp_neg_I_sq_sub_fresnelNegLimit_le {Y : ℝ} (hY : 0 ≤ Y) :
    ‖(∫ η in (0 : ℝ)..Y, Complex.exp (-I * (η : ℂ) ^ 2)) - fresnelNegLimit‖ ≤ 4 / (Y + 1) := by
  rcases le_or_gt Y 1 with hY1 | hY1
  · have hnorm1 : ‖∫ η in (0 : ℝ)..Y, Complex.exp (-I * (η : ℂ) ^ 2)‖ ≤ 1 := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (f := fun η : ℝ ↦ Complex.exp (-I * (η : ℂ) ^ 2)) (a := 0) (b := Y) fun η _ ↦ by
          rw [show -I * (η : ℂ) ^ 2 = ((-(η ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      rw [sub_zero, abs_of_nonneg hY, one_mul] at hb
      exact hb.trans hY1
    have htri : ‖(∫ η in (0 : ℝ)..Y, Complex.exp (-I * (η : ℂ) ^ 2)) - fresnelNegLimit‖ ≤ 2 := by
      linarith [norm_sub_le (∫ η in (0 : ℝ)..Y, Complex.exp (-I * (η : ℂ) ^ 2)) fresnelNegLimit,
        norm_fresnelNegLimit_le_one]
    exact htri.trans ((le_div_iff₀ (by linarith)).mpr (by linarith))
  · have hY0 : 0 < Y := by linarith
    have hlim1 := (tendsto_intervalIntegral_exp_neg_I_sq_atTop 0).sub_const
      (∫ η in (0 : ℝ)..Y, Complex.exp (-I * (η : ℂ) ^ 2))
    rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero] at hlim1
    have hlim2 : Tendsto (fun b : ℝ ↦
        (∫ η in (0 : ℝ)..b, Complex.exp (-I * (η : ℂ) ^ 2)) -
          (∫ η in (0 : ℝ)..Y, Complex.exp (-I * (η : ℂ) ^ 2))) atTop
        (𝓝 ((Real.fresnelCosTail Y : ℂ) - I * (Real.fresnelSinTail Y : ℂ))) := by
      refine (tendsto_intervalIntegral_exp_neg_I_sq_atTop Y).congr fun b ↦ ?_
      have hcont : Continuous (fun η : ℝ ↦ Complex.exp (-I * (η : ℂ) ^ 2)) := by fun_prop
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 Y) (hcont.intervalIntegrable Y b))
    have heq : fresnelNegLimit - (∫ η in (0 : ℝ)..Y, Complex.exp (-I * (η : ℂ) ^ 2)) =
        (Real.fresnelCosTail Y : ℂ) - I * (Real.fresnelSinTail Y : ℂ) :=
      tendsto_nhds_unique hlim1 hlim2
    rw [norm_sub_rev, heq,
      show (Real.fresnelCosTail Y : ℂ) - I * (Real.fresnelSinTail Y : ℂ) =
        starRingEnd ℂ ((Real.fresnelCosTail Y : ℂ) + I * (Real.fresnelSinTail Y : ℂ)) by
        simp [sub_eq_add_neg], RCLike.norm_conj]
    set z : ℂ := (Real.fresnelCosTail Y : ℂ) + I * (Real.fresnelSinTail Y : ℂ)
    set w : ℂ := -Complex.exp (I * (Y : ℂ) ^ 2) / (2 * I * (Y : ℂ))
    have htail := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hY0
    have hw_norm : ‖w‖ = 1 / (2 * Y) := by
      dsimp [w]
      rw [norm_div, norm_neg,
        show I * (Y : ℂ) ^ 2 = ((Y ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg zero_le_two,
        Complex.norm_I, mul_one, Complex.norm_of_nonneg hY]
    have hz_le : ‖z‖ ≤ 1 / (2 * Y ^ 3) + 1 / (2 * Y) := by
      have htri : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
      dsimp [z, w] at htri hw_norm ⊢
      linarith
    have hY3 : 1 / (2 * Y ^ 3) ≤ 1 / (2 * Y) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg Y])
    have hY_le : 1 / Y ≤ 4 / (Y + 1) :=
      (div_le_div_iff₀ hY0 (by linarith)).mpr (by linarith)
    have hhalf : 1 / (2 * Y) + 1 / (2 * Y) = 1 / Y := by ring
    linarith

lemma norm_integral_exp_neg_I_sq_le {η : ℝ} (hη : 0 ≤ η) :
    ‖∫ ξ in (0 : ℝ)..η, Complex.exp (-I * (ξ : ℂ) ^ 2)‖ ≤ 5 := by
  have h1 : ‖(∫ ξ in (0 : ℝ)..η, Complex.exp (-I * (ξ : ℂ) ^ 2)) - fresnelNegLimit‖ ≤
      4 / (η + 1) :=
    norm_integral_exp_neg_I_sq_sub_fresnelNegLimit_le hη
  have h2 : 4 / (η + 1) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have htri : ‖∫ ξ in (0 : ℝ)..η, Complex.exp (-I * (ξ : ℂ) ^ 2)‖ - ‖fresnelNegLimit‖ ≤
      ‖(∫ ξ in (0 : ℝ)..η, Complex.exp (-I * (ξ : ℂ) ^ 2)) - fresnelNegLimit‖ :=
    norm_sub_norm_le _ _
  linarith [norm_fresnelNegLimit_le_one]

private lemma abs_sub_one_le_pow_of_deriv_le {f f' : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc (1 / 20 : ℝ) 2, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (1 / 20 : ℝ) 2, |f' t| ≤ C * |t - 1| ^ d)
    {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    |f r - f 1| ≤ C * |r - 1| ^ (d + 1) := by
  have hsub_icc : uIcc 1 r ⊆ Icc (1 / 20 : ℝ) 2 := fun t ht ↦ by
    rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := C * |r - 1| ^ d)
    (fun t ht ↦ (hf t (hsub_icc ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have hsub : |t - 1| ≤ |r - 1| := by
        rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact (hf' t (hsub_icc ht)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsub d) hC))
    (convex_uIcc 1 r) right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, abs_sub_comm (f 1) (f r), Real.norm_eq_abs, abs_sub_comm 1 r] at hmv
  calc |f r - f 1| ≤ C * |r - 1| ^ d * |r - 1| := hmv
    _ = C * |r - 1| ^ (d + 1) := by rw [pow_succ]; ring

/-- Normalized phase profile `r log r - r + 1`. -/
@[expose] noncomputable def phaseProfile (r : ℝ) : ℝ :=
  r * Real.log r - r + 1

lemma phaseProfile_def (r : ℝ) : phaseProfile r = r * Real.log r - r + 1 := rfl

lemma phaseProfile_pos_of_ne_one {r : ℝ} (hr0 : 0 < r) (hne : r ≠ 1) :
    0 < phaseProfile r := by
  have hlog : Real.log r⁻¹ < r⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hr0) (inv_ne_one.mpr hne)
  rw [Real.log_inv] at hlog
  have h1 : 1 - r⁻¹ < Real.log r := by linarith
  have h2 : r * (1 - r⁻¹) < r * Real.log r := mul_lt_mul_of_pos_left h1 hr0
  have h3 : r * (1 - r⁻¹) = r - 1 := by field_simp [hr0.ne']
  dsimp [phaseProfile]; linarith

private lemma hasDerivAt_phaseProfile {r : ℝ} (hr : 0 < r) :
    HasDerivAt phaseProfile (Real.log r) r := by
  have hfn : phaseProfile = fun x : ℝ ↦ x * Real.log x - x + 1 := funext fun _ ↦ rfl
  rw [hfn]
  refine ((((hasDerivAt_id r).mul (Real.hasDerivAt_log hr.ne')).sub
    (hasDerivAt_id r)).add_const 1).congr_deriv ?_
  simp only [id_eq]; field_simp [hr.ne']; ring

private lemma log_bounds_of_mem_Icc {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    (1 ≤ r → (1 / 2) * (r - 1) ≤ Real.log r ∧ Real.log r ≤ r - 1) ∧
    (r ≤ 1 → 20 * (r - 1) ≤ Real.log r ∧ Real.log r ≤ r - 1) := by
  have hr0 : 0 < r := by linarith
  have hup : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have hlow : 1 - r⁻¹ ≤ Real.log r := Real.one_sub_inv_le_log_of_pos hr0
  refine ⟨fun hr ↦ ⟨?_, hup⟩, fun hr ↦ ⟨?_, hup⟩⟩
  · have h1 : (1 / 2) * (r - 1) ≤ 1 - r⁻¹ := by
      rw [show 1 - r⁻¹ = (r - 1) / r by field_simp [hr0.ne']]
      exact (le_div_iff₀ hr0).mpr (by nlinarith)
    linarith
  · have h1 : 20 * (r - 1) ≤ 1 - r⁻¹ := by
      rw [show 1 - r⁻¹ = (r - 1) / r by field_simp [hr0.ne']]
      exact (le_div_iff₀ hr0).mpr (by nlinarith)
    linarith

private lemma abs_log_le_twenty {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    |Real.log r| ≤ 20 * |r - 1| := by
  have hlb := log_bounds_of_mem_Icc hr1 hr2
  rcases le_total 1 r with hr | hr
  · rw [abs_of_nonneg (Real.log_nonneg hr), abs_of_nonneg (by linarith)]; linarith [(hlb.1 hr).2]
  · rw [abs_of_nonpos (Real.log_nonpos (by linarith) hr), abs_of_nonpos (by linarith)]
    linarith [(hlb.2 hr).1]

private lemma half_abs_le_abs_log {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    (1 / 2) * |r - 1| ≤ |Real.log r| := by
  have hlb := log_bounds_of_mem_Icc hr1 hr2
  rcases le_total 1 r with hr | hr
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [(hlb.1 hr).1])]
    linarith [(hlb.1 hr).1]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [(hlb.2 hr).2])]
    linarith [(hlb.2 hr).2]

lemma phaseProfile_bounds {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    (1 / 4) * (r - 1) ^ 2 ≤ phaseProfile r ∧ phaseProfile r ≤ 20 * (r - 1) ^ 2 := by
  have hup : phaseProfile r ≤ 20 * (r - 1) ^ 2 := by
    have h := abs_sub_one_le_pow_of_deriv_le (f := phaseProfile) (f' := Real.log) (C := 20) (d := 1)
      (by norm_num) (fun t ht ↦ hasDerivAt_phaseProfile (by linarith [ht.1]))
      (fun t ht ↦ by simpa [pow_one] using abs_log_le_twenty ht.1 ht.2) hr1 hr2
    rw [show phaseProfile 1 = 0 by simp [phaseProfile], sub_zero, sq_abs] at h
    exact (le_abs_self _).trans h
  refine ⟨?_, hup⟩
  set g : ℝ → ℝ := fun x ↦ phaseProfile x - (1 / 4) * (x - 1) ^ 2
  have hg_deriv : ∀ t ∈ Icc (1 / 20 : ℝ) 2, HasDerivAt g (Real.log t - (1 / 2) * (t - 1)) t := by
    intro t ht
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 4) * (x - 1) ^ 2) ((1 / 2) * (t - 1)) t := by
      refine ((((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2).const_mul (1 / 4 : ℝ)).congr_deriv ?_
      simp; ring
    exact (hasDerivAt_phaseProfile (by linarith [ht.1])).sub hd2
  have hg1 : g 1 = 0 := by simp [g, phaseProfile]
  rcases le_total 1 r with hr | hr
  · have hmono : MonotoneOn g (Icc 1 2) := monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
      (fun t ht ↦ (hg_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hg_deriv t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
        have hlt := (log_bounds_of_mem_Icc (by linarith [ht.1]) ht.2.le).1 ht.1.le
        linarith [hlt.1])
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hr, hr2⟩ hr
    dsimp [g] at this; linarith
  · have hanti : AntitoneOn g (Icc (1 / 20) 1) := antitoneOn_of_deriv_nonpos (convex_Icc (1 / 20) 1)
      (fun t ht ↦ (hg_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hg_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
        have hlt := (log_bounds_of_mem_Icc ht.1.le (by linarith [ht.2])).2 ht.2.le
        have ht1 : t < 1 := ht.2
        linarith [hlt.2])
    have := hanti ⟨hr1, hr⟩ ⟨by norm_num, le_rfl⟩ hr
    dsimp [g] at this; linarith

/-- Signed square root of `phaseProfile r` for the stationary-phase substitution. -/
@[expose] noncomputable def signedSqrtProfile (r : ℝ) : ℝ :=
  if 1 ≤ r then Real.sqrt (phaseProfile r) else -Real.sqrt (phaseProfile r)

lemma signedSqrtProfile_def (r : ℝ) :
    signedSqrtProfile r =
      if 1 ≤ r then Real.sqrt (phaseProfile r) else -Real.sqrt (phaseProfile r) :=
  rfl

lemma signedSqrtProfile_sq {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    signedSqrtProfile r ^ 2 = phaseProfile r := by
  have hnn : 0 ≤ phaseProfile r := by linarith [(phaseProfile_bounds hr1 hr2).1, sq_nonneg (r - 1)]
  dsimp [signedSqrtProfile]; split_ifs <;> simp [Real.sq_sqrt hnn]

lemma signedSqrtProfile_bounds {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    (1 / 2) * |r - 1| ≤ |signedSqrtProfile r| ∧ |signedSqrtProfile r| ≤ 5 * |r - 1| := by
  have hsq : |signedSqrtProfile r| ^ 2 = phaseProfile r := by
    rw [sq_abs, signedSqrtProfile_sq hr1 hr2]
  have hb := phaseProfile_bounds hr1 hr2
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) ?_,
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  · rw [hsq, mul_pow, sq_abs]; linarith [hb.1]
  · rw [hsq, mul_pow, sq_abs]; linarith [hb.2, sq_nonneg (r - 1)]

lemma continuousOn_signedSqrtProfile :
    ContinuousOn signedSqrtProfile (Icc (1 / 20 : ℝ) 2) := by
  have hcont_q : ContinuousOn phaseProfile (Ioi (0 : ℝ)) := by
    unfold phaseProfile
    exact ((continuousOn_id.mul (Real.continuousOn_log.mono fun _ hx ↦
      (Set.mem_Ioi.mp hx).ne')).sub continuousOn_id).add continuousOn_const
  have h1 : ContinuousOn signedSqrtProfile (Icc (1 / 20 : ℝ) 1) := by
    refine (hcont_q.mono fun r hr ↦ (by linarith [hr.1] : 0 < r)).sqrt.neg.congr fun r hr ↦ ?_
    by_cases hr1 : r = 1
    · simp [signedSqrtProfile, phaseProfile, hr1]
    · simp [signedSqrtProfile, not_le.mpr (lt_of_le_of_ne hr.2 hr1)]
  have h2 : ContinuousOn signedSqrtProfile (Icc (1 : ℝ) 2) := by
    refine (hcont_q.mono fun r hr ↦ (by linarith [hr.1] : 0 < r)).sqrt.congr fun r hr ↦ ?_
    simp [signedSqrtProfile, hr.1]
  rw [show Icc (1 / 20 : ℝ) 2 = Icc (1 / 20 : ℝ) 1 ∪ Icc 1 2 by
    ext x
    simp only [mem_Icc, mem_union]
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases le_or_gt x 1 with h1' | h1'
      · exact Or.inl ⟨hlo, h1'⟩
      · exact Or.inr ⟨h1'.le, hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) <;> exact ⟨by linarith, by linarith⟩]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

lemma hasDerivAt_signedSqrtProfile {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) (hne : r ≠ 1) :
    HasDerivAt signedSqrtProfile (Real.log r / (2 * signedSqrtProfile r)) r := by
  have hr0 : 0 < r := by linarith
  have hq_pos : 0 < phaseProfile r := by
    linarith [(phaseProfile_bounds hr1 hr2).1, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  by_cases hlt : r < 1
  · have hev : signedSqrtProfile =ᶠ[𝓝 r] fun x : ℝ ↦ -Real.sqrt (phaseProfile x) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx; simp [signedSqrtProfile, not_le.mpr hx]
    refine (((hasDerivAt_phaseProfile hr0).sqrt hq_pos.ne').neg.congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [show signedSqrtProfile r = -Real.sqrt (phaseProfile r) by
      simp [signedSqrtProfile, not_le.mpr hlt]]
    field_simp [hq_pos.ne']
  · have hgt : 1 < r := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hev : signedSqrtProfile =ᶠ[𝓝 r] fun x : ℝ ↦ Real.sqrt (phaseProfile x) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx; simp [signedSqrtProfile, hx.le]
    refine (((hasDerivAt_phaseProfile hr0).sqrt hq_pos.ne').congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [show signedSqrtProfile r = Real.sqrt (phaseProfile r) by
      simp [signedSqrtProfile, hgt.le]]

/-- Jacobian weight `2 * signedSqrtProfile r / log r` (continuously extended to `√2` at `r = 1`). -/
@[expose] noncomputable def profileWeight (r : ℝ) : ℝ :=
  if r = 1 then Real.sqrt 2 else 2 * signedSqrtProfile r / Real.log r

lemma profileWeight_def (r : ℝ) :
    profileWeight r = if r = 1 then Real.sqrt 2 else 2 * signedSqrtProfile r / Real.log r := rfl

lemma profileWeight_bounds {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    1 / 20 ≤ profileWeight r ∧ profileWeight r ≤ 160 := by
  by_cases h1 : r = 1
  · simp only [profileWeight, h1, ↓reduceIte]
    exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt zero_le_two]; norm_num),
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)⟩
  · simp only [profileWeight, h1, ↓reduceIte]
    have hs := signedSqrtProfile_bounds hr1 hr2
    have hlog := log_bounds_of_mem_Icc hr1 hr2
    have hq_pos : 0 < phaseProfile r := by
      linarith [(phaseProfile_bounds hr1 hr2).1, sq_pos_of_ne_zero (sub_ne_zero.mpr h1)]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hsr_neg : signedSqrtProfile r < 0 := by
        rw [show signedSqrtProfile r = -Real.sqrt (phaseProfile r) by
          simp [signedSqrtProfile, not_le.mpr hlt]]
        linarith [Real.sqrt_pos.mpr hq_pos]
      rw [abs_of_neg hsr_neg, abs_of_neg (by linarith : r - 1 < 0)] at hs
      rw [show 2 * signedSqrtProfile r / Real.log r =
        2 * (-signedSqrtProfile r) / (-Real.log r) by ring]
      exact ⟨(le_div_iff₀ (by linarith [(hlog.2 hlt.le).2])).mpr
          (by nlinarith [hs.1, (hlog.2 hlt.le).1]),
        (div_le_iff₀ (by linarith [(hlog.2 hlt.le).2])).mpr
          (by nlinarith [hs.2, (hlog.2 hlt.le).2])⟩
    · have hsr_pos : 0 < signedSqrtProfile r := by
        rw [show signedSqrtProfile r = Real.sqrt (phaseProfile r) by
          simp [signedSqrtProfile, hgt.le]]
        exact Real.sqrt_pos.mpr hq_pos
      have hlog_pos : 0 < Real.log r := by linarith [(hlog.1 hgt.le).1]
      rw [abs_of_pos hsr_pos, abs_of_pos (by linarith : 0 < r - 1)] at hs
      exact ⟨(le_div_iff₀ hlog_pos).mpr (by nlinarith [hs.1, (hlog.1 hgt.le).2]),
        (div_le_iff₀ hlog_pos).mpr (by nlinarith [hs.2, (hlog.1 hgt.le).1])⟩

/-- Remainder quotient `(profileWeight r - √2) / signedSqrtProfile r`. -/
@[expose] noncomputable def profileQuotient (r : ℝ) : ℝ :=
  if r = 1 then 2 / 3 else (profileWeight r - Real.sqrt 2) / signedSqrtProfile r

lemma profileQuotient_def (r : ℝ) :
    profileQuotient r =
      if r = 1 then 2 / 3 else (profileWeight r - Real.sqrt 2) / signedSqrtProfile r :=
  rfl

lemma profileQuotient_bound {r : ℝ} (hr1 : 1 / 20 ≤ r) (hr2 : r ≤ 2) :
    |profileQuotient r| ≤ 128100 := by
  by_cases h1 : r = 1
  · simp only [profileQuotient, h1, ↓reduceIte, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  · simp only [profileQuotient, h1, ↓reduceIte]
    have hnum : |r * (Real.log r) ^ 2 - 2 * phaseProfile r| ≤ 400 * |r - 1| ^ 3 := by
      have hd : ∀ t ∈ Icc (1 / 20 : ℝ) 2,
          HasDerivAt (fun x : ℝ ↦ x * (Real.log x) ^ 2 - 2 * phaseProfile x)
            ((Real.log t) ^ 2) t := by
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h1' := (hasDerivAt_id t).mul ((Real.hasDerivAt_log ht0.ne').pow 2)
        refine (h1'.sub ((hasDerivAt_phaseProfile ht0).const_mul 2)).congr_deriv ?_
        simp only [id_eq, Pi.pow_apply]; field_simp [ht0.ne']; ring
      have hm := abs_sub_one_le_pow_of_deriv_le (C := 400) (d := 2) (by norm_num) hd
        (fun t ht ↦ by
          calc |Real.log t ^ 2| = |Real.log t| ^ 2 := by simp
            _ ≤ (20 * |t - 1|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_twenty ht.1 ht.2) 2
            _ = 400 * |t - 1| ^ 2 := by ring) hr1 hr2
      simpa [phaseProfile] using hm
    have hlog_ne : Real.log r ≠ 0 := fun h ↦ h1 ((Real.log_eq_zero.mp h).resolve_left
      (by linarith) |>.resolve_right (by linarith))
    have hweq : profileWeight r ^ 2 - 2 =
        (2 * (2 * phaseProfile r - r * (Real.log r) ^ 2) +
          2 * (r - 1) * (Real.log r) ^ 2) / (Real.log r) ^ 2 := by
      simp only [profileWeight, h1, ↓reduceIte]
      have hsq := signedSqrtProfile_sq hr1 hr2
      field_simp [hlog_ne]; linarith
    have hpos2 : 0 < |r - 1| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr h1))
    have hsq_diff : |profileWeight r ^ 2 - 2| ≤ 3202 * |r - 1| := by
      rw [hweq, abs_div]
      have htri := abs_add_le (2 * (2 * phaseProfile r - r * (Real.log r) ^ 2))
        (2 * (r - 1) * (Real.log r) ^ 2)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      simp only [abs_pow] at htri ⊢
      have hdiv_le : |2 * (2 * phaseProfile r - r * (Real.log r) ^ 2) +
          2 * (r - 1) * (Real.log r) ^ 2| / |Real.log r| ^ 2 ≤
          (2 * |r * (Real.log r) ^ 2 - 2 * phaseProfile r| +
            2 * |r - 1| * |Real.log r| ^ 2) / |Real.log r| ^ 2 :=
        div_le_div_of_nonneg_right htri (sq_nonneg _)
      have hpart1 : 2 * |r * (Real.log r) ^ 2 - 2 * phaseProfile r| / |Real.log r| ^ 2 ≤
          3200 * |r - 1| := by
        calc 2 * |r * (Real.log r) ^ 2 - 2 * phaseProfile r| / |Real.log r| ^ 2
            ≤ (2 * (400 * |r - 1| ^ 3)) / (((1 / 2) * |r - 1|) ^ 2) :=
              div_le_div₀ (by positivity) (by linarith) (by positivity)
                (pow_le_pow_left₀ (by positivity) (half_abs_le_abs_log hr1 hr2) 2)
          _ = 3200 * |r - 1| := by field_simp [hpos2.ne']; ring
      have hpart2 : 2 * |r - 1| * |Real.log r| ^ 2 / |Real.log r| ^ 2 = 2 * |r - 1| := by
        have hln : |Real.log r| ≠ 0 := abs_ne_zero.mpr hlog_ne
        field_simp [hln]
      rw [add_div] at hdiv_le; linarith
    have hw_sum : 1 / 20 ≤ profileWeight r + Real.sqrt 2 := by
      linarith [(profileWeight_bounds hr1 hr2).1, Real.sqrt_nonneg 2]
    have hdiff : |profileWeight r - Real.sqrt 2| ≤ 64040 * |r - 1| := by
      have hprod : |profileWeight r - Real.sqrt 2| * (profileWeight r + Real.sqrt 2) =
          |profileWeight r ^ 2 - 2| := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ profileWeight r + Real.sqrt 2), ← abs_mul]
        congr 1; nlinarith [Real.sq_sqrt zero_le_two]
      nlinarith [abs_nonneg (profileWeight r - Real.sqrt 2)]
    rw [abs_div]
    calc |profileWeight r - Real.sqrt 2| / |signedSqrtProfile r|
        ≤ (64040 * |r - 1|) / ((1 / 2) * |r - 1|) :=
          div_le_div₀ (by positivity) hdiff (by positivity) (signedSqrtProfile_bounds hr1 hr2).1
      _ = 128080 := by field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr h1)]; ring
      _ ≤ 128100 := by norm_num

lemma continuousOn_profileQuotient_off_one :
    ContinuousOn profileQuotient (Icc (1 / 20 : ℝ) 2 \ {1}) := by
  intro r hr
  have hr1 : 1 / 20 ≤ r := hr.1.1
  have hr2 : r ≤ 2 := hr.1.2
  have hne : r ≠ 1 := hr.2
  have hr0 : 0 < r := by linarith
  have hlog_ne : Real.log r ≠ 0 := fun h ↦ hne ((Real.log_eq_zero.mp h).resolve_left
    (by linarith) |>.resolve_right (by linarith))
  have hs_ne : signedSqrtProfile r ≠ 0 := fun h ↦ by
    have hsq := signedSqrtProfile_sq hr1 hr2; rw [h, zero_pow two_ne_zero] at hsq
    linarith [phaseProfile_pos_of_ne_one hr0 hne]
  have hev : profileQuotient =ᶠ[𝓝[Icc (1 / 20 : ℝ) 2 \ {1}] r]
      fun x : ℝ ↦ 2 / Real.log x - Real.sqrt 2 / signedSqrtProfile x := by
    filter_upwards [nhdsWithin_le_nhds
      (Filter.inter_mem (Ioi_mem_nhds hr0) (compl_singleton_mem_nhds hne))] with x hx
    have hxne : x ≠ 1 := hx.2
    simp only [profileQuotient, profileWeight, hxne, ↓reduceIte]
    have hsx : signedSqrtProfile x ≠ 0 := fun h ↦ by
      have hqx := phaseProfile_pos_of_ne_one hx.1 hxne
      dsimp [signedSqrtProfile] at h; split_ifs at h <;> simp [hqx.le] at h <;> linarith
    field_simp [hsx]
  have hcont_w : ContinuousWithinAt
      (fun x : ℝ ↦ 2 / Real.log x - Real.sqrt 2 / signedSqrtProfile x)
      (Icc (1 / 20 : ℝ) 2 \ {1}) r :=
    (continuousAt_const.div (Real.continuousAt_log hr0.ne') hlog_ne).continuousWithinAt.sub
      (continuousWithinAt_const.div
        ((continuousOn_signedSqrtProfile.mono sdiff_subset) r hr) hs_ne)
  exact hcont_w.congr_of_eventuallyEq hev (by
    simp only [profileQuotient, profileWeight, hne, ↓reduceIte]
    field_simp [hs_ne])

/-- Phase `-t (log(t / u) - 1)` in Gonek's oscillatory integral. -/
@[expose] noncomputable def gonekPhase (u t : ℝ) : ℝ :=
  -t * (Real.log (t / u) - 1)

lemma hasDerivAt_gonekPhase {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    HasDerivAt (gonekPhase u) (-Real.log (t / u)) t := by
  have hfn : gonekPhase u = fun x : ℝ ↦ -x * (Real.log (x / u) - 1) := funext fun _ ↦ rfl
  rw [hfn]
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (x / u) - 1) t⁻¹ t := by
    refine (((Real.hasDerivAt_log (div_pos ht hu).ne').comp t
      ((hasDerivAt_id t).div_const u)).sub_const 1).congr_deriv ?_
    field_simp [ht.ne', hu.ne']
  refine ((hasDerivAt_id t).neg.mul hd_log).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]; field_simp [ht.ne']; ring

/-- Amplitude `(t / (2π))^{σ - 1/2} (log(t / (2π)))^m` in Gonek's oscillatory integral. -/
@[expose] noncomputable def gonekAmp (σ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) ^ (σ - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ m

lemma gonekAmp_def (σ : ℝ) (m : ℕ) (t : ℝ) :
    gonekAmp σ m t = (t / (2 * Real.pi)) ^ (σ - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ m := rfl

/-- First derivative of `gonekAmp σ m`. -/
@[expose] noncomputable def gonekAmpDeriv (σ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  t⁻¹ * (t / (2 * Real.pi)) ^ (σ - 1 / 2) *
    ((σ - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ m +
      (m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1))

private noncomputable def gonekAmpDeriv2 (σ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  t⁻¹ ^ 2 * (t / (2 * Real.pi)) ^ (σ - 1 / 2) *
    ((σ - 1 / 2) * (σ - 3 / 2) * (Real.log (t / (2 * Real.pi))) ^ m +
      (m : ℝ) * (2 * σ - 2) * (Real.log (t / (2 * Real.pi))) ^ (m - 1))

lemma gonek_integrand_eq {a u σ t : ℝ} {m : ℕ} (ha : 10 ≤ a) (hu : 0 < u) (ht : a ≤ t) :
    Complex.exp (-(t : ℂ) * I * Complex.log ((t / (u * Real.exp 1) : ℝ) : ℂ)) *
      ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ) *
      ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) ^ m =
      ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)) := by
  have ht0 : 0 < t := by linarith
  have hlog1 : Complex.log ((t / (u * Real.exp 1) : ℝ) : ℂ) =
      ((Real.log (t / u) - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (by positivity),
      show t / (u * Real.exp 1) = (t / u) / Real.exp 1 by ring,
      Real.log_div (div_pos ht0 hu).ne' (Real.exp_ne_zero 1), Real.log_exp]
  rw [hlog1, ← Complex.ofReal_cpow (by positivity) (σ - 1 / 2)]
  dsimp [gonekAmp, gonekPhase]; push_cast; ring_nf

lemma gonekAmp_props {a σ t : ℝ} {m : ℕ} (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10)
    (hm : m ≤ 1) (ht1 : a / 2 ≤ t) (ht2 : t ≤ 20 * a) :
    ((a ≤ t → 0 ≤ gonekAmp σ m t) ∧
        gonekAmp σ m t ≤ 2 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m) ∧
      HasDerivAt (gonekAmp σ m) (gonekAmpDeriv σ m t) t ∧
      |gonekAmpDeriv σ m t| ≤ 42 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * (Real.log a) ^ m ∧
      ∀ s ∈ Icc (a / 2) (20 * a),
        |gonekAmpDeriv σ m t - gonekAmpDeriv σ m s| ≤
          3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * (Real.log a) ^ m * |t - s| := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have h2pi_lo : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2pi_hi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
  have hloga_gt1 : 1 < Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogm_le : ∀ {x : ℝ}, a / 2 ≤ x → x ≤ 20 * a →
      |Real.log (x / (2 * Real.pi))| ≤ 2 * Real.log a ∧
        (Real.log (x / (2 * Real.pi))) ^ m ≤ 2 * (Real.log a) ^ m := by
    intro x hx1 hx2
    have hgt_inv : (Real.exp 1)⁻¹ < x / (2 * Real.pi) := by
      have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [one_div]; exact inv_strictAnti₀ zero_lt_two hexp2
      have hhalf_lt : 1 / 2 < x / (2 * Real.pi) :=
        (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith)
      linarith
    have hlo : -1 ≤ Real.log (x / (2 * Real.pi)) := by
      calc -1 = Real.log ((Real.exp 1)⁻¹) := by rw [Real.log_inv, Real.log_exp]
        _ ≤ Real.log (x / (2 * Real.pi)) :=
            Real.log_le_log (inv_pos.mpr (Real.exp_pos 1)) hgt_inv.le
    have hhi : Real.log (x / (2 * Real.pi)) ≤ 2 * Real.log a := by
      have hdiv : x / (2 * Real.pi) ≤ a ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      calc Real.log (x / (2 * Real.pi)) ≤ Real.log (a ^ 2) :=
            Real.log_le_log (div_pos (by linarith) (by positivity)) hdiv
        _ = 2 * Real.log a := by rw [Real.log_pow]; norm_num
    have habs : |Real.log (x / (2 * Real.pi))| ≤ 2 * Real.log a := by
      rw [abs_le]; constructor <;> linarith
    refine ⟨habs, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp; linarith
  have hrpow_le : ∀ {x : ℝ}, a / 2 ≤ x → x ≤ 20 * a →
      (x / (2 * Real.pi)) ^ (σ - 1 / 2) ≤ (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) := by
    intro x hx1 hx2
    have hr_lo : 1 / 16 ≤ x / (2 * Real.pi * a) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [h2pi_hi]
    have hr_hi : x / (2 * Real.pi * a) ≤ 5 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [h2pi_lo])
    have heq : x / (2 * Real.pi) = (x / (2 * Real.pi * a)) * a := by field_simp [ha0.ne']
    rw [heq, Real.mul_rpow (by positivity) ha0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha0.le _)
    rcases le_or_gt (x / (2 * Real.pi * a)) 1 with hr1 | hr1
    · calc (x / (2 * Real.pi * a)) ^ (σ - 1 / 2)
          ≤ (x / (2 * Real.pi * a)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) hr1 (by linarith)
        _ = (x / (2 * Real.pi * a))⁻¹ := Real.rpow_neg_one _
        _ ≤ 16 := (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
        _ ≤ (10 : ℝ) ^ 10 := by norm_num
    · calc (x / (2 * Real.pi * a)) ^ (σ - 1 / 2)
          ≤ (x / (2 * Real.pi * a)) ^ (10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
        _ ≤ (5 : ℝ) ^ (10 : ℝ) := Real.rpow_le_rpow (by positivity) hr_hi (by norm_num)
        _ ≤ (10 : ℝ) ^ 10 := by norm_num
  have hd_pow : ∀ {x : ℝ}, 0 < x → HasDerivAt (fun y : ℝ ↦ (y / (2 * Real.pi)) ^ (σ - 1 / 2))
      ((σ - 1 / 2) * x⁻¹ * (x / (2 * Real.pi)) ^ (σ - 1 / 2)) x := by
    intro x hx0
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    refine (((hasDerivAt_id x).div_const (2 * Real.pi)).rpow_const
      (Or.inl (div_pos hx0 h2pi_pos).ne')).congr_deriv ?_
    simp only [id_eq]
    rw [show σ - 1 / 2 - 1 = (σ - 1 / 2) + (-1 : ℝ) by ring,
      Real.rpow_add (div_pos hx0 h2pi_pos), Real.rpow_neg_one]
    field_simp [hx0.ne']
  have hd_logm : ∀ {x : ℝ}, a / 2 ≤ x → HasDerivAt (fun y : ℝ ↦ (Real.log (y / (2 * Real.pi))) ^ m)
      ((m : ℝ) * (Real.log (x / (2 * Real.pi))) ^ (m - 1) * x⁻¹) x := by
    intro x hx1
    have hx0 : 0 < x := by linarith
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    refine ((((Real.hasDerivAt_log (div_pos hx0 h2pi_pos).ne').comp x
      ((hasDerivAt_id x).div_const (2 * Real.pi))).pow m)).congr_deriv ?_
    simp only [Function.comp_apply, id_eq]; field_simp [hx0.ne']
  have hd : HasDerivAt (gonekAmp σ m) (gonekAmpDeriv σ m t) t := by
    have hfn : gonekAmp σ m = fun x : ℝ ↦
        (x / (2 * Real.pi)) ^ (σ - 1 / 2) * (Real.log (x / (2 * Real.pi))) ^ m := funext fun _ ↦ rfl
    rw [hfn]; refine ((hd_pow ht0).mul (hd_logm ht1)).congr_deriv ?_; dsimp [gonekAmpDeriv]; ring
  have hlogt := hlogm_le ht1 ht2
  have hlogt_pow_abs : |Real.log (t / (2 * Real.pi))| ^ m ≤ 2 * (Real.log a) ^ m := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp
    · simpa using hlogt.1
  have hφ_bd : |(σ - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ m +
      (m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1)| ≤ 21 * (Real.log a) ^ m := by
    have h1 : |(σ - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ m| ≤ 20 * (Real.log a) ^ m := by
      rw [abs_mul, abs_pow]
      have hσ_abs : |σ - 1 / 2| ≤ 10 := by rw [abs_le]; constructor <;> linarith
      calc |σ - 1 / 2| * |Real.log (t / (2 * Real.pi))| ^ m ≤ 10 * (2 * Real.log a ^ m) :=
            mul_le_mul hσ_abs hlogt_pow_abs (pow_nonneg (abs_nonneg _) m) (by norm_num)
        _ = 20 * Real.log a ^ m := by ring
    have h2 : |(m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1)| ≤ (Real.log a) ^ m := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp; linarith
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨⟨fun hat ↦ ?_, ?_⟩, hd, ?_, ?_⟩
  · dsimp [gonekAmp]
    have hlog_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hlog_nn m)
  · dsimp [gonekAmp]
    calc (t / (2 * Real.pi)) ^ (σ - 1 / 2) * Real.log (t / (2 * Real.pi)) ^ m
        ≤ (t / (2 * Real.pi)) ^ (σ - 1 / 2) * (2 * Real.log a ^ m) :=
          mul_le_mul_of_nonneg_left hlogt.2 (Real.rpow_nonneg (by positivity) _)
      _ ≤ ((10 : ℝ) ^ 10 * a ^ (σ - 1 / 2)) * (2 * Real.log a ^ m) :=
          mul_le_mul_of_nonneg_right (hrpow_le ht1 ht2) (by positivity)
      _ = 2 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * Real.log a ^ m := by ring
  · dsimp [gonekAmpDeriv]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht0),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have htinv : t⁻¹ ≤ 2 * a⁻¹ := by
      rw [show (2 : ℝ) * a⁻¹ = (a / 2)⁻¹ by field_simp [ha0.ne']]
      exact inv_anti₀ (by positivity) ht1
    have hapow : a⁻¹ * a ^ (σ - 1 / 2) = a ^ (σ - 3 / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ha0]; congr 1; ring
    calc t⁻¹ * (t / (2 * Real.pi)) ^ (σ - 1 / 2) *
          |(σ - 1 / 2) * Real.log (t / (2 * Real.pi)) ^ m +
            (m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1)|
        ≤ (2 * a⁻¹ * ((10 : ℝ) ^ 10 * a ^ (σ - 1 / 2))) * (21 * Real.log a ^ m) :=
          mul_le_mul (mul_le_mul htinv (hrpow_le ht1 ht2) (Real.rpow_nonneg (by positivity) _)
            (by positivity)) hφ_bd (abs_nonneg _) (by positivity)
      _ = 42 * (10 : ℝ) ^ 10 * (a⁻¹ * a ^ (σ - 1 / 2)) * Real.log a ^ m := by ring
      _ = 42 * (10 : ℝ) ^ 10 * a ^ (σ - 3 / 2) * Real.log a ^ m := by rw [hapow]
  · intro s hs
    have hd2 : ∀ x ∈ Icc (a / 2) (20 * a),
        HasDerivAt (gonekAmpDeriv σ m) (gonekAmpDeriv2 σ m x) x := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hfn : gonekAmpDeriv σ m = fun y : ℝ ↦ y⁻¹ * (y / (2 * Real.pi)) ^ (σ - 1 / 2) *
          ((σ - 1 / 2) * (Real.log (y / (2 * Real.pi))) ^ m +
            (m : ℝ) * (Real.log (y / (2 * Real.pi))) ^ (m - 1)) := funext fun _ ↦ rfl
      rw [hfn]
      have hA := (hasDerivAt_inv hx0.ne').mul (hd_pow hx0)
      have hB : HasDerivAt (fun y : ℝ ↦ (σ - 1 / 2) * (Real.log (y / (2 * Real.pi))) ^ m +
          (m : ℝ) * (Real.log (y / (2 * Real.pi))) ^ (m - 1))
          ((σ - 1 / 2) * ((m : ℝ) * (Real.log (x / (2 * Real.pi))) ^ (m - 1) * x⁻¹)) x := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simpa using ((hd_logm hx.1).const_mul (σ - 1 / 2))
        · simpa using (((hd_logm hx.1).const_mul (σ - 1 / 2)).add_const (1 : ℝ))
      refine (hA.mul hB).congr_deriv ?_
      dsimp [gonekAmpDeriv2]; field_simp [hx0.ne']; ring
    have hd2_bd : ∀ x ∈ Icc (a / 2) (20 * a),
        |gonekAmpDeriv2 σ m x| ≤ 3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * (Real.log a) ^ m := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hlogx := hlogm_le hx.1 hx.2
      have hlogx_pow_abs : |Real.log (x / (2 * Real.pi))| ^ m ≤ 2 * (Real.log a) ^ m := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simp
        · simpa using hlogx.1
      have hxinv2 : x⁻¹ ^ 2 ≤ 4 * a⁻¹ ^ 2 := by
        have hxinv : x⁻¹ ≤ 2 * a⁻¹ := by
          rw [show (2 : ℝ) * a⁻¹ = (a / 2)⁻¹ by field_simp [ha0.ne']]
          exact inv_anti₀ (by positivity) hx.1
        calc x⁻¹ ^ 2 ≤ (2 * a⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hx0.le) hxinv 2
          _ = 4 * a⁻¹ ^ 2 := by ring
      have hψ_bd : |(σ - 1 / 2) * (σ - 3 / 2) * (Real.log (x / (2 * Real.pi))) ^ m +
          (m : ℝ) * (2 * σ - 2) * (Real.log (x / (2 * Real.pi))) ^ (m - 1)| ≤
          300 * (Real.log a) ^ m := by
        have h1 : |(σ - 1 / 2) * (σ - 3 / 2) * (Real.log (x / (2 * Real.pi))) ^ m| ≤
            200 * (Real.log a) ^ m := by
          rw [abs_mul, abs_mul, abs_pow]
          have hs1 : |σ - 1 / 2| ≤ 10 := by rw [abs_le]; constructor <;> linarith
          have hs2 : |σ - 3 / 2| ≤ 10 := by rw [abs_le]; constructor <;> linarith
          calc |σ - 1 / 2| * |σ - 3 / 2| * |Real.log (x / (2 * Real.pi))| ^ m
              ≤ (10 * 10) * (2 * Real.log a ^ m) :=
                mul_le_mul (mul_le_mul hs1 hs2 (abs_nonneg _) (by norm_num)) hlogx_pow_abs
                  (pow_nonneg (abs_nonneg _) m) (by norm_num)
            _ = 200 * Real.log a ^ m := by ring
        have h2 : |(m : ℝ) * (2 * σ - 2) * (Real.log (x / (2 * Real.pi))) ^ (m - 1)| ≤
            100 * (Real.log a) ^ m := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
          · simp
          · simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, pow_one]
            rw [abs_le]; constructor <;> linarith
        exact (abs_add_le _ _).trans (by linarith)
      have hapow2 : a⁻¹ ^ 2 * a ^ (σ - 1 / 2) = a ^ (σ - 5 / 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha0.le,
          ← Real.rpow_add ha0]; congr 1; norm_num; ring
      dsimp [gonekAmpDeriv2]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc x⁻¹ ^ 2 * (x / (2 * Real.pi)) ^ (σ - 1 / 2) *
            |(σ - 1 / 2) * (σ - 3 / 2) * (Real.log (x / (2 * Real.pi))) ^ m +
              (m : ℝ) * (2 * σ - 2) * (Real.log (x / (2 * Real.pi))) ^ (m - 1)|
          ≤ (4 * a⁻¹ ^ 2 * ((10 : ℝ) ^ 10 * a ^ (σ - 1 / 2))) * (300 * Real.log a ^ m) :=
            mul_le_mul (mul_le_mul hxinv2 (hrpow_le hx.1 hx.2) (Real.rpow_nonneg (by positivity) _)
              (by positivity)) hψ_bd (abs_nonneg _) (by positivity)
        _ = 1200 * (10 : ℝ) ^ 10 * (a⁻¹ ^ 2 * a ^ (σ - 1 / 2)) * Real.log a ^ m := by ring
        _ ≤ 3000 * (10 : ℝ) ^ 10 * a ^ (σ - 5 / 2) * Real.log a ^ m := by
            rw [hapow2]
            nlinarith [Real.rpow_nonneg ha0.le (σ - 5 / 2),
              pow_nonneg (zero_le_one.trans hloga_gt1.le) m]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hd2 x hx).hasDerivWithinAt)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hd2_bd x hx)
      (convex_Icc (a / 2) (20 * a)) hs ⟨ht1, ht2⟩
    simpa [Real.norm_eq_abs] using hmv

lemma norm_integral_gonekAmp_of_osc_bound {a u σ x y B : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1) (hu : 0 < u)
    (hB : 0 ≤ B) (hax : a ≤ x) (hxy : x ≤ y) (hya : y ≤ 20 * a)
    (hosc : ∀ {p q : ℝ}, x ≤ p → p ≤ q → q ≤ y →
      ‖∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤ B) :
    ‖∫ t in x..y, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      4 * B * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
  let M : ℝ := 2 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m
  have ha0 : 0 < a := by linarith
  have hM_nn : 0 ≤ M := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ a)
    dsimp [M]; positivity
  have hpiece_bd : ∀ {p q : ℝ}, x ≤ p → p ≤ q → q ≤ y →
      (MonotoneOn (gonekAmp σ m) (Icc p q) ∨ AntitoneOn (gonekAmp σ m) (Icc p q)) →
      ‖∫ t in p..q, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
        B * M := fun hxp hpq hqy hmono ↦
    MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn hpq hB hM_nn
      (fun t ht ↦ (hasDerivAt_gonekPhase hu (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun z hz ↦ hosc hxp hz.1 (hz.2.trans hqy))
      (fun z hz ↦ hosc (hxp.trans hz.1) hz.2 hqy)
      (fun z hz ↦ (gonekAmp_props ha hσ1 hσ2 hm (by linarith [hz.1]) (by linarith [hz.2])).1.1
        (by linarith [hz.1]))
      (fun z hz ↦ (gonekAmp_props ha hσ1 hσ2 hm (by linarith [hz.1]) (by linarith [hz.2])).1.2)
      hmono
  let φ : ℝ → ℝ := fun t ↦ (σ - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ m +
    (m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1)
  have hmono_of_sign : ∀ {p q : ℝ}, x ≤ p → p ≤ q → q ≤ y →
      ((∀ t ∈ Icc p q, 0 ≤ φ t) ∨ (∀ t ∈ Icc p q, φ t ≤ 0)) →
      MonotoneOn (gonekAmp σ m) (Icc p q) ∨ AntitoneOn (gonekAmp σ m) (Icc p q) := by
    intro p q hxp hpq hqy hsign
    have hd_all : ∀ t ∈ Icc p q, HasDerivAt (gonekAmp σ m) (gonekAmpDeriv σ m t) t := fun t ht ↦
      (gonekAmp_props ha hσ1 hσ2 hm (by linarith [hxp, ht.1]) (by linarith [ht.2, hqy])).2.1
    have hdiff : DifferentiableOn ℝ (gonekAmp σ m) (interior (Icc p q)) := fun t ht ↦
      (hd_all t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn (gonekAmp σ m) (Icc p q) := fun t ht ↦
      (hd_all t ht).continuousAt.continuousWithinAt
    rcases hsign with hpos | hneg
    · left; refine monotoneOn_of_deriv_nonneg (convex_Icc p q) hcont hdiff fun t ht ↦ ?_
      rw [(hd_all t (interior_subset ht)).deriv]; dsimp [gonekAmpDeriv]
      have ht0 : 0 < t := by linarith [(interior_subset ht).1]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le) (Real.rpow_nonneg (by positivity) _))
        (hpos t (interior_subset ht))
    · right; refine antitoneOn_of_deriv_nonpos (convex_Icc p q) hcont hdiff fun t ht ↦ ?_
      rw [(hd_all t (interior_subset ht)).deriv]; dsimp [gonekAmpDeriv]
      have ht0 : 0 < t := by linarith [(interior_subset ht).1]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (inv_nonneg.mpr ht0.le) (Real.rpow_nonneg (by positivity) _))
        (hneg t (interior_subset ht))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · refine (hpiece_bd le_rfl hxy le_rfl (hmono_of_sign le_rfl hxy le_rfl ?_)).trans
      (by dsimp [M]; nlinarith [mul_nonneg hB hM_nn])
    rcases le_total 0 (σ - 1 / 2) with hσ | hσ
    · exact Or.inl fun t _ ↦ by dsimp [φ]; simpa using hσ
    · exact Or.inr fun t _ ↦ by dsimp [φ]; simpa using hσ
  · rcases le_total (1 / 2) σ with hσ | hσ
    · refine (hpiece_bd le_rfl hxy le_rfl (hmono_of_sign le_rfl hxy le_rfl
        (Or.inl fun t ht ↦ ?_))).trans (by dsimp [M]; nlinarith [mul_nonneg hB hM_nn])
      dsimp [φ]; simp only [pow_one, Nat.cast_one, pow_zero, one_mul]
      have h2pi_hi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
      have hlp : 0 ≤ Real.log (t / (2 * Real.pi)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [ht.1]))
      nlinarith
    · have h2pi_hi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
      have hφ_anti : AntitoneOn φ (Icc x y) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
        dsimp [φ]; simp only [pow_one, Nat.cast_one, pow_zero, one_mul]
        have hlog12 : Real.log (t₁ / (2 * Real.pi)) ≤ Real.log (t₂ / (2 * Real.pi)) :=
          Real.log_le_log (div_pos (by linarith [ht₁.1]) (by positivity))
            (div_le_div_of_nonneg_right h12 (by positivity))
        nlinarith
      have hφ_cont : ContinuousOn φ (Icc x y) := by
        dsimp [φ]; simp only [pow_one, Nat.cast_one, pow_zero, one_mul]
        exact ContinuousOn.add (continuousOn_const.mul (Real.continuousOn_log.comp
          (continuousOn_id.div_const _) fun t ht ↦
            (div_pos (by linarith [ht.1]) (by positivity)).ne'))
          continuousOn_const
      have hsplit : ∃ c ∈ Icc x y,
          (MonotoneOn (gonekAmp σ 1) (Icc x c) ∨ AntitoneOn (gonekAmp σ 1) (Icc x c)) ∧
          (MonotoneOn (gonekAmp σ 1) (Icc c y) ∨ AntitoneOn (gonekAmp σ 1) (Icc c y)) := by
        by_cases hφy : 0 ≤ φ y
        · exact ⟨x, left_mem_Icc.mpr hxy,
            Or.inl (fun t₁ hx₁ t₂ hx₂ _ ↦ by
              have hx1' := mem_Icc.mp hx₁
              have hx2' := mem_Icc.mp hx₂
              have hteq : t₁ = t₂ := le_antisymm (hx1'.2.trans hx2'.1) (hx2'.2.trans hx1'.1)
              rw [hteq]),
            hmono_of_sign le_rfl hxy le_rfl
              (Or.inl fun t ht ↦ hφy.trans (hφ_anti ht (right_mem_Icc.mpr hxy) ht.2))⟩
        · by_cases hφx : φ x ≤ 0
          · exact ⟨x, left_mem_Icc.mpr hxy,
              Or.inl (fun t₁ hx₁ t₂ hx₂ _ ↦ by
                have hx1' := mem_Icc.mp hx₁
                have hx2' := mem_Icc.mp hx₂
                have hteq : t₁ = t₂ := le_antisymm (hx1'.2.trans hx2'.1) (hx2'.2.trans hx1'.1)
                rw [hteq]),
              hmono_of_sign le_rfl hxy le_rfl
                (Or.inr fun t ht ↦ (hφ_anti (left_mem_Icc.mpr hxy) ht ht.1).trans hφx)⟩
          · push Not at hφy hφx
            obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' hxy hφ_cont ⟨hφy.le, hφx.le⟩
            refine ⟨c, hc, hmono_of_sign le_rfl hc.1 hc.2 (Or.inl fun t ht ↦ ?_),
              hmono_of_sign hc.1 hc.2 le_rfl (Or.inr fun t ht ↦ ?_)⟩
            · rw [← hφc]; exact hφ_anti ⟨ht.1, ht.2.trans hc.2⟩ hc ht.2
            · rw [← hφc]; exact hφ_anti hc ⟨hc.1.trans ht.1, ht.2⟩ ht.1
      obtain ⟨c, hc, hm1, hm2⟩ := hsplit
      have hint_cont : ContinuousOn (fun t : ℝ ↦
          ((gonekAmp σ 1 t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))) (Icc x y) :=
        ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
          (gonekAmp_props ha hσ1 hσ2 hm (by linarith [ht.1])
            (by linarith [ht.2])).2.1.continuousAt.continuousWithinAt)
          (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
              (hasDerivAt_gonekPhase hu (by linarith [ht.1])).continuousAt.continuousWithinAt)))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hint_cont.mono (Icc_subset_Icc_right hc.2)).intervalIntegrable_of_Icc hc.1)
        ((hint_cont.mono (Icc_subset_Icc_left hc.1)).intervalIntegrable_of_Icc hc.2)]
      have hloga_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
      have hpos_term : 0 ≤ B * ((10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ 1) :=
        mul_nonneg hB (by positivity)
      exact ((norm_add_le _ _).trans (add_le_add (hpiece_bd le_rfl hc.1 hc.2 hm1)
        (hpiece_bd hc.1 hc.2 le_rfl hm2))).trans (by dsimp [M]; linarith)

lemma norm_integral_gonekAmp_away_le {a u σ x y : ℝ} {m : ℕ}
    (ha : 10 ≤ a) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 10) (hm : m ≤ 1) (hu : 0 < u)
    (hax : a ≤ x) (hxy : x ≤ y) (hya : y ≤ 20 * a) (haway : u ≤ x / 2 ∨ 2 * y ≤ u) :
    ‖∫ t in x..y, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
      16 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
  refine (norm_integral_gonekAmp_of_osc_bound ha hσ1 hσ2 hm hu zero_le_four hax hxy hya
    fun {p q} hxp hpq hqy ↦ ?_).trans_eq (by ring)
  have hlog_ge : ∀ t ∈ Icc p q, (1 / 2 : ℝ) ≤ |-Real.log (t / u)| := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rcases haway with hlow | hhi
    · have h2 : (2 : ℝ) ≤ t / u := (le_div_iff₀ hu).mpr (by linarith [ht.1])
      rw [abs_neg, abs_of_pos (Real.log_pos (by linarith))]
      have hinv := Real.one_sub_inv_le_log_of_pos (div_pos ht0 hu)
      have hinv2 : (t / u)⁻¹ ≤ 1 / 2 :=
        (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
      linarith
    · have h2 : t / u ≤ 1 / 2 := (div_le_iff₀ hu).mpr (by linarith [ht.2])
      rw [abs_neg, abs_of_neg (Real.log_neg (by positivity) (by linarith))]
      have hup := Real.log_le_sub_one_of_pos (div_pos ht0 hu)
      linarith
  have hanti : AntitoneOn (fun t : ℝ ↦ -Real.log (t / u)) (Icc p q) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    neg_le_neg (Real.log_le_log (div_pos (by linarith [ht₁.1]) hu)
      (div_le_div_of_nonneg_right h12 hu.le))
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log (t / u)) (Icc p q) :=
    ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_id.div_const u) fun t ht ↦
      (div_pos (by linarith [ht.1]) hu).ne')
  have hvd := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hpq
    (fun t ht ↦ hasDerivAt_gonekPhase hu (by linarith [ht.1])) hcont (Or.inr hanti)
    (fun t ht h0 ↦ by have := hlog_ge t ht; rw [h0, abs_zero] at this; linarith)
  have h1 : |-Real.log (p / u)|⁻¹ ≤ 2 :=
    (inv_le_comm₀ (by linarith [hlog_ge p (left_mem_Icc.mpr hpq)]) (by norm_num)).mpr
      (by linarith [hlog_ge p (left_mem_Icc.mpr hpq)])
  have h2 : |-Real.log (q / u)|⁻¹ ≤ 2 :=
    (inv_le_comm₀ (by linarith [hlog_ge q (right_mem_Icc.mpr hpq)]) (by norm_num)).mpr
      (by linarith [hlog_ge q (right_mem_Icc.mpr hpq)])
  exact hvd.trans (by linarith [max_le h1 h2])

end Papers.arxiv_2405_11084
