module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Duerr, J. Ziehn, R. Kohlhaas, M.
   Roschani, M. Ruf, J. Beyerer, "Realtime Global Optimization of a Fail-Safe Emergency Stop
   Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving",
   arXiv:2405.08401 (v1), https://arxiv.org/abs/2405.08401v1, DOI:
   https://doi.org/10.1109/ITSC45102.2020.9294578. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_08401.Kinematics
public import Papers.arxiv_2405_08401.FubiniDecomposition
public import Papers.arxiv_2405_08401.SubstitutionCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Basic

/-!
# Pushforward Substitution Integrals and Approximation Bridges (`PushforwardLimits`)

Formalization of Section IV-A5 pushforward change-of-variables identities, quadratic-approximation
error bounds, and regime-splitting bridges to the Fubini region decomposition of F. Duerr, J.
Ziehn, R. Kohlhaas, M. Roschani, M. Ruf, and J. Beyerer, *"Realtime Global Optimization of a
Fail-Safe Emergency Stop Maneuver for Arbitrary Electrical / Electronical Failures in Automated
Driving"*, `arXiv:2405.08401v1`.

All results are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **1D pushforward substitution identities**: `integral_sigmaCPlay_eq`, `integral_sigmaCStop_eq`,
  `integral_stoppingTiming_C_eq`, `integral_stoppingTiming_C_split_eq`,
  `integral_approxSigmaBPlay_eq`, `integral_sigmaBStop_eq`.
* **Bridges to `FubiniDecomposition` and regime splitting**: `expectedPenaltyC`,
  `expectedPenaltyC_eq_penaltyC`, `penaltyB_eq_integral_linear`, `sigmaBQuadApprox`,
  `expectedPenaltyBQuadApprox`, `intervalIntegrable_sigmaBQuadApprox_upper`,
  `intervalIntegrable_sigmaBQuadApprox_const`, `abs_penaltyB_sub_expectedPenaltyBQuadApprox_le`,
  `expectedPenaltyBPlay`, `expectedPenaltyBStop`,
  `expectedPenaltyBQuadApprox_eq_play_add_middle_add_stop`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08401

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Section IV-A5: One-Dimensional Pushforward Change-of-Variables Identities -/

private theorem signBranch_mul_abs' {signBranch L : ℝ}
    (hσ : signBranch ^ 2 = 1) (hsign : 0 ≤ signBranch * L) : signBranch * |L| = L := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp only [one_mul] at hsign ⊢; exact abs_of_nonneg hsign
  · rw [abs_of_nonpos (by linarith)]; ring

private theorem intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (h : ∀ x ∈ Ioo t₀ t₁, f x = g x) :
    ∫ x in t₀..t₁, f x = ∫ x in t₀..t₁, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ t₁} = 0)] with x hx hmem
  rw [uIoc_of_le ht] at hmem; exact h x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

private theorem intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (h : ∀ x ∈ Ioo t₀ t₁, f x = g x)
    (hf : IntervalIntegrable f volume t₀ t₁) : IntervalIntegrable g volume t₀ t₁ := by
  refine hf.congr_ae ?_
  rw [Filter.EventuallyEq, uIoc_of_le ht, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ t₁} = 0)] with x hx hmem
  exact h x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

private theorem hasDerivAt_sigmaCPlay_tFail (v₀ aNext tFail t : ℝ) :
    HasDerivAt (fun τ => sigmaCPlay v₀ aNext τ t) (-aNext * (t - tFail)) tFail := by
  have hsub : HasDerivAt (fun τ => t - τ) (0 - 1) tFail :=
    (hasDerivAt_const tFail t).sub (hasDerivAt_id tFail)
  have hmul : HasDerivAt (fun τ => v₀ * t + aNext * (t - τ) ^ 2 / 2)
      (aNext * (2 * (t - tFail) ^ 1 * (0 - 1)) / 2) tFail :=
    (((hsub.pow 2).const_mul aNext).div_const 2).const_add (v₀ * t)
  refine hmul.congr_deriv ?_; ring

private theorem sigmaCPlay_pushforward_integrand_eq (W : ℝ → ℝ → ℝ)
    (v₀ : ℝ) {aNext tFail t : ℝ} (ha : aNext < 0) (ht : tFail < t) :
    (√(-aNext))⁻¹ * ((-aNext * (t - tFail)) *
      (W t (sigmaCPlay v₀ aNext tFail t) / √(2 * v₀ * t - 2 * sigmaCPlay v₀ aNext tFail t))) =
      W t (sigmaCPlay v₀ aNext tFail t) := by
  have hden : 0 < -aNext := neg_pos.mpr ha; have hdiff : 0 < t - tFail := sub_pos.mpr ht
  rw [show 2 * v₀ * t - 2 * sigmaCPlay v₀ aNext tFail t = (-aNext) * (t - tFail) ^ 2 by
      rw [sigmaCPlay_def]; ring, Real.sqrt_mul hden.le, Real.sqrt_sq hdiff.le]
  have h1 : √(-aNext) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
  have h2 : t - tFail ≠ 0 := hdiff.ne'; have hsq : √(-aNext) ^ 2 = -aNext := Real.sq_sqrt hden.le
  field_simp; rw [hsq]; ring

/-- Pushforward change-of-variables identity on `C_▶`: for `aNext < 0` and `t₀ ≤ t₁ ≤ t`,
integrating `W t (sigmaCPlay v₀ aNext tFail t)` over `tFail ∈ [t₀, t₁]` equals
`(√(-aNext))⁻¹` times the spatial integral of `W t s / √(2 * v₀ * t - 2 * s)`. -/
theorem integral_sigmaCPlay_eq (W : ℝ → ℝ → ℝ) {v₀ aNext t₀ t₁ t : ℝ}
    (ha : aNext < 0) (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t) :
    ∫ tFail in t₀..t₁, W t (sigmaCPlay v₀ aNext tFail t) =
      (√(-aNext))⁻¹ *
        ∫ s in (sigmaCPlay v₀ aNext t₀ t)..(sigmaCPlay v₀ aNext t₁ t),
          W t s / √(2 * v₀ * t - 2 * s) := by
  let f : ℝ → ℝ := fun tFail => sigmaCPlay v₀ aNext tFail t
  let f' : ℝ → ℝ := fun tFail => -aNext * (t - tFail)
  let g : ℝ → ℝ := fun s => W t s / √(2 * v₀ * t - 2 * s)
  have hf_cont : Continuous f := by
    simp only [f, sigmaCPlay_def]
    exact continuous_const.add
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const 2)
  have hf_deriv : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt f (f' x) x :=
    fun x _ => hasDerivAt_sigmaCPlay_tFail v₀ aNext x t
  have hf_nonneg : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), 0 ≤ f' x := by
    intro x hx; rw [min_eq_left ht₀, max_eq_right ht₀] at hx
    exact mul_nonneg (neg_pos.mpr ha).le (sub_nonneg.mpr (le_trans hx.2.le ht₁))
  have hcongr : ∫ tFail in t₀..t₁, W t (f tFail) =
      ∫ tFail in t₀..t₁, (√(-aNext))⁻¹ * (f' tFail * g (f tFail)) :=
    intervalIntegral_congr_Ioo ht₀ fun x hx =>
      (sigmaCPlay_pushforward_integrand_eq W v₀ ha (lt_of_lt_of_le hx.2 ht₁)).symm
  rw [hcongr, intervalIntegral.integral_const_mul]; congr 1
  simpa only [smul_eq_mul, Function.comp_def] using
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
      hf_cont.continuousOn hf_deriv hf_nonneg

private theorem intervalIntegrable_sigmaCPlay_pushforward (W : ℝ → ℝ → ℝ)
    (v₀ : ℝ) {aNext t₀ t₁ t : ℝ} (ha : aNext < 0) (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t)
    (hW : Continuous (W t)) :
    IntervalIntegrable (fun s => W t s / √(2 * v₀ * t - 2 * s)) volume
      (sigmaCPlay v₀ aNext t₀ t) (sigmaCPlay v₀ aNext t₁ t) := by
  let f : ℝ → ℝ := fun tFail => sigmaCPlay v₀ aNext tFail t
  let f' : ℝ → ℝ := fun tFail => -aNext * (t - tFail)
  let g : ℝ → ℝ := fun s => W t s / √(2 * v₀ * t - 2 * s)
  have hf_cont : Continuous f := by
    simp only [f, sigmaCPlay_def]
    exact continuous_const.add
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const 2)
  have hf_deriv : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt f (f' x) x :=
    fun x _ => hasDerivAt_sigmaCPlay_tFail v₀ aNext x t
  have hf_nonneg : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), 0 ≤ f' x := by
    intro x hx; rw [min_eq_left ht₀, max_eq_right ht₀] at hx
    exact mul_nonneg (neg_pos.mpr ha).le (sub_nonneg.mpr (le_trans hx.2.le ht₁))
  have hiff := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg
    (g := g) hf_cont.continuousOn hf_deriv hf_nonneg
  simp only [smul_eq_mul, Function.comp_def] at hiff; rw [← hiff]
  have hcontBase : Continuous (fun tFail => √(-aNext) * W t (f tFail)) :=
    continuous_const.mul (hW.comp hf_cont)
  refine intervalIntegrable_congr_Ioo ht₀ (fun x hx => ?_)
    (hcontBase.intervalIntegrable (μ := volume) t₀ t₁)
  have h1 := sigmaCPlay_pushforward_integrand_eq W v₀ ha (lt_of_lt_of_le hx.2 ht₁)
  have hsqrtNe : √(-aNext) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr ha)).ne'
  calc √(-aNext) * W t (f x)
      = √(-aNext) * ((√(-aNext))⁻¹ * (f' x * g (f x))) := by rw [h1]
    _ = f' x * g (f x) := by rw [← mul_assoc, mul_inv_cancel₀ hsqrtNe, one_mul]

/-- Pushforward change-of-variables identity on `C_■`: for `0 < v₀` and `t₀ ≤ t₁`,
integrating `W t (sigmaCStop v₀ aNext tFail)` over `tFail ∈ [t₀, t₁]` equals
`v₀⁻¹ * ∫ s in (sigmaCStop v₀ aNext t₀)..(sigmaCStop v₀ aNext t₁), W t s`. -/
theorem integral_sigmaCStop_eq (W : ℝ → ℝ → ℝ) {v₀ aNext t₀ t₁ t : ℝ}
    (hv : 0 < v₀) (_ht₀ : t₀ ≤ t₁) :
    ∫ tFail in t₀..t₁, W t (sigmaCStop v₀ aNext tFail) =
      v₀⁻¹ * ∫ s in (sigmaCStop v₀ aNext t₀)..(sigmaCStop v₀ aNext t₁), W t s := by
  let f : ℝ → ℝ := fun tFail => sigmaCStop v₀ aNext tFail
  have hf_cont : Continuous f := by
    simp only [f, sigmaCStop_def]; exact (continuous_const.mul continuous_id).sub continuous_const
  have hf_deriv : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt f v₀ x := fun x _ => by
    have hlin : HasDerivAt (fun τ => v₀ * τ) v₀ x := by
      simpa using (hasDerivAt_id x).const_mul v₀
    exact hlin.sub_const (v₀ ^ 2 / (2 * aNext))
  have hf_nonneg : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), (0 : ℝ) ≤ v₀ := fun _ _ => hv.le
  have hcongr : ∫ tFail in t₀..t₁, W t (f tFail) =
      ∫ tFail in t₀..t₁, v₀⁻¹ * (v₀ * W t (f tFail)) :=
    intervalIntegral.integral_congr fun x _ => by rw [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
  rw [hcongr, intervalIntegral.integral_const_mul]; congr 1
  simpa only [smul_eq_mul, Function.comp_def] using
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := W t)
      hf_cont.continuousOn hf_deriv hf_nonneg

private theorem stoppingTiming_split_eq {v₀ aNext t : ℝ} (hv : 0 ≤ v₀) (ha : aNext < 0) :
    stoppingTiming v₀ (t + v₀ / aNext) aNext t = v₀ * t + v₀ ^ 2 / (2 * aNext) := by
  rw [stoppingTiming_eq_sigmaCStop hv ha le_rfl, sigmaCStop_def]
  have ha0 : aNext ≠ 0 := ha.ne; field_simp; ring

private theorem sigmaCPlay_split_eq {v₀ aNext t : ℝ} (ha : aNext < 0) :
    sigmaCPlay v₀ aNext (t + v₀ / aNext) t = v₀ * t + v₀ ^ 2 / (2 * aNext) := by
  rw [sigmaCPlay_def]; have ha0 : aNext ≠ 0 := ha.ne; field_simp; ring

private theorem sigmaCStop_le_split {v₀ aNext t₀ t : ℝ}
    (hv : 0 < v₀) (ha : aNext < 0) (ht₀ : t₀ ≤ t + v₀ / aNext) :
    sigmaCStop v₀ aNext t₀ ≤ v₀ * t + v₀ ^ 2 / (2 * aNext) := by
  have hmul : v₀ * t₀ ≤ v₀ * (t + v₀ / aNext) := mul_le_mul_of_nonneg_left ht₀ hv.le
  rw [sigmaCStop_def]; have ha0 : aNext ≠ 0 := ha.ne
  have heq : v₀ * (t + v₀ / aNext) - v₀ ^ 2 / (2 * aNext) = v₀ * t + v₀ ^ 2 / (2 * aNext) := by
    field_simp; ring
  linarith

private theorem split_le_sigmaCPlay {v₀ aNext t₀ t : ℝ}
    (ha : aNext < 0) (ht1 : t + v₀ / aNext ≤ t₀) (ht2 : t₀ ≤ t) :
    v₀ * t + v₀ ^ 2 / (2 * aNext) ≤ sigmaCPlay v₀ aNext t₀ t := by
  rw [sigmaCPlay_def]
  have hsq : (t - t₀) ^ 2 ≤ (-(v₀ / aNext)) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr ht2) (by linarith) 2
  have hmul : aNext * (-(v₀ / aNext)) ^ 2 ≤ aNext * (t - t₀) ^ 2 :=
    mul_le_mul_of_nonpos_left hsq ha.le
  have ha0 : aNext ≠ 0 := ha.ne
  have heq : aNext * (-(v₀ / aNext)) ^ 2 / 2 = v₀ ^ 2 / (2 * aNext) := by field_simp
  linarith

private theorem sigmaCPlay_mono {v₀ aNext t₀ t₁ t : ℝ}
    (ha : aNext < 0) (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t) :
    sigmaCPlay v₀ aNext t₀ t ≤ sigmaCPlay v₀ aNext t₁ t := by
  rw [sigmaCPlay_def, sigmaCPlay_def]
  have hsq : (t - t₁) ^ 2 ≤ (t - t₀) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr ht₁) (by linarith) 2
  linarith [mul_le_mul_of_nonpos_left hsq ha.le]

private theorem integral_stoppingTiming_C_stop_piece (W : ℝ → ℝ → ℝ)
    {v₀ aNext t₀ t₁ t : ℝ} (hv : 0 < v₀) (ha : aNext < 0)
    (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t + v₀ / aNext) :
    ∫ tFail in t₀..t₁, W t (stoppingTiming v₀ tFail aNext t) =
      ∫ s in (stoppingTiming v₀ t₀ aNext t)..(stoppingTiming v₀ t₁ aNext t),
        W t s * derivTauC v₀ aNext t s := by
  rw [stoppingTiming_eq_sigmaCStop hv.le ha (le_trans ht₀ ht₁),
    stoppingTiming_eq_sigmaCStop hv.le ha ht₁]
  have hLHS : ∫ tFail in t₀..t₁, W t (stoppingTiming v₀ tFail aNext t) =
      ∫ tFail in t₀..t₁, W t (sigmaCStop v₀ aNext tFail) :=
    intervalIntegral.integral_congr fun x hx =>
      congrArg (W t) (stoppingTiming_eq_sigmaCStop hv.le ha (le_trans (uIcc_of_le ht₀ ▸ hx).2 ht₁))
  have hs₀₁ : sigmaCStop v₀ aNext t₀ ≤ sigmaCStop v₀ aNext t₁ := by
    rw [sigmaCStop_def, sigmaCStop_def]; linarith [mul_le_mul_of_nonneg_left ht₀ hv.le]
  have hs_split := sigmaCStop_le_split hv ha ht₁
  have hRHS : ∫ s in (sigmaCStop v₀ aNext t₀)..(sigmaCStop v₀ aNext t₁),
      W t s * derivTauC v₀ aNext t s =
      v₀⁻¹ * ∫ s in (sigmaCStop v₀ aNext t₀)..(sigmaCStop v₀ aNext t₁), W t s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo hs₀₁ fun s hs => ?_
    rw [derivTauC_def]; split_ifs with hlt <;> [exact absurd hlt (by linarith [hs.2]); ring]
  rw [hLHS, hRHS, integral_sigmaCStop_eq W hv ht₀]

private theorem integral_stoppingTiming_C_play_piece (W : ℝ → ℝ → ℝ)
    {v₀ aNext t₀ t₁ t : ℝ} (ha : aNext < 0)
    (htSplit : t + v₀ / aNext ≤ t₀) (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t) :
    ∫ tFail in t₀..t₁, W t (stoppingTiming v₀ tFail aNext t) =
      ∫ s in (stoppingTiming v₀ t₀ aNext t)..(stoppingTiming v₀ t₁ aNext t),
        W t s * derivTauC v₀ aNext t s := by
  rw [stoppingTiming_eq_sigmaCPlay htSplit (le_trans ht₀ ht₁),
    stoppingTiming_eq_sigmaCPlay (le_trans htSplit ht₀) ht₁]
  have hLHS : ∫ tFail in t₀..t₁, W t (stoppingTiming v₀ tFail aNext t) =
      ∫ tFail in t₀..t₁, W t (sigmaCPlay v₀ aNext tFail t) :=
    intervalIntegral.integral_congr fun x hx =>
      congrArg (W t) (stoppingTiming_eq_sigmaCPlay
        (le_trans htSplit (uIcc_of_le ht₀ ▸ hx).1) (le_trans (uIcc_of_le ht₀ ▸ hx).2 ht₁))
  have hs₀₁ : sigmaCPlay v₀ aNext t₀ t ≤ sigmaCPlay v₀ aNext t₁ t := sigmaCPlay_mono ha ht₀ ht₁
  have hs_split := split_le_sigmaCPlay ha htSplit (le_trans ht₀ ht₁)
  have hRHS : ∫ s in (sigmaCPlay v₀ aNext t₀ t)..(sigmaCPlay v₀ aNext t₁ t),
      W t s * derivTauC v₀ aNext t s =
      (√(-aNext))⁻¹ * ∫ s in (sigmaCPlay v₀ aNext t₀ t)..(sigmaCPlay v₀ aNext t₁ t),
        W t s / √(2 * v₀ * t - 2 * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo hs₀₁ fun s hs => ?_
    rw [derivTauC_def]
    split_ifs with hlt <;> [ring; exact absurd (lt_of_le_of_lt hs_split hs.1) hlt]
  rw [hLHS, hRHS, integral_sigmaCPlay_eq W ha ht₀ ht₁]

private theorem continuous_stoppingTiming_tFail {v₀ aNext t : ℝ}
    (hv : 0 ≤ v₀) (ha : aNext < 0) :
    Continuous (fun tFail => stoppingTiming v₀ tFail aNext t) := by
  have heq : (fun tFail => stoppingTiming v₀ tFail aNext t) = fun tFail =>
      v₀ * min t (stoppingTime v₀ tFail aNext) +
        aNext * (max (min t (stoppingTime v₀ tFail aNext) - tFail) 0) ^ 2 / 2 :=
    funext fun _ => stoppingTiming_eq_min_max hv ha
  rw [heq]; simp only [stoppingTime_def]
  have hmin : Continuous (fun tFail => min t (tFail - v₀ / aNext)) :=
    continuous_const.min (continuous_id.sub continuous_const)
  exact (continuous_const.mul hmin).add
    ((continuous_const.mul (((hmin.sub continuous_id).max continuous_const).pow 2)).div_const 2)

/-- Unified pushforward substitution theorem on region `C`: for `0 < v₀`, `aNext < 0`,
`t₀ ≤ t₁ ≤ t`, and continuous `W t`, integrating `W t (stoppingTiming v₀ tFail aNext t)` over
`tFail ∈ [t₀, t₁]` equals the spatial pushforward integral against `derivTauC v₀ aNext t s`,
automatically splitting at `t + v₀ / aNext` between `C_■` and `C_▶` when crossed. -/
theorem integral_stoppingTiming_C_eq (W : ℝ → ℝ → ℝ) {v₀ aNext t₀ t₁ t : ℝ}
    (hv : 0 < v₀) (ha : aNext < 0) (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t)
    (hW : Continuous (W t)) :
    ∫ tFail in t₀..t₁, W t (stoppingTiming v₀ tFail aNext t) =
      ∫ s in (stoppingTiming v₀ t₀ aNext t)..(stoppingTiming v₀ t₁ aNext t),
        W t s * derivTauC v₀ aNext t s := by
  set tSplit := t + v₀ / aNext
  rcases le_total t₁ tSplit with h1 | h1
  · exact integral_stoppingTiming_C_stop_piece W hv ha ht₀ h1
  · rcases le_total tSplit t₀ with h2 | h2
    · exact integral_stoppingTiming_C_play_piece W ha h2 ht₀ ht₁
    · have hcontL : Continuous (fun tFail => W t (stoppingTiming v₀ tFail aNext t)) :=
        hW.comp (continuous_stoppingTiming_tFail hv.le ha)
      have hsplitL := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcontL.intervalIntegrable (μ := volume) t₀ tSplit)
        (hcontL.intervalIntegrable (μ := volume) tSplit t₁)).symm
      set s₀ := stoppingTiming v₀ t₀ aNext t
      set sSplit := stoppingTiming v₀ tSplit aNext t
      set s₁ := stoppingTiming v₀ t₁ aNext t
      have hs₀_eq : s₀ = sigmaCStop v₀ aNext t₀ := stoppingTiming_eq_sigmaCStop hv.le ha h2
      have hsSplit_eq : sSplit = v₀ * t + v₀ ^ 2 / (2 * aNext) := stoppingTiming_split_eq hv.le ha
      have hs₁_eq : s₁ = sigmaCPlay v₀ aNext t₁ t := stoppingTiming_eq_sigmaCPlay h1 ht₁
      have hs₀_le : s₀ ≤ sSplit := by rw [hs₀_eq, hsSplit_eq]; exact sigmaCStop_le_split hv ha h2
      have hs₁_ge : sSplit ≤ s₁ := by rw [hsSplit_eq, hs₁_eq]; exact split_le_sigmaCPlay ha h1 ht₁
      have hintR1 : IntervalIntegrable (fun s => W t s * derivTauC v₀ aNext t s) volume
          s₀ sSplit := by
        have hcontR1 : Continuous (fun s => W t s * v₀⁻¹) := hW.mul continuous_const
        refine intervalIntegrable_congr_Ioo hs₀_le (fun s hs => ?_)
          (hcontR1.intervalIntegrable (μ := volume) s₀ sSplit)
        rw [derivTauC_def]; split_ifs with hlt
        · exact absurd hlt (by rw [← hsSplit_eq]; linarith [hs.2])
        · rfl
      have hintR2 : IntervalIntegrable (fun s => W t s * derivTauC v₀ aNext t s) volume
          sSplit s₁ := by
        have hp := (intervalIntegrable_sigmaCPlay_pushforward W v₀ ha h1 ht₁ hW).const_mul
          (√(-aNext))⁻¹
        have hsSplit_play : sSplit = sigmaCPlay v₀ aNext tSplit t := by
          rw [hsSplit_eq, sigmaCPlay_split_eq ha]
        rw [← hsSplit_play, ← hs₁_eq] at hp
        refine intervalIntegrable_congr_Ioo hs₁_ge (fun s hs => ?_) hp
        rw [derivTauC_def]; split_ifs with hlt <;> [ring; exact absurd (hsSplit_eq ▸ hs.1) hlt]
      have hsplitR :=
        (intervalIntegral.integral_add_adjacent_intervals (μ := volume) hintR1 hintR2).symm
      rw [hsplitL, hsplitR, integral_stoppingTiming_C_stop_piece W hv ha h2 le_rfl,
        integral_stoppingTiming_C_play_piece W ha le_rfl h1 ht₁]

/-- Explicit two-branch pushforward identity when `[t₀, t₁]` crosses `t + v₀ / aNext`
(`t₀ ≤ t + v₀ / aNext ≤ t₁ ≤ t`). -/
theorem integral_stoppingTiming_C_split_eq (W : ℝ → ℝ → ℝ) {v₀ aNext t₀ t₁ t : ℝ}
    (hv : 0 < v₀) (ha : aNext < 0) (ht₀ : t₀ ≤ t + v₀ / aNext)
    (ht₁ : t + v₀ / aNext ≤ t₁) (ht : t₁ ≤ t) (hW : Continuous (W t)) :
    ∫ tFail in t₀..t₁, W t (stoppingTiming v₀ tFail aNext t) =
      (v₀⁻¹ * ∫ s in (sigmaCStop v₀ aNext t₀)..(v₀ * t + v₀ ^ 2 / (2 * aNext)), W t s) +
      ((√(-aNext))⁻¹ * ∫ s in (v₀ * t + v₀ ^ 2 / (2 * aNext))..(sigmaCPlay v₀ aNext t₁ t),
        W t s / √(2 * v₀ * t - 2 * s)) := by
  set tSplit := t + v₀ / aNext
  have hcont : Continuous (fun tFail => W t (stoppingTiming v₀ tFail aNext t)) :=
    hW.comp (continuous_stoppingTiming_tFail hv.le ha)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (μ := volume) t₀ tSplit)
    (hcont.intervalIntegrable (μ := volume) tSplit t₁)).symm
  have h1 : ∫ tFail in t₀..tSplit, W t (stoppingTiming v₀ tFail aNext t) =
      v₀⁻¹ * ∫ s in (sigmaCStop v₀ aNext t₀)..(v₀ * t + v₀ ^ 2 / (2 * aNext)), W t s := by
    rw [intervalIntegral.integral_congr fun x hx => congrArg (W t)
        (stoppingTiming_eq_sigmaCStop hv.le ha (uIcc_of_le ht₀ ▸ hx).2),
      integral_sigmaCStop_eq W hv ht₀, ← stoppingTiming_eq_sigmaCStop hv.le ha le_rfl,
      stoppingTiming_split_eq hv.le ha]
  have h2 : ∫ tFail in tSplit..t₁, W t (stoppingTiming v₀ tFail aNext t) =
      (√(-aNext))⁻¹ * ∫ s in (v₀ * t + v₀ ^ 2 / (2 * aNext))..(sigmaCPlay v₀ aNext t₁ t),
        W t s / √(2 * v₀ * t - 2 * s) := by
    rw [intervalIntegral.integral_congr fun x hx => congrArg (W t)
        (stoppingTiming_eq_sigmaCPlay (uIcc_of_le ht₁ ▸ hx).1
          (le_trans (uIcc_of_le ht₁ ▸ hx).2 ht)),
      integral_sigmaCPlay_eq W ha ht₁ ht, sigmaCPlay_split_eq ha]
  rw [hsplit, h1, h2]

/-- Pushforward change-of-variables identity on `B_▶` (for `approxSigmaBPlay`): whenever
`signBranch ^ 2 = 1`, `t₀ ≤ t₁`, and
`0 < signBranch * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t)` on `(t₀, t₁)`,
integrating `W t (approxSigmaBPlay v₀ aPrev κ tFail t)` over `[t₀, t₁]` equals the spatial
integral against `signBranch / √(β_▶ ^ 2 - 4 α_▶ γ_▶ + 4 α_▶ s)`. -/
theorem integral_approxSigmaBPlay_eq (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ signBranch t₀ t₁ t : ℝ} (hσ : signBranch ^ 2 = 1) (ht₀ : t₀ ≤ t₁)
    (hderiv : ∀ tFail ∈ Ioo t₀ t₁,
      0 < signBranch * (2 * alphaBPlay aPrev κ t * tFail + betaBPlay aPrev κ t)) :
    ∫ tFail in t₀..t₁, W t (approxSigmaBPlay v₀ aPrev κ tFail t) =
      ∫ s in (approxSigmaBPlay v₀ aPrev κ t₀ t)..(approxSigmaBPlay v₀ aPrev κ t₁ t),
        W t s * (signBranch /
          √(betaBPlay aPrev κ t ^ 2 - 4 * alphaBPlay aPrev κ t * gammaBPlay v₀ aPrev t +
            4 * alphaBPlay aPrev κ t * s)) := by
  set α := alphaBPlay aPrev κ t; set β := betaBPlay aPrev κ t; set γ := gammaBPlay v₀ aPrev t
  let f : ℝ → ℝ := fun tFail => approxSigmaBPlay v₀ aPrev κ tFail t
  let f' : ℝ → ℝ := fun tFail => 2 * α * tFail + β
  let g : ℝ → ℝ := fun s => W t s * (signBranch / √(β ^ 2 - 4 * α * γ + 4 * α * s))
  have hf_cont : Continuous f := by
    simp only [f, approxSigmaBPlay_def]
    exact ((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const
  have hf_deriv : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt f (f' x) x :=
    fun x _ => hasDerivAt_approxSigmaBPlay v₀ aPrev κ x t
  have hcongr : ∫ tFail in t₀..t₁, W t (f tFail) =
      ∫ tFail in t₀..t₁, f' tFail * g (f tFail) := by
    refine intervalIntegral_congr_Ioo ht₀ fun x hx => ?_
    have hpos := hderiv x hx
    have hD : β ^ 2 - 4 * α * γ + 4 * α * f x = (f' x) ^ 2 := by
      dsimp [f, f', α, β, γ]; rw [approxSigmaBPlay_def]; ring
    dsimp only [g]; rw [hD, Real.sqrt_sq_eq_abs]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · simp only [one_mul] at hpos
      rw [abs_of_pos hpos]; have hne : f' x ≠ 0 := hpos.ne'; dsimp only [f'] at hne ⊢; field_simp
    · have hneg : f' x < 0 := by dsimp [f', α, β]; linarith
      rw [abs_of_neg hneg]; have hne : f' x ≠ 0 := hneg.ne; dsimp only [f'] at hne ⊢; field_simp
  rw [hcongr]; rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simpa only [smul_eq_mul, Function.comp_def] using
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
        hf_cont.continuousOn hf_deriv fun x hx => by
          rw [min_eq_left ht₀, max_eq_right ht₀] at hx; simpa [f', α, β] using (hderiv x hx).le
  · simpa only [smul_eq_mul, Function.comp_def] using
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := g)
        hf_cont.continuousOn hf_deriv fun x hx => by
          rw [min_eq_left ht₀, max_eq_right ht₀] at hx
          have h := hderiv x hx; dsimp [f', α, β]; linarith

private theorem sigmaBStop_pushforward_integrand_eq (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κ signBranch x t : ℝ} (hv : 0 < v₀) (hσ : signBranch ^ 2 = 1)
    (hA : aPrev + κ * x < 0) (hneg : signBranch * (2 * (aPrev + κ * x) ^ 2 + κ * v₀) < 0) :
    W t (sigmaBStop v₀ aPrev κ x) =
      (v₀ + κ * v₀ ^ 2 / (2 * (aPrev + κ * x) ^ 2)) *
        (W t (sigmaBStop v₀ aPrev κ x) *
          (1 / (2 * v₀) + signBranch * (betaBStop v₀ aPrev κ (sigmaBStop v₀ aPrev κ x) +
            4 * κ * sigmaBStop v₀ aPrev κ x) /
            (2 * v₀ * √(betaBStop v₀ aPrev κ (sigmaBStop v₀ aPrev κ x) ^ 2 -
              4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev (sigmaBStop v₀ aPrev κ x))))) := by
  set A := aPrev + κ * x; set s := sigmaBStop v₀ aPrev κ x; have hAne : A ≠ 0 := hA.ne
  have hs_eq : s = v₀ * x - v₀ ^ 2 / (2 * A) := by dsimp [s, A]; rw [sigmaBStop_def]; ring
  have heqA : aPrev = A - κ * x := by dsimp [A]; ring
  have hD : betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s =
      (v₀ * (2 * A ^ 2 + κ * v₀) / A) ^ 2 := by
    rw [alphaBStop_def, betaBStop_def, gammaBStop_def, hs_eq, heqA]; field_simp; ring
  have hnum : betaBStop v₀ aPrev κ s + 4 * κ * s = v₀ * (2 * A ^ 2 - κ * v₀) / A := by
    rw [betaBStop_def, hs_eq, heqA]; field_simp; ring
  have hXpos : 0 < signBranch * (v₀ * (2 * A ^ 2 + κ * v₀) / A) := by
    rw [show signBranch * (v₀ * (2 * A ^ 2 + κ * v₀) / A) =
      (v₀ * (signBranch * (2 * A ^ 2 + κ * v₀))) / A by ring]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hv hneg) hA
  have habsX : |v₀ * (2 * A ^ 2 + κ * v₀) / A| =
      signBranch * (v₀ * (2 * A ^ 2 + κ * v₀) / A) := by
    have hm := signBranch_mul_abs' hσ hXpos.le
    calc |v₀ * (2 * A ^ 2 + κ * v₀) / A|
        = 1 * |v₀ * (2 * A ^ 2 + κ * v₀) / A| := (one_mul _).symm
      _ = signBranch * (signBranch * |v₀ * (2 * A ^ 2 + κ * v₀) / A|) := by
          rw [← mul_assoc, ← sq, hσ]
      _ = signBranch * (v₀ * (2 * A ^ 2 + κ * v₀) / A) := by rw [hm]
  have h2A : 2 * A ^ 2 + κ * v₀ ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, mul_zero] at hXpos; exact lt_irrefl 0 hXpos
  have h2A' : 2 * A ^ 2 + v₀ * κ ≠ 0 := by rw [mul_comm v₀ κ]; exact h2A
  have hv0 : v₀ ≠ 0 := hv.ne'
  have hσ0 : signBranch ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hσ; norm_num at hσ
  rw [hD, Real.sqrt_sq_eq_abs, habsX, hnum]
  change W t s = (v₀ + κ * v₀ ^ 2 / (2 * A ^ 2)) * (W t s * _); field_simp; ring

/-- Pushforward change-of-variables identity on `B_■`: whenever `0 < v₀`, `signBranch ^ 2 = 1`,
`t₀ ≤ t₁`, `aPrev + κ * tFail < 0` on `[t₀, t₁]`, and
`signBranch * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) < 0` on `(t₀, t₁)`, integrating
`W t (sigmaBStop v₀ aPrev κ tFail)` over `[t₀, t₁]` equals the spatial integral against
`∂τ^B_■ / ∂s`. -/
theorem integral_sigmaBStop_eq (W : ℝ → ℝ → ℝ) {v₀ aPrev κ signBranch t₀ t₁ t : ℝ}
    (hv : 0 < v₀) (hσ : signBranch ^ 2 = 1) (ht₀ : t₀ ≤ t₁)
    (hA : ∀ tFail ∈ Icc t₀ t₁, aPrev + κ * tFail < 0)
    (hderiv : ∀ tFail ∈ Ioo t₀ t₁, signBranch * (2 * (aPrev + κ * tFail) ^ 2 + κ * v₀) < 0) :
    ∫ tFail in t₀..t₁, W t (sigmaBStop v₀ aPrev κ tFail) =
      ∫ s in (sigmaBStop v₀ aPrev κ t₀)..(sigmaBStop v₀ aPrev κ t₁),
        W t s * (1 / (2 * v₀) + signBranch * (betaBStop v₀ aPrev κ s + 4 * κ * s) /
          (2 * v₀ * √(betaBStop v₀ aPrev κ s ^ 2 -
            4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s))) := by
  let f : ℝ → ℝ := fun tFail => sigmaBStop v₀ aPrev κ tFail
  let f' : ℝ → ℝ := fun tFail => v₀ + κ * v₀ ^ 2 / (2 * (aPrev + κ * tFail) ^ 2)
  let g : ℝ → ℝ := fun s => W t s * (1 / (2 * v₀) + signBranch *
    (betaBStop v₀ aPrev κ s + 4 * κ * s) /
    (2 * v₀ * √(betaBStop v₀ aPrev κ s ^ 2 - 4 * alphaBStop v₀ κ * gammaBStop v₀ aPrev s)))
  have hf_cont : ContinuousOn f [[t₀, t₁]] := by
    rw [uIcc_of_le ht₀]; refine (continuous_id.const_mul v₀).continuousOn.sub
      (continuousOn_const.div ((continuous_id.const_mul (2 * κ)).const_add (2 * aPrev)).continuousOn
        fun x hx => ?_)
    rw [show 2 * aPrev + 2 * κ * x = 2 * (aPrev + κ * x) by ring]
    exact mul_ne_zero two_ne_zero (hA x hx).ne
  have hf_deriv : ∀ x ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt f (f' x) x := fun x hx => by
    rw [min_eq_left ht₀, max_eq_right ht₀] at hx
    exact hasDerivAt_sigmaBStop (hA x (Ioo_subset_Icc_self hx)).ne
  have hcongr := intervalIntegral_congr_Ioo ht₀ fun x hx =>
    sigmaBStop_pushforward_integrand_eq W (t := t) hv hσ
      (hA x (Ioo_subset_Icc_self hx)) (hderiv x hx)
  have hf'_eq : ∀ x, aPrev + κ * x ≠ 0 →
      f' x = v₀ * (2 * (aPrev + κ * x) ^ 2 + κ * v₀) / (2 * (aPrev + κ * x) ^ 2) :=
    fun x h0 => by dsimp [f']; field_simp
  rw [hcongr]; rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simpa only [smul_eq_mul, Function.comp_def] using
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := g)
        hf_cont hf_deriv fun x hx => by
          rw [min_eq_left ht₀, max_eq_right ht₀] at hx
          have hAx := hA x (Ioo_subset_Icc_self hx); rw [hf'_eq x hAx.ne]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hv.le (by simpa using (hderiv x hx).le))
            (mul_pos two_pos (sq_pos_of_neg hAx)).le
  · simpa only [smul_eq_mul, Function.comp_def] using
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
        hf_cont hf_deriv fun x hx => by
          rw [min_eq_left ht₀, max_eq_right ht₀] at hx
          have hAx := hA x (Ioo_subset_Icc_self hx); rw [hf'_eq x hAx.ne]
          exact div_nonneg (mul_nonneg hv.le (by linarith [hderiv x hx]))
            (mul_pos two_pos (sq_pos_of_neg hAx)).le

/-! ### Exact Bridges to `FubiniDecomposition` and Cubic Taylor Error Bound on `B` -/

/-- Exact expected risk contribution `⟨P⟩^C` over `C₁ ∪ C₂` in failure-time coordinates. -/
noncomputable def expectedPenaltyC (W : ℝ → ℝ → ℝ) (v₀ aNext tValve tPlan tHzn : ℝ) : ℝ :=
  (∫ t in tValve..tPlan, ∫ tFail in tValve..t, W t (stoppingTiming v₀ tFail aNext t)) +
  (∫ t in tPlan..tHzn, ∫ tFail in tValve..tPlan, W t (stoppingTiming v₀ tFail aNext t))

/-- Definitional unfolding of `expectedPenaltyC`. -/
theorem expectedPenaltyC_def (W : ℝ → ℝ → ℝ) (v₀ aNext tValve tPlan tHzn : ℝ) :
    expectedPenaltyC W v₀ aNext tValve tPlan tHzn =
      (∫ t in tValve..tPlan, ∫ tFail in tValve..t, W t (stoppingTiming v₀ tFail aNext t)) +
      (∫ t in tPlan..tHzn, ∫ tFail in tValve..tPlan, W t (stoppingTiming v₀ tFail aNext t)) := rfl

/-- Exact bridge equating `expectedPenaltyC` evaluated at `valveTransitionTime tNow κ aPrev aNext`
with `penaltyC` from `FubiniDecomposition`. -/
theorem expectedPenaltyC_eq_penaltyC (W : ℝ → ℝ → ℝ)
    {v₀ aNext tNow κ aPrev tPlan tHzn : ℝ}
    (_ht1 : valveTransitionTime tNow κ aPrev aNext ≤ tPlan) (_ht2 : tPlan ≤ tHzn) :
    expectedPenaltyC W v₀ aNext (valveTransitionTime tNow κ aPrev aNext) tPlan tHzn =
      penaltyC W tNow tPlan tHzn κ v₀ aPrev aNext := rfl

private theorem valveTransitionTime_zero_abs_eq {κSigned aPrev aNext : ℝ}
    (htValve : 0 ≤ (aNext - aPrev) / κSigned) :
    valveTransitionTime 0 |κSigned| aPrev aNext = (aNext - aPrev) / κSigned := by
  rw [valveTransitionTime_def, zero_add, ← abs_div, abs_of_nonneg htValve]

/-- Linear-acceleration bridge on region `B`: when `κSigned ≠ 0` and
`tValve = (aNext - aPrev) / κSigned ≥ 0`, `penaltyB W 0 tHzn |κSigned| v₀ aPrev aNext` equals
the `B₁ + B₂` double integral of `W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)`. -/
theorem penaltyB_eq_integral_linear (W : ℝ → ℝ → ℝ)
    {v₀ aPrev aNext κSigned tHzn : ℝ}
    (hκ : κSigned ≠ 0) (htValve : 0 ≤ (aNext - aPrev) / κSigned) :
    penaltyB W 0 tHzn |κSigned| v₀ aPrev aNext =
      (∫ t in (0 : ℝ)..((aNext - aPrev) / κSigned),
        ∫ tFail in (0 : ℝ)..t,
          W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) +
      (∫ t in ((aNext - aPrev) / κSigned)..tHzn,
        ∫ tFail in (0 : ℝ)..((aNext - aPrev) / κSigned),
          W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) := by
  have hvEq := valveTransitionTime_zero_abs_eq htValve
  rw [penaltyB_def, penaltyB₁_def, penaltyB₂_def, hvEq]
  congr 1
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le htValve] at ht
    refine intervalIntegral.integral_congr fun tFail htFail => ?_
    rw [uIcc_of_le ht.1] at htFail
    rw [familyTiming_def, effectiveAccel_eq_linear hκ htFail.1 (le_trans htFail.2 ht.2)]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    refine intervalIntegral.integral_congr fun tFail htFail => ?_
    rw [uIcc_of_le htValve] at htFail
    rw [familyTiming_def, effectiveAccel_eq_linear hκ htFail.1 htFail.2]

/-- Quadratic-approximation trajectory on `B`: uses `approxSigmaBPlay` prior to the stopping
instant `stoppingTime v₀ tFail (aPrev + κSigned * tFail)` and `sigmaBStop` once at rest. -/
noncomputable def sigmaBQuadApprox (v₀ aPrev κSigned tFail t : ℝ) : ℝ :=
  if t < stoppingTime v₀ tFail (aPrev + κSigned * tFail) then
    approxSigmaBPlay v₀ aPrev κSigned tFail t
  else
    sigmaBStop v₀ aPrev κSigned tFail

/-- Definitional unfolding of `sigmaBQuadApprox`. -/
theorem sigmaBQuadApprox_def (v₀ aPrev κSigned tFail t : ℝ) :
    sigmaBQuadApprox v₀ aPrev κSigned tFail t =
      if t < stoppingTime v₀ tFail (aPrev + κSigned * tFail) then
        approxSigmaBPlay v₀ aPrev κSigned tFail t
      else
        sigmaBStop v₀ aPrev κSigned tFail := rfl

/-- Expected risk contribution over `B = B₁ ∪ B₂` using `sigmaBQuadApprox`. -/
noncomputable def expectedPenaltyBQuadApprox
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κSigned tValve tHzn : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tValve,
    ∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) +
  (∫ t in tValve..tHzn,
    ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))

/-- Definitional unfolding of `expectedPenaltyBQuadApprox`. -/
theorem expectedPenaltyBQuadApprox_def
    (W : ℝ → ℝ → ℝ) (v₀ aPrev κSigned tValve tHzn : ℝ) :
    expectedPenaltyBQuadApprox W v₀ aPrev κSigned tValve tHzn =
      (∫ t in (0 : ℝ)..tValve,
        ∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) +
      (∫ t in tValve..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) := rfl

private theorem linear_accel_neg_of_Icc {aPrev aNext κSigned tValve tFail : ℝ}
    (hκ : κSigned ≠ 0) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (htValveEq : tValve = (aNext - aPrev) / κSigned) (htFail : tFail ∈ Icc 0 tValve) :
    aPrev + κSigned * tFail < 0 := by
  have heq := effectiveAccel_eq_linear hκ htFail.1 (htValveEq ▸ htFail.2)
  rw [← heq]
  exact lt_of_le_of_lt (effectiveAccel_mem_Icc 0 |κSigned| aPrev aNext tFail).2
    (max_lt haPrev haNext)

private theorem abs_stoppingTiming_sub_sigmaBQuadApprox_le
    {v₀ aPrev κSigned tFail tValve t : ℝ}
    (hv : 0 ≤ v₀) (ha : aPrev + κSigned * tFail < 0)
    (ht0 : 0 ≤ tFail) (ht1 : tFail ≤ tValve) (htt : tFail ≤ t) :
    |stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t -
      sigmaBQuadApprox v₀ aPrev κSigned tFail t| ≤ |κSigned| * tValve ^ 3 / 2 := by
  rw [sigmaBQuadApprox_def]
  split_ifs with hlt
  · rw [stoppingTiming_of_between htt hlt.le, ← sigmaBPlay_def]
    exact abs_sigmaBPlay_sub_approxSigmaBPlay_le ht0 ht1
  · rw [stoppingTiming_of_stoppingTime_le hv ha (not_lt.mp hlt), stoppingDist_def,
      sigmaBStop_def, show 2 * aPrev + 2 * κSigned * tFail = 2 * (aPrev + κSigned * tFail) by ring,
      sub_self, abs_zero]
    have htv0 : 0 ≤ tValve := le_trans ht0 ht1
    positivity

private theorem intervalIntegrable_sigmaBQuadApprox_tFail (W : ℝ → ℝ → ℝ)
    {v₀ aPrev aNext κSigned tValve t : ℝ}
    (hκ : κSigned ≠ 0) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (htValveEq : tValve = (aNext - aPrev) / κSigned)
    (hW : Continuous (Function.uncurry W)) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ tValve) :
    IntervalIntegrable (fun tFail => W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))
      volume 0 b := by
  have hWt : Continuous (W t) := hW.comp (continuous_const.prodMk continuous_id)
  let gPlay : ℝ → ℝ := fun tFail => approxSigmaBPlay v₀ aPrev κSigned tFail t
  let gStop : ℝ → ℝ := fun tFail => sigmaBStop v₀ aPrev κSigned tFail
  let tStop : ℝ → ℝ := fun tFail => stoppingTime v₀ tFail (aPrev + κSigned * tFail)
  have hPlay_cont : Continuous gPlay := by
    simp only [gPlay, approxSigmaBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
    fun_prop
  have hsub : Icc 0 b ⊆ Icc 0 tValve := Icc_subset_Icc_right hb1
  have hden_ne : ∀ x ∈ Icc 0 b, 2 * aPrev + 2 * κSigned * x ≠ 0 := fun x hx => by
    have hneg := linear_accel_neg_of_Icc hκ haPrev haNext htValveEq (hsub hx)
    rw [show 2 * aPrev + 2 * κSigned * x = 2 * (aPrev + κSigned * x) by ring]
    exact mul_ne_zero two_ne_zero hneg.ne
  have hStop_contOn : ContinuousOn gStop (Icc 0 b) :=
    (continuous_id.const_mul v₀).continuousOn.sub
      (continuousOn_const.div
        ((continuous_id.const_mul (2 * κSigned)).const_add (2 * aPrev)).continuousOn hden_ne)
  have htStop_contOn : ContinuousOn tStop (Icc 0 b) :=
    continuous_id.continuousOn.sub
      (continuousOn_const.div
        ((continuous_id.const_mul κSigned).const_add aPrev).continuousOn
        fun x hx => (linear_accel_neg_of_Icc hκ haPrev haNext htValveEq (hsub hx)).ne)
  have hK : IsCompact (Icc (0 : ℝ) b) := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hWt.comp hPlay_cont).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    (hWt.continuousOn.comp hStop_contOn (mapsTo_univ _ _))
  let S : Set ℝ := {x : ℝ | x ∈ Icc 0 b ∧ t < tStop x}
  have hS_meas : MeasurableSet S := by
    have hopen : IsOpen {x : Icc (0 : ℝ) b | t < tStop x.1} :=
      isOpen_lt continuous_const htStop_contOn.domRestrict
    have hEq : S = Subtype.val '' {x : Icc (0 : ℝ) b | t < tStop x.1} := by
      ext x; constructor
      · rintro ⟨hx, hlt⟩; exact ⟨⟨x, hx⟩, hlt, rfl⟩
      · rintro ⟨⟨y, hy⟩, hlt, rfl⟩; exact ⟨hy, hlt⟩
    rw [hEq]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
      hopen.measurableSet
  have hmeas : AEStronglyMeasurable
      (fun x => W t (sigmaBQuadApprox v₀ aPrev κSigned x t)) (volume.restrict (Icc 0 b)) := by
    have hEqOn : ∀ x ∈ Icc (0 : ℝ) b,
        S.piecewise (fun x => W t (gPlay x)) (fun x => W t (gStop x)) x =
          W t (sigmaBQuadApprox v₀ aPrev κSigned x t) := by
      intro x hx
      simp only [sigmaBQuadApprox_def, Set.piecewise, S, tStop, gPlay, gStop, mem_ofPred_eq]
      by_cases hlt : t < stoppingTime v₀ x (aPrev + κSigned * x)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
          ite_eq_left_iff.mpr (fun h => absurd ⟨hx, hlt⟩ h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt),
          ite_eq_right_iff.mpr (fun h => absurd h.2 hlt)]
    refine AEStronglyMeasurable.congr ?_
      (ae_restrict_of_forall_mem measurableSet_Icc hEqOn)
    exact AEStronglyMeasurable.piecewise hS_meas.nullMeasurableSet
      (hWt.comp hPlay_cont).aestronglyMeasurable
      (((hWt.continuousOn.comp hStop_contOn (mapsTo_univ _ _)).aestronglyMeasurable
        measurableSet_Icc).restrict)
  have hbdd : ∀ᵐ x ∂volume.restrict (Icc 0 b),
      ‖W t (sigmaBQuadApprox v₀ aPrev κSigned x t)‖ ≤ max M₁ M₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [sigmaBQuadApprox_def]
    split_ifs
    · exact le_trans (hM₁ x hx) (le_max_left _ _)
    · exact le_trans (hM₂ x hx) (le_max_right _ _)
  have hintOn : IntegrableOn (fun x => W t (sigmaBQuadApprox v₀ aPrev κSigned x t)) (Icc 0 b) :=
    IntegrableOn.of_bound measure_Icc_lt_top hmeas (max M₁ M₂) hbdd
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb0).mpr hintOn

private theorem continuous_integral_diag_aux (F : ℝ → ℝ → ℝ) (a : ℝ)
    (hF : Continuous (Function.uncurry F)) : Continuous (fun t => ∫ τ in a..t, F t τ) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro δ hδ
  let K := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (min a (t₀ - 1)) (max a (t₀ + 1))
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := K) hF.continuousOn
  have hM₀0 : 0 ≤ M₀ := le_trans (norm_nonneg _)
    (hM₀ (t₀, a) ⟨⟨by linarith, by linarith⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩)
  have hbase : ContinuousAt (fun x => ∫ τ in a..t₀, F x τ) t₀ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF a t₀).continuousAt
  rw [Metric.continuousAt_iff] at hbase
  obtain ⟨η₁, hη₁, hball₁⟩ := hbase (δ / 2) (half_pos hδ)
  let η₂ := min 1 (δ / (2 * (M₀ + 1)))
  refine ⟨min η₁ η₂, lt_min hη₁ (lt_min zero_lt_one (div_pos hδ (by positivity))), fun {t} ht => ?_⟩
  have ht1 : dist t t₀ < η₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t - t₀| < η₂ := by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
  have ht_le1 : |t - t₀| ≤ 1 := (lt_of_lt_of_le ht2 (min_le_left _ _)).le
  have hF_t : Continuous (F t) := hF.comp (continuous_const.prodMk continuous_id)
  have hsplit : (∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t τ) = ∫ τ in t₀..t, F t τ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_t.intervalIntegrable (μ := volume) a t₀) (hF_t.intervalIntegrable (μ := volume) t₀ t)
    linarith
  have htail : |∫ τ in t₀..t, F t τ| ≤ M₀ * |t - t₀| := by
    have hle : ∀ τ ∈ uIoc t₀ t, ‖F t τ‖ ≤ M₀ := fun τ hτ => by
      have hτ' := uIoc_subset_uIcc hτ; rw [abs_le] at ht_le1
      have ht_mem : t ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
      rcases le_total t₀ t with hle' | hle'
      · rw [uIcc_of_le hle'] at hτ'
        exact hM₀ (t, τ) ⟨ht_mem, ⟨le_trans (min_le_right _ _) (by linarith [hτ'.1]),
          le_trans hτ'.2 (le_trans ht_mem.2 (le_max_right _ _))⟩⟩
      · rw [uIcc_comm, uIcc_of_le hle'] at hτ'
        exact hM₀ (t, τ) ⟨ht_mem, ⟨le_trans (min_le_right _ _) (le_trans ht_mem.1 hτ'.1),
          le_trans hτ'.2 (le_trans (by linarith) (le_max_right _ _))⟩⟩
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hne : M₀ + 1 ≠ 0 := by positivity
  have htail' : |∫ τ in t₀..t, F t τ| < δ / 2 := calc
    |∫ τ in t₀..t, F t τ| ≤ M₀ * |t - t₀| := htail
    _ ≤ (M₀ + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M₀ + 1) * (δ / (2 * (M₀ + 1))) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le ht2 (min_le_right _ _)) (by positivity)
    _ = δ / 2 := by field_simp
  have h1 := hball₁ ht1; rw [Real.dist_eq] at h1 ⊢
  calc |(∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t₀ τ)|
      = |((∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t τ)) +
          ((∫ τ in a..t₀, F t τ) - (∫ τ in a..t₀, F t₀ τ))| := by ring_nf
    _ ≤ |(∫ τ in a..t, F t τ) - (∫ τ in a..t₀, F t τ)| +
          |(∫ τ in a..t₀, F t τ) - (∫ τ in a..t₀, F t₀ τ)| := abs_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hsplit ▸ htail') h1
    _ = δ := add_halves δ

private theorem integrableOn_sigmaBQuadApprox_prod (W : ℝ → ℝ → ℝ) (v₀ : ℝ)
    {aPrev κSigned tValve tHzn : ℝ}
    (hA : ∀ x ∈ Icc 0 tValve, aPrev + κSigned * x < 0)
    (hW : Continuous (Function.uncurry W)) :
    IntegrableOn
      (Function.uncurry fun t tFail => W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))
      (Icc 0 tHzn ×ˢ Icc 0 tValve) := by
  let K : Set (ℝ × ℝ) := Icc 0 tHzn ×ˢ Icc 0 tValve
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let FPlay : ℝ × ℝ → ℝ := fun p => W p.1 (approxSigmaBPlay v₀ aPrev κSigned p.2 p.1)
  let FStop : ℝ × ℝ → ℝ := fun p => W p.1 (sigmaBStop v₀ aPrev κSigned p.2)
  have hPlay_cont : Continuous FPlay := by
    have h1 : Continuous (fun p : ℝ × ℝ => approxSigmaBPlay v₀ aPrev κSigned p.2 p.1) := by
      simp only [approxSigmaBPlay_def, alphaBPlay_def, betaBPlay_def, gammaBPlay_def]
      fun_prop
    exact hW.comp (continuous_fst.prodMk h1)
  have hden_ne : ∀ p ∈ K, 2 * aPrev + 2 * κSigned * p.2 ≠ 0 := fun p hp => by
    rw [show 2 * aPrev + 2 * κSigned * p.2 = 2 * (aPrev + κSigned * p.2) by ring]
    exact mul_ne_zero two_ne_zero (hA p.2 hp.2).ne
  have hStop_contOn : ContinuousOn FStop K := by
    have h2 : ContinuousOn (fun p : ℝ × ℝ => sigmaBStop v₀ aPrev κSigned p.2) K :=
      (continuous_snd.const_mul v₀).continuousOn.sub
        (continuousOn_const.div
          ((continuous_snd.const_mul (2 * κSigned)).const_add (2 * aPrev)).continuousOn hden_ne)
    exact hW.continuousOn.comp (continuous_fst.continuousOn.prodMk h2) (mapsTo_univ _ _)
  have htStop_contOn : ContinuousOn
      (fun p : ℝ × ℝ => stoppingTime v₀ p.2 (aPrev + κSigned * p.2)) K :=
    continuous_snd.continuousOn.sub
      (continuousOn_const.div
        ((continuous_snd.const_mul κSigned).const_add aPrev).continuousOn
        fun p hp => (hA p.2 hp.2).ne)
  obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn hPlay_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn hStop_contOn
  let U : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ K ∧ p.1 < stoppingTime v₀ p.2 (aPrev + κSigned * p.2)}
  have hU_meas : MeasurableSet U := by
    have hopen : IsOpen {q : K | q.1.1 < stoppingTime v₀ q.1.2 (aPrev + κSigned * q.1.2)} :=
      isOpen_lt (continuous_fst.comp continuous_subtype_val) htStop_contOn.domRestrict
    have hEq : U = Subtype.val ''
        {q : K | q.1.1 < stoppingTime v₀ q.1.2 (aPrev + κSigned * q.1.2)} := by
      ext p; constructor
      · rintro ⟨hp, hlt⟩; exact ⟨⟨p, hp⟩, hlt, rfl⟩
      · rintro ⟨⟨q, hq⟩, hlt, rfl⟩; exact ⟨hq, hlt⟩
    rw [hEq]
    exact (MeasurableEmbedding.subtype_coe hKm).measurableSet_image.mpr hopen.measurableSet
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t tFail => W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))
      (volume.restrict K) := by
    have hEqOn : ∀ p ∈ K, U.piecewise FPlay FStop p =
        W p.1 (sigmaBQuadApprox v₀ aPrev κSigned p.2 p.1) := fun p hp => by
      simp only [sigmaBQuadApprox_def, Set.piecewise, U, FPlay, FStop, mem_ofPred_eq]
      by_cases hlt : p.1 < stoppingTime v₀ p.2 (aPrev + κSigned * p.2)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
          ite_eq_left_iff.mpr (fun h => absurd ⟨hp, hlt⟩ h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt),
          ite_eq_right_iff.mpr (fun h => absurd h.2 hlt)]
    refine AEStronglyMeasurable.congr ?_ (ae_restrict_of_forall_mem hKm hEqOn)
    exact AEStronglyMeasurable.piecewise hU_meas.nullMeasurableSet
      hPlay_cont.aestronglyMeasurable
      ((hStop_contOn.aestronglyMeasurable hKm).restrict)
  have hbdd : ∀ᵐ p ∂volume.restrict K,
      ‖W p.1 (sigmaBQuadApprox v₀ aPrev κSigned p.2 p.1)‖ ≤ max M₁ M₂ := by
    filter_upwards [ae_restrict_mem hKm] with p hp
    rw [sigmaBQuadApprox_def]
    split_ifs
    · exact le_trans (hM₁ p hp) (le_max_left _ _)
    · exact le_trans (hM₂ p hp) (le_max_right _ _)
  have hKlt : volume K < ⊤ := by
    dsimp only [K]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  exact IntegrableOn.of_bound hKlt hmeas (max M₁ M₂) hbdd

/-- Slice integrability of `t ↦ ∫ tFail in 0..t, W t (sigmaBQuadApprox ...)` on
`[a, b] ⊆ [0, tValve]`. -/
theorem intervalIntegrable_sigmaBQuadApprox_upper (W : ℝ → ℝ → ℝ) (v₀ : ℝ)
    {aPrev κSigned tValve a b : ℝ}
    (hA : ∀ x ∈ Icc 0 tValve, aPrev + κSigned * x < 0)
    (hW : Continuous (Function.uncurry W))
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbv : b ≤ tValve) :
    IntervalIntegrable
      (fun t => ∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))
      volume a b := by
  have hΦ := integrableOn_sigmaBQuadApprox_prod W v₀ (tHzn := tValve) hA hW
  let S : Set (ℝ × ℝ) := (Ioc a b ×ˢ Ioc 0 b) ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hSK : S ⊆ Icc 0 tValve ×ˢ Icc 0 tValve :=
    inter_subset_left.trans (prod_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha0 hbv))
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hbv)))
  have hLeft : Integrable (fun t => ∫ tFail, S.indicator
      (Function.uncurry fun t τ => W t (sigmaBQuadApprox v₀ aPrev κSigned τ t)) (t, tFail)) :=
    ((hΦ.mono_set hSK).integrable_indicator hSm).integral_prod_left
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hLeft.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioc)
  rw [intervalIntegral.integral_of_le (le_trans ha0 ht.1.le),
    ← integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun tFail => ?_)
  by_cases htf : tFail ∈ Ioc 0 t
  · have htf' : tFail ∈ Ioc 0 b := ⟨htf.1, le_trans htf.2 ht.2⟩
    simp [S, Set.indicator, ht, htf, htf', htf.2]
  · have hnot : ¬ ((t, tFail) ∈ S) := fun ⟨⟨_, h1⟩, h2⟩ => htf ⟨h1.1, h2⟩
    simp [S, Set.indicator, htf, hnot]

/-- Slice integrability of `t ↦ ∫ tFail in 0..tValve, W t (sigmaBQuadApprox ...)` on `[a, b]`
with `0 ≤ a ≤ b`. -/
theorem intervalIntegrable_sigmaBQuadApprox_const (W : ℝ → ℝ → ℝ) (v₀ : ℝ)
    {aPrev κSigned tValve a b : ℝ}
    (htv : 0 ≤ tValve)
    (hA : ∀ x ∈ Icc 0 tValve, aPrev + κSigned * x < 0)
    (hW : Continuous (Function.uncurry W))
    (ha0 : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t => ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))
      volume a b := by
  have hΦ := integrableOn_sigmaBQuadApprox_prod W v₀ (tHzn := b) hA hW
  let S : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioc 0 tValve
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hSK : S ⊆ Icc 0 b ×ˢ Icc 0 tValve :=
    prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha0)) Ioc_subset_Icc_self
  have hLeft : Integrable (fun t => ∫ tFail, S.indicator
      (Function.uncurry fun t τ => W t (sigmaBQuadApprox v₀ aPrev κSigned τ t)) (t, tFail)) :=
    ((hΦ.mono_set hSK).integrable_indicator hSm).integral_prod_left
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hLeft.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioc)
  rw [intervalIntegral.integral_of_le htv, ← integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun tFail => ?_)
  by_cases htf : tFail ∈ Ioc 0 tValve <;> simp [S, Set.indicator, ht, htf]

/-- Exact Lipschitz error bound between `penaltyB` (using exact cubic trajectories on `B`) and
`expectedPenaltyBQuadApprox` (omitting the `κSigned * tFail ^ 3 / 2` term on `B_▶`): when `W` is
continuous and `L`-Lipschitz in its spatial argument `s`, the discrepancy is bounded by
`L * (|κSigned| * tValve ^ 3 / 2) * (tValve * (tHzn - tValve / 2))`. -/
theorem abs_penaltyB_sub_expectedPenaltyBQuadApprox_le (W : ℝ → ℝ → ℝ)
    {v₀ aPrev aNext κSigned tValve tHzn L : ℝ}
    (hv : 0 ≤ v₀) (htv : 0 ≤ tValve) (hth : tValve ≤ tHzn)
    (hκ : κSigned ≠ 0) (haPrev : aPrev < 0) (haNext : aNext < 0)
    (htValveEq : tValve = (aNext - aPrev) / κSigned)
    (hL : 0 ≤ L) (hW : Continuous (Function.uncurry W))
    (hWLip : ∀ t s₁ s₂, |W t s₁ - W t s₂| ≤ L * |s₁ - s₂|) :
    |penaltyB W 0 tHzn |κSigned| v₀ aPrev aNext -
      expectedPenaltyBQuadApprox W v₀ aPrev κSigned tValve tHzn| ≤
      L * (|κSigned| * tValve ^ 3 / 2) * (tValve * (tHzn - tValve / 2)) := by
  have hA : ∀ x ∈ Icc 0 tValve, aPrev + κSigned * x < 0 :=
    fun _ hx => linear_accel_neg_of_Icc hκ haPrev haNext htValveEq hx
  have hInt1 := intervalIntegrable_sigmaBQuadApprox_upper W v₀ hA hW le_rfl htv le_rfl
  have hInt2 := intervalIntegrable_sigmaBQuadApprox_const W v₀ htv hA hW htv hth
  set E := |κSigned| * tValve ^ 3 / 2
  have hE : 0 ≤ E := by positivity
  have hκPos : 0 < |κSigned| := abs_pos.mpr hκ
  have hpenB := penaltyB_eq_integral_linear W (v₀ := v₀) (tHzn := tHzn) hκ (htValveEq ▸ htv)
  rw [← htValveEq] at hpenB
  have hfam_cont : ContinuousOn
      (fun p : ℝ × ℝ => W p.1 (familyTiming v₀ 0 |κSigned| aPrev aNext p.1 p.2))
      (Icc 0 tHzn ×ˢ Icc 0 tValve) := by
    have hfam := continuousOn_familyTiming_uncurry (v₀ := v₀) (tNow := 0) (tPlan := tValve)
      (tHzn := tHzn) (κ := |κSigned|) (aPrev := aPrev) (aNext := aNext) hv hκPos haPrev haNext
    exact hW.continuousOn.comp (continuous_fst.continuousOn.prodMk hfam) (mapsTo_univ _ _)
  have hfam_eq : ∀ t ∈ Icc (0 : ℝ) tHzn, ∀ tFail ∈ Icc (0 : ℝ) tValve,
      W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t) =
        W t (familyTiming v₀ 0 |κSigned| aPrev aNext t tFail) := fun t _ tFail htFail => by
    rw [familyTiming_def, effectiveAccel_eq_linear hκ htFail.1 (htValveEq ▸ htFail.2)]
  let G : ℝ → ℝ → ℝ := fun t tFail =>
    W (max 0 (min tHzn t))
      (familyTiming v₀ 0 |κSigned| aPrev aNext
        (max 0 (min tHzn t)) (max 0 (min tValve tFail)))
  have hG_cont : Continuous (Function.uncurry G) := by
    refine hfam_cont.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_const.max (continuous_const.min continuous_snd))) fun p => ?_
    exact ⟨⟨le_max_left _ _, max_le (le_trans htv hth) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le htv (min_le_left _ _)⟩⟩
  have hIntExact1 : IntervalIntegrable (fun t =>
      ∫ tFail in (0 : ℝ)..t, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t))
      volume 0 tValve := by
    have hcont : ContinuousOn (fun t =>
        ∫ tFail in (0 : ℝ)..t, W t (familyTiming v₀ 0 |κSigned| aPrev aNext t tFail))
        (Icc 0 tValve) := by
      refine (continuous_integral_diag_aux G 0 hG_cont).continuousOn.congr fun t ht => ?_
      refine intervalIntegral.integral_congr fun tFail htFail => ?_
      rw [uIcc_of_le ht.1] at htFail
      have ht_eq : max 0 (min tHzn t) = t := by
        rw [min_eq_right (le_trans ht.2 hth), max_eq_right ht.1]
      have htf_eq : max 0 (min tValve tFail) = tFail := by
        rw [min_eq_right (le_trans htFail.2 ht.2), max_eq_right htFail.1]
      dsimp only [G]; rw [ht_eq, htf_eq]
    refine (hcont.intervalIntegrable_of_Icc htv).congr fun t ht => ?_
    rw [uIoc_of_le htv] at ht
    refine intervalIntegral.integral_congr fun tFail htFail => ?_
    rw [uIcc_of_le ht.1.le] at htFail
    exact (hfam_eq t ⟨ht.1.le, le_trans ht.2 hth⟩ tFail ⟨htFail.1, le_trans htFail.2 ht.2⟩).symm
  have hIntExact2 : IntervalIntegrable (fun t =>
      ∫ tFail in (0 : ℝ)..tValve, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t))
      volume tValve tHzn := by
    have hG_int : Continuous (fun t => ∫ tFail in (0 : ℝ)..tValve, G t tFail) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hG_cont 0 tValve
    refine (hG_int.intervalIntegrable (μ := volume) tValve tHzn).congr fun t ht => ?_
    rw [uIoc_of_le hth] at ht
    refine intervalIntegral.integral_congr fun tFail htFail => ?_
    rw [uIcc_of_le htv] at htFail
    have ht_eq : max 0 (min tHzn t) = t := by
      rw [min_eq_right ht.2, max_eq_right (le_trans htv ht.1.le)]
    have htf_eq : max 0 (min tValve tFail) = tFail := by
      rw [min_eq_right htFail.2, max_eq_right htFail.1]
    dsimp only [G]; rw [ht_eq, htf_eq]
    exact (hfam_eq t ⟨le_trans htv ht.1.le, ht.2⟩ tFail htFail).symm
  have hB1 : |(∫ t in (0 : ℝ)..tValve,
        ∫ tFail in (0 : ℝ)..t, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) -
      (∫ t in (0 : ℝ)..tValve,
        ∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))| ≤
      L * E * (tValve ^ 2 / 2) := by
    rw [← intervalIntegral.integral_sub hIntExact1 hInt1]
    have hpt : ∀ t ∈ Ioc (0 : ℝ) tValve,
        ‖(∫ tFail in (0 : ℝ)..t, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) -
          (∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))‖ ≤
          L * E * t := fun t ht => by
      have hExact_t : IntervalIntegrable
          (fun tFail => W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) volume 0 t := by
        have hcont_t : ContinuousOn
            (fun tFail => W t (familyTiming v₀ 0 |κSigned| aPrev aNext t tFail)) (Icc 0 t) :=
          hfam_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx => ⟨⟨ht.1.le, le_trans ht.2 hth⟩, ⟨hx.1, le_trans hx.2 ht.2⟩⟩
        exact (hcont_t.intervalIntegrable_of_Icc ht.1.le).congr fun x hx => by
          rw [uIoc_of_le ht.1.le] at hx
          exact (hfam_eq t ⟨ht.1.le, le_trans ht.2 hth⟩ x ⟨hx.1.le, le_trans hx.2 ht.2⟩).symm
      have hApprox_t := intervalIntegrable_sigmaBQuadApprox_tFail W (v₀ := v₀) (t := t)
        hκ haPrev haNext htValveEq hW ht.1.le ht.2
      rw [← intervalIntegral.integral_sub hExact_t hApprox_t, Real.norm_eq_abs]
      have hinner : ∀ tFail ∈ uIoc (0 : ℝ) t,
          ‖W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t) -
            W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)‖ ≤ L * E := fun tFail htf => by
        rw [uIoc_of_le ht.1.le] at htf
        rw [Real.norm_eq_abs]
        have haNeg := linear_accel_neg_of_Icc hκ haPrev haNext htValveEq
          ⟨htf.1.le, le_trans htf.2 ht.2⟩
        exact le_trans (hWLip t _ _) (mul_le_mul_of_nonneg_left
          (abs_stoppingTiming_sub_sigmaBQuadApprox_le hv haNeg htf.1.le
            (le_trans htf.2 ht.2) htf.2) hL)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hinner
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1.le] at hnorm
    have hlin : IntervalIntegrable (fun t : ℝ => L * E * t) volume 0 tValve :=
      (continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 tValve
    have habs_le : ‖∫ t in (0 : ℝ)..tValve,
        ((∫ tFail in (0 : ℝ)..t, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) -
          (∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)))‖ ≤
        ∫ t in (0 : ℝ)..tValve, L * E * t :=
      intervalIntegral.norm_integral_le_of_norm_le htv (Eventually.of_forall hpt) hlin
    rw [Real.norm_eq_abs] at habs_le
    have heval : ∫ t in (0 : ℝ)..tValve, L * E * t = L * E * (tValve ^ 2 / 2) := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) tValve,
          HasDerivAt (fun u : ℝ => L * E * (u ^ 2 / 2)) (L * E * x) x := fun x _ => by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * x ^ 1 / 2) x :=
          (hasDerivAt_pow 2 x).div_const 2
        refine (h1.const_mul (L * E)).congr_deriv ?_; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin]
      ring
    rwa [heval] at habs_le
  have hB2 : |(∫ t in tValve..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) -
      (∫ t in tValve..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))| ≤
      L * E * (tValve * (tHzn - tValve)) := by
    rw [← intervalIntegral.integral_sub hIntExact2 hInt2]
    have hpt : ∀ t ∈ uIoc tValve tHzn,
        ‖(∫ tFail in (0 : ℝ)..tValve, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) -
          (∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))‖ ≤
          L * E * tValve := fun t ht => by
      rw [uIoc_of_le hth] at ht
      have hExact_t : IntervalIntegrable
          (fun tFail => W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t))
          volume 0 tValve := by
        have hcont_t : ContinuousOn
            (fun tFail => W t (familyTiming v₀ 0 |κSigned| aPrev aNext t tFail))
            (Icc 0 tValve) :=
          hfam_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx => ⟨⟨le_trans htv ht.1.le, ht.2⟩, hx⟩
        exact (hcont_t.intervalIntegrable_of_Icc htv).congr fun x hx => by
          rw [uIoc_of_le htv] at hx
          exact (hfam_eq t ⟨le_trans htv ht.1.le, ht.2⟩ x ⟨hx.1.le, hx.2⟩).symm
      have hApprox_t := intervalIntegrable_sigmaBQuadApprox_tFail W (v₀ := v₀) (t := t)
        hκ haPrev haNext htValveEq hW htv le_rfl
      rw [← intervalIntegral.integral_sub hExact_t hApprox_t, Real.norm_eq_abs]
      have hinner : ∀ tFail ∈ uIoc (0 : ℝ) tValve,
          ‖W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t) -
            W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)‖ ≤ L * E := fun tFail htf => by
        rw [uIoc_of_le htv] at htf
        rw [Real.norm_eq_abs]
        have haNeg := linear_accel_neg_of_Icc hκ haPrev haNext htValveEq ⟨htf.1.le, htf.2⟩
        exact le_trans (hWLip t _ _) (mul_le_mul_of_nonneg_left
          (abs_stoppingTiming_sub_sigmaBQuadApprox_le hv haNeg htf.1.le htf.2
            (le_trans htf.2 ht.1.le)) hL)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hinner
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg htv] at hnorm
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hth)] at hnorm
    linarith [show L * E * tValve * (tHzn - tValve) = L * E * (tValve * (tHzn - tValve)) by ring]
  rw [hpenB, expectedPenaltyBQuadApprox_def]
  have htri : |((∫ t in (0 : ℝ)..tValve,
          ∫ tFail in (0 : ℝ)..t, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) +
        (∫ t in tValve..tHzn,
          ∫ tFail in (0 : ℝ)..tValve, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t))) -
      ((∫ t in (0 : ℝ)..tValve,
          ∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) +
        (∫ t in tValve..tHzn,
          ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)))| ≤
      |(∫ t in (0 : ℝ)..tValve,
          ∫ tFail in (0 : ℝ)..t, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) -
        (∫ t in (0 : ℝ)..tValve,
          ∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))| +
      |(∫ t in tValve..tHzn,
          ∫ tFail in (0 : ℝ)..tValve, W t (stoppingTiming v₀ tFail (aPrev + κSigned * tFail) t)) -
        (∫ t in tValve..tHzn,
          ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t))| := by
    rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring]
    exact abs_add_le _ _
  have hsum : L * E * (tValve ^ 2 / 2) + L * E * (tValve * (tHzn - tValve)) =
      L * E * (tValve * (tHzn - tValve / 2)) := by ring
  linarith

/-! ### Expected Penalty Components on `B` and Regime-Splitting Bridges -/

/-- Expected risk contribution over `B_▶` using the quadratic approximation `approxSigmaBPlay`. -/
noncomputable def expectedPenaltyBPlay (W : ℝ → ℝ → ℝ) (v₀ aPrev κ tValve tHzn : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tValve, ∫ tFail in (0 : ℝ)..t, W t (approxSigmaBPlay v₀ aPrev κ tFail t)) +
  (∫ t in tValve..tHzn, ∫ tFail in (0 : ℝ)..tValve, W t (approxSigmaBPlay v₀ aPrev κ tFail t))

/-- Definitional unfolding of `expectedPenaltyBPlay`. -/
theorem expectedPenaltyBPlay_def (W : ℝ → ℝ → ℝ) (v₀ aPrev κ tValve tHzn : ℝ) :
    expectedPenaltyBPlay W v₀ aPrev κ tValve tHzn =
      (∫ t in (0 : ℝ)..tValve,
        ∫ tFail in (0 : ℝ)..t, W t (approxSigmaBPlay v₀ aPrev κ tFail t)) +
      (∫ t in tValve..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (approxSigmaBPlay v₀ aPrev κ tFail t)) := rfl

/-- Expected risk contribution over `B_■` in failure-time coordinates. -/
noncomputable def expectedPenaltyBStop (W : ℝ → ℝ → ℝ) (v₀ aPrev κ tValve t₀ tHzn : ℝ) : ℝ :=
  ∫ t in t₀..tHzn, ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBStop v₀ aPrev κ tFail)

/-- Definitional unfolding of `expectedPenaltyBStop`. -/
theorem expectedPenaltyBStop_def (W : ℝ → ℝ → ℝ) (v₀ aPrev κ tValve t₀ tHzn : ℝ) :
    expectedPenaltyBStop W v₀ aPrev κ tValve t₀ tHzn =
      ∫ t in t₀..tHzn, ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBStop v₀ aPrev κ tFail) := rfl

/-- Three-phase regime decomposition of `expectedPenaltyBQuadApprox` over `[0, tHzn]`: when every
transition trajectory is still decelerating on `[0, tPlayEnd]` and already at rest on
`[tStopStart, tHzn]` (`0 ≤ tValve ≤ tPlayEnd ≤ tStopStart ≤ tHzn`), `expectedPenaltyBQuadApprox`
splits into `expectedPenaltyBPlay` on `[0, tPlayEnd]`, the mixed transition band
`[tPlayEnd, tStopStart]`, and `expectedPenaltyBStop` on `[tStopStart, tHzn]`. -/
theorem expectedPenaltyBQuadApprox_eq_play_add_middle_add_stop (W : ℝ → ℝ → ℝ)
    {v₀ aPrev κSigned tValve tPlayEnd tStopStart tHzn : ℝ}
    (htv : 0 ≤ tValve) (h1 : tValve ≤ tPlayEnd) (h2 : tPlayEnd ≤ tStopStart)
    (h3 : tStopStart ≤ tHzn)
    (hA : ∀ x ∈ Icc 0 tValve, aPrev + κSigned * x < 0)
    (hPlay : ∀ t ∈ Icc 0 tPlayEnd, ∀ tFail ∈ Icc 0 (min t tValve),
      t < stoppingTime v₀ tFail (aPrev + κSigned * tFail))
    (hStop : ∀ t ∈ Icc tStopStart tHzn, ∀ tFail ∈ Icc 0 tValve,
      stoppingTime v₀ tFail (aPrev + κSigned * tFail) ≤ t)
    (hW : Continuous (Function.uncurry W)) :
    expectedPenaltyBQuadApprox W v₀ aPrev κSigned tValve tHzn =
      expectedPenaltyBPlay W v₀ aPrev κSigned tValve tPlayEnd +
        (∫ t in tPlayEnd..tStopStart,
          ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) +
        expectedPenaltyBStop W v₀ aPrev κSigned tValve tStopStart tHzn := by
  have hInt1 := intervalIntegrable_sigmaBQuadApprox_const W v₀ htv hA hW htv h1
  have hInt2 := intervalIntegrable_sigmaBQuadApprox_const W v₀ htv hA hW (le_trans htv h1) h2
  have hInt3 := intervalIntegrable_sigmaBQuadApprox_const W v₀ htv hA hW
    (le_trans htv (le_trans h1 h2)) h3
  have hB1 : (∫ t in (0 : ℝ)..tValve,
        ∫ tFail in (0 : ℝ)..t, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) =
      ∫ t in (0 : ℝ)..tValve,
        ∫ tFail in (0 : ℝ)..t, W t (approxSigmaBPlay v₀ aPrev κSigned tFail t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le htv] at ht
    refine intervalIntegral.integral_congr fun tFail htf => ?_
    rw [uIcc_of_le ht.1] at htf
    have hlt := hPlay t ⟨ht.1, le_trans ht.2 h1⟩ tFail
      ⟨htf.1, le_min htf.2 (le_trans htf.2 ht.2)⟩
    rw [sigmaBQuadApprox_def, ite_eq_left_iff.mpr (fun h => absurd hlt h)]
  have hB2_split : (∫ t in tValve..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) =
      (∫ t in tValve..tPlayEnd,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) +
      (∫ t in tPlayEnd..tStopStart,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) +
      (∫ t in tStopStart..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hInt1.trans hInt2) hInt3
    linarith
  have hPlayPart : (∫ t in tValve..tPlayEnd,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) =
      ∫ t in tValve..tPlayEnd,
        ∫ tFail in (0 : ℝ)..tValve, W t (approxSigmaBPlay v₀ aPrev κSigned tFail t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h1] at ht
    refine intervalIntegral.integral_congr fun tFail htf => ?_
    rw [uIcc_of_le htv] at htf
    have hlt := hPlay t ⟨le_trans htv ht.1, ht.2⟩ tFail
      ⟨htf.1, le_min (le_trans htf.2 ht.1) htf.2⟩
    rw [sigmaBQuadApprox_def, ite_eq_left_iff.mpr (fun h => absurd hlt h)]
  have hStopPart : (∫ t in tStopStart..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBQuadApprox v₀ aPrev κSigned tFail t)) =
      ∫ t in tStopStart..tHzn,
        ∫ tFail in (0 : ℝ)..tValve, W t (sigmaBStop v₀ aPrev κSigned tFail) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h3] at ht
    refine intervalIntegral.integral_congr fun tFail htf => ?_
    rw [uIcc_of_le htv] at htf
    have hle := hStop t ht tFail htf
    rw [sigmaBQuadApprox_def, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hle))]
  rw [expectedPenaltyBQuadApprox_def, expectedPenaltyBPlay_def, expectedPenaltyBStop_def,
    hB1, hB2_split, hPlayPart, hStopPart]
  ring

end Papers.arxiv_2405_08401
