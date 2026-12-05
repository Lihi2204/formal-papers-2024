module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golrokh Nouri, Paul Tupper, "Optimal Dosing
   Schedules for Substances Inducing Tolerance", arXiv:2403.10709,
   https://arxiv.org/abs/2403.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10709.Regimes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Week Iso-Dose Caffeine Regimen Comparisons

Formalization of the quantitative regimen comparisons in Section 3.2 of Nouri and Tupper
(`arXiv:2403.10709`) for the calibrated caffeine parameters (`caffeineParams`) across
`dailyRegimen`, `onThenOffRegimen`, and `weekdayRegimen` under standard Lean axioms.

## Main declarations

- `dailyRegimen_day2_peak_gt_day1_peak`: under `dailyRegimen`, Day 2 alertness on `[735, 780]`
  strictly exceeds Day 1 alertness at the corresponding time offset.
- `dailyRegimen_effect_strictAnti_from_day2`, `dailyRegimen_peak_strictAnti_from_day2`: strict
  day-over-day attenuation of alertness under `dailyRegimen` from Day 2 onward (`n ≥ 1`).
- `onThenOffRegimen_eq_two_mul_daily_prefix`, `onThenOffRegimen_effect_neg_during_hiatus`,
  `onThenOffRegimen_eventually_withdrawal`, `onThenOffRegimen_washout`,
  `onThenOffRegimen_peak_after_cessation_lt`: doubled two-week response, negative hiatus
  alertness for all `t ≥ 14 * 1440 + 720`, post-cessation withdrawal, asymptotic washout, and
  hiatus peak drop.
- `weekdayRegimen_weekend_baseline_recovery`, `weekdayRegimen_monday_baseline_gt_daily`,
  `weekdayRegimen_monday_peak_gt_daily`: weekend baseline recovery from Friday to Monday and higher
  Monday baseline and peak alertness under `weekdayRegimen` than under `dailyRegimen`.

## Source correspondence

- `optimal_consumption.tex` (`arXiv:2403.10709v1`), Section 3.2
  (lines 365–376): quantitative comparison of the three 2800 mg four-week caffeine regimens.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Papers.arxiv_2403_10709

/-! ### 1. Single-cup analytical envelopes and exponential bounds -/

private lemma sum_idealEffect {ι : Type*} (S : Finset ι) (f : ι → SubstanceState) :
    (∑ i ∈ S, f i).idealEffect = ∑ i ∈ S, (f i).idealEffect := by
  classical induction S using Finset.induction_on <;> simp [*]

private lemma sum_baselineEffect {ι : Type*} (S : Finset ι) (f : ι → SubstanceState) :
    (∑ i ∈ S, f i).baselineEffect = ∑ i ∈ S, (f i).baselineEffect := by
  classical induction S using Finset.induction_on <;> simp [*]

private lemma rectPulseTraj_conc_le_2_5 (u : ℝ) : (rectPulseTraj u).conc ≤ 2.5 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [rectPulseTraj_eq_zero_of_nonpos hu0, zero_conc]; norm_num
  · rcases le_or_gt u 15 with hu15 | hu15
    · rw [rectPulseTraj_conc_on_Icc ⟨hu0.le, hu15⟩]
      have hexp : 1 - caffeineParams.k₁ * u ≤ Real.exp (-caffeineParams.k₁ * u) := by
        linarith [Real.add_one_le_exp (-caffeineParams.k₁ * u)]
      have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
      linarith [show (250 / 3 : ℝ) * (caffeineParams.k₁ * u) ≤ 2.5 by rw [hk₁]; nlinarith]
    · rw [rectPulseTraj_conc_step_15 hu15.le]
      have h15 : (rectPulseTraj 15).conc ≤ 2.5 := by
        rw [rectPulseTraj_conc_on_Icc ⟨by norm_num, le_rfl⟩]
        have hexp : 1 - caffeineParams.k₁ * 15 ≤ Real.exp (-caffeineParams.k₁ * 15) := by
          linarith [Real.add_one_le_exp (-caffeineParams.k₁ * 15)]
        rw [caffeineParams_k₁] at hexp ⊢; linarith
      have hexp : Real.exp (-caffeineParams.k₁ * (u - 15)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := caffeine_pos_consts.1; nlinarith)
      nlinarith [(rectPulseTraj_conc_pos_of_pos (by norm_num : (0 : ℝ) < 15)).le]

private lemma rectPulseTraj_conc_le_exp (u : ℝ) :
    (rectPulseTraj u).conc ≤ 2.6 * Real.exp (-caffeineParams.k₁ * u) := by
  have hexp03 : (0.97 : ℝ) ≤ Real.exp (-0.03) := by linarith [Real.add_one_le_exp (-0.03 : ℝ)]
  rcases le_or_gt u 15 with hu15 | hu15
  · have hmono : Real.exp (-0.03) ≤ Real.exp (-caffeineParams.k₁ * u) :=
      Real.exp_le_exp.mpr (by rw [caffeineParams_k₁]; nlinarith)
    linarith [rectPulseTraj_conc_le_2_5 u]
  · rw [rectPulseTraj_conc_step_15 hu15.le, show Real.exp (-caffeineParams.k₁ * (u - 15)) =
        Real.exp (caffeineParams.k₁ * 15) * Real.exp (-caffeineParams.k₁ * u) by
        rw [← Real.exp_add]; ring_nf, ← mul_assoc]
    have hexp_pos : Real.exp (caffeineParams.k₁ * 15) ≤ 1 / 0.97 := by
      rw [caffeineParams_k₁, show (0.002 : ℝ) * 15 = -(-0.03) by norm_num, Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp03
    have hc15_nn : 0 ≤ (rectPulseTraj 15).conc :=
      (rectPulseTraj_conc_pos_of_pos (by norm_num : (0 : ℝ) < 15)).le
    have hmul : (rectPulseTraj 15).conc * Real.exp (caffeineParams.k₁ * 15) ≤ 2.6 := by
      nlinarith [mul_le_mul (rectPulseTraj_conc_le_2_5 15) hexp_pos (Real.exp_pos _).le
        (by norm_num)]
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le

private lemma rectPulseTraj_idealEffect_le_exp {u : ℝ} (hu : 0 ≤ u) :
    (rectPulseTraj u).idealEffect ≤ (52 / 49) * Real.exp (-caffeineParams.k₁ * u) := by
  rw [rectPulseTraj_apply, evolve_idealEffect, zero_idealEffect]
  refine (relaxFlow_mono_of_locallyIntegrable caffeine_pos_consts.2.1.le (le_refl (0 : ℝ)) hu
    (continuous_const.mul (continuous_evolve_conc caffeineParams 0 0
      (locallyIntegrable_rectPulse 1e5 15))).locallyIntegrable
    (Continuous.locallyIntegrable (f := fun s ↦
      (caffeineParams.k₆ * 2.6) * Real.exp (-caffeineParams.k₁ * (s - 0))) (by fun_prop))
    (fun s _ ↦ by
      simp only [sub_zero]; rw [mul_assoc]
      have hs := rectPulseTraj_conc_le_exp s; rw [rectPulseTraj_apply] at hs
      exact mul_le_mul_of_nonneg_left hs caffeine_pos_consts.2.2.2.2.2.1.le)).trans ?_
  rw [relaxFlow_exp_decay caffeineParams.k₁ caffeineParams.k₂ _ 0 u (by
      rw [caffeineParams_k₁, caffeineParams_k₂]; norm_num), sub_zero,
    show (caffeineParams.k₂ / (caffeineParams.k₂ - caffeineParams.k₁)) *
      (caffeineParams.k₆ * 2.6) = 52 / 49 by
      rw [caffeineParams_k₁, caffeineParams_k₂, caffeineParams_k₆]; norm_num]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by norm_num)

private lemma rectPulseTraj_idealEffect_ge_of_ge_15 {u : ℝ} (hu : 15 ≤ u) :
    (50 / 49) * (0.4 * (rectPulseTraj 15).conc) *
        (Real.exp (-caffeineParams.k₁ * (u - 15)) - Real.exp (-caffeineParams.k₂ * (u - 15))) ≤
      (rectPulseTraj u).idealEffect := by
  have h15_nn : 0 ≤ (rectPulseTraj 15).idealEffect := by
    rw [rectPulseTraj_apply]
    exact evolve_idealEffect_nonneg caffeine_pos_consts.1.le caffeine_pos_consts.2.1.le
      caffeine_pos_consts.2.2.2.2.2.1.le caffeine_pos_consts.2.2.2.2.2.2.le le_rfl le_rfl
      (by norm_num) fun s _ ↦ rectPulse_nonneg (by norm_num) (by norm_num)
  have htrans := (congrArg SubstanceState.idealEffect
    (evolve_trans caffeineParams 0 0 15 u (locallyIntegrable_rectPulse 1e5 15))).symm
  rw [← rectPulseTraj_apply u, ← rectPulseTraj_apply 15] at htrans
  rw [htrans, evolve_idealEffect]
  have hconc_trans : ∀ s, (evolve caffeineParams (rectPulseTraj 15) 15 (rectPulse 1e5 15) s).conc =
      (rectPulseTraj s).conc := fun s ↦ by
    rw [rectPulseTraj_apply 15, rectPulseTraj_apply s]
    exact congrArg SubstanceState.conc
      (evolve_trans caffeineParams 0 0 15 s (locallyIntegrable_rectPulse 1e5 15))
  refine le_trans ?_ (relaxFlow_mono_of_locallyIntegrable caffeine_pos_consts.2.1.le h15_nn hu
    (Continuous.locallyIntegrable (f := fun s ↦ (caffeineParams.k₆ * (rectPulseTraj 15).conc) *
      Real.exp (-caffeineParams.k₁ * (s - 15))) (by fun_prop))
    (continuous_const.mul (continuous_evolve_conc caffeineParams (rectPulseTraj 15) 15
      (locallyIntegrable_rectPulse 1e5 15))).locallyIntegrable fun s hs ↦ by
      rw [hconc_trans s, rectPulseTraj_conc_step_15 hs.1]; exact le_of_eq (by ring))
  rw [relaxFlow_exp_decay caffeineParams.k₁ caffeineParams.k₂ _ 15 u (by
      rw [caffeineParams_k₁, caffeineParams_k₂]; norm_num),
    show caffeineParams.k₂ / (caffeineParams.k₂ - caffeineParams.k₁) = 50 / 49 by
      rw [caffeineParams_k₁, caffeineParams_k₂]; norm_num, caffeineParams_k₆]

private lemma rectPulseTraj_concMem_le {u : ℝ} (hu : 0 ≤ u) :
    (rectPulseTraj u).concMem ≤
      (65 / 119) * (Real.exp (-caffeineParams.k₅ * u) - Real.exp (-caffeineParams.k₁ * u)) := by
  rw [rectPulseTraj_apply, evolve_concMem, zero_concMem]
  refine (relaxFlow_mono_of_locallyIntegrable caffeine_pos_consts.2.2.2.2.1.le (le_refl (0 : ℝ)) hu
    (continuous_evolve_conc caffeineParams 0 0
      (locallyIntegrable_rectPulse 1e5 15)).locallyIntegrable
    (Continuous.locallyIntegrable (f := fun s ↦
      2.6 * Real.exp (-caffeineParams.k₁ * (s - 0))) (by fun_prop))
    fun s _ ↦ by
      simp only [sub_zero]
      have hs := rectPulseTraj_conc_le_exp s; rw [rectPulseTraj_apply] at hs; exact hs).trans_eq ?_
  rw [relaxFlow_exp_decay caffeineParams.k₁ caffeineParams.k₅ _ 0 u (by
    rw [caffeineParams_k₁, caffeineParams_k₅]; norm_num), sub_zero,
    show (caffeineParams.k₅ / (caffeineParams.k₅ - caffeineParams.k₁)) * 2.6 = -(65 / 119) by
      rw [caffeineParams_k₁, caffeineParams_k₅]; norm_num]
  ring

private lemma relaxFlow_id_mul_exp (k α t₀ u : ℝ) :
    relaxFlow k 0 t₀ (fun s ↦ α * Real.exp (-k * (s - t₀))) u =
      k * α * (u - t₀) * Real.exp (-k * (u - t₀)) := by
  let y : ℝ → ℝ := fun s ↦ k * α * (s - t₀) * Real.exp (-k * (s - t₀))
  have hy : y = relaxFlow k 0 t₀ (fun s ↦ α * Real.exp (-k * (s - t₀))) := by
    refine eq_relaxFlow_of_hasDerivAt (by fun_prop) (by simp [y]) fun s ↦ ?_
    have h1 : HasDerivAt (fun r ↦ k * α * (r - t₀)) (k * α) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (k * α)
    have h2 : HasDerivAt (fun r ↦ Real.exp (-k * (r - t₀)))
        (Real.exp (-k * (s - t₀)) * (-k)) s := by
      simpa using (((hasDerivAt_id s).sub_const t₀).const_mul (-k)).exp
    convert h1.mul h2 using 1; simp only [y]; ring
  exact congrFun hy.symm u

private lemma relaxFlow_k3_diff (α t₀ u : ℝ) :
    relaxFlow caffeineParams.k₃ 0 t₀ (fun s ↦ caffeineParams.k₄ * (α *
        (Real.exp (-caffeineParams.k₅ * (s - t₀)) - Real.exp (-caffeineParams.k₁ * (s - t₀))))) u =
      caffeineParams.k₃ * caffeineParams.k₄ * α *
        ((u - t₀) * Real.exp (-caffeineParams.k₅ * (u - t₀)) -
          (Real.exp (-caffeineParams.k₅ * (u - t₀)) - Real.exp (-caffeineParams.k₁ * (u - t₀))) /
            (caffeineParams.k₁ - caffeineParams.k₃)) := by
  have hk₅ : caffeineParams.k₅ = caffeineParams.k₃ := by rw [caffeineParams_k₅, caffeineParams_k₃]
  have hfun : (fun s ↦ caffeineParams.k₄ * (α *
      (Real.exp (-caffeineParams.k₅ * (s - t₀)) - Real.exp (-caffeineParams.k₁ * (s - t₀))))) =
      (fun s ↦ (caffeineParams.k₄ * α) * Real.exp (-caffeineParams.k₃ * (s - t₀))) +
      (fun s ↦ (-(caffeineParams.k₄ * α)) * Real.exp (-caffeineParams.k₁ * (s - t₀))) :=
    funext fun s ↦ by simp only [Pi.add_apply, hk₅]; ring
  have hadd := relaxFlow_add caffeineParams.k₃ 0 0 t₀
    (Continuous.locallyIntegrable (f := fun s ↦
      (caffeineParams.k₄ * α) * Real.exp (-caffeineParams.k₃ * (s - t₀))) (by fun_prop))
    (Continuous.locallyIntegrable (f := fun s ↦
      (-(caffeineParams.k₄ * α)) * Real.exp (-caffeineParams.k₁ * (s - t₀))) (by fun_prop)) u
  rw [zero_add] at hadd
  rw [hfun, hadd, relaxFlow_id_mul_exp,
    relaxFlow_exp_decay caffeineParams.k₁ caffeineParams.k₃ _ t₀ u
      (by rw [caffeineParams_k₁, caffeineParams_k₃]; norm_num), hk₅]
  have h1 : caffeineParams.k₃ - caffeineParams.k₁ ≠ 0 := by
    rw [caffeineParams_k₁, caffeineParams_k₃]; norm_num
  have h2 : caffeineParams.k₁ - caffeineParams.k₃ ≠ 0 := by
    rw [caffeineParams_k₁, caffeineParams_k₃]; norm_num
  field_simp [h1, h2]; ring

private lemma rectPulseTraj_concMem_ge_of_ge_15 {u : ℝ} (hu : 15 ≤ u) :
    (caffeineParams.k₅ * (rectPulseTraj 15).conc / (caffeineParams.k₁ - caffeineParams.k₅)) *
        (Real.exp (-caffeineParams.k₅ * (u - 15)) - Real.exp (-caffeineParams.k₁ * (u - 15))) ≤
      (rectPulseTraj u).concMem := by
  have hm15 : 0 ≤ (rectPulseTraj 15).concMem := by
    rw [rectPulseTraj_apply]
    exact evolve_concMem_nonneg caffeine_pos_consts.1.le caffeine_pos_consts.2.2.2.2.1.le
      caffeine_pos_consts.2.2.2.2.2.2.le le_rfl le_rfl (by norm_num)
      fun s _ ↦ rectPulse_nonneg (by norm_num) (by norm_num)
  have htrans := (congrArg SubstanceState.concMem
    (evolve_trans caffeineParams 0 0 15 u (locallyIntegrable_rectPulse 1e5 15))).symm
  rw [← rectPulseTraj_apply u, ← rectPulseTraj_apply 15] at htrans
  rw [htrans, evolve_concMem]
  have hconc_trans : ∀ s, (evolve caffeineParams (rectPulseTraj 15) 15 (rectPulse 1e5 15) s).conc =
      (rectPulseTraj s).conc := fun s ↦ by
    rw [rectPulseTraj_apply 15, rectPulseTraj_apply s]
    exact congrArg SubstanceState.conc
      (evolve_trans caffeineParams 0 0 15 s (locallyIntegrable_rectPulse 1e5 15))
  refine le_trans ?_ (relaxFlow_mono_of_locallyIntegrable caffeine_pos_consts.2.2.2.2.1.le hm15 hu
    (Continuous.locallyIntegrable (f := fun s ↦
      (rectPulseTraj 15).conc * Real.exp (-caffeineParams.k₁ * (s - 15))) (by fun_prop))
    (continuous_evolve_conc caffeineParams (rectPulseTraj 15) 15
      (locallyIntegrable_rectPulse 1e5 15)).locallyIntegrable fun s hs ↦ by
      rw [hconc_trans s, rectPulseTraj_conc_step_15 hs.1])
  rw [relaxFlow_exp_decay caffeineParams.k₁ caffeineParams.k₅ _ 15 u
    (by rw [caffeineParams_k₁, caffeineParams_k₅]; norm_num)]
  refine le_of_eq ?_
  have h1 : caffeineParams.k₅ - caffeineParams.k₁ ≠ 0 := by
    rw [caffeineParams_k₁, caffeineParams_k₅]; norm_num
  have h2 : caffeineParams.k₁ - caffeineParams.k₅ ≠ 0 := by
    rw [caffeineParams_k₁, caffeineParams_k₅]; norm_num
  field_simp [h1, h2]; ring

private lemma rectPulseTraj_neg_baselineEffect_le {u : ℝ} (hu : 0 ≤ u) :
    -(rectPulseTraj u).baselineEffect ≤
      caffeineParams.k₃ * caffeineParams.k₄ * (65 / 119) *
        (u * Real.exp (-caffeineParams.k₅ * u) -
          (Real.exp (-caffeineParams.k₅ * u) - Real.exp (-caffeineParams.k₁ * u)) /
            (caffeineParams.k₁ - caffeineParams.k₃)) := by
  have hsub := baseline₀_sub_evolve_baselineEffect caffeineParams 0 0 u (rectPulse 1e5 15)
    (locallyIntegrable_rectPulse 1e5 15)
  rw [caffeineParams_baseline₀, zero_baselineEffect, sub_zero, zero_sub,
    ← rectPulseTraj_apply u] at hsub
  rw [hsub]
  refine (relaxFlow_mono_of_locallyIntegrable caffeine_pos_consts.2.2.1.le (le_refl (0 : ℝ)) hu
    (continuous_const.mul (continuous_evolve_concMem caffeineParams 0 0
      (locallyIntegrable_rectPulse 1e5 15))).locallyIntegrable
    (Continuous.locallyIntegrable (f := fun s ↦ caffeineParams.k₄ * ((65 / 119) *
      (Real.exp (-caffeineParams.k₅ * (s - 0)) - Real.exp (-caffeineParams.k₁ * (s - 0)))))
      (by fun_prop)) fun s hs ↦ by
      simp only [sub_zero]
      have hm := rectPulseTraj_concMem_le hs.1; rw [rectPulseTraj_apply] at hm
      exact mul_le_mul_of_nonneg_left hm caffeine_pos_consts.2.2.2.1.le).trans_eq ?_
  simpa only [sub_zero] using relaxFlow_k3_diff (65 / 119) 0 u

private lemma rectPulseTraj_neg_baselineEffect_ge_of_ge_15 {u : ℝ} (hu : 15 ≤ u) :
    caffeineParams.k₃ * caffeineParams.k₄ *
        (caffeineParams.k₅ * (rectPulseTraj 15).conc / (caffeineParams.k₁ - caffeineParams.k₅)) *
        ((u - 15) * Real.exp (-caffeineParams.k₅ * (u - 15)) -
          (Real.exp (-caffeineParams.k₅ * (u - 15)) - Real.exp (-caffeineParams.k₁ * (u - 15))) /
            (caffeineParams.k₁ - caffeineParams.k₃)) ≤
      -(rectPulseTraj u).baselineEffect := by
  have hsub := baseline₀_sub_evolve_baselineEffect caffeineParams (rectPulseTraj 15) 15 u
    (rectPulse 1e5 15) (locallyIntegrable_rectPulse 1e5 15)
  have htrans := congrArg SubstanceState.baselineEffect
    (evolve_trans caffeineParams 0 0 15 u (locallyIntegrable_rectPulse 1e5 15))
  rw [← rectPulseTraj_apply 15, ← rectPulseTraj_apply u] at htrans
  rw [caffeineParams_baseline₀, zero_sub, zero_sub, htrans] at hsub
  have heb15 : 0 ≤ -(rectPulseTraj 15).baselineEffect := by
    simpa [singleCupTraj_eq_rectPulse] using neg_nonneg.mpr (singleCupTraj_nonneg (15 + 720)).2.2.2
  rw [hsub]
  let α : ℝ := caffeineParams.k₅ * (rectPulseTraj 15).conc / (caffeineParams.k₁ - caffeineParams.k₅)
  have hm_trans : ∀ s, (evolve caffeineParams (rectPulseTraj 15) 15 (rectPulse 1e5 15) s).concMem =
      (rectPulseTraj s).concMem := fun s ↦ by
    rw [rectPulseTraj_apply 15, rectPulseTraj_apply s]
    exact congrArg SubstanceState.concMem
      (evolve_trans caffeineParams 0 0 15 s (locallyIntegrable_rectPulse 1e5 15))
  refine le_trans (relaxFlow_k3_diff α 15 u).symm.le
    (relaxFlow_mono_of_locallyIntegrable caffeine_pos_consts.2.2.1.le heb15 hu
      (Continuous.locallyIntegrable (f := fun s ↦ caffeineParams.k₄ * (α *
        (Real.exp (-caffeineParams.k₅ * (s - 15)) - Real.exp (-caffeineParams.k₁ * (s - 15)))))
        (by fun_prop))
      (continuous_const.mul (continuous_evolve_concMem caffeineParams (rectPulseTraj 15) 15
        (locallyIntegrable_rectPulse 1e5 15))).locallyIntegrable fun s hs ↦ by
        rw [hm_trans s]
        exact mul_le_mul_of_nonneg_left (rectPulseTraj_concMem_ge_of_ge_15 hs.1)
          caffeine_pos_consts.2.2.2.1.le)

private lemma caffeine_exp_bounds :
    2.46 ≤ (rectPulseTraj 15).conc ∧
      0.6065 ≤ Real.exp (-0.5) ∧ Real.exp (-0.5) ≤ 0.6066 ∧ Real.exp (0.5) ≤ 1.6488 ∧
      Real.exp (-1.44) ≤ 1 / 4.15 ∧ Real.exp (-2.88) ≤ (1 / 4.15) ^ 2 := by
  have hc15 : 2.46 ≤ (rectPulseTraj 15).conc := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.03) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    rw [rectPulseTraj_conc_on_Icc ⟨by norm_num, le_rfl⟩, caffeineParams_k₁,
      show -(0.002 : ℝ) * 15 = -0.03 by norm_num, Real.exp_neg]
    linarith [(inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hs]
  have h05_ub : Real.exp 0.5 ≤ 1.6488 := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num : (0.5 : ℝ) ≤ 1)
      (by norm_num : 0 < 6)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  have h05_lb : 1.6486 ≤ Real.exp 0.5 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have hn144 : Real.exp (-1.44) ≤ 1 / 4.15 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.44) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    rw [Real.exp_neg, one_div]; exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  refine ⟨hc15, ?_, ?_, h05_ub, hn144, ?_⟩
  · rw [Real.exp_neg]; linarith [(inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr h05_ub]
  · rw [Real.exp_neg]; linarith [(inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h05_lb]
  · rw [show (-2.88 : ℝ) = (2 : ℕ) * (-1.44) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hn144 2

private lemma rectPulseTraj_idealEffect_lt_neg_baselineEffect_of_ge_2160 {u : ℝ} (hu : 2160 ≤ u) :
    (rectPulseTraj u).idealEffect < -(rectPulseTraj u).baselineEffect := by
  have h15 : 15 ≤ u := by linarith
  obtain ⟨hc15, _, _, _, _, hn288⟩ := caffeine_exp_bounds
  have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
  have hk₃ : caffeineParams.k₃ = 0.5 / 1440 := caffeineParams_k₃
  have hk₅ : caffeineParams.k₅ = 0.5 / 1440 := caffeineParams_k₅
  have hdiff : caffeineParams.k₁ - caffeineParams.k₅ = 119 / 72000 := by rw [hk₁, hk₅]; norm_num
  have hdiff3 : caffeineParams.k₁ - caffeineParams.k₃ = 119 / 72000 := by rw [hk₁, hk₃]; norm_num
  have hexp_split : Real.exp (-caffeineParams.k₁ * u) = Real.exp (-caffeineParams.k₅ * (u - 15)) *
      (Real.exp (-caffeineParams.k₅ * 15) *
        Real.exp (-(caffeineParams.k₁ - caffeineParams.k₅) * u)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he1 : Real.exp (-caffeineParams.k₅ * 15) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [hk₅]; norm_num)
  have he2 : Real.exp (-(caffeineParams.k₁ - caffeineParams.k₅) * u) ≤ (1 / 4.15) ^ 2 :=
    (Real.exp_le_exp.mpr (by rw [hdiff]; nlinarith)).trans hn288
  have hf_ub : (rectPulseTraj u).idealEffect ≤
      ((52 / 49) * (1 / 4.15) ^ 2) * Real.exp (-caffeineParams.k₅ * (u - 15)) := by
    refine (rectPulseTraj_idealEffect_le_exp (by linarith)).trans ?_
    rw [hexp_split]
    have hprod : Real.exp (-caffeineParams.k₅ * 15) *
        Real.exp (-(caffeineParams.k₁ - caffeineParams.k₅) * u) ≤ (1 / 4.15) ^ 2 := by
      nlinarith [Real.exp_pos (-caffeineParams.k₅ * 15),
        Real.exp_pos (-(caffeineParams.k₁ - caffeineParams.k₅) * u)]
    have hpos := Real.exp_pos (-caffeineParams.k₅ * (u - 15))
    nlinarith [mul_le_mul_of_nonneg_left hprod hpos.le]
  have hc_lo : (1 / 9600 : ℝ) * ((25 / 119) * 2.46) ≤ caffeineParams.k₃ * caffeineParams.k₄ *
      (caffeineParams.k₅ * (rectPulseTraj 15).conc /
        (caffeineParams.k₁ - caffeineParams.k₅)) := by
    rw [hdiff, hk₃, caffeineParams_k₄, hk₅]; nlinarith
  have heb_lb : ((1 / 9600 : ℝ) * ((25 / 119) * 2.46) * (2145 - 72000 / 119)) *
      Real.exp (-caffeineParams.k₅ * (u - 15)) ≤ -(rectPulseTraj u).baselineEffect := by
    refine le_trans ?_ (rectPulseTraj_neg_baselineEffect_ge_of_ge_15 h15)
    have hexp_br : (2145 - 72000 / 119 : ℝ) * Real.exp (-caffeineParams.k₅ * (u - 15)) ≤
        (u - 15) * Real.exp (-caffeineParams.k₅ * (u - 15)) -
          (Real.exp (-caffeineParams.k₅ * (u - 15)) - Real.exp (-caffeineParams.k₁ * (u - 15))) /
            (caffeineParams.k₁ - caffeineParams.k₃) := by
      rw [hdiff3]
      have he1_pos := Real.exp_pos (-caffeineParams.k₁ * (u - 15))
      have he5_pos := Real.exp_pos (-caffeineParams.k₅ * (u - 15))
      nlinarith
    have hbr_nn : 0 ≤ (2145 - 72000 / 119 : ℝ) * Real.exp (-caffeineParams.k₅ * (u - 15)) :=
      mul_nonneg (by norm_num) (Real.exp_pos _).le
    have hpos_c : 0 ≤ (1 / 9600 : ℝ) * ((25 / 119) * 2.46) := by norm_num
    exact ((mul_le_mul_of_nonneg_left hexp_br hpos_c).trans
      (mul_le_mul_of_nonneg_right hc_lo (hbr_nn.trans hexp_br))).trans_eq' (by ring)
  have he5_pos := Real.exp_pos (-caffeineParams.k₅ * (u - 15))
  nlinarith

/-! ### 2. Daily regimen: Day 2 exceedance and Day-2-onward attenuation -/

private lemma rectPulseTraj_idealEffect_15_gt : 0.211 ≤ (rectPulseTraj 15).idealEffect := by
  have hconc_ge : ∀ s ∈ Set.Icc (7.5 : ℝ) 15, (1.2315 : ℝ) ≤ (rectPulseTraj s).conc := by
    intro s hs
    have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
    have hexp_s : Real.exp (-caffeineParams.k₁ * s) ≤ Real.exp (-0.015) :=
      Real.exp_le_exp.mpr (by rw [hk₁]; nlinarith [hs.1])
    have hexp015 : Real.exp (-0.015 : ℝ) ≤ 1 / 1.015 := by
      rw [show (-0.015 : ℝ) = -(0.015 : ℝ) by norm_num, Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
        (by linarith [Real.add_one_le_exp (0.015 : ℝ)])
    rw [rectPulseTraj_conc_on_Icc ⟨by linarith [hs.1], hs.2⟩]
    nlinarith
  have h15_eq : (rectPulseTraj 15).idealEffect =
      (evolve caffeineParams (rectPulseTraj 7.5) 7.5 (rectPulse 1e5 15) 15).idealEffect := by
    rw [rectPulseTraj_apply 7.5, rectPulseTraj_apply 15]
    exact (congrArg SubstanceState.idealEffect
      (evolve_trans caffeineParams 0 0 7.5 15 (locallyIntegrable_rectPulse 1e5 15))).symm
  have h75_nn : 0 ≤ (rectPulseTraj 7.5).idealEffect := by
    rw [rectPulseTraj_apply]
    exact evolve_idealEffect_nonneg caffeine_pos_consts.1.le caffeine_pos_consts.2.1.le
      caffeine_pos_consts.2.2.2.2.2.1.le caffeine_pos_consts.2.2.2.2.2.2.le le_rfl le_rfl
      (by norm_num) fun s _ ↦ rectPulse_nonneg (by norm_num) (by norm_num)
  have hconc_trans :
      ∀ s, (evolve caffeineParams (rectPulseTraj 7.5) 7.5 (rectPulse 1e5 15) s).conc =
        (rectPulseTraj s).conc := fun s ↦ by
    rw [rectPulseTraj_apply 7.5, rectPulseTraj_apply s]
    exact congrArg SubstanceState.conc
      (evolve_trans caffeineParams 0 0 7.5 s (locallyIntegrable_rectPulse 1e5 15))
  have hcont2 : Continuous (fun s ↦ caffeineParams.k₆ *
      (evolve caffeineParams (rectPulseTraj 7.5) 7.5 (rectPulse 1e5 15) s).conc) :=
    continuous_const.mul (continuous_evolve_conc caffeineParams (rectPulseTraj 7.5) 7.5
      (locallyIntegrable_rectPulse 1e5 15))
  rw [h15_eq, evolve_idealEffect]
  have hlb := relaxFlow_mono_of_locallyIntegrable caffeine_pos_consts.2.1.le h75_nn
    (by norm_num : (7.5 : ℝ) ≤ 15) (continuous_const (y := (0.4 : ℝ) * 1.2315)).locallyIntegrable
    hcont2.locallyIntegrable
    fun s hs ↦ by
      rw [hconc_trans s, caffeineParams_k₆]
      exact mul_le_mul_of_nonneg_left (hconc_ge s hs) (by norm_num)
  rw [relaxFlow_const] at hlb
  rw [caffeineParams_k₂] at hlb ⊢
  have hexp075 : Real.exp (-0.1 * (15 - 7.5)) ≤ 4 / 7 := by
    rw [show (-0.1 : ℝ) * (15 - 7.5) = -(0.75 : ℝ) by norm_num, Real.exp_neg]
    have h := Real.add_one_le_exp (0.75 : ℝ)
    exact ((inv_le_inv₀ (Real.exp_pos (0.75 : ℝ)) (by norm_num : (0 : ℝ) < 1.75)).mpr
      (by linarith)).trans_eq (by norm_num)
  nlinarith

/-- Under `dailyRegimen` with `caffeineParams`, Day 2 alertness (`d = 1`) on `[735, 780]`
(covering both cup end at 12:15 and the daily peak near 12:50) strictly exceeds Day 1 alertness at
the corresponding offset. -/
theorem dailyRegimen_day2_peak_gt_day1_peak {τ : ℝ} (hτ : τ ∈ Set.Icc (720 + 15) (720 + 60)) :
    effect caffeineParams (evolve caffeineParams 0 0 dailyRegimen τ) <
      effect caffeineParams (evolve caffeineParams 0 0 dailyRegimen (minutesPerDay + τ)) := by
  have hτ_day : τ ∈ Set.Icc 0 minutesPerDay := by
    rw [minutesPerDay_eq]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsub := evolve_dailyRegimen_succ_sub (n := 0) (by norm_num) hτ_day
  rw [Nat.cast_zero, zero_mul, zero_add, zero_add, Nat.cast_one, one_mul,
    singleCupTraj_eq_rectPulse] at hsub
  let u : ℝ := minutesPerDay + τ - 720
  have hu : u ∈ Set.Icc (1455 : ℝ) 1500 := by
    dsimp [u]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨hc15, hn05_lb, hn05_ub, h05_ub, hn144, hn288⟩ := caffeine_exp_bounds
  have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
  have hk₂ : caffeineParams.k₂ = 0.1 := caffeineParams_k₂
  have hk₃ : caffeineParams.k₃ = 0.5 / 1440 := caffeineParams_k₃
  have hk₅ : caffeineParams.k₅ = 0.5 / 1440 := caffeineParams_k₅
  have hdiff3 : caffeineParams.k₁ - caffeineParams.k₃ = 119 / 72000 := by rw [hk₁, hk₃]; norm_num
  have he1_lb : (0.6 : ℝ) ^ 6 ≤ Real.exp (-caffeineParams.k₁ * (u - 15)) := by
    have h0 : Real.exp ((6 : ℕ) * (-0.5 : ℝ)) ≤ Real.exp (-caffeineParams.k₁ * (u - 15)) :=
      Real.exp_le_exp.mpr (by rw [hk₁]; norm_num; linarith [hu.2])
    have hpow : (0.6 : ℝ) ^ 6 ≤ (Real.exp (-0.5)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 6
    rw [Real.exp_nat_mul] at h0; exact hpow.trans h0
  have he2_ub : Real.exp (-caffeineParams.k₂ * (u - 15)) ≤ (1 / 4 : ℝ) ^ 4 := by
    have h0 : Real.exp (-caffeineParams.k₂ * (u - 15)) ≤ Real.exp ((4 : ℕ) * (-1.44 : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [hk₂]; norm_num; linarith [hu.1])
    have hpow : (Real.exp (-1.44)) ^ 4 ≤ (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [Real.exp_nat_mul] at h0; exact h0.trans hpow
  have hf_lb : (50 / 49 : ℝ) * (0.4 * 2.46) * ((0.6 : ℝ) ^ 6 - (1 / 4) ^ 4) ≤
      (rectPulseTraj u).idealEffect := by
    refine le_trans ?_ (rectPulseTraj_idealEffect_ge_of_ge_15 (by linarith [hu.1]))
    have hc_pos : 0 ≤ (50 / 49 : ℝ) * (0.4 * 2.46) := by norm_num
    have hmono := mul_le_mul_of_nonneg_left (sub_le_sub he1_lb he2_ub) hc_pos
    have hpos_diff : 0 ≤ Real.exp (-caffeineParams.k₁ * (u - 15)) -
        Real.exp (-caffeineParams.k₂ * (u - 15)) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by rw [hk₁, hk₂]; nlinarith [hu.1]))
    nlinarith [mul_le_mul_of_nonneg_right
      (show (50 / 49 : ℝ) * (0.4 * 2.46) ≤ (50 / 49) * (0.4 * (rectPulseTraj 15).conc) by
        linarith) hpos_diff]
  have he5_ub : Real.exp (-caffeineParams.k₅ * u) ≤ 0.6066 :=
    (Real.exp_le_exp.mpr (by rw [hk₅]; nlinarith [hu.1])).trans hn05_ub
  have he5_lb : (0.6 : ℝ) ^ 2 ≤ Real.exp (-caffeineParams.k₅ * u) := by
    have h0 : Real.exp ((2 : ℕ) * (-0.5 : ℝ)) ≤ Real.exp (-caffeineParams.k₅ * u) :=
      Real.exp_le_exp.mpr (by rw [hk₅]; norm_num; linarith [hu.2])
    have h05 : (0.6 : ℝ) ≤ Real.exp (-0.5) := by linarith
    rw [Real.exp_nat_mul] at h0
    exact (pow_le_pow_left₀ (by norm_num) h05 2).trans h0
  have he1_ub : Real.exp (-caffeineParams.k₁ * u) ≤ (1 / 4.15) ^ 2 :=
    (Real.exp_le_exp.mpr (by rw [hk₁]; nlinarith [hu.1])).trans hn288
  have heb_ub : -(rectPulseTraj u).baselineEffect ≤
      (13 / 228480 : ℝ) * (1500 * 0.6066 - ((0.6 : ℝ) ^ 2 - (1 / 4.15) ^ 2) / (119 / 72000)) := by
    refine (rectPulseTraj_neg_baselineEffect_le (by linarith [hu.1])).trans ?_
    rw [hdiff3, hk₃, caffeineParams_k₄]
    have hmul1 : u * Real.exp (-caffeineParams.k₅ * u) ≤ 1500 * 0.6066 :=
      mul_le_mul hu.2 he5_ub (Real.exp_pos _).le (by norm_num)
    nlinarith
  have hF := congrArg SubstanceState.idealEffect hsub
  have hE := congrArg SubstanceState.baselineEffect hsub
  rw [sub_idealEffect] at hF; rw [sub_baselineEffect] at hE
  simp only [effect_of_cHalf_top caffeineParams_cHalf]
  change _ < _ at *
  have hbound : -(rectPulseTraj u).baselineEffect < (rectPulseTraj u).idealEffect := by
    norm_num at hf_lb heb_ub; linarith
  linarith

/-- Under `dailyRegimen`, alertness strictly decreases day-over-day from Day 2 onward (`n ≥ 1`)
at every fixed within-day time `τ ∈ [0, 1440]`. -/
theorem dailyRegimen_effect_strictAnti_from_day2 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n + 1 < 28)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 minutesPerDay) :
    effect caffeineParams (evolve caffeineParams 0 0 dailyRegimen
        (((n + 1 : ℕ) : ℝ) * minutesPerDay + τ)) <
      effect caffeineParams
        (evolve caffeineParams 0 0 dailyRegimen ((n : ℝ) * minutesPerDay + τ)) := by
  have hsub := evolve_dailyRegimen_succ_sub hn2 hτ
  rw [singleCupTraj_eq_rectPulse] at hsub
  have hF := congrArg SubstanceState.idealEffect hsub
  have hE := congrArg SubstanceState.baselineEffect hsub
  rw [sub_idealEffect] at hF; rw [sub_baselineEffect] at hE
  have hu : 2160 ≤ ((n + 1 : ℕ) : ℝ) * minutesPerDay + τ - 720 := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn1
    rw [minutesPerDay_eq]; nlinarith [hτ.1]
  have hlt := rectPulseTraj_idealEffect_lt_neg_baselineEffect_of_ge_2160 hu
  simp only [effect_of_cHalf_top caffeineParams_cHalf]; linarith

/-- Specialization of `dailyRegimen_effect_strictAnti_from_day2` to post-cup times (such as
`τ = 735` or `τ = 770`). -/
theorem dailyRegimen_peak_strictAnti_from_day2 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n + 1 < 28) :
    effect caffeineParams (evolve caffeineParams 0 0 dailyRegimen
        (((n + 1 : ℕ) : ℝ) * minutesPerDay + 735)) <
      effect caffeineParams
        (evolve caffeineParams 0 0 dailyRegimen ((n : ℝ) * minutesPerDay + 735)) :=
  dailyRegimen_effect_strictAnti_from_day2 hn1 hn2
    (by rw [minutesPerDay_eq]; constructor <;> norm_num)

/-! ### 3. On-then-off regimen: hiatus withdrawal and washout -/

/-- During the two-week dosing phase (`t ≤ 14 * 1440 + 720`), `onThenOffRegimen` doubles the
trajectory of `dailyRegimen`. -/
theorem onThenOffRegimen_eq_two_mul_daily_prefix {t : ℝ} (ht : t ≤ 14 * minutesPerDay + 720) :
    evolve caffeineParams 0 0 onThenOffRegimen t =
      (2 : ℝ) • evolve caffeineParams 0 0 dailyRegimen t := by
  rw [evolve_onThenOffRegimen_eq, evolve_dailyRegimen_eq, Finset.smul_sum]
  refine Finset.sum_subset (Finset.range_mono (by norm_num)) fun d _ hd ↦ ?_
  have hd14 : (14 : ℝ) ≤ d := by exact_mod_cast (by simpa [Finset.mem_range] using hd : 14 ≤ d)
  rw [singleCupTraj_eq_zero_of_le_720 (by
    rw [minutesPerDay_eq] at ht ⊢; nlinarith), smul_zero]

private lemma onThenOff_mid_neg {t : ℝ} (ht1 : 14 * minutesPerDay + 720 ≤ t)
    (ht2 : t ≤ 15 * minutesPerDay) :
    ∑ d ∈ Finset.range 14, ((rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).idealEffect +
      (rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).baselineEffect) < 0 := by
  let g : ℕ → ℝ := fun d ↦ (rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).idealEffect +
    (rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).baselineEffect
  change ∑ d ∈ Finset.range 14, g d < 0
  have hsum14 : ∑ d ∈ Finset.range 14, g d =
      (∑ d ∈ Finset.range 9, g d) + g 9 + g 10 + g 11 + g 12 + g 13 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
  have h9_nonpos : ∑ d ∈ Finset.range 9, g d ≤ 0 := by
    refine Finset.sum_nonpos fun d hd ↦ ?_
    have hd8 : (d : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hu : 2160 ≤ t - (d : ℝ) * minutesPerDay - 720 := by
      rw [minutesPerDay_eq] at ht1 ⊢; nlinarith
    dsimp only [g]
    linarith [rectPulseTraj_idealEffect_lt_neg_baselineEffect_of_ge_2160 hu]
  rw [hsum14]
  obtain ⟨hc15, hn05_lb, _, _, _, hn288⟩ := caffeine_exp_bounds
  have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
  have hk₃ : caffeineParams.k₃ = 0.5 / 1440 := caffeineParams_k₃
  have hk₅ : caffeineParams.k₅ = 0.5 / 1440 := caffeineParams_k₅
  have hdiff3 : caffeineParams.k₁ - caffeineParams.k₃ = 119 / 72000 := by rw [hk₁, hk₃]; norm_num
  have hdiff5 : caffeineParams.k₁ - caffeineParams.k₅ = 119 / 72000 := by rw [hk₁, hk₅]; norm_num
  have hF_ub : ∀ m : ℕ, 1 ≤ m → ∀ d : ℕ, (m : ℝ) * 1440 ≤ t - (d : ℝ) * minutesPerDay - 720 →
      (rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).idealEffect ≤
        (52 / 49) * ((1 / 4.15 : ℝ) ^ 2) ^ m := fun m hm d hd ↦ by
    have hu0 : 0 ≤ t - (d : ℝ) * minutesPerDay - 720 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    refine (rectPulseTraj_idealEffect_le_exp hu0).trans ?_
    have hexp : Real.exp (-caffeineParams.k₁ * (t - (d : ℝ) * minutesPerDay - 720)) ≤
        Real.exp ((m : ℝ) * (-2.88 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_; rw [hk₁]; nlinarith
    have hm_mul : Real.exp ((m : ℝ) * (-2.88 : ℝ)) = (Real.exp (-2.88)) ^ m := by
      rw [← Real.exp_nat_mul]
    rw [hm_mul] at hexp
    exact mul_le_mul_of_nonneg_left (hexp.trans (pow_le_pow_left₀ (Real.exp_pos _).le hn288 m))
      (by norm_num)
  have hEb_lb : ∀ (d k : ℕ), d ≤ 12 → 15 - d ≤ k →
      ((1 / 9600 : ℝ) * ((25 / 119) * 2.46) * (((14 - d : ℕ) : ℝ) * 1440 - 15 - 72000 / 119)) *
        (0.6065 : ℝ) ^ k ≤ -(rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).baselineEffect := by
    intro d k hd12 hdk
    let u : ℝ := t - (d : ℝ) * minutesPerDay - 720
    have hdu_lo : ((14 - d : ℕ) : ℝ) * 1440 ≤ u := by
      have hcast : ((14 - d : ℕ) : ℝ) = 14 - d := by exact_mod_cast Nat.cast_sub (by omega)
      rw [minutesPerDay_eq] at ht1
      dsimp only [u]; rw [minutesPerDay_eq, hcast]; linarith
    have hdu_hi : u - 15 ≤ (k : ℝ) * 1440 := by
      have hdk_r : (15 : ℝ) ≤ d + k := by exact_mod_cast (by omega : 15 ≤ d + k)
      rw [minutesPerDay_eq] at ht2
      dsimp only [u]; rw [minutesPerDay_eq]; nlinarith
    have hu15 : 15 ≤ u := by
      have : (2 : ℝ) ≤ ((14 - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 14 - d)
      nlinarith
    refine le_trans ?_ (rectPulseTraj_neg_baselineEffect_ge_of_ge_15 hu15)
    have hc_lo : (1 / 9600 : ℝ) * ((25 / 119) * 2.46) ≤ caffeineParams.k₃ * caffeineParams.k₄ *
        (caffeineParams.k₅ * (rectPulseTraj 15).conc /
          (caffeineParams.k₁ - caffeineParams.k₅)) := by
      rw [hdiff5, hk₃, caffeineParams_k₄, hk₅]; nlinarith
    have he5_lb : (0.6065 : ℝ) ^ k ≤ Real.exp (-caffeineParams.k₅ * (u - 15)) := by
      have h0 : Real.exp ((k : ℝ) * (-0.5 : ℝ)) ≤ Real.exp (-caffeineParams.k₅ * (u - 15)) :=
        Real.exp_le_exp.mpr (by rw [hk₅]; linarith)
      rw [Real.exp_nat_mul] at h0
      exact (pow_le_pow_left₀ (by norm_num) hn05_lb k).trans h0
    have hbr_ge : ((14 - d : ℕ) : ℝ) * 1440 - 15 - 72000 / 119 ≤
        (u - 15) - (1 - Real.exp (-(caffeineParams.k₁ - caffeineParams.k₃) * (u - 15))) /
          (caffeineParams.k₁ - caffeineParams.k₃) := by
      rw [hdiff3]; linarith [Real.exp_pos (-(119 / 72000 : ℝ) * (u - 15))]
    have hbr_eq : ((u - 15) - (1 - Real.exp (-(caffeineParams.k₁ - caffeineParams.k₃) * (u - 15))) /
          (caffeineParams.k₁ - caffeineParams.k₃)) * Real.exp (-caffeineParams.k₅ * (u - 15)) =
        (u - 15) * Real.exp (-caffeineParams.k₅ * (u - 15)) -
          (Real.exp (-caffeineParams.k₅ * (u - 15)) - Real.exp (-caffeineParams.k₁ * (u - 15))) /
            (caffeineParams.k₁ - caffeineParams.k₃) := by
      have he : Real.exp (-(caffeineParams.k₁ - caffeineParams.k₃) * (u - 15)) *
          Real.exp (-caffeineParams.k₅ * (u - 15)) = Real.exp (-caffeineParams.k₁ * (u - 15)) := by
        rw [← Real.exp_add]; congr 1; rw [hk₃, hk₅]; ring
      rw [sub_mul, div_mul_eq_mul_div, one_sub_mul, ← he]
    have hpos_br : 0 ≤ ((14 - d : ℕ) : ℝ) * 1440 - 15 - 72000 / 119 := by
      have : (2 : ℝ) ≤ ((14 - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 14 - d)
      nlinarith
    have h1 := mul_le_mul hbr_ge he5_lb (pow_nonneg (by norm_num) k) (by linarith)
    rw [hbr_eq] at h1
    have hpos_c : 0 ≤ (1 / 9600 : ℝ) * ((25 / 119) * 2.46) := by norm_num
    have h1_nn : 0 ≤ (u - 15) * Real.exp (-caffeineParams.k₅ * (u - 15)) -
        (Real.exp (-caffeineParams.k₅ * (u - 15)) - Real.exp (-caffeineParams.k₁ * (u - 15))) /
          (caffeineParams.k₁ - caffeineParams.k₃) :=
      (mul_nonneg hpos_br (pow_nonneg (by norm_num) k)).trans h1
    exact ((mul_le_mul_of_nonneg_left h1 hpos_c).trans
      (mul_le_mul_of_nonneg_right hc_lo h1_nn)).trans_eq' (by ring)
  dsimp only [g] at h9_nonpos ⊢
  rw [minutesPerDay_eq] at ht1 ht2 ⊢
  have hf13 : (rectPulseTraj (t - (13 : ℕ) * minutesPerDay - 720)).idealEffect ≤
      (52 / 49) * (1 / 4.15 : ℝ) ^ 2 := by
    rw [minutesPerDay_eq]; simpa using hF_ub 1 le_rfl 13 (by norm_num; linarith)
  have hf12 := hF_ub 2 (by norm_num) 12 (by norm_num; linarith)
  have hf11 := hF_ub 2 (by norm_num) 11 (by norm_num; linarith)
  have hf10 := hF_ub 2 (by norm_num) 10 (by norm_num; linarith)
  have hf9 := hF_ub 2 (by norm_num) 9 (by norm_num; linarith)
  have heb13 : (rectPulseTraj (t - (13 : ℕ) * minutesPerDay - 720)).baselineEffect ≤ 0 := by
    rw [← singleCupTraj_eq_rectPulse]
    exact (singleCupTraj_nonneg _).2.2.2
  have heb12 := hEb_lb 12 3 (by norm_num) (by norm_num)
  have heb11 := hEb_lb 11 4 (by norm_num) (by norm_num)
  have heb10 := hEb_lb 10 5 (by norm_num) (by norm_num)
  have heb9 := hEb_lb 9 6 (by norm_num) (by norm_num)
  norm_num at h9_nonpos heb13 hf13 hf12 hf11 hf10 hf9 heb12 heb11 heb10 heb9 ⊢
  linarith

/-- For all `t ≥ 14 * 1440 + 720` (from noon on the first skipped day onward), alertness under
`onThenOffRegimen` remains strictly negative (`< 0`). -/
theorem onThenOffRegimen_effect_neg_during_hiatus {t : ℝ} (ht : 14 * minutesPerDay + 720 ≤ t) :
    effect caffeineParams (evolve caffeineParams 0 0 onThenOffRegimen t) < 0 := by
  rw [evolve_onThenOffRegimen_eq, effect_of_cHalf_top caffeineParams_cHalf, sum_idealEffect,
    sum_baselineEffect, ← Finset.sum_add_distrib]
  have hsum_eq : ∑ d ∈ Finset.range 14,
      (((2 : ℝ) • singleCupTraj (t - (d : ℝ) * minutesPerDay)).baselineEffect +
        ((2 : ℝ) • singleCupTraj (t - (d : ℝ) * minutesPerDay)).idealEffect) =
      2 * ∑ d ∈ Finset.range 14,
        ((rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).idealEffect +
          (rectPulseTraj (t - (d : ℝ) * minutesPerDay - 720)).baselineEffect) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_idealEffect, smul_baselineEffect, singleCupTraj_eq_rectPulse]; ring
  rw [hsum_eq]
  refine mul_neg_of_pos_of_neg (by norm_num) ?_
  rcases le_or_gt (15 * minutesPerDay) t with h15 | h15
  · simpa using Finset.sum_lt_sum_of_nonempty (⟨0, by norm_num⟩ : (Finset.range 14).Nonempty)
      (g := fun _ ↦ (0 : ℝ)) fun d hd ↦ by
      have hd13 : (d : ℝ) ≤ 13 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hu : 2160 ≤ t - (d : ℝ) * minutesPerDay - 720 := by
        rw [minutesPerDay_eq] at h15 ⊢; nlinarith
      have hlt := rectPulseTraj_idealEffect_lt_neg_baselineEffect_of_ge_2160 hu
      rw [minutesPerDay_eq] at hlt; linarith
  · exact onThenOff_mid_neg ht h15.le

/-- After two-week cessation (`t₁ = 14 * 1440`), `onThenOffRegimen` eventually produces
withdrawal (`< 0`). -/
theorem onThenOffRegimen_eventually_withdrawal :
    ∃ T ≥ 14 * minutesPerDay,
      ∀ t ≥ T, effect caffeineParams (evolve caffeineParams 0 0 onThenOffRegimen t) < 0 := by
  refine caffeineParams_eventually_withdrawal (14 * minutesPerDay)
    (13 * minutesPerDay + 720) (13 * minutesPerDay + 735) (2e5 / 15) onThenOffRegimen
    (by rw [minutesPerDay_eq]; norm_num) (by rw [minutesPerDay_eq]; norm_num)
    (by norm_num) (by rw [minutesPerDay_eq]; norm_num) (by norm_num)
    locallyIntegrable_onThenOffRegimen
    (fun s _ ↦ Finset.sum_nonneg fun d _ ↦ singleDayDose_nonneg (by norm_num) d s)
    (fun s hs ↦ ?_) (fun t ht ↦ ?_)
  · rw [onThenOffRegimen_apply, Finset.sum_eq_single 13]
    · rw [singleDayDose_of_mem ⟨hs.1.le, hs.2.le⟩]
    · intro d hd hne
      rw [singleDayDose_of_not_mem]
      intro hm
      have hd12 : (d : ℝ) ≤ 12 := by
        have := Finset.mem_range.mp hd; exact_mod_cast (by omega : d ≤ 12)
      rw [minutesPerDay_eq] at hs hm; nlinarith [hs.1, hm.2]
    · intro h; simp at h
  · rw [onThenOffRegimen_apply, Finset.sum_eq_zero]
    intro d hd
    have hd13 : (d : ℝ) ≤ 13 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    exact singleDayDose_of_not_mem (fun hm ↦ by
      have hm2 := hm.2; rw [minutesPerDay_eq] at ht hm2; nlinarith)

/-- Asymptotically (`t → ∞`), `onThenOffRegimen` washes out back to baseline `0`. -/
theorem onThenOffRegimen_washout :
    Tendsto (fun t ↦ effect caffeineParams (evolve caffeineParams 0 0 onThenOffRegimen t))
      atTop (𝓝 0) := by
  let t₁ : ℝ := 14 * minutesPerDay
  let x₁ : SubstanceState := evolve caffeineParams 0 0 onThenOffRegimen t₁
  have hflow : ∀ᶠ t in atTop, evolve caffeineParams 0 0 onThenOffRegimen t =
      evolve caffeineParams x₁ t₁ 0 t := by
    filter_upwards [eventually_ge_atTop t₁] with t ht
    rw [← evolve_trans caffeineParams 0 0 t₁ t locallyIntegrable_onThenOffRegimen]
    refine evolve_congr caffeineParams x₁ fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    change onThenOffRegimen s = 0
    rw [onThenOffRegimen_apply, Finset.sum_eq_zero]
    intro d hd
    have hd13 : (d : ℝ) ≤ 13 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    exact singleDayDose_of_not_mem (fun hm ↦ by
      have hm2 := hm.2; dsimp [t₁] at hs; rw [minutesPerDay_eq] at hm2; nlinarith [hs.1])
  obtain ⟨hk₁, hk₂, hk₃, _, hk₅, _, _⟩ := caffeine_pos_consts
  have hlim := (tendsto_evolve_zero_dose caffeineParams x₁ t₁ hk₁ hk₂ hk₃ hk₅).2.2.2.2
  rw [caffeineParams_baseline₀] at hlim
  exact hlim.congr' (hflow.mono fun t ht ↦ congrArg (effect caffeineParams) ht.symm)

/-- Alertness at any hiatus time `t ≥ 14 * 1440 + 720` under `onThenOffRegimen` is strictly less
than its Day 1 peak at `t = 735`. -/
theorem onThenOffRegimen_peak_after_cessation_lt {t : ℝ} (ht : 14 * minutesPerDay + 720 ≤ t) :
    effect caffeineParams (evolve caffeineParams 0 0 onThenOffRegimen t) <
      effect caffeineParams (evolve caffeineParams 0 0 onThenOffRegimen (720 + 15)) := by
  have hneg := onThenOffRegimen_effect_neg_during_hiatus ht
  have hpos : 0 < effect caffeineParams
      (evolve caffeineParams 0 0 onThenOffRegimen (720 + 15)) := by
    rw [evolve_onThenOffRegimen_eq, effect_of_cHalf_top caffeineParams_cHalf, sum_idealEffect,
      sum_baselineEffect, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp only [Nat.cast_zero, zero_mul, sub_zero, smul_idealEffect, smul_baselineEffect,
        singleCupTraj_eq_rectPulse, show (720 : ℝ) + 15 - 720 = 15 by norm_num]
      have hf15 := rectPulseTraj_idealEffect_15_gt
      have heb15 : -(rectPulseTraj 15).baselineEffect ≤ (13 / 228480 : ℝ) * 15 := by
        refine (rectPulseTraj_neg_baselineEffect_le (by norm_num)).trans ?_
        rw [caffeineParams_k₃, caffeineParams_k₄, caffeineParams_k₁]
        have hdiff3 : (0.002 : ℝ) - 0.5 / 1440 = 119 / 72000 := by norm_num
        rw [hdiff3]
        have he5 : Real.exp (-caffeineParams.k₅ * 15) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [caffeineParams_k₅]; norm_num)
        have he_diff : 0 ≤ Real.exp (-caffeineParams.k₅ * 15) - Real.exp (-(0.002 : ℝ) * 15) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by rw [caffeineParams_k₅]; norm_num))
        nlinarith
      linarith
    · intro d _ hd0
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
      rw [smul_idealEffect, singleCupTraj_eq_zero_of_le_720 (by rw [minutesPerDay_eq]; nlinarith),
        zero_idealEffect, mul_zero]
    · simp
    · intro d _ hd0
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
      rw [smul_baselineEffect,
        singleCupTraj_eq_zero_of_le_720 (by rw [minutesPerDay_eq]; nlinarith),
        zero_baselineEffect, mul_zero]
    · simp
  exact hneg.trans hpos

/-! ### 4. Weekday-only regimen: weekend recovery and Monday peak advantage -/

private lemma rectPulseTraj_neg_baselineEffect_strictAnti_of_ge_4320 :
    StrictAntiOn (fun u ↦ -(rectPulseTraj u).baselineEffect) (Set.Ici 4320) := by
  let φ : ℝ → ℝ := fun u ↦ -(rectPulseTraj u).baselineEffect
  have hφ : φ = relaxFlow caffeineParams.k₃ 0 0
      (fun s ↦ caffeineParams.k₄ * (rectPulseTraj s).concMem) := by
    ext u
    have hsub := baseline₀_sub_evolve_baselineEffect caffeineParams 0 0 u (rectPulse 1e5 15)
      (locallyIntegrable_rectPulse 1e5 15)
    rw [caffeineParams_baseline₀, zero_baselineEffect, sub_zero, zero_sub,
      ← rectPulseTraj_apply u] at hsub
    change φ u = _ at hsub; rw [hsub]
    refine relaxFlow_congr fun s _ ↦ ?_; rw [rectPulseTraj_apply]
  have hcont : Continuous (fun s ↦ caffeineParams.k₄ * (rectPulseTraj s).concMem) := by
    simp_rw [rectPulseTraj_apply]
    exact continuous_const.mul (continuous_evolve_concMem caffeineParams 0 0
      (locallyIntegrable_rectPulse 1e5 15))
  refine strictAntiOn_of_deriv_neg (convex_Ici 4320) ?_ fun u hu ↦ ?_
  · change ContinuousOn φ (Ici 4320); rw [hφ]
    exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_relaxFlow_of_continuous hcont t).continuousAt).continuousOn
  · rw [interior_Ici, Set.mem_Ioi] at hu
    have hu15 : (15 : ℝ) ≤ u := by linarith
    have hu4320 : (4320 : ℝ) ≤ u := by linarith
    have hd : HasDerivAt φ
        (caffeineParams.k₃ * (caffeineParams.k₄ * (rectPulseTraj u).concMem - φ u)) u := by
      rw [hφ]; exact hasDerivAt_relaxFlow_of_continuous hcont u
    rw [hd.deriv]
    obtain ⟨hc15, _, _, _, _, _⟩ := caffeine_exp_bounds
    have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
    have hk₃ : caffeineParams.k₃ = 0.5 / 1440 := caffeineParams_k₃
    have hk₄ : caffeineParams.k₄ = 0.3 := caffeineParams_k₄
    have hk₅ : caffeineParams.k₅ = 0.5 / 1440 := caffeineParams_k₅
    have hdiff3 : caffeineParams.k₁ - caffeineParams.k₃ = 119 / 72000 := by rw [hk₁, hk₃]; norm_num
    have hdiff5 : caffeineParams.k₁ - caffeineParams.k₅ = 119 / 72000 := by rw [hk₁, hk₅]; norm_num
    have hcm_ub : caffeineParams.k₄ * (rectPulseTraj u).concMem ≤
        (0.3 * 65 / 119) * Real.exp (-caffeineParams.k₅ * u) := by
      refine (mul_le_mul_of_nonneg_left (rectPulseTraj_concMem_le (by linarith))
        (by rw [hk₄]; norm_num)).trans ?_
      rw [hk₄]; have := Real.exp_pos (-caffeineParams.k₁ * u); nlinarith
    have hc_lo : (1 / 9600 : ℝ) * ((25 / 119) * 2.46) ≤ caffeineParams.k₃ * caffeineParams.k₄ *
        (caffeineParams.k₅ * (rectPulseTraj 15).conc /
          (caffeineParams.k₁ - caffeineParams.k₅)) := by
      rw [hdiff5, hk₃, hk₄, hk₅]; nlinarith
    have hφ_lb : ((1 / 9600 : ℝ) * ((25 / 119) * 2.46) * (4305 - 72000 / 119)) *
        Real.exp (-caffeineParams.k₅ * u) ≤ φ u := by
      have he_le : Real.exp (-caffeineParams.k₅ * u) ≤ Real.exp (-caffeineParams.k₅ * (u - 15)) :=
        Real.exp_le_exp.mpr (by rw [hk₅]; linarith)
      have hbr_ge1 : (4305 - 72000 / 119 : ℝ) * Real.exp (-caffeineParams.k₅ * u) ≤
          (4305 - 72000 / 119 : ℝ) * Real.exp (-caffeineParams.k₅ * (u - 15)) :=
        mul_le_mul_of_nonneg_left he_le (by norm_num)
      have hbr_ge2 : (4305 - 72000 / 119 : ℝ) * Real.exp (-caffeineParams.k₅ * (u - 15)) ≤
          (u - 15) * Real.exp (-caffeineParams.k₅ * (u - 15)) -
            (Real.exp (-caffeineParams.k₅ * (u - 15)) - Real.exp (-caffeineParams.k₁ * (u - 15))) /
              (caffeineParams.k₁ - caffeineParams.k₃) := by
        rw [hdiff3]
        have he1_pos := Real.exp_pos (-caffeineParams.k₁ * (u - 15))
        have he5_pos := Real.exp_pos (-caffeineParams.k₅ * (u - 15))
        nlinarith
      have hbr_ge := hbr_ge1.trans hbr_ge2
      have hbr_nn : 0 ≤ (4305 - 72000 / 119 : ℝ) * Real.exp (-caffeineParams.k₅ * u) :=
        mul_nonneg (by norm_num) (Real.exp_pos _).le
      have hpos_c : 0 ≤ (1 / 9600 : ℝ) * ((25 / 119) * 2.46) := by norm_num
      have hmul := (mul_le_mul_of_nonneg_left hbr_ge hpos_c).trans
        (mul_le_mul_of_nonneg_right hc_lo (hbr_nn.trans hbr_ge))
      have hge := rectPulseTraj_neg_baselineEffect_ge_of_ge_15 hu15
      change _ ≤ φ u at hge
      nlinarith
    have he5_pos := Real.exp_pos (-caffeineParams.k₅ * u)
    rw [hk₄]; exact mul_neg_of_pos_of_neg caffeine_pos_consts.2.2.1 (by
      dsimp only [φ] at hφ_lb ⊢; rw [hk₅] at hcm_ub hφ_lb he5_pos; nlinarith)

private lemma rectPulseTraj_neg_baselineEffect_day15_le (m : ℕ) :
    -(rectPulseTraj ((m : ℝ) * 1440 + 15)).baselineEffect ≤
      (13 / 228480 : ℝ) * (((m : ℝ) * 1440 + 15) * (0.6066 : ℝ) ^ m -
        ((0.6065 : ℝ) ^ m * (1 - 15 / 2880) - (1 / 4.15 : ℝ) ^ (2 * m)) / (119 / 72000)) := by
  obtain ⟨_, hn05_lb, hn05_ub, _, _, hn288⟩ := caffeine_exp_bounds
  have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
  have hk₃ : caffeineParams.k₃ = 0.5 / 1440 := caffeineParams_k₃
  have hk₅ : caffeineParams.k₅ = 0.5 / 1440 := caffeineParams_k₅
  have hdiff3 : caffeineParams.k₁ - caffeineParams.k₃ = 119 / 72000 := by rw [hk₁, hk₃]; norm_num
  let u : ℝ := (m : ℝ) * 1440 + 15
  have he5_split : Real.exp (-caffeineParams.k₅ * u) =
      (Real.exp (-0.5)) ^ m * Real.exp (-15 / 2880) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [hk₅]; dsimp only [u]; ring
  have he5_15_le : Real.exp (-15 / 2880 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have he5_15_ge : 1 - 15 / 2880 ≤ Real.exp (-15 / 2880 : ℝ) := by
    linarith [Real.add_one_le_exp (-15 / 2880 : ℝ)]
  have he5_ub : Real.exp (-caffeineParams.k₅ * u) ≤ (0.6066 : ℝ) ^ m := by
    rw [he5_split]
    exact (mul_le_of_le_one_right (pow_nonneg (Real.exp_pos _).le m) he5_15_le).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le hn05_ub m)
  have he5_lb : (0.6065 : ℝ) ^ m * (1 - 15 / 2880) ≤ Real.exp (-caffeineParams.k₅ * u) := by
    rw [he5_split]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hn05_lb m) he5_15_ge
      (by norm_num) (pow_nonneg (Real.exp_pos _).le m)
  have he1_ub : Real.exp (-caffeineParams.k₁ * u) ≤ (1 / 4.15 : ℝ) ^ (2 * m) := by
    have h0 : Real.exp (-caffeineParams.k₁ * u) ≤ Real.exp ((m : ℝ) * (-2.88 : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [hk₁]; dsimp only [u]; linarith)
    rw [Real.exp_nat_mul] at h0
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hn288 m
    rw [← pow_mul] at hpow; exact h0.trans hpow
  refine (rectPulseTraj_neg_baselineEffect_le (by positivity)).trans ?_
  rw [hdiff3, hk₃, caffeineParams_k₄]
  have hmul : u * Real.exp (-caffeineParams.k₅ * u) ≤ u * (0.6066 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_left he5_ub (by positivity)
  nlinarith

private lemma rectPulseTraj_neg_baselineEffect_day15_ge {m : ℕ} (hm : 1 ≤ m) (hm2 : m ≤ 25) :
    (1 / 9600 : ℝ) * ((25 / 119) * 2.46) *
        ((m : ℝ) * 1440 * (0.6065 : ℝ) ^ m - (0.6066 : ℝ) ^ m / (119 / 72000)) ≤
      -(rectPulseTraj ((m : ℝ) * 1440 + 15)).baselineEffect := by
  obtain ⟨hc15, hn05_lb, hn05_ub, _, _, _⟩ := caffeine_exp_bounds
  have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
  have hk₃ : caffeineParams.k₃ = 0.5 / 1440 := caffeineParams_k₃
  have hk₅ : caffeineParams.k₅ = 0.5 / 1440 := caffeineParams_k₅
  have hdiff3 : caffeineParams.k₁ - caffeineParams.k₃ = 119 / 72000 := by rw [hk₁, hk₃]; norm_num
  have hdiff5 : caffeineParams.k₁ - caffeineParams.k₅ = 119 / 72000 := by rw [hk₁, hk₅]; norm_num
  have hu15 : (15 : ℝ) ≤ (m : ℝ) * 1440 + 15 := by
    linarith [show (0 : ℝ) ≤ (m : ℝ) * 1440 by positivity]
  refine le_trans ?_ (rectPulseTraj_neg_baselineEffect_ge_of_ge_15 hu15)
  have he5_eq : Real.exp (-caffeineParams.k₅ * ((m : ℝ) * 1440 + 15 - 15)) =
      (Real.exp (-0.5)) ^ m := by
    rw [add_sub_cancel_right, ← Real.exp_nat_mul]; congr 1; rw [hk₅]; ring
  have he5_lb : (0.6065 : ℝ) ^ m ≤ Real.exp (-caffeineParams.k₅ * ((m : ℝ) * 1440 + 15 - 15)) := by
    rw [he5_eq]; exact pow_le_pow_left₀ (by norm_num) hn05_lb m
  have he5_ub : Real.exp (-caffeineParams.k₅ * ((m : ℝ) * 1440 + 15 - 15)) ≤ (0.6066 : ℝ) ^ m := by
    rw [he5_eq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hn05_ub m
  have hc_lo : (1 / 9600 : ℝ) * ((25 / 119) * 2.46) ≤ caffeineParams.k₃ * caffeineParams.k₄ *
      (caffeineParams.k₅ * (rectPulseTraj 15).conc / (caffeineParams.k₁ - caffeineParams.k₅)) := by
    rw [hdiff5, hk₃, caffeineParams_k₄, hk₅]; nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbr_ge : (m : ℝ) * 1440 * (0.6065 : ℝ) ^ m - (0.6066 : ℝ) ^ m / (119 / 72000) ≤
      ((m : ℝ) * 1440 + 15 - 15) * Real.exp (-caffeineParams.k₅ * ((m : ℝ) * 1440 + 15 - 15)) -
        (Real.exp (-caffeineParams.k₅ * ((m : ℝ) * 1440 + 15 - 15)) -
          Real.exp (-caffeineParams.k₁ * ((m : ℝ) * 1440 + 15 - 15))) /
          (caffeineParams.k₁ - caffeineParams.k₃) := by
    rw [hdiff3]
    have hmul : (m : ℝ) * 1440 * (0.6065 : ℝ) ^ m ≤ ((m : ℝ) * 1440 + 15 - 15) *
        Real.exp (-caffeineParams.k₅ * ((m : ℝ) * 1440 + 15 - 15)) := by
      rw [add_sub_cancel_right]; rw [add_sub_cancel_right] at he5_lb
      exact mul_le_mul_of_nonneg_left he5_lb (by positivity)
    have he1_pos := Real.exp_pos (-caffeineParams.k₁ * ((m : ℝ) * 1440 + 15 - 15))
    nlinarith
  have hbr_nn : 0 ≤ (m : ℝ) * 1440 * (0.6065 : ℝ) ^ m - (0.6066 : ℝ) ^ m / (119 / 72000) := by
    have hpow : (0.6066 : ℝ) ^ m ≤ (1.0002 : ℝ) ^ m * (0.6065 : ℝ) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h25 : (1.0002 : ℝ) ^ m ≤ (1.0002 : ℝ) ^ 25 := pow_le_pow_right₀ (by norm_num) hm2
    have h2 : (0.6066 : ℝ) ^ m ≤ 2 * (0.6065 : ℝ) ^ m :=
      hpow.trans (mul_le_mul_of_nonneg_right (h25.trans (by norm_num)) (pow_nonneg (by norm_num) m))
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 0.6065) m]
  have hpos_c : 0 ≤ (1 / 9600 : ℝ) * ((25 / 119) * 2.46) := by norm_num
  exact (mul_le_mul_of_nonneg_left hbr_ge hpos_c).trans
    (mul_le_mul_of_nonneg_right hc_lo (hbr_nn.trans hbr_ge))

private lemma sum_range_seven (m : ℕ) (g : ℕ → ℝ) :
    ∑ d ∈ Finset.range (7 * m), g d =
      ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range 7, g (7 * j + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (n := m)]

private lemma sum_filter_mod7_lt_5 (m : ℕ) (g : ℕ → ℝ) :
    ∑ d ∈ (Finset.range (7 * m)).filter (fun d ↦ d % 7 < 5), g d =
      ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range 5, g (7 * j + r) := by
  rw [Finset.sum_filter, sum_range_seven]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_range_succ (n := 6), Finset.sum_range_succ (n := 5),
    Finset.sum_range_succ (n := 4), Finset.sum_range_succ (n := 3),
    Finset.sum_range_succ (n := 2), Finset.sum_range_succ (n := 1),
    Finset.sum_range_one]
  simp only [Nat.add_zero, Nat.mul_add_mod_self_left, Nat.mul_mod_right]
  norm_num
  rw [Finset.sum_range_succ (n := 4), Finset.sum_range_succ (n := 3),
    Finset.sum_range_succ (n := 2), Finset.sum_range_succ (n := 1), Finset.sum_range_one]
  simp only [Nat.add_zero]

private lemma weekdayRegimen_week_diff_neg (k : ℕ) (hk : k < 3) :
    ∑ r ∈ Finset.range 5,
        (0.4 : ℝ) * (-(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect) <
      (-(rectPulseTraj (((7 * k + 2 : ℕ) : ℝ) * 1440 + 15)).baselineEffect +
        -(rectPulseTraj (((7 * k + 1 : ℕ) : ℝ) * 1440 + 15)).baselineEffect) - 0.0005 := by
  have hub := fun r (hr : r < 5) ↦ rectPulseTraj_neg_baselineEffect_day15_le (7 * k + 7 - r)
  have hlb1 := rectPulseTraj_neg_baselineEffect_day15_ge (m := 7 * k + 1) (by omega) (by omega)
  have hlb2 := rectPulseTraj_neg_baselineEffect_day15_ge (m := 7 * k + 2) (by omega) (by omega)
  have hsum_ub : ∑ r ∈ Finset.range 5,
      (0.4 : ℝ) * (-(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect) ≤
      ∑ r ∈ Finset.range 5, (0.4 : ℝ) * ((13 / 228480 : ℝ) *
        ((((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15) * (0.6066 : ℝ) ^ (7 * k + 7 - r) -
          ((0.6065 : ℝ) ^ (7 * k + 7 - r) * (1 - 15 / 2880) -
            (1 / 4.15 : ℝ) ^ (2 * (7 * k + 7 - r))) / (119 / 72000))) :=
    Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hub r (Finset.mem_range.mp hr))
      (by norm_num)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> (
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum_ub ⊢
    norm_num at hsum_ub hlb1 hlb2 ⊢; linarith)

/-- Across each weekend (`w < 3`), baseline alertness under `weekdayRegimen` strictly recovers
from Friday (`d = 7 * w + 4`) to the following Monday (`d = 7 * (w + 1)`). -/
theorem weekdayRegimen_weekend_baseline_recovery {w : ℕ} (hw : w < 3) :
    (evolve caffeineParams 0 0 weekdayRegimen
        (((7 * w + 4 : ℕ) : ℝ) * minutesPerDay + 735)).baselineEffect <
      (evolve caffeineParams 0 0 weekdayRegimen
        (((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735)).baselineEffect := by
  let tF : ℝ := ((7 * w + 4 : ℕ) : ℝ) * minutesPerDay + 735
  let tM : ℝ := ((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735
  let S := (Finset.range 28).filter (fun d ↦ d % 7 < 5)
  let Sprev := (Finset.range (7 * w)).filter (fun d ↦ d % 7 < 5)
  let Sw : Finset ℕ := {7 * w, 7 * w + 1, 7 * w + 2, 7 * w + 3, 7 * w + 4}
  let SF : Finset ℕ := Sprev ∪ Sw
  let SM : Finset ℕ := Sprev ∪ insert (7 * (w + 1)) Sw
  have hSF_sub : SF ⊆ S := fun d hd ↦ by
    simp only [SF, Sprev, Sw, S, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases hd with h | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega⟩
  have hSM_sub : SM ⊆ S := fun d hd ↦ by
    simp only [SM, Sprev, Sw, S, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases hd with h | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega⟩
  have hF_eq : (evolve caffeineParams 0 0 weekdayRegimen tF).baselineEffect =
      ∑ d ∈ SF, (1.4 : ℝ) *
        (rectPulseTraj (tF - (d : ℝ) * minutesPerDay - 720)).baselineEffect := by
    rw [evolve_weekdayRegimen_eq, sum_baselineEffect]
    have hzero : ∀ d ∈ S, d ∉ SF →
        ((1.4 : ℝ) • singleCupTraj (tF - (d : ℝ) * minutesPerDay)).baselineEffect = 0 := by
      intro d hd hnot
      have hdS : d < 28 ∧ d % 7 < 5 := by simpa [S] using hd
      have hd_ge : 7 * (w + 1) ≤ d := by
        simp only [SF, Sprev, Sw, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton] at hnot
        omega
      have hle : tF - (d : ℝ) * minutesPerDay ≤ 720 := by
        have h1 : (7 : ℝ) * (w + 1) ≤ d := by exact_mod_cast hd_ge
        dsimp [tF]; push_cast; nlinarith
      rw [singleCupTraj_eq_zero_of_le_720 hle, smul_zero, zero_baselineEffect]
    rw [← Finset.sum_subset hSF_sub hzero]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_baselineEffect, singleCupTraj_eq_rectPulse]
  have hM_eq : (evolve caffeineParams 0 0 weekdayRegimen tM).baselineEffect =
      ∑ d ∈ SM, (1.4 : ℝ) *
        (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect := by
    rw [evolve_weekdayRegimen_eq, sum_baselineEffect]
    have hzero : ∀ d ∈ S, d ∉ SM →
        ((1.4 : ℝ) • singleCupTraj (tM - (d : ℝ) * minutesPerDay)).baselineEffect = 0 := by
      intro d hd hnot
      have hdS : d < 28 ∧ d % 7 < 5 := by simpa [S] using hd
      have hd_ge : 7 * (w + 1) + 1 ≤ d := by
        simp only [SM, Sprev, Sw, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton] at hnot
        omega
      have hle : tM - (d : ℝ) * minutesPerDay ≤ 720 := by
        have h1 : (7 : ℝ) * (w + 1) + 1 ≤ d := by exact_mod_cast hd_ge
        dsimp [tM]; push_cast; nlinarith
      rw [singleCupTraj_eq_zero_of_le_720 hle, smul_zero, zero_baselineEffect]
    rw [← Finset.sum_subset hSM_sub hzero]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_baselineEffect, singleCupTraj_eq_rectPulse]
  have hdisjF : Disjoint Sprev Sw := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
    simp only [Sprev, Sw, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    omega
  have hdisjM : Disjoint Sprev (insert (7 * (w + 1)) Sw) :=
    Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Sprev, Sw, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      omega
  have hprev_le : ∑ d ∈ Sprev,
      (1.4 : ℝ) * (rectPulseTraj (tF - (d : ℝ) * minutesPerDay - 720)).baselineEffect ≤
      ∑ d ∈ Sprev,
        (1.4 : ℝ) * (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_lt : d < 7 * w ∧ d % 7 < 5 := by simpa [Sprev] using hd
    have hd_le : d ≤ 7 * w - 3 := by omega
    have huF : 4320 ≤ tF - (d : ℝ) * minutesPerDay - 720 := by
      have h1 : (d : ℝ) + 3 ≤ 7 * w := by exact_mod_cast (by omega : d + 3 ≤ 7 * w)
      dsimp [tF]; push_cast; nlinarith
    have huM : 4320 ≤ tM - (d : ℝ) * minutesPerDay - 720 := by
      dsimp [tF, tM] at huF ⊢; push_cast at huF ⊢; linarith
    have hFM : tF - (d : ℝ) * minutesPerDay - 720 < tM - (d : ℝ) * minutesPerDay - 720 := by
      dsimp [tF, tM]; push_cast; linarith
    have hlt := rectPulseTraj_neg_baselineEffect_strictAnti_of_ge_4320 huF huM hFM
    nlinarith
  have hcur_lt : ∑ d ∈ Sw,
      (1.4 : ℝ) * (rectPulseTraj (tF - (d : ℝ) * minutesPerDay - 720)).baselineEffect <
      ∑ d ∈ insert (7 * (w + 1)) Sw,
        (1.4 : ℝ) * (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect := by
    have hnot : 7 * (w + 1) ∉ Sw := by
      simp only [Sw, Finset.mem_insert, Finset.mem_singleton]; omega
    have hSw : ∀ f : ℕ → ℝ, ∑ d ∈ Sw, f d =
        f (7 * w) + (f (7 * w + 1) + (f (7 * w + 2) + (f (7 * w + 3) + f (7 * w + 4)))) := by
      intro f; dsimp [Sw]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [Finset.sum_insert hnot, hSw, hSw]
    have hsubF : ∀ k : ℕ, k ≤ 4 → tF - ((7 * w + k : ℕ) : ℝ) * minutesPerDay - 720 =
        ((4 - k : ℕ) : ℝ) * 1440 + 15 := fun k hk ↦ by
      dsimp [tF]; rw [Nat.cast_sub hk]; push_cast; ring
    have hsubM : ∀ k : ℕ, k ≤ 7 → tM - ((7 * w + k : ℕ) : ℝ) * minutesPerDay - 720 =
        ((7 - k : ℕ) : ℝ) * 1440 + 15 := fun k hk ↦ by
      dsimp [tM]; rw [Nat.cast_sub hk]; push_cast; ring
    have h7eq : tM - ((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay - 720 = 15 := by
      dsimp [tM]; push_cast; ring
    have hF0 : tF - ((7 * w : ℕ) : ℝ) * minutesPerDay - 720 = (4 : ℝ) * 1440 + 15 := by
      dsimp [tF]; push_cast; ring
    have hM0 : tM - ((7 * w : ℕ) : ℝ) * minutesPerDay - 720 = (7 : ℝ) * 1440 + 15 := by
      dsimp [tM]; push_cast; ring
    rw [h7eq, hF0, hsubF 1 (by norm_num), hsubF 2 (by norm_num),
      hsubF 3 (by norm_num), hsubF 4 (by norm_num), hM0,
      hsubM 1 (by norm_num), hsubM 2 (by norm_num), hsubM 3 (by norm_num), hsubM 4 (by norm_num)]
    have hub7 := rectPulseTraj_neg_baselineEffect_day15_le 7
    have hub6 := rectPulseTraj_neg_baselineEffect_day15_le 6
    have hub5 := rectPulseTraj_neg_baselineEffect_day15_le 5
    have hlb2 := rectPulseTraj_neg_baselineEffect_day15_ge (m := 2) (by norm_num) (by norm_num)
    have hlb1 := rectPulseTraj_neg_baselineEffect_day15_ge (m := 1) (by norm_num) (by norm_num)
    norm_num at hub7 hub6 hub5 hlb2 hlb1
    linarith
  rw [hF_eq, hM_eq, Finset.sum_union hdisjF, Finset.sum_union hdisjM]
  linarith

/-- On Mondays of Weeks 2, 3, and 4 (`w < 3`, `d = 7 * (w + 1)`), `weekdayRegimen` maintains a
strictly higher baseline alertness than `dailyRegimen`. -/
theorem weekdayRegimen_monday_baseline_gt_daily {w : ℕ} (hw : w < 3) :
    (evolve caffeineParams 0 0 dailyRegimen
        (((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735)).baselineEffect <
      (evolve caffeineParams 0 0 weekdayRegimen
        (((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735)).baselineEffect := by
  let tM : ℝ := ((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735
  let N := 7 * (w + 1)
  have hN_lt : N < 28 := by omega
  have hd_eq : (evolve caffeineParams 0 0 dailyRegimen tM).baselineEffect =
      (∑ d ∈ Finset.range N, (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect) +
        (rectPulseTraj 15).baselineEffect := by
    rw [evolve_dailyRegimen_prefix hN_lt (by rw [minutesPerDay_eq]; constructor <;> norm_num),
      sum_baselineEffect, Finset.sum_range_succ]
    have h15 : (singleCupTraj (tM - (N : ℝ) * minutesPerDay)).baselineEffect =
        (rectPulseTraj 15).baselineEffect := by
      rw [singleCupTraj_eq_rectPulse]; congr 2; dsimp [tM, N]; push_cast; ring
    rw [h15]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by rw [singleCupTraj_eq_rectPulse]
  have hw_eq : (evolve caffeineParams 0 0 weekdayRegimen tM).baselineEffect =
      (∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
        (1.4 : ℝ) * (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect) +
        1.4 * (rectPulseTraj 15).baselineEffect := by
    rw [evolve_weekdayRegimen_eq, sum_baselineEffect]
    let S := (Finset.range 28).filter (fun d ↦ d % 7 < 5)
    let S1 := insert N ((Finset.range N).filter (fun d ↦ d % 7 < 5))
    have hsub : S1 ⊆ S := fun d hd ↦ by
      simp only [S1, S, N, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hd ⊢
      rcases hd with rfl | h <;> refine ⟨by omega, by omega⟩
    have hzero : ∀ d ∈ S, d ∉ S1 →
        ((1.4 : ℝ) • singleCupTraj (tM - (d : ℝ) * minutesPerDay)).baselineEffect = 0 := by
      intro d hd hnot
      have hd_ge : N + 1 ≤ d := by
        simp only [S1, S, N, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hd hnot
        omega
      have hle : tM - (d : ℝ) * minutesPerDay ≤ 720 := by
        have h1 : ((N + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd_ge
        dsimp [tM, N] at *; push_cast at *; nlinarith
      rw [singleCupTraj_eq_zero_of_le_720 hle, smul_zero, zero_baselineEffect]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert (by simp)]
    have h15 : ((1.4 : ℝ) • singleCupTraj (tM - (N : ℝ) * minutesPerDay)).baselineEffect =
        1.4 * (rectPulseTraj 15).baselineEffect := by
      rw [smul_baselineEffect, singleCupTraj_eq_rectPulse]
      congr 3; dsimp [tM, N]; push_cast; ring
    rw [h15, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by
      rw [smul_baselineEffect, singleCupTraj_eq_rectPulse]
  have h15_bound : -(rectPulseTraj 15).baselineEffect ≤ (13 / 228480 : ℝ) * 15 := by
    refine (rectPulseTraj_neg_baselineEffect_le (by norm_num)).trans ?_
    rw [caffeineParams_k₃, caffeineParams_k₄, caffeineParams_k₁]
    have hdiff3 : (0.002 : ℝ) - 0.5 / 1440 = 119 / 72000 := by norm_num
    rw [hdiff3]
    have he5 : Real.exp (-caffeineParams.k₅ * 15) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [caffeineParams_k₅]; norm_num)
    have he_diff : 0 ≤ Real.exp (-caffeineParams.k₅ * 15) - Real.exp (-(0.002 : ℝ) * 15) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by rw [caffeineParams_k₅]; norm_num))
    nlinarith
  have hdiff_weeks : ∑ d ∈ Finset.range N,
      -(rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect -
      ∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
        1.4 * -(rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect >
      0.0005 * ((w + 1 : ℕ) : ℝ) := by
    dsimp [N]
    rw [sum_range_seven, sum_filter_mod7_lt_5, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range (w + 1),
        (0.0005 : ℝ) < (∑ r ∈ Finset.range 7,
          -(rectPulseTraj (tM - ((7 * j + r : ℕ) : ℝ) * minutesPerDay - 720)).baselineEffect) -
          (∑ r ∈ Finset.range 5, (1.4 : ℝ) *
            -(rectPulseTraj (tM - ((7 * j + r : ℕ) : ℝ) *
              minutesPerDay - 720)).baselineEffect) := by
      intro j hj
      have hjw : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let k : ℕ := w - j
      have hkw : k < 3 := by dsimp [k]; omega
      have harg : ∀ r ≤ 6, tM - ((7 * j + r : ℕ) : ℝ) * minutesPerDay - 720 =
          ((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15 := fun r hr ↦ by
        have hk_eq : 7 * (w + 1) - (7 * j + r) = 7 * k + 7 - r := by dsimp [k]; omega
        have hcast : ((7 * k + 7 - r : ℕ) : ℝ) = (7 * (w + 1) : ℕ) - (7 * j + r : ℕ) := by
          rw [← hk_eq]; exact_mod_cast Nat.cast_sub (by omega)
        dsimp [tM]; rw [hcast]; push_cast; ring
      have hsum7 : ∑ r ∈ Finset.range 7,
          -(rectPulseTraj (tM - ((7 * j + r : ℕ) : ℝ) * minutesPerDay - 720)).baselineEffect =
          (∑ r ∈ Finset.range 5,
            -(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect) +
          (-(rectPulseTraj (((7 * k + 2 : ℕ) : ℝ) * 1440 + 15)).baselineEffect +
            -(rectPulseTraj (((7 * k + 1 : ℕ) : ℝ) * 1440 + 15)).baselineEffect) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h5 : tM - ((7 * j + 5 : ℕ) : ℝ) * minutesPerDay - 720 =
            ((7 * k + 2 : ℕ) : ℝ) * 1440 + 15 := by
          rw [harg 5 (by norm_num), show 7 * k + 7 - 5 = 7 * k + 2 by omega]
        have h6 : tM - ((7 * j + 6 : ℕ) : ℝ) * minutesPerDay - 720 =
            ((7 * k + 1 : ℕ) : ℝ) * 1440 + 15 := by
          rw [harg 6 (by norm_num), show 7 * k + 7 - 6 = 7 * k + 1 by omega]
        rw [h5, h6]
        have hcongr : ∑ r ∈ Finset.range 5,
            -(rectPulseTraj (tM - ((7 * j + r : ℕ) : ℝ) * minutesPerDay - 720)).baselineEffect =
            ∑ r ∈ Finset.range 5,
              -(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect :=
          Finset.sum_congr rfl fun r hr ↦ by rw [harg r (by have := Finset.mem_range.mp hr; omega)]
        rw [hcongr]; ring
      have hsum5 : ∑ r ∈ Finset.range 5, (1.4 : ℝ) *
          -(rectPulseTraj (tM - ((7 * j + r : ℕ) : ℝ) * minutesPerDay - 720)).baselineEffect =
          ∑ r ∈ Finset.range 5, (1.4 : ℝ) *
            -(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect :=
        Finset.sum_congr rfl fun r hr ↦ by rw [harg r (by have := Finset.mem_range.mp hr; omega)]
      rw [hsum7, hsum5]
      have hdif5 : (∑ r ∈ Finset.range 5,
          -(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect) -
          ∑ r ∈ Finset.range 5, (1.4 : ℝ) *
            -(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect =
          -(∑ r ∈ Finset.range 5, (0.4 : ℝ) *
            -(rectPulseTraj (((7 * k + 7 - r : ℕ) : ℝ) * 1440 + 15)).baselineEffect) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hwk := weekdayRegimen_week_diff_neg k hkw
      linarith
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos w)⟩ hterm
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hlt
  have hw1 : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos w
  rw [hd_eq, hw_eq]
  have h15_neg : -(13 / 228480 : ℝ) * 15 ≤ (rectPulseTraj 15).baselineEffect := by linarith
  have hdiff_pos : 0.0005 < (∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
      1.4 * (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect) -
      ∑ d ∈ Finset.range N,
        (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect := by
    have heq1 : (∑ d ∈ Finset.range N,
        -(rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect) =
        -(∑ d ∈ Finset.range N,
          (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect) :=
      by simp [Finset.sum_neg_distrib]
    have heq2 : (∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
        1.4 * -(rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect) =
        -(∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
          1.4 * (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).baselineEffect) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [heq1, heq2] at hdiff_weeks; nlinarith
  linarith

/-- On Mondays of Weeks 2, 3, and 4 (`w < 3`, `d = 7 * (w + 1)`), `weekdayRegimen` delivers
strictly greater peak alertness than `dailyRegimen`. -/
theorem weekdayRegimen_monday_peak_gt_daily {w : ℕ} (hw : w < 3) :
    effect caffeineParams (evolve caffeineParams 0 0 dailyRegimen
        (((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735)) <
      effect caffeineParams (evolve caffeineParams 0 0 weekdayRegimen
        (((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735)) := by
  have heb_lt := weekdayRegimen_monday_baseline_gt_daily hw
  let tM : ℝ := ((7 * (w + 1) : ℕ) : ℝ) * minutesPerDay + 735
  let N := 7 * (w + 1)
  have hN_lt : N < 28 := by omega
  have hF_daily : (evolve caffeineParams 0 0 dailyRegimen tM).idealEffect =
      (∑ d ∈ Finset.range N, (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect) +
        (rectPulseTraj 15).idealEffect := by
    rw [evolve_dailyRegimen_prefix hN_lt (by rw [minutesPerDay_eq]; constructor <;> norm_num),
      sum_idealEffect, Finset.sum_range_succ]
    have h15 : (singleCupTraj (tM - (N : ℝ) * minutesPerDay)).idealEffect =
        (rectPulseTraj 15).idealEffect := by
      rw [singleCupTraj_eq_rectPulse]; congr 2; dsimp [tM, N]; push_cast; ring
    rw [h15]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ by rw [singleCupTraj_eq_rectPulse]
  have hF_wk : (evolve caffeineParams 0 0 weekdayRegimen tM).idealEffect =
      (∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
        (1.4 : ℝ) * (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect) +
        1.4 * (rectPulseTraj 15).idealEffect := by
    rw [evolve_weekdayRegimen_eq, sum_idealEffect]
    let S := (Finset.range 28).filter (fun d ↦ d % 7 < 5)
    let S1 := insert N ((Finset.range N).filter (fun d ↦ d % 7 < 5))
    have hsub : S1 ⊆ S := fun d hd ↦ by
      simp only [S1, S, N, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hd ⊢
      rcases hd with rfl | h <;> refine ⟨by omega, by omega⟩
    have hzero : ∀ d ∈ S, d ∉ S1 →
        ((1.4 : ℝ) • singleCupTraj (tM - (d : ℝ) * minutesPerDay)).idealEffect = 0 := by
      intro d hd hnot
      have hd_ge : N + 1 ≤ d := by
        simp only [S1, S, N, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hd hnot
        omega
      have hle : tM - (d : ℝ) * minutesPerDay ≤ 720 := by
        have h1 : ((N + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd_ge
        dsimp [tM, N] at *; push_cast at *; nlinarith
      rw [singleCupTraj_eq_zero_of_le_720 hle, smul_zero, zero_idealEffect]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert (by simp)]
    have h15 : ((1.4 : ℝ) • singleCupTraj (tM - (N : ℝ) * minutesPerDay)).idealEffect =
        1.4 * (rectPulseTraj 15).idealEffect := by
      rw [smul_idealEffect, singleCupTraj_eq_rectPulse]
      congr 3; dsimp [tM, N]; push_cast; ring
    rw [h15, add_comm]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ by
      rw [smul_idealEffect, singleCupTraj_eq_rectPulse]
  have hF_wk_ge : ∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
      (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect ≤
      ∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
        (1.4 : ℝ) * (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect := by
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hnn : 0 ≤ (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect := by
      rw [← singleCupTraj_eq_rectPulse]; exact (singleCupTraj_nonneg _).2.2.1
    linarith
  have hF_split : ∑ d ∈ Finset.range N,
      (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect =
      (∑ d ∈ (Finset.range N).filter (fun d ↦ d % 7 < 5),
        (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect) +
      (∑ d ∈ (Finset.range N).filter (fun d ↦ ¬ d % 7 < 5),
        (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun d ↦ d % 7 < 5) _).symm
  obtain ⟨_, _, _, _, _, hn288⟩ := caffeine_exp_bounds
  have hk₁ : caffeineParams.k₁ = 0.002 := caffeineParams_k₁
  have hF_m : ∀ (m : ℕ), 1 ≤ m → ∀ d : ℕ, d + m ≤ N →
      (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect ≤
        (52 / 49) * ((1 / 4.15 : ℝ) ^ 2) ^ m := fun m hm d hdm ↦ by
    have hle : (m : ℝ) * 1440 ≤ tM - (d : ℝ) * minutesPerDay - 720 := by
      have h1 : (d : ℝ) + m ≤ N := by exact_mod_cast hdm
      dsimp [tM, N] at *; push_cast at *; nlinarith
    have hnonneg : 0 ≤ tM - (d : ℝ) * minutesPerDay - 720 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    refine (rectPulseTraj_idealEffect_le_exp hnonneg).trans ?_
    have hexp : Real.exp (-caffeineParams.k₁ * (tM - (d : ℝ) * minutesPerDay - 720)) ≤
        (Real.exp (-2.88)) ^ m := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; rw [hk₁]; nlinarith
    exact mul_le_mul_of_nonneg_left (hexp.trans (pow_le_pow_left₀ (Real.exp_pos _).le hn288 m))
      (by norm_num)
  have hF_end_ub : ∑ d ∈ (Finset.range N).filter (fun d ↦ ¬ d % 7 < 5),
      (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect ≤ (0.08 : ℝ) := by
    let Snot := (Finset.range N).filter (fun d ↦ ¬ d % 7 < 5)
    have hN1_mem : N - 1 ∈ Snot := by
      simp only [Snot, N, Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase Snot _ hN1_mem]
    have h1 : (rectPulseTraj (tM - ((N - 1 : ℕ) : ℝ) * minutesPerDay - 720)).idealEffect ≤
        (52 / 49) * (1 / 4.15 : ℝ) ^ 2 := by
      simpa using hF_m 1 le_rfl (N - 1) (by omega)
    have h2 : ∑ d ∈ Snot.erase (N - 1),
        (rectPulseTraj (tM - (d : ℝ) * minutesPerDay - 720)).idealEffect ≤
        ((Snot.erase (N - 1)).card : ℝ) * ((52 / 49) * ((1 / 4.15 : ℝ) ^ 2) ^ 2) :=
      (Finset.sum_le_sum fun d hd ↦ by
        have hd_mem := Finset.mem_of_mem_erase hd
        have hd_ne : d ≠ N - 1 := Finset.ne_of_mem_erase hd
        simp only [Snot, N, Finset.mem_filter, Finset.mem_range] at hd_mem
        exact hF_m 2 (by norm_num) d (by omega)).trans (by simp)
    have hcard : (Snot.erase (N - 1)).card ≤ 5 := by
      have hSnot_card : Snot.card ≤ 6 := by
        have hsub : Snot ⊆ (Finset.range 21).filter (fun d ↦ ¬ d % 7 < 5) := fun d hd ↦ by
          simp only [Snot, N, Finset.mem_filter, Finset.mem_range] at hd ⊢
          exact ⟨by omega, hd.2⟩
        exact (Finset.card_le_card hsub).trans (by decide)
      have := Finset.card_erase_lt_of_mem hN1_mem
      omega
    have hcard_r : ((Snot.erase (N - 1)).card : ℝ) ≤ 5 := by exact_mod_cast hcard
    have hpos2 : 0 ≤ (52 / 49 : ℝ) * ((1 / 4.15 : ℝ) ^ 2) ^ 2 := by positivity
    have hnum : (52 / 49 : ℝ) * (1 / 4.15 : ℝ) ^ 2 +
        5 * ((52 / 49) * ((1 / 4.15 : ℝ) ^ 2) ^ 2) ≤ 0.08 := by norm_num
    nlinarith
  have hf15 := rectPulseTraj_idealEffect_15_gt
  have hF_lt : (evolve caffeineParams 0 0 dailyRegimen tM).idealEffect <
      (evolve caffeineParams 0 0 weekdayRegimen tM).idealEffect := by
    rw [hF_daily, hF_wk, hF_split]
    linarith
  simp only [effect_of_cHalf_top caffeineParams_cHalf]
  change _ < _ at heb_lt
  linarith

end Papers.arxiv_2403_10709
