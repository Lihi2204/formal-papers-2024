/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Ivanov, Sergiy Shelyag, "Explicit
   Periodic Solutions in a Delay Differential Equation", arXiv:2402.08197,
   https://arxiv.org/abs/2402.08197. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_08197.Defs
public import Papers.arxiv_2402_08197.StepMethod

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothed Slowly Oscillating Periodic Solutions

Smoothed periodic solutions (`δ > 0`): `baseDrive`, `smoothedPiece`, Lipschitz bound, `stepSol`
matching, `C¹` periodicity, slow oscillation, and asymptotic stability.

## Main declarations

* `Papers.arxiv_2402_08197.smoothedFirstZero`, `Papers.arxiv_2402_08197.smoothedFirstZero_def`,
  `Papers.arxiv_2402_08197.smoothedFirstZero_apply`, `Papers.arxiv_2402_08197.baseDrive`,
  `Papers.arxiv_2402_08197.baseDrive_def`, `Papers.arxiv_2402_08197.baseDrive_apply`,
  `Papers.arxiv_2402_08197.baseDrive_of_le`, `Papers.arxiv_2402_08197.baseDrive_of_ge`,
  `Papers.arxiv_2402_08197.baseDrive_of_mem_Icc_rise`,
  `Papers.arxiv_2402_08197.baseDrive_of_mem_Icc_top`,
  `Papers.arxiv_2402_08197.baseDrive_of_mem_Icc_fall`,
  `Papers.arxiv_2402_08197.continuous_baseDrive`,
  `Papers.arxiv_2402_08197.abs_baseDrive_le_one`,
  `Papers.arxiv_2402_08197.baseDrive_monotoneOn`,
  `Papers.arxiv_2402_08197.baseDrive_antitoneOn`,
  `Papers.arxiv_2402_08197.integral_abs_baseDrive_sub_le`,
  `Papers.arxiv_2402_08197.smoothedPiece`, `Papers.arxiv_2402_08197.smoothedPiece_def`,
  `Papers.arxiv_2402_08197.smoothedPiece_apply`,
  `Papers.arxiv_2402_08197.continuous_smoothedPiece`,
  `Papers.arxiv_2402_08197.SmoothedShapeAdmissible`,
  `Papers.arxiv_2402_08197.smoothedShapeAdmissible_def`,
  `Papers.arxiv_2402_08197.smoothedShapeAdmissible_iff`,
  `Papers.arxiv_2402_08197.smoothedShapeAdmissible_of_fixedShapeAdmissible`,
  `Papers.arxiv_2402_08197.smoothedPiece_eq_left`,
  `Papers.arxiv_2402_08197.smoothedPiece_ge_delta_left`,
  `Papers.arxiv_2402_08197.smoothedPiece_eq_right`,
  `Papers.arxiv_2402_08197.smoothedPiece_le_neg_delta`,
  `Papers.arxiv_2402_08197.smoothedPiece_at_period`,
  `Papers.arxiv_2402_08197.smoothedPiece_ge_delta_right`,
  `Papers.arxiv_2402_08197.fDelta_ext_eq_baseDrive`,
  `Papers.arxiv_2402_08197.stepSol_eq_smoothedPiece_on_Icc`,
  `Papers.arxiv_2402_08197.smoothedPiece_lipschitz`,
  `Papers.arxiv_2402_08197.smoothedPeriodic`, `Papers.arxiv_2402_08197.smoothedPeriodic_def`,
  `Papers.arxiv_2402_08197.smoothedPeriodic_apply`,
  `Papers.arxiv_2402_08197.smoothedFixedPeriodicSol`,
  `Papers.arxiv_2402_08197.smoothedFixedPeriodicSol_def`,
  `Papers.arxiv_2402_08197.smoothedFixedPeriodicSol_apply`,
  `Papers.arxiv_2402_08197.smoothedPeriodic_eq_smoothedPiece_of_mem_Icc`,
  `Papers.arxiv_2402_08197.isC1PeriodicDDESol_smoothedPeriodic`,
  `Papers.arxiv_2402_08197.isSlowlyOscillating_smoothedPeriodic`,
  `Papers.arxiv_2402_08197.isAsymptoticallyStablePeriodicSol_smoothedPeriodic`,
  `Papers.arxiv_2402_08197.exists_smoothedFixedPeriodicSol`.

## Source correspondence

* `main.tex` (`arXiv:2402.08197`), Subsection `\label{Smooth}`
  (212--261): smoothed periodic construction and Theorem `\label{Thm2}` (`δ ∈ (0, δ₀)`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2402_08197
open Filter Set intervalIntegral
open MeasureTheory (volume)
open scoped Topology

/-! ### 1. Smoothed First Zero and Normalized Drive `baseDrive` -/
section BaseDrive

/-- Smoothed first positive zero `t₁'(δ, h) = (h + (a₁ - a₂) / 4 * δ) / a₁`. -/
noncomputable def smoothedFirstZero (a₁ a₂ δ h : ℝ) : ℝ := (h + (a₁ - a₂) / 4 * δ) / a₁
/-- Definitional unfolding of `smoothedFirstZero`. -/
theorem smoothedFirstZero_def (a₁ a₂ δ : ℝ) : smoothedFirstZero a₁ a₂ δ =
    fun h ↦ (h + (a₁ - a₂) / 4 * δ) / a₁ := by unfold smoothedFirstZero; rfl
/-- Pointwise evaluation of `smoothedFirstZero`. -/
theorem smoothedFirstZero_apply (a₁ a₂ δ h : ℝ) : smoothedFirstZero a₁ a₂ δ h =
    (h + (a₁ - a₂) / 4 * δ) / a₁ := by unfold smoothedFirstZero; rfl
/-- Normalized continuous smoothed drive switching between `-1` and `1`. -/
noncomputable def baseDrive (δ a₁ u : ℝ) : ℝ :=
  if u ≤ 1 - δ / a₁ then -1 else if u ≤ 1 + δ / a₁ then (a₁ / δ) * (u - 1)
  else if u ≤ 3 - δ / a₁ then 1 else if u ≤ 3 + δ / a₁ then -(a₁ / δ) * (u - 3) else -1
/-- Definitional unfolding of `baseDrive`. -/
theorem baseDrive_def (δ a₁ : ℝ) : baseDrive δ a₁ = fun u ↦ if u ≤ 1 - δ / a₁ then -1
    else if u ≤ 1 + δ / a₁ then (a₁ / δ) * (u - 1) else if u ≤ 3 - δ / a₁ then 1
    else if u ≤ 3 + δ / a₁ then -(a₁ / δ) * (u - 3) else -1 := by unfold baseDrive; rfl
/-- Pointwise evaluation of `baseDrive`. -/
theorem baseDrive_apply (δ a₁ u : ℝ) : baseDrive δ a₁ u = if u ≤ 1 - δ / a₁ then -1
    else if u ≤ 1 + δ / a₁ then (a₁ / δ) * (u - 1) else if u ≤ 3 - δ / a₁ then 1
    else if u ≤ 3 + δ / a₁ then -(a₁ / δ) * (u - 3) else -1 := by unfold baseDrive; rfl
private noncomputable def unitRamp (δ a₁ u : ℝ) : ℝ :=
  max 0 (min 2 ((a₁ / δ) * (u - (1 - δ / a₁))))
private lemma unitRamp_of_le {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hu : u ≤ 1 - δ / a₁) :
    unitRamp δ a₁ u = 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (div_pos ha₁ hδ).le (sub_nonpos.mpr hu)
  rw [unitRamp, min_eq_right (h.trans (by norm_num)), max_eq_left h]
private lemma unitRamp_of_mem_Icc {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁)
    (hu : u ∈ Icc (1 - δ / a₁) (1 + δ / a₁)) :
    unitRamp δ a₁ u = (a₁ / δ) * (u - (1 - δ / a₁)) := by
  have h2 : (a₁ / δ) * (u - (1 - δ / a₁)) ≤ 2 := (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hu.2 _) (div_pos ha₁ hδ).le).trans_eq (by field_simp; ring)
  rw [unitRamp, min_eq_right h2, max_eq_right (mul_nonneg (div_pos ha₁ hδ).le (sub_nonneg.mpr
    hu.1))]
private lemma unitRamp_of_ge {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hu : 1 + δ / a₁ ≤ u) :
    unitRamp δ a₁ u = 2 := by
  have h2 : (2 : ℝ) ≤ (a₁ / δ) * (u - (1 - δ / a₁)) := (by field_simp; ring : (2 : ℝ) = (a₁ / δ) *
    ((1 + δ / a₁) - (1 - δ / a₁))).trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hu _)
    (div_pos ha₁ hδ).le)
  rw [unitRamp, min_eq_left h2, max_eq_right (by norm_num)]
private lemma unitRamp_mem_Icc {δ a₁ : ℝ} (u : ℝ) : unitRamp δ a₁ u ∈ Icc 0 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private lemma unitRamp_mono {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) : Monotone (unitRamp δ a₁) :=
  fun _ _ _ ↦ by unfold unitRamp; gcongr
private lemma continuous_unitRamp (δ a₁ : ℝ) : Continuous (unitRamp δ a₁) :=
  continuous_const.max (continuous_const.min (continuous_const.mul (continuous_sub_right _)))
private lemma baseDrive_eq_unitRamp {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (u : ℝ) : baseDrive δ a₁ u = unitRamp δ a₁ u - unitRamp δ a₁ (u - 2) - 1 := by
  have := (div_lt_one ha₁).mpr hδa; rw [baseDrive_apply]; split_ifs with h1 h2 h3 h4
  · rw [unitRamp_of_le hδ ha₁ h1, unitRamp_of_le hδ ha₁ (by linarith)]; ring
  · rw [unitRamp_of_mem_Icc hδ ha₁ ⟨by linarith, h2⟩, unitRamp_of_le hδ ha₁ (by linarith)]
    field_simp; ring
  · rw [unitRamp_of_ge hδ ha₁ (by linarith), unitRamp_of_le hδ ha₁ (by linarith)]; ring
  · rw [unitRamp_of_ge hδ ha₁ (by linarith), unitRamp_of_mem_Icc hδ ha₁
      ⟨by linarith, by linarith⟩]; field_simp; ring
  · rw [unitRamp_of_ge hδ ha₁ (by linarith), unitRamp_of_ge hδ ha₁ (by linarith)]; ring
/-- On `(-∞, 1 - δ / a₁]`, `baseDrive` equals `-1`. -/
theorem baseDrive_of_le {δ a₁ u : ℝ} (hu : u ≤ 1 - δ / a₁) : baseDrive δ a₁ u = -1 :=
  (baseDrive_apply δ a₁ u).trans (ite_eq_left_iff.mpr fun h ↦ absurd hu h)
/-- On `[1 - δ / a₁, 1 + δ / a₁]`, `baseDrive` rises linearly as `(a₁ / δ) * (u - 1)`. -/
theorem baseDrive_of_mem_Icc_rise {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hu : u ∈ Icc (1 - δ / a₁) (1 + δ / a₁)) : baseDrive δ a₁ u = (a₁ / δ) * (u - 1) := by
  rw [baseDrive_eq_unitRamp hδ ha₁ hδa, unitRamp_of_mem_Icc hδ ha₁ hu,
    unitRamp_of_le hδ ha₁ (by linarith [(div_lt_one ha₁).mpr hδa, hu.2])]; field_simp; ring
/-- On `[1 + δ / a₁, 3 - δ / a₁]`, `baseDrive` equals `1`. -/
theorem baseDrive_of_mem_Icc_top {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hu : u ∈ Icc (1 + δ / a₁) (3 - δ / a₁)) : baseDrive δ a₁ u = 1 := by
  rw [baseDrive_eq_unitRamp hδ ha₁ hδa, unitRamp_of_ge hδ ha₁ hu.1,
    unitRamp_of_le hδ ha₁ (by linarith [hu.2])]; ring
/-- On `[3 - δ / a₁, 3 + δ / a₁]`, `baseDrive` falls linearly as `-(a₁ / δ) * (u - 3)`. -/
theorem baseDrive_of_mem_Icc_fall {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hu : u ∈ Icc (3 - δ / a₁) (3 + δ / a₁)) : baseDrive δ a₁ u = -(a₁ / δ) * (u - 3) := by
  have := (div_lt_one ha₁).mpr hδa; rw [baseDrive_eq_unitRamp hδ ha₁ hδa, unitRamp_of_ge hδ ha₁
    (by linarith [hu.1]), unitRamp_of_mem_Icc hδ ha₁ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  field_simp; ring
/-- On `[3 + δ / a₁, ∞)`, `baseDrive` equals `-1`. -/
theorem baseDrive_of_ge {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hu : 3 + δ / a₁ ≤ u) : baseDrive δ a₁ u = -1 := by
  have := (div_lt_one ha₁).mpr hδa; rw [baseDrive_eq_unitRamp hδ ha₁ hδa,
    unitRamp_of_ge hδ ha₁ (by linarith), unitRamp_of_ge hδ ha₁ (by linarith)]; ring
/-- `baseDrive δ a₁` is continuous on `ℝ` whenever `0 < δ < a₁`. -/
theorem continuous_baseDrive {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁) :
    Continuous (baseDrive δ a₁) := (funext (baseDrive_eq_unitRamp hδ ha₁ hδa) : baseDrive δ a₁ =
  _).symm ▸ (((continuous_unitRamp δ a₁).sub ((continuous_unitRamp δ a₁).comp
  (continuous_sub_right 2))).sub continuous_const)
/-- `|baseDrive δ a₁ u| ≤ 1` whenever `0 < δ < a₁`. -/
theorem abs_baseDrive_le_one {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁) (u : ℝ) :
    |baseDrive δ a₁ u| ≤ 1 := by
  rw [baseDrive_eq_unitRamp hδ ha₁ hδa]; have := unitRamp_mono hδ ha₁ (by linarith : u - 2 ≤ u)
  exact abs_le.mpr ⟨by linarith, by linarith [(unitRamp_mem_Icc (δ := δ) (a₁ := a₁) u).2,
    (unitRamp_mem_Icc (δ := δ) (a₁ := a₁) (u - 2)).1]⟩
/-- `baseDrive δ a₁` is nondecreasing on `(-∞, 2]` whenever `0 < δ < a₁`. -/
theorem baseDrive_monotoneOn {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁) :
    MonotoneOn (baseDrive δ a₁) (Iic 2) := fun u hu v hv huv ↦ by
  have := (div_lt_one ha₁).mpr hδa; simp only [baseDrive_eq_unitRamp hδ ha₁ hδa]
  rw [unitRamp_of_le hδ ha₁ (u := u - 2) (by linarith [mem_Iic.mp hu]), unitRamp_of_le hδ ha₁
    (u := v - 2) (by linarith [mem_Iic.mp hv])]; linarith [unitRamp_mono hδ ha₁ huv]
/-- `baseDrive δ a₁` is nonincreasing on `[2, ∞)` whenever `0 < δ < a₁`. -/
theorem baseDrive_antitoneOn {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁) :
    AntitoneOn (baseDrive δ a₁) (Ici 2) := fun u hu v hv huv ↦ by
  have := (div_lt_one ha₁).mpr hδa; simp only [baseDrive_eq_unitRamp hδ ha₁ hδa]
  rw [unitRamp_of_ge hδ ha₁ (u := u) (by linarith [mem_Ici.mp hu]),
    unitRamp_of_ge hδ ha₁ (u := v) (by linarith [mem_Ici.mp hv])]
  linarith [unitRamp_mono hδ ha₁ (sub_le_sub_right huv 2)]
private lemma baseDrive_nonneg_1_3 {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hu : u ∈ Icc 1 3) : 0 ≤ baseDrive δ a₁ u := by
  have := div_pos ha₁ hδ; have := (div_lt_one ha₁).mpr hδa; have := div_pos hδ ha₁
  rw [baseDrive_apply]; split_ifs <;> nlinarith [hu.1, hu.2]

private lemma baseDrive_nonpos_le_one {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hu : u ≤ 1) : baseDrive δ a₁ u ≤ 0 := by
  rcases le_or_gt u (1 - δ / a₁) with hle | hgt
  · rw [baseDrive_of_le hle]; norm_num
  · have hdiv : 0 < δ / a₁ := div_pos hδ ha₁
    rw [baseDrive_of_mem_Icc_rise hδ ha₁ hδa ⟨hgt.le, by linarith⟩]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos ha₁ hδ).le (sub_nonpos.mpr hu)

private lemma baseDrive_nonpos_ge_three {δ a₁ u : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hu : 3 ≤ u) : baseDrive δ a₁ u ≤ 0 := by
  rcases le_or_gt u (3 + δ / a₁) with hle | hgt
  · have hdiv : 0 < δ / a₁ := div_pos hδ ha₁
    rw [baseDrive_of_mem_Icc_fall hδ ha₁ hδa ⟨by linarith, hle⟩]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos ha₁ hδ).le) (sub_nonneg.mpr hu)
  · rw [baseDrive_of_ge hδ ha₁ hδa hgt.le]; norm_num
private lemma integral_abs_unitRamp_sub_le {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (t τ₁ τ₂ : ℝ) :
    ∫ s in (0 : ℝ)..t, |unitRamp δ a₁ (s - τ₁) - unitRamp δ a₁ (s - τ₂)| ≤ 2 * |τ₁ - τ₂| := by
  wlog hτ : τ₁ ≤ τ₂ generalizing τ₁ τ₂
  · rw [abs_sub_comm τ₁ τ₂]; simpa only [abs_sub_comm (unitRamp δ a₁ (_ - τ₁))] using
      this τ₂ τ₁ (le_of_not_ge hτ)
  let r := unitRamp δ a₁; have hcR := continuous_unitRamp δ a₁
  have hi : ∀ a b, IntervalIntegrable r volume a b := fun a b ↦ hcR.intervalIntegrable a b
  have hc : ∫ s in (0 : ℝ)..t, |r (s - τ₁) - r (s - τ₂)| = (∫ s in (0 : ℝ)..t, r (s - τ₁)) -
      ∫ s in (0 : ℝ)..t, r (s - τ₂) := (integral_congr fun s _ ↦ abs_of_nonneg (sub_nonneg.mpr
    (unitRamp_mono hδ ha₁ (by linarith)))).trans (integral_sub ((hcR.comp
    (continuous_sub_right τ₁)).intervalIntegrable 0 t) ((hcR.comp
    (continuous_sub_right τ₂)).intervalIntegrable 0 t))
  have hnn : 0 ≤ ∫ u in (-τ₂)..(-τ₁), r u :=
    integral_nonneg (by linarith) fun u _ ↦ (unitRamp_mem_Icc u).1
  have hle : ∫ u in (t - τ₂)..(t - τ₁), r u ≤ 2 * (τ₂ - τ₁) := (integral_mono_on (by linarith)
    (hi _ _) (continuous_const.intervalIntegrable _ _) fun u _ ↦ (unitRamp_mem_Icc u).2).trans_eq
    (by rw [integral_const, smul_eq_mul]; ring)
  change ∫ s in (0 : ℝ)..t, |r (s - τ₁) - r (s - τ₂)| ≤ 2 * |τ₁ - τ₂|
  rw [hc, integral_comp_sub_right r τ₁, integral_comp_sub_right r τ₂, zero_sub, zero_sub,
    abs_of_nonpos (sub_nonpos.mpr hτ)]
  linarith [integral_add_adjacent_intervals (hi (-τ₂) (-τ₁)) (hi (-τ₁) (t - τ₁)),
    integral_add_adjacent_intervals (hi (-τ₂) (t - τ₂)) (hi (t - τ₂) (t - τ₁))]
/-- Total variation bound on `baseDrive` translates: for `0 < δ < a₁` and `0 ≤ t`,
`∫ s in 0..t, |baseDrive δ a₁ (s - τ₁) - baseDrive δ a₁ (s - τ₂)| ≤ 4 * |τ₁ - τ₂|`. -/
theorem integral_abs_baseDrive_sub_le {δ a₁ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    {t : ℝ} (ht : 0 ≤ t) (τ₁ τ₂ : ℝ) :
    ∫ s in (0 : ℝ)..t, |baseDrive δ a₁ (s - τ₁) - baseDrive δ a₁ (s - τ₂)| ≤ 4 * |τ₁ - τ₂| := by
  let r := unitRamp δ a₁; have hBc : ∀ τ, Continuous (fun s ↦ baseDrive δ a₁ (s - τ)) :=
    fun τ ↦ (continuous_baseDrive hδ ha₁ hδa).comp (continuous_sub_right τ)
  have hu : ∀ u₁ u₂, IntervalIntegrable (fun s ↦ |r (s - u₁) - r (s - u₂)|) volume 0 t :=
    fun u₁ u₂ ↦ (((continuous_unitRamp δ a₁).comp (continuous_sub_right u₁)).sub
    ((continuous_unitRamp δ a₁).comp (continuous_sub_right u₂))).abs.intervalIntegrable 0 t
  refine (integral_mono_on ht (((hBc τ₁).sub (hBc τ₂)).abs.intervalIntegrable 0 t)
    ((hu τ₁ τ₂).add (hu (τ₁ + 2) (τ₂ + 2))) fun s _ ↦ ?_).trans ?_
  · dsimp only [Pi.sub_apply]; rw [baseDrive_eq_unitRamp hδ ha₁ hδa, baseDrive_eq_unitRamp hδ ha₁
      hδa, show s - τ₁ - 2 = s - (τ₁ + 2) by ring, show s - τ₂ - 2 = s - (τ₂ + 2) by ring]
    exact (congrArg abs (by ring)).trans_le (abs_sub _ _)
  · rw [integral_add (hu τ₁ τ₂) (hu (τ₁ + 2) (τ₂ + 2))]
    linarith [integral_abs_unitRamp_sub_le hδ ha₁ t τ₁ τ₂, integral_abs_unitRamp_sub_le hδ ha₁ t
      (τ₁ + 2) (τ₂ + 2), show |(τ₁ + 2) - (τ₂ + 2)| = |τ₁ - τ₂| by rw [add_sub_add_right_eq_sub]]

end BaseDrive

/-! ### 2. One-Period Trajectory `smoothedPiece` and Step-Method Identification -/
section SmoothedPiece

/-- One-period smoothed trajectory starting at height `h`. -/
noncomputable def smoothedPiece (a₁ a₂ p₁ p₂ δ h t : ℝ) : ℝ :=
  h + ∫ s in (0 : ℝ)..t, aDelta a₁ a₂ p₁ p₂ δ s * baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h)
/-- Definitional unfolding of `smoothedPiece`. -/
theorem smoothedPiece_def (a₁ a₂ p₁ p₂ δ h : ℝ) : smoothedPiece a₁ a₂ p₁ p₂ δ h = fun t ↦ h +
    ∫ s in (0 : ℝ)..t, aDelta a₁ a₂ p₁ p₂ δ s *
      baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) := by unfold smoothedPiece; rfl
/-- Pointwise evaluation of `smoothedPiece`. -/
theorem smoothedPiece_apply (a₁ a₂ p₁ p₂ δ h t : ℝ) : smoothedPiece a₁ a₂ p₁ p₂ δ h t = h +
    ∫ s in (0 : ℝ)..t, aDelta a₁ a₂ p₁ p₂ δ s *
      baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) := by unfold smoothedPiece; rfl
/-- `smoothedPiece` is continuous in `t` for `0 < δ < a₁`, `2 * δ < p₁`, `2 * δ < p₂`. -/
theorem continuous_smoothedPiece {a₁ a₂ p₁ p₂ δ : ℝ} (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁)
    (hp₁ : 2 * δ < p₁) (hp₂ : 2 * δ < p₂) (h : ℝ) :
    Continuous (smoothedPiece a₁ a₂ p₁ p₂ δ h) := by
  rw [smoothedPiece_def]; have hc := (continuous_aDelta (a₁ := a₁) (a₂ := a₂) hδ hp₁ hp₂).mul
    ((continuous_baseDrive hδ ha₁ hδa).comp (continuous_sub_right (smoothedFirstZero a₁ a₂ δ h)))
  exact continuous_iff_continuousAt.mpr fun t ↦
    continuousAt_const.add (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
/-- Admissibility conditions on `(a₁, a₂, p₁, p₂, δ, h)` for the five-phase trajectory. -/
def SmoothedShapeAdmissible (a₁ a₂ p₁ p₂ δ h : ℝ) : Prop :=
  let t₁' := smoothedFirstZero a₁ a₂ δ h
  0 < δ ∧ 0 < a₂ ∧ a₂ < a₁ ∧ 2 * δ < a₁ ∧ 2 * δ < p₁ ∧ 2 * δ < p₂ ∧ δ + δ / a₁ < t₁' ∧
    t₁' + 2 + δ / a₁ < p₁ - δ ∧ p₁ + δ < t₁' + 3 - δ / a₁ ∧
    t₁' + 3 + δ / a₁ < p₁ + p₂ - δ ∧ δ < smoothedReturnMap a₁ a₂ p₁ p₂ δ h
/-- Definitional unfolding of `SmoothedShapeAdmissible`. -/
theorem smoothedShapeAdmissible_def (a₁ a₂ p₁ p₂ δ h : ℝ) : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ
    h = (let t₁' := smoothedFirstZero a₁ a₂ δ h; 0 < δ ∧ 0 < a₂ ∧ a₂ < a₁ ∧ 2 * δ < a₁ ∧ 2 * δ <
      p₁ ∧ 2 * δ < p₂ ∧ δ + δ / a₁ < t₁' ∧ t₁' + 2 + δ / a₁ < p₁ - δ ∧ p₁ + δ < t₁' + 3 - δ / a₁
      ∧ t₁' + 3 + δ / a₁ < p₁ + p₂ - δ ∧ δ < smoothedReturnMap a₁ a₂ p₁ p₂ δ h) := by
  unfold SmoothedShapeAdmissible; rfl
/-- Equivalence characterization of `SmoothedShapeAdmissible`. -/
theorem smoothedShapeAdmissible_iff (a₁ a₂ p₁ p₂ δ h : ℝ) : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ
    h ↔ (let t₁' := smoothedFirstZero a₁ a₂ δ h; 0 < δ ∧ 0 < a₂ ∧ a₂ < a₁ ∧ 2 * δ < a₁ ∧ 2 * δ <
      p₁ ∧ 2 * δ < p₂ ∧ δ + δ / a₁ < t₁' ∧ t₁' + 2 + δ / a₁ < p₁ - δ ∧ p₁ + δ < t₁' + 3 - δ / a₁
      ∧ t₁' + 3 + δ / a₁ < p₁ + p₂ - δ ∧ δ < smoothedReturnMap a₁ a₂ p₁ p₂ δ h) := by
  rw [smoothedShapeAdmissible_def]
private lemma mul_ge_delta {a₁ δ x : ℝ} (ha₁ : 0 < a₁) (h : δ / a₁ ≤ x) : δ ≤ a₁ * x :=
  (mul_div_cancel₀ δ ha₁.ne').symm.trans_le (mul_le_mul_of_nonneg_left h ha₁.le)
private lemma mul_le_neg_delta {a₁ δ x : ℝ} (ha₁ : 0 < a₁) (h : x ≤ -(δ / a₁)) : a₁ * x ≤ -δ :=
  le_neg.mp (mul_neg a₁ x ▸ mul_ge_delta ha₁ (le_neg.mp h))

section
variable {a₁ a₂ p₁ p₂ δ h : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h)
include hadm
private lemma SmoothedShapeAdmissible.a1_pos : 0 < a₁ := hadm.2.1.trans hadm.2.2.1
private lemma SmoothedShapeAdmissible.delta_lt_a1 : δ < a₁ := by linarith [hadm.1, hadm.2.2.2.1]
private lemma SmoothedShapeAdmissible.div_pos : 0 < δ / a₁ := _root_.div_pos hadm.1 hadm.a1_pos
private lemma SmoothedShapeAdmissible.div_lt_half : δ / a₁ < 1 / 2 :=
  (div_lt_iff₀ hadm.a1_pos).mpr (by linarith [hadm.2.2.2.1])
private lemma SmoothedShapeAdmissible.three_lt_T : 3 < p₁ + p₂ := by
  linarith [hadm.1, hadm.div_pos, hadm.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.1]
private lemma SmoothedShapeAdmissible.aDelta_nonneg (s : ℝ) : 0 ≤ aDelta a₁ a₂ p₁ p₂ δ s :=
  hadm.2.1.le.trans (aDelta_mem_Icc hadm.2.2.1.le hadm.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 s).1
private lemma SmoothedShapeAdmissible.aDelta_left {s : ℝ} (hs : s ∈ Icc δ (p₁ - δ)) :
    aDelta a₁ a₂ p₁ p₂ δ s = a₁ :=
  aDelta_of_mem_Icc_left hadm.1 hadm.2.2.2.2.1 (by linarith [hadm.1, hadm.2.2.2.2.2.1]) hs
private lemma SmoothedShapeAdmissible.aDelta_right {s : ℝ} (hs : s ∈ Icc (p₁ + δ) (p₁ + p₂ - δ)) :
    aDelta a₁ a₂ p₁ p₂ δ s = a₂ :=
  aDelta_of_mem_Icc_right hadm.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2.1 hs
private lemma SmoothedShapeAdmissible.exists_ball :
    ∃ η > 0, ∀ h', |h' - h| < η → SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h' := by
  have ⟨hδ, ha₂, ha₂₁, h2δa, hp₁, hp₂, h1, h2, h3, h4, h5⟩ := hadm; have ha₁ := hadm.a1_pos
  set t₁ := smoothedFirstZero a₁ a₂ δ h; let d := min (t₁ - (δ + δ / a₁)) (min (p₁ - δ - (t₁ +
    2 + δ / a₁)) (min (t₁ + 3 - δ / a₁ - (p₁ + δ)) (p₁ + p₂ - δ - (t₁ + 3 + δ / a₁))))
  have hd : 0 < d := by simp only [d, lt_min_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨min (a₁ * d) (smoothedReturnMap a₁ a₂ p₁ p₂ δ h - δ), lt_min (mul_pos ha₁ hd) (by
    linarith), fun h' hh' ↦ ?_⟩
  have hlt : |smoothedFirstZero a₁ a₂ δ h' - t₁| < d := by
    dsimp [t₁]; rw [smoothedFirstZero_apply, smoothedFirstZero_apply, ← sub_div,
      add_sub_add_right_eq_sub, abs_div, abs_of_pos ha₁, div_lt_iff₀ ha₁]
    linarith [hh'.trans_le (min_le_left _ _)]
  have hr : |smoothedReturnMap a₁ a₂ p₁ p₂ δ h' - smoothedReturnMap a₁ a₂ p₁ p₂ δ h| ≤ |h' - h| :=
    by rw [smoothedReturnMap_apply, smoothedReturnMap_apply, add_sub_add_right_eq_sub, ← mul_sub,
      abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_slopeM_lt_one ha₂ ha₂₁).le
  simp only [d, lt_min_iff, abs_lt] at hlt; rcases hlt with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  rcases abs_lt.mp (hr.trans_lt (hh'.trans_le (min_le_right _ _))) with ⟨_, _⟩
  exact ⟨hδ, ha₂, ha₂₁, h2δa, hp₁, hp₂, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩
private lemma smoothedPiece_integrand_cont : Continuous (fun s ↦
    aDelta a₁ a₂ p₁ p₂ δ s * baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h)) :=
  (continuous_aDelta hadm.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2.1).mul
    ((continuous_baseDrive hadm.1 hadm.a1_pos hadm.delta_lt_a1).comp (continuous_sub_right _))
private lemma smoothedPiece_eq_add (a b : ℝ) : smoothedPiece a₁ a₂ p₁ p₂ δ h b =
    smoothedPiece a₁ a₂ p₁ p₂ δ h a + ∫ s in a..b, aDelta a₁ a₂ p₁ p₂ δ s *
      baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) := by
  have hc := smoothedPiece_integrand_cont hadm; rw [smoothedPiece_apply, smoothedPiece_apply,
    add_assoc, integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable
    a b)]
private lemma smoothedPiece_eq_add_quad {u v a k c : ℝ} (huv : u ≤ v) (hcongr : ∀ s ∈ Icc u v,
    aDelta a₁ a₂ p₁ p₂ δ s * baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) = a + 2 * k *
      (s - c)) : smoothedPiece a₁ a₂ p₁ p₂ δ h v = smoothedPiece a₁ a₂ p₁ p₂ δ h u +
    ((a * v + k * (v - c) ^ 2) - (a * u + k * (u - c) ^ 2)) := by
  have hq : ∫ s in u..v, (a + 2 * k * (s - c)) =
      (a * v + k * (v - c) ^ 2) - (a * u + k * (u - c) ^ 2) :=
    integral_eq_sub_of_hasDerivAt (fun s _ ↦ (((hasDerivAt_id' s).const_mul a).add
      ((((hasDerivAt_id' s).sub_const c).pow 2).const_mul k)).congr_deriv (by simp; ring))
      ((continuous_const.add (continuous_const.mul (continuous_sub_right c))).intervalIntegrable
        u v)
  rw [smoothedPiece_eq_add hadm u v, ← hq]
  exact congrArg (_ + ·) (integral_congr fun s hs ↦ hcongr s (uIcc_of_le huv ▸ hs))
private lemma smoothedPiece_eq_add_const {a b t c : ℝ} (ht : t ∈ Icc a b) (hconst : ∀ s ∈ Icc a b,
    aDelta a₁ a₂ p₁ p₂ δ s * baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) = c) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h t = smoothedPiece a₁ a₂ p₁ p₂ δ h a + c * (t - a) := by
  rw [smoothedPiece_eq_add_quad hadm ht.1 (a := c) (k := 0) (c := 0)
    (fun s hs ↦ by simpa using hconst s ⟨hs.1, hs.2.trans ht.2⟩)]; ring
private lemma smoothedPiece_le_of_nonpos {u v : ℝ} (huv : u ≤ v)
    (hle : ∀ s ∈ Icc u v, baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) ≤ 0) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h v ≤ smoothedPiece a₁ a₂ p₁ p₂ δ h u :=
  (smoothedPiece_eq_add hadm u v).trans_le (add_le_of_nonpos_right ((integral_mono_on huv
    ((smoothedPiece_integrand_cont hadm).intervalIntegrable u v)
    (continuous_const.intervalIntegrable u v) fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos
    (hadm.aDelta_nonneg s) (hle s hs)).trans_eq (integral_zero (μ := volume))))
private lemma smoothedPiece_le_of_nonneg {u v : ℝ} (huv : u ≤ v)
    (hge : ∀ s ∈ Icc u v, 0 ≤ baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h)) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h u ≤ smoothedPiece a₁ a₂ p₁ p₂ δ h v :=
  (le_add_of_nonneg_right (integral_nonneg huv fun s hs ↦ mul_nonneg (hadm.aDelta_nonneg s)
    (hge s hs))).trans_eq (smoothedPiece_eq_add hadm u v).symm
private lemma smoothedPiece_at_delta :
    smoothedPiece a₁ a₂ p₁ p₂ δ h δ = a₁ * (smoothedFirstZero a₁ a₂ δ h - δ) := by
  have hδ := hadm.1; have ha₁ := hadm.a1_pos; have := hadm.div_pos
  have hq := smoothedPiece_eq_add_quad hadm hδ.le (a := -a₂) (k := -(a₁ - a₂) / (4 * δ))
    (c := -δ) fun s hs ↦ by rw [aDelta_of_mem_Icc_zero hδ (by linarith [hadm.2.2.2.2.1,
      hadm.2.2.2.2.2.1]) ⟨by linarith [hs.1], hs.2⟩, baseDrive_of_le (by linarith [hs.2,
      hadm.2.2.2.2.2.2.1])]; field_simp; ring
  rw [hq, show smoothedPiece a₁ a₂ p₁ p₂ δ h 0 = h by simp [smoothedPiece_apply],
    smoothedFirstZero_apply]; field_simp; ring
end

/-- Under `FixedShapeAdmissible`, `SmoothedShapeAdmissible` holds in an open neighborhood of
`smoothedFixedHeight` for all sufficiently small `δ > 0`. -/
theorem smoothedShapeAdmissible_of_fixedShapeAdmissible {a₁ a₂ p₁ p₂ : ℝ}
    (hf : FixedShapeAdmissible a₁ a₂ p₁ p₂) : ∃ δ₁ > 0, ∃ η₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ h,
      |h - smoothedFixedHeight a₁ a₂ p₁ p₂ δ| < η₁ → SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h := by
  have ha₁ := hf.a1_pos; have ha₂ := hf.a2_pos; have ha₂₁ := hf.a2_lt_a1
  set hS := fixedHeight a₁ a₂ p₁ p₂; set t₁S := firstZero a₁ hS
  have ht1 : t₁S = hS / a₁ := firstZero_apply _ _
  let m := min t₁S (min (p₁ - (t₁S + 2)) (min (t₁S + 3 - p₁) (min (p₁ + p₂ - (t₁S + 3))
    (min hS (min a₁ (min p₁ p₂))))))
  have hm : 0 < m := by simp only [m, lt_min_iff]; exact ⟨ht1 ▸ div_pos hf.fixedHeight_pos ha₁,
    by linarith [hf.t1_add_two_lt_p1], by linarith [hf.p1_lt_t1_add_three],
    by linarith [hf.t1_add_three_lt_period], hf.fixedHeight_pos, ha₁, hf.p1_pos, hf.p2_pos⟩
  refine ⟨m / (4 * (2 + 1 / a₁ + a₁ / 4)), by positivity, min (a₁ * m / 4) (m / 4), by positivity,
    fun δ ⟨hδ0, hδ1⟩ h hh' ↦ ?_⟩
  have hδA : 2 * δ + δ / a₁ + a₁ / 4 * δ < m / 4 := by
    have h4 : 0 < 4 * (2 + 1 / a₁ + a₁ / 4) := by positivity
    have hmul : δ * (4 * (2 + 1 / a₁ + a₁ / 4)) < m := (lt_div_iff₀ h4).mp hδ1
    have hid : δ * (4 * (2 + 1 / a₁ + a₁ / 4)) = 4 * (2 * δ + δ / a₁ + a₁ / 4 * δ) := by
      field_simp
    linarith
  have hpos : 0 < δ / a₁ ∧ 0 < a₁ / 4 * δ ∧ 0 < a₂ / 4 * δ :=
    ⟨_root_.div_pos hδ0 ha₁, by positivity, by positivity⟩
  have hdt : |smoothedFirstZero a₁ a₂ δ h - t₁S| < m / 4 := by
    rw [smoothedFirstZero_apply, ht1, show (h + (a₁ - a₂) / 4 * δ) / a₁ - hS / a₁ =
      (h - smoothedFixedHeight a₁ a₂ p₁ p₂ δ) / a₁ by rw [smoothedFixedHeight_apply]; ring,
      abs_div, abs_of_pos ha₁, div_lt_iff₀ ha₁]; linarith [hh'.trans_le (min_le_left _ _)]
  have hret : |smoothedReturnMap a₁ a₂ p₁ p₂ δ h - smoothedFixedHeight a₁ a₂ p₁ p₂ δ| < m / 4 :=
    by rw [smoothedReturnMap_sub_fixedHeight ha₁.ne' ha₂₁.ne' δ h, abs_mul]
       linarith [mul_le_of_le_one_left (abs_nonneg (h - smoothedFixedHeight a₁ a₂ p₁ p₂ δ))
         (abs_slopeM_lt_one ha₂ ha₂₁).le, hh'.trans_le (min_le_right _ _)]
  obtain ⟨_, _⟩ := abs_lt.mp hdt; obtain ⟨_, _⟩ := abs_lt.mp hret
  have ⟨_, _, _, _, _, _, _, _⟩ : m ≤ t₁S ∧ m ≤ p₁ - (t₁S + 2) ∧ m ≤ t₁S + 3 - p₁ ∧
      m ≤ p₁ + p₂ - (t₁S + 3) ∧ m ≤ hS ∧ m ≤ a₁ ∧ m ≤ p₁ ∧ m ≤ p₂ := by simp [m]
  have := smoothedFixedHeight_apply a₁ a₂ p₁ p₂ δ
  exact ⟨hδ0, ha₂, ha₂₁, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩
/-- Exact affine formula on `[δ, t₁' + 1 - δ / a₁]` under `SmoothedShapeAdmissible`. -/
theorem smoothedPiece_eq_left {a₁ a₂ p₁ p₂ δ h t : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂
    δ h) (ht : t ∈ Icc δ (smoothedFirstZero a₁ a₂ δ h + 1 - δ / a₁)) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h t = a₁ * (smoothedFirstZero a₁ a₂ δ h - t) := by
  have := hadm.div_pos; have := hadm.div_lt_half
  rw [smoothedPiece_eq_add_const hadm ht (fun s hs ↦ by rw [hadm.aDelta_left ⟨hs.1, by linarith
    [hs.2, hadm.2.2.2.2.2.2.2.1]⟩, baseDrive_of_le (by linarith [hs.2])]),
    smoothedPiece_at_delta hadm]; ring
/-- Lower bound `δ ≤ smoothedPiece ... t` on `[0, t₁' - δ / a₁]` under `SmoothedShapeAdmissible`.
-/
theorem smoothedPiece_ge_delta_left {a₁ a₂ p₁ p₂ δ h t : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂
    p₁ p₂ δ h) (ht : t ∈ Icc 0 (smoothedFirstZero a₁ a₂ δ h - δ / a₁)) :
    δ ≤ smoothedPiece a₁ a₂ p₁ p₂ δ h t := by
  have ha₁ := hadm.a1_pos; have := hadm.div_pos; have := hadm.div_lt_half
  have h1 := hadm.2.2.2.2.2.2.1; rcases le_or_gt t δ with htδ | htδ
  · have hle := smoothedPiece_le_of_nonpos hadm htδ fun s hs ↦ by
      rw [baseDrive_of_le (by linarith [hs.2, h1])]; norm_num
    exact (mul_ge_delta ha₁ (x := smoothedFirstZero a₁ a₂ δ h - δ) (by linarith)).trans
      ((smoothedPiece_at_delta hadm).symm.trans_le hle)
  · rw [smoothedPiece_eq_left hadm ⟨htδ.le, by linarith [ht.2]⟩]
    exact mul_ge_delta ha₁ (by linarith [ht.2])
private lemma smoothedPiece_mid_dip {a₁ a₂ p₁ p₂ δ h : ℝ}
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h) : let t₁' := smoothedFirstZero a₁ a₂ δ h
    smoothedPiece a₁ a₂ p₁ p₂ δ h (t₁' + 1 + δ / a₁) = δ - a₁ ∧ ∀ t ∈ Icc (t₁' + 1 - δ / a₁)
      (t₁' + 1 + δ / a₁), smoothedPiece a₁ a₂ p₁ p₂ δ h t ≤ δ - a₁ := by
  intro t₁'; have hδ := hadm.1; have ha₁ := hadm.a1_pos; have := hadm.div_pos
  have := hadm.div_lt_half; have hδa := hadm.delta_lt_a1
  have hl : smoothedPiece a₁ a₂ p₁ p₂ δ h (t₁' + 1 - δ / a₁) = δ - a₁ := by
    rw [smoothedPiece_eq_left hadm ⟨by linarith [hadm.2.2.2.2.2.2.1], le_rfl⟩]; field_simp; ring
  have hq := smoothedPiece_eq_add_quad hadm (u := t₁' + 1 - δ / a₁) (v := t₁' + 1 + δ / a₁)
    (by linarith) (a := 0) (k := a₁ ^ 2 / (2 * δ)) (c := t₁' + 1) fun s hs ↦ by
      rw [hadm.aDelta_left ⟨by linarith [hs.1, hadm.2.2.2.2.2.2.1], by linarith [hs.2,
        hadm.2.2.2.2.2.2.2.1]⟩, baseDrive_of_mem_Icc_rise hδ ha₁ hδa ⟨by linarith [hs.1],
        by linarith [hs.2]⟩]; dsimp only [t₁']; field_simp; ring
  have hr : smoothedPiece a₁ a₂ p₁ p₂ δ h (t₁' + 1 + δ / a₁) = δ - a₁ := by rw [hq, hl]; ring
  refine ⟨hr, fun t ht ↦ ?_⟩; rcases le_or_gt t (t₁' + 1) with ht1 | ht1
  · exact hl ▸ smoothedPiece_le_of_nonpos hadm ht.1 fun s hs ↦
      baseDrive_nonpos_le_one hδ ha₁ hδa (by linarith [hs.2, ht1])
  · exact hr ▸ smoothedPiece_le_of_nonneg hadm ht.2 fun s hs ↦
      baseDrive_nonneg_1_3 hδ ha₁ hδa ⟨by linarith [hs.1, ht1], by linarith [hs.2, ht.2]⟩
/-- Exact affine formula on `[t₁' + 1 + δ / a₁, p₁ - δ]` under `SmoothedShapeAdmissible`. -/
theorem smoothedPiece_eq_right {a₁ a₂ p₁ p₂ δ h t : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂
    δ h) (ht : t ∈ Icc (smoothedFirstZero a₁ a₂ δ h + 1 + δ / a₁) (p₁ - δ)) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h t = a₁ * (t - smoothedFirstZero a₁ a₂ δ h - 2) := by
  have hδ := hadm.1; have ha₁ := hadm.a1_pos; have := hadm.div_pos; have := hadm.div_lt_half
  rw [smoothedPiece_eq_add_const hadm ht (fun s hs ↦ by rw [hadm.aDelta_left ⟨by linarith [hs.1,
    hadm.2.2.2.2.2.2.1], hs.2⟩, baseDrive_of_mem_Icc_top hδ ha₁ hadm.delta_lt_a1 ⟨by linarith
    [hs.1], by linarith [hs.2, hadm.2.2.2.2.2.2.2.2.1]⟩]), (smoothedPiece_mid_dip hadm).1]
  field_simp; ring
/-- Upper bound `smoothedPiece ... t ≤ -δ` on `[t₁' + δ / a₁, t₁' + 2 - δ / a₁]` under
`SmoothedShapeAdmissible`. -/
theorem smoothedPiece_le_neg_delta {a₁ a₂ p₁ p₂ δ h t : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂
    p₁ p₂ δ h) (ht : t ∈ Icc (smoothedFirstZero a₁ a₂ δ h + δ / a₁)
      (smoothedFirstZero a₁ a₂ δ h + 2 - δ / a₁)) : smoothedPiece a₁ a₂ p₁ p₂ δ h t ≤ -δ := by
  have ha₁ := hadm.a1_pos; have := hadm.div_pos; have := hadm.div_lt_half
  set t₁' := smoothedFirstZero a₁ a₂ δ h; rcases le_or_gt t (t₁' + 1 - δ / a₁) with ht1 | ht1
  · rw [smoothedPiece_eq_left hadm ⟨by linarith [ht.1, hadm.2.2.2.2.2.2.1], ht1⟩]
    exact mul_le_neg_delta ha₁ (by linarith [ht.1])
  rcases le_or_gt t (t₁' + 1 + δ / a₁) with ht2 | ht2
  · exact ((smoothedPiece_mid_dip hadm).2 t ⟨ht1.le, ht2⟩).trans (by linarith [hadm.2.2.2.1])
  rw [smoothedPiece_eq_right hadm ⟨ht2.le, by linarith [ht.2, hadm.2.2.2.2.2.2.2.1]⟩]
  exact mul_le_neg_delta ha₁ (by linarith [ht.2])
private lemma smoothedPiece_tail {a₁ a₂ p₁ p₂ δ h : ℝ}
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h (p₁ + p₂) = smoothedReturnMap a₁ a₂ p₁ p₂ δ h ∧
      ∀ t ∈ Icc (p₁ - δ) (p₁ + p₂), min (smoothedPiece a₁ a₂ p₁ p₂ δ h (p₁ - δ))
        (smoothedReturnMap a₁ a₂ p₁ p₂ δ h) ≤ smoothedPiece a₁ a₂ p₁ p₂ δ h t := by
  have ⟨hδ, _, _, _, hp₁, hp₂, _, _, hp1_t3, ht3_T, _⟩ := hadm; have ha₁ := hadm.a1_pos
  have hδa := hadm.delta_lt_a1; have := hadm.div_pos; have := hadm.div_lt_half
  have h2δT : 2 * δ < p₁ + p₂ := by linarith
  set t₁' := smoothedFirstZero a₁ a₂ δ h
  have e5 := smoothedPiece_eq_add_quad hadm (u := p₁ + p₂ - δ) (v := p₁ + p₂) (by linarith)
    (a := -a₂) (k := -(a₁ - a₂) / (4 * δ)) (c := p₁ + p₂ - δ) fun s hs ↦ by
      rw [aDelta_of_mem_Icc_end hδ h2δT ⟨hs.1, by linarith [hs.2]⟩,
        baseDrive_of_ge hδ ha₁ hδa (by linarith [hs.1])]; field_simp; ring
  have e4 := smoothedPiece_eq_add_const hadm (a := t₁' + 3 + δ / a₁) (b := p₁ + p₂ - δ)
    ⟨ht3_T.le, le_rfl⟩ fun s hs ↦ by rw [hadm.aDelta_right ⟨by linarith [hs.1], hs.2⟩,
      baseDrive_of_ge hδ ha₁ hδa (by linarith [hs.1])]
  have e3 := smoothedPiece_eq_add_quad hadm (u := t₁' + 3 - δ / a₁) (v := t₁' + 3 + δ / a₁)
    (by linarith) (a := 0) (k := -(a₂ * a₁) / (2 * δ)) (c := t₁' + 3) fun s hs ↦ by
      rw [hadm.aDelta_right ⟨by linarith [hs.1], by linarith [hs.2]⟩, baseDrive_of_mem_Icc_fall
        hδ ha₁ hδa ⟨by linarith [hs.1], by linarith [hs.2]⟩]; dsimp only [t₁']; field_simp; ring
  have e2 := smoothedPiece_eq_add_const hadm (a := p₁ + δ) (b := t₁' + 3 - δ / a₁)
    ⟨hp1_t3.le, le_rfl⟩ fun s hs ↦ by rw [hadm.aDelta_right ⟨hs.1, by linarith [hs.2]⟩,
      baseDrive_of_mem_Icc_top hδ ha₁ hδa ⟨by linarith [hs.1], by linarith [hs.2]⟩, mul_one]
  have e1 := smoothedPiece_eq_add_quad hadm (u := p₁ - δ) (v := p₁ + δ) (by linarith) (a := a₁)
    (k := (a₂ - a₁) / (4 * δ)) (c := p₁ - δ) fun s hs ↦ by
      rw [aDelta_of_mem_Icc_mid hδ hp₁ hp₂ hs, baseDrive_of_mem_Icc_top hδ ha₁ hδa ⟨by linarith
        [hs.1], by linarith [hs.2]⟩]; field_simp; ring
  have hT_eq : smoothedPiece a₁ a₂ p₁ p₂ δ h (p₁ + p₂) = smoothedReturnMap a₁ a₂ p₁ p₂ δ h := by
    rw [e5, e4, e3, e2, e1, smoothedPiece_eq_right hadm ⟨by linarith, le_rfl⟩]
    dsimp only [t₁']; rw [smoothedFirstZero_apply, smoothedReturnMap_apply, slopeM_apply,
      smoothedShiftB_apply, shiftB_apply]; field_simp; ring
  refine ⟨hT_eq, fun t ht ↦ ?_⟩; rcases le_or_gt t (t₁' + 3) with ht1 | ht1
  · exact (min_le_left _ _).trans (smoothedPiece_le_of_nonneg hadm ht.1 fun s hs ↦
      baseDrive_nonneg_1_3 hδ ha₁ hδa ⟨by linarith [hs.1], by linarith [hs.2, ht1]⟩)
  · exact (min_le_right _ _).trans (hT_eq ▸ smoothedPiece_le_of_nonpos hadm ht.2 fun s hs ↦
      baseDrive_nonpos_ge_three hδ ha₁ hδa (by linarith [hs.1, ht1]))
/-- Value of `smoothedPiece` at period `p₁ + p₂` equals `smoothedReturnMap`. -/
theorem smoothedPiece_at_period {a₁ a₂ p₁ p₂ δ h : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂
    δ h) : smoothedPiece a₁ a₂ p₁ p₂ δ h (p₁ + p₂) = smoothedReturnMap a₁ a₂ p₁ p₂ δ h :=
  (smoothedPiece_tail hadm).1
/-- Lower bound `δ ≤ smoothedPiece ... t` on `[t₁' + 2 + δ / a₁, p₁ + p₂]` under
`SmoothedShapeAdmissible`. -/
theorem smoothedPiece_ge_delta_right {a₁ a₂ p₁ p₂ δ h t : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂
    p₁ p₂ δ h) (ht : t ∈ Icc (smoothedFirstZero a₁ a₂ δ h + 2 + δ / a₁) (p₁ + p₂)) :
    δ ≤ smoothedPiece a₁ a₂ p₁ p₂ δ h t := by
  have ha₁ := hadm.a1_pos; have := hadm.div_pos; rcases le_or_gt t (p₁ - δ) with htp | htp
  · rw [smoothedPiece_eq_right hadm ⟨by linarith [ht.1, hadm.div_lt_half], htp⟩]
    exact mul_ge_delta ha₁ (by linarith [ht.1])
  have hp1m : δ ≤ smoothedPiece a₁ a₂ p₁ p₂ δ h (p₁ - δ) := by
    rw [smoothedPiece_eq_right hadm ⟨by linarith [hadm.div_lt_half, hadm.2.2.2.2.2.2.2.1], le_rfl⟩]
    exact mul_ge_delta ha₁ (by linarith [hadm.2.2.2.2.2.2.2.1])
  exact (le_min hp1m hadm.2.2.2.2.2.2.2.2.2.2.le).trans ((smoothedPiece_tail hadm).2 t ⟨htp.le,
    ht.2⟩)
/-- On `[0, p₁ + p₂]`, `fDelta δ (ext (s - 1))` agrees with `baseDrive δ a₁ (s - t₁')`. -/
theorem fDelta_ext_eq_baseDrive {a₁ a₂ p₁ p₂ δ h : ℝ} (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂
    δ h) {φ : ℝ → ℝ} (hφ_ge : ∀ u ∈ Icc (-1 : ℝ) 0, δ ≤ φ u) :
    let ext : ℝ → ℝ := fun s ↦ if s ≤ 0 then φ s else smoothedPiece a₁ a₂ p₁ p₂ δ h s
    ∀ s ∈ Icc 0 (p₁ + p₂),
      fDelta δ (ext (s - 1)) = baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) := by
  intro ext s hs; have hδ := hadm.1; have ha₁ := hadm.a1_pos; have := hadm.div_pos
  have := hadm.div_lt_half; have hδa := hadm.delta_lt_a1; have hda : a₁ * (δ / a₁) = δ :=
    mul_div_cancel₀ δ ha₁.ne'; have ht1_lo := hadm.2.2.2.2.2.2.1
  have ht2_p1 := hadm.2.2.2.2.2.2.2.1; have hp1_t3 := hadm.2.2.2.2.2.2.2.2.1
  set t₁' := smoothedFirstZero a₁ a₂ δ h; rcases le_or_gt s 1 with hs1 | hs1
  · rw [show ext (s - 1) = φ (s - 1) from ite_eq_left_iff.mpr fun _ ↦ by linarith,
      fDelta_of_ge hδ (hφ_ge _ ⟨by linarith [hs.1], by linarith⟩), baseDrive_of_le (by linarith)]
  rw [show ext (s - 1) = smoothedPiece a₁ a₂ p₁ p₂ δ h (s - 1) from
    ite_eq_right_iff.mpr fun _ ↦ by linarith]
  rcases le_or_gt s (t₁' + 1 - δ / a₁) with hs2 | hs2
  · rw [fDelta_of_ge hδ (smoothedPiece_ge_delta_left hadm ⟨by linarith, by linarith⟩),
      baseDrive_of_le (by linarith)]
  rcases le_or_gt s (t₁' + 1 + δ / a₁) with hs3 | hs3
  · rw [smoothedPiece_eq_left hadm ⟨by linarith, by linarith⟩, fDelta_of_mem_Icc hδ ⟨by nlinarith,
      by nlinarith⟩, baseDrive_of_mem_Icc_rise hδ ha₁ hδa ⟨by linarith, by linarith⟩]
    dsimp only [t₁']; field_simp; ring
  rcases le_or_gt s (t₁' + 3 - δ / a₁) with hs4 | hs4
  · rw [fDelta_of_le_neg (smoothedPiece_le_neg_delta hadm ⟨by linarith, by linarith⟩),
      baseDrive_of_mem_Icc_top hδ ha₁ hδa ⟨by linarith, by linarith⟩]
  rcases le_or_gt s (t₁' + 3 + δ / a₁) with hs5 | hs5
  · rw [smoothedPiece_eq_right hadm ⟨by linarith, by linarith⟩, fDelta_of_mem_Icc hδ ⟨by nlinarith,
      by nlinarith⟩, baseDrive_of_mem_Icc_fall hδ ha₁ hδa ⟨by linarith, by linarith⟩]
    dsimp only [t₁']; field_simp; ring
  rw [fDelta_of_ge hδ (smoothedPiece_ge_delta_right hadm ⟨by linarith, by linarith [hs.2]⟩),
    baseDrive_of_ge hδ ha₁ hδa (by linarith)]
/-- On `[0, p₁ + p₂]`, `stepSol` for `(aDelta, fDelta δ)` with initial history `φ ≥ δ` on
`[-1, 0]` agrees with `smoothedPiece`. -/
theorem stepSol_eq_smoothedPiece_on_Icc {a₁ a₂ p₁ p₂ δ h : ℝ}
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc (-1) 0)) (hφ0 : φ 0 = h)
    (hφ_ge : ∀ u ∈ Icc (-1 : ℝ) 0, δ ≤ φ u) : ∀ t ∈ Icc 0 (p₁ + p₂),
      stepSol (aDelta a₁ a₂ p₁ p₂ δ) (fDelta δ) φ t = smoothedPiece a₁ a₂ p₁ p₂ δ h t := by
  have ⟨hδ, _, ha₂₁, _, hp₁, hp₂, _⟩ := hadm
  let ext : ℝ → ℝ := fun s ↦ if s ≤ 0 then φ s else smoothedPiece a₁ a₂ p₁ p₂ δ h s
  have hex : ∀ {u}, 0 < u → ext u = smoothedPiece a₁ a₂ p₁ p₂ δ h u :=
    fun hu ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc hu.not_ge
  have heq := eqOn_Icc_of_integral (a := aDelta a₁ a₂ p₁ p₂ δ) (f := fDelta δ)
    (x := stepSol (aDelta a₁ a₂ p₁ p₂ δ) (fDelta δ) φ) (y := ext) (T := p₁ + p₂)
    (fun s hs ↦ by rw [stepSol_of_le_zero _ _ _ hs.2]; exact (ite_eq_left_iff.mpr fun hc ↦
      absurd hs.2 hc).symm)
    (fun t ht ↦ by rw [stepSol_eq_integral (measurable_aDelta hδ hp₁ hp₂) (measurable_fDelta hδ)
      (abs_aDelta_le ha₂₁.le hδ hp₁ hp₂) (abs_fDelta_le_one hδ) hφ_cont ht.1,
      stepSol_of_le_zero _ _ _ le_rfl, hφ0])
    (fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [ext, hφ0]
      rw [hex ht0, smoothedPiece_apply, show ext 0 = h by simp [ext, hφ0]]
      exact congrArg (h + ·) (integral_congr fun s hs ↦ by rw [fDelta_ext_eq_baseDrive hadm hφ_ge
        s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩]))
  intro t ht; rw [heq t ⟨by linarith [ht.1], ht.2⟩]; rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [ext, hφ0, smoothedPiece_apply]
  · exact hex ht0
/-- Uniform Lipschitz bound `|smoothedPiece ... h₁ t - smoothedPiece ... h₂ t| ≤ 5 * |h₁ - h₂|`
for `t ≥ 0`. -/
theorem smoothedPiece_lipschitz {a₁ a₂ p₁ p₂ δ : ℝ} (hδ : 0 < δ) (ha₂ : 0 < a₂) (ha₂₁ : a₂ < a₁)
    (hδa : δ < a₁) (hp₁ : 2 * δ < p₁) (hp₂ : 2 * δ < p₂) (h₁ h₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |smoothedPiece a₁ a₂ p₁ p₂ δ h₁ t - smoothedPiece a₁ a₂ p₁ p₂ δ h₂ t| ≤ 5 * |h₁ - h₂| := by
  have ha₁ := ha₂.trans ha₂₁; let a := aDelta a₁ a₂ p₁ p₂ δ; let b := baseDrive δ a₁
  let t₁ := smoothedFirstZero a₁ a₂ δ h₁; let t₂ := smoothedFirstZero a₁ a₂ δ h₂
  let g := fun s ↦ b (s - t₁) - b (s - t₂)
  have hca := continuous_aDelta (a₁ := a₁) (a₂ := a₂) hδ hp₁ hp₂
  have hcb : ∀ τ, Continuous (fun s ↦ b (s - τ)) :=
    fun τ ↦ (continuous_baseDrive hδ ha₁ hδa).comp (continuous_sub_right τ)
  have hi : ∀ τ, IntervalIntegrable (fun s ↦ a s * b (s - τ)) volume 0 t :=
    fun τ ↦ (hca.mul (hcb τ) : Continuous (fun s ↦ a s * b (s - τ))).intervalIntegrable 0 t
  have hsub : smoothedPiece a₁ a₂ p₁ p₂ δ h₁ t - smoothedPiece a₁ a₂ p₁ p₂ δ h₂ t =
      (h₁ - h₂) + ∫ s in (0 : ℝ)..t, a s * g s := by
    rw [smoothedPiece_apply, smoothedPiece_apply, add_sub_add_comm, ← integral_sub (hi t₁) (hi t₂)]
    exact congrArg ((h₁ - h₂) + ·) (integral_congr fun s _ ↦ by dsimp [g]; ring)
  have hint : |∫ s in (0 : ℝ)..t, a s * g s| ≤ 4 * |h₁ - h₂| := by
    have hdiff : Continuous g := (hcb t₁).sub (hcb t₂)
    have hag : Continuous (fun s ↦ a s * g s) := hca.mul hdiff
    have ha1c : Continuous (fun s ↦ a₁ * |g s|) := continuous_const.mul hdiff.abs
    refine (abs_integral_le_integral_abs ht).trans ((integral_mono_on ht
      (hag.abs.intervalIntegrable 0 t) (ha1c.intervalIntegrable 0 t) fun s _ ↦ ?_).trans ?_)
    · have hm := aDelta_mem_Icc ha₂₁.le hδ hp₁ hp₂ s; rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩) (abs_nonneg _)
    · rw [integral_const_mul]; refine (mul_le_mul_of_nonneg_left (integral_abs_baseDrive_sub_le hδ
        ha₁ hδa ht t₁ t₂) ha₁.le).trans_eq ?_
      dsimp [t₁, t₂]; rw [smoothedFirstZero_apply, smoothedFirstZero_apply, ← sub_div,
        add_sub_add_right_eq_sub, abs_div, abs_of_pos ha₁]; field_simp
  rw [hsub]; exact (abs_add_le _ _).trans (by linarith)

end SmoothedPiece

/-! ### 3. Global `C¹` Periodic Solutions, Slow Oscillation, and Stability -/
section PeriodicSolutions

/-- The `(p₁ + p₂)`-periodic extension of `smoothedPiece a₁ a₂ p₁ p₂ δ h`. -/
noncomputable def smoothedPeriodic (a₁ a₂ p₁ p₂ δ h : ℝ) : ℝ → ℝ :=
  periodicExtend (p₁ + p₂) (smoothedPiece a₁ a₂ p₁ p₂ δ h)
/-- Definitional unfolding of `smoothedPeriodic`. -/
theorem smoothedPeriodic_def (a₁ a₂ p₁ p₂ δ h : ℝ) : smoothedPeriodic a₁ a₂ p₁ p₂ δ h =
    periodicExtend (p₁ + p₂) (smoothedPiece a₁ a₂ p₁ p₂ δ h) := by unfold smoothedPeriodic; rfl
/-- Pointwise evaluation of `smoothedPeriodic`. -/
theorem smoothedPeriodic_apply (a₁ a₂ p₁ p₂ δ h t : ℝ) : smoothedPeriodic a₁ a₂ p₁ p₂ δ h t =
    periodicExtend (p₁ + p₂) (smoothedPiece a₁ a₂ p₁ p₂ δ h) t := by unfold smoothedPeriodic; rfl
/-- The smoothed `(p₁ + p₂)`-periodic solution starting at `smoothedFixedHeight`. -/
noncomputable def smoothedFixedPeriodicSol (a₁ a₂ p₁ p₂ δ : ℝ) : ℝ → ℝ :=
  smoothedPeriodic a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ)
/-- Definitional unfolding of `smoothedFixedPeriodicSol`. -/
theorem smoothedFixedPeriodicSol_def (a₁ a₂ p₁ p₂ δ : ℝ) : smoothedFixedPeriodicSol a₁ a₂ p₁ p₂
    δ = smoothedPeriodic a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ) := by
  unfold smoothedFixedPeriodicSol; rfl
/-- Pointwise evaluation of `smoothedFixedPeriodicSol`. -/
theorem smoothedFixedPeriodicSol_apply (a₁ a₂ p₁ p₂ δ t : ℝ) : smoothedFixedPeriodicSol a₁ a₂ p₁
    p₂ δ t = smoothedPeriodic a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ) t := by
  unfold smoothedFixedPeriodicSol; rfl
/-- On `[0, p₁ + p₂]`, `smoothedPeriodic` agrees with `smoothedPiece` at a fixed point of
`smoothedReturnMap`. -/
theorem smoothedPeriodic_eq_smoothedPiece_of_mem_Icc {a₁ a₂ p₁ p₂ δ h t : ℝ}
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h)
    (hfix : smoothedReturnMap a₁ a₂ p₁ p₂ δ h = h) (ht : t ∈ Icc 0 (p₁ + p₂)) :
    smoothedPeriodic a₁ a₂ p₁ p₂ δ h t = smoothedPiece a₁ a₂ p₁ p₂ δ h t :=
  periodicExtend_eq_of_mem_Icc (by linarith [hadm.three_lt_T])
    (by rw [smoothedPiece_at_period hadm, hfix]; simp [smoothedPiece_apply]) ht
/-- Under `SmoothedShapeAdmissible` and the fixed-point equation, `smoothedPeriodic` is a global
`C¹` `(p₁ + p₂)`-periodic DDE solution. -/
theorem isC1PeriodicDDESol_smoothedPeriodic {a₁ a₂ p₁ p₂ δ h : ℝ}
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h)
    (hfix : smoothedReturnMap a₁ a₂ p₁ p₂ δ h = h) : IsC1PeriodicDDESol (aDelta a₁ a₂ p₁ p₂ δ)
      (fDelta δ) (p₁ + p₂) (smoothedPeriodic a₁ a₂ p₁ p₂ δ h) := by
  let x := smoothedPeriodic a₁ a₂ p₁ p₂ δ h; let T := p₁ + p₂
  have ⟨hδ, _, _, _, hp₁, hp₂, _⟩ := hadm; have hT : 0 < T := by linarith [hadm.three_lt_T]
  have hx_per : Function.Periodic x T := periodic_periodicExtend hT.ne' _
  have hsp : ∀ u ∈ Icc 0 T, x u = smoothedPiece a₁ a₂ p₁ p₂ δ h u :=
    fun u hu ↦ smoothedPeriodic_eq_smoothedPiece_of_mem_Icc hadm hfix hu
  have hx_ge : ∀ u ∈ Icc (-1 : ℝ) 0, δ ≤ x u := fun u hu ↦ by
    have huT : u + T ∈ Icc (smoothedFirstZero a₁ a₂ δ h + 2 + δ / a₁) T :=
      ⟨by linarith [hu.1, hδ, hadm.2.2.2.2.2.2.2.2.2.1], by linarith [hu.2]⟩
    rw [← hx_per u, hsp (u + T) ⟨by linarith [hu.1, hadm.three_lt_T], huT.2⟩]
    exact smoothedPiece_ge_delta_right hadm huT
  have hper0 : smoothedPiece a₁ a₂ p₁ p₂ δ h T = smoothedPiece a₁ a₂ p₁ p₂ δ h 0 := by
    rw [smoothedPiece_at_period hadm, hfix]; simp [smoothedPiece_apply]
  refine isC1PeriodicDDESol_periodicExtend hT (continuous_aDelta hδ hp₁ hp₂) (continuous_fDelta hδ)
    (periodic_aDelta hT.ne' δ) hx_per (continuous_periodicExtend hT (continuous_smoothedPiece hδ
    hadm.a1_pos hadm.delta_lt_a1 hp₁ hp₂ h).continuousOn hper0) fun t ht ↦ ?_
  change x t = x 0 + ∫ s in (0 : ℝ)..t, aDelta a₁ a₂ p₁ p₂ δ s * fDelta δ (x (s - 1))
  rw [hsp t ht, hsp 0 ⟨le_rfl, hT.le⟩, show smoothedPiece a₁ a₂ p₁ p₂ δ h 0 = h by
    simp [smoothedPiece_apply], smoothedPiece_apply]
  refine congrArg (h + ·) (integral_congr fun s hs ↦ ?_); rw [uIcc_of_le ht.1] at hs
  let ext : ℝ → ℝ := fun u ↦ if u ≤ 0 then x u else smoothedPiece a₁ a₂ p₁ p₂ δ h u
  have hext : ext (s - 1) = x (s - 1) := by
    dsimp [ext]; split_ifs with h1
    · rfl
    · exact (hsp (s - 1) ⟨le_of_not_ge h1, by linarith [hs.2, ht.2]⟩).symm
  rw [← hext, fDelta_ext_eq_baseDrive hadm hx_ge s ⟨hs.1, hs.2.trans ht.2⟩]
/-- Under `SmoothedShapeAdmissible` and the fixed-point equation, `smoothedPeriodic` is slowly
oscillating. -/
theorem isSlowlyOscillating_smoothedPeriodic {a₁ a₂ p₁ p₂ δ h : ℝ}
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h)
    (hfix : smoothedReturnMap a₁ a₂ p₁ p₂ δ h = h) :
    IsSlowlyOscillating (smoothedPeriodic a₁ a₂ p₁ p₂ δ h) := by
  let x := smoothedPeriodic a₁ a₂ p₁ p₂ δ h; let T := p₁ + p₂
  set t₁' := smoothedFirstZero a₁ a₂ δ h; have hT : 0 < T := by linarith [hadm.three_lt_T]
  have ⟨hδ, _, _, _, _, _, ht1_lo, ht2_p1, _, ht3_T, _⟩ := hadm
  have := hadm.div_pos; have := hadm.div_lt_half
  have hper : Function.Periodic x T := periodic_periodicExtend hT.ne' _
  have hsp : ∀ u ∈ Icc 0 T, x u = smoothedPiece a₁ a₂ p₁ p₂ δ h u :=
    fun u hu ↦ smoothedPeriodic_eq_smoothedPiece_of_mem_Icc hadm hfix hu
  have hz_only : ∀ u ∈ Icc 0 T, smoothedPiece a₁ a₂ p₁ p₂ δ h u = 0 → u = t₁' ∨ u = t₁' + 2 := by
    intro u hu hzu; rcases le_or_gt u (t₁' - δ / a₁) with h1 | h1
    · linarith [smoothedPiece_ge_delta_left hadm ⟨hu.1, h1⟩]
    rcases le_or_gt u (t₁' + δ / a₁) with h2 | h2
    · rw [smoothedPiece_eq_left hadm ⟨by linarith, by linarith⟩] at hzu
      exact Or.inl (by linarith [(mul_eq_zero.mp hzu).resolve_left hadm.a1_pos.ne'])
    rcases le_or_gt u (t₁' + 2 - δ / a₁) with h3 | h3
    · linarith [smoothedPiece_le_neg_delta hadm ⟨h2.le, h3⟩]
    rcases le_or_gt u (t₁' + 2 + δ / a₁) with h4 | h4
    · rw [smoothedPiece_eq_right hadm ⟨by linarith, by linarith⟩] at hzu
      exact Or.inr (by linarith [(mul_eq_zero.mp hzu).resolve_left hadm.a1_pos.ne'])
    linarith [smoothedPiece_ge_delta_right hadm ⟨h4.le, hu.2⟩]
  have hshift : ∀ M u, u ∈ Icc 0 T → ∃ t ≥ M, x t = smoothedPiece a₁ a₂ p₁ p₂ δ h u :=
    fun M u hu ↦ let ⟨k, hk⟩ := exists_nat_ge (M / T); ⟨u + (k : ℝ) * T,
      by linarith [hu.1, (div_le_iff₀ hT).mp hk], by rw [hper.nat_mul k u, hsp u hu]⟩
  refine (isSlowlyOscillating_iff x).mpr ⟨(ODE.isOscillatory_iff x).mpr fun M ↦ ?_,
    fun M ↦ ?_, fun M ↦ ?_, fun z₁ z₂ hz₁ hz₂ hlt ↦ ?_⟩
  · obtain ⟨t, ht, hxt⟩ := hshift M t₁' ⟨by linarith, by linarith⟩; refine ⟨t, ht, hxt.trans ?_⟩
    rw [smoothedPiece_eq_left hadm ⟨by linarith, by linarith⟩]; dsimp only [t₁']; ring
  · obtain ⟨t, ht, hxt⟩ := hshift M 0 ⟨le_rfl, hT.le⟩
    exact ⟨t, ht, by linarith [smoothedPiece_ge_delta_left hadm ⟨le_rfl, by linarith⟩]⟩
  · obtain ⟨t, ht, hxt⟩ := hshift M (t₁' + 1) ⟨by linarith, by linarith⟩
    have hneg := smoothedPiece_le_neg_delta hadm (t := t₁' + 1) ⟨by linarith, by linarith⟩
    exact ⟨t, ht, by linarith⟩
  · let r : ℝ → ℝ := fun z ↦ z - (⌊z / T⌋ : ℝ) * T
    have hmod : ∀ z, x z = 0 → r z = t₁' ∨ r z = t₁' + 2 := fun z hz ↦
      have hrem : r z ∈ Icc 0 T := ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (z / T))],
        by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (z / T))]⟩
      hz_only _ hrem (by rw [← hsp _ hrem, show x (r z) = x z by
        simpa [r, sub_add_cancel] using (hper.int_mul ⌊z / T⌋ (r z)).symm, hz])
    have hsep : (⌊z₁ / T⌋ : ℝ) * T = (⌊z₂ / T⌋ : ℝ) * T ∨ T ≤ ((⌊z₂ / T⌋ : ℝ) - ⌊z₁ / T⌋) * T :=
      by rcases eq_or_lt_of_le (Int.floor_mono (div_le_div_of_nonneg_right hlt.le hT.le)) with hk |
          hk
         · exact Or.inl (by rw [hk])
         · have : (⌊z₁ / T⌋ : ℝ) + 1 ≤ ⌊z₂ / T⌋ := by exact_mod_cast Int.add_one_le_iff.mpr hk
           exact Or.inr (by nlinarith [hadm.three_lt_T])
    rcases hmod z₁ hz₁ with h | h <;> rcases hmod z₂ hz₂ with h' | h' <;>
      rcases hsep with hk | hk <;> dsimp [r] at h h' <;> linarith
/-- Under `SmoothedShapeAdmissible`, the fixed-point equation, and the lower bound
`2 * δ ≤ smoothedPeriodic ...` on `[-1, 0]`, `smoothedPeriodic` is asymptotically stable. -/
theorem isAsymptoticallyStablePeriodicSol_smoothedPeriodic {a₁ a₂ p₁ p₂ δ h : ℝ}
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ h)
    (hfix : smoothedReturnMap a₁ a₂ p₁ p₂ δ h = h)
    (hlow : ∀ s ∈ Icc (-1 : ℝ) 0, 2 * δ ≤ smoothedPeriodic a₁ a₂ p₁ p₂ δ h s) :
    IsAsymptoticallyStablePeriodicSol (aDelta a₁ a₂ p₁ p₂ δ) (fDelta δ)
      (smoothedPeriodic a₁ a₂ p₁ p₂ δ h) := by
  let xStar := smoothedPeriodic a₁ a₂ p₁ p₂ δ h; let T := p₁ + p₂; let m := slopeM a₁ a₂
  let a := aDelta a₁ a₂ p₁ p₂ δ; let f := fDelta δ; let sp := smoothedPiece a₁ a₂ p₁ p₂ δ
  have ⟨hδ, ha₂, ha₂₁, _, hp₁, hp₂, _⟩ := hadm; have hT : 0 < T := by linarith [hadm.three_lt_T]
  have hm_lt : |m| < 1 := abs_slopeM_lt_one ha₂ ha₂₁
  have hm_le : ∀ k : ℕ, ∀ r ≥ 0, |m| ^ k * r ≤ r :=
    fun k r hr ↦ mul_le_of_le_one_left hr (pow_le_one₀ (abs_nonneg _) hm_lt.le (n := k))
  have hxStar_per : Function.Periodic xStar T := periodic_periodicExtend hT.ne' _
  have hxStar_eq : ∀ u ∈ Icc 0 T, xStar u = sp h u :=
    fun u hu ↦ smoothedPeriodic_eq_smoothedPiece_of_mem_Icc hadm hfix hu
  have hxStar0 : xStar 0 = h := by rw [hxStar_eq 0 ⟨le_rfl, hT.le⟩]; simp [sp, smoothedPiece_apply]
  obtain ⟨η_adm, hη_adm, hball⟩ := hadm.exists_ball
  let η₀ := min (δ / 5) η_adm; have hη₀ : 0 < η₀ := lt_min (by positivity) hη_adm
  have hLip : ∀ h₁ h₂ {t : ℝ}, 0 ≤ t → |sp h₁ t - sp h₂ t| ≤ 5 * |h₁ - h₂| :=
    smoothedPiece_lipschitz hδ ha₂ ha₂₁ hadm.delta_lt_a1 hp₁ hp₂
  have hcore : ∀ φ x : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) → (∀ s ∈ Icc (-1 : ℝ) 0,
      |φ s - xStar s| < η₀) → IsForwardDDESol a f φ x →
      ∀ t ≥ 0, |x t - xStar t| ≤ 5 * |m| ^ Nat.floor (t / T) * |φ 0 - h| := by
    intro φ x hφ_cont hφ_close hsol
    have hφ0 : |φ 0 - h| < η₀ := by simpa [hxStar0] using hφ_close 0 ⟨by norm_num, le_rfl⟩
    have hck : ∀ k : ℕ, ContinuousOn (fun s ↦ x (s + (k : ℝ) * T)) (Icc (-1) 0) := fun k ↦
      ((isForwardDDESol_iff _ _ _ _).mp hsol).2.1.comp (continuous_id.add
        continuous_const).continuousOn fun s hs ↦ mem_Ici.mpr (by
          have : (0 : ℝ) ≤ (k : ℝ) * T := mul_nonneg k.cast_nonneg hT.le; linarith [hs.1])
    have haB := abs_aDelta_le ha₂₁.le hδ hp₁ hp₂; have hfB := abs_fDelta_le_one hδ
    have hstep : ∀ k : ℕ, (∀ s ∈ Icc (-1 : ℝ) 0, δ ≤ x (s + (k : ℝ) * T)) → |x ((k : ℝ) * T) - h| ≤
        |m| ^ k * |φ 0 - h| → SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ (x ((k : ℝ) * T)) ∧
        ∀ u ∈ Icc 0 T, x (u + (k : ℝ) * T) = sp (x ((k : ℝ) * T)) u := fun k hgk hbk ↦
      have hadmk := hball _ (hbk.trans_lt ((hm_le k _ (abs_nonneg _)).trans_lt
        (hφ0.trans_le (min_le_right _ _))))
      ⟨hadmk, fun u hu ↦ (eqOn_of_isForwardDDESol (measurable_aDelta hδ hp₁ hp₂)
        (measurable_fDelta hδ) haB hfB (isForwardDDESol_shift_nat_mul_period hT.le
          (periodic_aDelta hT.ne' δ) hsol k) ((isC1ForwardDDESol_stepSol
          (continuous_aDelta hδ hp₁ hp₂) (continuous_fDelta hδ) haB hfB (hck k)).isForwardDDESol)
        u (by linarith [hu.1])).trans (stepSol_eq_smoothedPiece_on_Icc hadmk (hck k) (by simp)
        hgk u hu)⟩
    have h_ind : ∀ k : ℕ, (∀ s ∈ Icc (-1 : ℝ) 0, δ ≤ x (s + (k : ℝ) * T)) ∧
        |x ((k : ℝ) * T) - h| ≤ |m| ^ k * |φ 0 - h| := fun k ↦ by
      induction k with
      | zero =>
        have hx0 := ((isForwardDDESol_iff _ _ _ _).mp hsol).1
        refine ⟨fun s hs ↦ ?_, by simp [hx0 0 ⟨by norm_num, le_rfl⟩]⟩
        simp only [Nat.cast_zero, zero_mul, add_zero]; rw [hx0 s hs]
        linarith [(abs_lt.mp ((hφ_close s hs).trans_le (min_le_left _ _))).1, hlow s hs]
      | succ k ih =>
        obtain ⟨hadmk, heqk⟩ := hstep k ih.1 ih.2; set xk := x ((k : ℝ) * T)
        refine ⟨fun s hs ↦ ?_, ?_⟩
        · have hsT : s + T ∈ Icc 0 T := ⟨by linarith [hs.1, hadm.three_lt_T], by linarith [hs.2]⟩
          have hlip := hLip xk h hsT.1; rw [← hxStar_eq (s + T) hsT, hxStar_per s] at hlip
          have hbd : |x ((s + T) + (k : ℝ) * T) - xStar s| < δ := by
            rw [heqk _ hsT]; linarith [hlip, ih.2, hm_le k |φ 0 - h| (abs_nonneg _),
              hφ0.trans_le (min_le_left _ _)]
          rw [show s + ((k + 1 : ℕ) : ℝ) * T = (s + T) + (k : ℝ) * T by push_cast; ring]
          linarith [(abs_lt.mp hbd).1, hlow s hs]
        · have hdiff : smoothedReturnMap a₁ a₂ p₁ p₂ δ xk - smoothedReturnMap a₁ a₂ p₁ p₂ δ h =
              m * (xk - h) := by rw [smoothedReturnMap_apply, smoothedReturnMap_apply]; ring
          have hper : sp xk T = smoothedReturnMap a₁ a₂ p₁ p₂ δ xk :=
            smoothedPiece_at_period hadmk
          rw [hfix] at hdiff; rw [show ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T by push_cast; ring,
            heqk T ⟨hT.le, le_rfl⟩, hper, hdiff, abs_mul, pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left ih.2 (abs_nonneg _)
    intro t ht; let k := Nat.floor (t / T); let u := t - (k : ℝ) * T
    have hu : u ∈ Icc 0 T := ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht
      hT.le))), sub_le_iff_le_add'.mpr (by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one
      (t / T))])⟩
    obtain ⟨hgk, hbk⟩ := h_ind k
    have hxt : x t = sp (x ((k : ℝ) * T)) u := by
      rw [show t = u + (k : ℝ) * T by dsimp [u]; ring]; exact (hstep k hgk hbk).2 u hu
    have hxst : xStar t = sp h u := by
      rw [show t = u + (k : ℝ) * T by dsimp [u]; ring, hxStar_per.nat_mul k u, hxStar_eq u hu]
    rw [hxt, hxst]; exact ((hLip _ _ hu.1).trans (mul_le_mul_of_nonneg_left hbk
      (by norm_num))).trans_eq (by ring)
  refine (isAsymptoticallyStablePeriodicSol_iff _ _ _).mpr ⟨fun ε hε ↦ ?_, ?_⟩
  · refine ⟨min (ε / 5) η₀, lt_min (by positivity) hη₀, fun φ x hc hcl hs t ht ↦ ?_⟩
    have hφ0 : |φ 0 - h| < ε / 5 := by
      rw [← hxStar0]; exact (hcl 0 ⟨by norm_num, le_rfl⟩).trans_le (min_le_left _ _)
    linarith [hcore φ x hc (fun s hs ↦ (hcl s hs).trans_le (min_le_right _ _)) hs t ht,
      hm_le (Nat.floor (t / T)) _ (abs_nonneg (φ 0 - h))]
  · refine ⟨η₀, hη₀, fun φ x hφ_cont hφ_close hsol ↦ ?_⟩
    have hpow : Tendsto (fun k : ℕ ↦ 5 * |m| ^ k * |φ 0 - h|) atTop (𝓝 0) := by
      simpa [mul_assoc] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
        hm_lt).mul_const |φ 0 - h|).const_mul 5
    have hfl : Tendsto (fun t : ℝ ↦ Nat.floor (t / T)) atTop atTop := tendsto_atTop_atTop.mpr
      fun N ↦ ⟨(N : ℝ) * T, fun t ht ↦ Nat.le_floor ((le_div_iff₀ hT).mpr ht)⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]; exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hpow.comp hfl) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hcore φ x hφ_cont hφ_close hsol t ht⟩)
/-- Under `FixedShapeAdmissible`, for all sufficiently small `δ > 0`, `smoothedFixedPeriodicSol`
is a `C¹` slowly oscillating asymptotically stable `(p₁ + p₂)`-periodic solution of the smoothed
DDE. -/
theorem exists_smoothedFixedPeriodicSol {a₁ a₂ p₁ p₂ : ℝ}
    (hf : FixedShapeAdmissible a₁ a₂ p₁ p₂) : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      IsC1PeriodicDDESol (aDelta a₁ a₂ p₁ p₂ δ) (fDelta δ) (p₁ + p₂)
        (smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ) ∧
      IsSlowlyOscillating (smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ) ∧
      IsAsymptoticallyStablePeriodicSol (aDelta a₁ a₂ p₁ p₂ δ) (fDelta δ)
        (smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ) := by
  obtain ⟨δ₁, hδ₁, η₁, hη₁, hadm_ball⟩ := smoothedShapeAdmissible_of_fixedShapeAdmissible hf
  have ha₁ := hf.a1_pos; have ha₂ := hf.a2_pos; have ha₂₁ := hf.a2_lt_a1
  set hStar := fixedHeight a₁ a₂ p₁ p₂; set t₁Star := firstZero a₁ hStar
  set δ₀ := min δ₁ (min (a₁ * (p₁ + p₂ - (t₁Star + 3)) / 2)
    (min (a₁ * (p₁ - (t₁Star + 2)) / (2 + a₁)) (hStar / (2 + (a₁ - a₂) / 4))))
  have hδ₀ : 0 < δ₀ := by simp only [δ₀, lt_min_iff]; exact ⟨hδ₁, div_pos (mul_pos ha₁
    (by linarith [hf.t1_add_three_lt_period])) two_pos, div_pos (mul_pos ha₁ (by linarith
    [hf.t1_add_two_lt_p1])) (by positivity), div_pos hf.fixedHeight_pos (by linarith)⟩
  refine ⟨δ₀, hδ₀, fun δ ⟨hδ0, hδ_lt⟩ ↦ ?_⟩; simp only [δ₀, lt_min_iff] at hδ_lt
  set hδ := smoothedFixedHeight a₁ a₂ p₁ p₂ δ
  have hadm := hadm_ball δ ⟨hδ0, hδ_lt.1⟩ hδ (by rw [sub_self, abs_zero]; exact hη₁)
  have hfix := smoothedReturnMap_fixedHeight (p₁ := p₁) (p₂ := p₂) ha₁.ne' ha₂₁.ne' δ
  have ht1_eq : smoothedFirstZero a₁ a₂ δ hδ = t₁Star := by
    dsimp [hδ, t₁Star]; rw [smoothedFirstZero_apply, smoothedFixedHeight_apply, firstZero_apply]
    ring
  have hlow : ∀ s ∈ Icc (-1 : ℝ) 0, 2 * δ ≤ smoothedPeriodic a₁ a₂ p₁ p₂ δ hδ s := fun s hs ↦ by
    have hT : 0 < p₁ + p₂ := by linarith [hadm.three_lt_T]
    have hsT : s + (p₁ + p₂) ∈ Icc 0 (p₁ + p₂) :=
      ⟨by linarith [hs.1, hadm.three_lt_T], by linarith [hs.2]⟩
    rw [smoothedPeriodic_apply, ← periodic_periodicExtend hT.ne' _ s, ← smoothedPeriodic_apply
      a₁ a₂ p₁ p₂ δ hδ (s + (p₁ + p₂)), smoothedPeriodic_eq_smoothedPiece_of_mem_Icc hadm hfix hsT]
    rcases le_or_gt (s + (p₁ + p₂)) (p₁ - δ) with hle | hgt
    · rw [smoothedPiece_eq_right hadm ⟨by linarith [hadm.div_lt_half, hadm.2.2.2.2.2.2.2.2.2.1,
        hs.1, hδ0], hle⟩, ht1_eq]
      have hge := mul_le_mul_of_nonneg_left
        (by linarith [hs.1] : p₁ + p₂ - (t₁Star + 3) ≤ s + (p₁ + p₂) - t₁Star - 2) ha₁.le
      linarith [(lt_div_iff₀ (two_pos : (0 : ℝ) < 2)).mp hδ_lt.2.1]
    have hm := (smoothedPiece_tail hadm).2 (s + (p₁ + p₂)) ⟨hgt.le, hsT.2⟩; rw [hfix] at hm
    have hb1 : 2 * δ ≤ smoothedPiece a₁ a₂ p₁ p₂ δ hδ (p₁ - δ) := by
      rw [smoothedPiece_eq_right hadm ⟨by linarith [hadm.div_lt_half, hadm.2.2.2.2.2.2.2.1],
        le_rfl⟩, ht1_eq]; have h1 := (lt_div_iff₀ (by linarith)).mp hδ_lt.2.2.1; linarith
    have hb2 : 2 * δ ≤ hδ := by
      rw [show hδ = hStar - (a₁ - a₂) / 4 * δ from smoothedFixedHeight_apply _ _ _ _ _]
      have h2 := (lt_div_iff₀ (by linarith)).mp hδ_lt.2.2.2; linarith
    exact (le_min hb1 hb2).trans hm
  rw [smoothedFixedPeriodicSol_def]; exact ⟨isC1PeriodicDDESol_smoothedPeriodic hadm hfix,
    isSlowlyOscillating_smoothedPeriodic hadm hfix,
    isAsymptoticallyStablePeriodicSol_smoothedPeriodic hadm hfix hlow⟩

end PeriodicSolutions
end Papers.arxiv_2402_08197
