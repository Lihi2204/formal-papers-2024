/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.WeakDecayAux

import PaperLib.Analysis.PDE.RealLineHelmholtz.Resolvent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Virial Functional Differentiation and Term Bounds for Weak Decay

This file proves the time-differentiation identities and termwise virial estimates for both:

1. The `tanh` virial functional for `Theorem \ref{WeakDecay}` and its `b`-family extension
   (`0 < b ≤ 3`, `0 ≤ a < 1`, polynomial `L¹(ℝ)` growth), yielding
   `integrableOn_sechSqWeight_bFamilyDensity`.
2. The critical `c = 2 / 3` virial functional `virialTwoThirdsFun` for `Theorem \ref{TH3}`,
   proving `hasDerivAt_virialTwoThirdsFun` and the four term bounds
   `virialTwoThirds_m1_le`, `virialTwoThirds_m2_le`, `virialTwoThirds_m3_le`, and
   `virialTwoThirds_m5_le`.

## Main declarations

* `Papers.«arxiv-2408.07043».sechSqWeight_one_le_of_abs_le_one`,
  `Papers.«arxiv-2408.07043».continuousOn_inv_mul_log`
* `Papers.«arxiv-2408.07043».integrableOn_sechSqWeight_bFamilyDensity`
* `Papers.«arxiv-2408.07043».hasDerivAt_virialTwoThirdsFun`
* `Papers.«arxiv-2408.07043».virialTwoThirds_m1_le`,
  `Papers.«arxiv-2408.07043».virialTwoThirds_m2_le`,
  `Papers.«arxiv-2408.07043».virialTwoThirds_m3_le`,
  `Papers.«arxiv-2408.07043».virialTwoThirds_m5_le`

## Source correspondence

* `preprint.tex`: virial functionals and derivative estimates in
  Sections 1 and 3 (`Theorem \ref{WeakDecay}`, `Theorem \ref{TH3}`, `Lemma 3.1`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma continuous_tanhWeight : Continuous tanhWeight :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanhWeight x).continuousAt

/-- Lower bound `sech² 1 ≤ sech² y` whenever `|y| ≤ 1`. -/
theorem sechSqWeight_one_le_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    sechSqWeight 1 ≤ sechSqWeight y := by
  rw [sechSqWeight_def, sechSqWeight_def]
  have hc : Real.cosh y ≤ Real.cosh 1 := (Real.cosh_le_cosh).mpr (by rwa [abs_one])
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos 1).le)
    (inv_anti₀ (Real.cosh_pos y) hc) 2

/-- Continuity of `t ↦ (t * log t)⁻¹` on `(T₀, ∞)` whenever `1 ≤ T₀`. -/
theorem continuousOn_inv_mul_log {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Ioi T₀) := fun t ht ↦ by
  have ht1 : 1 < t := hT₀.trans_lt (mem_Ioi.mp ht)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  exact ((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).inv₀
    (mul_pos ht0 (Real.log_pos ht1)).ne').continuousWithinAt

/-! ### Virial functional differentiation and weighted ray integrability for `WeakDecay` -/

private lemma hasDerivAt_virialTanhFun {b a : ℝ} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 1 < t) :
    let c : ℝ := 1 - a
    let lam : ℝ := scaleLambda c t
    let mu : ℝ := scaleMu c t
    let lam' : ℝ := (t ^ (c - 1) / Real.log t) * (c - 1 / Real.log t)
    let mu' : ℝ := t ^ (-c) * Real.log t * ((1 - c) * Real.log t + 2)
    let J : ℝ → ℝ := fun s ↦ (scaleMu c s)⁻¹ *
      ∫ x : ℝ, tanhWeight (x / scaleLambda c s) * h1ValueL (u s) x
    HasDerivAt J
      (-(mu' / mu) * J t - mu⁻¹ * (lam' / lam) *
          (∫ x : ℝ, (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x) +
        (t * Real.log t)⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) * bFamilyFlux b (u t) x)) t := by
  intro c lam mu lam' mu' J
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlam_pos : 0 < lam := scaleLambda_pos c ht
  have hmu_pos : 0 < mu := scaleMu_pos c ht
  let f : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun s ↦
    if hs : 0 ≤ s then h1ValueL1 (u s) (hu1 s hs) else 0
  let f' : Lp ℝ 1 (volume : Measure ℝ) := -bFamilyFluxDerivL1 b (u t)
  have hf_d : HasDerivWithinAt f f' (Ici 0) t :=
    hasDerivWithinAt_l1_of_isWeakBFamilySolution hw hu1 t (mem_Ici.mpr ht0.le)
  let a₀ : ℝ := (1 + t) / 2
  have ha₀ : 1 < a₀ := by dsimp only [a₀]; linarith
  have ha₀0 : 0 < a₀ := zero_lt_one.trans ha₀
  have hlog_a₀ : 0 < Real.log a₀ := Real.log_pos ha₀
  let I₀ : Set ℝ := Icc a₀ (t + 1)
  have hI₀ : I₀ ∈ 𝓝[Ici (0 : ℝ)] t :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by dsimp only [a₀]; linarith) (by linarith))
  let w : ℝ → ℝ → ℝ := fun s x ↦ tanhWeight (x / scaleLambda c s)
  let w' : ℝ → ℝ := fun x ↦ -(lam' / lam) * (x / lam) * sechSqWeight (x / lam)
  let B : ℝ := a₀⁻¹ * (|c| + (Real.log a₀)⁻¹)
  have hB : 0 ≤ B := by positivity
  have hw_meas : ∀ s ∈ I₀, AEStronglyMeasurable (w s) volume := fun s _ ↦
    (continuous_tanhWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
  have hw'_meas : AEStronglyMeasurable w' volume :=
    ((continuous_const.mul (continuous_id.div_const _)).mul
      (continuous_sechSqWeight.comp (continuous_id.div_const _))).aestronglyMeasurable
  have hw_bd : ∀ s ∈ I₀, ∀ x : ℝ, |w s x| ≤ 1 := fun _ _ _ ↦ abs_tanhWeight_le_one _
  have hw_pt_d : ∀ (r : ℝ), 1 < r → ∀ (x : ℝ),
      HasDerivAt (fun s ↦ w s x)
        (-(((r ^ (c - 1) / Real.log r) * (c - 1 / Real.log r)) / scaleLambda c r) *
          (x / scaleLambda c r) * sechSqWeight (x / scaleLambda c r)) r := fun r hr x ↦ by
    have hr_lam : 0 < scaleLambda c r := scaleLambda_pos c hr
    let lr' := (r ^ (c - 1) / Real.log r) * (c - 1 / Real.log r)
    have hd_arg : HasDerivAt (fun s ↦ x / scaleLambda c s)
        (-(lr' / scaleLambda c r) * (x / scaleLambda c r)) r := by
      refine ((hasDerivAt_const r x).div (hasDerivAt_scaleLambda c hr)
        hr_lam.ne').congr_deriv ?_
      dsimp only [lr']; simp only [zero_mul, zero_sub]; field_simp [hr_lam.ne']
    refine ((hasDerivAt_tanhWeight (x / scaleLambda c r)).comp r hd_arg).congr_deriv ?_
    simp only [div_eq_mul_inv]; dsimp only [lr']; ring
  have hw_lip : ∀ s ∈ I₀, ∀ x : ℝ, |w s x - w t x| ≤ B * |s - t| := fun s hs x ↦ by
    have ht_mem : t ∈ I₀ := ⟨by dsimp only [a₀]; linarith, by linarith⟩
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun r ↦ w r x) (C := B)
      (fun r hr ↦ (hw_pt_d r (ha₀.trans_le (mem_Icc.mp hr).1) x).differentiableAt)
      (fun r hr ↦ by
        have hr1 : 1 < r := ha₀.trans_le (mem_Icc.mp hr).1
        have hr0 : 0 < r := zero_lt_one.trans hr1
        have hlog_r_ge : Real.log a₀ ≤ Real.log r := Real.log_le_log ha₀0 (mem_Icc.mp hr).1
        have hlog_r_pos : 0 < Real.log r := hlog_a₀.trans_le hlog_r_ge
        rw [(hw_pt_d r hr1 x).deriv, Real.norm_eq_abs]
        have hpow : r ^ (c - 1) / r ^ c = r⁻¹ := by
          rw [← Real.rpow_sub hr0]; ring_nf; exact Real.rpow_neg_one r
        have hratio : ((r ^ (c - 1) / Real.log r) * (c - 1 / Real.log r)) / scaleLambda c r =
            r⁻¹ * (c - 1 / Real.log r) := by
          rw [scaleLambda_def]
          calc ((r ^ (c - 1) / Real.log r) * (c - 1 / Real.log r)) / (r ^ c / Real.log r)
              = (r ^ (c - 1) / r ^ c) * (c - 1 / Real.log r) := by field_simp [hlog_r_pos.ne']
            _ = r⁻¹ * (c - 1 / Real.log r) := by rw [hpow]
        have hratio_bd : |r⁻¹ * (c - 1 / Real.log r)| ≤ B := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)]
          have h1 : r⁻¹ ≤ a₀⁻¹ := (inv_le_inv₀ hr0 ha₀0).mpr (mem_Icc.mp hr).1
          have h2 : |c - 1 / Real.log r| ≤ |c| + (Real.log a₀)⁻¹ := by
            have hinv : |1 / Real.log r| ≤ (Real.log a₀)⁻¹ := by
              rw [one_div, abs_inv, abs_of_pos hlog_r_pos]
              exact (inv_le_inv₀ hlog_r_pos hlog_a₀).mpr hlog_r_ge
            exact (abs_sub _ _).trans (add_le_add le_rfl hinv)
          exact mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.mpr ha₀0.le)
        have heq_m : |-(((r ^ (c - 1) / Real.log r) * (c - 1 / Real.log r)) / scaleLambda c r) *
              (x / scaleLambda c r) * sechSqWeight (x / scaleLambda c r)| =
            |r⁻¹ * (c - 1 / Real.log r)| *
              |(x / scaleLambda c r) * sechSqWeight (x / scaleLambda c r)| := by
          rw [hratio, mul_assoc, abs_mul, abs_neg]
        rw [heq_m]
        calc |r⁻¹ * (c - 1 / Real.log r)| *
              |(x / scaleLambda c r) * sechSqWeight (x / scaleLambda c r)|
            ≤ B * 1 := mul_le_mul hratio_bd (abs_mul_sechSqWeight_le_one _) (abs_nonneg _) hB
          _ = B := mul_one B)
      (convex_Icc a₀ (t + 1)) ht_mem hs
    simpa only [Real.norm_eq_abs] using hmv
  have hI_d := hasDerivWithinAt_integral_mul_lpOne (mem_Ici.mpr ht0.le) hf_d hI₀ hB hw_meas
    hw'_meas hw_bd (fun x ↦ (hw_pt_d t ht x).hasDerivWithinAt) hw_lip
  have hI_at : HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, w s x * f s x)
      (∫ x : ℝ, w' x * f t x + w t x * f' x) t := hI_d.hasDerivAt (Ici_mem_nhds ht0)
  have hI_congr : (fun s : ℝ ↦ ∫ x : ℝ, w s x * f s x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ x : ℝ, tanhWeight (x / scaleLambda c s) * h1ValueL (u s) x := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
    refine integral_congr_ae ?_
    have hf_ae : (f s : ℝ → ℝ) =ᵐ[volume] h1ValueL (u s) := by
      dsimp only [f]; rw [dite_eq_left hs0]; exact h1ValueL1_ae (u s) (hu1 s hs0)
    filter_upwards [hf_ae] with x hx; dsimp only [w]; rw [hx]
  have hI_at' := hI_at.congr_of_eventuallyEq (Filter.EventuallyEq.symm hI_congr)
  have hmu_d : HasDerivAt (fun s ↦ (scaleMu c s)⁻¹) (-mu' / mu ^ 2) t :=
    (hasDerivAt_scaleMu c ht).inv hmu_pos.ne'
  refine (hmu_d.mul hI_at').congr_deriv ?_
  have hw'_int : Integrable (fun x : ℝ ↦ w' x * f t x) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp (f t))).bdd_mul hw'_meas (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; dsimp only [w']; rw [mul_assoc, abs_mul, abs_neg]
      calc |lam' / lam| * |(x / lam) * sechSqWeight (x / lam)|
          ≤ |lam' / lam| * 1 := mul_le_mul_of_nonneg_left (abs_mul_sechSqWeight_le_one _)
            (abs_nonneg _)
        _ = |lam' / lam| := mul_one _)
  have hw_f'_int : Integrable (fun x : ℝ ↦ w t x * f' x) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp f')).bdd_mul (hw_meas t ⟨by dsimp only [a₀]; linarith,
      by linarith⟩) (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_tanhWeight_le_one _)
  have hf_ae : (f t : ℝ → ℝ) =ᵐ[volume] h1ValueL (u t) := by
    dsimp only [f]; rw [dite_eq_left ht0.le]; exact h1ValueL1_ae (u t) (hu1 t ht0.le)
  have hf'_ae : (f' : ℝ → ℝ) =ᵐ[volume] fun x ↦ -bFamilyFluxDeriv b (u t) x := by
    dsimp only [f']
    filter_upwards [Lp.coeFn_neg (bFamilyFluxDerivL1 b (u t)), bFamilyFluxDerivL1_ae b (u t)]
      with x h1 h2
    rw [h1, Pi.neg_apply, h2]
  have hterm1 : ∫ x : ℝ, w' x * f t x = -(lam' / lam) *
      ∫ x : ℝ, (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hf_ae.mono fun x hx ↦ ?_)
    dsimp only [w']; rw [hx]; ring
  have hibp := integral_mul_bFamilyFluxDeriv_of_hasDerivAt b (u t)
    (η := fun x ↦ tanhWeight (x / lam)) (η' := fun x ↦ lam⁻¹ * sechSqWeight (x / lam))
    (fun x ↦ ((hasDerivAt_tanhWeight (x / lam)).comp x
      ((hasDerivAt_id' x).div_const lam)).congr_deriv (by ring))
    (continuous_const.mul (continuous_sechSqWeight.comp (continuous_id.div_const lam)))
    (M := 1) (M' := lam⁻¹) (fun x ↦ abs_tanhWeight_le_one _) (fun x ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos), abs_of_pos (sechSqWeight_pos _)]
      exact mul_le_of_le_one_right (inv_pos.mpr hlam_pos).le (sechSqWeight_le_one _))
  have hterm2 : ∫ x : ℝ, w t x * f' x =
      lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * bFamilyFlux b (u t) x := by
    have h1 :
        ∫ x : ℝ, w t x * f' x = -∫ x : ℝ, tanhWeight (x / lam) * bFamilyFluxDeriv b (u t) x := by
      rw [← integral_neg]
      refine integral_congr_ae (hf'_ae.mono fun x hx ↦ ?_)
      dsimp only [w]; rw [hx]; ring
    rw [h1, hibp, neg_neg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; ring
  have hmul := scaleLambda_mul_scaleMu c ht
  rw [integral_add hw'_int hw_f'_int, hterm1, hterm2]
  dsimp only [J, lam, mu]
  rw [← hmul, mul_comm (scaleLambda c t) (scaleMu c t), mul_inv]
  field_simp [hlam_pos.ne', hmu_pos.ne']; ring

/-- Weighted ray integrability of `sech²(x / λ_{1-a}(t)) * bFamilyDensity b (u t)` for
`0 < b ≤ 3`, `0 ≤ a < 1`, and `L¹`-bounded-growth weak `b`-family solutions `u`. -/
theorem integrableOn_sechSqWeight_bFamilyDensity {b a : ℝ} (hb0 : 0 < b) (hb3 : b ≤ 3)
    (ha0 : 0 ≤ a) (ha1 : a < 1) {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C * (1 + t ^ 2) ^ (a / 2)) :
    ∃ T₀ : ℝ, 1 < T₀ ∧
      IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) * bFamilyDensity b (u t) x)
        (Ioi T₀) volume := by
  obtain ⟨C, hC_bd⟩ := hbd
  have hC0 : 0 ≤ C := by
    have hint0 : 0 ≤ ∫ x : ℝ, |h1ValueL (u 0) x| := integral_nonneg fun _ ↦ abs_nonneg _
    simpa using hint0.trans (hC_bd 0 le_rfl)
  let C' : ℝ := C * 2 ^ (a / 2)
  have hC'0 : 0 ≤ C' := by positivity
  have hu_l1_bd : ∀ t : ℝ, 1 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C' * t ^ a := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith
    have hpow : (1 + t ^ 2) ^ (a / 2) ≤ (2 * t ^ 2) ^ (a / 2) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    have hpow2 : (2 * t ^ 2) ^ (a / 2) = 2 ^ (a / 2) * t ^ a := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg t), ← Real.rpow_two t, ← Real.rpow_mul ht0]; ring_nf
    calc ∫ x : ℝ, |h1ValueL (u t) x| ≤ C * (1 + t ^ 2) ^ (a / 2) := hC_bd t ht0
      _ ≤ C * (2 * t ^ 2) ^ (a / 2) := mul_le_mul_of_nonneg_left hpow hC0
      _ = C' * t ^ a := by rw [hpow2]; dsimp only [C']; ring
  let c : ℝ := 1 - a
  have hc0 : 0 < c := sub_pos.mpr ha1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_scaleLambda_atTop hc0).eventually_ge_atTop 1)
  let T₀ : ℝ := max 3 T₁
  have hT₀_3 : 3 ≤ T₀ := le_max_left 3 T₁
  have hT₀_1 : 1 < T₀ := by linarith
  let J : ℝ → ℝ := fun s ↦ (scaleMu c s)⁻¹ *
    ∫ x : ℝ, tanhWeight (x / scaleLambda c s) * h1ValueL (u s) x
  have hJ_bd : ∀ t : ℝ, 1 < t → |J t| ≤ C' / (Real.log t) ^ 2 := fun t ht1 ↦ by
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hμ : 0 < scaleMu c t := scaleMu_pos c ht1
    have hint_le : |∫ x : ℝ, tanhWeight (x / scaleLambda c t) * h1ValueL (u t) x| ≤
        C' * t ^ a := by
      calc |∫ x : ℝ, tanhWeight (x / scaleLambda c t) * h1ValueL (u t) x|
          ≤ ∫ x : ℝ, |tanhWeight (x / scaleLambda c t) * h1ValueL (u t) x| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun x ↦ tanhWeight (x / scaleLambda c t) * h1ValueL (u t) x)
        _ ≤ ∫ x : ℝ, |h1ValueL (u t) x| := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              (hu1 t ht0.le).abs (.of_forall fun x ↦ ?_)
            dsimp only; rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_tanhWeight_le_one _)
        _ ≤ C' * t ^ a := hu_l1_bd t ht1.le
    dsimp only [J]; rw [abs_mul, abs_inv, abs_of_pos hμ]
    calc (scaleMu c t)⁻¹ * |∫ x : ℝ, tanhWeight (x / scaleLambda c t) * h1ValueL (u t) x|
        ≤ (scaleMu c t)⁻¹ * (C' * t ^ a) := by gcongr
      _ = C' / (Real.log t) ^ 2 := by
          rw [scaleMu_def, show 1 - c = a by dsimp only [c]; ring]
          field_simp [(Real.rpow_pos_of_pos ht0 a).ne']
  let C_err : ℝ := 5 * C'
  have hC_err0 : 0 ≤ C_err := by positivity
  let J' : ℝ → ℝ := fun t ↦
    let lam := scaleLambda c t
    let mu := scaleMu c t
    let lam' := (t ^ (c - 1) / Real.log t) * (c - 1 / Real.log t)
    let mu' := t ^ (-c) * Real.log t * ((1 - c) * Real.log t + 2)
    (-(mu' / mu) * J t) - mu⁻¹ * (lam' / lam) *
        (∫ x : ℝ, (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x) +
      (t * Real.log t)⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) * bFamilyFlux b (u t) x)
  let G' : ℝ → ℝ := fun t ↦ J' t + C_err * (t * (Real.log t) ^ 2)⁻¹
  have hG_d : ∀ t ∈ Ici T₀, HasDerivAt (fun s : ℝ ↦ J s - C_err * (Real.log s)⁻¹) (G' t) t :=
    fun t ht ↦ by
      have ht3 : 3 ≤ t := hT₀_3.trans (mem_Ici.mp ht)
      have ht1 : 1 < t := by linarith
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hlog0 : 0 < Real.log t := Real.log_pos ht1
      have hJ_d := hasDerivAt_virialTanhFun (a := a) hw hu1 ht1
      have hlog_inv_d : HasDerivAt (fun s : ℝ ↦ C_err * (Real.log s)⁻¹)
          (-(C_err * (t * (Real.log t) ^ 2)⁻¹)) t := by
        refine ((Real.hasDerivAt_log ht0.ne').inv hlog0.ne').const_mul C_err |>.congr_deriv ?_
        rw [mul_inv_rev]; ring
      exact (hJ_d.sub hlog_inv_d).congr_deriv (by dsimp only [G', J', J]; ring)
  have hG_ineq : ∀ t ∈ Ici T₀, (1 / 3 : ℝ) * (t * Real.log t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyDensity b (u t) x ≤ G' t := by
    intro t ht
    have ht3 : 3 ≤ t := hT₀_3.trans (mem_Ici.mp ht)
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog1 : 1 < Real.log t := one_lt_log_of_three_le ht3
    have hlog0 : 0 < Real.log t := zero_lt_one.trans hlog1
    have hlam_ge : 1 ≤ scaleLambda c t := hT₁ t ((le_max_right 3 T₁).trans (mem_Ici.mp ht))
    have hlam_pos : 0 < scaleLambda c t := scaleLambda_pos c ht1
    have hμ_pos : 0 < scaleMu c t := scaleMu_pos c ht1
    let lam' : ℝ := (t ^ (c - 1) / Real.log t) * (c - 1 / Real.log t)
    let mu' : ℝ := t ^ (-c) * Real.log t * ((1 - c) * Real.log t + 2)
    have hm1_bd : |-(mu' / scaleMu c t) * J t| ≤ (3 * C') * (t * (Real.log t) ^ 2)⁻¹ := by
      have hμ_ratio : |mu' / scaleMu c t| ≤ 3 * t⁻¹ := by
        rw [scaleMu_def, show 1 - c = a by dsimp only [c]; ring]
        have hpow : t ^ (-c) / t ^ a = t⁻¹ := by
          rw [← Real.rpow_sub ht0, show -c - a = -1 by dsimp only [c]; ring]
          exact Real.rpow_neg_one t
        have heq : mu' / (t ^ a * (Real.log t) ^ 2) = t⁻¹ * (a + 2 / Real.log t) := by
          dsimp only [mu']; rw [show 1 - c = a by dsimp only [c]; ring]
          calc t ^ (-c) * Real.log t * (a * Real.log t + 2) / (t ^ a * (Real.log t) ^ 2)
              = (t ^ (-c) / t ^ a) * ((a * Real.log t + 2) / Real.log t) := by
                field_simp [hlog0.ne']
            _ = t⁻¹ * (a + 2 / Real.log t) := by rw [hpow]; field_simp [hlog0.ne']
        rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
        have hmid : |a + 2 / Real.log t| ≤ 3 := by
          rw [abs_of_nonneg (by positivity)]
          linarith [div_le_self zero_le_two hlog1.le]
        exact (mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr ht0.le)).trans_eq (by ring)
      rw [abs_mul, abs_neg]
      calc |mu' / scaleMu c t| * |J t| ≤ (3 * t⁻¹) * (C' / (Real.log t) ^ 2) :=
            mul_le_mul hμ_ratio (hJ_bd t ht1) (abs_nonneg _) (by positivity)
        _ = (3 * C') * (t * (Real.log t) ^ 2)⁻¹ := by rw [mul_inv_rev]; ring
    have hm2_bd : |(scaleMu c t)⁻¹ * (lam' / scaleLambda c t) *
          ∫ x : ℝ, (x / scaleLambda c t) * sechSqWeight (x / scaleLambda c t) *
            h1ValueL (u t) x| ≤ (2 * C') * (t * (Real.log t) ^ 2)⁻¹ := by
      have hlam_ratio : |lam' / scaleLambda c t| ≤ 2 * t⁻¹ := by
        have hpow : t ^ (c - 1) / t ^ c = t⁻¹ := by
          rw [← Real.rpow_sub ht0]; ring_nf; exact Real.rpow_neg_one t
        have heq : lam' / scaleLambda c t = t⁻¹ * (c - 1 / Real.log t) := by
          dsimp only [lam']; rw [scaleLambda_def]
          calc (t ^ (c - 1) / Real.log t) * (c - 1 / Real.log t) / (t ^ c / Real.log t)
              = (t ^ (c - 1) / t ^ c) * (c - 1 / Real.log t) := by field_simp [hlog0.ne']
            _ = t⁻¹ * (c - 1 / Real.log t) := by rw [hpow]
        rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
        have hmid : |c - 1 / Real.log t| ≤ 2 := by
          have hinv : |1 / Real.log t| ≤ 1 := by
            rw [one_div, abs_inv, abs_of_pos hlog0]; exact inv_le_one_of_one_le₀ hlog1.le
          have hc1 : |c| ≤ 1 := by dsimp only [c]; rw [abs_of_nonneg hc0.le]; linarith
          exact (abs_sub _ _).trans (by linarith)
        exact (mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr ht0.le)).trans_eq (by ring)
      have hint_le : |∫ x : ℝ, (x / scaleLambda c t) * sechSqWeight (x / scaleLambda c t) *
            h1ValueL (u t) x| ≤ C' * t ^ a := by
        calc |∫ x : ℝ, (x / scaleLambda c t) * sechSqWeight (x / scaleLambda c t) *
              h1ValueL (u t) x|
            ≤ ∫ x : ℝ, |(x / scaleLambda c t) * sechSqWeight (x / scaleLambda c t) *
                h1ValueL (u t) x| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x ↦ (x / scaleLambda c t) * sechSqWeight (x / scaleLambda c t) *
                  h1ValueL (u t) x)
          _ ≤ ∫ x : ℝ, |h1ValueL (u t) x| := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
                (hu1 t ht0.le).abs (.of_forall fun x ↦ ?_)
              dsimp only; rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (abs_mul_sechSqWeight_le_one _)
          _ ≤ C' * t ^ a := hu_l1_bd t ht1.le
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hμ_pos]
      calc (scaleMu c t)⁻¹ * |lam' / scaleLambda c t| *
            |∫ x : ℝ, (x / scaleLambda c t) * sechSqWeight (x / scaleLambda c t) *
              h1ValueL (u t) x|
          ≤ (scaleMu c t)⁻¹ * (2 * t⁻¹) * (C' * t ^ a) := by gcongr
        _ = (2 * C') * (t * (Real.log t) ^ 2)⁻¹ := by
            rw [scaleMu_def, show 1 - c = a by dsimp only [c]; ring, mul_inv_rev]
            field_simp [(Real.rpow_pos_of_pos ht0 a).ne', ht0.ne', hlog0.ne']
    have hflux_ge : (1 / 3 : ℝ) * ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) *
          bFamilyDensity b (u t) x ≤
        ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyFlux b (u t) x := by
      have hw_c : Continuous fun x : ℝ ↦ sechSqWeight (x / scaleLambda c t) :=
        continuous_sechSqWeight.comp (continuous_id.div_const _)
      have hw_int : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda c t)) volume :=
        integrable_sechSqWeight.comp_div hlam_pos.ne'
      have hi_pot : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda c t) *
            bFamilyPotential b (u t) x) volume :=
        (integrable_bFamilyPotential b (u t)).bdd_mul hw_c.aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hi_fl : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda c t) *
            bFamilyFlux b (u t) x) volume :=
        (integrable_bFamilyFlux b (u t)).bdd_mul hw_c.aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hpot_le_fl : ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyPotential b (u t) x ≤
          ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyFlux b (u t) x := by
        refine integral_mono hi_pot hi_fl fun x ↦ ?_
        dsimp only; rw [bFamilyFlux_def]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
          (sechSqWeight_pos _).le
      have hswap : ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyPotential b (u t) x =
          ∫ y : ℝ, helmholtzConv1D (fun x ↦ sechSqWeight (x / scaleLambda c t)) y *
            bFamilyDensity b (u t) y := by
        have heq : (fun x : ℝ ↦ sechSqWeight (x / scaleLambda c t) * bFamilyPotential b (u t) x) =
            fun x ↦ sechSqWeight (x / scaleLambda c t) *
              helmholtzConv1D (bFamilyDensity b (u t)) x :=
          funext fun x ↦ by rw [bFamilyPotential_def]
        rw [heq]
        exact integral_mul_helmholtzConv1D_eq_of_integrable hw_int
          (integrable_bFamilyDensity b (u t))
      have hi_den : Integrable (fun y : ℝ ↦ sechSqWeight (y / scaleLambda c t) *
            bFamilyDensity b (u t) y) volume :=
        (integrable_bFamilyDensity b (u t)).bdd_mul hw_c.aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hi_conv : Integrable (fun y : ℝ ↦
            helmholtzConv1D (fun x ↦ sechSqWeight (x / scaleLambda c t)) y *
              bFamilyDensity b (u t) y) volume := by
        refine (integrable_bFamilyDensity b (u t)).bdd_mul
          (c := (1 / 2 : ℝ) * ∫ x : ℝ, |sechSqWeight (x / scaleLambda c t)|)
          (continuous_helmholtzConv1D_of_memLp
            (memLp_one_iff_integrable.mpr hw_int)).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        have hnn : 0 ≤ helmholtzConv1D (fun x ↦ sechSqWeight (x / scaleLambda c t)) y :=
          helmholtzConv1D_nonneg (.of_forall fun x ↦ (sechSqWeight_pos _).le) y
        rw [Real.norm_of_nonneg hnn]
        have hb := helmholtzConv1D_le_half_integral_abs hw_int y
        rwa [abs_of_nonneg hnn] at hb
      have hthird : (1 / 3 : ℝ) ≤ scaleLambda c t / (scaleLambda c t + 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hconv_ge : (1 / 3 : ℝ) * ∫ y : ℝ, sechSqWeight (y / scaleLambda c t) *
            bFamilyDensity b (u t) y ≤
          ∫ y : ℝ, helmholtzConv1D (fun x ↦ sechSqWeight (x / scaleLambda c t)) y *
            bFamilyDensity b (u t) y := by
        rw [← integral_const_mul]
        refine integral_mono (hi_den.const_mul _) hi_conv fun y ↦ ?_
        have hs_ge := sechSqWeight_le_helmholtzConv1D hlam_pos 0 y
        simp only [sub_zero] at hs_ge
        have hden_nn := bFamilyDensity_nonneg hb0.le hb3 (u t) y
        calc (1 / 3 : ℝ) * (sechSqWeight (y / scaleLambda c t) * bFamilyDensity b (u t) y)
            = ((1 / 3 : ℝ) * sechSqWeight (y / scaleLambda c t)) * bFamilyDensity b (u t) y := by
              ring
          _ ≤ (scaleLambda c t / (scaleLambda c t + 2) * sechSqWeight (y / scaleLambda c t)) *
                bFamilyDensity b (u t) y := by gcongr; exact (sechSqWeight_pos _).le
          _ ≤ helmholtzConv1D (fun x ↦ sechSqWeight (x / scaleLambda c t)) y *
                bFamilyDensity b (u t) y := mul_le_mul_of_nonneg_right hs_ge hden_nn
      exact hconv_ge.trans (hswap.symm ▸ hpot_le_fl)
    have htl_nn : 0 ≤ (t * Real.log t)⁻¹ := inv_nonneg.mpr (mul_pos ht0 hlog0).le
    have h1 := (abs_le.mp hm1_bd).1
    have h2 := (abs_le.mp hm2_bd).2
    have h3 : (1 / 3 : ℝ) * (t * Real.log t)⁻¹ *
          ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyDensity b (u t) x ≤
        (t * Real.log t)⁻¹ *
          ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyFlux b (u t) x := by
      rw [mul_assoc, mul_left_comm (1 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left hflux_ge htl_nn
    have hsplit_err : C_err * (t * (Real.log t) ^ 2)⁻¹ =
        (3 * C') * (t * (Real.log t) ^ 2)⁻¹ + (2 * C') * (t * (Real.log t) ^ 2)⁻¹ := by
      dsimp only [C_err]; ring
    dsimp only [G', J', lam', mu'] at *; rw [hsplit_err]; linarith
  have hG_nn : ∀ t ∈ Ioi T₀, 0 ≤ G' t := fun t ht ↦ by
    have ht1 : 1 < t := hT₀_1.trans (mem_Ioi.mp ht)
    have hlog : 0 < Real.log t := Real.log_pos ht1
    have hnonneg : 0 ≤ (1 / 3 : ℝ) * (t * Real.log t)⁻¹ *
        ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyDensity b (u t) x :=
      mul_nonneg (by positivity) (integral_nonneg fun x ↦
        mul_nonneg (sechSqWeight_pos _).le (bFamilyDensity_nonneg hb0.le hb3 (u t) x))
    exact hnonneg.trans (hG_ineq t (mem_Ioi.mp ht).le)
  have hG_mono : MonotoneOn (fun s ↦ J s - C_err * (Real.log s)⁻¹) (Ici T₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
      (fun t ht ↦ (hG_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_d t (mem_Ioi.mp (interior_Ici (a := T₀) ▸ ht)).le).hasDerivWithinAt)
      (fun t ht ↦ hG_nn t (interior_Ici (a := T₀) ▸ ht))
  obtain ⟨l, hl⟩ := monotoneOn_tendsto_atTop_of_bddAbove (M := C' + C_err) hG_mono fun t ht ↦ by
    have ht3 : 3 ≤ t := hT₀_3.trans (mem_Ici.mp ht)
    have hlog1 : 1 < Real.log t := one_lt_log_of_three_le ht3
    have hJ_le : J t ≤ C' := by
      calc J t ≤ C' / (Real.log t) ^ 2 := (abs_le.mp (hJ_bd t (by linarith))).2
        _ ≤ C' / 1 := div_le_div_of_nonneg_left hC'0 zero_lt_one (by nlinarith)
        _ = C' := div_one C'
    have hlog_inv : 0 ≤ C_err * (Real.log t)⁻¹ :=
      mul_nonneg hC_err0 (inv_nonneg.mpr (zero_lt_one.trans hlog1).le)
    linarith
  have hG'_int : IntegrableOn G' (Ioi T₀) volume := integrableOn_Ioi_deriv_of_nonneg' hG_d hG_nn hl
  have hcont_w : ∀ x : ℝ, ContinuousOn (fun t : ℝ ↦ sechSqWeight (x / scaleLambda c t)) (Ioi T₀) :=
    fun x t ht ↦ by
      have ht1 : 1 < t := hT₀_1.trans (mem_Ioi.mp ht)
      exact ((continuous_sechSqWeight.continuousAt).comp (continuousAt_const.div
        (hasDerivAt_scaleLambda c ht1).continuousAt (scaleLambda_pos c ht1).ne')).continuousWithinAt
  have hmeas_w : ∀ t ∈ Ioi T₀, AEStronglyMeasurable
      (fun x : ℝ ↦ sechSqWeight (x / scaleLambda c t)) volume := fun _ _ ↦
    (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
  have hbd_w : ∀ t ∈ Ioi T₀, ∀ x : ℝ, |sechSqWeight (x / scaleLambda c t)| ≤ 1 := fun _ _ _ ↦ by
    rw [abs_of_pos (sechSqWeight_pos _)]; exact sechSqWeight_le_one _
  have hsub : Ioi T₀ ⊆ Ici (0 : ℝ) := fun _ ht ↦ (zero_lt_one.trans (hT₀_1.trans ht)).le
  have hc1 := continuousOn_integral_weight_lp_sq hsub h1ValueL
    (isWeakBFamilySolution_def b u |>.mp hw).1 hmeas_w hbd_w hcont_w
  have hc2 := continuousOn_integral_weight_lp_sq hsub h1DerivL
    (isWeakBFamilySolution_def b u |>.mp hw).1 hmeas_w hbd_w hcont_w
  have hcont_den : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyDensity b (u t) x) (Ioi T₀) := by
    refine (continuousOn_inv_mul_log hT₀_1.le).mul
      (((hc1.const_mul (b / 2)).add (hc2.const_mul ((3 - b) / 2))).congr fun t ht ↦ ?_)
    have hw_c : Continuous fun x : ℝ ↦ sechSqWeight (x / scaleLambda c t) :=
      continuous_sechSqWeight.comp (continuous_id.div_const _)
    have hi1 : Integrable (fun x : ℝ ↦ (b / 2) * (sechSqWeight (x / scaleLambda c t) *
          (h1ValueL (u t) x) ^ 2)) volume :=
      ((integrable_h1ValueL_sq (u t)).bdd_mul hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)).const_mul _
    have hi2 : Integrable (fun x : ℝ ↦ ((3 - b) / 2) * (sechSqWeight (x / scaleLambda c t) *
          (h1DerivL (u t) x) ^ 2)) volume :=
      ((integrable_h1DerivL_sq (u t)).bdd_mul hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)).const_mul _
    rw [Pi.add_apply, ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [bFamilyDensity_def]; ring
  refine ⟨T₀, hT₀_1, (hG'_int.const_mul 3).mono' (hcont_den.aestronglyMeasurable measurableSet_Ioi)
    ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := hT₀_1.trans (mem_Ioi.mp ht)
  have htl0 : 0 ≤ (t * Real.log t)⁻¹ :=
    inv_nonneg.mpr (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).le
  have hint_nn : 0 ≤ ∫ x : ℝ, sechSqWeight (x / scaleLambda c t) * bFamilyDensity b (u t) x :=
    integral_nonneg fun x ↦ mul_nonneg (sechSqWeight_pos _).le
      (bFamilyDensity_nonneg hb0.le hb3 (u t) x)
  rw [Real.norm_of_nonneg (mul_nonneg htl0 hint_nn)]
  linarith [hG_ineq t (mem_Ioi.mp ht).le]

/-! ### Virial differentiation and termwise bounds for `Theorem \ref{TH3}` (`c = 2 / 3`) -/

/-- Time derivative of `virialTwoThirdsFun u` at any `t > 10`. -/
theorem hasDerivAt_virialTwoThirdsFun {b : ℝ} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hw : IsWeakBFamilySolution b u) {t : ℝ} (ht10 : 10 < t) :
    let lam := scaleLambda (2 / 3) t
    let eta := t ^ (2 / 3 : ℝ)
    let mu := scaleMu (2 / 3) t
    let lam' := (t ^ ((2 / 3 : ℝ) - 1) / Real.log t) * (2 / 3 - 1 / Real.log t)
    let mu' := t ^ (-(2 / 3 : ℝ)) * Real.log t * ((1 - 2 / 3) * Real.log t + 2)
    let w₁ : ℝ → ℝ := fun x ↦ expAbsWeight (x / lam)
    let w₂ : ℝ → ℝ := fun x ↦ expAbsWeight (x / eta)
    HasDerivAt (virialTwoThirdsFun u)
      (-(mu' / mu) * virialTwoThirdsFun u t -
        mu⁻¹ * (lam' / lam) * (∫ x : ℝ, (x / lam) * w₁ x * w₂ x * h1ValueL (u t) x) +
        mu⁻¹ * ((2 / 3 : ℝ) * t⁻¹) *
          (∫ x : ℝ, expAbsSigned (x / lam) * (|x| / eta) * w₂ x * h1ValueL (u t) x) +
        (t * Real.log t)⁻¹ * (∫ x : ℝ, w₁ x * w₂ x * bFamilyFlux b (u t) x) +
        (mu * eta)⁻¹ * (∫ x : ℝ, expAbsSigned (x / lam) *
          expAbsWeightDeriv (x / eta) * bFamilyFlux b (u t) x)) t := by
  intro lam eta mu lam' mu' w₁ w₂
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlam_pos : 0 < lam := scaleLambda_pos (2 / 3) ht1
  have hη_pos : 0 < eta := Real.rpow_pos_of_pos ht0 _
  have hμ_pos : 0 < mu := scaleMu_pos (2 / 3) ht1
  obtain ⟨W, W', hW_ae, hW'_ae, hW_d⟩ := hasDerivAt_virialExpWeightL2 ht10
  have hu_d : HasDerivAt (fun s ↦ h1ValueL (u s)) (-bFamilyFluxDeriv b (u t)) t :=
    ((isWeakBFamilySolution_iff_hasDerivWithinAt_l2 b u).mp hw |>.2 t ht0.le).hasDerivAt
      (Ici_mem_nhds ht0)
  have hI_d := (hasDerivWithinAt_integral_l2_pairing (s := Ici 0)
    hW_d.hasDerivWithinAt hu_d.hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht0)
  have hI_congr : (fun s : ℝ ↦ ∫ x : ℝ, W s x * h1ValueL (u s) x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ x : ℝ, expAbsSigned (x / scaleLambda (2 / 3) s) *
        expAbsWeight (x / s ^ (2 / 3 : ℝ)) * h1ValueL (u s) x := by
    filter_upwards [eventually_gt_nhds ht1] with s hs
    exact integral_congr_ae ((hW_ae s hs).mono fun x hx ↦ by dsimp only; rw [hx])
  have hI_d' := hI_d.congr_of_eventuallyEq (Filter.EventuallyEq.symm hI_congr)
  have hμ_d : HasDerivAt (fun s ↦ (scaleMu (2 / 3) s)⁻¹) (-mu' / mu ^ 2) t :=
    (hasDerivAt_scaleMu (2 / 3) ht1).inv hμ_pos.ne'
  have hM_eq : (fun s : ℝ ↦ (scaleMu (2 / 3) s)⁻¹ *
        ∫ x : ℝ, expAbsSigned (x / scaleLambda (2 / 3) s) *
          expAbsWeight (x / s ^ (2 / 3 : ℝ)) * h1ValueL (u s) x) = virialTwoThirdsFun u :=
    funext fun s ↦ (virialTwoThirdsFun_def u s).symm
  refine ((hμ_d.mul hI_d').congr_of_eventuallyEq (EventuallyEq.of_eq hM_eq.symm)).congr_deriv ?_
  have hw12_int : Integrable (fun x : ℝ ↦ (x / lam) * w₁ x * w₂ x * h1ValueL (u t) x) volume := by
    have hmem : MemLp (fun x : ℝ ↦ (x / lam) * w₁ x * w₂ x) 2 volume := by
      have hc : Continuous fun x : ℝ ↦ (x / lam) * w₁ x * w₂ x :=
        ((continuous_id.div_const _).mul (continuous_expAbsWeight.comp
          (continuous_id.div_const _))).mul
            (continuous_expAbsWeight.comp (continuous_id.div_const _))
      have hdom : Integrable (fun x : ℝ ↦
          lam⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|)))) volume :=
        (integrable_sq_mul_exp_neg_mul_abs (by positivity)).const_mul _
      refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
        (hdom.mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, sq_expAbsWeight_div x eta hη_pos]
      have h1 : (w₁ x) ^ 2 ≤ 1 := by
        have := expAbsWeight_le_one (x / lam); have := expAbsWeight_nonneg (x / lam); nlinarith
      calc (x / lam) ^ 2 * (w₁ x) ^ 2 * Real.exp (-((2 / eta) * |x|))
          ≤ (x / lam) ^ 2 * 1 * Real.exp (-((2 / eta) * |x|)) := by gcongr
        _ = lam⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|))) := by ring
    exact hmem.integrable_mul (Lp.memLp (h1ValueL (u t)))
  have hw3_int : Integrable (fun x : ℝ ↦
      expAbsSigned (x / lam) * (|x| / eta) * w₂ x * h1ValueL (u t) x) volume := by
    have hmem : MemLp (fun x : ℝ ↦ expAbsSigned (x / lam) * (|x| / eta) * w₂ x) 2 volume := by
      have hc : Continuous fun x : ℝ ↦ expAbsSigned (x / lam) * (|x| / eta) * w₂ x :=
        ((continuous_expAbsSigned.comp (continuous_id.div_const _)).mul
          (continuous_abs.div_const _)).mul (continuous_expAbsWeight.comp
          (continuous_id.div_const _))
      have hdom : Integrable (fun x : ℝ ↦
          eta⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|)))) volume :=
        (integrable_sq_mul_exp_neg_mul_abs (by positivity)).const_mul _
      refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
        (hdom.mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, sq_expAbsWeight_div x eta hη_pos]
      have h1 := sq_expAbsSigned_le_one (x / lam)
      calc (expAbsSigned (x / lam)) ^ 2 * (|x| / eta) ^ 2 * Real.exp (-((2 / eta) * |x|))
          ≤ 1 * (|x| / eta) ^ 2 * Real.exp (-((2 / eta) * |x|)) := by gcongr
        _ = eta⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|))) := by
            rw [div_pow, sq_abs]; ring
    exact hmem.integrable_mul (Lp.memLp (h1ValueL (u t)))
  have hterm1 : ∫ x : ℝ, W' x * h1ValueL (u t) x =
      -(lam' / lam) * (∫ x : ℝ, (x / lam) * w₁ x * w₂ x * h1ValueL (u t) x) +
        ((2 / 3 : ℝ) * t⁻¹) * (∫ x : ℝ, expAbsSigned (x / lam) * (|x| / eta) * w₂ x *
          h1ValueL (u t) x) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hw12_int.const_mul _) (hw3_int.const_mul _)]
    refine integral_congr_ae (hW'_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; dsimp only [w₁, w₂]; ring
  obtain ⟨hd_sp, hc_sp, hbd_sp, hbd'_sp⟩ := spatial_c1_virial_weight lam eta hlam_pos hη_pos
  have hibp := integral_mul_bFamilyFluxDeriv_of_hasDerivAt b (u t) hd_sp hc_sp hbd_sp hbd'_sp
  have hterm2 : ∫ x : ℝ, W t x * (-bFamilyFluxDeriv b (u t) : Lp ℝ 2 volume) x =
      lam⁻¹ * (∫ x : ℝ, w₁ x * w₂ x * bFamilyFlux b (u t) x) +
        eta⁻¹ * (∫ x : ℝ, expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) *
          bFamilyFlux b (u t) x) := by
    have hW_eq : ∫ x : ℝ, W t x * (-bFamilyFluxDeriv b (u t) : Lp ℝ 2 volume) x =
        -∫ x : ℝ, expAbsSigned (x / lam) * w₂ x * bFamilyFluxDeriv b (u t) x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hW_ae t ht1, Lp.coeFn_neg (bFamilyFluxDeriv b (u t))] with x hx1 hx2
      dsimp only [w₂]; rw [hx1, hx2, Pi.neg_apply]; ring
    have hfb := integrable_bFamilyFlux b (u t)
    have hi_a := (integrable_mul_expAbsWeight_mul hfb lam eta).const_mul lam⁻¹
    have hi_b : Integrable (fun x : ℝ ↦ eta⁻¹ * (expAbsSigned (x / lam) *
        expAbsWeightDeriv (x / eta) * bFamilyFlux b (u t) x)) volume := by
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ expAbsSigned (x / lam) *
          expAbsWeightDeriv (x / eta)) volume :=
        (continuous_expAbsSigned.comp (continuous_id.div_const _)).aestronglyMeasurable.mul
          (measurable_expAbsWeightDeriv.comp (measurable_id.div_const _)).aestronglyMeasurable
      exact (hfb.bdd_mul (c := 1) hm (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := abs_expAbsSigned_le_one (x / lam)
        have h2 := (abs_expAbsWeightDeriv_le (x / eta)).trans (expAbsWeight_le_one (x / eta))
        nlinarith [abs_nonneg (expAbsSigned (x / lam)),
          abs_nonneg (expAbsWeightDeriv (x / eta))])).const_mul eta⁻¹
    rw [hW_eq, hibp, neg_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi_a hi_b]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [w₁, w₂]; ring
  have hi1 : Integrable (fun x : ℝ ↦ W' x * h1ValueL (u t) x) volume :=
    (Lp.memLp W').integrable_mul (Lp.memLp (h1ValueL (u t)))
  have hi2 : Integrable (fun x : ℝ ↦ W t x * (-bFamilyFluxDeriv b (u t) : Lp ℝ 2 volume) x)
      volume :=
    (Lp.memLp (W t)).integrable_mul (Lp.memLp (-bFamilyFluxDeriv b (u t)))
  have hprod := scaleLambda_mul_scaleMu (2 / 3) ht1
  rw [integral_add hi1 hi2, hterm1, hterm2, virialTwoThirdsFun_def]
  rw [show (t * Real.log t)⁻¹ = mu⁻¹ * lam⁻¹ by rw [← hprod, mul_comm lam mu, mul_inv]]
  dsimp only [mu]; rw [mul_inv]; ring

/-- Bound on `M₁` in `Theorem \ref{TH3}` (`|M₁| ≤ 3 C (t log² t)⁻¹`). -/
theorem virialTwoThirds_m1_le {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} {C : ℝ}
    (hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ C) {t : ℝ} (ht10 : 10 < t) :
    let mu := scaleMu (2 / 3) t
    let mu' := t ^ (-(2 / 3 : ℝ)) * Real.log t * ((1 - 2 / 3) * Real.log t + 2)
    |(mu' / mu) * virialTwoThirdsFun u t| ≤ (3 * C) * (t * (Real.log t) ^ 2)⁻¹ := by
  intro mu mu'
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10.le
  have hlog0 : 0 < Real.log t := by linarith
  have hμ_ratio : |mu' / mu| ≤ 3 * t⁻¹ := by
    dsimp only [mu]; rw [scaleMu_def]
    have hpow : t ^ (-(2 / 3 : ℝ)) / t ^ (1 - 2 / 3 : ℝ) = t⁻¹ := by
      rw [← Real.rpow_sub ht0]; ring_nf; exact Real.rpow_neg_one t
    have heq : mu' / (t ^ (1 - 2 / 3 : ℝ) * (Real.log t) ^ 2) =
        t⁻¹ * ((1 - 2 / 3 : ℝ) + 2 / Real.log t) := by
      dsimp only [mu']
      calc t ^ (-(2 / 3 : ℝ)) * Real.log t * ((1 - 2 / 3) * Real.log t + 2) /
            (t ^ (1 - 2 / 3 : ℝ) * (Real.log t) ^ 2)
          = (t ^ (-(2 / 3 : ℝ)) / t ^ (1 - 2 / 3 : ℝ)) *
              (((1 - 2 / 3) * Real.log t + 2) / Real.log t) := by field_simp [hlog0.ne']
        _ = t⁻¹ * ((1 - 2 / 3 : ℝ) + 2 / Real.log t) := by
            rw [hpow]; field_simp [hlog0.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    have hmid : |(1 - 2 / 3 : ℝ) + 2 / Real.log t| ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [(div_le_one hlog0).mpr hlog2.le]
    exact (mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr ht0.le)).trans_eq (by ring)
  rw [abs_mul]
  calc |mu' / mu| * |virialTwoThirdsFun u t| ≤ (3 * t⁻¹) * (C / (Real.log t) ^ 2) :=
        mul_le_mul hμ_ratio (abs_virialTwoThirdsFun_le hbd ht1) (abs_nonneg _) (by positivity)
    _ = (3 * C) * (t * (Real.log t) ^ 2)⁻¹ := by rw [mul_inv_rev]; ring

/-- Young's inequality bound on `M₂` in `Theorem \ref{TH3}`. -/
theorem virialTwoThirds_m2_le (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2)
    {t : ℝ} (ht10 : 10 < t) :
    let lam := scaleLambda (2 / 3) t
    let eta := t ^ (2 / 3 : ℝ)
    let mu := scaleMu (2 / 3) t
    let lam' := (t ^ ((2 / 3 : ℝ) - 1) / Real.log t) * (2 / 3 - 1 / Real.log t)
    |mu⁻¹ * (lam' / lam) * ∫ x : ℝ, (x / lam) * expAbsWeight (x / lam) *
        expAbsWeight (x / eta) * h1ValueL (u t) x| ≤
      2 * (t * (Real.log t) ^ 4)⁻¹ +
        (2 * t * Real.log t)⁻¹ * ∫ x : ℝ, expAbsWeight (x / lam) *
          expAbsWeight (x / eta) * (h1ValueL (u t) x) ^ 2 := by
  intro lam eta mu lam'
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10.le
  have hlog0 : 0 < Real.log t := by linarith
  have hlam_pos : 0 < lam := scaleLambda_pos (2 / 3) ht1
  have hμ_pos : 0 < mu := scaleMu_pos (2 / 3) ht1
  have hlam'_pos : 0 < lam' := mul_pos (div_pos (Real.rpow_pos_of_pos ht0 _) hlog0) (by
    have : 1 / Real.log t < 1 / 2 := one_div_lt_one_div_of_lt two_pos hlog2
    linarith)
  have hlam'_le : lam' ≤ t ^ (-(1 / 3 : ℝ)) / Real.log t := by
    dsimp only [lam']; rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num]
    have hinv : 0 < 1 / Real.log t := one_div_pos.mpr hlog0
    exact mul_le_of_le_one_right (div_nonneg (Real.rpow_nonneg ht0.le _) hlog0.le)
      (by linarith)
  have hy_int1 : Integrable (fun x : ℝ ↦
      (x / lam) ^ 2 * expAbsWeight (x / lam) * expAbsWeight (x / eta)) volume := by
    have hdom : Integrable (fun x : ℝ ↦
        lam⁻¹ ^ 2 * (x ^ 2 * Real.exp (-(lam⁻¹ * |x|)))) volume :=
      (integrable_sq_mul_exp_neg_mul_abs (inv_pos.mpr hlam_pos)).const_mul _
    refine hdom.mono' (((continuous_id.div_const _).pow 2).mul
      (continuous_expAbsWeight.comp (continuous_id.div_const _)) |>.mul
        (continuous_expAbsWeight.comp (continuous_id.div_const _)) |>.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (expAbsWeight_nonneg _))
      (expAbsWeight_nonneg _)), mul_assoc]
    have hw1 : (x / lam) ^ 2 * (expAbsWeight (x / lam) * expAbsWeight (x / eta)) ≤
        (x / lam) ^ 2 * expAbsWeight (x / lam) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (expAbsWeight_nonneg _)
        (expAbsWeight_le_one _)) (sq_nonneg _)
    refine hw1.trans_eq ?_
    rw [expAbsWeight_def, abs_div, abs_of_pos hlam_pos]
    simp_rw [div_eq_mul_inv]; rw [mul_comm |x| lam⁻¹]; ring
  have hy_int2 := integrable_mul_expAbsWeight_mul (integrable_h1ValueL_sq (u t)) lam eta
  have hy_pt : ∀ x : ℝ, |(x / lam) * expAbsWeight (x / lam) * expAbsWeight (x / eta) *
        h1ValueL (u t) x| ≤
      ((1 / 2 : ℝ) * lam') * ((x / lam) ^ 2 * expAbsWeight (x / lam) * expAbsWeight (x / eta)) +
        ((1 / 2 : ℝ) * lam'⁻¹) * (expAbsWeight (x / lam) * expAbsWeight (x / eta) *
          (h1ValueL (u t) x) ^ 2) := fun x ↦ by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (expAbsWeight_nonneg _),
      abs_of_nonneg (expAbsWeight_nonneg _)]
    have hsq : |x / lam| * |h1ValueL (u t) x| ≤
        (1 / 2 : ℝ) * lam' * (x / lam) ^ 2 + (1 / 2 : ℝ) * lam'⁻¹ * (h1ValueL (u t) x) ^ 2 := by
      have h0 := sq_nonneg (Real.sqrt lam' * |x / lam| - Real.sqrt lam'⁻¹ * |h1ValueL (u t) x|)
      have hs1 : Real.sqrt lam' ^ 2 = lam' := Real.sq_sqrt hlam'_pos.le
      have hs2 : Real.sqrt lam'⁻¹ ^ 2 = lam'⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hlam'_pos.le)
      have hs12 : Real.sqrt lam' * Real.sqrt lam'⁻¹ = 1 := by
        rw [← Real.sqrt_mul hlam'_pos.le, mul_inv_cancel₀ hlam'_pos.ne', Real.sqrt_one]
      have ha1 : |x / lam| ^ 2 = (x / lam) ^ 2 := sq_abs _
      have ha2 : |h1ValueL (u t) x| ^ 2 = (h1ValueL (u t) x) ^ 2 := sq_abs _
      have hexp : (Real.sqrt lam' * |x / lam| - Real.sqrt lam'⁻¹ * |h1ValueL (u t) x|) ^ 2 =
          lam' * (x / lam) ^ 2 - 2 * (|x / lam| * |h1ValueL (u t) x|) +
            lam'⁻¹ * (h1ValueL (u t) x) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, hs1, hs2, ha1, ha2]
        calc lam' * (x / lam) ^ 2 -
              2 * (Real.sqrt lam' * |x / lam|) * (Real.sqrt lam'⁻¹ * |h1ValueL (u t) x|) +
              lam'⁻¹ * (h1ValueL (u t) x) ^ 2
            = lam' * (x / lam) ^ 2 -
                2 * (Real.sqrt lam' * Real.sqrt lam'⁻¹) * (|x / lam| * |h1ValueL (u t) x|) +
                lam'⁻¹ * (h1ValueL (u t) x) ^ 2 := by ring
          _ = lam' * (x / lam) ^ 2 - 2 * (|x / lam| * |h1ValueL (u t) x|) +
                lam'⁻¹ * (h1ValueL (u t) x) ^ 2 := by rw [hs12, mul_one]
      linarith
    calc |x / lam| * expAbsWeight (x / lam) * expAbsWeight (x / eta) * |h1ValueL (u t) x|
        = expAbsWeight (x / lam) * expAbsWeight (x / eta) * (|x / lam| * |h1ValueL (u t) x|) := by
          ring
      _ ≤ expAbsWeight (x / lam) * expAbsWeight (x / eta) *
            ((1 / 2 : ℝ) * lam' * (x / lam) ^ 2 +
              (1 / 2 : ℝ) * lam'⁻¹ * (h1ValueL (u t) x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))
      _ = _ := by ring
  have hy1_bd : ∫ x : ℝ, (x / lam) ^ 2 * expAbsWeight (x / lam) * expAbsWeight (x / eta) ≤
      4 * lam := by
    have hi_r : Integrable (fun x : ℝ ↦
        lam⁻¹ ^ 2 * (x ^ 2 * Real.exp (-(lam⁻¹ * |x|)))) volume :=
      (integrable_sq_mul_exp_neg_mul_abs (inv_pos.mpr hlam_pos)).const_mul _
    calc ∫ x : ℝ, (x / lam) ^ 2 * expAbsWeight (x / lam) * expAbsWeight (x / eta)
        ≤ ∫ x : ℝ, lam⁻¹ ^ 2 * (x ^ 2 * Real.exp (-(lam⁻¹ * |x|))) := by
          refine integral_mono hy_int1 hi_r fun x ↦ ?_
          have hw1 : (x / lam) ^ 2 * expAbsWeight (x / lam) * expAbsWeight (x / eta) ≤
              (x / lam) ^ 2 * expAbsWeight (x / lam) :=
            mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (expAbsWeight_nonneg _))
              (expAbsWeight_le_one _)
          refine hw1.trans_eq ?_
          rw [expAbsWeight_def, abs_div, abs_of_pos hlam_pos]
          simp_rw [div_eq_mul_inv]; rw [mul_comm |x| lam⁻¹]; ring
      _ = lam⁻¹ ^ 2 * (4 / (lam⁻¹) ^ 3) := by
          rw [integral_const_mul, integral_sq_mul_exp_neg_mul_abs (inv_pos.mpr hlam_pos)]
      _ = 4 * lam := by field_simp [hlam_pos.ne']
  have hint_le : |∫ x : ℝ, (x / lam) * expAbsWeight (x / lam) * expAbsWeight (x / eta) *
        h1ValueL (u t) x| ≤
      (1 / 2 : ℝ) * lam' * (4 * lam) +
        (1 / 2 : ℝ) * lam'⁻¹ * (∫ x : ℝ, expAbsWeight (x / lam) * expAbsWeight (x / eta) *
          (h1ValueL (u t) x) ^ 2) := by
    have hnorm : |∫ x : ℝ, (x / lam) * expAbsWeight (x / lam) * expAbsWeight (x / eta) *
          h1ValueL (u t) x| ≤
        ∫ x : ℝ, |(x / lam) * expAbsWeight (x / lam) * expAbsWeight (x / eta) *
          h1ValueL (u t) x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x : ℝ ↦ (x / lam) * expAbsWeight (x / lam) * expAbsWeight (x / eta) *
          h1ValueL (u t) x)
    calc |∫ x : ℝ, (x / lam) * expAbsWeight (x / lam) * expAbsWeight (x / eta) * h1ValueL (u t) x|
        ≤ ∫ x : ℝ, |(x / lam) * expAbsWeight (x / lam) * expAbsWeight (x / eta) *
            h1ValueL (u t) x| := hnorm
      _ ≤ ∫ x : ℝ, ((1 / 2 : ℝ) * lam') * ((x / lam) ^ 2 * expAbsWeight (x / lam) *
            expAbsWeight (x / eta)) + ((1 / 2 : ℝ) * lam'⁻¹) * (expAbsWeight (x / lam) *
              expAbsWeight (x / eta) * (h1ValueL (u t) x) ^ 2) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            ((hy_int1.const_mul _).add (hy_int2.const_mul _)) (.of_forall hy_pt)
      _ = ((1 / 2 : ℝ) * lam') * (∫ x : ℝ, (x / lam) ^ 2 * expAbsWeight (x / lam) *
              expAbsWeight (x / eta)) +
            ((1 / 2 : ℝ) * lam'⁻¹) * (∫ x : ℝ, expAbsWeight (x / lam) * expAbsWeight (x / eta) *
              (h1ValueL (u t) x) ^ 2) := by
          rw [integral_add (hy_int1.const_mul _) (hy_int2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (1 / 2 : ℝ) * lam' * (4 * lam) +
            (1 / 2 : ℝ) * lam'⁻¹ * (∫ x : ℝ, expAbsWeight (x / lam) * expAbsWeight (x / eta) *
              (h1ValueL (u t) x) ^ 2) := by
          have h1 : ((1 / 2 : ℝ) * lam') * (∫ x : ℝ, (x / lam) ^ 2 * expAbsWeight (x / lam) *
              expAbsWeight (x / eta)) ≤ (1 / 2 : ℝ) * lam' * (4 * lam) :=
            mul_le_mul_of_nonneg_left hy1_bd (by positivity)
          exact add_le_add h1 le_rfl
  have hcp : 0 ≤ mu⁻¹ * (lam' / lam) := by positivity
  rw [abs_mul, abs_of_nonneg hcp]
  have hprod := scaleLambda_mul_scaleMu (2 / 3) ht1
  calc mu⁻¹ * (lam' / lam) * |∫ x : ℝ, (x / lam) * expAbsWeight (x / lam) *
          expAbsWeight (x / eta) * h1ValueL (u t) x|
      ≤ mu⁻¹ * (lam' / lam) * ((1 / 2 : ℝ) * lam' * (4 * lam) +
          (1 / 2 : ℝ) * lam'⁻¹ * ∫ x : ℝ, expAbsWeight (x / lam) * expAbsWeight (x / eta) *
            (h1ValueL (u t) x) ^ 2) := mul_le_mul_of_nonneg_left hint_le hcp
    _ = 2 * (lam' ^ 2 / mu) + (2 * (lam * mu))⁻¹ *
          ∫ x : ℝ, expAbsWeight (x / lam) * expAbsWeight (x / eta) * (h1ValueL (u t) x) ^ 2 := by
        field_simp [hlam_pos.ne', hμ_pos.ne', hlam'_pos.ne']; ring
    _ ≤ 2 * (t * (Real.log t) ^ 4)⁻¹ + (2 * t * Real.log t)⁻¹ *
          ∫ x : ℝ, expAbsWeight (x / lam) * expAbsWeight (x / eta) * (h1ValueL (u t) x) ^ 2 := by
        rw [hprod, mul_assoc (2 : ℝ) t (Real.log t)]
        refine add_le_add ?_ le_rfl
        have hsq_lam : lam' ^ 2 ≤ (t ^ (-(1 / 3 : ℝ)) / Real.log t) ^ 2 :=
          pow_le_pow_left₀ hlam'_pos.le hlam'_le 2
        have htp : (t ^ (-(1 / 3 : ℝ))) ^ 2 / t ^ (1 / 3 : ℝ) = t⁻¹ := by
          rw [← Real.rpow_two, ← Real.rpow_mul ht0.le, ← Real.rpow_sub ht0]
          norm_num; exact Real.rpow_neg_one t
        calc 2 * (lam' ^ 2 / mu) ≤ 2 * ((t ^ (-(1 / 3 : ℝ)) / Real.log t) ^ 2 / mu) := by gcongr
          _ = 2 * (((t ^ (-(1 / 3 : ℝ))) ^ 2 / t ^ (1 / 3 : ℝ)) / (Real.log t) ^ 4) := by
              dsimp only [mu]; rw [scaleMu_def, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]; ring
          _ = 2 * (t * (Real.log t) ^ 4)⁻¹ := by rw [htp, mul_inv_rev]; ring

/-- Cauchy–Schwarz bound on `M₃` in `Theorem \ref{TH3}` (`|M₃| ≤ (2/3 C) (t log² t)⁻¹`). -/
theorem virialTwoThirds_m3_le {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} {C : ℝ}
    (hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ C) {t : ℝ} (ht10 : 10 < t) :
    let lam := scaleLambda (2 / 3) t
    let eta := t ^ (2 / 3 : ℝ)
    let mu := scaleMu (2 / 3) t
    |mu⁻¹ * ((2 / 3 : ℝ) * t⁻¹) *
        ∫ x : ℝ, expAbsSigned (x / lam) * (|x| / eta) * expAbsWeight (x / eta) *
          h1ValueL (u t) x| ≤ ((2 / 3 : ℝ) * C) * (t * (Real.log t) ^ 2)⁻¹ := by
  intro lam eta mu
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog0 : 0 < Real.log t := Real.log_pos ht1
  have hη_pos : 0 < eta := Real.rpow_pos_of_pos ht0 _
  let g3 : ℝ → ℝ := fun x ↦ expAbsSigned (x / lam) * (|x| / eta) * expAbsWeight (x / eta)
  have hg3_cont : Continuous g3 :=
    ((continuous_expAbsSigned.comp (continuous_id.div_const _)).mul
      (continuous_abs.div_const _)).mul (continuous_expAbsWeight.comp (continuous_id.div_const _))
  have hdom : Integrable (fun x : ℝ ↦
      eta⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|)))) volume :=
    (integrable_sq_mul_exp_neg_mul_abs (by positivity)).const_mul _
  have hg3_mem : MemLp g3 2 volume := by
    refine (memLp_two_iff_integrable_sq hg3_cont.aestronglyMeasurable).mpr
      (hdom.mono' (hg3_cont.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, sq_expAbsWeight_div x eta hη_pos]
    have h1 := sq_expAbsSigned_le_one (x / lam)
    calc (expAbsSigned (x / lam)) ^ 2 * (|x| / eta) ^ 2 * Real.exp (-((2 / eta) * |x|))
        ≤ 1 * (|x| / eta) ^ 2 * Real.exp (-((2 / eta) * |x|)) := by gcongr
      _ = eta⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|))) := by rw [div_pow, sq_abs]; ring
  let G3 : Lp ℝ 2 (volume : Measure ℝ) := hg3_mem.toLp g3
  have hG3_sq : ‖G3‖ ^ 2 ≤ eta := by
    rw [norm_sq_lp_two_eq_integral]
    calc ∫ x : ℝ, (G3 x) ^ 2
        ≤ ∫ x : ℝ, eta⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|))) := by
          refine integral_mono_ae (integrable_lp_two_sq G3) hdom ?_
          filter_upwards [hg3_mem.coeFn_toLp] with x hx
          dsimp only [G3]; rw [hx]; dsimp only [g3]
          rw [mul_pow, mul_pow, sq_expAbsWeight_div x eta hη_pos]
          have h1 := sq_expAbsSigned_le_one (x / lam)
          calc (expAbsSigned (x / lam)) ^ 2 * (|x| / eta) ^ 2 * Real.exp (-((2 / eta) * |x|))
              ≤ 1 * (|x| / eta) ^ 2 * Real.exp (-((2 / eta) * |x|)) := by gcongr
            _ = eta⁻¹ ^ 2 * (x ^ 2 * Real.exp (-((2 / eta) * |x|))) := by
                rw [div_pow, sq_abs]; ring
      _ = eta⁻¹ ^ 2 * (4 / (2 / eta) ^ 3) := by
          rw [integral_const_mul, integral_sq_mul_exp_neg_mul_abs (by positivity)]
      _ = eta / 2 := by field_simp [hη_pos.ne']; ring
      _ ≤ eta := by linarith [hη_pos]
  have hG3_norm : ‖G3‖ ≤ t ^ (1 / 3 : ℝ) := by
    have hrt : Real.sqrt (t ^ (2 / 3 : ℝ)) = t ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; norm_num
    have hsqrt := (Real.sqrt_le_sqrt hG3_sq).trans_eq hrt
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hint_eq : ∫ x : ℝ, g3 x * h1ValueL (u t) x = inner ℝ G3 (h1ValueL (u t)) := by
    rw [L2.inner_def]
    refine integral_congr_ae (hg3_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [G3]; rw [hx]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_le : |∫ x : ℝ, g3 x * h1ValueL (u t) x| ≤ t ^ (1 / 3 : ℝ) * C := by
    rw [hint_eq]
    calc |inner ℝ G3 (h1ValueL (u t))|
        ≤ ‖G3‖ * ‖h1ValueL (u t)‖ := abs_real_inner_le_norm G3 (h1ValueL (u t))
      _ ≤ t ^ (1 / 3 : ℝ) * C :=
          mul_le_mul hG3_norm ((norm_h1ValueL_le (u t)).trans (hbd t ht0.le))
            (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
  have hμ_pos : 0 < mu := scaleMu_pos (2 / 3) ht1
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ mu⁻¹ * ((2 / 3 : ℝ) * t⁻¹))]
  calc mu⁻¹ * ((2 / 3 : ℝ) * t⁻¹) * |∫ x : ℝ, g3 x * h1ValueL (u t) x|
      ≤ mu⁻¹ * ((2 / 3 : ℝ) * t⁻¹) * (t ^ (1 / 3 : ℝ) * C) := by gcongr
    _ = ((2 / 3 : ℝ) * C) * (t * (Real.log t) ^ 2)⁻¹ := by
        dsimp only [mu]; rw [scaleMu_def, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
        field_simp [(Real.rpow_pos_of_pos ht0 (1 / 3)).ne', ht0.ne', hlog0.ne']

/-- Flux `L¹(ℝ)` bound on `M₅` in `Theorem \ref{TH3}`. -/
theorem virialTwoThirds_m5_le {b : ℝ} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} {C : ℝ}
    (hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ C) {t : ℝ} (ht10 : 10 < t) :
    let lam := scaleLambda (2 / 3) t
    let eta := t ^ (2 / 3 : ℝ)
    let mu := scaleMu (2 / 3) t
    |(mu * eta)⁻¹ * ∫ x : ℝ, expAbsSigned (x / lam) *
        expAbsWeightDeriv (x / eta) * bFamilyFlux b (u t) x| ≤
      (1 / 2 + |b / 2| + |(3 - b) / 2|) * C ^ 2 * (t * (Real.log t) ^ 2)⁻¹ := by
  intro lam eta mu
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hint_le : |∫ x : ℝ, expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) *
        bFamilyFlux b (u t) x| ≤ (1 / 2 + |b / 2| + |(3 - b) / 2|) * C ^ 2 := by
    have hnorm : |∫ x : ℝ, expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) *
          bFamilyFlux b (u t) x| ≤
        ∫ x : ℝ, |expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) *
          bFamilyFlux b (u t) x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x : ℝ ↦ expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) * bFamilyFlux b (u t) x)
    calc |∫ x : ℝ, expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) * bFamilyFlux b (u t) x|
        ≤ ∫ x : ℝ, |expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) *
            bFamilyFlux b (u t) x| := hnorm
      _ ≤ ∫ x : ℝ, |bFamilyFlux b (u t) x| := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            (integrable_bFamilyFlux b (u t)).abs (.of_forall fun x ↦ ?_)
          dsimp only; rw [abs_mul, abs_mul]
          have h1 := abs_expAbsSigned_le_one (x / lam)
          have h2 := (abs_expAbsWeightDeriv_le (x / eta)).trans (expAbsWeight_le_one (x / eta))
          have h12 : |expAbsSigned (x / lam)| * |expAbsWeightDeriv (x / eta)| ≤ 1 := by
            nlinarith [abs_nonneg (expAbsSigned (x / lam)),
              abs_nonneg (expAbsWeightDeriv (x / eta))]
          exact mul_le_of_le_one_left (abs_nonneg _) h12
      _ ≤ (1 / 2 + |b / 2| + |(3 - b) / 2|) * ‖u t‖ ^ 2 := integrable_bFamilyFlux_abs_le b (u t)
      _ ≤ (1 / 2 + |b / 2| + |(3 - b) / 2|) * C ^ 2 := by gcongr; exact hbd t ht0.le
  have hden_eq : mu * eta = t * (Real.log t) ^ 2 := by
    dsimp only [mu, eta]; rw [scaleMu_def, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
    have htp : t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ) = t := by
      rw [← Real.rpow_add ht0]; norm_num
    calc t ^ (1 / 3 : ℝ) * (Real.log t) ^ 2 * t ^ (2 / 3 : ℝ)
        = (t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) * (Real.log t) ^ 2 := by ring
      _ = t * (Real.log t) ^ 2 := by rw [htp]
  rw [hden_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc (t * (Real.log t) ^ 2)⁻¹ * |∫ x : ℝ, expAbsSigned (x / lam) *
          expAbsWeightDeriv (x / eta) * bFamilyFlux b (u t) x|
      ≤ (t * (Real.log t) ^ 2)⁻¹ * ((1 / 2 + |b / 2| + |(3 - b) / 2|) * C ^ 2) := by gcongr
    _ = (1 / 2 + |b / 2| + |(3 - b) / 2|) * C ^ 2 * (t * (Real.log t) ^ 2)⁻¹ := by ring

end Papers.arxiv_2408_07043
