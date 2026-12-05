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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Local Weighted Energy Integrability and Weak Decay on `Λ_{1/2}(t)`

This file proves the first functional estimate of Section 4 (`Lemma \ref{weak-decay}`) directly
from the bounded `tanh` virial functional
`ℐ(t) = ∫ tanh(x / λ_{1/2}(t)) u(t, x) dx`, yielding weighted spacetime integrability of
`(λ_{1/2}(t))⁻¹ ∫ sech²(x / λ_{1/2}(t)) (u² + (u')²) dx` on `(a, ∞)` for every `a > 1`, as
well as the consequent `liminf` vanishing on `sech²(· / λ_{1/2}(t))`.

## Main declarations

* `Papers.«arxiv-2408.07043».tanhVirialHalfFun`
* `Papers.«arxiv-2408.07043».tanhVirialHalfFun_def`
* `Papers.«arxiv-2408.07043».hasDerivAt_tanhVirialHalfFun`
* `Papers.«arxiv-2408.07043».integrableOn_inv_scaleLambda_half_sechSqWeight_h1_sq`
* `Papers.«arxiv-2408.07043».liminf_sechSqWeight_scaleLambda_half_h1_sq_eq_zero`

## Source correspondence

* `preprint.tex`: `\eqref{Iv}`, `Lemma \ref{weak-decay}`
  (lines 561–633).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma continuous_tanhWeight' : Continuous tanhWeight :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanhWeight x).continuousAt

/-- The `tanh` virial functional `ℐ(t) = ∫ tanh(x / λ_{1/2}(t)) u(t, x) dx` on `H¹(ℝ)`. -/
def tanhVirialHalfFun (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) : ℝ :=
  ∫ x : ℝ, tanhWeight (x / scaleLambda (1 / 2) t) * h1ValueL (u t) x

/-- Definitional formula for `Papers.«arxiv-2408.07043».tanhVirialHalfFun`. -/
theorem tanhVirialHalfFun_def (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) :
    tanhVirialHalfFun u t = ∫ x : ℝ, tanhWeight (x / scaleLambda (1 / 2) t) * h1ValueL (u t) x := by
  unfold tanhVirialHalfFun; rfl

/-- Time derivative of `tanhVirialHalfFun u` at every `t > 1` for `L¹`-valued weak `b`-family
solutions. -/
theorem hasDerivAt_tanhVirialHalfFun {b : ℝ} {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 1 < t) :
    let lam : ℝ := scaleLambda (1 / 2) t
    let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)
    HasDerivAt (tanhVirialHalfFun u)
      (-(lam' / lam) * (∫ x : ℝ, (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x) +
        lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) * bFamilyFlux b (u t) x)) t := by
  intro lam lam'
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlam_pos : 0 < lam := scaleLambda_pos (1 / 2) ht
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
  let w : ℝ → ℝ → ℝ := fun s x ↦ tanhWeight (x / scaleLambda (1 / 2) s)
  let w' : ℝ → ℝ := fun x ↦ -(lam' / lam) * (x / lam) * sechSqWeight (x / lam)
  let B : ℝ := a₀⁻¹ * (|(1 / 2 : ℝ)| + (Real.log a₀)⁻¹)
  have hB : 0 ≤ B := by positivity
  have hw_meas : ∀ s ∈ I₀, AEStronglyMeasurable (w s) volume := fun s _ ↦
    (continuous_tanhWeight'.comp (continuous_id.div_const _)).aestronglyMeasurable
  have hw'_meas : AEStronglyMeasurable w' volume :=
    ((continuous_const.mul (continuous_id.div_const _)).mul
      (continuous_sechSqWeight.comp (continuous_id.div_const _))).aestronglyMeasurable
  have hw_bd : ∀ s ∈ I₀, ∀ x : ℝ, |w s x| ≤ 1 := fun _ _ _ ↦ abs_tanhWeight_le_one _
  have hw_pt_d : ∀ (r : ℝ), 1 < r → ∀ (x : ℝ),
      HasDerivAt (fun s ↦ w s x)
        (-(((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
            scaleLambda (1 / 2) r) *
          (x / scaleLambda (1 / 2) r) *
          sechSqWeight (x / scaleLambda (1 / 2) r)) r := fun r hr x ↦ by
    have hr_lam : 0 < scaleLambda (1 / 2) r := scaleLambda_pos (1 / 2) hr
    let lr' := (r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)
    have hd_arg : HasDerivAt (fun s ↦ x / scaleLambda (1 / 2) s)
        (-(lr' / scaleLambda (1 / 2) r) * (x / scaleLambda (1 / 2) r)) r := by
      refine ((hasDerivAt_const r x).div (hasDerivAt_scaleLambda (1 / 2) hr)
        hr_lam.ne').congr_deriv ?_
      dsimp only [lr']; simp only [zero_mul, zero_sub]; field_simp [hr_lam.ne']
    refine ((hasDerivAt_tanhWeight (x / scaleLambda (1 / 2) r)).comp r hd_arg).congr_deriv ?_
    dsimp only [lr']; ring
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
        have hpow : r ^ ((1 / 2 : ℝ) - 1) / r ^ (1 / 2 : ℝ) = r⁻¹ := by
          rw [← Real.rpow_sub hr0]; ring_nf; exact Real.rpow_neg_one r
        have hratio : ((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
              scaleLambda (1 / 2) r = r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r) := by
          rw [scaleLambda_def]
          calc ((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
                (r ^ (1 / 2 : ℝ) / Real.log r)
              = (r ^ ((1 / 2 : ℝ) - 1) / r ^ (1 / 2 : ℝ)) *
                  ((1 / 2 : ℝ) - 1 / Real.log r) := by field_simp [hlog_r_pos.ne']
            _ = r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r) := by rw [hpow]
        have hratio_bd : |r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r)| ≤ B := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)]
          have h1 : r⁻¹ ≤ a₀⁻¹ := (inv_le_inv₀ hr0 ha₀0).mpr (mem_Icc.mp hr).1
          have h2 : |(1 / 2 : ℝ) - 1 / Real.log r| ≤ |(1 / 2 : ℝ)| + (Real.log a₀)⁻¹ := by
            have hinv : |1 / Real.log r| ≤ (Real.log a₀)⁻¹ := by
              rw [one_div, abs_inv, abs_of_pos hlog_r_pos]
              exact (inv_le_inv₀ hlog_r_pos hlog_a₀).mpr hlog_r_ge
            exact (abs_sub _ _).trans (add_le_add le_rfl hinv)
          exact mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.mpr ha₀0.le)
        have heq_m : |-(((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
                scaleLambda (1 / 2) r) *
              (x / scaleLambda (1 / 2) r) * sechSqWeight (x / scaleLambda (1 / 2) r)| =
            |r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r)| *
              |(x / scaleLambda (1 / 2) r) * sechSqWeight (x / scaleLambda (1 / 2) r)| := by
          rw [hratio, mul_assoc, abs_mul, abs_neg]
        rw [heq_m]
        calc |r⁻¹ * ((1 / 2 : ℝ) - 1 / Real.log r)| *
              |(x / scaleLambda (1 / 2) r) * sechSqWeight (x / scaleLambda (1 / 2) r)|
            ≤ B * 1 := mul_le_mul hratio_bd (abs_mul_sechSqWeight_le_one _) (abs_nonneg _) hB
          _ = B := mul_one B)
      (convex_Icc a₀ (t + 1)) ht_mem hs
    simpa only [Real.norm_eq_abs] using hmv
  have hI_d := hasDerivWithinAt_integral_mul_lpOne (mem_Ici.mpr ht0.le) hf_d hI₀ hB hw_meas
    hw'_meas hw_bd (fun x ↦ (hw_pt_d t ht x).hasDerivWithinAt) hw_lip
  have hI_at : HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, w s x * f s x)
      (∫ x : ℝ, w' x * f t x + w t x * f' x) t := hI_d.hasDerivAt (Ici_mem_nhds ht0)
  have hI_congr : (fun s : ℝ ↦ ∫ x : ℝ, w s x * f s x) =ᶠ[𝓝 t] tanhVirialHalfFun u := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
    rw [tanhVirialHalfFun_def]
    refine integral_congr_ae ?_
    have hf_ae : (f s : ℝ → ℝ) =ᵐ[volume] h1ValueL (u s) := by
      dsimp only [f]; rw [dite_eq_left hs0]; exact h1ValueL1_ae (u s) (hu1 s hs0)
    filter_upwards [hf_ae] with x hx; dsimp only [w]; rw [hx]
  have hI_at' := hI_at.congr_of_eventuallyEq (Filter.EventuallyEq.symm hI_congr)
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
  refine hI_at'.congr_deriv ?_
  rw [integral_add hw'_int hw_f'_int, hterm1, hterm2]

private lemma integrable_sq_mul_sechSqWeight_div {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x : ℝ ↦ (x / lam) ^ 2 * sechSqWeight (x / lam)) volume :=
  integrable_sq_mul_sechSqWeight.comp_div hlam.ne'

private lemma integral_sq_mul_sechSqWeight_div {lam : ℝ} (hlam : 0 < lam) :
    lam⁻¹ * ∫ x : ℝ, (x / lam) ^ 2 * sechSqWeight (x / lam) =
      ∫ y : ℝ, y ^ 2 * sechSqWeight y := by
  rw [MeasureTheory.Measure.integral_comp_div (fun y : ℝ ↦ y ^ 2 * sechSqWeight y) lam,
    abs_of_pos hlam, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

private lemma integrable_sechSqWeight_mul_h1ValueL_sq (lam : ℝ)
    (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * (h1ValueL v x) ^ 2) volume :=
  (integrable_h1ValueL_sq v).bdd_mul
    (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)

private lemma integrable_sechSqWeight_mul_h1DerivL_sq (lam : ℝ)
    (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * (h1DerivL v x) ^ 2) volume :=
  (integrable_h1DerivL_sq v).bdd_mul
    (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)

private lemma integrable_sechSqWeight_mul_h1_sq (lam : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * ((h1ValueL v x) ^ 2 + (h1DerivL v x) ^ 2))
      volume :=
  ((integrable_h1ValueL_sq v).add (integrable_h1DerivL_sq v)).bdd_mul
    (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)

private lemma abs_inv_scaleLambda_half_continuousOn {a : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ (scaleLambda (1 / 2) t)⁻¹) (Ioi a) := fun t ht ↦ by
  have ht1 : 1 < t := ha.trans (mem_Ioi.mp ht)
  exact ((hasDerivAt_scaleLambda (1 / 2) ht1).continuousAt.inv₀
    (scaleLambda_pos (1 / 2) ht1).ne').continuousWithinAt

/-- Local weighted energy integrability on `(a, ∞)` (`a > 1`) for global weak `b`-family solutions
(`0 < b < 3`) with uniformly `L¹(ℝ)`-bounded `u(t)`:
`∫_a^∞ (λ_{1/2}(t))⁻¹ ∫ sech²(x / λ_{1/2}(t)) (u(t, x)² + u'(t, x)²) dx dt < ∞`. -/
theorem integrableOn_inv_scaleLambda_half_sechSqWeight_h1_sq {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C)
    {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ ↦ (scaleLambda (1 / 2) t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi a) volume := by
  obtain ⟨C, hC_bd⟩ := hbd
  have hC0 : 0 ≤ C := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hC_bd 0 le_rfl)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_scaleLambda_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 2)
  let T₀ : ℝ := max (max 10 (a + 1)) T₁
  have hT₀_10 : 10 ≤ T₀ := (le_max_left 10 (a + 1)).trans (le_max_left _ T₁)
  have hT₀_a : a < T₀ := by linarith [le_max_right 10 (a + 1), le_max_left (max 10 (a + 1)) T₁]
  have hT₀_1 : 1 < T₀ := by linarith
  let κ : ℝ := (1 / 2 : ℝ) * min (b / 2) ((3 - b) / 2)
  have hκ : 0 < κ := mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  let C_mom : ℝ := ∫ y : ℝ, y ^ 2 * sechSqWeight y
  have hC_mom0 : 0 ≤ C_mom :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (sechSqWeight_pos _).le
  let C_err : ℝ := (2 * κ)⁻¹ * C_mom
  have hC_err0 : 0 ≤ C_err := by positivity
  let I' : ℝ → ℝ := fun t ↦
    (-( (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t) /
        scaleLambda (1 / 2) t ) *
      (∫ x : ℝ, (x / scaleLambda (1 / 2) t) * sechSqWeight (x / scaleLambda (1 / 2) t) *
        h1ValueL (u t) x) +
      (scaleLambda (1 / 2) t)⁻¹ *
        (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * bFamilyFlux b (u t) x))
  let G' : ℝ → ℝ := fun t ↦ I' t + C_err * (t * (Real.log t) ^ 2)⁻¹
  have hG_d : ∀ t ∈ Ici T₀,
      HasDerivAt (fun s : ℝ ↦ tanhVirialHalfFun u s - C_err * (Real.log s)⁻¹) (G' t) t :=
    fun t ht ↦ by
      have ht10 : 10 ≤ t := hT₀_10.trans (mem_Ici.mp ht)
      have ht1 : 1 < t := by linarith
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hlog0 : 0 < Real.log t := Real.log_pos ht1
      have hI_d := hasDerivAt_tanhVirialHalfFun hw hu1 ht1
      have hlog_inv_d : HasDerivAt (fun s : ℝ ↦ C_err * (Real.log s)⁻¹)
          (-(C_err * (t * (Real.log t) ^ 2)⁻¹)) t := by
        refine ((Real.hasDerivAt_log ht0.ne').inv hlog0.ne').const_mul C_err |>.congr_deriv ?_
        rw [mul_inv_rev]; ring
      exact (hI_d.sub hlog_inv_d).congr_deriv (by dsimp only [G', I']; ring)
  have hG_ineq : ∀ t ∈ Ici T₀, (κ / 2) * (scaleLambda (1 / 2) t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) ≤ G' t := fun t ht ↦ by
    have ht10 : 10 ≤ t := hT₀_10.trans (mem_Ici.mp ht)
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10
    have hlog0 : 0 < Real.log t := by linarith
    have hlam_ge2 : 2 ≤ scaleLambda (1 / 2) t := hT₁ t ((le_max_right _ T₁).trans (mem_Ici.mp ht))
    have hlam_pos : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
    let lam : ℝ := scaleLambda (1 / 2) t
    let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)
    have hlam'_sq : lam' ^ 2 ≤ (t * (Real.log t) ^ 2)⁻¹ := by
      have hinv_pos : 0 < 1 / Real.log t := div_pos zero_lt_one hlog0
      have hinv_le : 1 / Real.log t ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hlog2.le
      have hfac_nn : 0 ≤ (1 / 2 : ℝ) - 1 / Real.log t := by linarith
      have hfac_le : (1 / 2 : ℝ) - 1 / Real.log t ≤ 1 := by linarith
      have hpow_neg : t ^ ((1 / 2 : ℝ) - 1) = t ^ (-(1 / 2 : ℝ)) := by norm_num
      have hlam'_abs : |lam'| ≤ t ^ (-(1 / 2 : ℝ)) / Real.log t := by
        dsimp only [lam']; rw [hpow_neg, abs_mul, abs_of_nonneg hfac_nn,
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht0.le _) hlog0.le)]
        exact mul_le_of_le_one_right (div_nonneg (Real.rpow_nonneg ht0.le _) hlog0.le) hfac_le
      calc lam' ^ 2 = |lam'| ^ 2 := (sq_abs _).symm
        _ ≤ (t ^ (-(1 / 2 : ℝ)) / Real.log t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlam'_abs 2
        _ = (t ^ (-(1 / 2 : ℝ))) ^ 2 / (Real.log t) ^ 2 := div_pow _ _ 2
        _ = t⁻¹ / (Real.log t) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
            norm_num [Real.rpow_neg_one]
        _ = (t * (Real.log t) ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev, mul_comm t⁻¹]
    have hyoung_int : |-(lam' / lam) *
          ∫ x : ℝ, (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x| ≤
        C_err * (t * (Real.log t) ^ 2)⁻¹ +
          (κ / 2) * lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2 := by
      have hi_abs : Integrable (fun x : ℝ ↦
          |(lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x|) volume := by
        have hbase : Integrable (fun x : ℝ ↦
            (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x) volume :=
          (hu1 t ht0.le).bdd_mul
            ((continuous_id.div_const _).mul
              (continuous_sechSqWeight.comp (continuous_id.div_const _))).aestronglyMeasurable
            (.of_forall fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_mul_sechSqWeight_le_one _)
        exact (hbase.const_mul (lam' / lam)).abs.congr (.of_forall fun x ↦ by
          dsimp only; rw [mul_assoc, mul_assoc, mul_assoc])
      have hi_y1 : Integrable (fun x : ℝ ↦
          ((2 * κ)⁻¹ * lam' ^ 2) * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam)))) volume :=
        ((integrable_sq_mul_sechSqWeight_div hlam_pos).const_mul lam⁻¹).const_mul _
      have hi_y2 : Integrable (fun x : ℝ ↦
          ((κ / 2) * lam⁻¹) * (sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2)) volume :=
        (integrable_sechSqWeight_mul_h1ValueL_sq lam (u t)).const_mul _
      have hpt : ∀ x : ℝ, |(lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x| ≤
          ((2 * κ)⁻¹ * lam' ^ 2) * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam))) +
            ((κ / 2) * lam⁻¹) * (sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2) := fun x ↦ by
        have hsq_nn : 0 ≤ (|lam' * (x / lam)| - κ * |h1ValueL (u t) x|) ^ 2 := sq_nonneg _
        have hy_base : |lam' * (x / lam) * h1ValueL (u t) x| ≤
            (2 * κ)⁻¹ * (lam' * (x / lam)) ^ 2 + (κ / 2) * (h1ValueL (u t) x) ^ 2 := by
          have h2 : 2 * κ * |lam' * (x / lam) * h1ValueL (u t) x| ≤
              (lam' * (x / lam)) ^ 2 + κ ^ 2 * (h1ValueL (u t) x) ^ 2 := by
            rw [abs_mul, ← sq_abs (lam' * (x / lam)), ← sq_abs (h1ValueL (u t) x)]
            nlinarith [sq_nonneg (|lam' * (x / lam)| - κ * |h1ValueL (u t) x|)]
          calc |lam' * (x / lam) * h1ValueL (u t) x|
              = (2 * κ)⁻¹ * (2 * κ * |lam' * (x / lam) * h1ValueL (u t) x|) := by
                field_simp [hκ.ne']
            _ ≤ (2 * κ)⁻¹ * ((lam' * (x / lam)) ^ 2 + κ ^ 2 * (h1ValueL (u t) x) ^ 2) := by
                gcongr
            _ = (2 * κ)⁻¹ * (lam' * (x / lam)) ^ 2 + (κ / 2) * (h1ValueL (u t) x) ^ 2 := by
                field_simp [hκ.ne']
        have heq_abs : |(lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x| =
            (lam⁻¹ * sechSqWeight (x / lam)) * |lam' * (x / lam) * h1ValueL (u t) x| := by
          have hpos : 0 ≤ lam⁻¹ * sechSqWeight (x / lam) :=
            mul_nonneg (inv_nonneg.mpr hlam_pos.le) (sechSqWeight_pos _).le
          calc |(lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x|
              = |(lam⁻¹ * sechSqWeight (x / lam)) * (lam' * (x / lam) * h1ValueL (u t) x)| := by
                congr 1; ring
            _ = (lam⁻¹ * sechSqWeight (x / lam)) * |lam' * (x / lam) * h1ValueL (u t) x| := by
                rw [abs_mul, abs_of_nonneg hpos]
        rw [heq_abs]
        calc (lam⁻¹ * sechSqWeight (x / lam)) * |lam' * (x / lam) * h1ValueL (u t) x|
            ≤ (lam⁻¹ * sechSqWeight (x / lam)) *
                ((2 * κ)⁻¹ * (lam' * (x / lam)) ^ 2 + (κ / 2) * (h1ValueL (u t) x) ^ 2) := by
              gcongr; exact mul_nonneg (inv_nonneg.mpr hlam_pos.le) (sechSqWeight_pos _).le
          _ = ((2 * κ)⁻¹ * lam' ^ 2) * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam))) +
                ((κ / 2) * lam⁻¹) * (sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2) := by ring
      have heq_l : |-(lam' / lam) *
            ∫ x : ℝ, (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x| =
          |∫ x : ℝ, (lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x| := by
        rw [neg_mul, abs_neg, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; ring
      rw [heq_l]
      calc |∫ x : ℝ, (lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x|
          ≤ ∫ x : ℝ, |(lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun x : ℝ ↦ (lam' / lam) * (x / lam) * sechSqWeight (x / lam) * h1ValueL (u t) x)
        _ ≤ ∫ x : ℝ, ((2 * κ)⁻¹ * lam' ^ 2) * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam))) +
              ((κ / 2) * lam⁻¹) * (sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2) :=
            integral_mono hi_abs (hi_y1.add hi_y2) hpt
        _ = ((2 * κ)⁻¹ * lam' ^ 2) * (lam⁻¹ * ∫ x : ℝ, (x / lam) ^ 2 * sechSqWeight (x / lam)) +
              (κ / 2) * lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2 := by
            rw [integral_add hi_y1 hi_y2, integral_const_mul, integral_const_mul,
              integral_const_mul]
        _ = ((2 * κ)⁻¹ * C_mom) * lam' ^ 2 +
              (κ / 2) * lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2 := by
            rw [integral_sq_mul_sechSqWeight_div hlam_pos]; ring
        _ ≤ C_err * (t * (Real.log t) ^ 2)⁻¹ +
              (κ / 2) * lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2 := by
            dsimp only [C_err]; gcongr
    have hflux_ge : κ * lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) ≤
        lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * bFamilyFlux b (u t) x := by
      have hw_c : Continuous fun x : ℝ ↦ sechSqWeight (x / lam) :=
        continuous_sechSqWeight.comp (continuous_id.div_const _)
      have hw_int : Integrable (fun x : ℝ ↦ sechSqWeight (x / lam)) volume :=
        integrable_sechSqWeight.comp_div hlam_pos.ne'
      have hi_pot : Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * bFamilyPotential b (u t) x)
          volume :=
        (integrable_bFamilyPotential b (u t)).bdd_mul hw_c.aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hi_fl : Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * bFamilyFlux b (u t) x)
          volume :=
        (integrable_bFamilyFlux b (u t)).bdd_mul hw_c.aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hpot_le_fl : ∫ x : ℝ, sechSqWeight (x / lam) * bFamilyPotential b (u t) x ≤
          ∫ x : ℝ, sechSqWeight (x / lam) * bFamilyFlux b (u t) x := by
        refine integral_mono hi_pot hi_fl fun x ↦ ?_
        dsimp only; rw [bFamilyFlux_def]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
          (sechSqWeight_pos _).le
      have hswap : ∫ x : ℝ, sechSqWeight (x / lam) * bFamilyPotential b (u t) x =
          ∫ y : ℝ, helmholtzConv1D (fun x ↦ sechSqWeight (x / lam)) y *
            bFamilyDensity b (u t) y := by
        have heq : (fun x : ℝ ↦ sechSqWeight (x / lam) * bFamilyPotential b (u t) x) =
            fun x ↦ sechSqWeight (x / lam) * helmholtzConv1D (bFamilyDensity b (u t)) x :=
          funext fun x ↦ by rw [bFamilyPotential_def]
        rw [heq]
        exact integral_mul_helmholtzConv1D_eq_of_integrable hw_int
          (integrable_bFamilyDensity b (u t))
      have hi_den : Integrable (fun y : ℝ ↦ sechSqWeight (y / lam) * bFamilyDensity b (u t) y)
          volume :=
        (integrable_bFamilyDensity b (u t)).bdd_mul hw_c.aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hi_conv : Integrable (fun y : ℝ ↦
            helmholtzConv1D (fun x ↦ sechSqWeight (x / lam)) y * bFamilyDensity b (u t) y)
          volume := by
        refine (integrable_bFamilyDensity b (u t)).bdd_mul
          (c := (1 / 2 : ℝ) * ∫ x : ℝ, |sechSqWeight (x / lam)|)
          (continuous_helmholtzConv1D_of_memLp
            (memLp_one_iff_integrable.mpr hw_int)).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        have hnn : 0 ≤ helmholtzConv1D (fun x ↦ sechSqWeight (x / lam)) y :=
          helmholtzConv1D_nonneg (.of_forall fun x ↦ (sechSqWeight_pos _).le) y
        rw [Real.norm_of_nonneg hnn]
        have hb := helmholtzConv1D_le_half_integral_abs hw_int y
        rwa [abs_of_nonneg hnn] at hb
      have hhalf : (1 / 2 : ℝ) ≤ lam / (lam + 2) := by
        rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
      have hconv_ge : κ * ∫ x : ℝ, sechSqWeight (x / lam) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) ≤
          ∫ y : ℝ, helmholtzConv1D (fun x ↦ sechSqWeight (x / lam)) y *
            bFamilyDensity b (u t) y := by
        rw [← integral_const_mul]
        refine integral_mono ((integrable_sechSqWeight_mul_h1_sq lam (u t)).const_mul κ) hi_conv
          fun y ↦ ?_
        have hs_ge := sechSqWeight_le_helmholtzConv1D hlam_pos 0 y
        simp only [sub_zero] at hs_ge
        have hden_nn := bFamilyDensity_nonneg hb0.le hb3.le (u t) y
        have hsq_nn : 0 ≤ (h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2 :=
          add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hmin_nn : 0 ≤ min (b / 2) ((3 - b) / 2) := le_min (by linarith) (by linarith)
        calc κ * (sechSqWeight (y / lam) * ((h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2))
            = ((1 / 2 : ℝ) * sechSqWeight (y / lam)) *
                (min (b / 2) ((3 - b) / 2) *
                  ((h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2)) := by
              dsimp only [κ]; ring
          _ ≤ (lam / (lam + 2) * sechSqWeight (y / lam)) *
                (min (b / 2) ((3 - b) / 2) *
                  ((h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hhalf (sechSqWeight_pos _).le)
                (mul_nonneg hmin_nn hsq_nn)
          _ ≤ (lam / (lam + 2) * sechSqWeight (y / lam)) * bFamilyDensity b (u t) y :=
              mul_le_mul_of_nonneg_left (bFamilyDensity_ge_min_mul b (u t) y)
                (mul_nonneg (div_nonneg hlam_pos.le (by linarith)) (sechSqWeight_pos _).le)
          _ ≤ helmholtzConv1D (fun x ↦ sechSqWeight (x / lam)) y * bFamilyDensity b (u t) y :=
              mul_le_mul_of_nonneg_right hs_ge hden_nn
      calc κ * lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)
          = lam⁻¹ * (κ * ∫ x : ℝ, sechSqWeight (x / lam) *
              ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) := by ring
        _ ≤ lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * bFamilyFlux b (u t) x :=
            mul_le_mul_of_nonneg_left (hconv_ge.trans (hswap.symm ▸ hpot_le_fl))
              (inv_nonneg.mpr hlam_pos.le)
    have hsplit_u2 : (κ / 2) * lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) +
          (κ / 2) * lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2) ≤
        κ * lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) := by
      have hi1 := integrable_sechSqWeight_mul_h1ValueL_sq lam (u t)
      have hi2 := integrable_sechSqWeight_mul_h1_sq lam (u t)
      have hle_i : ∫ x : ℝ, sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2 ≤
          ∫ x : ℝ, sechSqWeight (x / lam) * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
        integral_mono hi1 hi2 fun x ↦
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sechSqWeight_pos _).le
      have hmul : (κ / 2) * lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) * (h1ValueL (u t) x) ^ 2) ≤
          (κ / 2) * lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle_i
          (mul_nonneg (by positivity) (inv_nonneg.mpr hlam_pos.le))
      have heq : (κ / 2) * lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) +
          (κ / 2) * lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) =
          κ * lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) := by ring
      linarith
    have hneg_ge := (abs_le.mp hyoung_int).1
    dsimp only [G', I', lam, lam'] at *; linarith
  have hG_nn : ∀ t ∈ Ioi T₀, 0 ≤ G' t := fun t ht ↦ by
    have ht1 : 1 < t := hT₀_1.trans (mem_Ioi.mp ht)
    have hlam0 : 0 ≤ (scaleLambda (1 / 2) t)⁻¹ :=
      inv_nonneg.mpr (scaleLambda_pos (1 / 2) ht1).le
    have hnonneg : 0 ≤ (κ / 2) * (scaleLambda (1 / 2) t)⁻¹ *
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hlam0) (integral_nonneg fun x ↦
        mul_nonneg (sechSqWeight_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact hnonneg.trans (hG_ineq t (mem_Ioi.mp ht).le)
  have hG_mono : MonotoneOn (fun s ↦ tanhVirialHalfFun u s - C_err * (Real.log s)⁻¹) (Ici T₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
      (fun t ht ↦ (hG_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_d t (mem_Ioi.mp (interior_Ici (a := T₀) ▸ ht)).le).hasDerivWithinAt)
      (fun t ht ↦ hG_nn t (interior_Ici (a := T₀) ▸ ht))
  obtain ⟨l, hl⟩ := monotoneOn_tendsto_atTop_of_bddAbove (M := C) hG_mono fun t ht ↦ by
    have ht10 : 10 ≤ t := hT₀_10.trans (mem_Ici.mp ht)
    have ht0 : 0 ≤ t := by linarith
    have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10
    have hI_le : tanhVirialHalfFun u t ≤ C := by
      calc tanhVirialHalfFun u t
          ≤ |tanhVirialHalfFun u t| := le_abs_self _
        _ ≤ ∫ x : ℝ, |tanhWeight (x / scaleLambda (1 / 2) t) * h1ValueL (u t) x| := by
            simpa only [tanhVirialHalfFun_def, Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun x ↦ tanhWeight (x / scaleLambda (1 / 2) t) * h1ValueL (u t) x)
        _ ≤ ∫ x : ℝ, |h1ValueL (u t) x| := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hu1 t ht0).abs
              (.of_forall fun x ↦ ?_)
            dsimp only; rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_tanhWeight_le_one _)
        _ ≤ C := hC_bd t ht0
    have hlog_inv : 0 ≤ C_err * (Real.log t)⁻¹ :=
      mul_nonneg hC_err0 (inv_nonneg.mpr (by linarith))
    linarith
  have hG'_int : IntegrableOn G' (Ioi T₀) volume := integrableOn_Ioi_deriv_of_nonneg' hG_d hG_nn hl
  have hcont_ici : ContinuousOn (fun t : ℝ ↦ (scaleLambda (1 / 2) t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi a) := by
    have hsub : Ioi a ⊆ Ici (0 : ℝ) := fun _ ht ↦ (zero_lt_one.trans (ha.trans ht)).le
    have hc_int := continuousOn_integral_weight_h1_sq hsub
      (isWeakBFamilySolution_def b u |>.mp hw).1
      (W := fun t x ↦ sechSqWeight (x / scaleLambda (1 / 2) t))
      (fun _ _ ↦ (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable)
      (fun _ _ _ ↦ by
        rw [abs_of_pos (sechSqWeight_pos _)]; exact sechSqWeight_le_one _)
      (fun x t ht ↦ by
        have ht1 : 1 < t := ha.trans (mem_Ioi.mp ht)
        exact (continuous_sechSqWeight.continuousAt.comp (continuousAt_const.div
          (hasDerivAt_scaleLambda (1 / 2) ht1).continuousAt
          (scaleLambda_pos (1 / 2) ht1).ne')).continuousWithinAt)
    exact (abs_inv_scaleLambda_half_continuousOn ha).mul hc_int
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (scaleLambda (1 / 2) t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi T₀) volume := by
    refine (hG'_int.const_mul (κ / 2)⁻¹).mono'
      ((hcont_ici.mono (Ioi_subset_Ioi hT₀_a.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := hT₀_1.trans (mem_Ioi.mp ht)
    have hlam0 : 0 ≤ (scaleLambda (1 / 2) t)⁻¹ :=
      inv_nonneg.mpr (scaleLambda_pos (1 / 2) ht1).le
    have hint_nn : 0 ≤ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
      integral_nonneg fun _ ↦
        mul_nonneg (sechSqWeight_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg hlam0 hint_nn)]
    calc (scaleLambda (1 / 2) t)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)
        = (κ / 2)⁻¹ * ((κ / 2) * (scaleLambda (1 / 2) t)⁻¹ *
            ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
              ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) := by field_simp [hκ.ne']
      _ ≤ (κ / 2)⁻¹ * G' t := mul_le_mul_of_nonneg_left (hG_ineq t (mem_Ioi.mp ht).le)
          (by positivity)
  have hhead : IntegrableOn (fun t : ℝ ↦ (scaleLambda (1 / 2) t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioc a T₀) volume := by
    let a' : ℝ := (1 + a) / 2
    have ha'1 : 1 < a' := by dsimp only [a']; linarith
    have ha'a : a' < a := by dsimp only [a']; linarith
    have hcont_a' : ContinuousOn (fun t : ℝ ↦ (scaleLambda (1 / 2) t)⁻¹ *
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Icc a T₀) := by
      have hsub : Ioi a' ⊆ Ici (0 : ℝ) := fun _ ht ↦ (zero_lt_one.trans (ha'1.trans ht)).le
      have hc_int := continuousOn_integral_weight_h1_sq hsub
        (isWeakBFamilySolution_def b u |>.mp hw).1
        (W := fun t x ↦ sechSqWeight (x / scaleLambda (1 / 2) t))
        (fun _ _ ↦ (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable)
        (fun _ _ _ ↦ by
          rw [abs_of_pos (sechSqWeight_pos _)]; exact sechSqWeight_le_one _)
        (fun x t ht ↦ by
          have ht1 : 1 < t := ha'1.trans (mem_Ioi.mp ht)
          exact (continuous_sechSqWeight.continuousAt.comp (continuousAt_const.div
            (hasDerivAt_scaleLambda (1 / 2) ht1).continuousAt
            (scaleLambda_pos (1 / 2) ht1).ne')).continuousWithinAt)
      exact ((abs_inv_scaleLambda_half_continuousOn ha'1).mul hc_int).mono
        fun _ ht ↦ ha'a.trans_le ht.1
    exact hcont_a'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [show Ioi a = Ioc a T₀ ∪ Ioi T₀ from (Ioc_union_Ioi_eq_Ioi hT₀_a.le).symm]
  exact hhead.union hint_tail

/-- Coboundedness and vanishing `liminf` of the `sech²(· / λ_{1/2}(t))`-weighted `H¹` energy for
weak `b`-family solutions (`0 < b < 3`) with uniformly `L¹(ℝ)`-bounded `u(t)`. -/
theorem liminf_sechSqWeight_scaleLambda_half_h1_sq_eq_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t : ℝ ↦ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) ∧
    Filter.liminf (fun t : ℝ ↦ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
      ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) atTop = 0 := by
  have hint := integrableOn_inv_scaleLambda_half_sechSqWeight_h1_sq hb0 hb3 hw hu1 hbd
    (by norm_num : (1 : ℝ) < 2)
  have hint' : IntegrableOn (fun t : ℝ ↦ (1 / scaleLambda (1 / 2) t) *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi 2) volume :=
    hint.congr_fun (fun t _ ↦ by dsimp only; rw [one_div (scaleLambda (1 / 2) t)]) measurableSet_Ioi
  refine liminf_eq_zero_of_not_integrableOn ?_
    (((abs_inv_scaleLambda_half_continuousOn (by norm_num : (1 : ℝ) < 2)).congr
      (fun t _ ↦ one_div _)).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht ↦ one_div_nonneg.mpr (scaleLambda_pos (1 / 2) (by linarith [mem_Ioi.mp ht])).le)
    (fun b' _ ↦ not_integrableOn_inv_scaleLambda_Ioi (by norm_num : (1 / 2 : ℝ) ≤ 1) b')
    hint'
  filter_upwards with t
  exact integral_nonneg fun x ↦
    mul_nonneg (sechSqWeight_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Papers.arxiv_2408_07043
