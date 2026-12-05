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

public import Papers.arxiv_2408_07043.WeakDecayVirial

import PaperLib.Analysis.PDE.RealLineHelmholtz.Resolvent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weak Asymptotic Energy Decay for the `b`-Family, Camassa–Holm, and Degasperis–Procesi

This file proves the weak decay theorems on expanding symmetric intervals `Λ_c(t)` for global
`H¹(ℝ)` weak solutions of the `b`-family equation `\eqref{bfam}`:

1. `Theorem \ref{WeakDecay}` and its `b`-family extension (`0 < b ≤ 3`, `0 ≤ a < 1`,
   `∫ |u(t, x)| dx ≤ C (1 + t^2)^(a/2)`):
   * `Papers.«arxiv-2408.07043».liminf_l2SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution`
   * `Papers.«arxiv-2408.07043».liminf_h1SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution`
   * `Papers.«arxiv-2408.07043».weakDecay_ch` (Camassa–Holm `b = 2`)
   * `Papers.«arxiv-2408.07043».weakDecay_dp` (Degasperis–Procesi `b = 3`)
2. `Theorem \ref{TH3}` and `Lemma 3.1` (`0 < b < 3`, `‖u(t)‖_{H¹} ≤ C`, no `L¹` hypothesis):
   * `Papers.«arxiv-2408.07043».integrableOn_expAbsWeight_two_thirds_h1_sq` (critical `c = 2 / 3`)
   * `Papers.«arxiv-2408.07043».tendsto_liminf_h1SetNorm_two_thirds_zero` (`Theorem \ref{TH3}`)
   * `Papers.«arxiv-2408.07043».integrableOn_expAbsWeight_mul_h1_sq_of_bound` (`Lemma 3.1`)
3. Non-vacuity witness verifications on nontrivial peakon traveling waves `peakonH1 c` (`c ≠ 0`):
   * `Papers.«arxiv-2408.07043».norm_peakonH1_le`
   * `Papers.«arxiv-2408.07043».weakDecay_ch_peakonH1`
   * `Papers.«arxiv-2408.07043».weakDecay_dp_peakonH1`
   * `Papers.«arxiv-2408.07043».tendsto_liminf_h1SetNorm_two_thirds_zero_peakonH1`

## Main declarations

* `Papers.«arxiv-2408.07043».liminf_l2SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution`
* `Papers.«arxiv-2408.07043».liminf_h1SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution`
* `Papers.«arxiv-2408.07043».weakDecay_ch`
* `Papers.«arxiv-2408.07043».weakDecay_dp`
* `Papers.«arxiv-2408.07043».integrableOn_expAbsWeight_two_thirds_h1_sq`
* `Papers.«arxiv-2408.07043».tendsto_liminf_h1SetNorm_two_thirds_zero`
* `Papers.«arxiv-2408.07043».integrableOn_expAbsWeight_mul_h1_sq_of_bound`
* `Papers.«arxiv-2408.07043».norm_peakonH1_le`,
  `Papers.«arxiv-2408.07043».weakDecay_ch_peakonH1`,
  `Papers.«arxiv-2408.07043».weakDecay_dp_peakonH1`,
  `Papers.«arxiv-2408.07043».tendsto_liminf_h1SetNorm_two_thirds_zero_peakonH1`

## Source correspondence

* `preprint.tex`: `Theorem \ref{WeakDecay}` (lines 190–214),
  `Theorem \ref{TH3}` (lines 252–260), and `Lemma 3.1` (lines 416–532).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### Part 2: `Theorem \ref{WeakDecay}` and `b`-family extension (`0 < b ≤ 3`, `0 ≤ a < 1`) -/

/-- `b`-family extension of `Theorem \ref{WeakDecay}` (part 2, `L²` norm): for `0 < b ≤ 3`,
`0 ≤ a < 1`, and a global weak `b`-family solution `u` with `∫ |u(t, x)| dx ≤ C (1 + t^2)^(a/2)`,
`‖u(t)‖_{L²(Λ_{1-a}(t))}` is cobounded under `(· ≥ ·)` along `atTop` and satisfies
`liminf_{t → ∞} ‖u(t)‖_{L²(Λ_{1-a}(t))} = 0`. -/
theorem liminf_l2SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution
    {b a : ℝ} (hb0 : 0 < b) (hb3 : b ≤ 3) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C * (1 + t ^ 2) ^ (a / 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ l2SetNorm (expandingInterval (1 - a) t) (h1ValueL (u t))) ∧
    Filter.liminf (fun t ↦ l2SetNorm (expandingInterval (1 - a) t) (h1ValueL (u t))) atTop = 0 := by
  obtain ⟨T₀, hT₀, hden_int⟩ := integrableOn_sechSqWeight_bFamilyDensity hb0 hb3 ha0 ha1 hw hu1 hbd
  have hmeas_l2 : AEStronglyMeasurable (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) * (h1ValueL (u t) x) ^ 2)
      (volume.restrict (Ioi T₀)) := by
    have hc_int := continuousOn_integral_weight_lp_sq
      (fun _ ht ↦ (zero_lt_one.trans (hT₀.trans ht)).le) h1ValueL
      (isWeakBFamilySolution_def b u |>.mp hw).1
      (W := fun t x ↦ sechSqWeight (x / scaleLambda (1 - a) t))
      (fun _ _ ↦ (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable)
      (fun _ _ _ ↦ by
        rw [abs_of_pos (sechSqWeight_pos _)]; exact sechSqWeight_le_one _)
      (fun x t ht ↦ by
        have ht1 : 1 < t := hT₀.trans (mem_Ioi.mp ht)
        have hc : ContinuousAt (fun s : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) s)) t :=
          continuous_sechSqWeight.continuousAt.comp (continuousAt_const.div
            (hasDerivAt_scaleLambda (1 - a) ht1).continuousAt
            (scaleLambda_pos (1 - a) ht1).ne')
        exact hc.continuousWithinAt)
    exact ((continuousOn_inv_mul_log hT₀.le).mul hc_int).aestronglyMeasurable measurableSet_Ioi
  have hu2_int : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) * (h1ValueL (u t) x) ^ 2)
      (Ioi T₀) volume := by
    refine (hden_int.const_mul (2 / b)).mono' hmeas_l2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := hT₀.trans (mem_Ioi.mp ht)
    have htl0 : 0 ≤ (t * Real.log t)⁻¹ :=
      inv_nonneg.mpr (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).le
    have hint_nn : 0 ≤ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
        (h1ValueL (u t) x) ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (sechSqWeight_pos _).le (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg htl0 hint_nn)]
    have hw_c : Continuous fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) :=
      continuous_sechSqWeight.comp (continuous_id.div_const _)
    have hi_u2 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) *
        (h1ValueL (u t) x) ^ 2) volume :=
      (integrable_h1ValueL_sq (u t)).bdd_mul hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hi_den : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) *
        bFamilyDensity b (u t) x) volume :=
      (integrable_bFamilyDensity b (u t)).bdd_mul hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hle : (b / 2) * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
          (h1ValueL (u t) x) ^ 2 ≤
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) * bFamilyDensity b (u t) x := by
      rw [← integral_const_mul]
      refine integral_mono (hi_u2.const_mul _) hi_den fun x ↦ ?_
      dsimp only; rw [bFamilyDensity_def, mul_add]
      have h2 : 0 ≤ ((3 - b) / 2) * (h1DerivL (u t) x) ^ 2 := by
        have : 0 ≤ (3 - b) / 2 := by linarith
        positivity
      nlinarith [sechSqWeight_pos (x / scaleLambda (1 - a) t)]
    calc (t * Real.log t)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
            (h1ValueL (u t) x) ^ 2
        = (2 / b) * ((t * Real.log t)⁻¹ * ((b / 2) * ∫ x : ℝ,
            sechSqWeight (x / scaleLambda (1 - a) t) * (h1ValueL (u t) x) ^ 2)) := by
          field_simp [hb0.ne']
      _ ≤ (2 / b) * ((t * Real.log t)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
            bFamilyDensity b (u t) x) := by gcongr
  have hfreq_w := frequently_le_of_not_integrableOn
    ((continuousOn_inv_mul_log hT₀.le).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht ↦ inv_nonneg.mpr (mul_pos (zero_lt_one.trans (hT₀.trans ht))
      (Real.log_pos (hT₀.trans ht))).le)
    (fun b' hb' hnot ↦ not_integrableOn_inv_mul_log_Ioi (hT₀.trans_le hb')
      (hnot.congr_fun (fun t _ ↦ (one_div _).symm) measurableSet_Ioi))
    hu2_int
  rw [show (fun t ↦ l2SetNorm (expandingInterval (1 - a) t) (h1ValueL (u t))) =
      fun t ↦ Real.sqrt (l2SetNormSq (expandingInterval (1 - a) t) (h1ValueL (u t))) from
    funext fun t ↦ l2SetNorm_def _ _]
  refine liminf_sqrt_eq_zero_of_frequently_le
    (.of_forall fun t ↦ l2SetNormSq_nonneg (expandingInterval (1 - a) t) (h1ValueL (u t)))
    fun δ hδ ↦ ?_
  have hδ' : 0 < sechSqWeight 1 * δ := mul_pos (sechSqWeight_pos 1) hδ
  refine ((hfreq_w (sechSqWeight 1 * δ) hδ').and_eventually (eventually_gt_atTop T₀)).mono
    fun t ⟨ht_le, htT₀⟩ ↦ ?_
  have ht1 : 1 < t := hT₀.trans htT₀
  have hlam : 0 < scaleLambda (1 - a) t := scaleLambda_pos (1 - a) ht1
  have hw_c : Continuous fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) :=
    continuous_sechSqWeight.comp (continuous_id.div_const _)
  have hi_u2 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) *
      (h1ValueL (u t) x) ^ 2) volume :=
    (integrable_h1ValueL_sq (u t)).bdd_mul hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  have hge : ∀ x ∈ Ioo (-scaleLambda (1 - a) t) (scaleLambda (1 - a) t),
      sechSqWeight 1 ≤ sechSqWeight (x / scaleLambda (1 - a) t) := fun x hx ↦
    sechSqWeight_one_le_of_abs_le_one (by
      rw [abs_div, abs_of_pos hlam, div_le_one hlam]; exact (abs_lt.mpr (mem_Ioo.mp hx)).le)
  have hset := l2SetNormSq_le_mul_integral_of_weight measurableSet_Ioo (h1ValueL (u t))
    (sechSqWeight_pos 1) (fun _ ↦ (sechSqWeight_pos _).le) hge hi_u2
  rw [expandingInterval_eq_Ioo_scaleLambda (zero_lt_one.trans ht1).le]
  calc l2SetNormSq (Ioo (-scaleLambda (1 - a) t) (scaleLambda (1 - a) t)) (h1ValueL (u t))
      ≤ (sechSqWeight 1)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
          (h1ValueL (u t) x) ^ 2 := hset
    _ ≤ (sechSqWeight 1)⁻¹ * (sechSqWeight 1 * δ) :=
        mul_le_mul_of_nonneg_left ht_le (inv_nonneg.mpr (sechSqWeight_pos 1).le)
    _ = δ := inv_mul_cancel_left₀ (sechSqWeight_pos 1).ne' δ

/-- `b`-family extension of `Theorem \ref{WeakDecay}` (part 1, `H¹` norm): for `0 < b < 3`,
`0 ≤ a < 1`, and a global weak `b`-family solution `u` with `∫ |u(t, x)| dx ≤ C (1 + t^2)^(a/2)`,
`‖u(t)‖_{H¹(Λ_{1-a}(t))}` is cobounded under `(· ≥ ·)` along `atTop` and satisfies
`liminf_{t → ∞} ‖u(t)‖_{H¹(Λ_{1-a}(t))} = 0`. -/
theorem liminf_h1SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution
    {b a : ℝ} (hb0 : 0 < b) (hb3 : b < 3) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C * (1 + t ^ 2) ^ (a / 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ h1SetNorm (expandingInterval (1 - a) t) (u t)) ∧
    Filter.liminf (fun t ↦ h1SetNorm (expandingInterval (1 - a) t) (u t)) atTop = 0 := by
  obtain ⟨T₀, hT₀, hden_int⟩ :=
    integrableOn_sechSqWeight_bFamilyDensity hb0 hb3.le ha0 ha1 hw hu1 hbd
  let m : ℝ := min (b / 2) ((3 - b) / 2)
  have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
  have hmeas_h1 : AEStronglyMeasurable (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (volume.restrict (Ioi T₀)) := by
    have hc_int := continuousOn_integral_weight_h1_sq
      (fun _ ht ↦ (zero_lt_one.trans (hT₀.trans ht)).le)
      (isWeakBFamilySolution_def b u |>.mp hw).1
      (W := fun t x ↦ sechSqWeight (x / scaleLambda (1 - a) t))
      (fun _ _ ↦ (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable)
      (fun _ _ _ ↦ by
        rw [abs_of_pos (sechSqWeight_pos _)]; exact sechSqWeight_le_one _)
      (fun x t ht ↦ by
        have ht1 : 1 < t := hT₀.trans (mem_Ioi.mp ht)
        have hc : ContinuousAt (fun s : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) s)) t :=
          continuous_sechSqWeight.continuousAt.comp (continuousAt_const.div
            (hasDerivAt_scaleLambda (1 - a) ht1).continuousAt
            (scaleLambda_pos (1 - a) ht1).ne')
        exact hc.continuousWithinAt)
    exact ((continuousOn_inv_mul_log hT₀.le).mul hc_int).aestronglyMeasurable measurableSet_Ioi
  have hh1_int : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi T₀) volume := by
    refine (hden_int.const_mul m⁻¹).mono' hmeas_h1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := hT₀.trans (mem_Ioi.mp ht)
    have htl0 : 0 ≤ (t * Real.log t)⁻¹ :=
      inv_nonneg.mpr (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1)).le
    have hint_nn : 0 ≤ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
      integral_nonneg fun _ ↦
        mul_nonneg (sechSqWeight_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg htl0 hint_nn)]
    have hw_c : Continuous fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) :=
      continuous_sechSqWeight.comp (continuous_id.div_const _)
    have hi_sq : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) volume :=
      ((integrable_h1ValueL_sq (u t)).add (integrable_h1DerivL_sq (u t))).bdd_mul
        hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hi_den : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) *
        bFamilyDensity b (u t) x) volume :=
      (integrable_bFamilyDensity b (u t)).bdd_mul hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hle : m * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) ≤
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) * bFamilyDensity b (u t) x := by
      rw [← integral_const_mul]
      refine integral_mono (hi_sq.const_mul _) hi_den fun x ↦ ?_
      calc m * (sechSqWeight (x / scaleLambda (1 - a) t) *
              ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2))
          = sechSqWeight (x / scaleLambda (1 - a) t) *
              (m * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) := by ring
        _ ≤ sechSqWeight (x / scaleLambda (1 - a) t) * bFamilyDensity b (u t) x :=
            mul_le_mul_of_nonneg_left (bFamilyDensity_ge_min_mul b (u t) x)
              (sechSqWeight_pos _).le
    calc (t * Real.log t)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)
        = m⁻¹ * ((t * Real.log t)⁻¹ * (m * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2))) := by field_simp [hm_pos.ne']
      _ ≤ m⁻¹ * ((t * Real.log t)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
            bFamilyDensity b (u t) x) := by gcongr
  have hfreq_w := frequently_le_of_not_integrableOn
    ((continuousOn_inv_mul_log hT₀.le).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht ↦ inv_nonneg.mpr (mul_pos (zero_lt_one.trans (hT₀.trans ht))
      (Real.log_pos (hT₀.trans ht))).le)
    (fun b' hb' hnot ↦ not_integrableOn_inv_mul_log_Ioi (hT₀.trans_le hb')
      (hnot.congr_fun (fun t _ ↦ (one_div _).symm) measurableSet_Ioi))
    hh1_int
  rw [show (fun t ↦ h1SetNorm (expandingInterval (1 - a) t) (u t)) =
      fun t ↦ Real.sqrt (h1SetNormSq (expandingInterval (1 - a) t) (u t)) from
    funext fun t ↦ h1SetNorm_def _ _]
  refine liminf_sqrt_eq_zero_of_frequently_le
    (.of_forall fun t ↦ h1SetNormSq_nonneg (expandingInterval (1 - a) t) (u t)) fun δ hδ ↦ ?_
  have hδ' : 0 < sechSqWeight 1 * δ := mul_pos (sechSqWeight_pos 1) hδ
  refine ((hfreq_w (sechSqWeight 1 * δ) hδ').and_eventually (eventually_gt_atTop T₀)).mono
    fun t ⟨ht_le, htT₀⟩ ↦ ?_
  have ht1 : 1 < t := hT₀.trans htT₀
  have hlam : 0 < scaleLambda (1 - a) t := scaleLambda_pos (1 - a) ht1
  have hw_c : Continuous fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) :=
    continuous_sechSqWeight.comp (continuous_id.div_const _)
  have hi_sq : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 - a) t) *
      ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) volume :=
    ((integrable_h1ValueL_sq (u t)).add (integrable_h1DerivL_sq (u t))).bdd_mul
      hw_c.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  have hge : ∀ x ∈ Ioo (-scaleLambda (1 - a) t) (scaleLambda (1 - a) t),
      sechSqWeight 1 ≤ sechSqWeight (x / scaleLambda (1 - a) t) := fun x hx ↦
    sechSqWeight_one_le_of_abs_le_one (by
      rw [abs_div, abs_of_pos hlam, div_le_one hlam]; exact (abs_lt.mpr (mem_Ioo.mp hx)).le)
  have hset := h1SetNormSq_le_mul_integral_of_weight measurableSet_Ioo (u t)
    (sechSqWeight_pos 1) (fun _ ↦ (sechSqWeight_pos _).le) hge hi_sq
  rw [expandingInterval_eq_Ioo_scaleLambda (zero_lt_one.trans ht1).le]
  calc h1SetNormSq (Ioo (-scaleLambda (1 - a) t) (scaleLambda (1 - a) t)) (u t)
      ≤ (sechSqWeight 1)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 - a) t) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) := hset
    _ ≤ (sechSqWeight 1)⁻¹ * (sechSqWeight 1 * δ) :=
        mul_le_mul_of_nonneg_left ht_le (inv_nonneg.mpr (sechSqWeight_pos 1).le)
    _ = δ := inv_mul_cancel_left₀ (sechSqWeight_pos 1).ne' δ

/-- `Theorem \ref{WeakDecay}` (part 1, Camassa–Holm): for `0 ≤ a < 1` and a global weak
Camassa–Holm solution `u` satisfying `∫ |u(t, x)| dx ≤ C (1 + t^2)^(a/2)`,
`‖u(t)‖_{H¹(Λ_{1-a}(t))}` is cobounded under `(· ≥ ·)` along `atTop` and satisfies
`liminf_{t → ∞} ‖u(t)‖_{H¹(Λ_{1-a}(t))} = 0`. -/
theorem weakDecay_ch {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakCHSolution u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C * (1 + t ^ 2) ^ (a / 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ h1SetNorm (expandingInterval (1 - a) t) (u t)) ∧
    Filter.liminf (fun t ↦ h1SetNorm (expandingInterval (1 - a) t) (u t)) atTop = 0 :=
  liminf_h1SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution
    (by norm_num) (by norm_num) ha0 ha1 ((isWeakCHSolution_iff u).mp hw) hu1 hbd

/-- `Theorem \ref{WeakDecay}` (part 2, Degasperis–Procesi): for `0 ≤ a < 1` and a global weak
Degasperis–Procesi solution `u` satisfying `∫ |u(t, x)| dx ≤ C (1 + t^2)^(a/2)`,
`‖u(t)‖_{L²(Λ_{1-a}(t))}` is cobounded under `(· ≥ ·)` along `atTop` and satisfies
`liminf_{t → ∞} ‖u(t)‖_{L²(Λ_{1-a}(t))} = 0`. -/
theorem weakDecay_dp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakDPSolution u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C * (1 + t ^ 2) ^ (a / 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ l2SetNorm (expandingInterval (1 - a) t) (h1ValueL (u t))) ∧
    Filter.liminf (fun t ↦ l2SetNorm (expandingInterval (1 - a) t) (h1ValueL (u t))) atTop = 0 :=
  liminf_l2SetNorm_expandingInterval_eq_zero_of_isWeakBFamilySolution
    (by norm_num) le_rfl ha0 ha1 ((isWeakDPSolution_iff u).mp hw) hu1 hbd

/-! ### Part 3: `Theorem \ref{TH3}` (`c = 2 / 3`) and `Lemma 3.1` -/

private lemma virialTwoThirds_m4_ge {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) {t : ℝ} (ht10 : 10 < t)
    (hlam4 : 4 ≤ scaleLambda (2 / 3) t) :
    let lam := scaleLambda (2 / 3) t
    let eta := t ^ (2 / 3 : ℝ)
    let w₁ : ℝ → ℝ := fun x ↦ expAbsWeight (x / lam)
    let w₂ : ℝ → ℝ := fun x ↦ expAbsWeight (x / eta)
    let κ : ℝ := (1 / 2 : ℝ) * min (b / 2) ((3 - b) / 2)
    κ * (t * Real.log t)⁻¹ *
        (∫ x : ℝ, w₁ x * w₂ x * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) ≤
      (t * Real.log t)⁻¹ * (∫ x : ℝ, w₁ x * w₂ x * bFamilyFlux b (u t) x) -
        (2 * t * Real.log t)⁻¹ * (∫ x : ℝ, w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2) := by
  intro lam eta w₁ w₂ κ
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10.le
  have hlog0 : 0 < Real.log t := by linarith
  have hlam_pos : 0 < lam := scaleLambda_pos (2 / 3) ht1
  have hη_pos : 0 < eta := Real.rpow_pos_of_pos ht0 _
  have hi_u2 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2))
      volume :=
    (integrable_mul_expAbsWeight_mul (integrable_h1ValueL_sq (u t)) lam eta).const_mul (1 / 2 : ℝ)
  have hi_pot : Integrable (fun x : ℝ ↦ w₁ x * w₂ x * bFamilyPotential b (u t) x) volume :=
    integrable_mul_expAbsWeight_mul (integrable_bFamilyPotential b (u t)) lam eta
  have hsplit : (t * Real.log t)⁻¹ * (∫ x : ℝ, w₁ x * w₂ x * bFamilyFlux b (u t) x) -
      (2 * t * Real.log t)⁻¹ * (∫ x : ℝ, w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2) =
      (t * Real.log t)⁻¹ * ∫ x : ℝ, w₁ x * w₂ x * bFamilyPotential b (u t) x := by
    have hfl : ∀ x, w₁ x * w₂ x * bFamilyFlux b (u t) x =
        (1 / 2 : ℝ) * (w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2) +
          w₁ x * w₂ x * bFamilyPotential b (u t) x := fun x ↦ by
      rw [bFamilyFlux_def]; ring
    simp_rw [hfl]
    have hadd : ∫ x : ℝ, (1 / 2 : ℝ) * (w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2) +
          w₁ x * w₂ x * bFamilyPotential b (u t) x =
        (∫ x : ℝ, (1 / 2 : ℝ) * (w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2)) +
          ∫ x : ℝ, w₁ x * w₂ x * bFamilyPotential b (u t) x := integral_add hi_u2 hi_pot
    rw [hadd, integral_const_mul, mul_add]
    have h2inv : (t * Real.log t)⁻¹ * ((1 / 2 : ℝ) *
        ∫ x : ℝ, w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2) =
        (2 * t * Real.log t)⁻¹ * ∫ x : ℝ, w₁ x * w₂ x * (h1ValueL (u t) x) ^ 2 := by
      rw [mul_assoc (2 : ℝ) t (Real.log t), mul_inv_rev]; ring
    linarith
  rw [hsplit]
  have hw12_int : Integrable (fun x : ℝ ↦ w₁ x * w₂ x) volume := by
    have h2 := TauCeti.integrable_exp_neg_mul_abs (inv_pos.mpr hη_pos)
    refine h2.mono' ((continuous_expAbsWeight.comp (continuous_id.div_const _)).mul
      (continuous_expAbsWeight.comp (continuous_id.div_const _))).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))]
    have h1 : w₁ x * w₂ x ≤ 1 * w₂ x :=
      mul_le_mul_of_nonneg_right (expAbsWeight_le_one _) (expAbsWeight_nonneg _)
    refine h1.trans_eq ?_
    dsimp only [w₂]; rw [one_mul, expAbsWeight_def, abs_div, abs_of_pos hη_pos, inv_mul_eq_div]
  have hswap : ∫ x : ℝ, w₁ x * w₂ x * bFamilyPotential b (u t) x =
      ∫ y : ℝ, helmholtzConv1D (fun x ↦ w₁ x * w₂ x) y * bFamilyDensity b (u t) y := by
    have heq : (fun x : ℝ ↦ w₁ x * w₂ x * bFamilyPotential b (u t) x) =
        fun x ↦ (w₁ x * w₂ x) * helmholtzConv1D (bFamilyDensity b (u t)) x :=
      funext fun x ↦ by rw [bFamilyPotential_def]
    rw [heq]
    exact integral_mul_helmholtzConv1D_eq_of_integrable hw12_int (integrable_bFamilyDensity b (u t))
  have hmu_gt1 : 1 < (lam * eta) / (lam + eta) := by
    have hlam_le_eta : lam ≤ eta := by
      dsimp only [lam, eta]; rw [scaleLambda_def]
      exact div_le_self (Real.rpow_nonneg ht0.le _) (by linarith)
    have hden : lam + eta ≤ 2 * eta := by linarith
    have hpos_d : 0 < lam + eta := add_pos hlam_pos hη_pos
    calc (1 : ℝ) < lam / 2 := by linarith
      _ = (lam * eta) / (2 * eta) := by field_simp [hη_pos.ne']
      _ ≤ (lam * eta) / (lam + eta) :=
          div_le_div_of_nonneg_left (mul_pos hlam_pos hη_pos).le hpos_d hden
  have hhalf_le : (1 / 2 : ℝ) ≤ ((lam * eta) / (lam + eta)) / ((lam * eta) / (lam + eta) + 1) := by
    set m := (lam * eta) / (lam + eta)
    rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
  have hi_tgt := integrable_mul_expAbsWeight_mul
    ((integrable_h1ValueL_sq (u t)).add (integrable_h1DerivL_sq (u t))) lam eta
  have hi_rhs : Integrable (fun y : ℝ ↦
      helmholtzConv1D (fun x ↦ w₁ x * w₂ x) y * bFamilyDensity b (u t) y) volume := by
    refine (integrable_bFamilyDensity b (u t)).bdd_mul
      (c := (1 / 2 : ℝ) * ∫ x : ℝ, |w₁ x * w₂ x|)
      (continuous_helmholtzConv1D_of_memLp
        (memLp_one_iff_integrable.mpr hw12_int)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ helmholtzConv1D (fun x ↦ w₁ x * w₂ x) y :=
      helmholtzConv1D_nonneg (.of_forall fun x ↦
        mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _)) y
    rw [Real.norm_of_nonneg hnn]
    have hb1 := helmholtzConv1D_le_half_integral_abs hw12_int y
    rwa [abs_of_nonneg hnn] at hb1
  have hconv_mono : κ * ∫ y : ℝ, w₁ y * w₂ y * ((h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2) ≤
      ∫ y : ℝ, helmholtzConv1D (fun x ↦ w₁ x * w₂ x) y * bFamilyDensity b (u t) y := by
    rw [← integral_const_mul]
    refine integral_mono (hi_tgt.const_mul κ) hi_rhs fun y ↦ ?_
    have hconv_ge := helmholtzConv1D_expAbsWeight_mul_ge hlam_pos hη_pos hmu_gt1 y
    have hden_ge := bFamilyDensity_ge_min_mul b (u t) y
    have hden_nn := bFamilyDensity_nonneg hb0.le hb3.le (u t) y
    have hw12_nn : 0 ≤ w₁ y * w₂ y := mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _)
    have hsq_nn : 0 ≤ (h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc κ * (w₁ y * w₂ y * ((h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2))
        = (1 / 2 : ℝ) * (w₁ y * w₂ y) *
            (min (b / 2) ((3 - b) / 2) * ((h1ValueL (u t) y) ^ 2 + (h1DerivL (u t) y) ^ 2)) := by
          dsimp only [κ]; ring
      _ ≤ (((lam * eta / (lam + eta)) / (lam * eta / (lam + eta) + 1)) * (w₁ y * w₂ y)) *
            bFamilyDensity b (u t) y := by gcongr
      _ ≤ helmholtzConv1D (fun x ↦ w₁ x * w₂ x) y * bFamilyDensity b (u t) y :=
          mul_le_mul_of_nonneg_right hconv_ge hden_nn
  rw [hswap]
  have htl_pos : 0 ≤ (t * Real.log t)⁻¹ := inv_nonneg.mpr (mul_pos ht0 hlog0).le
  calc κ * (t * Real.log t)⁻¹ *
        ∫ x : ℝ, w₁ x * w₂ x * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)
      = (t * Real.log t)⁻¹ *
          (κ * ∫ x : ℝ, w₁ x * w₂ x * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) := by ring
    _ ≤ (t * Real.log t)⁻¹ *
          ∫ y : ℝ, helmholtzConv1D (fun x ↦ w₁ x * w₂ x) y * bFamilyDensity b (u t) y :=
        mul_le_mul_of_nonneg_left hconv_mono htl_pos

/-- Critical `c = 2 / 3` weighted spacetime `H¹(ℝ)` integrability (`Theorem \ref{TH3}`):
for `0 < b < 3` and any bounded global weak `b`-family solution `u`,
`∫_{10}^∞ (t log t)⁻¹ ∫ exp(-|x| / λ_{2/3}(t)) exp(-|x| / t^{2/3}) (u² + (u')²) dx dt < ∞`. -/
theorem integrableOn_expAbsWeight_two_thirds_h1_sq {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖u t‖ ≤ C) :
    IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi 10) volume := by
  obtain ⟨C, hC_bd⟩ := hbd
  have hC : 0 ≤ C := (norm_nonneg (u 0)).trans (hC_bd 0 le_rfl)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_scaleLambda_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop 4)
  let T₀ : ℝ := max 11 T₁
  have hT₀_10 : 10 < T₀ := by linarith [le_max_left 11 T₁]
  let κ : ℝ := (1 / 2 : ℝ) * min (b / 2) ((3 - b) / 2)
  have hκ : 0 < κ := mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  let C₂ : ℝ := 3 * C + (2 / 3 : ℝ) * C + (1 / 2 + |b / 2| + |(3 - b) / 2|) * C ^ 2
  let C₄ : ℝ := 2
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let M' : ℝ → ℝ := fun t ↦
    let lam := scaleLambda (2 / 3) t
    let eta := t ^ (2 / 3 : ℝ)
    let mu := scaleMu (2 / 3) t
    let lam' := (t ^ ((2 / 3 : ℝ) - 1) / Real.log t) * (2 / 3 - 1 / Real.log t)
    let mu' := t ^ (-(2 / 3 : ℝ)) * Real.log t * ((1 - 2 / 3) * Real.log t + 2)
    (-(mu' / mu) * virialTwoThirdsFun u t) -
      mu⁻¹ * (lam' / lam) * (∫ x : ℝ, (x / lam) * expAbsWeight (x / lam) *
        expAbsWeight (x / eta) * h1ValueL (u t) x) +
      mu⁻¹ * ((2 / 3 : ℝ) * t⁻¹) * (∫ x : ℝ, expAbsSigned (x / lam) * (|x| / eta) *
        expAbsWeight (x / eta) * h1ValueL (u t) x) +
      (t * Real.log t)⁻¹ * (∫ x : ℝ, expAbsWeight (x / lam) * expAbsWeight (x / eta) *
        bFamilyFlux b (u t) x) +
      (mu * eta)⁻¹ * (∫ x : ℝ, expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta) *
        bFamilyFlux b (u t) x)
  let G' : ℝ → ℝ := fun t ↦
    M' t + C₂ * (t * (Real.log t) ^ 2)⁻¹ + C₄ * (t * (Real.log t) ^ 4)⁻¹
  have hG_d : ∀ t ∈ Ici T₀, HasDerivAt (fun s : ℝ ↦
      virialTwoThirdsFun u s - C₂ * (Real.log s)⁻¹ - (C₄ / 3) * (Real.log s) ^ (-3 : ℝ))
      (G' t) t := fun t ht ↦ by
    have ht10 : 10 < t := hT₀_10.trans_le (mem_Ici.mp ht)
    have ht0 : 0 < t := by linarith
    have hlog0 : 0 < Real.log t := by linarith [two_lt_log_of_ten_le ht10.le]
    have hd1 : HasDerivAt (fun s : ℝ ↦ C₂ * (Real.log s)⁻¹)
        (-(C₂ * (t * (Real.log t) ^ 2)⁻¹)) t := by
      refine ((Real.hasDerivAt_log ht0.ne').inv hlog0.ne').const_mul C₂ |>.congr_deriv ?_
      rw [mul_inv_rev]; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (C₄ / 3) * (Real.log s) ^ (-3 : ℝ))
        (-(C₄ * (t * (Real.log t) ^ 4)⁻¹)) t := by
      have hd := (Real.hasDerivAt_log ht0.ne').rpow_const (p := (-3 : ℝ)) (Or.inl hlog0.ne')
      refine (hd.const_mul (C₄ / 3)).congr_deriv ?_
      rw [show (-3 : ℝ) - 1 = -4 by norm_num, Real.rpow_neg hlog0.le,
        show (Real.log t) ^ (4 : ℝ) = (Real.log t) ^ 4 by norm_cast, mul_inv_rev]
      ring
    exact (((hasDerivAt_virialTwoThirdsFun hw ht10).sub hd1).sub hd2).congr_deriv
      (by dsimp only [G', M']; ring)
  have hG_ineq : ∀ t ∈ Ici T₀, κ * (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) ≤ G' t := fun t ht ↦ by
    have ht10 : 10 < t := hT₀_10.trans_le (mem_Ici.mp ht)
    have hlam4 : 4 ≤ scaleLambda (2 / 3) t := hT₁ t ((le_max_right 11 T₁).trans (mem_Ici.mp ht))
    have h1 := (abs_le.mp (virialTwoThirds_m1_le hC_bd ht10)).2
    have h2 := (abs_le.mp (virialTwoThirds_m2_le u ht10)).2
    have h3 := (abs_le.mp (virialTwoThirds_m3_le hC_bd ht10)).1
    have h5 := (abs_le.mp (virialTwoThirds_m5_le (b := b) hC_bd ht10)).1
    have h4 := virialTwoThirds_m4_ge hb0 hb3 u ht10 hlam4
    have hsplit_c2 : C₂ * (t * (Real.log t) ^ 2)⁻¹ =
        (3 * C) * (t * (Real.log t) ^ 2)⁻¹ + ((2 / 3 : ℝ) * C) * (t * (Real.log t) ^ 2)⁻¹ +
          ((1 / 2 + |b / 2| + |(3 - b) / 2|) * C ^ 2) * (t * (Real.log t) ^ 2)⁻¹ := by
      dsimp only [C₂]; ring
    dsimp only [G', M', C₄, κ] at *; rw [hsplit_c2]; linarith
  have hG_nn : ∀ t ∈ Ioi T₀, 0 ≤ G' t := fun t ht ↦ by
    have ht10 : 10 < t := hT₀_10.trans (mem_Ioi.mp ht)
    have htl0 : 0 ≤ (t * Real.log t)⁻¹ :=
      inv_nonneg.mpr (mul_pos (by linarith) (by linarith [two_lt_log_of_ten_le ht10.le])).le
    have hnonneg : 0 ≤ κ * (t * Real.log t)⁻¹ * ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) *
        expAbsWeight (x / t ^ (2 / 3 : ℝ)) * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
      mul_nonneg (mul_nonneg hκ.le htl0) (integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact hnonneg.trans (hG_ineq t (mem_Ioi.mp ht).le)
  have hG_mono : MonotoneOn (fun s : ℝ ↦
      virialTwoThirdsFun u s - C₂ * (Real.log s)⁻¹ - (C₄ / 3) * (Real.log s) ^ (-3 : ℝ))
      (Ici T₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₀)
      (fun t ht ↦ (hG_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_d t (mem_Ioi.mp (interior_Ici (a := T₀) ▸ ht)).le).hasDerivWithinAt)
      (fun t ht ↦ hG_nn t (interior_Ici (a := T₀) ▸ ht))
  obtain ⟨l, hl⟩ := monotoneOn_tendsto_atTop_of_bddAbove (M := C) hG_mono fun t ht ↦ by
    have ht10 : 10 < t := hT₀_10.trans_le (mem_Ici.mp ht)
    have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10.le
    have hM_le : virialTwoThirdsFun u t ≤ C := by
      calc virialTwoThirdsFun u t ≤ C / (Real.log t) ^ 2 :=
            (abs_le.mp (abs_virialTwoThirdsFun_le hC_bd (by linarith))).2
        _ ≤ C / 1 := div_le_div_of_nonneg_left hC zero_lt_one (by nlinarith)
        _ = C := div_one C
    have h1 : 0 ≤ C₂ * (Real.log t)⁻¹ := mul_nonneg hC₂_nn (inv_nonneg.mpr (by linarith))
    have h2 : 0 ≤ (C₄ / 3) * (Real.log t) ^ (-3 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    linarith
  have hG'_int : IntegrableOn G' (Ioi T₀) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hG_d hG_nn hl
  have hcont_ici : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ici 10) := by
    have ht_inv : ContinuousOn (fun s : ℝ ↦ (s * Real.log s)⁻¹) (Ici 10) := fun t ht ↦ by
      have ht10 : 10 ≤ t := mem_Ici.mp ht
      have ht1 : 1 < t := by linarith
      have ht0 : 0 < t := by linarith
      exact ((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).inv₀
        (mul_pos ht0 (Real.log_pos ht1)).ne').continuousWithinAt
    have hw_c := continuousOn_integral_weight_h1_sq (S := Ici 10)
      (W := fun t x ↦ expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)))
      (fun _ ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht]))
      (isWeakBFamilySolution_def b u |>.mp hw).1
      (fun _ _ ↦ ((continuous_expAbsWeight.comp (continuous_id.div_const _)).mul
        (continuous_expAbsWeight.comp (continuous_id.div_const _))).aestronglyMeasurable)
      (fun _ _ x ↦ by
        rw [abs_of_nonneg (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))]
        exact expAbsWeight_mul_le_one _ _ x)
      (fun x t ht ↦ by
        have ht1 : 1 < t := by linarith [mem_Ici.mp ht]
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have hc1 : ContinuousAt (fun s : ℝ ↦ expAbsWeight (x / scaleLambda (2 / 3) s)) t :=
          continuous_expAbsWeight.continuousAt.comp (continuousAt_const.div
            (hasDerivAt_scaleLambda (2 / 3) ht1).continuousAt (scaleLambda_pos (2 / 3) ht1).ne')
        have hc2 : ContinuousAt (fun s : ℝ ↦ expAbsWeight (x / s ^ (2 / 3 : ℝ))) t :=
          continuous_expAbsWeight.continuousAt.comp (continuousAt_const.div
            (continuousAt_id.rpow_const (Or.inl ht0.ne')) (Real.rpow_pos_of_pos ht0 _).ne')
        exact (hc1.mul hc2).continuousWithinAt)
    exact ht_inv.mul hw_c
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi T₀) volume := by
    refine (hG'_int.const_mul κ⁻¹).mono'
      ((hcont_ici.mono (Ioi_subset_Ici (by linarith))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht10 : 10 < t := hT₀_10.trans (mem_Ioi.mp ht)
    have htl0 : 0 ≤ (t * Real.log t)⁻¹ :=
      inv_nonneg.mpr (mul_pos (by linarith) (by linarith [two_lt_log_of_ten_le ht10.le])).le
    have hint_nn : 0 ≤ ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) *
        expAbsWeight (x / t ^ (2 / 3 : ℝ)) * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
      integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg htl0 hint_nn)]
    calc (t * Real.log t)⁻¹ * ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) *
            expAbsWeight (x / t ^ (2 / 3 : ℝ)) * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)
        = κ⁻¹ * (κ * (t * Real.log t)⁻¹ * ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) *
            expAbsWeight (x / t ^ (2 / 3 : ℝ)) *
            ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) := by field_simp [hκ.ne']
      _ ≤ κ⁻¹ * G' t := mul_le_mul_of_nonneg_left (hG_ineq t (mem_Ioi.mp ht).le)
          (inv_nonneg.mpr hκ.le)
  have hhead : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioc 10 T₀) volume :=
    (hcont_ici.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [show Ioi (10 : ℝ) = Ioc 10 T₀ ∪ Ioi T₀ from (Ioc_union_Ioi_eq_Ioi hT₀_10.le).symm]
  exact hhead.union hint_tail

/-- `Theorem \ref{TH3}` (`preprint.tex` lines 252–260): for `0 < b < 3` and any global weak
`b`-family solution `u ∈ C([0, ∞); H¹(ℝ)) ∩ L^∞([0, ∞); H¹(ℝ))`,
`‖u(t)‖_{H¹(Λ_{2/3}(t))}` is cobounded under `(· ≥ ·)` along `atTop` and satisfies
`liminf_{t → ∞} ‖u(t)‖_{H¹(Λ_{2/3}(t))} = 0`. -/
theorem tendsto_liminf_h1SetNorm_two_thirds_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖u t‖ ≤ C) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ h1SetNorm (expandingInterval (2 / 3) t) (u t)) ∧
    Filter.liminf (fun t ↦ h1SetNorm (expandingInterval (2 / 3) t) (u t)) atTop = 0 := by
  have hint := integrableOn_expAbsWeight_two_thirds_h1_sq hb0 hb3 hw hbd
  have hfreq_w := frequently_le_of_not_integrableOn
    ((continuousOn_inv_mul_log (by norm_num)).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht ↦ inv_nonneg.mpr (mul_pos (by linarith [mem_Ioi.mp ht])
      (by linarith [two_lt_log_of_ten_le (mem_Ioi.mp ht).le])).le)
    (fun b' hb' hnot ↦ not_integrableOn_inv_mul_log_Ioi (by linarith)
      (hnot.congr_fun (fun t _ ↦ (one_div _).symm) measurableSet_Ioi))
    hint
  rw [show (fun t ↦ h1SetNorm (expandingInterval (2 / 3) t) (u t)) =
      fun t ↦ Real.sqrt (h1SetNormSq (expandingInterval (2 / 3) t) (u t)) from
    funext fun t ↦ h1SetNorm_def _ _]
  refine liminf_sqrt_eq_zero_of_frequently_le
    (.of_forall fun t ↦ h1SetNormSq_nonneg (expandingInterval (2 / 3) t) (u t)) fun δ hδ ↦ ?_
  have hδ' : 0 < Real.exp (-2) * δ := mul_pos (Real.exp_pos _) hδ
  refine ((hfreq_w (Real.exp (-2) * δ) hδ').and_eventually (eventually_gt_atTop (10 : ℝ))).mono
    fun t ⟨ht_le, ht10⟩ ↦ ?_
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hlog1 : 1 < Real.log t := by linarith [two_lt_log_of_ten_le ht10.le]
  have hlam : 0 < scaleLambda (2 / 3) t := scaleLambda_pos (2 / 3) ht1
  have hη : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hi_sq := integrable_mul_expAbsWeight_mul
    ((integrable_h1ValueL_sq (u t)).add (integrable_h1DerivL_sq (u t)))
    (scaleLambda (2 / 3) t) (t ^ (2 / 3 : ℝ))
  have hge : ∀ x ∈ Ioo (-scaleLambda (2 / 3) t) (scaleLambda (2 / 3) t),
      Real.exp (-2) ≤ expAbsWeight (x / scaleLambda (2 / 3) t) *
        expAbsWeight (x / t ^ (2 / 3 : ℝ)) := fun x hx ↦ by
    have hax : |x| < scaleLambda (2 / 3) t := abs_lt.mpr (mem_Ioo.mp hx)
    have h1 : Real.exp (-1) ≤ expAbsWeight (x / scaleLambda (2 / 3) t) := by
      rw [expAbsWeight_def, abs_div, abs_of_pos hlam]
      exact Real.exp_le_exp.mpr (neg_le_neg ((div_le_one hlam).mpr hax.le))
    have hlam_le : scaleLambda (2 / 3) t ≤ t ^ (2 / 3 : ℝ) := by
      rw [scaleLambda_def]; exact div_le_self hη.le hlog1.le
    have h2 : Real.exp (-1) ≤ expAbsWeight (x / t ^ (2 / 3 : ℝ)) := by
      rw [expAbsWeight_def, abs_div, abs_of_pos hη]
      exact Real.exp_le_exp.mpr (neg_le_neg ((div_le_one hη).mpr (hax.le.trans hlam_le)))
    calc Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      _ ≤ expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (expAbsWeight_nonneg _)
  have hset := h1SetNormSq_le_mul_integral_of_weight measurableSet_Ioo (u t)
    (Real.exp_pos (-2)) (fun _ ↦ mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))
    hge hi_sq
  rw [expandingInterval_eq_Ioo_scaleLambda ht0.le]
  calc h1SetNormSq (Ioo (-scaleLambda (2 / 3) t) (scaleLambda (2 / 3) t)) (u t)
      ≤ (Real.exp (-2))⁻¹ * ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) *
          expAbsWeight (x / t ^ (2 / 3 : ℝ)) * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
        hset
    _ ≤ (Real.exp (-2))⁻¹ * (Real.exp (-2) * δ) :=
        mul_le_mul_of_nonneg_left ht_le (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = δ := inv_mul_cancel_left₀ (Real.exp_pos _).ne' δ

/-- `Lemma 3.1` (`preprint.tex` lines 416–421): for `0 < b < 3`, `0 < c < 2 / 3`, arbitrary `q : ℝ`,
and any bounded global weak `b`-family solution `u`,
`∫_{10}^∞ (t log t)⁻¹ ∫ exp(-|x| / λ_c(t)) exp(-|x| / λ_c(t)^q) (u² + (u')²) dx dt < ∞`. -/
theorem integrableOn_expAbsWeight_mul_h1_sq_of_bound {b c q : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    (hc0 : 0 < c) (hc23 : c < 2 / 3)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hw : IsWeakBFamilySolution b u)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖u t‖ ≤ C) :
    IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda c t) * expAbsWeight (x / (scaleLambda c t) ^ q) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi 10) volume := by
  have hc_diff : 0 < 2 / 3 - c := sub_pos.mpr hc23
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hc_diff).eventually_ge_atTop 2)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((tendsto_scaleLambda_atTop hc0).eventually_ge_atTop 1)
  let T₀ : ℝ := max 11 (max T₁ T₂)
  have hT₀_10 : 10 < T₀ := by linarith [le_max_left 11 (max T₁ T₂)]
  have hint_23 := integrableOn_expAbsWeight_two_thirds_h1_sq hb0 hb3 hw hbd
  have hcont_ici : ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda c t) * expAbsWeight (x / (scaleLambda c t) ^ q) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ici 10) := by
    have ht_inv : ContinuousOn (fun s : ℝ ↦ (s * Real.log s)⁻¹) (Ici 10) := fun t ht ↦ by
      have ht10 : 10 ≤ t := mem_Ici.mp ht
      have ht1 : 1 < t := by linarith
      have ht0 : 0 < t := by linarith
      exact ((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).inv₀
        (mul_pos ht0 (Real.log_pos ht1)).ne').continuousWithinAt
    have hw_c := continuousOn_integral_weight_h1_sq (S := Ici 10)
      (W := fun t x ↦ expAbsWeight (x / scaleLambda c t) * expAbsWeight (x / (scaleLambda c t) ^ q))
      (fun _ ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht]))
      (isWeakBFamilySolution_def b u |>.mp hw).1
      (fun _ _ ↦ ((continuous_expAbsWeight.comp (continuous_id.div_const _)).mul
        (continuous_expAbsWeight.comp (continuous_id.div_const _))).aestronglyMeasurable)
      (fun _ _ x ↦ by
        rw [abs_of_nonneg (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))]
        exact expAbsWeight_mul_le_one _ _ x)
      (fun x t ht ↦ by
        have ht1 : 1 < t := by linarith [mem_Ici.mp ht]
        have hlam_pos : 0 < scaleLambda c t := scaleLambda_pos c ht1
        have hlam_c := (hasDerivAt_scaleLambda c ht1).continuousAt
        have hc1 : ContinuousAt (fun s : ℝ ↦ expAbsWeight (x / scaleLambda c s)) t :=
          continuous_expAbsWeight.continuousAt.comp (continuousAt_const.div hlam_c hlam_pos.ne')
        have hc2 : ContinuousAt (fun s : ℝ ↦ expAbsWeight (x / (scaleLambda c s) ^ q)) t :=
          continuous_expAbsWeight.continuousAt.comp (continuousAt_const.div
            (hlam_c.rpow_const (Or.inl hlam_pos.ne')) (Real.rpow_pos_of_pos hlam_pos q).ne')
        exact (hc1.mul hc2).continuousWithinAt)
    exact ht_inv.mul hw_c
  have hhead : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda c t) * expAbsWeight (x / (scaleLambda c t) ^ q) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioc 10 T₀) volume :=
    (hcont_ici.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_tail : IntegrableOn (fun t : ℝ ↦ (t * Real.log t)⁻¹ *
      ∫ x : ℝ, expAbsWeight (x / scaleLambda c t) * expAbsWeight (x / (scaleLambda c t) ^ q) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) (Ioi T₀) volume := by
    refine (hint_23.mono_set (Ioi_subset_Ioi hT₀_10.le)).mono'
      ((hcont_ici.mono (Ioi_subset_Ici (by linarith))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT₀ : T₀ < t := mem_Ioi.mp ht
    have ht10 : 10 < t := hT₀_10.trans htT₀
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10.le
    have hpow2 : 2 ≤ t ^ (2 / 3 - c) := hT₁ t ((le_max_left T₁ T₂).trans
      ((le_max_right 11 (max T₁ T₂)).trans htT₀.le))
    have hlam_c1 : 1 ≤ scaleLambda c t := hT₂ t ((le_max_right T₁ T₂).trans
      ((le_max_right 11 (max T₁ T₂)).trans htT₀.le))
    have hlam_c : 0 < scaleLambda c t := zero_lt_one.trans_le hlam_c1
    have hlam_23 : 0 < scaleLambda (2 / 3) t := scaleLambda_pos (2 / 3) ht1
    have hη : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
    have htl0 : 0 ≤ (t * Real.log t)⁻¹ := inv_nonneg.mpr (mul_pos ht0 (by linarith)).le
    have hinv_le : (scaleLambda (2 / 3) t)⁻¹ + (t ^ (2 / 3 : ℝ))⁻¹ ≤ (scaleLambda c t)⁻¹ := by
      rw [scaleLambda_def, scaleLambda_def, inv_div, inv_div]
      have hpow_sub : t ^ (2 / 3 - c) = t ^ (2 / 3 : ℝ) / t ^ c := Real.rpow_sub ht0 _ _
      have hnum : Real.log t + 1 ≤ t ^ (2 / 3 - c) * Real.log t := by
        have h2l : Real.log t + 1 ≤ 2 * Real.log t := by linarith
        exact h2l.trans (mul_le_mul_of_nonneg_right hpow2 (by linarith))
      calc Real.log t / t ^ (2 / 3 : ℝ) + (t ^ (2 / 3 : ℝ))⁻¹
          = (Real.log t + 1) / t ^ (2 / 3 : ℝ) := by rw [add_div, one_div]
        _ ≤ (t ^ (2 / 3 - c) * Real.log t) / t ^ (2 / 3 : ℝ) :=
            div_le_div_of_nonneg_right hnum hη.le
        _ = Real.log t / t ^ c := by
            rw [hpow_sub]; field_simp [hη.ne', (Real.rpow_pos_of_pos ht0 c).ne']
    have hint_nn : 0 ≤ ∫ x : ℝ, expAbsWeight (x / scaleLambda c t) *
        expAbsWeight (x / (scaleLambda c t) ^ q) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) :=
      integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hi_lhs := integrable_mul_expAbsWeight_mul
      ((integrable_h1ValueL_sq (u t)).add (integrable_h1DerivL_sq (u t)))
      (scaleLambda c t) ((scaleLambda c t) ^ q)
    have hi_rhs := integrable_mul_expAbsWeight_mul
      ((integrable_h1ValueL_sq (u t)).add (integrable_h1DerivL_sq (u t)))
      (scaleLambda (2 / 3) t) (t ^ (2 / 3 : ℝ))
    have hint_le : ∫ x : ℝ, expAbsWeight (x / scaleLambda c t) *
          expAbsWeight (x / (scaleLambda c t) ^ q) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) ≤
        ∫ x : ℝ, expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) := by
      refine integral_mono hi_lhs hi_rhs fun x ↦ ?_
      have hw_le : expAbsWeight (x / scaleLambda c t) * expAbsWeight (x / (scaleLambda c t) ^ q) ≤
          expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) := by
        have h1 : expAbsWeight (x / scaleLambda c t) * expAbsWeight (x / (scaleLambda c t) ^ q) ≤
            expAbsWeight (x / scaleLambda c t) :=
          mul_le_of_le_one_right (expAbsWeight_nonneg _) (expAbsWeight_le_one _)
        have h2 : expAbsWeight (x / scaleLambda c t) ≤
            expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) := by
          rw [expAbsWeight_def, expAbsWeight_def, expAbsWeight_def, ← Real.exp_add,
            abs_div, abs_div, abs_div, abs_of_pos hlam_c, abs_of_pos hlam_23, abs_of_pos hη]
          refine Real.exp_le_exp.mpr ?_
          have heq1 : -(|x| / scaleLambda c t) = -(|x| * (scaleLambda c t)⁻¹) := by ring
          have heq2 : -(|x| / scaleLambda (2 / 3) t) + -(|x| / t ^ (2 / 3 : ℝ)) =
              -(|x| * ((scaleLambda (2 / 3) t)⁻¹ + (t ^ (2 / 3 : ℝ))⁻¹)) := by ring
          rw [heq1, heq2, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left hinv_le (abs_nonneg x)
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_right hw_le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg htl0 hint_nn)]
    exact mul_le_mul_of_nonneg_left hint_le htl0
  rw [show Ioi (10 : ℝ) = Ioc 10 T₀ ∪ Ioi T₀ from (Ioc_union_Ioi_eq_Ioi hT₀_10.le).symm]
  exact hhead.union hint_tail

/-! ### Part 4: Non-vacuity witness checks on nontrivial peakon traveling waves -/

/-- Uniform `H¹(ℝ)` norm bound `‖peakonH1 c t‖ ≤ √2 * |c|` for every peakon `peakonH1 c`. -/
theorem norm_peakonH1_le (c t : ℝ) : ‖peakonH1 c t‖ ≤ Real.sqrt 2 * |c| := by
  have hv : ‖h1ValueL (peakonH1 c t)‖ ^ 2 = c ^ 2 := by
    rw [norm_sq_lp_two_eq_integral]
    have hcongr : ∫ x : ℝ, (h1ValueL (peakonH1 c t) x) ^ 2 =
        ∫ x : ℝ, c ^ 2 * Real.exp (-(2 * |x - c * t|)) := by
      refine integral_congr_ae ((h1ValueL_peakonH1_ae c t).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, mul_pow, expAbsWeight_def, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hcongr, integral_const_mul, integral_sub_right_eq_self
        (fun x ↦ Real.exp (-(2 * |x|))) (c * t),
      TauCeti.integral_exp_neg_mul_abs two_pos]
    norm_num
  have hd : ‖h1DerivL (peakonH1 c t)‖ ^ 2 ≤ c ^ 2 := by
    rw [norm_sq_lp_two_eq_integral]
    have hi_r : Integrable (fun x : ℝ ↦ c ^ 2 * Real.exp (-(2 * |x - c * t|))) volume :=
      ((TauCeti.integrable_exp_neg_mul_abs two_pos).comp_sub_right (c * t)).const_mul _
    calc ∫ x : ℝ, (h1DerivL (peakonH1 c t) x) ^ 2
        ≤ ∫ x : ℝ, c ^ 2 * Real.exp (-(2 * |x - c * t|)) := by
          refine integral_mono_ae (integrable_h1DerivL_sq (peakonH1 c t)) hi_r ?_
          filter_upwards [h1DerivL_peakonH1_ae c t] with x hx
          rw [hx, mul_pow]
          have h1 : (expAbsWeightDeriv (x - c * t)) ^ 2 ≤ Real.exp (-(2 * |x - c * t|)) := by
            rw [← sq_abs]
            have hle := abs_expAbsWeightDeriv_le (x - c * t)
            calc |expAbsWeightDeriv (x - c * t)| ^ 2
                ≤ (expAbsWeight (x - c * t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
              _ = Real.exp (-(2 * |x - c * t|)) := by
                  rw [expAbsWeight_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
      _ = c ^ 2 := by
          rw [integral_const_mul, integral_sub_right_eq_self
              (fun x ↦ Real.exp (-(2 * |x|))) (c * t),
            TauCeti.integral_exp_neg_mul_abs two_pos]
          norm_num
  have hsq : ‖peakonH1 c t‖ ^ 2 ≤ (Real.sqrt 2 * |c|) ^ 2 := by
    rw [norm_sq_h1_eq, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

/-- Joint non-vacuity witness for `weakDecay_ch` (`a = 0`) on any nontrivial peakon `peakonH1 c`
(`c ≠ 0`). -/
theorem weakDecay_ch_peakonH1 {c : ℝ} (hc : c ≠ 0) :
    peakonH1 c 0 ≠ 0 ∧
    IsWeakCHSolution (peakonH1 c) ∧
    (∀ t, 0 ≤ t → Integrable (h1ValueL (peakonH1 c t) : ℝ → ℝ) volume) ∧
    (∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| ≤ C * (1 + t ^ 2) ^ ((0 : ℝ) / 2)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ h1SetNorm (expandingInterval (1 - 0) t) (peakonH1 c t)) ∧
    Filter.liminf (fun t ↦ h1SetNorm (expandingInterval (1 - 0) t) (peakonH1 c t)) atTop = 0 := by
  have hw : IsWeakCHSolution (peakonH1 c) :=
    (isWeakCHSolution_iff (peakonH1 c)).mpr (isWeakBFamilySolution_peakonH1 2 c)
  have hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (peakonH1 c t) : ℝ → ℝ) volume :=
    fun t _ ↦ integrable_peakonH1 c t
  have hbd : ∃ C : ℝ, ∀ t, 0 ≤ t →
      ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| ≤ C * (1 + t ^ 2) ^ ((0 : ℝ) / 2) :=
    ⟨2 * |c|, fun t _ ↦ by
      rw [integral_abs_peakonH1, zero_div, Real.rpow_zero, mul_one]⟩
  exact ⟨peakonH1_ne_zero hc 0, hw, hu1, hbd,
    weakDecay_ch le_rfl zero_lt_one hw hu1 hbd⟩

/-- Joint non-vacuity witness for `weakDecay_dp` (`a = 0`) on any nontrivial peakon `peakonH1 c`
(`c ≠ 0`). -/
theorem weakDecay_dp_peakonH1 {c : ℝ} (hc : c ≠ 0) :
    peakonH1 c 0 ≠ 0 ∧
    IsWeakDPSolution (peakonH1 c) ∧
    (∀ t, 0 ≤ t → Integrable (h1ValueL (peakonH1 c t) : ℝ → ℝ) volume) ∧
    (∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| ≤ C * (1 + t ^ 2) ^ ((0 : ℝ) / 2)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ l2SetNorm (expandingInterval (1 - 0) t) (h1ValueL (peakonH1 c t))) ∧
    Filter.liminf (fun t ↦ l2SetNorm (expandingInterval (1 - 0) t) (h1ValueL (peakonH1 c t)))
      atTop = 0 := by
  have hw : IsWeakDPSolution (peakonH1 c) :=
    (isWeakDPSolution_iff (peakonH1 c)).mpr (isWeakBFamilySolution_peakonH1 3 c)
  have hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (peakonH1 c t) : ℝ → ℝ) volume :=
    fun t _ ↦ integrable_peakonH1 c t
  have hbd : ∃ C : ℝ, ∀ t, 0 ≤ t →
      ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| ≤ C * (1 + t ^ 2) ^ ((0 : ℝ) / 2) :=
    ⟨2 * |c|, fun t _ ↦ by
      rw [integral_abs_peakonH1, zero_div, Real.rpow_zero, mul_one]⟩
  exact ⟨peakonH1_ne_zero hc 0, hw, hu1, hbd,
    weakDecay_dp le_rfl zero_lt_one hw hu1 hbd⟩

/-- Joint non-vacuity witness for `tendsto_liminf_h1SetNorm_two_thirds_zero` (`0 < b < 3`) on any
nontrivial peakon `peakonH1 c` (`c ≠ 0`). -/
theorem tendsto_liminf_h1SetNorm_two_thirds_zero_peakonH1 {b c : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    (hc : c ≠ 0) :
    peakonH1 c 0 ≠ 0 ∧
    IsWeakBFamilySolution b (peakonH1 c) ∧
    (∃ C : ℝ, ∀ t, 0 ≤ t → ‖peakonH1 c t‖ ≤ C) ∧
    Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun t ↦ h1SetNorm (expandingInterval (2 / 3) t) (peakonH1 c t)) ∧
    Filter.liminf (fun t ↦ h1SetNorm (expandingInterval (2 / 3) t) (peakonH1 c t)) atTop = 0 := by
  have hw := isWeakBFamilySolution_peakonH1 b c
  have hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖peakonH1 c t‖ ≤ C :=
    ⟨Real.sqrt 2 * |c|, fun t _ ↦ norm_peakonH1_le c t⟩
  exact ⟨peakonH1_ne_zero hc 0, hw, hbd,
    tendsto_liminf_h1SetNorm_two_thirds_zero hb0 hb3 hw hbd⟩

end Papers.arxiv_2408_07043
