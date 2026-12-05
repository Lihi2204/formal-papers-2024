/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v1),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2412_16163.Defs

import PaperLib.Analysis.Real.DiniDeriv
import PaperLib.Optimization.Control.FixedTimeControl.PowerInequalities
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminary Lemmas for Predefined-Time Distributed Zero-Gradient-Sum Optimization

Power-sum inequalities (Lemma 1), predefined-time Lyapunov criteria (Lemmas 2–3), AC scalar decay,
sharp power-series bounds with `\kappa(E, p)` time-scale kernels, Hessian bounds/invertibility,
global minimizer existence/uniqueness, and weighted graph estimates for `arXiv:2412.16163v1`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ODE

/-- A normalized time-scale kernel on `(0, ∞)`. -/
structure IsTimeScaleFunc (Φ : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn Φ (Ioi 0)
  pos : ∀ ⦃z : ℝ⦄, 0 < z → 0 < Φ z
  integrableOn : IntegrableOn Φ (Ioi 0)
  integral_eq_one : ∫ z in Ioi (0 : ℝ), Φ z = 1

/-- Characterization of `ODE.IsTimeScaleFunc`. -/
theorem isTimeScaleFunc_iff {Φ : ℝ → ℝ} :
    IsTimeScaleFunc Φ ↔ ContinuousOn Φ (Ioi 0) ∧ (∀ z : ℝ, 0 < z → 0 < Φ z) ∧
      IntegrableOn Φ (Ioi 0) ∧ ∫ z in Ioi (0 : ℝ), Φ z = 1 :=
  ⟨fun h ↦ ⟨h.continuousOn, fun _ hz ↦ h.pos hz, h.integrableOn, h.integral_eq_one⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun _ hz ↦ h2 _ hz, h3, h4⟩⟩

/-- Odd reciprocal time-scale rate function `z ↦ sign(z) / Φ(|z|)`. -/
@[expose] def timeScalePsi (Φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.sign z * (Φ |z|)⁻¹

/-- Value of `timeScalePsi` on `(0, ∞)`. -/
theorem timeScalePsi_of_pos {Φ : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    timeScalePsi Φ z = (Φ z)⁻¹ := by
  rw [timeScalePsi, Real.sign_of_pos hz, one_mul, abs_of_pos hz]

/-- Value of `timeScalePsi` at `0`. -/
@[simp] theorem timeScalePsi_zero (Φ : ℝ → ℝ) : timeScalePsi Φ 0 = 0 := by
  simp [timeScalePsi]

/-- Positivity of `timeScalePsi` on `(0, ∞)` for a time-scale function. -/
theorem timeScalePsi_pos_of_pos {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {z : ℝ} (hz : 0 < z) :
    0 < timeScalePsi Φ z := by
  rw [timeScalePsi_of_pos hz]; exact inv_pos.mpr (hΦ.pos hz)

/-- Cumulative time-scale integral `y ↦ ∫_{0}^{y} Φ(z) dz`. -/
@[expose] def timeScaleIntegral (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Ioc 0 y, Φ z

/-- `timeScaleIntegral` vanishes at `0`. -/
@[simp] theorem timeScaleIntegral_zero (Φ : ℝ → ℝ) : timeScaleIntegral Φ 0 = 0 := by
  simp [timeScaleIntegral]

private lemma timeScaleIntegral_eq_intervalIntegral {Φ : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) :
    timeScaleIntegral Φ y = ∫ z in (0 : ℝ)..y, Φ z := by
  rw [timeScaleIntegral, intervalIntegral.integral_of_le hy]

/-- Nonnegativity of `timeScaleIntegral` for a time-scale function. -/
theorem timeScaleIntegral_nonneg {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {y : ℝ} (_hy : 0 ≤ y) :
    0 ≤ timeScaleIntegral Φ y :=
  setIntegral_nonneg measurableSet_Ioc fun _ hz ↦ (hΦ.pos hz.1).le

private lemma setIntegral_pos_of_isTimeScaleFunc {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Ioi 0) (hs_vol : volume s ≠ 0) :
    0 < ∫ z in s, Φ z := by
  have hint : IntegrableOn Φ s := hΦ.integrableOn.mono_set hs_sub
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hs_meas fun _ hz ↦ (hΦ.pos (hs_sub hz)).le) hint]
  have hsup : s ⊆ Function.support Φ ∩ s := fun z hz ↦ ⟨(hΦ.pos (hs_sub hz)).ne', hz⟩
  exact pos_iff_ne_zero.mpr fun h0 ↦ hs_vol (measure_mono_null hsup h0)

/-- Strict positivity of `timeScaleIntegral` on `(0, ∞)`. -/
theorem timeScaleIntegral_pos {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {y : ℝ} (hy : 0 < y) :
    0 < timeScaleIntegral Φ y :=
  setIntegral_pos_of_isTimeScaleFunc hΦ measurableSet_Ioc Ioc_subset_Ioi_self
    (by rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.mpr hy).ne')

/-- Strict monotonicity of `timeScaleIntegral` on `[0, ∞)`. -/
private lemma strictMonoOn_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    StrictMonoOn (timeScaleIntegral Φ) (Ici 0) := fun a ha b _ hab ↦ by
  have hsplit : Ioc 0 b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hab.le).symm
  have hdisj : Disjoint (Ioc 0 a) (Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  rw [timeScaleIntegral, timeScaleIntegral, hsplit,
    setIntegral_union hdisj measurableSet_Ioc
      (hΦ.integrableOn.mono_set Ioc_subset_Ioi_self)
      (hΦ.integrableOn.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))]
  have hpos := setIntegral_pos_of_isTimeScaleFunc hΦ measurableSet_Ioc
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  linarith

/-- Strict upper bound `timeScaleIntegral Φ y < 1` for `y ≥ 0`. -/
theorem timeScaleIntegral_lt_one {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {y : ℝ} (hy : 0 ≤ y) :
    timeScaleIntegral Φ y < 1 := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi hy).symm
  have hdisj : Disjoint (Ioc 0 y) (Ioi y) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have h1 := hΦ.integral_eq_one
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hΦ.integrableOn.mono_set Ioc_subset_Ioi_self)
    (hΦ.integrableOn.mono_set (Ioi_subset_Ioi hy))] at h1
  have htail := setIntegral_pos_of_isTimeScaleFunc hΦ measurableSet_Ioi (Ioi_subset_Ioi hy)
    (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero)
  rw [timeScaleIntegral]; linarith

/-- Derivative of `timeScaleIntegral Φ` on `(0, ∞)` is `Φ`. -/
theorem hasDerivAt_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (timeScaleIntegral Φ) (Φ y) y := by
  set a : ℝ := y / 2
  have ha : 0 < a := half_pos hy
  have hay : a < y := half_lt_self hy
  have hbase : HasDerivAt (fun u ↦ timeScaleIntegral Φ a + ∫ z in a..u, Φ z) (Φ y) y := by
    have hint : IntervalIntegrable Φ volume a y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hay.le).mpr
        (hΦ.integrableOn.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)))
    have hcont : ContinuousAt Φ y := hΦ.continuousOn.continuousAt (Ioi_mem_nhds hy)
    exact ((hasDerivAt_const y (timeScaleIntegral Φ a)).add
      (intervalIntegral.integral_hasDerivAt_right hint
        (hΦ.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi y hy) hcont)).congr_deriv
      (zero_add _)
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hay] with u hu
  have hdisj : Disjoint (Ioc 0 a) (Ioc a u) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  rw [timeScaleIntegral, timeScaleIntegral, intervalIntegral.integral_of_le hu.le,
    ← setIntegral_union hdisj measurableSet_Ioc
      (hΦ.integrableOn.mono_set Ioc_subset_Ioi_self)
      (hΦ.integrableOn.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))),
    Ioc_union_Ioc_eq_Ioc ha.le hu.le]

private lemma continuousOn_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    ContinuousOn (timeScaleIntegral Φ) (Ici 0) := by
  intro y hy
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  have hM : y < y + 1 := lt_add_one y
  have hint : IntegrableOn Φ (uIcc 0 (y + 1)) volume := by
    rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
    exact hΦ.integrableOn.mono_set Ioc_subset_Ioi_self
  have hc : ContinuousOn (fun u ↦ ∫ z in (0 : ℝ)..u, Φ z) (uIcc 0 (y + 1)) :=
    intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y + 1)] at hc
  have hcw : ContinuousWithinAt (fun u ↦ ∫ z in (0 : ℝ)..u, Φ z) (Icc 0 (y + 1)) y :=
    hc y ⟨hy0, hM.le⟩
  have hnhds : Icc (0 : ℝ) (y + 1) ∈ 𝓝[Ici (0 : ℝ)] y :=
    mem_nhdsWithin.mpr ⟨Iio (y + 1), isOpen_Iio, hM, fun _ hz ↦ ⟨hz.2, hz.1.le⟩⟩
  refine (hcw.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq ?_
    (timeScaleIntegral_eq_intervalIntegral hy0)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact timeScaleIntegral_eq_intervalIntegral hu

private lemma tendsto_timeScaleIntegral_atTop {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    Tendsto (timeScaleIntegral Φ) atTop (𝓝 1) := by
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hΦ.integrableOn tendsto_id
  rw [hΦ.integral_eq_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  exact (timeScaleIntegral_eq_intervalIntegral hy).symm

/-- Inverse of `timeScaleIntegral Φ` on `[0, 1)`. -/
@[expose] def timeScaleInv (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {y : ℝ | 0 ≤ y ∧ u ≤ timeScaleIntegral Φ y}

/-- Nonnegativity of `timeScaleInv` for every `Φ` and `u`. -/
theorem timeScaleInv_nonneg (Φ : ℝ → ℝ) (u : ℝ) : 0 ≤ timeScaleInv Φ u := by
  by_cases hne : ({y : ℝ | 0 ≤ y ∧ u ≤ timeScaleIntegral Φ y}).Nonempty
  · exact le_csInf hne fun _ hy ↦ hy.1
  · rw [timeScaleInv, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma exists_timeScaleIntegral_eq {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : ∃ y ≥ 0, timeScaleIntegral Φ y = u := by
  obtain ⟨M, hM⟩ := ((tendsto_timeScaleIntegral_atTop hΦ).eventually (Ioi_mem_nhds hu1)).exists
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hle : u ≤ timeScaleIntegral Φ (max M 0) := by
    rcases le_total M 0 with hMn | hMp
    · have h0 : timeScaleIntegral Φ M = 0 := by
        simp [timeScaleIntegral, Ioc_eq_empty (not_lt.mpr hMn)]
      linarith
    · rw [max_eq_left hMp]; exact hM.le
  have himg := intermediate_value_Icc hM0 ((continuousOn_timeScaleIntegral hΦ).mono
    Icc_subset_Ici_self)
  obtain ⟨y, hy, hyu⟩ := himg ⟨by simpa [timeScaleIntegral_zero] using hu0, hle⟩
  exact ⟨y, hy.1, hyu⟩

private lemma timeScaleInv_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {y : ℝ} (hy : 0 ≤ y) : timeScaleInv Φ (timeScaleIntegral Φ y) = y := by
  refine le_antisymm (csInf_le ⟨0, fun _ hz ↦ hz.1⟩ ⟨hy, le_rfl⟩) ?_
  refine le_csInf ⟨y, hy, le_rfl⟩ fun z hz ↦ ?_
  by_contra hlt
  exact (strictMonoOn_timeScaleIntegral hΦ hz.1 hy (not_le.mp hlt)).not_ge hz.2

private lemma timeScaleIntegral_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : timeScaleIntegral Φ (timeScaleInv Φ u) = u := by
  obtain ⟨y, hy, rfl⟩ := exists_timeScaleIntegral_eq hΦ hu0 hu1
  rw [timeScaleInv_timeScaleIntegral hΦ hy]

private lemma timeScaleInv_zero {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    timeScaleInv Φ 0 = 0 := by
  simpa only [timeScaleIntegral_zero] using timeScaleInv_timeScaleIntegral hΦ le_rfl

private lemma timeScaleInv_pos {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < timeScaleInv Φ u := by
  refine lt_of_le_of_ne (timeScaleInv_nonneg Φ u) fun h0 ↦ ?_
  have h := timeScaleIntegral_timeScaleInv hΦ hu0.le hu1
  rw [← h0, timeScaleIntegral_zero] at h; linarith

private lemma strictMonoOn_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    StrictMonoOn (timeScaleInv Φ) (Ico 0 1) := fun u hu v hv huv ↦ by
  by_contra hle
  have hge := (strictMonoOn_timeScaleIntegral hΦ).monotoneOn
    (timeScaleInv_nonneg Φ v) (timeScaleInv_nonneg Φ u) (not_lt.mp hle)
  rw [timeScaleIntegral_timeScaleInv hΦ hv.1 hv.2,
    timeScaleIntegral_timeScaleInv hΦ hu.1 hu.2] at hge
  linarith

private lemma continuousOn_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    ContinuousOn (timeScaleInv Φ) (Ico 0 1) := fun u hu ↦ by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set y := timeScaleInv Φ u
  have hy_nn : 0 ≤ y := timeScaleInv_nonneg Φ u
  have hhi : u < timeScaleIntegral Φ (y + ε) := by
    rw [← timeScaleIntegral_timeScaleInv hΦ hu.1 hu.2]
    exact strictMonoOn_timeScaleIntegral hΦ hy_nn (mem_Ici.mpr (by linarith)) (by linarith)
  by_cases hy0 : y = 0
  · refine ⟨timeScaleIntegral Φ (y + ε) - u, sub_pos.mpr hhi, fun v hv hdist ↦ ?_⟩
    have hv_lt : v < timeScaleIntegral Φ (y + ε) := by
      have := (Real.dist_eq v u ▸ hdist); linarith [(abs_lt.mp this).2]
    have hvy : timeScaleInv Φ v < y + ε := by
      have h1 := strictMonoOn_timeScaleInv hΦ hv
        ⟨timeScaleIntegral_nonneg hΦ (by linarith), timeScaleIntegral_lt_one hΦ (by linarith)⟩
        hv_lt
      rwa [timeScaleInv_timeScaleIntegral hΦ (by linarith)] at h1
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [timeScaleInv_nonneg Φ v, hy0], by linarith⟩
  · have hy_pos : 0 < y := lt_of_le_of_ne hy_nn (Ne.symm hy0)
    set ylo := max 0 (y - ε)
    have hylo_nn : 0 ≤ ylo := le_max_left 0 _
    have hylo_lt : ylo < y := max_lt hy_pos (by linarith)
    have hlo : timeScaleIntegral Φ ylo < u := by
      rw [← timeScaleIntegral_timeScaleInv hΦ hu.1 hu.2]
      exact strictMonoOn_timeScaleIntegral hΦ hylo_nn hy_nn hylo_lt
    set δ := min (timeScaleIntegral Φ (y + ε) - u) (u - timeScaleIntegral Φ ylo)
    refine ⟨δ, lt_min (sub_pos.mpr hhi) (sub_pos.mpr hlo), fun v hv hdist ↦ ?_⟩
    have hlt := abs_lt.mp (Real.dist_eq v u ▸ hdist)
    have hv_lt : v < timeScaleIntegral Φ (y + ε) := by
      linarith [hlt.2, min_le_left (timeScaleIntegral Φ (y + ε) - u) (u - timeScaleIntegral Φ ylo)]
    have hv_gt : timeScaleIntegral Φ ylo < v := by
      linarith [hlt.1, min_le_right (timeScaleIntegral Φ (y + ε) - u) (u - timeScaleIntegral Φ ylo)]
    have hvy_hi : timeScaleInv Φ v < y + ε := by
      have h1 := strictMonoOn_timeScaleInv hΦ hv
        ⟨timeScaleIntegral_nonneg hΦ (by linarith), timeScaleIntegral_lt_one hΦ (by linarith)⟩
        hv_lt
      rwa [timeScaleInv_timeScaleIntegral hΦ (by linarith)] at h1
    have hvy_lo : ylo < timeScaleInv Φ v := by
      have h1 := strictMonoOn_timeScaleInv hΦ
        ⟨timeScaleIntegral_nonneg hΦ hylo_nn, timeScaleIntegral_lt_one hΦ hylo_nn⟩ hv hv_gt
      rwa [timeScaleInv_timeScaleIntegral hΦ hylo_nn] at h1
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (0 : ℝ) (y - ε)], by linarith⟩

private lemma hasDerivAt_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (timeScaleInv Φ) (Φ (timeScaleInv Φ u))⁻¹ u := by
  have hy : 0 < timeScaleInv Φ u := timeScaleInv_pos hΦ hu0 hu1
  have hcont : ContinuousAt (timeScaleInv Φ) u :=
    (continuousOn_timeScaleInv hΦ).continuousAt (Ico_mem_nhds hu0 hu1)
  have hfg : ∀ᶠ v in 𝓝 u, timeScaleIntegral Φ (timeScaleInv Φ v) = v := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv
    exact timeScaleIntegral_timeScaleInv hΦ hv.1.le hv.2
  exact (hasDerivAt_timeScaleIntegral hΦ hy).of_local_left_inverse hcont (hΦ.pos hy).ne' hfg

/-- Exact scalar predefined-time solution for `x' = -(1 / T_c) * timeScalePsi Φ x`. -/
@[expose] def timeScaleSol (Φ : ℝ → ℝ) (T_c x₀ t₀ t : ℝ) : ℝ :=
  Real.sign x₀ * if t < t₀ + T_c * timeScaleIntegral Φ |x₀| then
    timeScaleInv Φ (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c)
  else 0

/-- Defining formula for `timeScaleSol`. -/
theorem timeScaleSol_def (Φ : ℝ → ℝ) (T_c x₀ t₀ t : ℝ) :
    timeScaleSol Φ T_c x₀ t₀ t =
      Real.sign x₀ * if t < t₀ + T_c * timeScaleIntegral Φ |x₀| then
        timeScaleInv Φ (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c)
      else 0 := rfl

/-- `timeScaleSol` vanishes at and beyond its settling time. -/
theorem timeScaleSol_eq_zero_of_ge {Φ : ℝ → ℝ} {T_c x₀ t₀ t : ℝ}
    (ht : t₀ + T_c * timeScaleIntegral Φ |x₀| ≤ t) :
    timeScaleSol Φ T_c x₀ t₀ t = 0 := by
  simp [timeScaleSol, not_lt.mpr ht]

/-- Initial value of `timeScaleSol` at `t₀`. -/
theorem timeScaleSol_init {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    (x₀ t₀ : ℝ) : timeScaleSol Φ T_c x₀ t₀ t₀ = x₀ := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · simp [timeScaleSol]
  · have hpos : 0 < timeScaleIntegral Φ |x₀| := timeScaleIntegral_pos hΦ (abs_pos.mpr hx₀)
    have hlt : t₀ < t₀ + T_c * timeScaleIntegral Φ |x₀| := by nlinarith
    rw [timeScaleSol, ite_eq_left hlt, sub_self, zero_div, sub_zero,
      timeScaleInv_timeScaleIntegral hΦ (abs_nonneg x₀)]
    rcases lt_or_gt_of_ne hx₀ with hneg | hpos'
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    · rw [Real.sign_of_pos hpos', abs_of_pos hpos', one_mul]

/-- Continuity of `timeScaleSol` on `[t₀, ∞)`. -/
theorem continuousOn_timeScaleSol {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    (x₀ t₀ : ℝ) : ContinuousOn (timeScaleSol Φ T_c x₀ t₀) (Ici t₀) := by
  let g : ℝ → ℝ := fun t ↦ max 0 (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c)
  have hg_cont : ContinuousOn g (Ici t₀) :=
    (continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.sub
      ((continuousOn_id.sub continuousOn_const).div_const T_c))
  have hg_mem : MapsTo g (Ici t₀) (Ico 0 1) := fun t ht ↦ by
    refine ⟨le_max_left 0 _, max_lt zero_lt_one ?_⟩
    have hdiv : 0 ≤ (t - t₀) / T_c := div_nonneg (sub_nonneg.mpr ht) hT.le
    linarith [timeScaleIntegral_lt_one hΦ (abs_nonneg x₀)]
  have hcomp : ContinuousOn (fun t ↦ Real.sign x₀ * timeScaleInv Φ (g t)) (Ici t₀) :=
    continuousOn_const.mul ((continuousOn_timeScaleInv hΦ).comp hg_cont hg_mem)
  refine hcomp.congr fun t _ ↦ ?_
  rw [timeScaleSol_def]
  by_cases hlt : t < t₀ + T_c * timeScaleIntegral Φ |x₀|
  · have hpos : 0 < timeScaleIntegral Φ |x₀| - (t - t₀) / T_c := by
      rw [sub_pos, div_lt_iff₀ hT]; linarith
    rw [ite_eq_left hlt]; dsimp only [g]; rw [max_eq_right hpos.le]
  · have hle : timeScaleIntegral Φ |x₀| - (t - t₀) / T_c ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hT]; linarith [not_lt.mp hlt]
    rw [ite_eq_right hlt]; dsimp only [g]; rw [max_eq_left hle, timeScaleInv_zero hΦ]

/-- `timeScaleSol` is nonzero on `[t₀, t₀ + T_c * timeScaleIntegral Φ |x₀|)`. -/
theorem timeScaleSol_ne_zero_of_lt {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c x₀ t₀ t : ℝ}
    (hT : 0 < T_c) (ht : t ∈ Ico t₀ (t₀ + T_c * timeScaleIntegral Φ |x₀|)) :
    timeScaleSol Φ T_c x₀ t₀ t ≠ 0 := by
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl; simp only [abs_zero, timeScaleIntegral_zero, mul_zero, add_zero] at ht
    linarith [ht.1, ht.2]
  have hsgn : Real.sign x₀ ≠ 0 := by
    rcases lt_or_gt_of_ne hx₀ with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have hu0 : 0 < timeScaleIntegral Φ |x₀| - (t - t₀) / T_c := by
    rw [sub_pos, div_lt_iff₀ hT]; linarith [ht.2]
  have hu1 : timeScaleIntegral Φ |x₀| - (t - t₀) / T_c < 1 := by
    have hdiv : 0 ≤ (t - t₀) / T_c := div_nonneg (sub_nonneg.mpr ht.1) hT.le
    linarith [timeScaleIntegral_lt_one hΦ (abs_nonneg x₀)]
  rw [timeScaleSol_def, ite_eq_left ht.2]
  exact mul_ne_zero hsgn (timeScaleInv_pos hΦ hu0 hu1).ne'

/-- Derivative of `timeScaleSol` on `(t₀, t₀ + T_c * timeScaleIntegral Φ |x₀|)`. -/
theorem hasDerivAt_timeScaleSol_of_lt {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c x₀ t₀ t : ℝ}
    (hT : 0 < T_c) (ht : t ∈ Ioo t₀ (t₀ + T_c * timeScaleIntegral Φ |x₀|)) :
    HasDerivAt (timeScaleSol Φ T_c x₀ t₀)
      (-(1 / T_c) * timeScalePsi Φ (timeScaleSol Φ T_c x₀ t₀ t)) t := by
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl; simp only [abs_zero, timeScaleIntegral_zero, mul_zero, add_zero] at ht
    linarith [ht.1, ht.2]
  set u : ℝ := timeScaleIntegral Φ |x₀| - (t - t₀) / T_c
  have hu0 : 0 < u := by dsimp only [u]; rw [sub_pos, div_lt_iff₀ hT]; linarith [ht.2]
  have hu1 : u < 1 := by
    dsimp only [u]
    have hdiv : 0 ≤ (t - t₀) / T_c := div_nonneg (sub_nonneg.mpr ht.1.le) hT.le
    linarith [timeScaleIntegral_lt_one hΦ (abs_nonneg x₀)]
  set y : ℝ := timeScaleInv Φ u
  have hy_pos : 0 < y := timeScaleInv_pos hΦ hu0 hu1
  have harg : HasDerivAt (fun τ ↦ timeScaleIntegral Φ |x₀| - (τ - t₀) / T_c) (-(1 / T_c)) t :=
    ((hasDerivAt_const t (timeScaleIntegral Φ |x₀|)).sub
      (((hasDerivAt_id t).sub_const t₀).div_const T_c)).congr_deriv (by ring)
  have hcomp := ((hasDerivAt_timeScaleInv hΦ hu0 hu1).comp t harg).const_mul (Real.sign x₀)
  have hval : timeScaleSol Φ T_c x₀ t₀ t = Real.sign x₀ * y := by
    rw [timeScaleSol_def, ite_eq_left ht.2]
  have hpsi : Real.sign x₀ * ((Φ y)⁻¹ * (-(1 / T_c))) =
      -(1 / T_c) * timeScalePsi Φ (timeScaleSol Φ T_c x₀ t₀ t) := by
    rw [hval, timeScalePsi]
    rcases lt_or_gt_of_ne hx₀ with hneg | hpos
    · simp only [Real.sign_of_neg hneg, neg_one_mul, Real.sign_of_neg (neg_neg_of_pos hy_pos),
        abs_neg, abs_of_pos hy_pos]; ring
    · simp only [Real.sign_of_pos hpos, one_mul, Real.sign_of_pos hy_pos, abs_of_pos hy_pos]; ring
  rw [hpsi] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht.2] with τ hτ
  simp only [Function.comp_apply, timeScaleSol_def, ite_eq_left (mem_Iio.mp hτ)]

/-- Piecewise-smooth scalar predefined-time decay lemma. -/
theorem predefinedTime_scalar_decay_of_piecewise {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c t₀ : ℝ} (hT : 0 < T_c) {S : Set ℝ} (hS_fin : ∀ b ≥ t₀, (S ∩ Icc t₀ b).Finite)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici t₀)) (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_deriv : ∀ t ∈ Ioi t₀ \ S, 0 < v t → ∃ v', HasDerivAt v v' t ∧
      v' ≤ -(1 / T_c) * timeScalePsi Φ (v t)) :
    AntitoneOn v (Ici t₀) ∧
      (∀ t ≥ t₀, timeScaleIntegral Φ (v t) ≤ max 0 (timeScaleIntegral Φ (v t₀) - (t - t₀) / T_c)) ∧
      (∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (v t₀), v t = 0) ∧
      (∀ t ≥ t₀ + T_c, v t = 0) := by
  have hanti : AntitoneOn v (Ici t₀) := fun a ha b _ hab ↦ by
    have htb : t₀ ≤ b := ha.trans hab
    have hcount : ((S ∩ Icc t₀ b) ∪ {t₀}).Countable :=
      (hS_fin b htb).countable.union (countable_singleton t₀)
    have hanti_ab : AntitoneOn v (Icc t₀ b) :=
      Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable (convex_Icc t₀ b)
        (hv_cont.mono Icc_subset_Ici_self) hcount fun t ht ↦ by
          have ht_gt : t₀ < t := lt_of_le_of_ne ht.1.1 (fun h ↦ ht.2 (Or.inr h.symm))
          have htS : t ∉ S := fun h ↦ ht.2 (Or.inl ⟨h, ht.1⟩)
          by_cases hv_pos : 0 < v t
          · obtain ⟨v', hv', hle⟩ := hv_deriv t ⟨ht_gt, htS⟩ hv_pos
            rw [(Real.hasDerivWithinAt_Iio_iff_dini.mp hv'.hasDerivWithinAt).2]
            exact EReal.coe_le_coe_iff.mpr <| hle.trans (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (one_div_nonneg.mpr hT.le)) (timeScalePsi_pos_of_pos hΦ hv_pos).le)
          · have hmin : IsLocalMin v t := by
              filter_upwards [Ici_mem_nhds ht_gt] with s hs
              rw [le_antisymm (not_lt.mp hv_pos) (hv_nonneg t ht.1.1)]; exact hv_nonneg s hs
            exact (Real.lowerLeftDini_le_upperLeftDini v t).trans hmin.upperLeftDini_nonpos
    exact hanti_ab ⟨ha, hab⟩ ⟨htb, le_rfl⟩ hab
  have hbound : ∀ t ≥ t₀,
      timeScaleIntegral Φ (v t) ≤ max 0 (timeScaleIntegral Φ (v t₀) - (t - t₀) / T_c) := by
    intro b htb
    rcases htb.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_div, sub_zero]; exact le_max_right 0 _
    by_cases hvb : 0 < v b
    · have hvs_pos : ∀ s ∈ Icc t₀ b, 0 < v s := fun s hs ↦
        hvb.trans_le (hanti hs.1 htb hs.2)
      let g : ℝ → ℝ := fun s ↦ timeScaleIntegral Φ (v s) + (s - t₀) / T_c
      have hg_cont : ContinuousOn g (Icc t₀ b) :=
        ((continuousOn_timeScaleIntegral hΦ).comp (hv_cont.mono Icc_subset_Ici_self)
          fun s hs ↦ (hvs_pos s hs).le).add
          ((continuousOn_id.sub continuousOn_const).div_const T_c)
      have hcount : ((S ∩ Icc t₀ b) ∪ {t₀}).Countable :=
        (hS_fin b htb).countable.union (countable_singleton t₀)
      have hgle : g b ≤ g t₀ :=
        Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc t₀ b) hg_cont hcount
          (fun s hs ↦ by
            have hs_gt : t₀ < s := lt_of_le_of_ne hs.1.1 (fun h ↦ hs.2 (Or.inr h.symm))
            have hsS : s ∉ S := fun h ↦ hs.2 (Or.inl ⟨h, hs.1⟩)
            have hpos := hvs_pos s hs.1
            obtain ⟨v', hv', hle⟩ := hv_deriv s ⟨hs_gt, hsS⟩ hpos
            have hgd : HasDerivAt g (Φ (v s) * v' + 1 / T_c) s :=
              ((hasDerivAt_timeScaleIntegral hΦ hpos).comp s hv').add
                (by simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const t₀).div_const T_c)
            rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hgd.hasDerivWithinAt).2]
            rw [timeScalePsi_of_pos hpos] at hle
            have hΦp : 0 < Φ (v s) := hΦ.pos hpos
            have hmul := mul_le_mul_of_nonneg_left hle hΦp.le
            have hsimp : Φ (v s) * (-(1 / T_c) * (Φ (v s))⁻¹) = -(1 / T_c) := by
              field_simp [hΦp.ne']
            exact EReal.coe_le_coe_iff.mpr (by linarith))
          ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      dsimp only [g] at hgle
      rw [sub_self, zero_div, add_zero] at hgle
      exact (show timeScaleIntegral Φ (v b) ≤ timeScaleIntegral Φ (v t₀) - (b - t₀) / T_c by
        linarith).trans (le_max_right 0 _)
    · rw [le_antisymm (not_lt.mp hvb) (hv_nonneg b htb), timeScaleIntegral_zero]
      exact le_max_left 0 _
  have hzero_star : ∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (v t₀), v t = 0 := fun t ht ↦ by
    have htg : t₀ ≤ t := le_trans (le_add_of_nonneg_right
      (mul_nonneg hT.le (timeScaleIntegral_nonneg hΦ (hv_nonneg t₀ le_rfl)))) ht
    have hle := hbound t htg
    have hnonpos : timeScaleIntegral Φ (v t₀) - (t - t₀) / T_c ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hT]; linarith
    rw [max_eq_left hnonpos] at hle
    by_contra hne
    exact (timeScaleIntegral_pos hΦ (lt_of_le_of_ne (hv_nonneg t htg) (Ne.symm hne))).not_ge hle
  exact ⟨hanti, hbound, hzero_star, fun t ht ↦
    hzero_star t (by nlinarith [timeScaleIntegral_lt_one hΦ (hv_nonneg t₀ le_rfl)])⟩

/-- Classical scalar predefined-time decay lemma. -/
theorem predefinedTime_scalar_decay {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c t₀ : ℝ} (hT : 0 < T_c) {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici t₀))
    (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_deriv : ∀ t > t₀, 0 < v t → ∃ v', HasDerivAt v v' t ∧
      v' ≤ -(1 / T_c) * timeScalePsi Φ (v t)) :
    AntitoneOn v (Ici t₀) ∧
      (∀ t ≥ t₀, timeScaleIntegral Φ (v t) ≤ max 0 (timeScaleIntegral Φ (v t₀) - (t - t₀) / T_c)) ∧
      (∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (v t₀), v t = 0) ∧
      (∀ t ≥ t₀ + T_c, v t = 0) :=
  predefinedTime_scalar_decay_of_piecewise (S := ∅) hΦ hT (fun _ _ ↦ by simp) hv_cont hv_nonneg
    fun t ht hvt ↦ hv_deriv t ht.1 hvt

/-- Settling time of a trajectory `x` starting at `t₀`. -/
@[expose] def settlingTime {E : Type*} [Zero E] (x : ℝ → E) (t₀ : ℝ) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ ∀ t ≥ t₀ + T, x t = 0}

/-- Single-trajectory Lyapunov settling-time bound. -/
theorem settlingTime_le_of_lyapunov {E : Type*} [TopologicalSpace E] [Zero E]
    {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {Tm t₀ : ℝ} (hTm : 0 < Tm) {V : E → ℝ}
    (hV_cont : Continuous V) (hV_zero : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t > t₀, x t ≠ 0 → ∃ v', HasDerivAt (V ∘ x) v' t ∧
      v' ≤ -(1 / Tm) * timeScalePsi Φ (V (x t))) :
    (∀ t ≥ t₀ + Tm * timeScaleIntegral Φ (V (x t₀)), x t = 0) ∧
      settlingTime x t₀ ≤ Tm * timeScaleIntegral Φ (V (x t₀)) ∧
      settlingTime x t₀ < Tm := by
  have hV_nn : ∀ z : E, 0 ≤ V z := fun z ↦
    (eq_or_ne z 0).elim (fun h ↦ by simp [h, hV_zero]) fun h ↦ (hV_pos z h).le
  have hdecay := predefinedTime_scalar_decay hΦ hTm (hV_cont.comp_continuousOn hx_cont)
    (fun t _ ↦ hV_nn (x t)) fun t ht hvt ↦
      hx_deriv t ht fun h0 ↦ by simp [Function.comp_apply, h0, hV_zero] at hvt
  have hzero : ∀ t ≥ t₀ + Tm * timeScaleIntegral Φ (V (x t₀)), x t = 0 := fun t ht ↦ by
    have hV0 := hdecay.2.2.1 t ht
    by_contra hne
    exact (hV_pos (x t) hne).ne' hV0
  have hT_nn : 0 ≤ Tm * timeScaleIntegral Φ (V (x t₀)) :=
    mul_nonneg hTm.le (timeScaleIntegral_nonneg hΦ (hV_nn (x t₀)))
  have hle : settlingTime x t₀ ≤ Tm * timeScaleIntegral Φ (V (x t₀)) :=
    csInf_le ⟨0, fun _ hT ↦ hT.1⟩ ⟨hT_nn, hzero⟩
  have hlt : Tm * timeScaleIntegral Φ (V (x t₀)) < Tm :=
    mul_lt_of_lt_one_right hTm (timeScaleIntegral_lt_one hΦ (hV_nn (x t₀)))
  exact ⟨hzero, hle, hle.trans_lt hlt⟩

/-- Global fixed-time stability of a solution family `sols` with uniform settling bound `Tm`. -/
@[expose] def IsFixedTimeStableWith {E : Type*} [NormedAddCommGroup E]
    (sols : E → ℝ → ℝ → E) (Tm : ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x₀ t₀, ‖x₀‖ < δ → ∀ t ≥ t₀, ‖sols x₀ t₀ t‖ < ε) ∧
    (∀ x₀ t₀, ∀ t ≥ t₀ + Tm, sols x₀ t₀ t = 0) ∧
    (∀ x₀ t₀, settlingTime (sols x₀ t₀) t₀ < Tm)

/-- Global predefined-time Lyapunov stability theorem. -/
theorem isFixedTimeStableWith_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {Tm : ℝ} (hTm : 0 < Tm) {V : E → ℝ} (hV_cont : Continuous V) (hV_zero : V 0 = 0)
    (hV_pos : ∀ x ≠ 0, 0 < V x) (hV_rad : ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x)
    {sols : E → ℝ → ℝ → E} (hsols_init : ∀ x₀ t₀, sols x₀ t₀ t₀ = x₀)
    (hsols_cont : ∀ x₀ t₀, ContinuousOn (sols x₀ t₀) (Ici t₀))
    (hsols_deriv : ∀ x₀ t₀, ∀ t > t₀, sols x₀ t₀ t ≠ 0 → ∃ v', HasDerivAt (V ∘ sols x₀ t₀) v' t ∧
      v' ≤ -(1 / Tm) * timeScalePsi Φ (V (sols x₀ t₀ t))) :
    IsFixedTimeStableWith sols Tm := by
  have hV_nn : ∀ z : E, 0 ≤ V z := fun z ↦
    (eq_or_ne z 0).elim (fun h ↦ by simp [h, hV_zero]) fun h ↦ (hV_pos z h).le
  have hdecay : ∀ x₀ t₀, AntitoneOn (V ∘ sols x₀ t₀) (Ici t₀) ∧
      (∀ t ≥ t₀ + Tm, sols x₀ t₀ t = 0) ∧ settlingTime (sols x₀ t₀) t₀ < Tm := fun x₀ t₀ ↦ by
    have hd := predefinedTime_scalar_decay hΦ hTm
      (hV_cont.comp_continuousOn (hsols_cont x₀ t₀)) (fun t _ ↦ hV_nn _)
      fun t ht hvt ↦ hsols_deriv x₀ t₀ t ht fun h0 ↦ by
        simp [Function.comp_apply, h0, hV_zero] at hvt
    have hs := settlingTime_le_of_lyapunov hΦ hTm hV_cont hV_zero hV_pos
      (hsols_cont x₀ t₀) (hsols_deriv x₀ t₀)
    exact ⟨hd.1, fun t ht ↦ hs.1 t
      (by nlinarith [timeScaleIntegral_lt_one hΦ (hV_nn (sols x₀ t₀ t₀))]), hs.2.2⟩
  refine ⟨fun ε hε ↦ ?_, fun x₀ t₀ ↦ (hdecay x₀ t₀).2.1, fun x₀ t₀ ↦ (hdecay x₀ t₀).2.2⟩
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, zero_lt_one, fun x₀ t₀ _ t _ ↦ by
      simpa [Subsingleton.elim (sols x₀ t₀ t) 0] using hε⟩
  · obtain ⟨zε, hzε⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := ε)).mpr hε.le
    obtain ⟨R, hR⟩ := hV_rad (V zε)
    have hK_ne : (Metric.closedBall (0 : E) (max ε R) \ Metric.ball (0 : E) ε).Nonempty :=
      ⟨zε, by simp [mem_sphere_zero_iff_norm.mp hzε]⟩
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      ((isCompact_closedBall (0 : E) (max ε R)).diff Metric.isOpen_ball).exists_isMinOn
        hK_ne hV_cont.continuousOn
    have hz₀_ne : z₀ ≠ 0 := by
      rintro rfl; exact hz₀_mem.2 (Metric.mem_ball_self hε)
    have hm_pos : 0 < V z₀ := hV_pos z₀ hz₀_ne
    have hV_ge : ∀ x : E, ε ≤ ‖x‖ → V z₀ ≤ V x := fun x hx ↦ by
      by_cases hxR : R ≤ ‖x‖
      · exact (hz₀_min ⟨by simp [mem_sphere_zero_iff_norm.mp hzε],
          by simp [mem_sphere_zero_iff_norm.mp hzε]⟩).trans (hR x hxR)
      · exact hz₀_min ⟨mem_closedBall_zero_iff.mpr (le_max_of_le_right (not_le.mp hxR).le),
          by simpa [mem_ball_zero_iff] using hx⟩
    have hcont0 : ContinuousAt V 0 := hV_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ, hδV⟩ := hcont0 (V z₀) hm_pos
    refine ⟨δ, hδ, fun x₀ t₀ hx₀ t ht ↦ ?_⟩
    have hVx0 : V x₀ < V z₀ := by
      have h := hδV (by simpa [dist_zero_right] using hx₀)
      rw [hV_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn x₀)] at h
      exact h
    have hVxt : V (sols x₀ t₀ t) ≤ V x₀ := by
      have := (hdecay x₀ t₀).1 (le_rfl : t₀ ∈ Ici t₀) ht ht
      simpa only [Function.comp_apply, hsols_init x₀ t₀] using this
    by_contra hge
    linarith [hV_ge (sols x₀ t₀ t) (not_lt.mp hge)]

end ODE

namespace Papers.arxiv_2412_16163

/-! ### 1. Finite-Sum Power Inequalities (Lemma 1) -/

private lemma sum_rpow_le_max_card {ι : Type*} (s : Finset ι) {z : ι → ℝ} (hz : ∀ i ∈ s, 0 ≤ z i)
    {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, z i) ^ p ≤ max ((s.card : ℝ) ^ (p - 1)) 1 * ∑ i ∈ s, z i ^ p := by
  have h := PaperLib.Real.sum_abs_rpow_le s z hp
  have h1 : ∑ i ∈ s, |z i| = ∑ i ∈ s, z i :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (hz i hi)
  have h2 : ∑ i ∈ s, |z i| ^ p = ∑ i ∈ s, z i ^ p :=
    Finset.sum_congr rfl fun i hi ↦ by rw [abs_of_nonneg (hz i hi)]
  rwa [h1, h2] at h

/-- Lemma 1 (first part): `(\sum z_i)^p \le \sum z_i^p` for `0 < p ≤ 1`. -/
theorem sum_rpow_ge_rpow_sum {ι : Type*} (s : Finset ι) {z : ι → ℝ} (hz : ∀ i ∈ s, 0 ≤ z i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ s, z i) ^ p ≤ ∑ i ∈ s, z i ^ p := by
  have h := sum_rpow_le_max_card s hz hp0
  have hmax : max ((s.card : ℝ) ^ (p - 1)) 1 = 1 := max_eq_right <|
    s.eq_empty_or_nonempty.elim (fun hs ↦ hs ▸ hp1.eq_or_lt.elim (fun h1 ↦ by norm_num [h1])
      fun hlt ↦ by simp [Real.zero_rpow (sub_ne_zero.mpr hlt.ne)]) fun hs ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hs.card_pos) (sub_nonpos.mpr hp1)
  rwa [hmax, one_mul] at h

/-- Lemma 1 (second part): `|s|^{1-p} (\sum z_i)^p \le \sum z_i^p` (`1 < p`). -/
theorem sum_rpow_ge_card_rpow_mul_rpow_sum {ι : Type*} (s : Finset ι) {z : ι → ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i) {p : ℝ} (hp1 : 1 < p) :
    (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, z i) ^ p ≤ ∑ i ∈ s, z i ^ p :=
  s.eq_empty_or_nonempty.elim (fun hs ↦ by simp [hs, Real.zero_rpow (sub_ne_zero.mpr hp1.ne)])
    fun hs ↦ by
      have h := sum_rpow_le_max_card s hz (zero_lt_one.trans hp1)
      have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      rw [max_eq_left (Real.one_le_rpow (by exact_mod_cast hs.card_pos) (sub_nonneg.mpr hp1.le))]
        at h
      have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc.le (1 - p))
      rwa [← mul_assoc, ← Real.rpow_add hc, show (1 - p) + (p - 1) = 0 by ring,
        Real.rpow_zero, one_mul] at hm

/-! ### 2. Gamma-Exponential & Unilateral Exponential-Power Stability (Lemmas 2 & 3) -/

/-- Normalized time-scale kernel associated with Lemma 2. -/
def gammaExpTimeScale (α p β q z : ℝ) : ℝ :=
  (p / (α ^ ((β * q - 1) / p) * Real.Gamma ((1 - β * q) / p))) *
    Real.exp (-α * z ^ p) * z ^ (-(β * q))

/-- Defining formula for `gammaExpTimeScale`. -/
theorem gammaExpTimeScale_def (α p β q z : ℝ) : gammaExpTimeScale α p β q z =
    (p / (α ^ ((β * q - 1) / p) * Real.Gamma ((1 - β * q) / p))) *
      Real.exp (-α * z ^ p) * z ^ (-(β * q)) := by rfl

private lemma gammaExpTimeScale_eq_subst {α p β q z : ℝ} (hα : 0 < α) (hp : 0 < p) (hz : 0 < z) :
    gammaExpTimeScale α p β q z = (α / Real.Gamma ((1 - β * q) / p)) *
      ((p * z ^ (p - 1)) * (Real.exp (-(α * z ^ p)) * (α * z ^ p) ^ ((1 - β * q) / p - 1))) := by
  set s : ℝ := (1 - β * q) / p
  have hzpow : z ^ (p - 1) * z ^ (p * (s - 1)) = z ^ (-(β * q)) := by
    rw [← Real.rpow_add hz]; congr 1; dsimp only [s]; field_simp [hp.ne']; ring
  have hαpow : α * α ^ (s - 1) = (α ^ ((β * q - 1) / p))⁻¹ := by
    nth_rw 1 [← Real.rpow_one α]
    rw [← Real.rpow_add hα, ← Real.rpow_neg hα.le]; congr 1; dsimp only [s]; ring
  rw [gammaExpTimeScale_def, Real.mul_rpow hα.le (Real.rpow_nonneg hz.le p), ← Real.rpow_mul hz.le,
    show -α * z ^ p = -(α * z ^ p) by ring, show p / (α ^ ((β * q - 1) / p) * Real.Gamma s) =
      p * (α ^ ((β * q - 1) / p))⁻¹ / Real.Gamma s by ring, ← hαpow, ← hzpow]; ring

/-- `gammaExpTimeScale α p β q` is a time-scale function (`0 < α`, `0 < p`, `β * q < 1`). -/
theorem isTimeScaleFunc_gammaExp {α p β q : ℝ} (hα : 0 < α) (hp : 0 < p) (hbq : β * q < 1) :
    ODE.IsTimeScaleFunc (gammaExpTimeScale α p β q) := by
  set s : ℝ := (1 - β * q) / p; have hs : 0 < s := div_pos (sub_pos.mpr hbq) hp
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ (s - 1)
  have hrpow : IntegrableOn (fun z ↦ (p * z ^ (p - 1)) * g (α * z ^ p)) (Ioi 0) := by
    simpa only [abs_of_pos hp, smul_eq_mul] using (integrableOn_Ioi_comp_rpow_iff
      (fun y ↦ g (α * y)) hp.ne').mpr ((integrableOn_Ioi_comp_mul_left_iff g 0 hα).mpr
        (by simpa only [mul_zero] using Real.GammaIntegral_convergent hs))
  have heq : EqOn (gammaExpTimeScale α p β q)
      (fun z ↦ (α / Real.Gamma s) * ((p * z ^ (p - 1)) * g (α * z ^ p))) (Ioi 0) :=
    fun _ hz ↦ gammaExpTimeScale_eq_subst hα hp hz
  rw [ODE.isTimeScaleFunc_iff]
  refine ⟨(continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hz ↦ Or.inl (ne_of_gt hz))))).mul
      (continuousOn_id.rpow_const fun _ hz ↦ Or.inl (ne_of_gt hz)), fun z hz ↦ by
      rw [gammaExpTimeScale_def]; exact mul_pos (mul_pos (div_pos hp
        (mul_pos (Real.rpow_pos_of_pos hα _) hG)) (Real.exp_pos _)) (Real.rpow_pos_of_pos hz _),
    IntegrableOn.congr_fun (hrpow.const_mul (α / Real.Gamma s))
      (fun _ hz ↦ (heq hz).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    show ∫ z in Ioi (0 : ℝ), (p * z ^ (p - 1)) * g (α * z ^ p) = ∫ y in Ioi (0 : ℝ), g (α * y) by
      simpa only [smul_eq_mul] using integral_comp_rpow_Ioi_of_pos (g := fun y ↦ g (α * y)) hp,
    show ∫ y in Ioi (0 : ℝ), g (α * y) = α⁻¹ * ∫ u in Ioi (0 : ℝ), g u by
      simpa only [mul_zero, smul_eq_mul] using integral_comp_mul_left_Ioi g 0 hα,
    ← Real.Gamma_eq_integral hs]; field_simp [hα.ne', hG.ne']

section PredefinedTimeLyapunov
local notation "cGamma" α:arg p:arg β:arg q:arg Tm:arg =>
  (α ^ ((β * q - 1) / p) * Real.Gamma ((1 - β * q) / p)) / (p * Tm)

private lemma neg_inv_tm_mul_timeScalePsi_gammaExp {α p β q Tm z : ℝ} (hz : 0 < z) :
    -(1 / Tm) * ODE.timeScalePsi (gammaExpTimeScale α p β q) z =
      -cGamma α p β q Tm * Real.exp (α * z ^ p) * z ^ (β * q) := by
  rw [ODE.timeScalePsi_of_pos hz, gammaExpTimeScale_def, mul_inv_rev, mul_inv_rev, inv_div,
    show -α * z ^ p = -(α * z ^ p) by ring, Real.exp_neg, inv_inv, Real.rpow_neg hz.le, inv_inv]
  ring

/-- Scalar predefined-time decay under Lemma 2. -/
theorem eq_zero_of_gammaExp_deriv_le {α p β q Tm t₀ : ℝ} {v : ℝ → ℝ} (hTm : 0 < Tm) (hα : 0 < α)
    (hp : 0 < p) (hbq : β * q < 1) (hv_cont : ContinuousOn v (Ici t₀))
    (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t) (hv_deriv : ∀ t > t₀, 0 < v t → ∃ v', HasDerivAt v v' t ∧
      v' ≤ -cGamma α p β q Tm * Real.exp (α * (v t) ^ p) * (v t) ^ (β * q)) :
    AntitoneOn v (Ici t₀) ∧ ∀ t ≥ t₀ + Tm, v t = 0 :=
  let h := ODE.predefinedTime_scalar_decay (isTimeScaleFunc_gammaExp hα hp hbq) hTm hv_cont
    hv_nonneg fun t ht hv ↦ let ⟨v', hvd, hvle⟩ := hv_deriv t ht hv
      ⟨v', hvd, by rwa [neg_inv_tm_mul_timeScalePsi_gammaExp hv]⟩
  ⟨h.1, h.2.2.2⟩

/-- Single-trajectory Lyapunov settling bound (Lemma 2). -/
theorem settlingTime_le_of_gammaExp_lyapunov {E : Type*} [TopologicalSpace E] [Zero E]
    {α p β q Tm t₀ : ℝ} (hTm : 0 < Tm) (hα : 0 < α) (hp : 0 < p) (hbq : β * q < 1) {V : E → ℝ}
    (hV_cont : Continuous V) (hV_zero : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hx_deriv : ∀ t > t₀, x t ≠ 0 → ∃ v',
      HasDerivAt (V ∘ x) v' t ∧
        v' ≤ -cGamma α p β q Tm * Real.exp (α * (V (x t)) ^ p) * (V (x t)) ^ (β * q)) :
    (∀ t ≥ t₀ + Tm, x t = 0) ∧ ODE.settlingTime x t₀ < Tm := by
  have hΦ := isTimeScaleFunc_gammaExp hα hp hbq
  have hres := ODE.settlingTime_le_of_lyapunov hΦ hTm hV_cont hV_zero hV_pos hx_cont
    fun t ht hne ↦ let ⟨v', hvd, hvle⟩ := hx_deriv t ht hne
      ⟨v', hvd, by rwa [neg_inv_tm_mul_timeScalePsi_gammaExp (hV_pos (x t) hne)]⟩
  have hV0 : 0 ≤ V (x t₀) :=
    (eq_or_ne (x t₀) 0).elim (fun h ↦ by simp [h, hV_zero]) fun h ↦ (hV_pos _ h).le
  exact ⟨fun t ht ↦ hres.1 t (by nlinarith [ODE.timeScaleIntegral_lt_one hΦ hV0]), hres.2.2⟩

/-- Global predefined-time Lyapunov stability with UBST `Tm` (Lemma 2).
-/
theorem isFixedTimeStableWith_of_gammaExp_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α p β q Tm : ℝ} (hTm : 0 < Tm) (hα : 0 < α)
    (hp : 0 < p) (hbq : β * q < 1) {V : E → ℝ} (hV_cont : Continuous V) (hV_zero : V 0 = 0)
    (hV_pos : ∀ x ≠ 0, 0 < V x) (hV_rad : ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x)
    {sols : E → ℝ → ℝ → E} (hsols_init : ∀ x₀ t₀, sols x₀ t₀ t₀ = x₀)
    (hsols_cont : ∀ x₀ t₀, ContinuousOn (sols x₀ t₀) (Ici t₀))
    (hsols_deriv : ∀ x₀ t₀, ∀ t > t₀, sols x₀ t₀ t ≠ 0 → ∃ v', HasDerivAt (V ∘ sols x₀ t₀) v' t ∧
      v' ≤ -cGamma α p β q Tm * Real.exp (α * (V (sols x₀ t₀ t)) ^ p) *
        (V (sols x₀ t₀ t)) ^ (β * q)) : ODE.IsFixedTimeStableWith sols Tm :=
  ODE.isFixedTimeStableWith_of_lyapunov (isTimeScaleFunc_gammaExp hα hp hbq) hTm hV_cont hV_zero
    hV_pos hV_rad hsols_init hsols_cont fun x₀ t₀ t ht hne ↦
      let ⟨v', hvd, hvle⟩ := hsols_deriv x₀ t₀ t ht hne
      ⟨v', hvd, by rwa [neg_inv_tm_mul_timeScalePsi_gammaExp (hV_pos _ hne)]⟩

private lemma gammaExp_coeff_expPow {α p Tm : ℝ} (hp : 0 < p) :
    cGamma α p 1 (1 - p) Tm = 1 / (α * p * Tm) := by
  rw [show (1 * (1 - p) - 1) / p = -1 by field_simp [hp.ne']; ring,
    show (1 - 1 * (1 - p)) / p = 1 by field_simp [hp.ne']; ring,
    Real.rpow_neg_one, Real.Gamma_one, mul_one]; ring

/-- Scalar predefined-time decay under Lemma 3, derived from Lemma 2. -/
theorem eq_zero_of_expPow_deriv_le {α p Tm t₀ : ℝ} {v : ℝ → ℝ} (hTm : 0 < Tm) (hα : 0 < α)
    (hp : 0 < p) (hv_cont : ContinuousOn v (Ici t₀)) (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_deriv : ∀ t > t₀, 0 < v t → ∃ v', HasDerivAt v v' t ∧
      v' ≤ -(1 / (α * p * Tm)) * Real.exp (α * (v t) ^ p) * (v t) ^ (1 - p)) :
    AntitoneOn v (Ici t₀) ∧ ∀ t ≥ t₀ + Tm, v t = 0 :=
  eq_zero_of_gammaExp_deriv_le (β := 1) (q := 1 - p) hTm hα hp (by linarith) hv_cont hv_nonneg
    fun t ht hv ↦ by rw [gammaExp_coeff_expPow hp, one_mul]; exact hv_deriv t ht hv

/-- Single-trajectory Lyapunov settling bound (Lemma 3). -/
theorem settlingTime_le_of_expPow_lyapunov {E : Type*} [TopologicalSpace E] [Zero E]
    {α p Tm t₀ : ℝ} (hTm : 0 < Tm) (hα : 0 < α) (hp : 0 < p) {V : E → ℝ} (hV_cont : Continuous V)
    (hV_zero : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) {x : ℝ → E} (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ t > t₀, x t ≠ 0 → ∃ v', HasDerivAt (V ∘ x) v' t ∧
      v' ≤ -(1 / (α * p * Tm)) * Real.exp (α * (V (x t)) ^ p) * (V (x t)) ^ (1 - p)) :
    (∀ t ≥ t₀ + Tm, x t = 0) ∧ ODE.settlingTime x t₀ < Tm :=
  settlingTime_le_of_gammaExp_lyapunov (β := 1) (q := 1 - p) hTm hα hp (by linarith) hV_cont hV_zero
    hV_pos hx_cont fun t ht hne ↦ by rw [gammaExp_coeff_expPow hp, one_mul]; exact hx_deriv t ht hne

/-- Global predefined-time Lyapunov stability with UBST `Tm` (Lemma 3). -/
theorem isFixedTimeStableWith_of_expPow_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α p Tm : ℝ} (hTm : 0 < Tm) (hα : 0 < α) (hp : 0 < p)
    {V : E → ℝ} (hV_cont : Continuous V) (hV_zero : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hV_rad : ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x)
    {sols : E → ℝ → ℝ → E} (hsols_init : ∀ x₀ t₀, sols x₀ t₀ t₀ = x₀)
    (hsols_cont : ∀ x₀ t₀, ContinuousOn (sols x₀ t₀) (Ici t₀))
    (hsols_deriv : ∀ x₀ t₀, ∀ t > t₀, sols x₀ t₀ t ≠ 0 → ∃ v', HasDerivAt (V ∘ sols x₀ t₀) v' t ∧
      v' ≤ -(1 / (α * p * Tm)) * Real.exp (α * (V (sols x₀ t₀ t)) ^ p) *
        (V (sols x₀ t₀ t)) ^ (1 - p)) : ODE.IsFixedTimeStableWith sols Tm :=
  isFixedTimeStableWith_of_gammaExp_lyapunov (β := 1) (q := 1 - p) hTm hα hp (by linarith)
    hV_cont hV_zero hV_pos hV_rad hsols_init hsols_cont fun x₀ t₀ t ht hne ↦ by
      rw [gammaExp_coeff_expPow hp, one_mul]; exact hsols_deriv x₀ t₀ t ht hne
end PredefinedTimeLyapunov

/-! ### 3. Absolutely Continuous Extension of Predefined-Time Scalar Decay -/

private lemma ae_diff_restrict_Ioc {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    ∀ᵐ t ∂(volume.restrict (Ioc a b)), DifferentiableAt ℝ v t := by
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [hv.ae_differentiableAt] with t ht hmem
  exact ht (uIcc_of_le hab ▸ Ioc_subset_Icc_self hmem)

private lemma sub_le_of_ac_ae_deriv_le {v : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hle : ∀ᵐ t ∂(volume.restrict (Ioc a b)), deriv v t ≤ c) : v b - v a ≤ c * (b - a) := by
  have hint : ∫ t in a..b, deriv v t ≤ ∫ _t in a..b, c := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_mono_ae hv.intervalIntegrable_deriv.1 (integrableOn_const (by simp)) hle
  rw [hv.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hint; linarith

/-- Absolutely continuous extension of `ODE.predefinedTime_scalar_decay` for Filippov trajectories.
-/
theorem predefinedTime_scalar_decay_of_ac {Φ : ℝ → ℝ} (hΦ : ODE.IsTimeScaleFunc Φ) {T_c t₀ : ℝ}
    (hT : 0 < T_c) {v : ℝ → ℝ} (hv_ac : ∀ T > t₀, AbsolutelyContinuousOnInterval v t₀ T)
    (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t) (hv_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Ioc t₀ T)),
      0 < v t → deriv v t ≤ -(1 / T_c) * ODE.timeScalePsi Φ (v t)) :
    AntitoneOn v (Ici t₀) ∧ (∀ t ≥ t₀ + T_c * ODE.timeScaleIntegral Φ (v t₀), v t = 0) ∧
      (∀ t ≥ t₀ + T_c, v t = 0) := by
  have hanti : AntitoneOn v (Ici t₀) := fun a ha b _ hab ↦ hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
    fun hlt ↦ by
      have htb : t₀ < b := ha.trans_lt hlt
      have hv_ab := (hv_ac b htb).mono
        (by rw [uIcc_of_le hlt.le, uIcc_of_le htb.le]; exact Icc_subset_Icc_left ha)
      have hsub := sub_le_of_ac_ae_deriv_le (c := 0) hlt.le hv_ab <| by
        filter_upwards [ae_diff_restrict_Ioc hlt.le hv_ab,
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ha) (hv_deriv b htb),
          ae_restrict_mem measurableSet_Ioc] with t hdiff hineq hmem
        by_cases hpos : 0 < v t
        · exact (hineq hpos).trans (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (one_div_nonneg.mpr hT.le)) (ODE.timeScalePsi_pos_of_pos hΦ hpos).le)
        · have hgt : t₀ < t := ha.trans_lt hmem.1
          have hmin : IsLocalMin v t := by
            filter_upwards [Ici_mem_nhds hgt] with s hs
            rw [le_antisymm (not_lt.mp hpos) (hv_nonneg t hgt.le)]; exact hv_nonneg s hs
          rw [hmin.hasDerivAt_eq_zero hdiff.hasDerivAt]
      linarith
  have hdrop : ∀ ⦃b : ℝ⦄, t₀ ≤ b → 0 < v b →
      ODE.timeScaleIntegral Φ (v b) ≤ ODE.timeScaleIntegral Φ (v t₀) - (b - t₀) / T_c :=
    fun b htb hvb ↦ htb.eq_or_lt.elim (fun h ↦ by simp [← h]) fun hlt ↦ by
      have hvs : ∀ t ∈ Icc t₀ b, v b ≤ v t ∧ v t ≤ v t₀ := fun t ht ↦
        ⟨hanti ht.1 htb ht.2, hanti le_rfl ht.1 ht.1⟩
      have hsub_pos : Icc (v b) (v t₀) ⊆ Ioi 0 := fun _ hy ↦ hvb.trans_le hy.1
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ.continuousOn.mono hsub_pos)
      have hlip : LipschitzOnWith (max M 0).toNNReal (ODE.timeScaleIntegral Φ) (Icc (v b) (v t₀)) :=
        (convex_Icc (v b) (v t₀)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun y hy ↦ (ODE.hasDerivAt_timeScaleIntegral hΦ (hsub_pos hy)).hasDerivWithinAt)
          fun y hy ↦ by
            change (‖Φ y‖ : ℝ) ≤ ((max M 0).toNNReal : ℝ)
            rw [Real.coe_toNNReal _ (le_max_right M 0)]; exact (hM y hy).trans (le_max_left M 0)
      have hcomp_ac := hlip.comp_absolutelyContinuousOnInterval
        (fun t ht ↦ hvs t (uIcc_of_le hlt.le ▸ ht)) (hv_ac b hlt)
      have hsub := sub_le_of_ac_ae_deriv_le (c := -(1 / T_c)) hlt.le hcomp_ac <| by
        filter_upwards [ae_diff_restrict_Ioc hlt.le (hv_ac b hlt), hv_deriv b hlt,
          ae_restrict_mem measurableSet_Ioc] with t hdiff hineq hmem
        have ht_pos : 0 < v t := hvb.trans_le (hvs t (Ioc_subset_Icc_self hmem)).1
        rw [((ODE.hasDerivAt_timeScaleIntegral hΦ ht_pos).comp t hdiff.hasDerivAt).deriv]
        have hle := hineq ht_pos; rw [ODE.timeScalePsi_of_pos ht_pos] at hle
        have hΦp : 0 < Φ (v t) := hΦ.pos ht_pos
        have hmul := mul_le_mul_of_nonneg_left hle hΦp.le
        rwa [show Φ (v t) * (-(1 / T_c) * (Φ (v t))⁻¹) = -(1 / T_c) by field_simp [hΦp.ne']] at hmul
      simp only [Function.comp_apply] at hsub
      linarith [show -(1 / T_c) * (b - t₀) = -((b - t₀) / T_c) by ring]
  have hzero_star : ∀ t ≥ t₀ + T_c * ODE.timeScaleIntegral Φ (v t₀), v t = 0 := by
    let Tstar : ℝ := t₀ + T_c * ODE.timeScaleIntegral Φ (v t₀)
    have hTge : t₀ ≤ Tstar := le_add_of_nonneg_right
      (mul_nonneg hT.le (ODE.timeScaleIntegral_nonneg hΦ (hv_nonneg t₀ le_rfl)))
    have hT0 : v Tstar = 0 := by
      by_contra hne
      have hpos : 0 < v Tstar := lt_of_le_of_ne (hv_nonneg Tstar hTge) (Ne.symm hne)
      have hle := hdrop hTge hpos
      rw [show (Tstar - t₀) / T_c = ODE.timeScaleIntegral Φ (v t₀) by
        dsimp only [Tstar]; field_simp [hT.ne']; ring, sub_self] at hle
      exact (ODE.timeScaleIntegral_pos hΦ hpos).not_ge hle
    exact fun t ht ↦ le_antisymm (hT0 ▸ hanti hTge (hTge.trans ht) ht) (hv_nonneg t (hTge.trans ht))
  exact ⟨hanti, hzero_star, fun t ht ↦
    hzero_star t (by nlinarith [ODE.timeScaleIntegral_lt_one hΦ (hv_nonneg t₀ le_rfl)])⟩

/-! ### 4. Power-Series Lower Bound and Sharp `\kappa(E, p)` Time-Scale Kernel -/

private lemma real_exp_hasSum (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma real_exp_sub_one_eq_tsum (x : ℝ) :
    Real.exp x - 1 = ∑' k : ℕ, x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have h := (real_exp_hasSum x).tsum_eq
  rw [(real_exp_hasSum x).summable.tsum_eq_zero_add] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h; linarith

/-- Sharp power-series lower bound repairing the non-convexity of `u ↦ \exp(u^p) u^{1-p}`. -/
theorem sum_exp_rpow_mul_rpow_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {u : ι → ℝ} (hu : ∀ e ∈ s, 0 ≤ u e) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ e ∈ s, u e) ^ (1 - p) *
      (1 + (s.card : ℝ) ^ p * (Real.exp (((∑ e ∈ s, u e) / (s.card : ℝ)) ^ p) - 1)) ≤
      ∑ e ∈ s, Real.exp (u e ^ p) * u e ^ (1 - p) := by
  set S : ℝ := ∑ e ∈ s, u e
  set E : ℝ := (s.card : ℝ)
  have hE : 0 < E := Nat.cast_pos.mpr hs.card_pos
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hu
  rcases hS_nn.eq_or_lt with hS0 | hS
  · rw [← hS0, Real.zero_rpow (sub_pos.mpr hp1).ne', zero_mul]
    exact Finset.sum_nonneg fun e he ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hu e he) _)
  · let lam : ι → ℝ := fun e ↦ u e / S
    have hlam_nn : ∀ e ∈ s, 0 ≤ lam e := fun e he ↦ div_nonneg (hu e he) hS.le
    have hlam_sum : ∑ e ∈ s, lam e = 1 := by
      simp only [lam, ← Finset.sum_div]; exact div_self hS.ne'
    set w : ℝ := S ^ p; set x : ℝ := w * E ^ (-p)
    have hfactor : ∑ e ∈ s, Real.exp (u e ^ p) * u e ^ (1 - p) =
        S ^ (1 - p) * ∑ e ∈ s, Real.exp (w * lam e ^ p) * lam e ^ (1 - p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [show u e = S * lam e from (mul_div_cancel₀ (u e) hS.ne').symm,
        Real.mul_rpow hS.le (hlam_nn e he), Real.mul_rpow hS.le (hlam_nn e he)]; ring
    rw [hfactor]; refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hS.le _)
    rw [show (S / E) ^ p = x by
        rw [Real.div_rpow hS.le hE.le, div_eq_mul_inv, ← Real.rpow_neg hE.le],
      real_exp_sub_one_eq_tsum x, ← tsum_mul_left]
    have hpow : ∀ e ∈ s, ∀ k : ℕ,
        ((w * lam e ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ)) * lam e ^ (1 - p) =
          (w ^ (k + 1) / ((k + 1).factorial : ℝ)) * lam e ^ (1 + (k : ℝ) * p) := fun e he k ↦ by
      rw [mul_pow, mul_div_right_comm, mul_assoc]; congr 1
      rcases (hlam_nn e he).eq_or_lt with h0 | hl
      · rw [← h0, Real.zero_rpow hp0.ne', zero_pow (Nat.succ_ne_zero k), zero_mul,
          Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_natCast (lam e ^ p) (k + 1), ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
        congr 1; push_cast; ring
    have hsumm : ∀ e ∈ s, Summable (fun k : ℕ ↦
        (w ^ (k + 1) / ((k + 1).factorial : ℝ)) * lam e ^ (1 + (k : ℝ) * p)) := fun e he ↦
      (((real_exp_hasSum (w * lam e ^ p)).summable.comp_injective Nat.succ_injective).mul_right
        (lam e ^ (1 - p))).congr (hpow e he)
    have hterm_eq : ∀ e ∈ s, Real.exp (w * lam e ^ p) * lam e ^ (1 - p) = lam e ^ (1 - p) +
        ∑' k : ℕ, (w ^ (k + 1) / ((k + 1).factorial : ℝ)) * lam e ^ (1 + (k : ℝ) * p) :=
      fun e he ↦ by
        rw [show Real.exp (w * lam e ^ p) = 1 + ∑' k : ℕ,
              (w * lam e ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ) by
            linarith [real_exp_sub_one_eq_tsum (w * lam e ^ p)],
          add_mul, one_mul, ← tsum_mul_right]
        congr 1; exact tsum_congr (hpow e he)
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Summable.tsum_finsetSum hsumm]
    refine add_le_add (by
      have h0 := sum_rpow_ge_rpow_sum s hlam_nn (sub_pos.mpr hp1) (by linarith)
      rwa [hlam_sum, Real.one_rpow] at h0) <|
      Summable.tsum_le_tsum (fun k ↦ ?_)
        (((real_exp_hasSum x).summable.comp_injective Nat.succ_injective).mul_left (E ^ p))
        (summable_sum hsumm)
    rw [← Finset.mul_sum, show E ^ p * (x ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        (w ^ (k + 1) / ((k + 1).factorial : ℝ)) * E ^ (-((k : ℝ) * p)) by
      have hpowE : E ^ p * (E ^ (-p)) ^ (k + 1) = E ^ (-((k : ℝ) * p)) := by
        rw [← Real.rpow_natCast (E ^ (-p)) (k + 1), ← Real.rpow_mul hE.le, ← Real.rpow_add hE]
        congr 1; push_cast; ring
      dsimp only [x]; rw [mul_pow, ← hpowE]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases k with
    | zero => simp [hlam_sum]
    | succ m =>
      have hk := sum_rpow_ge_card_rpow_mul_rpow_sum s hlam_nn
        (lt_add_of_pos_right 1 (by positivity : 0 < ((m + 1 : ℕ) : ℝ) * p))
      rwa [hlam_sum, Real.one_rpow, mul_one,
        show 1 - (1 + ((m + 1 : ℕ) : ℝ) * p) = -(((m + 1 : ℕ) : ℝ) * p) by ring] at hk

/-- Repaired time-scale normalizing kernel with sharp edge-count factor `\kappa(E, p)`. -/
def repairedExpPowTimeScale (E : ℕ) (γ p z : ℝ) : ℝ :=
  (1 / kappaFactor E p) * (p * (γ / 2) ^ p) /
    (z ^ (1 - p) * (1 + (E : ℝ) ^ p * (Real.exp ((γ * z / (2 * (E : ℝ))) ^ p) - 1)))

/-- Defining formula for `repairedExpPowTimeScale`. -/
theorem repairedExpPowTimeScale_def (E : ℕ) (γ p z : ℝ) :
    repairedExpPowTimeScale E γ p z = (1 / kappaFactor E p) * (p * (γ / 2) ^ p) /
      (z ^ (1 - p) * (1 + (E : ℝ) ^ p * (Real.exp ((γ * z / (2 * (E : ℝ))) ^ p) - 1))) := by rfl

private lemma hasDerivAt_neg_mul_rpow (p : ℝ) {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ -(a * x) ^ p) (-(p * a ^ p * z ^ (p - 1))) z := by
  have hmul : HasDerivAt (fun x : ℝ ↦ a * x) a z := by simpa using (hasDerivAt_id z).const_mul a
  refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl (mul_pos ha hz).ne')).comp z hmul).neg
    |>.congr_deriv ?_
  have ha' : a ^ (p - 1) * a = a ^ p := by rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  rw [Real.mul_rpow ha.le hz.le]; linear_combination -(p * z ^ (p - 1)) * ha'

private lemma integrable_and_integral_one_of_antideriv {Φ F : ℝ → ℝ} {L : ℝ}
    (hpos : ∀ z : ℝ, 0 < z → 0 < Φ z) (hF_cont : ContinuousWithinAt F (Ici 0) 0)
    (hF_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt F (Φ z) z)
    (hF_lim : Tendsto F atTop (𝓝 L)) (hdiff : L - F 0 = 1) :
    IntegrableOn Φ (Ioi 0) ∧ (∫ z in Ioi (0 : ℝ), Φ z) = 1 :=
  ⟨integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv (fun z hz ↦ (hpos z hz).le) hF_lim,
    (integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv (fun z hz ↦ (hpos z hz).le)
      hF_lim).trans hdiff⟩

/-- `repairedExpPowTimeScale E γ p` is a time-scale function (`1 ≤ E`, `0 < γ`, `0 < p`). -/
theorem isTimeScaleFunc_repairedExpPow {E : ℕ} (hE : 1 ≤ E) {γ p : ℝ} (hγ : 0 < γ)
    (hp0 : 0 < p) : ODE.IsTimeScaleFunc (repairedExpPowTimeScale E γ p) := by
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  set a : ℝ := γ / (2 * (E : ℝ)); have ha : 0 < a := div_pos hγ (by positivity)
  have haz : ∀ z : ℝ, γ * z / (2 * (E : ℝ)) = a * z := fun z ↦ by dsimp only [a]; ring
  have hden_pos : ∀ z : ℝ, 0 < z → 0 < 1 + (E : ℝ) ^ p * (Real.exp ((a * z) ^ p) - 1) :=
    fun z hz ↦ by
      have h1 : 0 ≤ Real.exp ((a * z) ^ p) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (Real.rpow_nonneg (mul_pos ha hz).le p))
      linarith [mul_nonneg (Real.rpow_nonneg hE_pos.le p) h1]
  have hpos : ∀ z : ℝ, 0 < z → 0 < repairedExpPowTimeScale E γ p z := fun z hz ↦ by
    rw [repairedExpPowTimeScale_def, haz]
    exact div_pos (mul_pos (one_div_pos.mpr (kappaFactor_pos E hp0))
      (mul_pos hp0 (Real.rpow_pos_of_pos (half_pos hγ) p)))
      (mul_pos (Real.rpow_pos_of_pos hz _) (hden_pos z hz))
  have hcont_aux : ContinuousOn (fun z : ℝ ↦ (1 / kappaFactor E p) * (p * (γ / 2) ^ p) /
      (z ^ (1 - p) * (1 + (E : ℝ) ^ p * (Real.exp ((a * z) ^ p) - 1)))) (Ioi 0) :=
    continuousOn_const.div ((continuousOn_id.rpow_const fun _ hz ↦ Or.inl (ne_of_gt hz)).mul
      (continuousOn_const.add (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).rpow_const fun _ hz ↦
          Or.inl (mul_pos ha hz).ne')).sub continuousOn_const)))) fun z hz ↦
      (mul_pos (Real.rpow_pos_of_pos hz _) (hden_pos z hz)).ne'
  have hcont : ContinuousOn (repairedExpPowTimeScale E γ p) (Ioi 0) :=
    hcont_aux.congr fun z _ ↦ by rw [repairedExpPowTimeScale_def, haz]
  have hneg_cont : Continuous (fun z : ℝ ↦ -(a * z) ^ p) :=
    ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hp0.le).neg
  have hlim_exp : Tendsto (fun z : ℝ ↦ Real.exp (-(a * z) ^ p)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop hp0).comp (tendsto_id.const_mul_atTop ha)))
  rw [ODE.isTimeScaleFunc_iff]; refine ⟨hcont, hpos, ?_⟩
  by_cases hE1 : E = 1
  · subst hE1
    refine integrable_and_integral_one_of_antideriv (F := fun z ↦ -Real.exp (-(a * z) ^ p)) (L := 0)
      hpos (Real.continuous_exp.comp hneg_cont).neg.continuousWithinAt
      (fun z hz ↦ ((hasDerivAt_neg_mul_rpow p ha hz).exp.neg).congr_deriv <| by
        rw [repairedExpPowTimeScale_def, kappaFactor_one, haz, Nat.cast_one, Real.one_rpow,
          one_mul, add_sub_cancel, show a = γ / 2 by simp [a],
          show z ^ (p - 1) = (z ^ (1 - p))⁻¹ by rw [← Real.rpow_neg hz.le]; congr 1; ring,
          Real.exp_neg]; ring)
      (by simpa only [neg_zero] using hlim_exp.neg) (by simp [Real.zero_rpow hp0.ne'])
  · have hE2 : 2 ≤ E := by omega
    have hE_gt1 : (1 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 1 < E)
    set c : ℝ := (E : ℝ) ^ p; have hc_gt1 : 1 < c := Real.one_lt_rpow hE_gt1 hp0
    have hlogE : 0 < Real.log (E : ℝ) := Real.log_pos hE_gt1
    let g : ℝ → ℝ := fun z ↦ c - (c - 1) * Real.exp (-(a * z) ^ p)
    have hg_pos : ∀ z ≥ (0 : ℝ), 1 ≤ g z := fun z hz ↦ by
      have hexp :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (mul_nonneg ha.le hz) p))
      dsimp only [g]; nlinarith
    refine integrable_and_integral_one_of_antideriv
      (F := fun z ↦ (1 / (p * Real.log (E : ℝ))) * Real.log (g z)) (L := 1) hpos
      (continuousWithinAt_const.mul ((Real.continuousAt_log (by linarith [hg_pos 0 le_rfl]))
        |>.comp_continuousWithinAt (continuous_const.sub (continuous_const.mul
          (Real.continuous_exp.comp hneg_cont))).continuousWithinAt))
      (fun z hz ↦ by
        have hgz_pos : 0 < g z := lt_of_lt_of_le zero_lt_one (hg_pos z hz.le)
        have hgd : HasDerivAt g ((c - 1) * Real.exp (-(a * z) ^ p) * (p * a ^ p * z ^ (p - 1))) z :=
          (((hasDerivAt_neg_mul_rpow p ha hz).exp.const_mul (c - 1)).const_sub c).congr_deriv
            (by ring)
        refine ((hgd.log hgz_pos.ne').const_mul (1 / (p * Real.log (E : ℝ)))).congr_deriv ?_
        rw [repairedExpPowTimeScale_def, kappaFactor_of_two_le hE2 p, haz,
          show a ^ p = (γ / 2) ^ p / c by
            rw [show a = (γ / 2) / (E : ℝ) by dsimp only [a]; ring,
              Real.div_rpow (half_pos hγ).le hE_pos.le],
          show z ^ (p - 1) = (z ^ (1 - p))⁻¹ by rw [← Real.rpow_neg hz.le]; congr 1; ring,
          Real.exp_neg, ← show g z * Real.exp ((a * z) ^ p) =
            1 + c * (Real.exp ((a * z) ^ p) - 1) by
            dsimp only [g]
            rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; ring]
        have hgz_ne := hgz_pos.ne'; have hc_ne := (zero_lt_one.trans hc_gt1).ne'
        have hc1_ne := (sub_pos.mpr hc_gt1).ne'; dsimp only [c] at hgz_ne hc_ne hc1_ne ⊢
        field_simp [hp0.ne', hlogE.ne', hgz_ne, (Real.exp_pos _).ne',
          (Real.rpow_pos_of_pos hz _).ne', hc_ne, hc1_ne])
      (by
        have hl := (Real.continuousAt_log (zero_lt_one.trans hc_gt1).ne').tendsto.comp
          (show Tendsto g atTop (𝓝 c) by
            simpa only [g, mul_zero, sub_zero] using
              tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim_exp))
        rw [show Real.log c = p * Real.log (E : ℝ) by dsimp only [c]; exact Real.log_rpow hE_pos p]
          at hl
        simpa only [Function.comp_def, one_div_mul_cancel (mul_pos hp0 hlogE).ne'] using
          hl.const_mul (1 / (p * Real.log (E : ℝ))))
      (by simp [g, Real.zero_rpow hp0.ne'])

/-! ### 5. Convexity, Hessian Bounds, and Global Minimizer -/

section HessianAndGraph
local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {f : Euc n → ℝ} {g : Euc n → Euc n} {ψ Ψ : ℝ}

/-- Under `IsStronglyConvexSmoothCost f g ψ Ψ`, the gradient map `g` is globally differentiable. -/
theorem differentiable_grad_of_isStronglyConvexSmoothCost
    (h : IsStronglyConvexSmoothCost f g ψ Ψ) : Differentiable ℝ g := by
  obtain ⟨_, _, hf2, _, hsmooth⟩ := isStronglyConvexSmoothCost_iff.mp h
  let d := InnerProductSpace.toDual ℝ (Euc n)
  have hg_eq : g = d.symm ∘ fderiv ℝ f := funext fun y ↦ ext_inner_right ℝ fun w ↦ by
    rw [Function.comp_apply, InnerProductSpace.toDual_symm_apply, (hsmooth.hasFDerivAt y).fderiv,
      innerSL_apply_apply]
  exact hg_eq ▸ d.symm.toContinuousLinearEquiv.differentiable.comp
    ((hf2.fderiv_right le_rfl).differentiable one_ne_zero)

/-- Symmetry and two-sided spectral/norm bounds for the Hessian `fderiv ℝ g x` (Section 2). -/
theorem hessian_isSymmetric_and_bounds (h : IsStronglyConvexSmoothCost f g ψ Ψ) (x : Euc n) :
    (∀ v w : Euc n, ⟪fderiv ℝ g x v, w⟫ = ⟪v, fderiv ℝ g x w⟫) ∧
      (∀ v : Euc n, ψ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ g x v⟫) ∧
      (∀ v : Euc n, ⟪v, fderiv ℝ g x v⟫ ≤ Ψ * ‖v‖ ^ 2) ∧
      (∀ v : Euc n, ‖fderiv ℝ g x v‖ ≤ Ψ * ‖v‖) ∧
      (∀ v : Euc n, ψ * ‖v‖ ≤ ‖fderiv ℝ g x v‖) := by
  obtain ⟨_, _, hf2, hconv, hsmooth⟩ := isStronglyConvexSmoothCost_iff.mp h
  have hdiff_g := differentiable_grad_of_isStronglyConvexSmoothCost h
  have hsymm : ∀ v w : Euc n, ⟪fderiv ℝ g x v, w⟫ = ⟪v, fderiv ℝ g x w⟫ := by
    let e : Euc n →L[ℝ] StrongDual ℝ (Euc n) := innerSL ℝ
    have hsnd : HasFDerivAt (fderiv ℝ f) (e.comp (fderiv ℝ g x)) x :=
      (funext fun y ↦ (hsmooth.hasFDerivAt y).fderiv : fderiv ℝ f = fun y ↦ e (g y)) ▸
        e.hasFDerivAt.comp x (hdiff_g x).hasFDerivAt
    intro v w; have hvw := (hf2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v w
    rw [hsnd.fderiv] at hvw; change ⟪fderiv ℝ g x v, w⟫ = ⟪fderiv ℝ g x w, v⟫ at hvw
    exact hvw.trans (real_inner_comm _ _)
  have hlow : ∀ v : Euc n, ψ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ g x v⟫ := fun v ↦ by
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (fderiv ℝ g x v) 0 :=
      (show HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) by
        simpa only [zero_smul, add_zero] using (hdiff_g x).hasFDerivAt).comp_hasDerivAt 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hdir : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • v) - g x)) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) :=
      by simpa only [zero_add, zero_smul, add_zero] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsWithin_mono 0 (fun _ ht ↦ (Set.mem_Ioi.mp ht).ne' : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
    refine ge_of_tendsto ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hdir)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    have h1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) (x + t • v)
    have h2 := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x + t • v)) x
    rw [add_sub_cancel_left] at h1
    rw [show x - (x + t • v) = -(t • v) by abel, norm_neg, inner_neg_right] at h2
    have hmon : ψ * ‖t • v‖ ^ 2 ≤ ⟪g (x + t • v) - g x, t • v⟫ := by rw [inner_sub_left]; linarith
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, real_inner_smul_right] at hmon
    rw [real_inner_smul_right, real_inner_comm]
    have hdiv := div_le_div_of_nonneg_right hmon (sq_pos_of_pos ht).le
    rwa [show ψ * (t ^ 2 * ‖v‖ ^ 2) / t ^ 2 = ψ * ‖v‖ ^ 2 by field_simp [ht.ne'],
      show t * ⟪g (x + t • v) - g x, v⟫ / t ^ 2 = t⁻¹ * ⟪g (x + t • v) - g x, v⟫ by
        field_simp [ht.ne']] at hdiv
  have hnorm_up : ∀ v : Euc n, ‖fderiv ℝ g x v‖ ≤ Ψ * ‖v‖ := fun v ↦
    ((fderiv ℝ g x).le_opNorm v).trans <| mul_le_mul_of_nonneg_right
      (Real.coe_toNNReal Ψ hsmooth.nonneg ▸ norm_fderiv_le_of_lipschitz ℝ
        (LipschitzWith.of_dist_le_mul fun u w ↦ by
          simpa [dist_eq_norm, Real.coe_toNNReal Ψ hsmooth.nonneg] using hsmooth.lipschitz u w))
      (norm_nonneg v)
  exact ⟨hsymm, hlow, fun v ↦ (real_inner_le_norm v _).trans
      ((mul_le_mul_of_nonneg_left (hnorm_up v) (norm_nonneg v)).trans_eq (by ring)), hnorm_up,
    fun v ↦ (eq_or_ne v 0).elim (fun hv ↦ by simp [hv])
      fun hv ↦ by nlinarith [norm_pos_iff.mpr hv, (hlow v).trans (real_inner_le_norm v _)]⟩

/-- Continuous linear equivalence inverting the positive-definite Hessian `fderiv ℝ g x`. -/
def hessianEquiv (h : IsStronglyConvexSmoothCost f g ψ Ψ) (x : Euc n) : Euc n ≃L[ℝ] Euc n :=
  (LinearEquiv.ofBijective (fderiv ℝ g x : Euc n →ₗ[ℝ] Euc n) (by
    have hinj : Function.Injective (fderiv ℝ g x : Euc n →ₗ[ℝ] Euc n) := fun u v huv ↦ by
      have hψ := (isStronglyConvexSmoothCost_iff.mp h).1
      have hlb := (hessian_isSymmetric_and_bounds h x).2.2.2.2 (u - v)
      have huv' : fderiv ℝ g x u = fderiv ℝ g x v := huv
      rw [map_sub, huv', sub_self, norm_zero] at hlb
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)).toContinuousLinearEquiv

/-- Action of `hessianEquiv` agrees with `fderiv ℝ g x`. -/
@[simp] theorem hessianEquiv_apply (h : IsStronglyConvexSmoothCost f g ψ Ψ) (x v : Euc n) :
    hessianEquiv h x v = fderiv ℝ g x v := by rfl

private lemma fderiv_hessianEquiv_symm (h : IsStronglyConvexSmoothCost f g ψ Ψ) (x v : Euc n) :
    fderiv ℝ g x ((hessianEquiv h x).symm v) = v :=
  (hessianEquiv_apply h x _).symm.trans ((hessianEquiv h x).apply_symm_apply v)

/-- Symmetry of the inverse Hessian `(hessianEquiv h x).symm`. -/
theorem hessianEquiv_symm_isSymmetric (h : IsStronglyConvexSmoothCost f g ψ Ψ) (x v w : Euc n) :
    ⟪(hessianEquiv h x).symm v, w⟫ = ⟪v, (hessianEquiv h x).symm w⟫ := by
  nth_rw 1 [← fderiv_hessianEquiv_symm h x w]; nth_rw 2 [← fderiv_hessianEquiv_symm h x v]
  exact ((hessian_isSymmetric_and_bounds h x).1 _ _).symm

/-- Operator norm bound `‖(hessianEquiv h x).symm v‖ ≤ (1 / ψ) * ‖v‖`. -/
theorem hessianEquiv_symm_norm_le (h : IsStronglyConvexSmoothCost f g ψ Ψ) (x v : Euc n) :
    ‖(hessianEquiv h x).symm v‖ ≤ (1 / ψ) * ‖v‖ := by
  have hψ := (isStronglyConvexSmoothCost_iff.mp h).1
  have hlb := (hessian_isSymmetric_and_bounds h x).2.2.2.2 ((hessianEquiv h x).symm v)
  rw [fderiv_hessianEquiv_symm h x v] at hlb; rw [one_div, inv_mul_eq_div, le_div_iff₀ hψ]; linarith

/-- Quadratic coercivity lower bound `(1 / Ψ) * ‖v‖ ^ 2 ≤ ⟪v, (hessianEquiv h x).symm v⟫`. -/
theorem hessianEquiv_symm_inner_ge (h : IsStronglyConvexSmoothCost f g ψ Ψ) (x v : Euc n) :
    (1 / Ψ) * ‖v‖ ^ 2 ≤ ⟪v, (hessianEquiv h x).symm v⟫ := by
  obtain ⟨hψ, hΨ, _, _, _⟩ := isStronglyConvexSmoothCost_iff.mp h
  obtain ⟨hsymm, hlow, hup, _, _⟩ := hessian_isSymmetric_and_bounds h x
  set H := fderiv ℝ g x; set u := (hessianEquiv h x).symm v; set t : ℝ := 1 / Ψ
  have hv : H u = v := fderiv_hessianEquiv_symm h x v
  have hpsd : 0 ≤ ⟪u - t • v, H (u - t • v)⟫ :=
    le_trans (mul_nonneg hψ.le (sq_nonneg _)) (hlow (u - t • v))
  have hexp : ⟪u - t • v, H (u - t • v)⟫ = ⟪u, v⟫ - 2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, H v⟫ := by
    rw [map_sub, map_smul, hv, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hsymm u v, hv, real_inner_self_eq_norm_sq]; ring
  have hbound : t ^ 2 * ⟪v, H v⟫ ≤ t * ‖v‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (hup v) (sq_nonneg t)).trans_eq
      (by dsimp only [t]; field_simp [hΨ.ne'])
  rw [real_inner_comm]; linarith

private lemma aggregate_strongConvex_smooth {N : ℕ} (hN : 0 < N) {f : Fin N → Euc n → ℝ}
    {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (h : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i)) :
    0 < (∑ i : Fin N, ψ i) ∧
      StrongConvexOn Set.univ (∑ i : Fin N, ψ i) (fun z ↦ ∑ i : Fin N, f i z) ∧
      TauCeti.HasLipschitzGrad (∑ i : Fin N, Ψ i)
        (fun z ↦ ∑ i : Fin N, f i z) (fun z ↦ ∑ i : Fin N, g i z) := by
  refine ⟨Finset.sum_pos (fun i _ ↦ (isStronglyConvexSmoothCost_iff.mp (h i)).1)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)),
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, TauCeti.hasLipschitzGrad_iff.mpr
      ⟨Finset.sum_nonneg fun i _ ↦ (isStronglyConvexSmoothCost_iff.mp (h i)).2.1.le,
      fun x ↦ (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (isStronglyConvexSmoothCost_iff.mp (h i)).2.2.2.2.hasFDerivAt x).congr_fderiv
        (by ext v; simp), fun x y ↦ by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (isStronglyConvexSmoothCost_iff.mp (h i)).2.2.2.2.lipschitz x y)⟩⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (isStronglyConvexSmoothCost_iff.mp (h i)).2.2.2.1.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  simpa only [smul_eq_mul] using hsum

/-- First-order optimality: `IsGlobalOptTimeInvariant f xStar` iff `∑ i, g i xStar = 0`. -/
theorem isGlobalOptTimeInvariant_iff_sum_grad_eq_zero {N : ℕ} (hN : 0 < N)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (h : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i)) (xStar : Euc n) :
    IsGlobalOptTimeInvariant f xStar ↔ ∑ i : Fin N, g i xStar = 0 := by
  obtain ⟨_, hconv, hsmooth⟩ := aggregate_strongConvex_smooth hN h
  refine ⟨fun hopt ↦ hsmooth.grad_eq_zero_of_isMin (isGlobalOptTimeInvariant_def f xStar ▸ hopt),
    fun hgrad ↦ isGlobalOptTimeInvariant_iff.mpr fun z ↦ ?_⟩
  have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (g := fun w ↦ ∑ i : Fin N, g i w)
    (hsmooth.hasFDerivAt xStar) z
  rw [hgrad, inner_zero_left, add_zero] at hlow
  linarith [show 0 ≤ (∑ i : Fin N, ψ i) / 2 * ‖z - xStar‖ ^ 2 by positivity]

/-- Existence and uniqueness of the global minimizer `x^*` with `\sum_i \nabla f_i(x^*) = 0`. -/
theorem existsUnique_globalMinimizer {N : ℕ} (hN : 0 < N)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (h : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i)) :
    (∃! xStar : Euc n, IsGlobalOptTimeInvariant f xStar) ∧
      ∀ xStar : Euc n, IsGlobalOptTimeInvariant f xStar ↔ ∑ i : Fin N, g i xStar = 0 := by
  obtain ⟨hψ_pos, hconv, hsmooth⟩ := aggregate_strongConvex_smooth hN h
  refine ⟨?_, isGlobalOptTimeInvariant_iff_sum_grad_eq_zero hN h⟩
  set ψSum : ℝ := ∑ i : Fin N, ψ i; set R : ℝ := 2 * ‖∑ i : Fin N, g i 0‖ / ψSum + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨xStar, _, hxStar_min⟩ := (isCompact_closedBall (0 : Euc n) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hsmooth.continuous.continuousOn
  have hxStar_opt : IsGlobalOptTimeInvariant f xStar := isGlobalOptTimeInvariant_iff.mpr fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : Euc n) R
    · exact hxStar_min hz
    · have hgt : R < ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have h0 := hconv.add_inner_add_half_le_of_hasFDerivAt (g := fun w ↦ ∑ i : Fin N, g i w)
        (hsmooth.hasFDerivAt 0) z
      rw [sub_zero] at h0
      have hcs : -‖∑ i : Fin N, g i 0‖ * ‖z‖ ≤ ⟪∑ i : Fin N, g i 0, z⟫ := by
        linarith [abs_real_inner_le_norm (∑ i : Fin N, g i 0) z,
          neg_le.mp (neg_abs_le ⟪∑ i : Fin N, g i 0, z⟫)]
      have hR_mul : ψSum / 2 * R = ‖∑ i : Fin N, g i 0‖ + ψSum / 2 := by
        dsimp only [R]; field_simp [hψ_pos.ne']
      have hz_pos : 0 < ‖z‖ := hR_pos.trans hgt
      have hlin1 : ‖∑ i : Fin N, g i 0‖ < ψSum / 2 * ‖z‖ := by
        linarith [mul_lt_mul_of_pos_left hgt (half_pos hψ_pos)]
      have hlin2 : ‖∑ i : Fin N, g i 0‖ * ‖z‖ < ψSum / 2 * ‖z‖ ^ 2 := by
        linarith [mul_lt_mul_of_pos_right hlin1 hz_pos,
          show ψSum / 2 * ‖z‖ * ‖z‖ = ψSum / 2 * ‖z‖ ^ 2 by ring]
      have hx0 : ∑ i : Fin N, f i xStar ≤ ∑ i : Fin N, f i 0 :=
        hxStar_min (Metric.mem_closedBall_self hR_pos.le)
      linarith
  refine ⟨xStar, hxStar_opt, fun y hy ↦ ?_⟩
  have h1 := hconv.half_mul_norm_sub_sq_le_of_isMin
    (isGlobalOptTimeInvariant_def f xStar ▸ hxStar_opt) y
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [(isGlobalOptTimeInvariant_iff.mp hy) xStar])
      (sq_nonneg _))))

/-! ### 6. Weighted Communication Graph and Vector Norm Lemmas -/

private lemma exists_pos_edge_of_connected {N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) : ∃ u v : Fin N, u ≠ v ∧ 0 < A u v ∧ 0 < A v u := by
  obtain ⟨_, _, _, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨w⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩; generalize (⟨1, by omega⟩ : Fin N) = j at hne w
  cases w with
  | nil => exact False.elim (hne rfl)
  | @cons _ v _ hadj _ => exact ⟨_, v, (Matrix.supportSimpleGraph_adj A _ v).mp hadj⟩

private lemma finite_nonzero_entries {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    {w : ℝ | ∃ i j : Fin N, A i j ≠ 0 ∧ w = A i j}.Finite :=
  (Set.finite_range fun p : Fin N × Fin N ↦ A p.1 p.2).subset
    (by rintro w ⟨i, j, _, rfl⟩; exact ⟨(i, j), rfl⟩)

/-- Every undirected connected weighted graph on `N ≥ 2` nodes has at least one undirected edge. -/
theorem undirectedEdgeCount_pos {N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) : 1 ≤ undirectedEdgeCount A := by
  classical
  obtain ⟨u, v, hne, huv, hvu⟩ := exists_pos_edge_of_connected hN hA
  rw [undirectedEdgeCount_def]; exact Finset.one_le_card.mpr <| (lt_or_gt_of_ne hne).elim
    (fun h ↦ ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, huv⟩⟩)
    fun h ↦ ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hvu⟩⟩

/-- Every undirected connected weighted graph on `N ≥ 2` nodes has `0 < minPosWeight A`. -/
theorem minPosWeight_pos {N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) : 0 < minPosWeight A := by
  obtain ⟨_, hnn, _, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  obtain ⟨u, v, _, huv, _⟩ := exists_pos_edge_of_connected hN hA
  have hfin := finite_nonzero_entries A
  obtain ⟨i, j, hij, hmem⟩ := hfin.isClosed.csInf_mem ⟨A u v, u, v, huv.ne', rfl⟩ hfin.bddBelow
  rw [minPosWeight_def, hmem]; exact lt_of_le_of_ne (hnn i j) (Ne.symm hij)

/-- Every nonzero entry of `A` is bounded below by `minPosWeight A`. -/
theorem minPosWeight_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N} (hij : A i j ≠ 0) :
    minPosWeight A ≤ A i j :=
  minPosWeight_def A ▸ csInf_le (finite_nonzero_entries A).bddBelow ⟨i, j, hij, rfl⟩

/-- The double sum of any antisymmetric coupling vanishes identically. -/
theorem sum_odd_coupling_eq_zero {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Fin N → Fin N → E} (hF : ∀ i j : Fin N, F j i = -F i j) :
    ∑ i : Fin N, ∑ j : Fin N, F i j = 0 := by
  set S : E := ∑ i : Fin N, ∑ j : Fin N, F i j
  have hneg : S = -S := (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ hF j i)).trans (by simp [S, Finset.sum_neg_distrib])
  have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel S
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Symmetrization identity for inner products with an antisymmetric coupling `F j i = -F i j`. -/
theorem sum_inner_odd_coupling_eq_half {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin N → E) {F : Fin N → Fin N → E}
    (hF : ∀ i j : Fin N, F j i = -F i j) :
    ∑ i : Fin N, ∑ j : Fin N, ⟪x i, F i j⟫ =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ⟪x i - x j, F i j⟫ := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, ⟪x j, F i j⟫ = -(∑ i : Fin N, ∑ j : Fin N, ⟪x i, F i j⟫) :=
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [hF j i, inner_neg_right])).trans (by simp [Finset.sum_neg_distrib])
  have hdiff : ∑ i : Fin N, ∑ j : Fin N, ⟪x i - x j, F i j⟫ =
      (∑ i : Fin N, ∑ j : Fin N, ⟪x i, F i j⟫) - ∑ i : Fin N, ∑ j : Fin N, ⟪x j, F i j⟫ := by
    simp only [inner_sub_left, Finset.sum_sub_distrib]
  linarith

/-- Vector-valued weighted Dirichlet-energy lower bound via algebraic connectivity. -/
theorem sum_weight_norm_sub_sq_ge_two_mul_algConn {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsNonnegWeightMatrix) (x : Fin N → Euc n) :
    2 * A.algebraicConnectivity * ∑ i : Fin N, ‖x i - ((N : ℝ)⁻¹ • ∑ k : Fin N, x k)‖ ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖ ^ 2 :=
  (Nat.eq_zero_or_pos N).elim (fun h0 ↦ by subst h0; simp) fun hN ↦ by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    let xTilde : Fin N → Euc n := fun i ↦ x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ show
        2 * A.algebraicConnectivity * ∑ i : Fin N, (xTilde i k) ^ 2 ≤
          ∑ i : Fin N, ∑ j : Fin N, A i j * (x i k - x j k) ^ 2 by
      have hzero : ∑ i : Fin N, xTilde i k = 0 := by
        simp only [xTilde, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hN_ne, one_mul]; simp
      have hray := Matrix.algebraicConnectivity_mul_sum_sq_le hA hzero
      simp_rw [show ∀ i j : Fin N, xTilde i k - xTilde j k = x i k - x j k from
        fun i j ↦ by simp only [xTilde, PiLp.sub_apply]; ring] at hray; linarith
    have hlhs : ∑ k : Fin n, ∑ i : Fin N, (xTilde i k) ^ 2 = ∑ i : Fin N, ‖xTilde i‖ ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hrhs : ∑ k : Fin n, ∑ i : Fin N, ∑ j : Fin N, A i j * (x i k - x j k) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, hlhs, hrhs] at hsum; exact hsum

private lemma walk_norm_sub_le_edges_sum {N n : ℕ} {G : SimpleGraph (Fin N)}
    (x : Fin N → Euc n) {a b : Fin N} (w : G.Walk a b) :
    ‖x a - x b‖ ≤ (w.edges.map (Sym2.lift
      ⟨fun u v ↦ ‖x u - x v‖, fun u v ↦ norm_sub_rev (x u) (x v)⟩)).sum := by
  induction w with
  | nil => simp
  | @cons u v c _ q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    exact (norm_sub_le_norm_sub_add_norm_sub (x u) (x v) (x c)).trans (add_le_add le_rfl ih)

/-- Spanning-tree / path `\ell_1` consensus bound on an undirected connected weighted graph. -/
theorem sum_norm_centered_le_spanning_tree {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A) (x : Fin N → Euc n) :
    ∑ i : Fin N, ‖x i - ((N : ℝ)⁻¹ • ∑ k : Fin N, x k)‖ ≤
      ((N - 1 : ℕ) : ℝ) / (2 * minPosWeight A) * ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖ := by
  classical
  obtain ⟨_, hnn, _, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  have hamin : 0 < minPosWeight A := minPosWeight_pos hN hA
  let fe : Sym2 (Fin N) → ℝ :=
    Sym2.lift ⟨fun u v ↦ ‖x u - x v‖, fun u v ↦ norm_sub_rev (x u) (x v)⟩
  have hpair : ∀ i j : Fin N, ‖x i - x j‖ ≤
      (1 / (2 * minPosWeight A)) * ∑ u : Fin N, ∑ v : Fin N, A u v * ‖x u - x v‖ := fun i j ↦ by
    obtain ⟨w⟩ := hconn i j
    let p := w.toPath
    have htri : ‖x i - x j‖ ≤ ∑ e ∈ p.1.edges.toFinset, fe e := by
      have h1 := walk_norm_sub_le_edges_sum x p.1
      rwa [List.sum_toFinset _ (SimpleGraph.Walk.edges_nodup_of_support_nodup p.2.support_nodup)]
    let Spath := Finset.univ.filter fun uv : Fin N × Fin N ↦ s(uv.1, uv.2) ∈ p.1.edges.toFinset
    have hfib : ∑ uv ∈ Spath, ‖x uv.1 - x uv.2‖ = 2 * ∑ e ∈ p.1.edges.toFinset, fe e := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun uv huv ↦ (Finset.mem_filter.mp huv).2),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ Sym2.ind (fun a b he_mem he_adj ↦ ?_) e he
        (p.1.edges_subset_edgeSet (List.mem_toFinset.mp he))
      have hfilt : Spath.filter (fun uv ↦ s(uv.1, uv.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Spath, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ he_mem)
          fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Sym2.eq_swap ▸ he_mem, h⟩⟩
      rw [hfilt, Finset.sum_pair (fun h ↦ A.supportSimpleGraph.ne_of_adj he_adj (Prod.mk.inj h).1)]
      simp only [fe, Sym2.lift_mk, norm_sub_rev (x b) (x a)]; ring
    have hle_sum : 2 * minPosWeight A * ‖x i - x j‖ ≤
        ∑ u : Fin N, ∑ v : Fin N, A u v * ‖x u - x v‖ :=
      calc 2 * minPosWeight A * ‖x i - x j‖
          ≤ minPosWeight A * (2 * ∑ e ∈ p.1.edges.toFinset, fe e) := by
            linarith [mul_le_mul_of_nonneg_left htri (mul_nonneg two_pos.le hamin.le)]
        _ = ∑ uv ∈ Spath, minPosWeight A * ‖x uv.1 - x uv.2‖ := by rw [← hfib, Finset.mul_sum]
        _ ≤ ∑ uv ∈ Spath, A uv.1 uv.2 * ‖x uv.1 - x uv.2‖ := Finset.sum_le_sum fun uv huv ↦
            mul_le_mul_of_nonneg_right (minPosWeight_le A
              (((Matrix.supportSimpleGraph_adj A uv.1 uv.2).mp (p.1.edges_subset_edgeSet
                (List.mem_toFinset.mp (Finset.mem_filter.mp huv).2))).2.1).ne') (norm_nonneg _)
        _ ≤ ∑ uv : Fin N × Fin N, A uv.1 uv.2 * ‖x uv.1 - x uv.2‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun uv ↦ mul_nonneg (hnn uv.1 uv.2) (norm_nonneg _)
        _ = ∑ u : Fin N, ∑ v : Fin N, A u v * ‖x u - x v‖ := Fintype.sum_prod_type _
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc ∑ i : Fin N, ‖x i - ((N : ℝ)⁻¹ • ∑ k : Fin N, x k)‖
      ≤ ∑ _i : Fin N, ((N : ℝ)⁻¹ * ((N - 1 : ℕ) : ℝ) *
          ((1 / (2 * minPosWeight A)) * ∑ u : Fin N, ∑ v : Fin N, A u v * ‖x u - x v‖)) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [show x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k = (N : ℝ)⁻¹ • ∑ j : Fin N, (x i - x j) by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_pos.ne',
                one_smul],
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
          have herase :=
            (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hpair i j).trans_eq
              (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          have hsum_erase : ∑ j : Fin N, ‖x i - x j‖ =
              ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, zero_add]
          exact (norm_sum_le _ _).trans (hsum_erase.trans_le herase)
    _ = ((N - 1 : ℕ) : ℝ) / (2 * minPosWeight A) * ∑ u : Fin N, ∑ v : Fin N, A u v * ‖x u - x v‖ :=
        by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
           field_simp [hN_pos.ne', hamin.ne']

/-- Euclidean-to-`\ell_\infty` norm bound: `‖v‖ ≤ Real.sqrt n * ω` when `∀ k, |v k| ≤ ω` (`0 ≤ ω`).
-/
theorem norm_le_sqrt_mul_linf {n : ℕ} (v : Euc n) {ω : ℝ} (hω : 0 ≤ ω)
    (hv : ∀ k : Fin n, |v k| ≤ ω) : ‖v‖ ≤ Real.sqrt n * ω := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ k : Fin n, ‖v k‖ ^ 2)
      ≤ Real.sqrt (∑ _k : Fin n, ω ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun k _ ↦ by
        rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (v k), hv k]) (hv k)
    _ = Real.sqrt n * ω := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hω]
end HessianAndGraph

end Papers.arxiv_2412_16163
