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

public import Papers.arxiv_2408_07043.ConservativeCHDecay
public import Papers.arxiv_2408_07043.LocalEnergyBound

import PaperLib.Analysis.PDE.RealLineHelmholtz.Resolvent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Local `H¹(ℝ)` Energy Decay on `Λ_{1/2}(t)` for Conservative Camassa–Holm (`Theorem \ref{Decay}`)

This file proves `Theorem \ref{Decay}` (`preprint.tex` lines 152–166): for any conservative global
weak `H¹(ℝ)` solution `u ∈ C([0, ∞); H¹(ℝ))` of the Camassa–Holm equation (`b = 2`) such that
`u(t)` is uniformly `L¹(ℝ)`-bounded,
`lim_{t → ∞} ‖u(t)‖_{H¹(Λ_{1/2}(t))} = 0`, together with explicit verification on every nontrivial
peakon traveling wave `peakonH1 c` (`c ≠ 0`).

The proof differentiates the `sech²(x / λ_{1/2}(t))`-weighted `H¹` energy functional
`E_ch(t) = ∫ sech²(x / λ_{1/2}(t)) (u² + (u')²)(t, x) dx`, bounds `|E_ch'(t)|` by an integrable
`O(t⁻³)` tail plus `O((λ_{1/2}(t))⁻¹ E_ch(t))` (using self-adjointness and kernel bounds for the
1D Helmholtz resolvent `G`), deduces existence of `lim_{t → ∞} E_ch(t)`, and identifies the limit
as `0` via the `liminf` vanishing of `Lemma \ref{weak-decay}` (`LocalWeakDecay`).

## Main declarations

* `Papers.«arxiv-2408.07043».localH1EnergyVirialFun`,
  `Papers.«arxiv-2408.07043».localH1EnergyVirialFun_def`
* `Papers.«arxiv-2408.07043».hasDerivAt_localH1EnergyVirialFun`
* `Papers.«arxiv-2408.07043».abs_deriv_localH1EnergyVirialFun_le`
* `Papers.«arxiv-2408.07043».tendsto_localH1EnergyVirialFun_zero`
* `Papers.«arxiv-2408.07043».`
  `tendsto_h1SetNorm_expandingInterval_half_zero_of_isConservativeCHSolution`
* `Papers.«arxiv-2408.07043».isConservativeCHSolution_peakonH1`,
  `Papers.«arxiv-2408.07043».tendsto_h1SetNorm_expandingInterval_half_zero_peakonH1`

## Source correspondence

* `preprint.tex`: `Theorem \ref{Decay}` (lines 152–166) and
  peakon traveling waves (`\eqref{CH}`, lines 138–144).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Local `H¹(ℝ)` energy virial functional and its time derivative -/

/-- The `sech²(x / λ_{1/2}(t))`-weighted `H¹(ℝ)` energy functional
`E_ch(t) = ∫ sech²(x / λ_{1/2}(t)) (u² + (u')²)(t, x) dx`. -/
def localH1EnergyVirialFun (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) : ℝ :=
  ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * chEnergyDensity (u t) x

/-- Definitional formula for `Papers.«arxiv-2408.07043».localH1EnergyVirialFun`. -/
theorem localH1EnergyVirialFun_def (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) :
    localH1EnergyVirialFun u t =
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * chEnergyDensity (u t) x := by
  unfold localH1EnergyVirialFun; rfl

private lemma hasDerivAt_integral_sechSqWeight_mul_chEnergyDensity
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u)
    {t : ℝ} (ht : 1 < t) :
    let lam : ℝ := scaleLambda (1 / 2) t
    HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, sechSqWeight (x / lam) * chEnergyDensity (u s) x)
      (lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x) t := by
  intro lam
  obtain ⟨hw, _⟩ := (isConservativeCHSolution_iff u).mp hc
  have hu_cont : ContinuousOn u (Ici 0) :=
    (isWeakBFamilySolution_def 2 u).mp ((isWeakCHSolution_iff u).mp hw) |>.1
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlam_pos : 0 < lam := scaleLambda_pos (1 / 2) ht
  let w (x : ℝ) : ℝ := sechSqWeight (x / lam)
  let w' (x : ℝ) : ℝ := lam⁻¹ * sechSqWeightDeriv (x / lam)
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (w' x) x := fun x ↦ by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / lam) lam⁻¹ x := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const lam⁻¹
    refine ((hasDerivAt_sechSqWeight (x / lam)).comp x hdiv).congr_deriv ?_
    dsimp only [w']; ring
  have hsec_der_cont : Continuous sechSqWeightDeriv :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sechSqWeightDeriv x).continuousAt
  have hw'_cont : Continuous w' :=
    continuous_const.mul (hsec_der_cont.comp (continuous_id.div_const _))
  have hw_bd : ∀ x : ℝ, |w x| ≤ 1 := fun x ↦ by
    dsimp only [w]
    rw [abs_of_nonneg (sechSqWeight_pos _).le]
    exact sechSqWeight_le_one _
  have hw'_bd : ∀ x : ℝ, |w' x| ≤ lam⁻¹ * 2 := fun x ↦ by
    dsimp only [w']
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sechSqWeightDeriv_le _).trans (by nlinarith [sechSqWeight_le_one (x / lam)]))
      (inv_nonneg.mpr hlam_pos.le)
  let g (r : ℝ) : ℝ := ∫ x : ℝ, w' x * chEnergyFlux (u r) x
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_integral_mul_chEnergyFlux hu_cont hw'_cont.aestronglyMeasurable hw'_bd
  have hftc : HasDerivAt (fun r : ℝ ↦ ∫ s in t..r, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      ((hg_cont.mono fun _ hx ↦ mem_Ici.mpr (mem_Ioo.mp hx).1.le).stronglyMeasurableAtFilter
        (isOpen_Ioo (a := 0) (b := t + 1)) t (by simp [ht0]))
      (hg_cont.continuousAt (Ici_mem_nhds ht0))
  have hev : (fun r : ℝ ↦ ∫ x : ℝ, w x * chEnergyDensity (u r) x) =ᶠ[𝓝 t]
      fun r : ℝ ↦ (∫ x : ℝ, w x * chEnergyDensity (u t) x) + ∫ s in t..r, g s := by
    filter_upwards [Ici_mem_nhds ht0] with r hr
    have hsub := integral_mul_chEnergyDensity_sub_eq_of_isConservativeCHSolution
      hc hw_deriv hw'_cont hw_bd hw'_bd ht0.le hr
    dsimp only [g]; linarith
  have hgt : g t = lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x := by
    dsimp only [g, w']
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [← hgt]
  exact (((hasDerivAt_const t (∫ x : ℝ, w x * chEnergyDensity (u t) x)).add hftc).congr_deriv
    (zero_add (g t))).congr_of_eventuallyEq hev

/-- Time derivative of `localH1EnergyVirialFun u` at every `t > 1` for conservative weak
Camassa–Holm solutions. -/
theorem hasDerivAt_localH1EnergyVirialFun {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2}
    (hc : IsConservativeCHSolution u) {t : ℝ} (ht : 1 < t) :
    let lam : ℝ := scaleLambda (1 / 2) t
    let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)
    HasDerivAt (localH1EnergyVirialFun u)
      (-(lam' / lam) *
          (∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x) +
        lam⁻¹ * (∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x)) t := by
  intro lam lam'
  obtain ⟨hw, _⟩ := (isConservativeCHSolution_iff u).mp hc
  have hu_cont : ContinuousOn u (Ici 0) :=
    (isWeakBFamilySolution_def 2 u).mp ((isWeakCHSolution_iff u).mp hw) |>.1
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlam_pos : 0 < lam := scaleLambda_pos (1 / 2) ht
  let a₀ : ℝ := (1 + t) / 2
  have ha₀ : 1 < a₀ := by dsimp only [a₀]; linarith
  have ha₀0 : 0 < a₀ := zero_lt_one.trans ha₀
  have hlog_a₀ : 0 < Real.log a₀ := Real.log_pos ha₀
  let I₀ : Set ℝ := Icc a₀ (t + 1)
  let w (s : ℝ) (x : ℝ) : ℝ := sechSqWeight (x / scaleLambda (1 / 2) s)
  let w' (x : ℝ) : ℝ := -(lam' / lam) * (x / lam) * sechSqWeightDeriv (x / lam)
  let B : ℝ := 2 * (a₀⁻¹ * ((1 / 2 : ℝ) + (Real.log a₀)⁻¹))
  have hB : 0 ≤ B := by positivity
  have hw_pt_d : ∀ (r : ℝ), 1 < r → ∀ (x : ℝ),
      HasDerivAt (fun s ↦ w s x)
        (-(((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
            scaleLambda (1 / 2) r) *
          (x / scaleLambda (1 / 2) r) *
          sechSqWeightDeriv (x / scaleLambda (1 / 2) r)) r := fun r hr x ↦ by
    have hr_lam : 0 < scaleLambda (1 / 2) r := scaleLambda_pos (1 / 2) hr
    let lr' := (r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)
    have hd_arg : HasDerivAt (fun s ↦ x / scaleLambda (1 / 2) s)
        (-(lr' / scaleLambda (1 / 2) r) * (x / scaleLambda (1 / 2) r)) r := by
      refine ((hasDerivAt_const r x).div (hasDerivAt_scaleLambda (1 / 2) hr)
        hr_lam.ne').congr_deriv ?_
      dsimp only [lr']; simp only [zero_mul, zero_sub]; field_simp [hr_lam.ne']
    refine ((hasDerivAt_sechSqWeight (x / scaleLambda (1 / 2) r)).comp r hd_arg).congr_deriv ?_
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
            scaleLambda (1 / 2) r = r⁻¹ * ((1 / 2 : ℝ) - (Real.log r)⁻¹) := by
          rw [scaleLambda_def]
          calc ((r ^ ((1 / 2 : ℝ) - 1) / Real.log r) * ((1 / 2 : ℝ) - 1 / Real.log r)) /
                (r ^ (1 / 2 : ℝ) / Real.log r)
              = (r ^ ((1 / 2 : ℝ) - 1) / r ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) - (Real.log r)⁻¹) := by
                  field_simp [hlog_r_pos.ne']
            _ = r⁻¹ * ((1 / 2 : ℝ) - (Real.log r)⁻¹) := by rw [hpow]
        rw [abs_mul, abs_mul, abs_neg, hratio, abs_mul, abs_of_pos (inv_pos.mpr hr0)]
        have hy_sec :
            |(x / scaleLambda (1 / 2) r) * sechSqWeightDeriv (x / scaleLambda (1 / 2) r)| ≤ 2 := by
          rw [abs_mul]
          calc |x / scaleLambda (1 / 2) r| * |sechSqWeightDeriv (x / scaleLambda (1 / 2) r)|
              ≤ |x / scaleLambda (1 / 2) r| * (2 * sechSqWeight (x / scaleLambda (1 / 2) r)) :=
                mul_le_mul_of_nonneg_left (abs_sechSqWeightDeriv_le _) (abs_nonneg _)
            _ = 2 * |(x / scaleLambda (1 / 2) r) * sechSqWeight (x / scaleLambda (1 / 2) r)| := by
                rw [abs_mul, abs_of_pos (sechSqWeight_pos _)]; ring
            _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (abs_mul_sechSqWeight_le_one _) zero_le_two
            _ = 2 := mul_one 2
        have hcoef_le : r⁻¹ * |(1 / 2 : ℝ) - (Real.log r)⁻¹| ≤
            a₀⁻¹ * ((1 / 2 : ℝ) + (Real.log a₀)⁻¹) := by
          refine mul_le_mul (inv_anti₀ ha₀0 (mem_Icc.mp hr).1) ?_ (abs_nonneg _)
            (inv_nonneg.mpr ha₀0.le)
          calc |(1 / 2 : ℝ) - (Real.log r)⁻¹|
              ≤ |(1 / 2 : ℝ)| + |(Real.log r)⁻¹| := abs_sub _ _
            _ = (1 / 2 : ℝ) + (Real.log r)⁻¹ := by
                rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                  abs_of_pos (inv_pos.mpr hlog_r_pos)]
            _ ≤ (1 / 2 : ℝ) + (Real.log a₀)⁻¹ := by
                gcongr
        calc r⁻¹ * |(1 / 2 : ℝ) - (Real.log r)⁻¹| *
              |x / scaleLambda (1 / 2) r| * |sechSqWeightDeriv (x / scaleLambda (1 / 2) r)|
            = (r⁻¹ * |(1 / 2 : ℝ) - (Real.log r)⁻¹|) *
                |(x / scaleLambda (1 / 2) r) * sechSqWeightDeriv (x / scaleLambda (1 / 2) r)| := by
                rw [abs_mul]; ring
          _ ≤ (a₀⁻¹ * ((1 / 2 : ℝ) + (Real.log a₀)⁻¹)) * 2 :=
                mul_le_mul hcoef_le hy_sec (by positivity) (by positivity)
          _ = B := by dsimp only [B]; ring)
      (convex_Icc a₀ (t + 1)) ht_mem hs
    simpa only [Real.norm_eq_abs] using hmv
  have hI₀_nhds : ∀ᶠ h : ℝ in 𝓝[≠] 0, t + h ∈ I₀ := by
    have hadd : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
    have h1 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), t + h ∈ Ioo a₀ (t + 1) :=
      hadd.preimage_mem_nhds
        (by simpa only [add_zero] using
          (Ioo_mem_nhds (by dsimp only [a₀]; linarith) (by linarith) : Ioo a₀ (t + 1) ∈ 𝓝 t))
    exact (h1.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ Ioo_subset_Icc_self h
  let T1 (h : ℝ) : ℝ := ∫ x : ℝ, (h⁻¹ * (w (t + h) x - w t x)) * chEnergyDensity (u t) x
  let T2 (h : ℝ) : ℝ :=
    ∫ x : ℝ,
      (h⁻¹ * (w (t + h) x - w t x)) * (chEnergyDensity (u (t + h)) x - chEnergyDensity (u t) x)
  let T3 (h : ℝ) : ℝ :=
    h⁻¹ * ((∫ x : ℝ, w t x * chEnergyDensity (u (t + h)) x) -
      ∫ x : ℝ, w t x * chEnergyDensity (u t) x)
  have hT1 : Tendsto T1 (𝓝[≠] 0)
      (𝓝 (-(lam' / lam) * ∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) *
        chEnergyDensity (u t) x)) := by
    have hrw : (-(lam' / lam) * ∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) *
          chEnergyDensity (u t) x) =
        ∫ x : ℝ, w' x * chEnergyDensity (u t) x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [w']; ring)
    rw [hrw]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ B * chEnergyDensity (u t) x)
      (.of_forall fun h ↦ (((continuous_sechSqWeight.comp (continuous_id.div_const _)).sub
        (continuous_sechSqWeight.comp (continuous_id.div_const _))).const_mul h⁻¹
          |>.aestronglyMeasurable.mul (integrable_chEnergyDensity (u t)).aestronglyMeasurable))
      ?_ ((integrable_chEnergyDensity (u t)).const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin, hI₀_nhds] with h hh hmem
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
        abs_of_nonneg (chEnergyDensity_nonneg _ _)]
      have hq : |h|⁻¹ * |w (t + h) x - w t x| ≤ B := by
        calc |h|⁻¹ * |w (t + h) x - w t x|
            ≤ |h|⁻¹ * (B * |(t + h) - t|) :=
              mul_le_mul_of_nonneg_left (hw_lip (t + h) hmem x) (inv_nonneg.mpr (abs_nonneg _))
          _ = B := by rw [add_sub_cancel_left]; field_simp [abs_ne_zero.mpr hh]
      exact mul_le_mul_of_nonneg_right hq (chEnergyDensity_nonneg _ _)
    · refine .of_forall fun x ↦ ?_
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp (hw_pt_d t ht x)).mul_const
        (chEnergyDensity (u t) x)
      refine hsl.congr fun h ↦ ?_
      rw [smul_eq_mul]
  have hT2 : Tendsto T2 (𝓝[≠] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun h : ℝ ↦ B * (2 * (‖u (t + h)‖ + ‖u t‖) * ‖u (t + h) - u t‖))
        (𝓝[≠] 0) (𝓝 0) := by
      have hadd_cont : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
      have hu_at : ContinuousAt u t :=
        (hu_cont t (mem_Ici.mpr ht0.le)).continuousAt (Ici_mem_nhds ht0)
      have hct : ContinuousAt (fun h : ℝ ↦ u (t + h)) 0 :=
        (by simpa only [add_zero] using hu_at : ContinuousAt u (t + 0)).comp hadd_cont
      have hc : ContinuousAt
          (fun h : ℝ ↦ B * (2 * (‖u (t + h)‖ + ‖u t‖) * ‖u (t + h) - u t‖)) 0 :=
        continuousAt_const.mul ((continuousAt_const.mul (hct.norm.add continuousAt_const)).mul
          (hct.sub continuousAt_const).norm)
      simpa only [add_zero, sub_self, norm_zero, mul_zero] using hc.tendsto.mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin, hI₀_nhds] with h hh hmem
    rw [Real.norm_eq_abs]
    have hi_diff := (integrable_chEnergyDensity (u (t + h))).sub (integrable_chEnergyDensity (u t))
    have hi_prod : Integrable (fun x : ℝ ↦
        (h⁻¹ * (w (t + h) x - w t x)) * (chEnergyDensity (u (t + h)) x - chEnergyDensity (u t) x))
        volume :=
      hi_diff.bdd_mul (c := B)
        (((continuous_sechSqWeight.comp (continuous_id.div_const _)).sub
          (continuous_sechSqWeight.comp (continuous_id.div_const _))).const_mul h⁻¹
            |>.aestronglyMeasurable)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_inv]
          calc |h|⁻¹ * |w (t + h) x - w t x|
              ≤ |h|⁻¹ * (B * |(t + h) - t|) :=
                mul_le_mul_of_nonneg_left (hw_lip (t + h) hmem x) (inv_nonneg.mpr (abs_nonneg _))
            _ = B := by rw [add_sub_cancel_left]; field_simp [abs_ne_zero.mpr hh])
    have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun x : ℝ ↦ (h⁻¹ * (w (t + h) x - w t x)) *
        (chEnergyDensity (u (t + h)) x - chEnergyDensity (u t) x))
    simp only [Real.norm_eq_abs] at h0
    calc |T2 h| ≤ ∫ x : ℝ, |(h⁻¹ * (w (t + h) x - w t x)) *
            (chEnergyDensity (u (t + h)) x - chEnergyDensity (u t) x)| := h0
      _ ≤ ∫ x : ℝ, B * |chEnergyDensity (u (t + h)) x - chEnergyDensity (u t) x| := by
          refine integral_mono hi_prod.abs (hi_diff.abs.const_mul B) fun x ↦ ?_
          dsimp only; rw [abs_mul, abs_mul, abs_inv]
          have hq : |h|⁻¹ * |w (t + h) x - w t x| ≤ B := by
            calc |h|⁻¹ * |w (t + h) x - w t x|
                ≤ |h|⁻¹ * (B * |(t + h) - t|) :=
                  mul_le_mul_of_nonneg_left (hw_lip (t + h) hmem x) (inv_nonneg.mpr (abs_nonneg _))
              _ = B := by rw [add_sub_cancel_left]; field_simp [abs_ne_zero.mpr hh]
          exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      _ = B * ∫ x : ℝ, |chEnergyDensity (u (t + h)) x - chEnergyDensity (u t) x| :=
          integral_const_mul _ _
      _ ≤ B * (2 * (‖u (t + h)‖ + ‖u t‖) * ‖u (t + h) - u t‖) :=
          mul_le_mul_of_nonneg_left (integral_abs_chEnergyDensity_sub_le _ _) hB
  have hT3 : Tendsto T3 (𝓝[≠] 0)
      (𝓝 (lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x)) := by
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp
      (hasDerivAt_integral_sechSqWeight_mul_chEnergyDensity hc ht)
    refine hsl.congr fun h ↦ ?_
    dsimp only [T3, w, lam]; rw [smul_eq_mul]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsum : Tendsto (fun h : ℝ ↦ T1 h + T2 h + T3 h) (𝓝[≠] 0)
      (𝓝 ((-(lam' / lam) * ∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) *
          chEnergyDensity (u t) x) + 0 +
        lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x)) :=
    (hT1.add hT2).add hT3
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hi_w1 (s : ℝ) : Integrable (fun x : ℝ ↦ w s x * chEnergyDensity (u s) x) volume :=
    (integrable_chEnergyDensity (u s)).bdd_mul
      (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  have hi_wt1 : Integrable (fun x : ℝ ↦ w t x * chEnergyDensity (u (t + h)) x) volume :=
    (integrable_chEnergyDensity (u (t + h))).bdd_mul
      (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  have hT1_eq : T1 h = ∫ x : ℝ, h⁻¹ * (w (t + h) x * chEnergyDensity (u t) x -
      w t x * chEnergyDensity (u t) x) :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hT2_eq : T2 h = ∫ x : ℝ, h⁻¹ * (w (t + h) x * chEnergyDensity (u (t + h)) x -
      w (t + h) x * chEnergyDensity (u t) x - w t x * chEnergyDensity (u (t + h)) x +
      w t x * chEnergyDensity (u t) x) :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hT3_eq : T3 h = ∫ x : ℝ, h⁻¹ * (w t x * chEnergyDensity (u (t + h)) x -
      w t x * chEnergyDensity (u t) x) := by
    dsimp only [T3]
    rw [← integral_sub hi_wt1 (hi_w1 t), ← integral_const_mul]
  have hi_lhs : Integrable (fun x : ℝ ↦ h⁻¹ * (w (t + h) x * chEnergyDensity (u (t + h)) x -
      w t x * chEnergyDensity (u t) x)) volume :=
    ((hi_w1 (t + h)).sub (hi_w1 t)).const_mul h⁻¹
  have hi_t1 : Integrable (fun x : ℝ ↦ h⁻¹ * (w (t + h) x * chEnergyDensity (u t) x -
      w t x * chEnergyDensity (u t) x)) volume := by
    have hw_ut (s : ℝ) : Integrable (fun x : ℝ ↦ w s x * chEnergyDensity (u t) x) volume :=
      (integrable_chEnergyDensity (u t)).bdd_mul
        (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    exact ((hw_ut (t + h)).sub (hw_ut t)).const_mul h⁻¹
  have hi_t3 : Integrable (fun x : ℝ ↦ h⁻¹ * (w t x * chEnergyDensity (u (t + h)) x -
      w t x * chEnergyDensity (u t) x)) volume :=
    (hi_wt1.sub (hi_w1 t)).const_mul h⁻¹
  have hi_t2 : Integrable (fun x : ℝ ↦ h⁻¹ * (w (t + h) x * chEnergyDensity (u (t + h)) x -
      w (t + h) x * chEnergyDensity (u t) x - w t x * chEnergyDensity (u (t + h)) x +
      w t x * chEnergyDensity (u t) x)) volume := by
    refine (hi_lhs.sub (hi_t1.add hi_t3)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hi_t12 : Integrable (fun x : ℝ ↦
      h⁻¹ * (w (t + h) x * chEnergyDensity (u t) x - w t x * chEnergyDensity (u t) x) +
      h⁻¹ * (w (t + h) x * chEnergyDensity (u (t + h)) x -
        w (t + h) x * chEnergyDensity (u t) x - w t x * chEnergyDensity (u (t + h)) x +
        w t x * chEnergyDensity (u t) x)) volume := hi_t1.add hi_t2
  dsimp only [localH1EnergyVirialFun]
  rw [hT1_eq, hT2_eq, hT3_eq, smul_eq_mul, ← integral_sub (hi_w1 (t + h)) (hi_w1 t),
    ← integral_const_mul, ← integral_add hi_t1 hi_t2, ← integral_add hi_t12 hi_t3]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-! ### Derivative bound and `Theorem \ref{Decay}` -/

private lemma sechSqWeight_tail_bound {y t : ℝ} (ht10 : 10 ≤ t) (hy : Real.sqrt t ≤ |y|) :
    2 * |y| * sechSqWeight y ≤ 2048 * t ^ (-2 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hsqrt_ge : 3 ≤ Real.sqrt t := by
    have h3 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact (Real.sqrt_sq (by norm_num)).symm
    rw [h3]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy_gt : 1 < |y| := by linarith
  have hsec_le : sechSqWeight y ≤ 4 * Real.exp (-2 * |y|) := by
    rw [sechSqWeight_def]
    have hcosh : (1 / 2 : ℝ) * Real.exp |y| ≤ Real.cosh y := by
      rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0, Real.cosh_eq]
        linarith [Real.exp_pos (-y)]
      · rw [abs_of_nonpos hy0, Real.cosh_eq]
        linarith [Real.exp_pos y]
    have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
    have hinv : (Real.cosh y)⁻¹ ≤ 2 * Real.exp (-|y|) := by
      rw [Real.exp_neg]
      have h1 : (Real.cosh y)⁻¹ ≤ ((1 / 2 : ℝ) * Real.exp |y|)⁻¹ :=
        inv_anti₀ (by positivity) hcosh
      calc (Real.cosh y)⁻¹ ≤ ((1 / 2 : ℝ) * Real.exp |y|)⁻¹ := h1
        _ = 2 * (Real.exp |y|)⁻¹ := by field_simp [(Real.exp_pos |y|).ne']
    calc (Real.cosh y)⁻¹ ^ 2 ≤ (2 * Real.exp (-|y|)) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hcosh_pos.le) hinv 2
      _ = 4 * Real.exp (-2 * |y|) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hy_exp : |y| * Real.exp (-|y|) ≤ 1 := by
    rw [Real.exp_neg]
    have h1 : |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
    calc |y| * (Real.exp |y|)⁻¹ ≤ Real.exp |y| * (Real.exp |y|)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hexp_sqrt : Real.exp (-|y|) ≤ 256 * t ^ (-2 : ℝ) := by
    let s : ℝ := Real.sqrt t / 4
    have hs_pos : 0 < s := by positivity
    have hs_le : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have h4s : Real.exp (Real.sqrt t) = (Real.exp s) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [s]; ring
    have hs4 : s ^ 4 = t ^ 2 / 256 := by
      dsimp only [s]
      rw [div_pow, show (4 : ℝ) ^ 4 = 256 by norm_num,
        show (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 by ring, Real.sq_sqrt ht0.le]
    have hexp_ge : t ^ 2 / 256 ≤ Real.exp (Real.sqrt t) := by
      rw [h4s, ← hs4]; exact pow_le_pow_left₀ hs_pos.le hs_le 4
    have hexp_mono : Real.exp (-|y|) ≤ (Real.exp (Real.sqrt t))⁻¹ := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.rpow_neg ht0.le, Real.rpow_two]
    calc Real.exp (-|y|) ≤ (Real.exp (Real.sqrt t))⁻¹ := hexp_mono
      _ ≤ (t ^ 2 / 256)⁻¹ := inv_anti₀ (by positivity) hexp_ge
      _ = 256 * (t ^ 2)⁻¹ := by field_simp
  rw [Real.rpow_neg ht0.le, Real.rpow_two] at hexp_sqrt ⊢
  calc 2 * |y| * sechSqWeight y
      ≤ 2 * |y| * (4 * Real.exp (-2 * |y|)) :=
        mul_le_mul_of_nonneg_left hsec_le (by positivity)
    _ = 8 * (|y| * Real.exp (-|y|)) * Real.exp (-|y|) := by
        rw [show -2 * |y| = -|y| + -|y| by ring, Real.exp_add]; ring
    _ ≤ 8 * 1 * (256 * (t ^ 2)⁻¹) := by
        gcongr
    _ = 2048 * (t ^ 2)⁻¹ := by ring

/-- Derivative bound for `localH1EnergyVirialFun u` on `[T₀, ∞)` (`T₀ ≥ 10`):
`|E_ch'(t)| ≤ 2048 ‖u(0)‖² t⁻³ + (2 + 10 ‖h1ToLInftyL‖ ‖u(0)‖) (λ_{1/2}(t))⁻¹ E_ch(t)`. -/
theorem abs_deriv_localH1EnergyVirialFun_le
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u) :
    ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∃ E' : ℝ → ℝ, ∀ t ∈ Ici T₀,
      HasDerivAt (localH1EnergyVirialFun u) (E' t) t ∧
      |E' t| ≤ 2048 * ‖u 0‖ ^ 2 * t ^ (-3 : ℝ) +
        (2 + 10 * ‖h1ToLInftyL‖ * ‖u 0‖) * (scaleLambda (1 / 2) t)⁻¹ *
          localH1EnergyVirialFun u t := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_scaleLambda_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 4)
  let E' : ℝ → ℝ := fun t ↦
    let lam : ℝ := scaleLambda (1 / 2) t;
    let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t);
    -(lam' / lam) * (∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x) +
      lam⁻¹ * (∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x)
  refine ⟨max 10 T₁, le_max_left 10 T₁, E', fun t ht ↦ ?_⟩
  have ht10 : 10 ≤ t := (le_max_left 10 T₁).trans (mem_Ici.mp ht)
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10
  have hlog_pos : 0 < Real.log t := by linarith
  have hlam4 : 4 ≤ scaleLambda (1 / 2) t := hT₁ t ((le_max_right 10 T₁).trans (mem_Ici.mp ht))
  have hlam_pos : 0 < scaleLambda (1 / 2) t := by linarith
  refine ⟨hasDerivAt_localH1EnergyVirialFun hc ht1, ?_⟩
  let lam : ℝ := scaleLambda (1 / 2) t
  let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)
  have hnorm_t : ‖u t‖ = ‖u 0‖ := norm_eq_of_isConservativeCHSolution hc ht0.le
  have hsc_cont : Continuous (fun x : ℝ ↦ sechSqWeight (x / lam)) :=
    continuous_sechSqWeight.comp (continuous_id.div_const _)
  have hsec_der_cont : Continuous sechSqWeightDeriv :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sechSqWeightDeriv x).continuousAt
  have hi_E : Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * chEnergyDensity (u t) x) volume :=
    (integrable_chEnergyDensity (u t)).bdd_mul hsc_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  -- Term 1: -(lam' / lam) * ∫ (x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x
  have hratio_bd : |-(lam' / lam)| ≤ t⁻¹ := by
    have hpow : t ^ ((1 / 2 : ℝ) - 1) / t ^ (1 / 2 : ℝ) = t⁻¹ := by
      rw [← Real.rpow_sub ht0]; ring_nf; exact Real.rpow_neg_one t
    have hratio : lam' / lam = t⁻¹ * ((1 / 2 : ℝ) - (Real.log t)⁻¹) := by
      dsimp only [lam, lam']
      rw [scaleLambda_def]
      calc ((t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)) /
            (t ^ (1 / 2 : ℝ) / Real.log t)
          = (t ^ ((1 / 2 : ℝ) - 1) / t ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) - (Real.log t)⁻¹) := by
              field_simp [hlog_pos.ne']
        _ = t⁻¹ * ((1 / 2 : ℝ) - (Real.log t)⁻¹) := by rw [hpow]
    rw [abs_neg, hratio, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    have hsub_le : |(1 / 2 : ℝ) - (Real.log t)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by
        have hinv : (Real.log t)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hlog2.le
        linarith)]
      have hinv_pos : 0 < (Real.log t)⁻¹ := inv_pos.mpr hlog_pos
      linarith
    exact mul_le_of_le_one_right (inv_nonneg.mpr ht0.le) hsub_le
  have hlam_le_sqrt : lam ≤ Real.sqrt t := by
    dsimp only [lam]
    rw [scaleLambda_def, Real.sqrt_eq_rpow]
    exact div_le_self (Real.rpow_nonneg ht0.le _) (by linarith)
  have hterm1 : |-(lam' / lam) *
        ∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x| ≤
      2048 * ‖u 0‖ ^ 2 * t ^ (-3 : ℝ) + 2 * lam⁻¹ * localH1EnergyVirialFun u t := by
    let g₁ (x : ℝ) : ℝ :=
      (2048 * t ^ (-2 : ℝ)) * chEnergyDensity (u t) x +
        (2 * t * lam⁻¹) * (sechSqWeight (x / lam) * chEnergyDensity (u t) x)
    have hg₁_int : Integrable g₁ volume :=
      ((integrable_chEnergyDensity (u t)).const_mul _).add (hi_E.const_mul _)
    have hi_lhs : Integrable
        (fun x : ℝ ↦ (x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x) volume := by
      refine ((integrable_chEnergyDensity (u t)).const_mul 2).mono'
        (((continuous_id.div_const _).mul
          (hsec_der_cont.comp (continuous_id.div_const _))).aestronglyMeasurable.mul
          (integrable_chEnergyDensity (u t)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (chEnergyDensity_nonneg _ _)]
      have hy2 : |x / lam| * |sechSqWeightDeriv (x / lam)| ≤ 2 := by
        calc |x / lam| * |sechSqWeightDeriv (x / lam)|
            ≤ |x / lam| * (2 * sechSqWeight (x / lam)) :=
              mul_le_mul_of_nonneg_left (abs_sechSqWeightDeriv_le _) (abs_nonneg _)
          _ = 2 * |(x / lam) * sechSqWeight (x / lam)| := by
              rw [abs_mul, abs_of_pos (sechSqWeight_pos _)]; ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (abs_mul_sechSqWeight_le_one _) zero_le_two
          _ = 2 := mul_one 2
      exact mul_le_mul_of_nonneg_right hy2 (chEnergyDensity_nonneg _ _)
    have hpt1 : ∀ x : ℝ,
        |(x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x| ≤ g₁ x := fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (chEnergyDensity_nonneg _ _)]
      have hsec : |x / lam| * |sechSqWeightDeriv (x / lam)| ≤
          2 * |x / lam| * sechSqWeight (x / lam) := by
        calc |x / lam| * |sechSqWeightDeriv (x / lam)|
            ≤ |x / lam| * (2 * sechSqWeight (x / lam)) :=
              mul_le_mul_of_nonneg_left (abs_sechSqWeightDeriv_le _) (abs_nonneg _)
          _ = 2 * |x / lam| * sechSqWeight (x / lam) := by ring
      by_cases hxt : |x| ≤ t
      · have hle_in : 2 * |x / lam| * sechSqWeight (x / lam) ≤
            (2 * t * lam⁻¹) * sechSqWeight (x / lam) := by
          rw [abs_div, abs_of_pos hlam_pos, div_eq_mul_inv]
          have h1 : 2 * (|x| * lam⁻¹) ≤ 2 * (t * lam⁻¹) := by gcongr
          calc 2 * (|x| * lam⁻¹) * sechSqWeight (x / lam)
              ≤ (2 * (t * lam⁻¹)) * sechSqWeight (x / lam) :=
                mul_le_mul_of_nonneg_right h1 (sechSqWeight_pos _).le
            _ = (2 * t * lam⁻¹) * sechSqWeight (x / lam) := by ring
        dsimp only [g₁]
        have hpos1 : 0 ≤ (2048 * t ^ (-2 : ℝ)) * chEnergyDensity (u t) x :=
          mul_nonneg (by positivity) (chEnergyDensity_nonneg _ _)
        nlinarith [chEnergyDensity_nonneg (u t) x, hsec, hle_in]
      · push Not at hxt
        have hsqrt_le_y : Real.sqrt t ≤ |x / lam| := by
          rw [abs_div, abs_of_pos hlam_pos, le_div_iff₀ hlam_pos]
          have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
          have hmul : Real.sqrt t * lam ≤ Real.sqrt t * Real.sqrt t :=
            mul_le_mul_of_nonneg_left hlam_le_sqrt (Real.sqrt_nonneg _)
          linarith
        have htail := sechSqWeight_tail_bound ht10 hsqrt_le_y
        dsimp only [g₁]
        have hpos2 : 0 ≤ (2 * t * lam⁻¹) * (sechSqWeight (x / lam) * chEnergyDensity (u t) x) :=
          mul_nonneg (by positivity)
            (mul_nonneg (sechSqWeight_pos _).le (chEnergyDensity_nonneg _ _))
        nlinarith [chEnergyDensity_nonneg (u t) x, hsec, htail]
    have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun x : ℝ ↦ (x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x)
    simp only [Real.norm_eq_abs] at h0
    have hint_g1 : ∫ x : ℝ, g₁ x =
        2048 * ‖u 0‖ ^ 2 * t ^ (-2 : ℝ) + (2 * t * lam⁻¹) * localH1EnergyVirialFun u t := by
      dsimp only [g₁]
      rw [integral_add ((integrable_chEnergyDensity (u t)).const_mul _) (hi_E.const_mul _),
        integral_const_mul, integral_const_mul, integral_chEnergyDensity, hnorm_t,
        localH1EnergyVirialFun_def]
      dsimp only [lam]; ring
    rw [abs_mul]
    calc |-(lam' / lam)| *
          |∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * chEnergyDensity (u t) x|
        ≤ t⁻¹ * ∫ x : ℝ, g₁ x :=
          mul_le_mul hratio_bd (h0.trans (integral_mono hi_lhs.abs hg₁_int hpt1))
            (abs_nonneg _) (inv_nonneg.mpr ht0.le)
      _ = t⁻¹ * (2048 * ‖u 0‖ ^ 2 * t ^ (-2 : ℝ) +
            (2 * t * lam⁻¹) * localH1EnergyVirialFun u t) := by rw [hint_g1]
      _ = 2048 * ‖u 0‖ ^ 2 * t ^ (-3 : ℝ) + 2 * lam⁻¹ * localH1EnergyVirialFun u t := by
          have ht_pow : t⁻¹ * t ^ (-2 : ℝ) = t ^ (-3 : ℝ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
          calc t⁻¹ * (2048 * ‖u 0‖ ^ 2 * t ^ (-2 : ℝ) +
                (2 * t * lam⁻¹) * localH1EnergyVirialFun u t)
              = 2048 * ‖u 0‖ ^ 2 * (t⁻¹ * t ^ (-2 : ℝ)) +
                  (t⁻¹ * t) * (2 * lam⁻¹ * localH1EnergyVirialFun u t) := by ring
            _ = 2048 * ‖u 0‖ ^ 2 * t ^ (-3 : ℝ) + 1 * (2 * lam⁻¹ * localH1EnergyVirialFun u t) := by
                rw [ht_pow, inv_mul_cancel₀ ht0.ne']
            _ = 2048 * ‖u 0‖ ^ 2 * t ^ (-3 : ℝ) + 2 * lam⁻¹ * localH1EnergyVirialFun u t := by ring
  -- Term 2: lam⁻¹ * ∫ sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x
  let M_inf : ℝ := ‖h1ToLInftyL‖ * ‖u 0‖
  have hM_inf_nn : 0 ≤ M_inf := by positivity
  have hterm2 : |lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x| ≤
      (10 * M_inf) * lam⁻¹ * localH1EnergyVirialFun u t := by
    have hi_lhs : Integrable (fun x : ℝ ↦ sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x)
        volume :=
      (integrable_chEnergyFlux (u t)).bdd_mul (c := 2)
        (hsec_der_cont.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sechSqWeightDeriv_le _).trans (by nlinarith [sechSqWeight_le_one (x / lam)]))
    have hi_helm : Integrable
        (fun x : ℝ ↦ sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x) volume :=
      (memLp_one_iff_integrable.mp
        (memLp_helmholtzConv1D_of_integrable (integrable_chEnergyDensity (u t)) le_rfl)).bdd_mul
        hsc_cont.aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hpt2 : ∀ᵐ x ∂volume,
        |sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x| ≤
        (2 * M_inf) * (sechSqWeight (x / lam) * chEnergyDensity (u t) x) +
          (4 * M_inf) * (sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x) := by
      have hbd_top := ae_le_eLpNormEssSup (f := (h1ToLInftyL (u t) : ℝ → ℝ)) (μ := volume)
      filter_upwards [h1ToLInftyL_ae_eq (u t), hbd_top] with x hx_eq hx_top
      have hxu : |h1ValueL (u t) x| ≤ M_inf := by
        have hy' : ENNReal.ofReal |h1ValueL (u t) x| ≤ ‖h1ToLInftyL (u t)‖ₑ := by
          rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ← hx_eq]
          simpa only [Real.eNorm_eq_ofReal_abs] using hx_top
        have htr := ENNReal.toReal_mono eNorm_ne_top hy'
        rw [ENNReal.toReal_ofReal (abs_nonneg _), toReal_eNorm] at htr
        exact htr.trans ((h1ToLInftyL.le_opNorm (u t)).trans (by dsimp only [M_inf]; rw [hnorm_t]))
      have hsec' : |sechSqWeightDeriv (x / lam)| ≤ 2 * sechSqWeight (x / lam) :=
        abs_sechSqWeightDeriv_le _
      have hcd_nn : 0 ≤ helmholtzConv1D (chEnergyDensity (u t)) x :=
        helmholtzConv1D_nonneg (.of_forall (chEnergyDensity_nonneg (u t))) x
      have hpot_le : |bFamilyPotential 2 (u t) x| ≤ helmholtzConv1D (chEnergyDensity (u t)) x := by
        have hnn : 0 ≤ bFamilyPotential 2 (u t) x := by
          rw [bFamilyPotential_def]
          exact helmholtzConv1D_nonneg
            (.of_forall (bFamilyDensity_nonneg (by norm_num) (by norm_num) (u t))) x
        rw [abs_of_nonneg hnn, bFamilyPotential_def, helmholtzConv1D_def, helmholtzConv1D_def]
        refine integral_mono
          ((integrable_bFamilyDensity 2 (u t)).bdd_mul (c := 1 / 2)
            (measurable_helmholtzKernel1D.comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (helmholtzKernel1D_nonneg _)]
              exact helmholtzKernel1D_le_half _))
          ((integrable_chEnergyDensity (u t)).bdd_mul (c := 1 / 2)
            (measurable_helmholtzKernel1D.comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (helmholtzKernel1D_nonneg _)]
              exact helmholtzKernel1D_le_half _)) fun y ↦ ?_
        dsimp only
        refine mul_le_mul_of_nonneg_left ?_ (helmholtzKernel1D_nonneg _)
        rw [bFamilyDensity_def, chEnergyDensity_def]
        nlinarith [sq_nonneg (h1DerivL (u t) y)]
      have hd_le : (h1DerivL (u t) x) ^ 2 ≤ chEnergyDensity (u t) x := by
        rw [chEnergyDensity_def]; linarith [sq_nonneg (h1ValueL (u t) x)]
      have hflux_le : |chEnergyFlux (u t) x| ≤
          M_inf * chEnergyDensity (u t) x +
            2 * M_inf * helmholtzConv1D (chEnergyDensity (u t)) x := by
        rw [chEnergyFlux_def]
        calc |h1ValueL (u t) x * (h1DerivL (u t) x) ^ 2 +
              2 * h1ValueL (u t) x * bFamilyPotential 2 (u t) x|
            ≤ |h1ValueL (u t) x * (h1DerivL (u t) x) ^ 2| +
                |2 * h1ValueL (u t) x * bFamilyPotential 2 (u t) x| := abs_add_le _ _
          _ = |h1ValueL (u t) x| * (h1DerivL (u t) x) ^ 2 +
                2 * |h1ValueL (u t) x| * |bFamilyPotential 2 (u t) x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
                abs_of_nonneg (sq_nonneg (h1DerivL (u t) x))]
          _ ≤ M_inf * chEnergyDensity (u t) x +
                2 * M_inf * helmholtzConv1D (chEnergyDensity (u t)) x := by
              gcongr
      rw [abs_mul]
      calc |sechSqWeightDeriv (x / lam)| * |chEnergyFlux (u t) x|
          ≤ (2 * sechSqWeight (x / lam)) *
              (M_inf * chEnergyDensity (u t) x +
                2 * M_inf * helmholtzConv1D (chEnergyDensity (u t)) x) :=
            mul_le_mul hsec' hflux_le (abs_nonneg _) (mul_nonneg two_pos.le (sechSqWeight_pos _).le)
        _ = (2 * M_inf) * (sechSqWeight (x / lam) * chEnergyDensity (u t) x) +
              (4 * M_inf) *
                (sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x) := by
            ring
    have hhelm_symm : ∫ x : ℝ, sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x ≤
        2 * localH1EnergyVirialFun u t := by
      have hsec_int : Integrable (fun y : ℝ ↦ sechSqWeight (y / lam)) volume :=
        integrable_sechSqWeight.comp_div hlam_pos.ne'
      have hcomm := integral_mul_helmholtzConv1D_eq_of_integrable
        hsec_int (integrable_chEnergyDensity (u t))
      have hconv_meas : AEStronglyMeasurable
          (fun x : ℝ ↦ helmholtzConv1D (fun y : ℝ ↦ sechSqWeight (y / lam)) x) volume :=
        (memLp_helmholtzConv1D_of_integrable hsec_int le_rfl).aestronglyMeasurable
      have hconv_prod_int : Integrable
          (fun x : ℝ ↦ helmholtzConv1D (fun y : ℝ ↦ sechSqWeight (y / lam)) x *
            chEnergyDensity (u t) x) volume :=
        (integrable_chEnergyDensity (u t)).bdd_mul
          (c := (1 / 2 : ℝ) * ∫ y : ℝ, |sechSqWeight (y / lam)|) hconv_meas
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact helmholtzConv1D_le_half_integral_abs hsec_int x)
      rw [hcomm, localH1EnergyVirialFun_def, ← integral_const_mul]
      refine integral_mono hconv_prod_int (hi_E.const_mul 2) fun x ↦ ?_
      dsimp only
      have hker : helmholtzConv1D (fun y : ℝ ↦ sechSqWeight (y / lam)) x ≤
          (lam / (lam - 2)) * sechSqWeight (x / lam) := by
        simpa only [sub_zero] using
          helmholtzConv1D_sechSqWeight_le (by linarith : (2 : ℝ) < lam) 0 x
      have hratio2 : lam / (lam - 2) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hle2 : helmholtzConv1D (fun y : ℝ ↦ sechSqWeight (y / lam)) x ≤
          2 * sechSqWeight (x / lam) :=
        hker.trans (mul_le_mul_of_nonneg_right hratio2 (sechSqWeight_pos _).le)
      calc helmholtzConv1D (fun y : ℝ ↦ sechSqWeight (y / lam)) x * chEnergyDensity (u t) x
          ≤ (2 * sechSqWeight (x / lam)) * chEnergyDensity (u t) x :=
            mul_le_mul_of_nonneg_right hle2 (chEnergyDensity_nonneg _ _)
        _ = 2 * (sechSqWeight (x / lam) * chEnergyDensity (u t) x) := by ring
    have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun x : ℝ ↦ sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x)
    simp only [Real.norm_eq_abs] at h0
    have hsum_int : ∫ x : ℝ, ((2 * M_inf) * (sechSqWeight (x / lam) * chEnergyDensity (u t) x) +
          (4 * M_inf) * (sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x)) =
        (2 * M_inf) * localH1EnergyVirialFun u t +
          (4 * M_inf) *
            ∫ x : ℝ, sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x := by
      have hadd := integral_add (hi_E.const_mul (2 * M_inf)) (hi_helm.const_mul (4 * M_inf))
      rw [hadd, integral_const_mul, integral_const_mul, localH1EnergyVirialFun_def]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc lam⁻¹ * |∫ x : ℝ, sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x|
        ≤ lam⁻¹ * ∫ x : ℝ, |sechSqWeightDeriv (x / lam) * chEnergyFlux (u t) x| :=
          mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hlam_pos.le)
      _ ≤ lam⁻¹ * ∫ x : ℝ, ((2 * M_inf) * (sechSqWeight (x / lam) * chEnergyDensity (u t) x) +
            (4 * M_inf) * (sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x)) :=
          mul_le_mul_of_nonneg_left
            (integral_mono_ae hi_lhs.abs
              ((hi_E.const_mul (2 * M_inf)).add (hi_helm.const_mul (4 * M_inf))) hpt2)
            (inv_nonneg.mpr hlam_pos.le)
      _ = lam⁻¹ * ((2 * M_inf) * localH1EnergyVirialFun u t +
            (4 * M_inf) *
              ∫ x : ℝ, sechSqWeight (x / lam) * helmholtzConv1D (chEnergyDensity (u t)) x) := by
          rw [hsum_int]
      _ ≤ lam⁻¹ * ((2 * M_inf) * localH1EnergyVirialFun u t +
            (4 * M_inf) * (2 * localH1EnergyVirialFun u t)) := by
          gcongr
      _ = (10 * M_inf) * lam⁻¹ * localH1EnergyVirialFun u t := by ring
  dsimp only [E']
  dsimp only [lam, lam', M_inf] at hterm1 hterm2 ⊢
  exact (abs_add_le _ _).trans (by linarith [hterm1, hterm2])

private lemma exists_tendsto_of_hasDerivAt_of_integrableOn {F F' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t ∈ Ici a, HasDerivAt F (F' t) t)
    {B : ℝ → ℝ} (hB_int : IntegrableOn B (Ioi a) volume)
    (hB_bd : ∀ t ∈ Ici a, |F' t| ≤ B t) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) := by
  have hcont : ContinuousOn F (Ici a) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  let q : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (F (t + ((n : ℝ) + 1)⁻¹) - F t)
  have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) (volume.restrict (Ioi a)) := fun n ↦ by
    have hc : ContinuousOn (q n) (Ioi a) := by
      refine continuousOn_const.mul ((hcont.comp (continuousOn_id.add continuousOn_const)
        fun t ht ↦ mem_Ici.mpr <| by
          have ht' := mem_Ioi.mp ht
          have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          change a ≤ t + ((n : ℝ) + 1)⁻¹
          linarith
        ).sub (hcont.mono Ioi_subset_Ici_self))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hq_lim : ∀ᵐ t ∂(volume.restrict (Ioi a)),
      Tendsto (fun n : ℕ ↦ q n t) atTop (𝓝 (F' t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        .of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp (hd t (mem_Ioi.mp ht).le)).comp hinv
    refine hsl.congr fun n ↦ ?_
    dsimp only [Function.comp_def, q]
    rw [inv_inv, smul_eq_mul]
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hq_meas hq_lim
  have hF'_int : IntegrableOn F' (Ioi a) volume := by
    refine hB_int.mono' hF'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hB_bd t (mem_Ioi.mp ht).le
  have htail : IntegrableOn F' (Ioi (a + 1)) volume :=
    hF'_int.mono_set (Ioi_subset_Ioi (by linarith))
  have hlim_int : Tendsto (fun b : ℝ ↦ ∫ r in (a + 1)..b, F' r) atTop
      (𝓝 (∫ r in Ioi (a + 1), F' r)) :=
    intervalIntegral_tendsto_integral_Ioi (a + 1) htail tendsto_id
  refine ⟨F (a + 1) + ∫ r in Ioi (a + 1), F' r, ?_⟩
  have hev : ∀ᶠ b : ℝ in atTop, F b = F (a + 1) + ∫ r in (a + 1)..b, F' r := by
    filter_upwards [eventually_ge_atTop (a + 1)] with b hb
    have hii : IntervalIntegrable F' volume (a + 1) b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        (htail.mono_set Ioc_subset_Ioi_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a + 1) (b := b)
      (fun r hr ↦ hd r (mem_Ici.mpr <| by
        have hr' := mem_Icc.mp (Set.uIcc_of_le hb ▸ hr)
        linarith [hr'.1])) hii
    linarith
  exact (tendsto_const_nhds.add hlim_int).congr' (hev.mono fun _ h ↦ h.symm)

/-- Sharp limit vanishing of `localH1EnergyVirialFun u`:
`∫ sech²(x / λ_{1/2}(t)) (u² + (u')²)(t, x) dx → 0` as `t → ∞`. -/
theorem tendsto_localH1EnergyVirialFun_zero
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C) :
    Tendsto (localH1EnergyVirialFun u) atTop (𝓝 0) := by
  obtain ⟨hw, _⟩ := (isConservativeCHSolution_iff u).mp hc
  have hwb : IsWeakBFamilySolution 2 u := (isWeakCHSolution_iff u).mp hw
  obtain ⟨T₀, hT₀_10, E', hE'⟩ := abs_deriv_localH1EnergyVirialFun_le hc
  have hT₀_1 : 1 < T₀ := by linarith
  have hT₀_0 : 0 < T₀ := by linarith
  let B : ℝ → ℝ := fun t ↦ 2048 * ‖u 0‖ ^ 2 * t ^ (-3 : ℝ) +
    (2 + 10 * ‖h1ToLInftyL‖ * ‖u 0‖) * (scaleLambda (1 / 2) t)⁻¹ * localH1EnergyVirialFun u t
  have hB_int : IntegrableOn B (Ioi T₀) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ (2048 * ‖u 0‖ ^ 2) * t ^ (-3 : ℝ)) (Ioi T₀) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT₀_0).const_mul _
    have h2 : IntegrableOn (fun t : ℝ ↦ (2 + 10 * ‖h1ToLInftyL‖ * ‖u 0‖) *
        ((scaleLambda (1 / 2) t)⁻¹ * localH1EnergyVirialFun u t)) (Ioi T₀) volume := by
      have hw_int := integrableOn_inv_scaleLambda_half_sechSqWeight_h1_sq
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) hwb hu1 hbd hT₀_1
      refine (hw_int.const_mul (2 + 10 * ‖h1ToLInftyL‖ * ‖u 0‖)).congr (.of_forall fun t ↦ ?_)
      dsimp only [localH1EnergyVirialFun]
      exact congr_arg _ (congr_arg _ (integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [chEnergyDensity_def (u t) x])))
    exact (h1.add h2).congr (.of_forall fun t ↦ by dsimp only [Pi.add_apply, B]; ring)
  obtain ⟨L, hE_lim⟩ := exists_tendsto_of_hasDerivAt_of_integrableOn
    (fun t ht ↦ (hE' t ht).1) hB_int (fun t ht ↦ (hE' t ht).2)
  have hliminf := (liminf_sechSqWeight_scaleLambda_half_h1_sq_eq_zero
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) hwb hu1 hbd).2
  have hliminf' : liminf (localH1EnergyVirialFun u) atTop = 0 := by
    have heq : localH1EnergyVirialFun u = fun t : ℝ ↦
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
          ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2) := by
      ext t; rw [localH1EnergyVirialFun_def]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [chEnergyDensity_def (u t) x])
    rwa [heq]
  have hL0 : L = 0 := (hE_lim.liminf_eq).symm.trans hliminf'
  rwa [hL0] at hE_lim

/-- `Theorem \ref{Decay}` (`preprint.tex` lines 152–166): for any conservative global weak `H¹(ℝ)`
solution `u ∈ C([0, ∞); H¹(ℝ))` of the Camassa–Holm equation (`b = 2`) with uniformly
`L¹(ℝ)`-bounded `u(t)`,
`lim_{t → ∞} ‖u(t)‖_{H¹(Λ_{1/2}(t))} = 0`. -/
theorem tendsto_h1SetNorm_expandingInterval_half_zero_of_isConservativeCHSolution
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hc : IsConservativeCHSolution u)
    (hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (u t) : ℝ → ℝ) volume)
    (hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (u t) x| ≤ C) :
    Tendsto (fun t : ℝ ↦ h1SetNorm (expandingInterval (1 / 2) t) (u t)) atTop (𝓝 0) := by
  have hE0 := tendsto_localH1EnergyVirialFun_zero hc hu1 hbd
  have hsec1 : 0 < sechSqWeight 1 := sechSqWeight_pos 1
  have hsq_lim : Tendsto (fun t : ℝ ↦ h1SetNormSq (expandingInterval (1 / 2) t) (u t))
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun t ↦ h1SetNormSq_nonneg _ _) ?_
      (by simpa only [mul_zero] using hE0.const_mul (sechSqWeight 1)⁻¹)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have hlam_pos : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
    have hw_bd : ∀ x ∈ Ioo (-scaleLambda (1 / 2) t) (scaleLambda (1 / 2) t),
        sechSqWeight 1 ≤ sechSqWeight (x / scaleLambda (1 / 2) t) := fun x hx ↦ by
      rw [mem_Ioo] at hx
      rw [sechSqWeight_def, sechSqWeight_def]
      have habs : |x / scaleLambda (1 / 2) t| ≤ 1 := by
        rw [abs_div, abs_of_pos hlam_pos, div_le_one hlam_pos, abs_le]
        exact ⟨hx.1.le, hx.2.le⟩
      have hcosh_le : Real.cosh (x / scaleLambda (1 / 2) t) ≤ Real.cosh 1 := by
        have hy_b := abs_le.mp habs
        have h1 : Real.exp (-1) ≤ Real.exp (x / scaleLambda (1 / 2) t) :=
          Real.exp_le_exp.mpr hy_b.1
        have h2 : Real.exp (x / scaleLambda (1 / 2) t) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr hy_b.2
        have hprod : 0 ≤ (Real.exp 1 - Real.exp (x / scaleLambda (1 / 2) t)) *
            (Real.exp (x / scaleLambda (1 / 2) t) - Real.exp (-1)) :=
          mul_nonneg (by linarith) (by linarith)
        have he1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
        have hey : Real.exp (x / scaleLambda (1 / 2) t) *
            Real.exp (-(x / scaleLambda (1 / 2) t)) = 1 := by rw [← Real.exp_add]; simp
        have hsum_le : Real.exp (x / scaleLambda (1 / 2) t) +
            Real.exp (-(x / scaleLambda (1 / 2) t)) ≤ Real.exp 1 + Real.exp (-1) := by
          have hpos : 0 < Real.exp (x / scaleLambda (1 / 2) t) := Real.exp_pos _
          have hmul : (Real.exp (x / scaleLambda (1 / 2) t) +
              Real.exp (-(x / scaleLambda (1 / 2) t))) * Real.exp (x / scaleLambda (1 / 2) t) ≤
              (Real.exp 1 + Real.exp (-1)) * Real.exp (x / scaleLambda (1 / 2) t) := by
            nlinarith
          exact le_of_mul_le_mul_right hmul hpos
        rw [Real.cosh_eq, Real.cosh_eq]
        linarith
      exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos 1).le)
        (inv_anti₀ (Real.cosh_pos _) hcosh_le) 2
    rw [expandingInterval_eq_Ioo_scaleLambda (by linarith : 0 ≤ t)]
    have hi_wt : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) volume := by
      have hi1 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
          chEnergyDensity (u t) x) volume :=
        (integrable_chEnergyDensity (u t)).bdd_mul (c := 1)
          (continuous_sechSqWeight.comp (continuous_id.div_const (scaleLambda (1 / 2) t))
            ).aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      exact hi1.congr (.of_forall fun x ↦ by dsimp only; rw [chEnergyDensity_def (u t) x])
    have hle := h1SetNormSq_le_mul_integral_of_weight measurableSet_Ioo (u t) hsec1
      (fun _ ↦ (sechSqWeight_pos _).le) hw_bd hi_wt
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsec1.le))
    rw [localH1EnergyVirialFun_def]
    exact le_of_eq (integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [chEnergyDensity_def (u t) x]))
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (h1SetNormSq (expandingInterval (1 / 2) t) (u t)))
      atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ (h1SetNorm_def _ _).symm

/-! ### Non-vacuity witness on nontrivial peakon traveling waves `peakonH1 c` -/

private lemma helmholtzConv1D_expAbsWeight_two_ch (z : ℝ) :
    helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) z =
      (2 / 3 : ℝ) * expAbsWeight z - (1 / 3 : ℝ) * expAbsWeight (2 * z) := by
  have even_reduce : ∀ t : ℝ, t ≤ 0 →
      helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) t =
        (2 / 3 : ℝ) * expAbsWeight t - (1 / 3 : ℝ) * expAbsWeight (2 * t) := by
    intro t ht
    rw [helmholtzConv1D_def]
    simp_rw [helmholtzKernel1D_def, expAbsWeight_def]
    have hmul : ∫ y : ℝ, (1 / 2 : ℝ) * Real.exp (-|t - y|) * Real.exp (-|2 * y|) =
        (1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (-|t - y| - |2 * y|) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [hmul]
    have hint_all : Integrable (fun y : ℝ ↦ Real.exp (-|t - y| - |2 * y|)) volume := by
      refine (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2)).mono'
        (by fun_prop : Continuous fun y : ℝ ↦
          Real.exp (-|t - y| - |2 * y|)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (t - y)])
    have hIic : ∫ y in Iic t, Real.exp (-|t - y| - |2 * y|) =
        Real.exp (-t) * ∫ y in Iic t, Real.exp (3 * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Iic (.of_forall fun y hy ↦ ?_)
      have hy0 : 2 * y ≤ 0 := by linarith [hy.out]
      have hty : 0 ≤ t - y := sub_nonneg.mpr hy
      rw [abs_of_nonneg hty, abs_of_nonpos hy0, ← Real.exp_add]; congr 1; ring
    have hIoc_t0 : ∫ y in Ioc t 0, Real.exp (-|t - y| - |2 * y|) =
        Real.exp t * ∫ y in t..0, Real.exp y := by
      rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun y hy ↦ ?_)
      have hy0 : 2 * y ≤ 0 := by linarith [hy.2]
      have hty : t - y ≤ 0 := sub_nonpos.mpr hy.1.le
      rw [abs_of_nonpos hty, abs_of_nonpos hy0, ← Real.exp_add]; congr 1; ring
    have hIoi0 : ∫ y in Ioi (0 : ℝ), Real.exp (-|t - y| - |2 * y|) =
        Real.exp t * ∫ y in Ioi (0 : ℝ), Real.exp (-3 * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y hy ↦ ?_)
      have hy0 : 0 ≤ 2 * y := by linarith [mem_Ioi.mp hy]
      have hty : t - y ≤ 0 := by linarith [mem_Ioi.mp hy]
      rw [abs_of_nonpos hty, abs_of_nonneg hy0, ← Real.exp_add]; congr 1; ring
    have hsplit1 : ∫ y : ℝ, Real.exp (-|t - y| - |2 * y|) =
        (∫ y in Iic (0 : ℝ), Real.exp (-|t - y| - |2 * y|)) +
          (∫ y in Ioi (0 : ℝ), Real.exp (-|t - y| - |2 * y|)) := by
      rw [← integral_add_compl measurableSet_Iic hint_all, compl_Iic]
    have hsplit2 : ∫ y in Iic (0 : ℝ), Real.exp (-|t - y| - |2 * y|) =
        (∫ y in Iic t, Real.exp (-|t - y| - |2 * y|)) +
          (∫ y in Ioc t 0, Real.exp (-|t - y| - |2 * y|)) := by
      have hdisj : Disjoint (Iic t) (Ioc t 0) := by
        rw [disjoint_left]; intro y hy1 hy2; linarith [hy1.out, hy2.1]
      rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union hdisj measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn]
    have h1 : ∫ y in Iic t, Real.exp (3 * y) = Real.exp (3 * t) / 3 :=
      integral_exp_mul_Iic (by positivity) t
    have h2 : ∫ y in t..0, Real.exp y = 1 - Real.exp t := by simp
    have h3 : ∫ y in Ioi (0 : ℝ), Real.exp (-3 * y) = 1 / 3 := by
      rw [integral_exp_mul_Ioi (a := -3) (by norm_num) 0]; norm_num
    have e1 : Real.exp (-t) * Real.exp (3 * t) = Real.exp (2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit1, hsplit2, hIic, hIoc_t0, hIoi0, h1, h2, h3,
      abs_of_nonpos ht, abs_of_nonpos (by linarith : 2 * t ≤ 0)]
    calc (1 / 2 : ℝ) * (Real.exp (-t) * (Real.exp (3 * t) / 3) +
          Real.exp t * (1 - Real.exp t) + Real.exp t * (1 / 3))
        = (1 / 2 : ℝ) * ((Real.exp (-t) * Real.exp (3 * t)) / 3 +
            (Real.exp t - Real.exp t * Real.exp t) + Real.exp t / 3) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (2 * t) / 3 + (Real.exp t - Real.exp (2 * t)) +
            Real.exp t / 3) := by rw [e1, e2]
      _ = (2 / 3 : ℝ) * Real.exp (- -t) - (1 / 3 : ℝ) * Real.exp (- -(2 * t)) := by
          simp only [neg_neg]; ring
  rcases le_total z 0 with hz | hz
  · exact even_reduce z hz
  · have hev : helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) z =
        helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) (-z) := by
      simp_rw [helmholtzConv1D_def]
      rw [← integral_neg_eq_self _ volume]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [← helmholtzKernel1D_neg (z - -y), show -(z - -y) = -z - y by ring, mul_neg,
        expAbsWeight_neg]
    rw [hev, even_reduce (-z) (neg_nonpos.mpr hz), expAbsWeight_neg, mul_neg, expAbsWeight_neg]

private lemma bFamilyPotential_two_peakonH1 (c t x : ℝ) :
    bFamilyPotential 2 (peakonH1 c t) x =
      c ^ 2 * expAbsWeight (x - c * t) - (1 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * (x - c * t)) := by
  have hden : bFamilyDensity 2 (peakonH1 c t) =ᵐ[volume]
      fun y ↦ (3 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * (y - c * t)) := by
    have hae : ∀ᵐ y ∂volume, y ≠ c * t := ae_iff.mpr (by simp)
    filter_upwards [h1ValueL_peakonH1_ae c t, h1DerivL_peakonH1_ae c t, hae] with y hv hd hy
    rw [bFamilyDensity_def, hv, hd]
    have hsq_exp : (expAbsWeight (y - c * t)) ^ 2 = expAbsWeight (2 * (y - c * t)) := by
      rw [expAbsWeight_def, expAbsWeight_def, ← Real.exp_nat_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hsq_der : (expAbsWeightDeriv (y - c * t)) ^ 2 = expAbsWeight (2 * (y - c * t)) := by
      have hne : y - c * t ≠ 0 := sub_ne_zero.mpr hy
      have hsign_sq : ((SignType.sign (y - c * t) : ℝ)) ^ 2 = 1 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt]
        · simp [hgt]
      rw [expAbsWeightDeriv_def, mul_pow, neg_sq, hsign_sq, one_mul,
        ← Real.exp_nat_mul, expAbsWeight_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hsq_exp, hsq_der]
    ring
  rw [bFamilyPotential_def, helmholtzConv1D_congr_ae hden x, helmholtzConv1D_def]
  have hsh := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y ↦ helmholtzKernel1D (x - y) * ((3 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * (y - c * t))))
    (c * t)
  have heq : (∫ y : ℝ, helmholtzKernel1D (x - (y + c * t)) *
        ((3 / 2 : ℝ) * c ^ 2 * expAbsWeight (2 * ((y + c * t) - c * t)))) =
      (3 / 2 : ℝ) * c ^ 2 * helmholtzConv1D (fun y ↦ expAbsWeight (2 * y)) (x - c * t) := by
    rw [helmholtzConv1D_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, show x - (y + c * t) = (x - c * t) - y by ring]
    ring
  rw [← hsh, heq, helmholtzConv1D_expAbsWeight_two_ch]
  ring

/-- Every peakon traveling wave `peakonH1 c` (`u(t, x) = c * exp(-|x - c t|)`) is a conservative
weak `H¹(ℝ)` solution of the Camassa–Holm equation `\eqref{CH}` (`b = 2`). -/
theorem isConservativeCHSolution_peakonH1 (c : ℝ) :
    IsConservativeCHSolution (peakonH1 c) := by
  rw [isConservativeCHSolution_iff]
  refine ⟨(isWeakCHSolution_iff _).mpr (isWeakBFamilySolution_peakonH1 2 c), fun η ↦ ?_⟩
  let φ : ℝ × ℝ → ℝ := (η : ℝ × ℝ → ℝ)
  have hφ_cd : ContDiff ℝ 2 φ := η.contDiff.of_le (by simp)
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  let g (z t : ℝ) : ℝ := φ (t, z + c * t)
  have hg_fderiv : ∀ z t : ℝ, HasDerivAt (g z) (fderiv ℝ φ (t, z + c * t) (1, c)) t := by
    intro z t
    have hL : HasFDerivAt φ (fderiv ℝ φ (t, z + c * t)) (t, z + c * t) :=
      (hφ_diff (t, z + c * t)).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ ↦ z + c * r) c t := by
      simpa only [zero_add, mul_one] using ((hasDerivAt_id' t).const_mul c).const_add z
    have hcomp := (hL.comp t ((hasDerivAt_id' t).hasFDerivAt.prodMk h2.hasFDerivAt)).hasDerivAt
    exact hcomp.congr_deriv (by simp)
  have hg_deriv : ∀ z t : ℝ, HasDerivAt (g z)
      (deriv (fun s ↦ φ (s, z + c * t)) t + c * deriv (fun y ↦ φ (t, y)) (z + c * t)) t := by
    intro z t
    let L := fderiv ℝ φ (t, z + c * t)
    have hL : HasFDerivAt φ L (t, z + c * t) := (hφ_diff (t, z + c * t)).hasFDerivAt
    have hd_t : deriv (fun s ↦ φ (s, z + c * t)) t = L (1, 0) := by
      have h := (hL.comp t
        ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (z + c * t) t))).hasDerivAt
      exact (h.congr_deriv (by simp)).deriv
    have hd_x : deriv (fun y ↦ φ (t, y)) (z + c * t) = L (0, 1) := by
      have h := (hL.comp (z + c * t)
        ((hasFDerivAt_const t (z + c * t)).prodMk (hasFDerivAt_id (z + c * t)))).hasDerivAt
      exact (h.congr_deriv (by simp)).deriv
    refine (hg_fderiv z t).congr_deriv ?_
    change L (1, c) = _
    rw [hd_t, hd_x]
    have hlin : ((1 : ℝ), c) = ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hlin, L.map_add, L.map_smul, smul_eq_mul]
  obtain ⟨R, hR_sub⟩ := η.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let T : ℝ := max R 1 + 1
  have hT_pos : 0 < T := by positivity
  have hφ_zero_le : ∀ t y : ℝ, t ≤ 0 → φ (t, y) = 0 := fun t y ht ↦ by
    by_contra hne
    have hmem : (t, y) ∈ (Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ) :=
      η.tsupport_subset (subset_tsupport φ hne)
    exact not_lt_of_ge ht hmem.1
  have hφ_zero_ge : ∀ t y : ℝ, T ≤ t → φ (t, y) = 0 := fun t y ht ↦ by
    by_contra hne
    have hball : (t, y) ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
      hR_sub (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hball
    have ht_le : |t| ≤ R := (le_max_left ‖t‖ ‖y‖).trans hball
    have hR_lt : R < t := by dsimp only [T] at ht; linarith [le_max_left R 1]
    linarith [le_abs_self t]
  have hinner : ∀ t : ℝ,
      (∫ x : ℝ,
        deriv (fun s ↦ φ (s, x)) t *
          ((h1ValueL (peakonH1 c t) x) ^ 2 + (h1DerivL (peakonH1 c t) x) ^ 2) +
        deriv (fun y ↦ φ (t, y)) x *
          (h1ValueL (peakonH1 c t) x * (h1DerivL (peakonH1 c t) x) ^ 2 +
            2 * h1ValueL (peakonH1 c t) x * bFamilyPotential 2 (peakonH1 c t) x)) =
      ∫ z : ℝ, deriv (g z) t * (2 * c ^ 2 * expAbsWeight (2 * z)) := fun t ↦ by
    have hae : ∀ᵐ x ∂volume, x ≠ c * t := ae_iff.mpr (by simp)
    have hcongr : (∫ x : ℝ,
          deriv (fun s ↦ φ (s, x)) t *
            ((h1ValueL (peakonH1 c t) x) ^ 2 + (h1DerivL (peakonH1 c t) x) ^ 2) +
          deriv (fun y ↦ φ (t, y)) x *
            (h1ValueL (peakonH1 c t) x * (h1DerivL (peakonH1 c t) x) ^ 2 +
              2 * h1ValueL (peakonH1 c t) x * bFamilyPotential 2 (peakonH1 c t) x)) =
        ∫ x : ℝ, (deriv (fun s ↦ φ (s, x)) t + c * deriv (fun y ↦ φ (t, y)) x) *
          (2 * c ^ 2 * expAbsWeight (2 * (x - c * t))) := by
      refine integral_congr_ae ?_
      filter_upwards [h1ValueL_peakonH1_ae c t, h1DerivL_peakonH1_ae c t, hae] with x hv hd hx
      rw [hv, hd, bFamilyPotential_two_peakonH1 c t x]
      have hsq_exp : (expAbsWeight (x - c * t)) ^ 2 = expAbsWeight (2 * (x - c * t)) := by
        rw [expAbsWeight_def, expAbsWeight_def, ← Real.exp_nat_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      have hsq_der : (expAbsWeightDeriv (x - c * t)) ^ 2 = expAbsWeight (2 * (x - c * t)) := by
        have hne : x - c * t ≠ 0 := sub_ne_zero.mpr hx
        have hsign_sq : ((SignType.sign (x - c * t) : ℝ)) ^ 2 = 1 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hlt]
          · simp [hgt]
        rw [expAbsWeightDeriv_def, mul_pow, neg_sq, hsign_sq, one_mul,
          ← Real.exp_nat_mul, expAbsWeight_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      linear_combination
        (deriv (fun s ↦ φ (s, x)) t * c ^ 2 + 2 * c ^ 3 * deriv (fun y ↦ φ (t, y)) x) * hsq_exp +
          (deriv (fun s ↦ φ (s, x)) t * c ^ 2 +
            deriv (fun y ↦ φ (t, y)) x * c ^ 3 * expAbsWeight (x - c * t)) * hsq_der
    rw [hcongr, ← integral_add_right_eq_self
      (fun x ↦ (deriv (fun s ↦ φ (s, x)) t + c * deriv (fun y ↦ φ (t, y)) x) *
        (2 * c ^ 2 * expAbsWeight (2 * (x - c * t)))) (c * t)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, (hg_deriv z t).deriv]
  have houter : (∫ t : ℝ, ∫ x : ℝ,
        deriv (fun s ↦ φ (s, x)) t *
          ((h1ValueL (peakonH1 c t) x) ^ 2 + (h1DerivL (peakonH1 c t) x) ^ 2) +
        deriv (fun y ↦ φ (t, y)) x *
          (h1ValueL (peakonH1 c t) x * (h1DerivL (peakonH1 c t) x) ^ 2 +
            2 * h1ValueL (peakonH1 c t) x * bFamilyPotential 2 (peakonH1 c t) x)) =
      ∫ t : ℝ, ∫ z : ℝ, deriv (g z) t * (2 * c ^ 2 * expAbsWeight (2 * z)) :=
    integral_congr_ae (.of_forall hinner)
  rw [houter]
  obtain ⟨M_f, hM_f⟩ := (hφ_cd.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
    (η.hasCompactSupport.fderiv ℝ)
  let B_t : ℝ → ℝ := (Icc 0 T).indicator fun _ ↦ M_f * ‖((1 : ℝ), c)‖
  have hB_t_int : Integrable B_t volume :=
    (integrableOn_const (by simp : volume (Icc (0 : ℝ) T) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  have hW_int : Integrable (fun z : ℝ ↦ 2 * c ^ 2 * expAbsWeight (2 * z)) volume := by
    refine ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2)).const_mul
      (2 * c ^ 2)).congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [expAbsWeight_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hg'_zero_out : ∀ z t : ℝ, t ∉ Icc 0 T → deriv (g z) t = 0 := fun z t ht ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · have hev : g z =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds hlt] with s hs
        exact hφ_zero_le s (z + c * s) hs.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : g z =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [eventually_gt_nhds hgt] with s hs
        exact hφ_zero_ge s (z + c * s) hs.le
      rw [hev.deriv_eq, deriv_const]
  have hg'_bd : ∀ z t : ℝ, |deriv (g z) t| ≤ B_t t := fun z t ↦ by
    by_cases ht : t ∈ Icc 0 T
    · dsimp only [B_t]
      rw [indicator_of_mem ht, (hg_fderiv z t).deriv, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM_f _) (norm_nonneg _))
    · rw [hg'_zero_out z t ht, abs_zero]
      dsimp only [B_t]; rw [indicator_of_notMem ht]
  have hg'_cont_p : Continuous (fun p : ℝ × ℝ ↦ deriv (g p.2) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (g p.2) p.1) =
        fun p : ℝ × ℝ ↦ fderiv ℝ φ (p.1, p.2 + c * p.1) (1, c) :=
      funext fun ⟨t, z⟩ ↦ (hg_fderiv z t).deriv
    rw [heq]
    have hc_fd : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ φ (p.1, p.2 + c * p.1) :=
      (hφ_cd.continuous_fderiv two_ne_zero).comp
        (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)))
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), c)).continuous.comp hc_fd
  have hprod_int : Integrable
      (Function.uncurry fun t z : ℝ ↦ deriv (g z) t * (2 * c ^ 2 * expAbsWeight (2 * z)))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ deriv (g p.2) p.1 * (2 * c ^ 2 * expAbsWeight (2 * p.2)))
        (volume.prod volume) :=
      hg'_cont_p.aestronglyMeasurable.mul
        ((continuous_const.mul (continuous_expAbsWeight.comp
          (continuous_const.mul continuous_snd))).aestronglyMeasurable)
    refine (hB_t_int.mul_prod hW_int).mono' hm (.of_forall fun ⟨t, z⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    have hw_nn : 0 ≤ 2 * c ^ 2 * expAbsWeight (2 * z) :=
      mul_nonneg (by positivity) (expAbsWeight_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_right (hg'_bd z t) hw_nn
  rw [integral_integral_swap hprod_int]
  have hz_zero : ∀ z : ℝ,
      ∫ t : ℝ, deriv (g z) t * (2 * c ^ 2 * expAbsWeight (2 * z)) = 0 := fun z ↦ by
    rw [integral_mul_const]
    have hint_t : Integrable (deriv (g z)) volume := by
      have hc_t : Continuous (deriv (g z)) :=
        hg'_cont_p.comp (continuous_id.prodMk continuous_const)
      refine hB_t_int.mono' hc_t.aestronglyMeasurable (.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs]; exact hg'_bd z t
    have hsupp_t : ∀ t ∉ Ioc 0 T, deriv (g z) t = 0 := fun t ht ↦ by
      by_cases h0 : t = 0
      · subst h0
        have hc_t : Continuous (deriv (g z)) :=
          hg'_cont_p.comp (continuous_id.prodMk continuous_const)
        have hlim : Tendsto (deriv (g z)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hg'_zero_out z s (by rw [mem_Icc]; intro h; linarith [mem_Iio.mp hs, h.1])).symm
        exact tendsto_nhds_unique (hc_t.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
      · exact hg'_zero_out z t fun hmem ↦
          ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), hmem.2⟩
    have heq_int : ∫ t : ℝ, deriv (g z) t = ∫ t in (0 : ℝ)..T, deriv (g z) t := by
      rw [intervalIntegral.integral_of_le hT_pos.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioc 0 T
      · exact (indicator_of_mem ht _).symm
      · rw [indicator_of_notMem ht, hsupp_t t ht]
    have hftc : ∫ t in (0 : ℝ)..T, deriv (g z) t = g z T - g z 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg_deriv z t).deriv ▸ hg_deriv z t) hint_t.intervalIntegrable
    dsimp only [g] at hftc
    rw [heq_int, hftc, hφ_zero_ge T (z + c * T) le_rfl, hφ_zero_le 0 (z + c * 0) le_rfl,
      sub_self, zero_mul]
  simp_rw [hz_zero, integral_zero]

/-- Joint non-vacuity witness for `Theorem \ref{Decay}`
(`tendsto_h1SetNorm_expandingInterval_half_zero_of_isConservativeCHSolution`) on any nontrivial
peakon traveling wave `peakonH1 c` (`c ≠ 0`). -/
theorem tendsto_h1SetNorm_expandingInterval_half_zero_peakonH1 {c : ℝ} (hc : c ≠ 0) :
    peakonH1 c 0 ≠ 0 ∧
    IsConservativeCHSolution (peakonH1 c) ∧
    (∀ t, 0 ≤ t → Integrable (h1ValueL (peakonH1 c t) : ℝ → ℝ) volume) ∧
    (∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| ≤ C) ∧
    Tendsto (fun t : ℝ ↦ h1SetNorm (expandingInterval (1 / 2) t) (peakonH1 c t)) atTop (𝓝 0) := by
  have hcons := isConservativeCHSolution_peakonH1 c
  have hu1 : ∀ t, 0 ≤ t → Integrable (h1ValueL (peakonH1 c t) : ℝ → ℝ) volume :=
    fun t _ ↦ integrable_peakonH1 c t
  have hbd : ∃ C : ℝ, ∀ t, 0 ≤ t → ∫ x : ℝ, |h1ValueL (peakonH1 c t) x| ≤ C :=
    ⟨2 * |c|, fun t _ ↦ le_of_eq (integral_abs_peakonH1 c t)⟩
  exact ⟨peakonH1_ne_zero hc 0, hcons, hu1, hbd,
    tendsto_h1SetNorm_expandingInterval_half_zero_of_isConservativeCHSolution hcons hu1 hbd⟩

end Papers.arxiv_2408_07043
