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

public import Papers.arxiv_2408_07043.Momentum

/-!
# Exterior Asymptotic Decay for Signed `H²(ℝ)` Solutions of the `b`-Family

This file proves the moving-cutoff virial monotonicity estimate (`Lemma \ref{travel-est}`) and
the sharp exterior `W^{1,p}` (`1 ≤ p ≤ ∞`) decay theorem (`Theorem \ref{TH4}`) on both half-lines
`(σ t, ∞)` (`m₀ ≥ 0`) and `(-∞, -σ t)` (`m₀ ≤ 0`) for global `H²(ℝ)` weak solutions of the
`b`-family of peakon equations with `0 < b < 3` and signed integrable initial momentum.

## Main declarations

* `Papers.«arxiv-2408.07043».exteriorVirialFun`,
  `Papers.«arxiv-2408.07043».exteriorVirialFun_def`,
  `Papers.«arxiv-2408.07043».exteriorVirialFun_nonneg`
* `Papers.«arxiv-2408.07043».hasDerivWithinAt_exteriorVirialFun`,
  `Papers.«arxiv-2408.07043».hasDerivWithinAt_tanhStepWeight_h2Momentum_le`,
  `Papers.«arxiv-2408.07043».exists_hasDerivWithinAt_exteriorVirialFun_le`,
  `Papers.«arxiv-2408.07043».antitoneOn_exteriorVirialFun`
* `Papers.«arxiv-2408.07043».tendsto_w1pSetELpNorm_right_halfline_zero`,
  `Papers.«arxiv-2408.07043».tendsto_w1pSetNorm_right_halfline_zero`,
  `Papers.«arxiv-2408.07043».tendsto_h1SetNorm_right_halfline_zero`
* `Papers.«arxiv-2408.07043».tendsto_w1pSetELpNorm_left_halfline_zero`,
  `Papers.«arxiv-2408.07043».tendsto_w1pSetNorm_left_halfline_zero`,
  `Papers.«arxiv-2408.07043».tendsto_h1SetNorm_left_halfline_zero`
* `Papers.«arxiv-2408.07043».sigma_sechSqMomentumH2`,
  `Papers.«arxiv-2408.07043».tendsto_exteriorVirial_cutoff_sechSqMomentumH2`,
  `Papers.«arxiv-2408.07043».tendsto_w1pSetNorm_right_halfline_sechSqMomentumH2`,
  `Papers.«arxiv-2408.07043».tendsto_w1pSetNorm_right_halfline_zero_of_eq_sechSqMomentumH2`

## Source correspondence

* `preprint.tex`: Section 1 (`Theorem \ref{TH4}`, lines 286–294)
  and Section 5 (`Lemma \ref{travel-est}`, lines 783–834; proof of `TH4`, lines 836–874).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric RealLineHelmholtz Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### Moving-cutoff exterior virial functional (`\eqref{travel-decay}`) -/

/-- Moving-cutoff exterior virial functional
`I(t) = ∫ x, tanhStepWeight ((x - x₀ - v * t) / 4) * m(t, x) dx` for `L = 4`. -/
def exteriorVirialFun (u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) (x₀ v t : ℝ) : ℝ :=
  ∫ x : ℝ, tanhStepWeight ((x - x₀ - v * t) / 4) * h2Momentum (u t) x

/-- Definitional formula for `Papers.«arxiv-2408.07043».exteriorVirialFun`. -/
theorem exteriorVirialFun_def (u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2) (x₀ v t : ℝ) :
    exteriorVirialFun u x₀ v t =
      ∫ x : ℝ, tanhStepWeight ((x - x₀ - v * t) / 4) * h2Momentum (u t) x := by
  unfold exteriorVirialFun; rfl

/-- Nonnegativity of `exteriorVirialFun` whenever `m(0) ≥ 0` a.e. and `t ≥ 0`. -/
theorem exteriorVirialFun_nonneg {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (x₀ v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ exteriorVirialFun u x₀ v t := by
  rw [exteriorVirialFun_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t ht] with x hx
  exact mul_nonneg (tanhStepWeight_nonneg _) hx

/-! ### Time differentiation and `Lemma \ref{travel-est}` -/

private lemma hasDerivAt_tanhStepWeight_shift_space (x₀ v t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ tanhStepWeight ((y - x₀ - v * t) / 4))
      ((1 / 8 : ℝ) * sechSqWeight ((x - x₀ - v * t) / 4)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - x₀ - v * t) / 4) (1 / 4 : ℝ) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - x₀ - v * t) 1 x :=
      ((hasDerivAt_id' x).sub_const x₀).sub_const (v * t)
    simpa only [one_mul, div_eq_mul_inv] using h1.mul_const (4 : ℝ)⁻¹
  refine ((hasDerivAt_tanhStepWeight ((x - x₀ - v * t) / 4)).comp x hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_tanhStepWeight_shift_time (x₀ v x s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ tanhStepWeight ((x - x₀ - v * r) / 4))
      ((-v / 8 : ℝ) * sechSqWeight ((x - x₀ - v * s) / 4)) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ (x - x₀ - v * r) / 4) (-v / 4 : ℝ) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ x - x₀ - v * r) (-v) s := by
      refine (((hasDerivAt_id' s).const_mul (-v)).const_add (x - x₀)).congr_of_eventuallyEq
        (.of_forall fun r ↦ ?_) |>.congr_deriv (by ring)
      dsimp only; ring
    simpa only [div_eq_mul_inv] using h1.mul_const (4 : ℝ)⁻¹
  refine ((hasDerivAt_tanhStepWeight ((x - x₀ - v * s) / 4)).comp s hlin).congr_deriv ?_
  ring

/-- Exact time derivative of `exteriorVirialFun` along a global `H²(ℝ)` weak solution of
`\eqref{bfam}` with nonnegative integrable initial momentum. -/
theorem hasDerivWithinAt_exteriorVirialFun {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    (x₀ v : ℝ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (exteriorVirialFun u x₀ v)
      ((1 / 8 : ℝ) * ∫ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) *
        (-v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)))
      (Ici 0) t := by
  let w : ℝ → ℝ → ℝ := fun s x ↦ tanhStepWeight ((x - x₀ - v * s) / 4)
  let wx : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * sechSqWeight ((x - x₀ - v * t) / 4)
  let w' : ℝ → ℝ := fun x ↦ (-v / 8 : ℝ) * sechSqWeight ((x - x₀ - v * t) / 4)
  have hw_meas : ∀ s ∈ Ici (0 : ℝ), AEStronglyMeasurable (w s) volume := fun s _ ↦
    (continuous_tanhStepWeight.comp
      (((continuous_id.sub continuous_const).sub continuous_const).div_const
        4)).aestronglyMeasurable
  have hw'_meas : AEStronglyMeasurable w' volume :=
    (continuous_const.mul (continuous_sechSqWeight.comp
      (((continuous_id.sub continuous_const).sub continuous_const).div_const
        4))).aestronglyMeasurable
  have hwx_cont : Continuous wx :=
    continuous_const.mul (continuous_sechSqWeight.comp
      (((continuous_id.sub continuous_const).sub continuous_const).div_const 4))
  have hw_bd : ∀ s ∈ Ici (0 : ℝ), ∀ x : ℝ, |w s x| ≤ 1 := fun s _ x ↦ by
    rw [abs_of_nonneg (tanhStepWeight_nonneg _)]
    exact tanhStepWeight_le_one _
  have hwx_bd : ∀ x : ℝ, |wx x| ≤ 1 / 8 := fun x ↦ by
    dsimp only [wx]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos (sechSqWeight_pos _)]
    linarith [sechSqWeight_le_one ((x - x₀ - v * t) / 4)]
  have hw_lip : ∀ s ∈ Ici (0 : ℝ), ∀ x : ℝ, |w s x - w t x| ≤ (|v| / 8) * |s - t| :=
    fun s _ x ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun r : ℝ ↦ w r x) (C := |v| / 8)
      (fun r _ ↦ (hasDerivAt_tanhStepWeight_shift_time x₀ v x r).differentiableAt)
      (fun r _ ↦ by
        rw [(hasDerivAt_tanhStepWeight_shift_time x₀ v x r).deriv, Real.norm_eq_abs, abs_mul,
          abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (sechSqWeight_pos _)]
        exact mul_le_of_le_one_right (by positivity) (sechSqWeight_le_one _))
      convex_univ (mem_univ t) (mem_univ s)
    simpa only [Real.norm_eq_abs] using hmv
  have hbase := hasDerivWithinAt_integral_mul_h2Momentum hu hw hm0_nn hm0_int ht
    self_mem_nhdsWithin hw_meas hw'_meas hwx_cont hw_bd hwx_bd
    (hasDerivAt_tanhStepWeight_shift_space x₀ v t)
    (fun x ↦ (hasDerivAt_tanhStepWeight_shift_time x₀ v x t).hasDerivWithinAt) hw_lip
  have hcongr_fn : (fun s : ℝ ↦ ∫ x : ℝ, w s x * h2Momentum (u s) x) =
      exteriorVirialFun u x₀ v := funext fun s ↦ (exteriorVirialFun_def u x₀ v s).symm
  have hm_t := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht
  obtain ⟨_, _, hflux⟩ := integrable_bFamilyMomFlux_and_norm_le (b := b) hu ht ht
  have hi_flux : Integrable (fun x : ℝ ↦ h2ValueL (u t) x * h2Momentum (u t) x +
      ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) volume :=
    (hflux t (left_mem_uIcc)).1
  have hi1 : Integrable (fun x : ℝ ↦ w' x * h2Momentum (u t) x) volume :=
    hm_t.bdd_mul hw'_meas (.of_forall fun x ↦ by
      dsimp only [w']
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (sechSqWeight_pos _)]
      exact mul_le_of_le_one_right (by positivity) (sechSqWeight_le_one _))
  have hi2 : Integrable (fun x : ℝ ↦ wx x * (h2ValueL (u t) x * h2Momentum (u t) x +
      ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))) volume :=
    hi_flux.bdd_mul hwx_cont.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hwx_bd x)
  have hderiv_eq : (∫ x : ℝ, w' x * h2Momentum (u t) x) +
        (∫ x : ℝ, wx x * (h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))) =
      (1 / 8 : ℝ) * ∫ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) *
        (-v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [w', wx]; ring
  rw [hcongr_fn, hderiv_eq] at hbase
  exact hbase

private lemma integrable_sechSqWeight_shift_scale (a : ℝ) :
    Integrable (fun x : ℝ ↦ sechSqWeight ((x - a) / 4)) volume := by
  have h1 : Integrable (fun y : ℝ ↦ sechSqWeight (y / 4)) volume :=
    integrable_sechSqWeight.comp_div (by norm_num : (4 : ℝ) ≠ 0)
  exact h1.comp_sub_right a

private lemma helmholtzConv1D_sechSqWeight_four_le (a x : ℝ) :
    helmholtzConv1D (fun y : ℝ ↦ sechSqWeight ((y - a) / 4)) x ≤
      2 * sechSqWeight ((x - a) / 4) := by
  have h := helmholtzConv1D_sechSqWeight_le (by norm_num : (2 : ℝ) < 4) a x
  norm_num at h
  exact h

private lemma exteriorVirialDeriv_le {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    (x₀ : ℝ) {v : ℝ} (hv : 4 * (∫ x : ℝ, h2Momentum (u 0) x) + 1 ≤ v)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (1 / 8 : ℝ) * ∫ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) *
        (-v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) ≤
      -(1 / 16 : ℝ) * ∫ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := by
  let M : ℝ := ∫ x : ℝ, h2Momentum (u 0) x
  have hM_nn : 0 ≤ M := integral_nonneg_of_ae hm0_nn
  let a : ℝ := x₀ + v * t
  let ψ : ℝ → ℝ := fun x ↦ sechSqWeight ((x - a) / 4)
  have hψ_eq : ∀ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) = ψ x := fun x ↦ by
    dsimp only [ψ, a]; ring_nf
  have hψ_cont : Continuous ψ :=
    continuous_sechSqWeight.comp ((continuous_id.sub continuous_const).div_const 4)
  have hψ_int : Integrable ψ volume := integrable_sechSqWeight_shift_scale a
  have hψ_bd : ∀ x : ℝ, ‖ψ x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _
  have hm_t := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht
  have hm_t_nn := h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t ht
  have hm_t_int_abs : ∫ x : ℝ, |h2Momentum (u t) x| = M :=
    integral_abs_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht
  have hu_ae_le : ∀ᵐ x ∂volume, |h2ValueL (u t) x| ≤ M / 2 := by
    filter_upwards [abs_h2ValueL_ae_le_half_integral_abs_h2Momentum (u t) hm_t] with x hx
    rw [hm_t_int_abs] at hx; linarith
  have hud_ae_le : ∀ᵐ x ∂volume, |h2DerivL (u t) x| ≤ h2ValueL (u t) x :=
    abs_h2DerivL_ae_le_h2ValueL_of_h2Momentum_ae_nonneg hm_t_nn
  have hb_abs : |b - 1| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hi_flux : Integrable (fun x : ℝ ↦ h2ValueL (u t) x * h2Momentum (u t) x +
      ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) volume :=
    ((integrable_bFamilyMomFlux_and_norm_le (b := b) hu ht ht).choose_spec.2 t
      left_mem_uIcc).1
  have hi_vm : Integrable (fun x : ℝ ↦ -v * h2Momentum (u t) x) volume := hm_t.const_mul (-v)
  have hi_all : Integrable (fun x : ℝ ↦ ψ x *
      (-v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
        ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))) volume := by
    have hsum : Integrable (fun x : ℝ ↦
        -v * h2Momentum (u t) x + (h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))) volume :=
      (hi_vm.add hi_flux).congr (.of_forall fun _ ↦ rfl)
    have hsum' : Integrable (fun x : ℝ ↦
        -v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) volume :=
      hsum.congr (.of_forall fun _ ↦ (add_assoc _ _ _).symm)
    exact hsum'.bdd_mul hψ_cont.aestronglyMeasurable (.of_forall hψ_bd)
  have hi_m : Integrable (fun x : ℝ ↦ ψ x * h2Momentum (u t) x) volume :=
    hm_t.bdd_mul hψ_cont.aestronglyMeasurable (.of_forall hψ_bd)
  have hi_u2 : Integrable (fun x : ℝ ↦ ψ x * (h2ValueL (u t) x) ^ 2) volume :=
    (integrable_lp_two_sq (h2ValueL (u t))).bdd_mul hψ_cont.aestronglyMeasurable
      (.of_forall hψ_bd)
  have hi_d2 : Integrable (fun x : ℝ ↦ ψ x * (h2DerivL (u t) x) ^ 2) volume :=
    (integrable_lp_two_sq (h2DerivL (u t))).bdd_mul hψ_cont.aestronglyMeasurable
      (.of_forall hψ_bd)
  have hi_um : Integrable (fun x : ℝ ↦ ψ x * (h2ValueL (u t) x * h2Momentum (u t) x)) volume := by
    have h1 : Integrable (fun x : ℝ ↦ h2ValueL (u t) x * h2Momentum (u t) x) volume :=
      (Lp.memLp (h2ValueL (u t))).integrable_mul (Lp.memLp (h2Momentum (u t)))
    exact h1.bdd_mul hψ_cont.aestronglyMeasurable (.of_forall hψ_bd)
  have hi_u : Integrable (fun x : ℝ ↦ ψ x * h2ValueL (u t) x) volume :=
    (integrable_h2ValueL_of_integrable_h2Momentum (u t) hm_t).bdd_mul
      hψ_cont.aestronglyMeasurable (.of_forall hψ_bd)
  have hi_rhs : Integrable (fun x : ℝ ↦
      -(7 / 2 * M + 1) * (ψ x * h2Momentum (u t) x) + ψ x * (h2ValueL (u t) x) ^ 2) volume :=
    (hi_m.const_mul _).add hi_u2
  have hstep1 : ∫ x : ℝ, ψ x * (-v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
        ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) ≤
      -(7 / 2 * M + 1) * (∫ x : ℝ, ψ x * h2Momentum (u t) x) +
        ∫ x : ℝ, ψ x * (h2ValueL (u t) x) ^ 2 := by
    rw [← integral_const_mul, ← integral_add (hi_m.const_mul _) hi_u2]
    refine integral_mono_ae hi_all hi_rhs ?_
    filter_upwards [hm_t_nn, hu_ae_le, hud_ae_le] with x hm_x hu_x hud_x
    have hpsi_nn : 0 ≤ ψ x := (sechSqWeight_pos _).le
    have hu_nn : 0 ≤ h2ValueL (u t) x := (abs_nonneg _).trans hud_x
    have hu_le : h2ValueL (u t) x ≤ M / 2 := (le_abs_self _).trans hu_x
    have hsq_le : (h2DerivL (u t) x) ^ 2 ≤ (h2ValueL (u t) x) ^ 2 := by
      rw [← sq_abs (h2DerivL (u t) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hud_x 2
    have hdiff_nn : 0 ≤ (h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2 := sub_nonneg.mpr hsq_le
    have hdiff_le : (h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2 ≤ (h2ValueL (u t) x) ^ 2 :=
      sub_le_self _ (sq_nonneg _)
    have hb_term : ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2) ≤
        (h2ValueL (u t) x) ^ 2 := by
      have h1 : (b - 1) / 2 ≤ 1 := by linarith [(abs_lt.mp hb_abs).2]
      calc ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)
          ≤ 1 * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 hdiff_nn
        _ ≤ (h2ValueL (u t) x) ^ 2 := by linarith
    have hm_term : -v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x ≤
        -(7 / 2 * M + 1) * h2Momentum (u t) x := by
      have hcoeff : -v + h2ValueL (u t) x ≤ -(7 / 2 * M + 1) := by linarith
      calc -v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x
          = (-v + h2ValueL (u t) x) * h2Momentum (u t) x := by ring
        _ ≤ -(7 / 2 * M + 1) * h2Momentum (u t) x :=
            mul_le_mul_of_nonneg_right hcoeff hm_x
    calc ψ x * (-v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))
        ≤ ψ x * (-(7 / 2 * M + 1) * h2Momentum (u t) x + (h2ValueL (u t) x) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hpsi_nn
      _ = -(7 / 2 * M + 1) * (ψ x * h2Momentum (u t) x) + ψ x * (h2ValueL (u t) x) ^ 2 := by
          ring
  have hswap : ∫ x : ℝ, ψ x * h2ValueL (u t) x ≤ 2 * ∫ x : ℝ, ψ x * h2Momentum (u t) x := by
    have hcongr_u : ∫ x : ℝ, ψ x * h2ValueL (u t) x =
        ∫ x : ℝ, ψ x * helmholtzConv1D (h2Momentum (u t) : ℝ → ℝ) x := by
      refine integral_congr_ae ((helmholtzConv1D_h2Momentum_ae (u t)).symm.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]
    have hcongr_r : 2 * ∫ x : ℝ, ψ x * h2Momentum (u t) x =
        ∫ y : ℝ, (2 * ψ y) * h2Momentum (u t) y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
    have hi_conv : Integrable (fun y : ℝ ↦ helmholtzConv1D ψ y * h2Momentum (u t) y) volume := by
      refine hm_t.bdd_mul (c := (1 / 2 : ℝ) * ∫ z : ℝ, |ψ z|)
        (continuous_helmholtzConv1D_of_memLp
          (memLp_one_iff_integrable.mpr hψ_int)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]; exact helmholtzConv1D_le_half_integral_abs hψ_int y
    rw [hcongr_u, integral_mul_helmholtzConv1D_eq_of_integrable hψ_int hm_t, hcongr_r]
    refine integral_mono_ae hi_conv (hi_m.const_mul 2 |>.congr (.of_forall fun y ↦ by
      dsimp only; ring)) ?_
    filter_upwards [hm_t_nn] with y hy
    exact mul_le_mul_of_nonneg_right (helmholtzConv1D_sechSqWeight_four_le a y) hy
  have hu2_le_M : ∫ x : ℝ, ψ x * (h2ValueL (u t) x) ^ 2 ≤
      M * ∫ x : ℝ, ψ x * h2Momentum (u t) x := by
    have h1 : ∫ x : ℝ, ψ x * (h2ValueL (u t) x) ^ 2 ≤
        (M / 2) * ∫ x : ℝ, ψ x * h2ValueL (u t) x := by
      rw [← integral_const_mul]
      refine integral_mono_ae hi_u2 (hi_u.const_mul (M / 2)) ?_
      filter_upwards [hu_ae_le, hud_ae_le] with x hu_x hud_x
      have hpsi_nn : 0 ≤ ψ x := (sechSqWeight_pos _).le
      have hu_nn : 0 ≤ h2ValueL (u t) x := (abs_nonneg _).trans hud_x
      have hu_le : h2ValueL (u t) x ≤ M / 2 := (le_abs_self _).trans hu_x
      calc ψ x * (h2ValueL (u t) x) ^ 2
          = ψ x * (h2ValueL (u t) x * h2ValueL (u t) x) := by ring
        _ ≤ ψ x * ((M / 2) * h2ValueL (u t) x) := by gcongr
        _ = (M / 2) * (ψ x * h2ValueL (u t) x) := by ring
    calc ∫ x : ℝ, ψ x * (h2ValueL (u t) x) ^ 2
        ≤ (M / 2) * ∫ x : ℝ, ψ x * h2ValueL (u t) x := h1
      _ ≤ (M / 2) * (2 * ∫ x : ℝ, ψ x * h2Momentum (u t) x) := by gcongr
      _ = M * ∫ x : ℝ, ψ x * h2Momentum (u t) x := by ring
  have hsum_sq : (1 / 2 : ℝ) * ∫ x : ℝ, ψ x * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) ≤
      ∫ x : ℝ, ψ x * (h2ValueL (u t) x) ^ 2 := by
    have hi_sum : Integrable (fun x : ℝ ↦
        ψ x * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) volume :=
      (hi_u2.add hi_d2).congr (.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
    rw [← integral_const_mul]
    refine integral_mono_ae (hi_sum.const_mul (1 / 2)) hi_u2 ?_
    filter_upwards [hud_ae_le] with x hud_x
    have hpsi_nn : 0 ≤ ψ x := (sechSqWeight_pos _).le
    have hsq_le : (h2DerivL (u t) x) ^ 2 ≤ (h2ValueL (u t) x) ^ 2 := by
      rw [← sq_abs (h2DerivL (u t) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hud_x 2
    nlinarith
  have hm_int_nn : 0 ≤ ∫ x : ℝ, ψ x * h2Momentum (u t) x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hm_t_nn] with x hx
    exact mul_nonneg (sechSqWeight_pos _).le hx
  have h2M_le : 2 * (M * ∫ x : ℝ, ψ x * h2Momentum (u t) x) ≤
      (7 / 2 * M + 1) * ∫ x : ℝ, ψ x * h2Momentum (u t) x := by
    have hcoeff : 2 * M ≤ 7 / 2 * M + 1 := by linarith
    calc 2 * (M * ∫ x : ℝ, ψ x * h2Momentum (u t) x)
        = (2 * M) * ∫ x : ℝ, ψ x * h2Momentum (u t) x := by ring
      _ ≤ (7 / 2 * M + 1) * ∫ x : ℝ, ψ x * h2Momentum (u t) x := by gcongr
  simp_rw [hψ_eq]
  linarith

/-- `Lemma \ref{travel-est}` (`preprint.tex` lines 783–834): for `0 < b < 3`, a global `H²(ℝ)`
weak `b`-family solution `u` with `0 ≤ᵐ m(0)` and `m(0) ∈ L¹(ℝ)`, any shift `x₀ : ℝ`, and any
speed `v ≥ 4 * ∫ m(0) + 1`, the exterior virial functional satisfies
`d/dt I(t) ≤ -(1/16) ∫ sech²((x - x₀ - v t)/4) (u² + (u')²) dx` for all `t ≥ 0`. -/
theorem hasDerivWithinAt_tanhStepWeight_h2Momentum_le {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    (x₀ : ℝ) {v : ℝ} (hv : 4 * (∫ x : ℝ, h2Momentum (u 0) x) + 1 ≤ v)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ∃ D : ℝ,
      HasDerivWithinAt (exteriorVirialFun u x₀ v) D (Ici 0) t ∧
      D ≤ -(1 / 16 : ℝ) * ∫ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) :=
  ⟨_, hasDerivWithinAt_exteriorVirialFun hu hw hm0_nn hm0_int x₀ v ht,
    exteriorVirialDeriv_le hb0 hb3 hu hw hm0_nn hm0_int x₀ hv ht⟩

/-- Existential form of `Lemma \ref{travel-est}` (`preprint.tex` lines 783–789): for `0 < b < 3`,
a global `H²(ℝ)` weak `b`-family solution `u` with `0 ≤ᵐ m(0)` and `m(0) ∈ L¹(ℝ)`, and any
shift `x₀ : ℝ`, there exist `σ > 0` and `C > 0` such that
`d/dt I(t) ≤ -(C * (σ / 4)) ∫ sech²((x - x₀ - σ t)/4) (u² + (u')²) dx` for all `t ≥ 0`. -/
theorem exists_hasDerivWithinAt_exteriorVirialFun_le {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    (x₀ : ℝ) :
    ∃ σ > 0, ∃ C > 0, ∀ {t : ℝ}, t ∈ Ici (0 : ℝ) → ∃ D : ℝ,
      HasDerivWithinAt (exteriorVirialFun u x₀ σ) D (Ici 0) t ∧
      D ≤ -(C * (σ / 4)) * ∫ x : ℝ, sechSqWeight ((x - x₀ - σ * t) / 4) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := by
  let σ : ℝ := 4 * (∫ x : ℝ, h2Momentum (u 0) x) + 1
  have hM_nn : 0 ≤ ∫ x : ℝ, h2Momentum (u 0) x := integral_nonneg_of_ae hm0_nn
  have hσ_pos : 0 < σ := by dsimp only [σ]; linarith
  refine ⟨σ, hσ_pos, (4 * σ)⁻¹, by positivity, fun {t} ht ↦ ?_⟩
  obtain ⟨D, hD, hle⟩ := hasDerivWithinAt_tanhStepWeight_h2Momentum_le hb0 hb3 hu hw hm0_nn
    hm0_int x₀ (le_refl σ) ht
  refine ⟨D, hD, hle.trans_eq ?_⟩
  have hc : -((4 * σ)⁻¹ * (σ / 4)) = -(1 / 16 : ℝ) := by
    field_simp [hσ_pos.ne']
    norm_num
  rw [hc]

/-- Monotonicity (`AntitoneOn`) of `exteriorVirialFun u x₀ v` on `[0, ∞)` when `0 < b < 3` and
`v ≥ 4 * ∫ m(0) + 1`. -/
theorem antitoneOn_exteriorVirialFun {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    (x₀ : ℝ) {v : ℝ} (hv : 4 * (∫ x : ℝ, h2Momentum (u 0) x) + 1 ≤ v) :
    AntitoneOn (exteriorVirialFun u x₀ v) (Ici 0) := by
  let f' : ℝ → ℝ := fun t ↦ (1 / 8 : ℝ) * ∫ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) *
      (-v * h2Momentum (u t) x + h2ValueL (u t) x * h2Momentum (u t) x +
        ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))
  have hf'_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (exteriorVirialFun u x₀ v) (f' t) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_exteriorVirialFun hu hw hm0_nn hm0_int x₀ v ht
  have hf'_nonpos : ∀ t ∈ interior (Ici (0 : ℝ)), f' t ≤ 0 := fun t ht ↦ by
    have hint_nn : 0 ≤ ∫ x : ℝ, sechSqWeight ((x - x₀ - v * t) / 4) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) :=
      integral_nonneg fun _ ↦ mul_nonneg (sechSqWeight_pos _).le
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (exteriorVirialDeriv_le hb0 hb3 hu hw hm0_nn hm0_int x₀ hv
      (interior_subset ht)).trans (by linarith)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hf'_d t ht).continuousWithinAt)
    (fun t ht ↦ (hf'_d t (interior_subset ht)).mono interior_subset)
    hf'_nonpos

/-! ### `Theorem \ref{TH4}`: exterior `W^{1,p}` decay on `(σ t, ∞)` (`m₀ ≥ 0`) -/

private lemma tendsto_exteriorVirial_initial_cutoff {σ : ℝ} (hσ : 0 < σ)
    {m₀ : ℝ → ℝ} (hm0_int : Integrable m₀ volume) :
    Tendsto (fun t₀ : ℝ ↦ 2 * ∫ x : ℝ, tanhStepWeight ((x - (σ / 4) * t₀) / 4) * m₀ x)
      atTop (𝓝 0) := by
  have h0 : Tendsto
      (fun t₀ : ℝ ↦ ∫ x : ℝ, tanhStepWeight ((x - (σ / 4) * t₀) / 4) * m₀ x)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ |m₀ x|) ?_ ?_
      hm0_int.abs ?_
    · refine .of_forall fun t₀ ↦ ?_
      exact (continuous_tanhStepWeight.comp
        (((continuous_id.sub continuous_const)).div_const 4)).aestronglyMeasurable.mul
        hm0_int.aestronglyMeasurable
    · refine .of_forall fun t₀ ↦ .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tanhStepWeight_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (tanhStepWeight_le_one _)
    · refine .of_forall fun x ↦ ?_
      have harg : Tendsto (fun t₀ : ℝ ↦ 2 * ((x - (σ / 4) * t₀) / 4)) atTop atBot := by
        have hlin : Tendsto (fun t₀ : ℝ ↦ (σ / 4) * t₀) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        have hsub : Tendsto (fun t₀ : ℝ ↦ x - (σ / 4) * t₀) atTop atBot := by
          simpa only [Function.comp_def, sub_eq_add_neg] using
            tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hlin)
        have hdiv : Tendsto (fun t₀ : ℝ ↦ (x - (σ / 4) * t₀) / 4) atTop atBot :=
          Tendsto.atBot_div_const (by norm_num) hsub
        exact Tendsto.const_mul_atBot two_pos hdiv
      have hexp : Tendsto (fun t₀ : ℝ ↦ Real.exp (2 * ((x - (σ / 4) * t₀) / 4)))
          atTop (𝓝 0) := Real.tendsto_exp_atBot.comp harg
      have htanh : Tendsto (fun t₀ : ℝ ↦ tanhStepWeight ((x - (σ / 4) * t₀) / 4))
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ tanhStepWeight_nonneg _) (fun _ ↦ tanhStepWeight_le_exp _) hexp
      simpa only [zero_mul] using htanh.mul_const (m₀ x)
  rw [integral_zero] at h0
  simpa only [mul_zero] using h0.const_mul 2

private lemma eLpNorm_restrict_Ioi_of_integrable_helmholtz {f : ℝ → ℝ}
    (hf : Integrable f volume) {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u u' : ℝ → ℝ} (hu : helmholtzConv1D f =ᵐ[volume] u)
    (hu' : helmholtzDerivConv1D f =ᵐ[volume] u') :
    eLpNorm u p (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(b - a)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Ioi a, |f y|) ∧
    eLpNorm u' p (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(b - a)) * ∫ y : ℝ, |f y|) +
        ENNReal.ofReal (∫ y in Ioi a, |f y|) := by
  refine ⟨?_, ?_⟩
  · rw [← eLpNorm_congr_ae (hu.filter_mono (ae_mono Measure.restrict_le_self))]
    exact eLpNorm_restrict_Ioi_helmholtzConv1D_le hf hab hp
  · rw [← eLpNorm_congr_ae (hu'.filter_mono (ae_mono Measure.restrict_le_self))]
    exact eLpNorm_restrict_Ioi_helmholtzDerivConv1D_le hf hab hp

private lemma tendsto_ennreal_tail_add_zero {σ M : ℝ} (hσ : 0 < σ)
    {T : ℝ → ℝ} (hT : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((σ / 2) * t)) * M) + ENNReal.ofReal (T t))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-((σ / 2) * t)) * M)
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -((σ / 2) * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
    have he := Real.tendsto_exp_atBot.comp hneg
    simpa only [Function.comp_def, mul_zero, zero_mul] using (he.const_mul (1 / 2 : ℝ)).mul_const M
  have h1 : Tendsto (fun t : ℝ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((σ / 2) * t)) * M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hexp
  have h2 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (T t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hT
  simpa only [add_zero] using h1.add h2

/-- `Theorem \ref{TH4}` (`preprint.tex` lines 286–294, extended `W^{1,p}` right half-line form):
for `0 < b < 3` and any global `H²(ℝ)` weak `b`-family solution `u` with `0 ≤ᵐ m(0)` and
`m(0) ∈ L¹(ℝ)`, setting `σ = 16 ∫ m(0) + 4 > 0` (independent of `p`),
`w1pSetELpNorm p (Ioi (σ * t)) (h2ToH1L (u t)) → 0` as `t → ∞` for every `1 ≤ p ≤ ∞`. -/
theorem tendsto_w1pSetELpNorm_right_halfline_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let σ : ℝ := 16 * (∫ x : ℝ, h2Momentum (u 0) x) + 4
    Tendsto (fun t ↦ w1pSetELpNorm p (Ioi (σ * t)) (h2ToH1L (u t))) atTop (𝓝 0) := by
  intro σ
  let M : ℝ := ∫ x : ℝ, h2Momentum (u 0) x
  have hM_nn : 0 ≤ M := integral_nonneg_of_ae hm0_nn
  have hσ_pos : 0 < σ := by dsimp only [σ, M]; positivity
  let v : ℝ := σ / 4
  have hv_ge : 4 * M + 1 ≤ v := by dsimp only [v, σ, M]; linarith
  let T : ℝ → ℝ := fun t ↦ 2 * exteriorVirialFun u ((σ / 4) * t) v 0
  have hT_lim : Tendsto T atTop (𝓝 0) := by
    have heq : T = fun t ↦ 2 * ∫ x : ℝ, tanhStepWeight ((x - (σ / 4) * t) / 4) *
        h2Momentum (u 0) x := by
      ext t; dsimp only [T]; rw [exteriorVirialFun_def]
      simp only [mul_zero, sub_zero]
    rw [heq]
    exact tendsto_exteriorVirial_initial_cutoff hσ_pos hm0_int
  have hbound : ∀ t : ℝ, 0 ≤ t →
      eLpNorm (h1ValueL (h2ToH1L (u t))) p (volume.restrict (Ioi (σ * t))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((σ / 2) * t)) * M) + ENNReal.ofReal (T t) ∧
      eLpNorm (h1DerivL (h2ToH1L (u t))) p (volume.restrict (Ioi (σ * t))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((σ / 2) * t)) * M) + ENNReal.ofReal (T t) := by
    intro t ht
    have hm_t := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht
    have hm_t_nn := h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t ht
    have hm_t_abs : ∫ y : ℝ, |h2Momentum (u t) y| = M :=
      integral_abs_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht
    have hanti := antitoneOn_exteriorVirialFun hb0 hb3 hu hw hm0_nn hm0_int ((σ / 4) * t) hv_ge
    have hI_le : exteriorVirialFun u ((σ / 4) * t) v t ≤
        exteriorVirialFun u ((σ / 4) * t) v 0 :=
      hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hwt_int : Integrable
        (fun x : ℝ ↦ tanhStepWeight ((x - (σ / 4) * t - v * t) / 4) * h2Momentum (u t) x)
        volume :=
      hm_t.bdd_mul (continuous_tanhStepWeight.comp
        (((continuous_id.sub continuous_const).sub continuous_const).div_const
          4)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (tanhStepWeight_nonneg _)]; exact tanhStepWeight_le_one _)
    have hwt_ge : ∀ x ∈ Ioi ((σ / 2) * t),
        (1 / 2 : ℝ) ≤ tanhStepWeight ((x - (σ / 4) * t - v * t) / 4) := fun x hx ↦ by
      refine half_le_tanhStepWeight ?_
      have hx' : (σ / 2) * t < x := mem_Ioi.mp hx
      dsimp only [v]; linarith
    have hl1_tail := l1SetNorm_le_mul_integral_of_weight measurableSet_Ioi
      (by norm_num : (0 : ℝ) < 1 / 2) hm_t_nn hm_t (fun _ ↦ tanhStepWeight_nonneg _)
      hwt_ge hwt_int
    rw [l1SetNorm_def, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← exteriorVirialFun_def] at hl1_tail
    have htail_le_T : ∫ x in Ioi ((σ / 2) * t), |h2Momentum (u t) x| ≤ T t :=
      hl1_tail.trans (mul_le_mul_of_nonneg_left hI_le zero_le_two)
    have hab : (σ / 2) * t ≤ σ * t := by nlinarith
    have hconv_pair := eLpNorm_restrict_Ioi_of_integrable_helmholtz hm_t hab hp
      (helmholtzConv1D_h2Momentum_ae (u t)) (helmholtzDerivConv1D_h2Momentum_ae (u t))
    have hdiff_eq : σ * t - (σ / 2) * t = (σ / 2) * t := by ring
    rw [hm_t_abs, hdiff_eq, h2ValueL_apply, h2DerivL_apply] at hconv_pair
    have hmono_ofReal : ENNReal.ofReal (∫ y in Ioi ((σ / 2) * t), |h2Momentum (u t) y|) ≤
        ENNReal.ofReal (T t) := ENNReal.ofReal_le_ofReal htail_le_T
    exact ⟨hconv_pair.1.trans (add_le_add le_rfl hmono_ofReal),
      hconv_pair.2.trans (add_le_add le_rfl hmono_ofReal)⟩
  have hrhs_lim := tendsto_ennreal_tail_add_zero (M := M) hσ_pos hT_lim
  have hval_lim : Tendsto
      (fun t ↦ eLpNorm (h1ValueL (h2ToH1L (u t))) p (volume.restrict (Ioi (σ * t))))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hbound t ht).1)
  have hder_lim : Tendsto
      (fun t ↦ eLpNorm (h1DerivL (h2ToH1L (u t))) p (volume.restrict (Ioi (σ * t))))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hbound t ht).2)
  have heq_w : (fun t ↦ w1pSetELpNorm p (Ioi (σ * t)) (h2ToH1L (u t))) =
      fun t ↦ eLpNorm (h1ValueL (h2ToH1L (u t))) p (volume.restrict (Ioi (σ * t))) +
        eLpNorm (h1DerivL (h2ToH1L (u t))) p (volume.restrict (Ioi (σ * t))) :=
    funext fun t ↦ w1pSetELpNorm_def p (Ioi (σ * t)) (h2ToH1L (u t))
  rw [heq_w]
  simpa only [add_zero] using hval_lim.add hder_lim

/-- `Theorem \ref{TH4}` (`preprint.tex` lines 286–294, right half-line): for `0 < b < 3` and any
global `H²(ℝ)` weak `b`-family solution `u` with `0 ≤ᵐ m(0)` and `m(0) ∈ L¹(ℝ)`, there exists a
universal threshold `σ > 0` (independent of `p`) such that
`lim_{t → ∞} ‖u(t)‖_{W^{1,p}(σ t, ∞)} = 0` for all `1 ≤ p ≤ ∞`. -/
theorem tendsto_w1pSetNorm_right_halfline_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    ∃ σ > 0, ∀ {p : ℝ≥0∞}, 1 ≤ p →
      Tendsto (fun t ↦ w1pSetNorm p (Ioi (σ * t)) (h2ToH1L (u t))) atTop (𝓝 0) := by
  let σ : ℝ := 16 * (∫ x : ℝ, h2Momentum (u 0) x) + 4
  have hM_nn : 0 ≤ ∫ x : ℝ, h2Momentum (u 0) x := integral_nonneg_of_ae hm0_nn
  refine ⟨σ, by dsimp only [σ]; positivity, fun {p} hp ↦ ?_⟩
  exact tendsto_w1pSetNorm_zero_of_tendsto_eLpNorm
    (tendsto_w1pSetELpNorm_right_halfline_zero hb0 hb3 hu hw hm0_nn hm0_int hp)

private lemma eLpNorm_two_sq_restrict_eq_setIntegral {S : Set ℝ} (hS : MeasurableSet S)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (eLpNorm f 2 (volume.restrict S)).toReal ^ 2 = ∫ x in S, (f x) ^ 2 := by
  have hfin : eLpNorm f 2 (volume.restrict S) < ⊤ :=
    (Lp.memLp f).restrict S |>.eLpNorm_lt_top
  have hpos : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hpow := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume.restrict S) hpos htop
    (Lp.aestronglyMeasurable f).restrict
  simp only [ENNReal.toReal_ofNat] at hpow
  have hlint : ∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in S, (f x) ^ 2) := by
    have hcongr : (fun x : ℝ ↦ ‖f x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal ((f x) ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (integrable_lp_two_sq f).integrableOn
      (.of_forall fun _ ↦ sq_nonneg _)]
  rw [hpow, hlint, ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _)
      (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _)]
  norm_num

private lemma h1SetNorm_le_w1pSetNorm_two {S : Set ℝ} (hS : MeasurableSet S)
    (v : W1p (volume : Measure ℝ) ⊤ 2) :
    h1SetNorm S v ≤ w1pSetNorm 2 S v := by
  rw [h1SetNorm_def, h1SetNormSq_def, w1pSetNorm_def]
  have hi1 : IntegrableOn (fun x : ℝ ↦ (h1ValueL v x) ^ 2) S volume :=
    (integrable_h1ValueL_sq v).integrableOn
  have hi2 : IntegrableOn (fun x : ℝ ↦ (h1DerivL v x) ^ 2) S volume :=
    (integrable_h1DerivL_sq v).integrableOn
  rw [integral_add hi1 hi2, ← eLpNorm_two_sq_restrict_eq_setIntegral hS (h1ValueL v),
    ← eLpNorm_two_sq_restrict_eq_setIntegral hS (h1DerivL v)]
  set a : ℝ := (eLpNorm (h1ValueL v) 2 (volume.restrict S)).toReal
  set b : ℝ := (eLpNorm (h1DerivL v) 2 (volume.restrict S)).toReal
  have hsq : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg))

/-- Specialization of `Theorem \ref{TH4}` (right half-line) to the `H¹(σ t, ∞)` norm (`p = 2`). -/
theorem tendsto_h1SetNorm_right_halfline_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    ∃ σ > 0, Tendsto (fun t ↦ h1SetNorm (Ioi (σ * t)) (h2ToH1L (u t))) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, hlim⟩ := tendsto_w1pSetNorm_right_halfline_zero hb0 hb3 hu hw hm0_nn hm0_int
  refine ⟨σ, hσ, squeeze_zero (fun _ ↦ h1SetNorm_nonneg _ _) (fun t ↦ ?_)
    (hlim (by norm_num : (1 : ℝ≥0∞) ≤ 2))⟩
  exact h1SetNorm_le_w1pSetNorm_two measurableSet_Ioi (h2ToH1L (u t))

/-! ### `Theorem \ref{TH4}`: exterior `W^{1,p}` decay on `(-∞, -σ t)` (`m₀ ≤ 0`) -/

private lemma reflectH2_initial_nonneg {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    ContinuousOn (fun s ↦ reflectH2 (u s)) (Ici 0) ∧
      IsWeakBFamilySolution b (fun s ↦ h2ToH1L (reflectH2 (u s))) ∧
      0 ≤ᵐ[volume] (h2Momentum (reflectH2 (u 0)) : ℝ → ℝ) ∧
      Integrable (h2Momentum (reflectH2 (u 0)) : ℝ → ℝ) volume := by
  refine ⟨reflectH2.continuous.comp_continuousOn hu, ?_, ?_, ?_⟩
  · have heq : (fun s ↦ h2ToH1L (reflectH2 (u s))) = fun s ↦ reflectH1 (h2ToH1L (u s)) :=
      funext fun s ↦ h2ToH1L_reflectH2 (u s)
    rw [heq]; exact isWeakBFamilySolution_reflectH1 hw
  · have hneg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hm0_np
    filter_upwards [h2Momentum_reflectH2_ae (u 0), hneg] with x hx hmx
    change 0 ≤ h2Momentum (reflectH2 (u 0)) x
    rw [hx]; exact neg_nonneg.mpr hmx
  · have hneg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hm0_int
    exact hneg.neg.congr (h2Momentum_reflectH2_ae (u 0)).symm

private lemma w1pSetELpNorm_Ioi_reflectH2_eq (p : ℝ≥0∞) (R : ℝ)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    w1pSetELpNorm p (Ioi R) (h2ToH1L (reflectH2 v)) =
      w1pSetELpNorm p (Iio (-R)) (h2ToH1L v) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Ioi R)) (volume.restrict (Iio (-R))) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (-R) = Ioi R := by ext x; simp
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Iio
  have h1 : eLpNorm (h1ValueL (h2ToH1L (reflectH2 v))) p (volume.restrict (Ioi R)) =
      eLpNorm (h1ValueL (h2ToH1L v)) p (volume.restrict (Iio (-R))) := by
    have hval_ae : (h1ValueL (h2ToH1L (reflectH2 v)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi R)]
        fun x ↦ -(h1ValueL (h2ToH1L v) (-x)) := by
      refine ((h2ValueL_reflectH2_ae v).mono fun x hx ↦ ?_).filter_mono
        (ae_mono Measure.restrict_le_self)
      rwa [← h2ValueL_apply, ← h2ValueL_apply]
    have hneg_eq : (fun x : ℝ ↦ -(h1ValueL (h2ToH1L v) (-x))) =
        -(fun x : ℝ ↦ h1ValueL (h2ToH1L v) (-x)) := rfl
    rw [eLpNorm_congr_ae hval_ae, hneg_eq, eLpNorm_neg]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (h1ValueL (h2ToH1L v))).restrict
      hmp
  have h2 : eLpNorm (h1DerivL (h2ToH1L (reflectH2 v))) p (volume.restrict (Ioi R)) =
      eLpNorm (h1DerivL (h2ToH1L v)) p (volume.restrict (Iio (-R))) := by
    have hder_ae : (h1DerivL (h2ToH1L (reflectH2 v)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi R)]
        fun x ↦ h1DerivL (h2ToH1L v) (-x) := by
      refine ((h2DerivL_reflectH2_ae v).mono fun x hx ↦ ?_).filter_mono
        (ae_mono Measure.restrict_le_self)
      rwa [← h2DerivL_apply, ← h2DerivL_apply]
    rw [eLpNorm_congr_ae hder_ae]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (h1DerivL (h2ToH1L v))).restrict
      hmp
  rw [w1pSetELpNorm_def, w1pSetELpNorm_def, h1, h2]

private lemma integral_h2Momentum_reflectH2 (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∫ x : ℝ, h2Momentum (reflectH2 v) x = -∫ x : ℝ, h2Momentum v x := by
  rw [integral_congr_ae (h2Momentum_reflectH2_ae v), integral_neg, integral_neg_eq_self _ volume]

/-- `Theorem \ref{TH4}` (`preprint.tex` line 292, extended `W^{1,p}` left half-line form): for
`0 < b < 3` and any global `H²(ℝ)` weak `b`-family solution `u` with `m(0) ≤ᵐ 0` and
`m(0) ∈ L¹(ℝ)`, setting `σ = 16 (-∫ m(0)) + 4 > 0` (independent of `p`),
`w1pSetELpNorm p (Iio (-(σ * t))) (h2ToH1L (u t)) → 0` as `t → ∞` for every `1 ≤ p ≤ ∞`. -/
theorem tendsto_w1pSetELpNorm_left_halfline_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let σ : ℝ := 16 * (-∫ x : ℝ, h2Momentum (u 0) x) + 4
    Tendsto (fun t ↦ w1pSetELpNorm p (Iio (-(σ * t))) (h2ToH1L (u t))) atTop (𝓝 0) := by
  obtain ⟨hv_cont, hv_sol, hv0_nn, hv0_int⟩ := reflectH2_initial_nonneg hu hw hm0_np hm0_int
  have hlim := tendsto_w1pSetELpNorm_right_halfline_zero hb0 hb3 hv_cont hv_sol hv0_nn hv0_int hp
  dsimp only at hlim ⊢
  rw [integral_h2Momentum_reflectH2] at hlim
  exact hlim.congr fun t ↦ w1pSetELpNorm_Ioi_reflectH2_eq p _ (u t)

/-- `Theorem \ref{TH4}` (`preprint.tex` line 292, left half-line): for `0 < b < 3` and any global
`H²(ℝ)` weak `b`-family solution `u` with `m(0) ≤ᵐ 0` and `m(0) ∈ L¹(ℝ)`, there exists a
universal threshold `σ > 0` (independent of `p`) such that
`lim_{t → ∞} ‖u(t)‖_{W^{1,p}(-∞, -σ t)} = 0` for all `1 ≤ p ≤ ∞`. -/
theorem tendsto_w1pSetNorm_left_halfline_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    ∃ σ > 0, ∀ {p : ℝ≥0∞}, 1 ≤ p →
      Tendsto (fun t ↦ w1pSetNorm p (Iio (-(σ * t))) (h2ToH1L (u t))) atTop (𝓝 0) := by
  let σ : ℝ := 16 * (-∫ x : ℝ, h2Momentum (u 0) x) + 4
  have hM_np : ∫ x : ℝ, h2Momentum (u 0) x ≤ 0 := integral_nonpos_of_ae hm0_np
  refine ⟨σ, by dsimp only [σ]; linarith, fun {p} hp ↦ ?_⟩
  exact tendsto_w1pSetNorm_zero_of_tendsto_eLpNorm
    (tendsto_w1pSetELpNorm_left_halfline_zero hb0 hb3 hu hw hm0_np hm0_int hp)

/-- Specialization of `Theorem \ref{TH4}` (left half-line) to the `H¹(-∞, -σ t)` norm
(`p = 2`). -/
theorem tendsto_h1SetNorm_left_halfline_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    ∃ σ > 0, Tendsto (fun t ↦ h1SetNorm (Iio (-(σ * t))) (h2ToH1L (u t))) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, hlim⟩ := tendsto_w1pSetNorm_left_halfline_zero hb0 hb3 hu hw hm0_np hm0_int
  refine ⟨σ, hσ, squeeze_zero (fun _ ↦ h1SetNorm_nonneg _ _) (fun t ↦ ?_)
    (hlim (by norm_num : (1 : ℝ≥0∞) ≤ 2))⟩
  exact h1SetNorm_le_w1pSetNorm_two measurableSet_Iio (h2ToH1L (u t))

/-! ### Non-vacuity and initial-data exterior cutoff checks on `sechSqMomentumH2` -/

/-- Explicit exterior threshold `σ = 16 * ∫ m(sechSqMomentumH2) + 4 = 36 > 0`. -/
theorem sigma_sechSqMomentumH2 :
    (16 : ℝ) * (∫ x : ℝ, h2Momentum sechSqMomentumH2 x) + 4 = 36 := by
  rw [integral_h2Momentum_sechSqMomentumH2]; norm_num

/-- Exterior virial cutoff limit on the nontrivial initial-data witness `sechSqMomentumH2` with
`σ = 36`. -/
theorem tendsto_exteriorVirial_cutoff_sechSqMomentumH2 :
    Tendsto (fun t : ℝ ↦
      ∫ x : ℝ, tanhStepWeight ((x - (36 / 4 : ℝ) * t) / 4) * h2Momentum sechSqMomentumH2 x)
      atTop (𝓝 0) := by
  have h0 := (tendsto_exteriorVirial_initial_cutoff (by norm_num : (0 : ℝ) < 36)
    integrable_h2Momentum_sechSqMomentumH2).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h0
  refine h0.congr fun t ↦ ?_
  ring

/-- Static exterior `W^{1,p}(36 t, ∞)` tail vanishing on `sechSqMomentumH2` for all `1 ≤ p ≤ ∞`. -/
theorem tendsto_w1pSetNorm_right_halfline_sechSqMomentumH2 {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Tendsto (fun t : ℝ ↦ w1pSetNorm p (Ioi (36 * t)) (h2ToH1L sechSqMomentumH2)) atTop (𝓝 0) := by
  refine tendsto_w1pSetNorm_zero_of_tendsto_eLpNorm ?_
  let M : ℝ := ∫ x : ℝ, |h2Momentum sechSqMomentumH2 x|
  have hm_int := integrable_h2Momentum_sechSqMomentumH2
  let T : ℝ → ℝ := fun t ↦ ∫ y in Ioi (18 * t), |h2Momentum sechSqMomentumH2 y|
  have hT_lim : Tendsto T atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ ∫ y : ℝ, (Ioi (18 * t)).indicator
        (fun z ↦ |h2Momentum sechSqMomentumH2 z|) y) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y : ℝ ↦ |h2Momentum sechSqMomentumH2 y|) ?_ ?_ hm_int.abs ?_
      · exact .of_forall fun t ↦
          hm_int.abs.aestronglyMeasurable.indicator measurableSet_Ioi
      · refine .of_forall fun t ↦ .of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) y)]
        by_cases hy : y ∈ Ioi (18 * t)
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]; exact abs_nonneg _
      · refine .of_forall fun y ↦ ?_
        have hev : ∀ᶠ t : ℝ in atTop,
            (Ioi (18 * t)).indicator (fun z ↦ |h2Momentum sechSqMomentumH2 z|) y = 0 := by
          filter_upwards [eventually_gt_atTop (y / 18)] with t ht
          have hy_not : y ∉ Ioi (18 * t) := by rw [mem_Ioi, not_lt]; linarith
          exact indicator_of_notMem hy_not _
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    rw [integral_zero] at h0
    refine h0.congr fun t ↦ ?_
    dsimp only [T]
    exact integral_indicator measurableSet_Ioi
  have hbound : ∀ t : ℝ, 0 ≤ t →
      eLpNorm (h1ValueL (h2ToH1L sechSqMomentumH2)) p (volume.restrict (Ioi (36 * t))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(18 * t)) * M) + ENNReal.ofReal (T t) ∧
      eLpNorm (h1DerivL (h2ToH1L sechSqMomentumH2)) p (volume.restrict (Ioi (36 * t))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(18 * t)) * M) + ENNReal.ofReal (T t) := by
    intro t ht
    have hab : 18 * t ≤ 36 * t := by linarith
    have hpair := eLpNorm_restrict_Ioi_of_integrable_helmholtz hm_int hab hp
      (helmholtzConv1D_h2Momentum_ae sechSqMomentumH2)
      (helmholtzDerivConv1D_h2Momentum_ae sechSqMomentumH2)
    rw [show (36 : ℝ) * t - 18 * t = 18 * t by ring, h2ValueL_apply, h2DerivL_apply] at hpair
    exact hpair
  have hrhs_lim : Tendsto (fun t : ℝ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-(18 * t)) * M) + ENNReal.ofReal (T t))
      atTop (𝓝 0) := by
    simpa only [show (36 : ℝ) / 2 = 18 by norm_num] using
      tendsto_ennreal_tail_add_zero (M := M) (by norm_num : (0 : ℝ) < 36) hT_lim
  have hval_lim : Tendsto
      (fun t ↦ eLpNorm (h1ValueL (h2ToH1L sechSqMomentumH2)) p (volume.restrict (Ioi (36 * t))))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hbound t ht).1)
  have hder_lim : Tendsto
      (fun t ↦ eLpNorm (h1DerivL (h2ToH1L sechSqMomentumH2)) p (volume.restrict (Ioi (36 * t))))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (.of_forall fun _ ↦ by positivity)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hbound t ht).2)
  have heq_w : (fun t ↦ w1pSetELpNorm p (Ioi (36 * t)) (h2ToH1L sechSqMomentumH2)) =
      fun t ↦ eLpNorm (h1ValueL (h2ToH1L sechSqMomentumH2)) p (volume.restrict (Ioi (36 * t))) +
        eLpNorm (h1DerivL (h2ToH1L sechSqMomentumH2)) p (volume.restrict (Ioi (36 * t))) :=
    funext fun t ↦ w1pSetELpNorm_def p (Ioi (36 * t)) (h2ToH1L sechSqMomentumH2)
  rw [heq_w]
  simpa only [add_zero] using hval_lim.add hder_lim

/-- Joint non-vacuity check for `Theorem \ref{TH4}`: any global `H²(ℝ)` weak `b`-family solution
`u` (`0 < b < 3`) with initial data `u 0 = sechSqMomentumH2` satisfies `u 0 ≠ 0`, `m(0) ≥ 0` a.e.,
`m(0) ∈ L¹(ℝ)`, and `w1pSetNorm p (Ioi (36 * t)) (h2ToH1L (u t)) → 0` universally for all
`1 ≤ p ≤ ∞`. -/
theorem tendsto_w1pSetNorm_right_halfline_zero_of_eq_sechSqMomentumH2
    {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hu0 : u 0 = sechSqMomentumH2) :
    u 0 ≠ 0 ∧
    0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ) ∧
    Integrable (h2Momentum (u 0) : ℝ → ℝ) volume ∧
    (∀ {p : ℝ≥0∞}, 1 ≤ p →
      Tendsto (fun t ↦ w1pSetNorm p (Ioi (36 * t)) (h2ToH1L (u t))) atTop (𝓝 0)) := by
  have hne : u 0 ≠ 0 := hu0 ▸ sechSqMomentumH2_ne_zero
  have hm_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ) :=
    hu0 ▸ h2Momentum_sechSqMomentumH2_nonneg
  have hm_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume :=
    hu0 ▸ integrable_h2Momentum_sechSqMomentumH2
  refine ⟨hne, hm_nn, hm_int, fun {p} hp ↦ ?_⟩
  have hlim := tendsto_w1pSetELpNorm_right_halfline_zero hb0 hb3 hu hw hm_nn hm_int hp
  have hσ : 16 * (∫ x : ℝ, h2Momentum (u 0) x) + 4 = 36 := by
    rw [hu0]; exact sigma_sechSqMomentumH2
  dsimp only at hlim
  rw [hσ] at hlim
  exact tendsto_w1pSetNorm_zero_of_tendsto_eLpNorm hlim

end Papers.arxiv_2408_07043
