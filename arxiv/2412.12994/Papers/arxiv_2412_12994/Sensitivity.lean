/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Carbajal, José Luis Romero, "Model
   agnostic signal encoding by leaky integrate and fire, performance and uncertainty",
   arXiv:2412.12994, https://arxiv.org/abs/2412.12994, DOI:
   https://doi.org/10.1016/j.acha.2026.101856. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12994.Sampler

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sensitivity to Leakage and Spike Uncertainties, and Wiener Amalgam Norms

This module formalizes the sensitivity estimates from Section 3.1 (together with the Wiener
amalgam convolution bound used in Section 3.3) of Carbajal–Romero (`arXiv:2412.12994`):

1. **Leakage sensitivity (`lem:leakage`)**: pointwise and `L^∞` stability of the potential
   `potential τ q α θ` under perturbations of the leakage parameter `α` around `α₀` within
   `[α₀ - Δ_α, α₀ + Δ_α]` (`α₀ - Δ_α > 0`):
   `‖u_{τ,α} - u_{τ,α₀}‖_∞ ≤ θ * Δ_α * (n / (α₀ - Δ_α))`.
2. **Wiener amalgam norms and convolution bound**: `wienerAmalgamL1Linf` (`W(L¹, L^∞)`) and
   `wienerAmalgamLinfL1` (`W(L^∞, L¹)`), continuity of unit-interval norm averages for `L^∞`
   functions, `‖K * g‖_∞ ≤ ‖K‖_{W(L^∞, L¹)} * ‖g‖_{W(L¹, L^∞)}`, and the explicit bound
   `‖bandAnsatzKernel ψ 1 α₀‖_{W(L^∞, L¹)} ≤ wienerCutoffConst * (α₀ + 1) * C` (`7 (α₀ + 1) C`)
   for any `IsFreqCutoff ψ C`.
3. **Spike location sensitivity (`lem:spikes`)**: unit-interval and `W(L¹, L^∞)` stability
   `‖u_{τ,α} - u_{τ',α}‖_{W(L¹, L^∞)} ≤ spikeUncertainty τ τ' * θ * (α + 4 * n)` for strictly
   increasing nonnegative spike trains `τ, τ' : Fin n → ℝ`.

## Main declarations

- `Papers.«arxiv-2412.12994».norm_potential_sub_le`,
  `Papers.«arxiv-2412.12994».potential_leakage_linfty_bound`
- `Papers.«arxiv-2412.12994».wienerAmalgamL1Linf`,
  `Papers.«arxiv-2412.12994».wienerAmalgamLinfL1`,
  `Papers.«arxiv-2412.12994».wienerCutoffConst`
- `Papers.«arxiv-2412.12994».convolution_wienerAmalgam_linfty_le`,
  `Papers.«arxiv-2412.12994».wienerAmalgamLinfL1_bandAnsatzKernel_le`
- `Papers.«arxiv-2412.12994».integral_norm_potential_sub_le`,
  `Papers.«arxiv-2412.12994».potential_spike_wienerAmalgam_bound`,
  `Papers.«arxiv-2412.12994».norm_convolution_bandAnsatzKernel_potential_sub_le`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Convolution ENNReal

namespace Papers.arxiv_2412_12994

open Gevrey

/-! ### Section 1: Sensitivity to Leakage Intensity -/

private lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have hx_le : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ hx_le (Real.exp_pos x).le

private lemma abs_exp_neg_mul_sub_le_of_le {a b γ_low s : ℝ} (hγ : 0 < γ_low)
    (ha : γ_low ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) :
    |Real.exp (-a * s) - Real.exp (-b * s)| ≤ (b - a) / γ_low := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun γ ↦ Real.exp (-γ * s)
    have hcont : ContinuousOn g (Set.Icc a b) := by fun_prop
    have hderiv : ∀ γ ∈ Set.Ioo a b, HasDerivAt g (-s * Real.exp (-γ * s)) γ := fun γ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x * s) (-s) γ := by
        simpa using ((hasDerivAt_id γ).neg.mul_const s)
      simpa [g, mul_comm] using h1.exp
    obtain ⟨γ, hγ_mem, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hderiv
    have hdiff : g b - g a = (-s * Real.exp (-γ * s)) * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      exact ((eq_div_iff hne).mp hslope).symm
    have hγ_pos : 0 < γ := hγ.trans_le (ha.trans hγ_mem.1.le)
    have hγ_ge : γ_low ≤ γ := ha.trans hγ_mem.1.le
    have hmul : s * Real.exp (-γ * s) ≤ 1 / γ_low := by
      have h1 : s * Real.exp (-γ * s) = (1 / γ) * ((γ * s) * Real.exp (-(γ * s))) := by
        field_simp
      rw [h1]
      have h2 := mul_exp_neg_le_one (γ * s)
      have h3 : (1 / γ) * ((γ * s) * Real.exp (-(γ * s))) ≤ 1 / γ :=
        mul_le_of_le_one_right (one_div_nonneg.mpr hγ_pos.le) h2
      exact h3.trans (one_div_le_one_div_of_le hγ hγ_ge)
    have habs : |g a - g b| = (s * Real.exp (-γ * s)) * (b - a) := by
      rw [abs_sub_comm, hdiff, abs_mul, abs_mul, abs_neg, abs_of_nonneg hs,
        abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (sub_nonneg.mpr hab)]
    change |g a - g b| ≤ (b - a) / γ_low
    rw [habs]
    calc
      (s * Real.exp (-γ * s)) * (b - a) ≤ (1 / γ_low) * (b - a) :=
        mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr hab)
      _ = (b - a) / γ_low := by ring

private lemma abs_exp_neg_mul_sub_le {α α₀ γ_low s : ℝ} (hγ : 0 < γ_low)
    (hα : γ_low ≤ α) (hα₀ : γ_low ≤ α₀) (hs : 0 ≤ s) :
    |Real.exp (-α * s) - Real.exp (-α₀ * s)| ≤ |α - α₀| / γ_low := by
  rcases le_total α α₀ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact abs_exp_neg_mul_sub_le_of_le hγ hα hle hs
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_exp_neg_mul_sub_le_of_le hγ hα₀ hle hs

/-- Pointwise leakage sensitivity bound:
`‖u_{τ,α}(t) - u_{τ,α₀}(t)‖ ≤ θ * Δ_α * (n / (α₀ - Δ_α))`. -/
theorem norm_potential_sub_le {n : ℕ} (τ : Fin n → ℝ) {q : Fin n → ℂ} (hq : ∀ k, ‖q k‖ = 1)
    {α α₀ Δ_α θ : ℝ} (hΔ : |α - α₀| ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α) (hθ : 0 ≤ θ) (t : ℝ) :
    ‖potential τ q α θ t - potential τ q α₀ θ t‖ ≤ θ * Δ_α * (n / (α₀ - Δ_α)) := by
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hΔ
  have hα_ge : α₀ - Δ_α ≤ α := by linarith [(abs_le.mp hΔ).1]
  have hα₀_ge : α₀ - Δ_α ≤ α₀ := by linarith
  rw [potential_def, potential_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hθ, ← Finset.sum_sub_distrib]
  have hsum : ‖∑ k : Fin n,
      ((if τ k ≤ t then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0) -
        (if τ k ≤ t then q k * Complex.exp ((α₀ : ℂ) * ((τ k : ℂ) - t)) else 0))‖ ≤
      (n : ℝ) * (Δ_α / (α₀ - Δ_α)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ k : Fin n,
          ‖(if τ k ≤ t then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0) -
            (if τ k ≤ t then q k * Complex.exp ((α₀ : ℂ) * ((τ k : ℂ) - t)) else 0)‖
        ≤ ∑ _k : Fin n, Δ_α / (α₀ - Δ_α) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk : τ k ≤ t
          · simp only [hk, ↓reduceIte, ← mul_sub, norm_mul, hq k, one_mul]
            have hre1 : (α : ℂ) * ((τ k : ℂ) - t) = ((-α * (t - τ k) : ℝ) : ℂ) := by
              push_cast; ring
            have hre2 : (α₀ : ℂ) * ((τ k : ℂ) - t) = ((-α₀ * (t - τ k) : ℝ) : ℂ) := by
              push_cast; ring
            rw [hre1, hre2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
            exact (abs_exp_neg_mul_sub_le hα_low hα_ge hα₀_ge (sub_nonneg.mpr hk)).trans
              (div_le_div_of_nonneg_right hΔ hα_low.le)
          · simp only [hk, ↓reduceIte, sub_zero, norm_zero]
            exact div_nonneg hΔ_nn hα_low.le
      _ = (n : ℝ) * (Δ_α / (α₀ - Δ_α)) := by simp
  calc
    θ * ‖∑ k : Fin n,
        ((if τ k ≤ t then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0) -
          (if τ k ≤ t then q k * Complex.exp ((α₀ : ℂ) * ((τ k : ℂ) - t)) else 0))‖
      ≤ θ * ((n : ℝ) * (Δ_α / (α₀ - Δ_α))) := mul_le_mul_of_nonneg_left hsum hθ
    _ = θ * Δ_α * ((n : ℝ) / (α₀ - Δ_α)) := by ring

/-- `L^∞` leakage sensitivity bound:
`‖u_{τ,α} - u_{τ,α₀}‖_∞ ≤ θ * Δ_α * (n / (α₀ - Δ_α))`. -/
theorem potential_leakage_linfty_bound {n : ℕ} (τ : Fin n → ℝ) {q : Fin n → ℂ}
    (hq : ∀ k, ‖q k‖ = 1) {α α₀ Δ_α θ : ℝ} (hΔ : |α - α₀| ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (hθ : 0 ≤ θ) :
    linftyNorm (fun t ↦ potential τ q α θ t - potential τ q α₀ θ t) ≤
      θ * Δ_α * (n / (α₀ - Δ_α)) := by
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hΔ
  have hmeas : AEStronglyMeasurable (fun t ↦ potential τ q α θ t - potential τ q α₀ θ t) volume :=
    ((measurable_potential τ q α θ).sub (measurable_potential τ q α₀ θ)).aestronglyMeasurable
  exact linftyNorm_le_of_ae_bound (by positivity) hmeas
    (ae_of_all _ (norm_potential_sub_le τ hq hΔ hα_low hθ))

/-! ### Section 2: Wiener Amalgam Norms and Convolution Bounds -/

/-- Wiener amalgam norm `‖g‖_{W(L¹, L^∞)} = esssup_{x ∈ ℝ} ∫_{x - 1/2}^{x + 1/2} ‖g(t)‖ dt`. -/
noncomputable def wienerAmalgamL1Linf (g : ℝ → ℂ) : ℝ :=
  (eLpNormEssSup (fun x : ℝ ↦ ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), ‖g t‖) volume).toReal

theorem wienerAmalgamL1Linf_def (g : ℝ → ℂ) :
    wienerAmalgamL1Linf g =
      (eLpNormEssSup
        (fun x : ℝ ↦ ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), ‖g t‖) volume).toReal := rfl

theorem wienerAmalgamL1Linf_nonneg (g : ℝ → ℂ) : 0 ≤ wienerAmalgamL1Linf g :=
  ENNReal.toReal_nonneg

theorem wienerAmalgamL1Linf_le_of_bound {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x : ℝ, ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), ‖g t‖ ≤ M) :
    wienerAmalgamL1Linf g ≤ M := by
  rw [wienerAmalgamL1Linf_def]
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)]
  exact hbound x

theorem continuous_integral_Icc_norm {g : ℝ → ℂ} (hg : MemLp g ∞ volume) :
    Continuous (fun x : ℝ ↦ ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), ‖g t‖) := by
  have heq : (fun x : ℝ ↦ ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), ‖g t‖) =
      fun x : ℝ ↦ (∫ t in (0 : ℝ)..(x + 1 / 2), ‖g t‖) -
        (∫ t in (0 : ℝ)..(x - 1 / 2), ‖g t‖) := by
    ext x
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have h1 := memLp_top_intervalIntegrable_norm hg 0 (x - 1 / 2)
    have h2 := memLp_top_intervalIntegrable_norm hg (x - 1 / 2) (x + 1 / 2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  rw [heq]
  have hprim : Continuous (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, ‖g t‖) :=
    intervalIntegral.continuous_primitive (fun a b ↦ memLp_top_intervalIntegrable_norm hg a b) 0
  exact (hprim.comp (continuous_id.add continuous_const)).sub
    (hprim.comp (continuous_id.sub continuous_const))

theorem integral_Icc_norm_le_linftyNorm {g : ℝ → ℂ} (hg : MemLp g ∞ volume) (x : ℝ) :
    ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), ‖g t‖ ≤ linftyNorm g := by
  rw [integral_Icc_eq_integral_Ioc]
  have hint : IntegrableOn (fun t : ℝ ↦ ‖g t‖) (Set.Ioc (x - 1 / 2) (x + 1 / 2)) :=
    memLp_top_integrableOn_Ioc_norm hg _ _
  have hconst : IntegrableOn (fun _ : ℝ ↦ linftyNorm g) (Set.Ioc (x - 1 / 2) (x + 1 / 2)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hae : (fun t : ℝ ↦ ‖g t‖) ≤ᵐ[volume.restrict (Set.Ioc (x - 1 / 2) (x + 1 / 2))]
      fun _ ↦ linftyNorm g :=
    ae_restrict_of_ae (ae_norm_le_linftyNorm hg)
  refine (integral_mono_ae hint hconst hae).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
  ring

theorem wienerAmalgamL1Linf_le_linftyNorm {g : ℝ → ℂ} (hg : MemLp g ∞ volume) :
    wienerAmalgamL1Linf g ≤ linftyNorm g :=
  wienerAmalgamL1Linf_le_of_bound (linftyNorm_nonneg g) (integral_Icc_norm_le_linftyNorm hg)

theorem integral_Icc_norm_le_wienerAmalgamL1Linf {g : ℝ → ℂ} (hg : MemLp g ∞ volume) (x : ℝ) :
    ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), ‖g t‖ ≤ wienerAmalgamL1Linf g := by
  let φ : ℝ → ℝ := fun y ↦ ∫ t in Set.Icc (y - 1 / 2) (y + 1 / 2), ‖g t‖
  have hcont : Continuous φ := continuous_integral_Icc_norm hg
  have hne_top : eLpNormEssSup φ volume ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := linftyNorm g)) ?_
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)]
    exact integral_Icc_norm_le_linftyNorm hg y
  have hae : ∀ᵐ y ∂volume, φ y ≤ wienerAmalgamL1Linf g := by
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with y hy
    have hφ_nn : 0 ≤ φ y := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    have hy' := ENNReal.toReal_mono hne_top hy
    rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Real.norm_of_nonneg hφ_nn] at hy'
    exact hy'
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : ℝ | wienerAmalgamL1Linf g < φ y} := isOpen_lt continuous_const hcont
  have hpos : 0 < volume {y : ℝ | wienerAmalgamL1Linf g < φ y} := hopen.measure_pos volume ⟨x, hlt⟩
  have hzero : volume {y : ℝ | wienerAmalgamL1Linf g < φ y} = 0 :=
    measure_mono_null (fun _ hy ↦ not_le.mpr hy) (ae_iff.mp hae)
  exact hpos.ne' hzero

/-- Wiener amalgam norm `‖K‖_{W(L^∞, L¹)} = ∑_{k ∈ ℤ} ‖K‖_{L^∞([k - 1/2, k + 1/2])}`. -/
noncomputable def wienerAmalgamLinfL1 (K : ℝ → ℂ) : ℝ :=
  ∑' k : ℤ, linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K

theorem wienerAmalgamLinfL1_def (K : ℝ → ℂ) :
    wienerAmalgamLinfL1 K =
      ∑' k : ℤ, linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K := rfl

theorem wienerAmalgamLinfL1_nonneg (K : ℝ → ℂ) : 0 ≤ wienerAmalgamLinfL1 K :=
  tsum_nonneg fun _ ↦ linftyNormOn_nonneg _ _

theorem memLp_top_Icc_of_continuous {K : ℝ → ℂ} (hK : Continuous K) (a b : ℝ) :
    MemLp K ∞ (volume.restrict (Set.Icc a b)) := by
  rcases lt_or_ge b a with hlt | hle
  · rw [Set.Icc_eq_empty (not_le.mpr hlt), Measure.restrict_empty]
    exact memLp_top_of_bound (aestronglyMeasurable_zero_measure K) 0 (by simp)
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hle⟩
      (continuous_norm.comp hK).continuousOn
    refine memLp_top_of_bound hK.aestronglyMeasurable.restrict ‖K x₀‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hx₀ hx

theorem linftyNormOn_Icc_eq_sSup_of_continuous {K : ℝ → ℂ} (hK : Continuous K) {a b : ℝ}
    (hab : a < b) :
    linftyNormOn (Set.Icc a b) K = sSup ((fun x ↦ ‖K x‖) '' Set.Icc a b) := by
  let S : Set ℝ := (fun x ↦ ‖K x‖) '' Set.Icc a b
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_norm.comp hK).continuousOn
  have hS_max : sSup S = ‖K x₀‖ :=
    le_antisymm (csSup_le (hne.image _) (by rintro r ⟨x, hx, rfl⟩; exact hx₀_max hx))
      (le_csSup (isCompact_Icc.image (continuous_norm.comp hK)).bddAbove ⟨x₀, hx₀_mem, rfl⟩)
  rw [hS_max]
  refine le_antisymm ?_ ?_
  · refine linftyNormOn_le_of_ae_bound (norm_nonneg _) hK.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hx₀_max hx
  · have hmem : MemLp K ∞ (volume.restrict (Set.Icc a b)) := memLp_top_Icc_of_continuous hK a b
    have hne_top : eLpNormEssSup K (volume.restrict (Set.Icc a b)) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top hK.aestronglyMeasurable.restrict]
      exact hmem.eLpNorm_lt_top.ne
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖K x‖ ≤ linftyNormOn (Set.Icc a b) K := by
      filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := volume.restrict (Set.Icc a b))] with x hx
      have hx' := ENNReal.toReal_mono hne_top hx
      rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm,
        ← eLpNorm_exponent_top hK.aestronglyMeasurable.restrict] at hx'
      exact hx'
    by_contra hlt
    push Not at hlt
    let U : Set ℝ := {x : ℝ | linftyNormOn (Set.Icc a b) K < ‖K x‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp hK)
    have hIoo_ne : (U ∩ Set.Ioo a b).Nonempty := by
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open x₀ hlt
      rcases lt_or_eq_of_le hx₀_mem.1 with hax₀ | hax₀
      · rcases lt_or_eq_of_le hx₀_mem.2 with hx₀b | hx₀b
        · exact ⟨x₀, hlt, hax₀, hx₀b⟩
        · let y := max ((a + b) / 2) (b - δ / 2)
          have hy_mem : y ∈ Set.Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
            max_lt (by linarith) (by linarith)⟩
          have hy_dist : dist y x₀ < δ := by
            rw [hx₀b, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy_mem.2.le), neg_sub]
            have : b - δ / 2 ≤ y := le_max_right _ _
            linarith
          exact ⟨y, hδ_ball hy_dist, hy_mem⟩
      · let y := min ((a + b) / 2) (a + δ / 2)
        have hy_mem : y ∈ Set.Ioo a b := ⟨lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
        have hy_dist : dist y x₀ < δ := by
          rw [← hax₀, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_mem.1.le)]
          have : y ≤ a + δ / 2 := min_le_right _ _
          linarith
        exact ⟨y, hδ_ball hy_dist, hy_mem⟩
    have hpos : 0 < volume.restrict (Set.Icc a b) (U ∩ Set.Ioo a b) := by
      rw [Measure.restrict_apply (hU_open.inter isOpen_Ioo).measurableSet,
        Set.inter_eq_left.mpr (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self)]
      exact (hU_open.inter isOpen_Ioo).measure_pos volume hIoo_ne
    have hzero : volume.restrict (Set.Icc a b) (U ∩ Set.Ioo a b) = 0 :=
      measure_mono_null Set.inter_subset_left
        (measure_mono_null (fun _ hy ↦ not_le.mpr hy) (ae_iff.mp hae))
    exact hpos.ne' hzero

/-- For continuous `K`, `wienerAmalgamLinfL1 K` matches
`∑_{k ∈ ℤ} sup_{y ∈ [-1/2, 1/2]} ‖K (y - k)‖`. -/
theorem wienerAmalgamLinfL1_eq_tsum_sSup {K : ℝ → ℂ} (hK : Continuous K) :
    wienerAmalgamLinfL1 K =
      ∑' k : ℤ, sSup ((fun y ↦ ‖K (y - k)‖) '' Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  rw [wienerAmalgamLinfL1_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hlt : ((-k : ℤ) : ℝ) - 1 / 2 < ((-k : ℤ) : ℝ) + 1 / 2 := by linarith
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [linftyNormOn_Icc_eq_sSup_of_continuous hK (show -(k : ℝ) - 1 / 2 < -(k : ℝ) + 1 / 2 by
    linarith)]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨x + k, ⟨by linarith, by linarith⟩, ?_⟩
    ring_nf
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨y - k, ⟨by linarith, by linarith⟩, ?_⟩
    ring_nf

private lemma iUnion_Ioc_half_eq_univ :
    (⋃ k : ℤ, Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  refine ⟨Int.ceil (x - 1 / 2), ?_, ?_⟩
  · have h1 := Int.ceil_lt_add_one (x - 1 / 2)
    linarith
  · have h2 := Int.le_ceil (x - 1 / 2)
    linarith

private lemma pairwise_disjoint_Ioc_half :
    Pairwise (fun j k : ℤ ↦
      Disjoint (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2))
        (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))) := by
  intro j k hne
  rw [Set.disjoint_left]
  intro x hxj hxk
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [hxj.2, hxk.1]
  · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [hxj.1, hxk.2]

private lemma integral_Ioc_norm_sub_le_wienerAmalgamL1Linf {g : ℝ → ℂ} (hg : MemLp g ∞ volume)
    (t : ℝ) (k : ℤ) :
    ∫ x in Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), ‖g (t - x)‖ ≤ wienerAmalgamL1Linf g := by
  have hle1 : (k : ℝ) - 1 / 2 ≤ (k : ℝ) + 1 / 2 := by linarith
  have hle2 : t - (k : ℝ) - 1 / 2 ≤ t - (k : ℝ) + 1 / 2 := by linarith
  rw [← intervalIntegral.integral_of_le hle1,
    intervalIntegral.integral_comp_sub_left (fun u ↦ ‖g u‖) t,
    show t - ((k : ℝ) + 1 / 2) = t - k - 1 / 2 by ring,
    show t - ((k : ℝ) - 1 / 2) = t - k + 1 / 2 by ring,
    intervalIntegral.integral_of_le hle2, ← integral_Icc_eq_integral_Ioc]
  exact integral_Icc_norm_le_wienerAmalgamL1Linf hg (t - k)

/-- Wiener amalgam convolution bound:
`‖K * g‖_∞ ≤ ‖K‖_{W(L^∞, L¹)} * ‖g‖_{W(L¹, L^∞)}`. -/
theorem convolution_wienerAmalgam_linfty_le {K g : ℝ → ℂ} (hK : Integrable K)
    (hK_loc : ∀ k : ℤ,
      MemLp K ∞ (volume.restrict (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))))
    (hK_sum : Summable (fun k : ℤ ↦
      linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K))
    (hg : MemLp g ∞ volume) (t : ℝ) :
    ‖MeasureTheory.convolution K g (ContinuousLinearMap.mul ℂ ℂ) volume t‖ ≤
      wienerAmalgamLinfL1 K * wienerAmalgamL1Linf g := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hex : ConvolutionExistsAt K g t L volume :=
    ConvolutionExists.of_memLp_memLp L (memLp_one_iff_integrable.mpr hK) hg t
  have hint_prod : Integrable (fun x : ℝ ↦ K x * g (t - x)) := by
    simpa [ConvolutionExistsAt, L] using hex
  have hint_norm : Integrable (fun x : ℝ ↦ ‖K x‖ * ‖g (t - x)‖) := by
    simpa only [norm_mul] using hint_prod.norm
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hnorm_le : ‖∫ x : ℝ, K x * g (t - x)‖ ≤ ∫ x : ℝ, ‖K x‖ * ‖g (t - x)‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul]
  let S : ℤ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  have hunion : (∫ x : ℝ, ‖K x‖ * ‖g (t - x)‖) =
      ∑' k : ℤ, ∫ x in S k, ‖K x‖ * ‖g (t - x)‖ := by
    rw [← setIntegral_univ, ← iUnion_Ioc_half_eq_univ]
    exact integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_half
      hint_norm.integrableOn
  have hpiece : ∀ k : ℤ, (∫ x in S k, ‖K x‖ * ‖g (t - x)‖) ≤
      linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K * wienerAmalgamL1Linf g := by
    intro k
    let M_k := linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K
    have hK_mem := hK_loc k
    have hne_top : eLpNormEssSup K (volume.restrict (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))) ≠
        ⊤ := by
      rw [← eLpNorm_exponent_top hK_mem.aestronglyMeasurable]
      exact hK_mem.eLpNorm_lt_top.ne
    have hae_K : ∀ᵐ x ∂(volume.restrict (S k)), ‖K x‖ ≤ M_k := by
      have hae_Icc : ∀ᵐ x ∂(volume.restrict (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))),
          ‖K x‖ ≤ M_k := by
        filter_upwards [ae_le_eLpNormEssSup (f := K)
          (μ := volume.restrict (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)))] with x hx
        have hx' := ENNReal.toReal_mono hne_top hx
        rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm,
          ← eLpNorm_exponent_top hK_mem.aestronglyMeasurable] at hx'
        exact hx'
      exact ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hae_Icc
    have hg_meas : AEStronglyMeasurable (fun x : ℝ ↦ g (t - x)) volume :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving
    have hg_mem : MemLp (fun x : ℝ ↦ g (t - x)) ∞ volume :=
      memLp_top_of_bound hg_meas (linftyNorm g)
        ((Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
          (ae_norm_le_linftyNorm hg))
    have hg_int : IntegrableOn (fun x : ℝ ↦ ‖g (t - x)‖) (S k) :=
      (memLp_top_integrableOn_of_finite_measure measure_Ioc_lt_top hg_mem).norm
    have hint_rhs : IntegrableOn (fun x : ℝ ↦ M_k * ‖g (t - x)‖) (S k) := hg_int.const_mul M_k
    have hae_mul : (fun x : ℝ ↦ ‖K x‖ * ‖g (t - x)‖) ≤ᵐ[volume.restrict (S k)]
        fun x ↦ M_k * ‖g (t - x)‖ := by
      filter_upwards [hae_K] with x hx
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have h1 := integral_mono_ae hint_norm.integrableOn hint_rhs hae_mul
    rw [integral_const_mul] at h1
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (integral_Ioc_norm_sub_le_wienerAmalgamL1Linf hg t k)
      (linftyNormOn_nonneg _ _)
  have hsum_lhs : Summable (fun k : ℤ ↦ ∫ x in S k, ‖K x‖ * ‖g (t - x)‖) :=
    (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_half
      hint_norm.integrableOn).summable
  have hsum_rhs : Summable (fun k : ℤ ↦
      linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K * wienerAmalgamL1Linf g) :=
    hK_sum.mul_right (wienerAmalgamL1Linf g)
  calc
    ‖∫ x : ℝ, K x * g (t - x)‖ ≤ ∫ x : ℝ, ‖K x‖ * ‖g (t - x)‖ := hnorm_le
    _ = ∑' k : ℤ, ∫ x in S k, ‖K x‖ * ‖g (t - x)‖ := hunion
    _ ≤ ∑' k : ℤ, linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K *
          wienerAmalgamL1Linf g := hsum_lhs.tsum_le_tsum hpiece hsum_rhs
    _ = wienerAmalgamLinfL1 K * wienerAmalgamL1Linf g := by
        rw [wienerAmalgamLinfL1_def, tsum_mul_right]

theorem convolution_wienerAmalgam_linfty_le_of_continuous {K g : ℝ → ℂ} (hK_int : Integrable K)
    (hK_cont : Continuous K)
    (hK_sum : Summable (fun k : ℤ ↦
      linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K))
    (hg : MemLp g ∞ volume) (t : ℝ) :
    ‖MeasureTheory.convolution K g (ContinuousLinearMap.mul ℂ ℂ) volume t‖ ≤
      wienerAmalgamLinfL1 K * wienerAmalgamL1Linf g :=
  convolution_wienerAmalgam_linfty_le hK_int (fun _k ↦ memLp_top_Icc_of_continuous hK_cont _ _)
    hK_sum hg t

theorem linftyNorm_convolution_wienerAmalgam_le {K g : ℝ → ℂ} (hK : Integrable K)
    (hK_loc : ∀ k : ℤ,
      MemLp K ∞ (volume.restrict (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))))
    (hK_sum : Summable (fun k : ℤ ↦
      linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) K))
    (hg : MemLp g ∞ volume) :
    linftyNorm (MeasureTheory.convolution K g (ContinuousLinearMap.mul ℂ ℂ) volume) ≤
      wienerAmalgamLinfL1 K * wienerAmalgamL1Linf g :=
  linftyNorm_le_of_ae_bound
    (mul_nonneg (wienerAmalgamLinfL1_nonneg K) (wienerAmalgamL1Linf_nonneg g))
    (hK.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ) hg.aestronglyMeasurable)
    (ae_of_all _ (convolution_wienerAmalgam_linfty_le hK hK_loc hK_sum hg))

/-- Exact definite integral of `exp (-√y)` on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem intervalIntegral_exp_neg_sqrt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ y in a..b, Real.exp (-Real.sqrt y) =
      2 * (Real.sqrt a + 1) * Real.exp (-Real.sqrt a) -
        2 * (Real.sqrt b + 1) * Real.exp (-Real.sqrt b) := by
  let F : ℝ → ℝ := fun y ↦ -2 * (Real.sqrt y + 1) * Real.exp (-Real.sqrt y)
  have hcont : ContinuousOn F (Set.Icc a b) := by fun_prop
  have hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt F (Real.exp (-Real.sqrt y)) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_le_of_lt ha hy.1
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := Real.hasDerivAt_sqrt hy_pos.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * (Real.sqrt x + 1))
        (-2 * (1 / (2 * Real.sqrt y))) y := by
      simpa using (hsqrt.add_const (1 : ℝ)).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.sqrt x))
        (Real.exp (-Real.sqrt y) * (-(1 / (2 * Real.sqrt y)))) y :=
      hsqrt.neg.exp
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hsq_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) volume a b :=
    (show Continuous (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) by fun_prop).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  dsimp only [F]
  ring

private lemma summable_and_tsum_exp_neg_sqrt_shift :
    Summable (fun m : ℕ ↦ Real.exp (-Real.sqrt ((m : ℝ) + 3 / 2))) ∧
      ∑' m : ℕ, Real.exp (-Real.sqrt ((m : ℝ) + 3 / 2)) ≤ 2 := by
  have hsum_int : ∀ M : ℕ,
      (∑ m ∈ Finset.range M,
        ∫ y in ((m : ℝ) + 1 / 2)..((m : ℝ) + 3 / 2), Real.exp (-Real.sqrt y)) =
      ∫ y in (1 / 2 : ℝ)..((M : ℝ) + 1 / 2), Real.exp (-Real.sqrt y) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have heq : (k : ℝ) + 3 / 2 = ((k + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
      rw [heq]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((show Continuous (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) by fun_prop).intervalIntegrable
          _ _)
        ((show Continuous (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) by fun_prop).intervalIntegrable
          _ _)
  have hle_sum : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, Real.exp (-Real.sqrt ((m : ℝ) + 3 / 2)) ≤ 2 := by
    intro M
    have hterm : ∀ m ∈ Finset.range M,
        Real.exp (-Real.sqrt ((m : ℝ) + 3 / 2)) ≤
          ∫ y in ((m : ℝ) + 1 / 2)..((m : ℝ) + 3 / 2), Real.exp (-Real.sqrt y) := by
      intro m _
      have hm1 : (m : ℝ) + 1 / 2 ≤ (m : ℝ) + 3 / 2 := by linarith
      have hconst : Real.exp (-Real.sqrt ((m : ℝ) + 3 / 2)) =
          ∫ _ in ((m : ℝ) + 1 / 2)..((m : ℝ) + 3 / 2),
            Real.exp (-Real.sqrt ((m : ℝ) + 3 / 2)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hm1 intervalIntegrable_const ?_ ?_
      · exact (show Continuous (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) by fun_prop).intervalIntegrable
          _ _
      · intro y hy
        exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt hy.2))
    have hbound : ∫ y in (1 / 2 : ℝ)..((M : ℝ) + 1 / 2), Real.exp (-Real.sqrt y) ≤ 2 := by
      have hle_0 : ∫ y in (1 / 2 : ℝ)..((M : ℝ) + 1 / 2), Real.exp (-Real.sqrt y) ≤
          ∫ y in (0 : ℝ)..((M : ℝ) + 1 / 2), Real.exp (-Real.sqrt y) := by
        have h01 : 0 ≤ (1 / 2 : ℝ) := by norm_num
        have h1M : (1 / 2 : ℝ) ≤ (M : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        have hnonneg : 0 ≤ ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-Real.sqrt y) :=
          intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ (Real.exp_pos _).le
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((show Continuous (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) by fun_prop).intervalIntegrable
            (μ := volume) 0 (1 / 2))
          ((show Continuous (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) by fun_prop).intervalIntegrable
            (μ := volume) (1 / 2) ((M : ℝ) + 1 / 2))
        linarith
      have heval := intervalIntegral_exp_neg_sqrt (le_rfl : (0 : ℝ) ≤ 0)
        (show (0 : ℝ) ≤ (M : ℝ) + 1 / 2 by positivity)
      rw [Real.sqrt_zero, zero_add, neg_zero, Real.exp_zero, mul_one, mul_one] at heval
      have hpos : 0 ≤ 2 * (Real.sqrt ((M : ℝ) + 1 / 2) + 1) *
          Real.exp (-Real.sqrt ((M : ℝ) + 1 / 2)) := by positivity
      linarith
    exact (Finset.sum_le_sum hterm).trans ((hsum_int M) ▸ hbound)
  exact ⟨summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hle_sum,
    Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hle_sum⟩

/-- Universal constant `7` for the Wiener amalgam bound on `bandAnsatzKernel ψ 1 α₀`. -/
def wienerCutoffConst : ℝ := 7

theorem wienerCutoffConst_def : wienerCutoffConst = 7 := rfl

theorem wienerCutoffConst_pos : 0 < wienerCutoffConst := by
  norm_num [wienerCutoffConst]

theorem continuous_bandAnsatzKernel_one {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) (α₀ : ℝ) :
    Continuous (bandAnsatzKernel ψ 1 α₀) := by
  have heq : bandAnsatzKernel ψ 1 α₀ = fun x ↦ (α₀ : ℂ) * ψ x + deriv ψ x :=
    funext (bandAnsatzKernel_one ψ α₀)
  rw [heq]
  exact (continuous_const.mul hψ.contDiff.continuous).add (hψ.contDiff.continuous_deriv (by simp))

private noncomputable def kernelEnv (k : ℤ) : ℝ :=
  if |k| ≤ 1 then 1 else Real.exp (-Real.sqrt (|(k : ℝ)| - 1 / 2))

private lemma kernelEnv_even (k : ℤ) : kernelEnv (-k) = kernelEnv k := by
  simp [kernelEnv]

private lemma linftyNormOn_bandAnsatzKernel_one_le {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (k : ℤ) :
    linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) (bandAnsatzKernel ψ 1 α₀) ≤
      (α₀ + 1) * C * kernelEnv k := by
  have hC : 0 < C := hψ.pos
  have hcont := continuous_bandAnsatzKernel_one hψ α₀
  have henv_nn : 0 ≤ kernelEnv k := by
    unfold kernelEnv
    split_ifs <;> positivity
  refine linftyNormOn_le_of_ae_bound (by positivity) hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [bandAnsatzKernel_one]
  have hpt : ‖(α₀ : ℂ) * ψ x + deriv ψ x‖ ≤ (α₀ + 1) * C * Real.exp (-Real.sqrt |x|) := by
    calc
      ‖(α₀ : ℂ) * ψ x + deriv ψ x‖
        ≤ ‖(α₀ : ℂ) * ψ x‖ + ‖deriv ψ x‖ := norm_add_le _ _
      _ = α₀ * ‖ψ x‖ + ‖deriv ψ x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα₀]
      _ ≤ α₀ * (C * Real.exp (-Real.sqrt |x|)) + C * Real.exp (-Real.sqrt |x|) :=
          add_le_add (mul_le_mul_of_nonneg_left (hψ.norm_le x) hα₀) (hψ.norm_deriv_le x)
      _ = (α₀ + 1) * C * Real.exp (-Real.sqrt |x|) := by ring
  refine hpt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold kernelEnv
  split_ifs with h1
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  · have hk_ge : (2 : ℤ) ≤ |k| := by omega
    have hx_ge : |(k : ℝ)| - 1 / 2 ≤ |x| := by
      rcases le_total 0 k with hk0 | hk0
      · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        rw [abs_of_nonneg hkr]
        exact le_trans hx.1 (le_abs_self x)
      · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        rw [abs_of_nonpos hkr]
        have hle : x ≤ (k : ℝ) + 1 / 2 := hx.2
        have habs : -x ≤ |x| := neg_le_abs x
        linarith
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt hx_ge))

private lemma summable_and_tsum_kernelEnv_le :
    Summable kernelEnv ∧ ∑' k : ℤ, kernelEnv k ≤ 7 := by
  have hsum_nat := summable_and_tsum_exp_neg_sqrt_shift
  have hshift_eq : (fun m : ℕ ↦ kernelEnv (((m + 1 : ℕ) : ℤ) + 1)) =
      fun m : ℕ ↦ Real.exp (-Real.sqrt ((m : ℝ) + 3 / 2)) := by
    ext m
    have hk : ¬ |(((m + 1 : ℕ) : ℤ) + 1)| ≤ 1 := by
      have hm : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      rw [abs_of_nonneg (by linarith)]
      omega
    simp only [kernelEnv, hk, ↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [abs_of_nonneg (by positivity)]
    push_cast
    ring_nf
  have hadd2 : Summable (fun m : ℕ ↦ kernelEnv (((m + 1 : ℕ) : ℤ) + 1)) := by
    rw [hshift_eq]
    exact hsum_nat.1
  have hpos_sum : Summable (fun n : ℕ ↦ kernelEnv ((n : ℤ) + 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add, Nat.cast_one] using hadd2
  have hneg_sum : Summable (fun n : ℕ ↦ kernelEnv (-((n : ℤ) + 1))) := by
    simpa only [kernelEnv_even] using hpos_sum
  have hsum : Summable kernelEnv := Summable.of_add_one_of_neg_add_one hpos_sum hneg_sum
  refine ⟨hsum, ?_⟩
  rw [tsum_of_add_one_of_neg_add_one hpos_sum hneg_sum]
  have hneg_tsum : (∑' n : ℕ, kernelEnv (-((n : ℤ) + 1))) =
      ∑' n : ℕ, kernelEnv ((n : ℤ) + 1) := by
    refine tsum_congr fun n ↦ kernelEnv_even _
  have hpos_split : (∑' n : ℕ, kernelEnv ((n : ℤ) + 1)) =
      kernelEnv 1 + ∑' m : ℕ, kernelEnv (((m + 1 : ℕ) : ℤ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using hpos_sum.tsum_eq_zero_add
  have h0 : kernelEnv 0 = 1 := by simp [kernelEnv]
  have h1 : kernelEnv 1 = 1 := by simp [kernelEnv]
  have h2 : (∑' m : ℕ, kernelEnv (((m + 1 : ℕ) : ℤ) + 1)) ≤ 2 := by
    rw [hshift_eq]
    exact hsum_nat.2
  rw [hneg_tsum, hpos_split, h0, h1]
  linarith

theorem summable_linftyNormOn_bandAnsatzKernel_one {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    Summable (fun k : ℤ ↦
      linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) (bandAnsatzKernel ψ 1 α₀)) :=
  Summable.of_nonneg_of_le (fun _ ↦ linftyNormOn_nonneg _ _)
    (linftyNormOn_bandAnsatzKernel_one_le hψ hα₀)
    (summable_and_tsum_kernelEnv_le.1.mul_left _)

/-- Kernel Wiener amalgam bound:
`‖bandAnsatzKernel ψ 1 α₀‖_{W(L^∞, L¹)} ≤ 7 * (α₀ + 1) * C`. -/
theorem wienerAmalgamLinfL1_bandAnsatzKernel_le {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    wienerAmalgamLinfL1 (bandAnsatzKernel ψ 1 α₀) ≤ wienerCutoffConst * (α₀ + 1) * C := by
  have hC : 0 < C := hψ.pos
  have hf_sum := summable_linftyNormOn_bandAnsatzKernel_one hψ hα₀
  have henv := summable_and_tsum_kernelEnv_le
  rw [wienerAmalgamLinfL1_def]
  calc
    ∑' k : ℤ, linftyNormOn (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))
        (bandAnsatzKernel ψ 1 α₀)
      ≤ ∑' k : ℤ, ((α₀ + 1) * C) * kernelEnv k :=
        hf_sum.tsum_le_tsum (linftyNormOn_bandAnsatzKernel_one_le hψ hα₀) (henv.1.mul_left _)
    _ = ((α₀ + 1) * C) * ∑' k : ℤ, kernelEnv k := tsum_mul_left
    _ ≤ ((α₀ + 1) * C) * 7 := mul_le_mul_of_nonneg_left henv.2 (by positivity)
    _ = wienerCutoffConst * (α₀ + 1) * C := by rw [wienerCutoffConst]; ring

/-! ### Section 3: Sensitivity to Firing Times -/

private def spikeIntervalLo {n : ℕ} (τ : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  if h : j.val = 0 then 0 else τ ⟨j.val - 1, by omega⟩

private def spikeInterval {n : ℕ} (τ : Fin n → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  if h : j.val < n then Set.Ico (spikeIntervalLo τ j) (τ ⟨j.val, h⟩)
  else Set.Ici (spikeIntervalLo τ j)

private lemma measurableSet_spikeInterval {n : ℕ} (τ : Fin n → ℝ) (j : Fin (n + 1)) :
    MeasurableSet (spikeInterval τ j) := by
  unfold spikeInterval
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Ici

private lemma spikeIntervalLo_nonneg {n : ℕ} {τ : Fin n → ℝ} (hτ_nn : ∀ k, 0 ≤ τ k)
    (j : Fin (n + 1)) : 0 ≤ spikeIntervalLo τ j := by
  unfold spikeIntervalLo
  split_ifs
  · exact le_rfl
  · exact hτ_nn _

private lemma spikeInterval_subset_Ici {n : ℕ} {τ : Fin n → ℝ} (hτ_nn : ∀ k, 0 ≤ τ k)
    (j : Fin (n + 1)) : spikeInterval τ j ⊆ Set.Ici 0 := by
  intro t ht
  unfold spikeInterval at ht
  split_ifs at ht
  · exact (spikeIntervalLo_nonneg hτ_nn j).trans ht.1
  · exact (spikeIntervalLo_nonneg hτ_nn j).trans ht

private lemma iUnion_spikeInterval_eq_Ici {n : ℕ} {τ : Fin n → ℝ} (hτ_nn : ∀ k, 0 ≤ τ k)
    (hn : 0 < n) :
    (⋃ j : Fin (n + 1), spikeInterval τ j) = Set.Ici 0 := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset (spikeInterval_subset_Ici hτ_nn)) ?_
  intro t ht
  rw [Set.mem_iUnion]
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ τ k ≤ t
  by_cases hS : S.Nonempty
  · let k₀ := S.max' hS
    have hk₀_le : τ k₀ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    refine ⟨⟨k₀.val + 1, by omega⟩, ?_⟩
    unfold spikeInterval
    split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · simpa [spikeIntervalLo] using hk₀_le
      · by_contra hge
        push Not at hge
        have hmem : (⟨k₀.val + 1, hlt⟩ : Fin n) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hle := Finset.le_max' S _ hmem
        rw [Fin.le_def] at hle
        change k₀.val + 1 ≤ k₀.val at hle
        omega
    · simpa [spikeIntervalLo] using hk₀_le
  · refine ⟨⟨0, Nat.succ_pos n⟩, ?_⟩
    have hlt0 : t < τ ⟨0, hn⟩ := by
      by_contra hge
      push Not at hge
      exact hS ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
    simpa [spikeInterval, spikeIntervalLo, hn] using ⟨ht, hlt0⟩

private lemma potential_eq_on_spikeInterval {n : ℕ} {τ : Fin n → ℝ} (hmono : StrictMono τ)
    (q : Fin n → ℂ) (α θ : ℝ) {j : Fin (n + 1)} {t : ℝ} (ht : t ∈ spikeInterval τ j) :
    potential τ q α θ t =
      (θ : ℂ) * ∑ k : Fin n,
        if k.val < j.val then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0 := by
  rw [potential_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : k.val < j.val
  · have hj0 : j.val ≠ 0 := by omega
    have hlo_le : τ ⟨j.val - 1, by omega⟩ ≤ t := by
      unfold spikeInterval at ht
      split_ifs at ht
      · simpa [spikeIntervalLo, hj0] using ht.1
      · simpa [spikeIntervalLo, hj0] using ht
    have hk_le : k ≤ ⟨j.val - 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
    have hτk : τ k ≤ t := (hmono.monotone hk_le).trans hlo_le
    simp [hkj, hτk]
  · have hj_lt : j.val < n := by omega
    have hlt_hi : t < τ ⟨j.val, hj_lt⟩ := by
      unfold spikeInterval at ht
      simp only [hj_lt, ↓reduceDIte] at ht
      exact ht.2
    have hj_le : (⟨j.val, hj_lt⟩ : Fin n) ≤ k := Fin.le_def.mpr (by dsimp only; omega)
    have hnot : ¬ (τ k ≤ t) := not_le.mpr (lt_of_lt_of_le hlt_hi (hmono.monotone hj_le))
    simp [hkj, hnot]

private lemma le_of_mem_spikeInterval_of_lt {n : ℕ} {τ : Fin n → ℝ} (hmono : StrictMono τ)
    {j : Fin (n + 1)} {t : ℝ} (ht : t ∈ spikeInterval τ j) {k : Fin n} (hk : k.val < j.val) :
    τ k ≤ t := by
  have hj0 : j.val ≠ 0 := by omega
  have hlo_le : τ ⟨j.val - 1, by omega⟩ ≤ t := by
    unfold spikeInterval at ht
    split_ifs at ht
    · simpa [spikeIntervalLo, hj0] using ht.1
    · simpa [spikeIntervalLo, hj0] using ht
  have hk_le : k ≤ ⟨j.val - 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
  exact (hmono.monotone hk_le).trans hlo_le

private lemma volume_spikeInterval_sdiff_le {n : ℕ} (τ τ' : Fin n → ℝ) (j : Fin (n + 1)) :
    volume (spikeInterval τ j \ spikeInterval τ' j) ≤
      ENNReal.ofReal (|spikeIntervalLo τ j - spikeIntervalLo τ' j| +
        if h : j.val < n then |τ ⟨j.val, h⟩ - τ' ⟨j.val, h⟩| else 0) := by
  unfold spikeInterval
  split_ifs with hj
  · have hsub : Set.Ico (spikeIntervalLo τ j) (τ ⟨j.val, hj⟩) \
        Set.Ico (spikeIntervalLo τ' j) (τ' ⟨j.val, hj⟩) ⊆
        Set.Ico (spikeIntervalLo τ j) (spikeIntervalLo τ' j) ∪
          Set.Ico (τ' ⟨j.val, hj⟩) (τ ⟨j.val, hj⟩) := by
      intro t ⟨ht1, ht2⟩
      by_cases hlt : t < spikeIntervalLo τ' j
      · exact Or.inl ⟨ht1.1, hlt⟩
      · push Not at hlt
        refine Or.inr ⟨?_, ht1.2⟩
        by_contra hlt2
        push Not at hlt2
        exact ht2 ⟨hlt, hlt2⟩
    have hvol1 : volume (Set.Ico (spikeIntervalLo τ j) (spikeIntervalLo τ' j)) ≤
        ENNReal.ofReal |spikeIntervalLo τ j - spikeIntervalLo τ' j| := by
      rw [Real.volume_Ico]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    have hvol2 : volume (Set.Ico (τ' ⟨j.val, hj⟩) (τ ⟨j.val, hj⟩)) ≤
        ENNReal.ofReal |τ ⟨j.val, hj⟩ - τ' ⟨j.val, hj⟩| := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    calc
      volume (Set.Ico (spikeIntervalLo τ j) (τ ⟨j.val, hj⟩) \
          Set.Ico (spikeIntervalLo τ' j) (τ' ⟨j.val, hj⟩))
        ≤ volume (Set.Ico (spikeIntervalLo τ j) (spikeIntervalLo τ' j) ∪
            Set.Ico (τ' ⟨j.val, hj⟩) (τ ⟨j.val, hj⟩)) := measure_mono hsub
      _ ≤ volume (Set.Ico (spikeIntervalLo τ j) (spikeIntervalLo τ' j)) +
            volume (Set.Ico (τ' ⟨j.val, hj⟩) (τ ⟨j.val, hj⟩)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal |spikeIntervalLo τ j - spikeIntervalLo τ' j| +
            ENNReal.ofReal |τ ⟨j.val, hj⟩ - τ' ⟨j.val, hj⟩| := add_le_add hvol1 hvol2
      _ = ENNReal.ofReal (|spikeIntervalLo τ j - spikeIntervalLo τ' j| +
            |τ ⟨j.val, hj⟩ - τ' ⟨j.val, hj⟩|) :=
          (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).symm
  · have hsub : Set.Ici (spikeIntervalLo τ j) \ Set.Ici (spikeIntervalLo τ' j) ⊆
        Set.Ico (spikeIntervalLo τ j) (spikeIntervalLo τ' j) := by
      intro t ⟨ht1, ht2⟩
      exact ⟨ht1, lt_of_not_ge ht2⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ico, add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm]
    exact le_abs_self _

private lemma sum_spikeInterval_sdiff_bound {n : ℕ} (τ τ' : Fin n → ℝ) :
    ∑ j : Fin (n + 1),
      (|spikeIntervalLo τ j - spikeIntervalLo τ' j| +
        if h : j.val < n then |τ ⟨j.val, h⟩ - τ' ⟨j.val, h⟩| else 0) =
      2 * spikeUncertainty τ τ' := by
  rw [Finset.sum_add_distrib, spikeUncertainty_def]
  have h1 : (∑ j : Fin (n + 1), |spikeIntervalLo τ j - spikeIntervalLo τ' j|) =
      ∑ k : Fin n, |τ k - τ' k| := by
    rw [Fin.sum_univ_succ]
    have h0 : |spikeIntervalLo τ 0 - spikeIntervalLo τ' 0| = 0 := by
      simp [spikeIntervalLo]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [spikeIntervalLo]
  have h2 : (∑ j : Fin (n + 1),
      (if h : j.val < n then |τ ⟨j.val, h⟩ - τ' ⟨j.val, h⟩| else 0)) =
      ∑ k : Fin n, |τ k - τ' k| := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.isLt]
  rw [h1, h2, two_mul]

private lemma abs_exp_mul_sub_le {α a b t : ℝ} (hα : 0 ≤ α) (ha : a ≤ t) (hb : b ≤ t) :
    |Real.exp (α * (a - t)) - Real.exp (α * (b - t))| ≤ α * |a - b| := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (α * (u - t))
  have hderiv : ∀ u ∈ Set.Iic t, DifferentiableAt ℝ g u := fun u _ ↦ by
    dsimp only [g]
    fun_prop
  have hbound : ∀ u ∈ Set.Iic t, ‖deriv g u‖ ≤ α := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ ↦ α * (x - t)) α u := by
      simpa using ((hasDerivAt_id u).sub_const t).const_mul α
    rw [h1.exp.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (α * (u - t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hu))
    exact mul_le_of_le_one_left hα hexp
  have hmv := (convex_Iic t).norm_image_sub_le_of_norm_deriv_le hderiv hbound
    (show b ∈ Set.Iic t from hb) (show a ∈ Set.Iic t from ha)
  simpa [g, Real.norm_eq_abs] using hmv

/-- Fixed-interval spike sensitivity bound:
`∫ t in [x - 1/2, x + 1/2], ‖u_{τ,α}(t) - u_{τ',α}(t)‖ dt ≤ Δ_t * θ * (α + 4 n)`. -/
theorem integral_norm_potential_sub_le {n : ℕ} (τ τ' : Fin n → ℝ) (hτ : StrictMono τ)
    (hτ' : StrictMono τ') (hτ_nn : ∀ k, 0 ≤ τ k) (hτ'_nn : ∀ k, 0 ≤ τ' k)
    {q : Fin n → ℂ} (hq : ∀ k, ‖q k‖ = 1) {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (x : ℝ) :
    ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2),
        ‖potential τ q α θ t - potential τ' q α θ t‖ ≤
      spikeUncertainty τ τ' * θ * (α + 4 * n) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ t : ℝ, potential τ q α θ t - potential τ' q α θ t = 0 := fun t ↦ by
      simp [potential_def]
    simp [hzero, spikeUncertainty_def]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let I_x : Set ℝ := Set.Icc (x - 1 / 2) (x + 1 / 2)
    let φ : ℝ → ℝ := fun t ↦ ‖potential τ q α θ t - potential τ' q α θ t‖
    have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun _ ↦ norm_nonneg _
    have hφ_mem : MemLp (fun t ↦ potential τ q α θ t - potential τ' q α θ t) ∞ volume :=
      (memLp_top_potential τ hq hα.le hθ).sub (memLp_top_potential τ' hq hα.le hθ)
    have hφ_int_Ix : IntegrableOn φ I_x :=
      (memLp_top_integrableOn_of_finite_measure measure_Icc_lt_top hφ_mem).norm
    have hφ_zero_neg : ∀ t ∈ I_x, t ∉ Set.Ici (0 : ℝ) → φ t = 0 := by
      intro t _ ht
      rw [Set.mem_Ici, not_le] at ht
      have h1 := potential_eq_zero_of_lt q α θ fun k ↦ lt_of_lt_of_le ht (hτ_nn k)
      have h2 := potential_eq_zero_of_lt q α θ fun k ↦ lt_of_lt_of_le ht (hτ'_nn k)
      simp [φ, h1, h2]
    have hint_eq_Ici : (∫ t in I_x, φ t) = ∫ t in I_x ∩ Set.Ici 0, φ t := by
      rw [← integral_indicator measurableSet_Icc,
        ← integral_indicator (measurableSet_Icc.inter measurableSet_Ici)]
      congr 1
      ext t
      by_cases ht : t ∈ Set.Icc (x - 1 / 2) (x + 1 / 2)
      · by_cases ht0 : t ∈ Set.Ici (0 : ℝ)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_inter ht ht0)]
        · rw [Set.indicator_of_mem ht,
            Set.indicator_of_notMem (by rintro ⟨_, h2⟩; exact ht0 h2)]
          exact hφ_zero_neg t ht ht0
      · rw [Set.indicator_of_notMem ht,
          Set.indicator_of_notMem (by rintro ⟨h1, _⟩; exact ht h1)]
    let S : Fin (n + 1) → Set ℝ := fun j ↦ spikeInterval τ j ∩ spikeInterval τ' j
    let E : Fin (n + 1) → Set ℝ := fun j ↦ spikeInterval τ j \ spikeInterval τ' j
    let A : Set ℝ := I_x ∩ ⋃ j : Fin (n + 1), S j
    let B : Set ℝ := I_x ∩ ⋃ j : Fin (n + 1), E j
    have hcover : I_x ∩ Set.Ici 0 ⊆ A ∪ B := by
      intro t ⟨htx, ht0⟩
      have hmem_iU : t ∈ ⋃ j : Fin (n + 1), spikeInterval τ j := by
        rw [iUnion_spikeInterval_eq_Ici hτ_nn hn_pos]
        exact ht0
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem_iU
      by_cases hj' : t ∈ spikeInterval τ' j
      · exact Or.inl ⟨htx, Set.mem_iUnion.mpr ⟨j, hj, hj'⟩⟩
      · exact Or.inr ⟨htx, Set.mem_iUnion.mpr ⟨j, hj, hj'⟩⟩
    have hA_meas : MeasurableSet A :=
      measurableSet_Icc.inter (MeasurableSet.iUnion fun j ↦
        (measurableSet_spikeInterval τ j).inter (measurableSet_spikeInterval τ' j))
    have hB_meas : MeasurableSet B :=
      measurableSet_Icc.inter (MeasurableSet.iUnion fun j ↦
        (measurableSet_spikeInterval τ j).diff (measurableSet_spikeInterval τ' j))
    have hsplit_le : (∫ t in I_x ∩ Set.Ici 0, φ t) ≤ (∫ t in A, φ t) + (∫ t in B, φ t) := by
      have hA_int : Integrable (A.indicator φ) :=
        (integrable_indicator_iff hA_meas).mpr (hφ_int_Ix.mono_set Set.inter_subset_left)
      have hB_int : Integrable (B.indicator φ) :=
        (integrable_indicator_iff hB_meas).mpr (hφ_int_Ix.mono_set Set.inter_subset_left)
      have hAB_int : Integrable ((I_x ∩ Set.Ici 0).indicator φ) :=
        (integrable_indicator_iff (measurableSet_Icc.inter measurableSet_Ici)).mpr
          (hφ_int_Ix.mono_set Set.inter_subset_left)
      rw [← integral_indicator (measurableSet_Icc.inter measurableSet_Ici),
        ← integral_indicator hA_meas, ← integral_indicator hB_meas, ← integral_add hA_int hB_int]
      refine integral_mono hAB_int (hA_int.add hB_int) fun t ↦ ?_
      by_cases h0 : t ∈ I_x ∩ Set.Ici 0
      · rw [Set.indicator_of_mem h0]
        rcases hcover h0 with hA | hB
        · rw [Set.indicator_of_mem hA]
          exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ hφ_nn _) t)
        · rw [Set.indicator_of_mem hB]
          exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ hφ_nn _) t)
      · rw [Set.indicator_of_notMem h0]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hφ_nn _) t)
          (Set.indicator_nonneg (fun _ _ ↦ hφ_nn _) t)
    have hA_bound : ∀ t ∈ A, φ t ≤ spikeUncertainty τ τ' * θ * α := by
      intro t htA
      obtain ⟨j, hj1, hj2⟩ := Set.mem_iUnion.mp htA.2
      dsimp only [φ]
      rw [potential_eq_on_spikeInterval hτ q α θ hj1,
        potential_eq_on_spikeInterval hτ' q α θ hj2, ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hθ, ← Finset.sum_sub_distrib]
      have hsum : ‖∑ k : Fin n,
          ((if k.val < j.val then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0) -
            (if k.val < j.val then q k * Complex.exp ((α : ℂ) * ((τ' k : ℂ) - t)) else 0))‖ ≤
          α * spikeUncertainty τ τ' := by
        refine (norm_sum_le _ _).trans ?_
        rw [spikeUncertainty_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hkj : k.val < j.val
        · simp only [hkj, ↓reduceIte, ← mul_sub, norm_mul, hq k, one_mul]
          have h1 : (α : ℂ) * ((τ k : ℂ) - t) = ((α * (τ k - t) : ℝ) : ℂ) := by
            push_cast; ring
          have h2 : (α : ℂ) * ((τ' k : ℂ) - t) = ((α * (τ' k - t) : ℝ) : ℂ) := by
            push_cast; ring
          rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
          exact abs_exp_mul_sub_le hα.le
            (le_of_mem_spikeInterval_of_lt hτ hj1 hkj)
            (le_of_mem_spikeInterval_of_lt hτ' hj2 hkj)
        · simp only [hkj, ↓reduceIte, sub_zero, norm_zero]
          exact mul_nonneg hα.le (abs_nonneg _)
      calc
        θ * ‖∑ k : Fin n,
            ((if k.val < j.val then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0) -
              (if k.val < j.val then q k * Complex.exp ((α : ℂ) * ((τ' k : ℂ) - t))
                else 0))‖
          ≤ θ * (α * spikeUncertainty τ τ') := mul_le_mul_of_nonneg_left hsum hθ
        _ = spikeUncertainty τ τ' * θ * α := by ring
    have hA_int_le : (∫ t in A, φ t) ≤ spikeUncertainty τ τ' * θ * α := by
      have hA_int : IntegrableOn φ A := hφ_int_Ix.mono_set Set.inter_subset_left
      have hA_fin : volume A < ∞ := (measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top
      have hconst : IntegrableOn (fun _ : ℝ ↦ spikeUncertainty τ τ' * θ * α) A :=
        integrableOn_const (hs := hA_fin.ne)
      have hae : φ ≤ᵐ[volume.restrict A] fun _ ↦ spikeUncertainty τ τ' * θ * α := by
        filter_upwards [ae_restrict_mem hA_meas] with t ht
        exact hA_bound t ht
      have hle := integral_mono_ae hA_int hconst hae
      rw [setIntegral_const, smul_eq_mul] at hle
      have hvolA : volume.real A ≤ 1 := by
        have hvol_le : volume.real A ≤ volume.real I_x :=
          ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono Set.inter_subset_left)
        refine hvol_le.trans_eq ?_
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
      have hprod_le : volume.real A * (spikeUncertainty τ τ' * θ * α) ≤
          1 * (spikeUncertainty τ τ' * θ * α) :=
        mul_le_mul_of_nonneg_right hvolA (mul_nonneg (mul_nonneg (spikeUncertainty_nonneg _ _) hθ)
          hα.le)
      linarith
    have hB_bound : ∀ t : ℝ, φ t ≤ 2 * (n : ℝ) * θ := fun t ↦ by
      dsimp only [φ]
      calc
        ‖potential τ q α θ t - potential τ' q α θ t‖
          ≤ ‖potential τ q α θ t‖ + ‖potential τ' q α θ t‖ := norm_sub_le _ _
        _ ≤ (n : ℝ) * θ + (n : ℝ) * θ :=
            add_le_add (norm_potential_le τ hq hα.le hθ t)
              (norm_potential_le τ' hq hα.le hθ t)
        _ = 2 * (n : ℝ) * θ := by ring
    have hB_vol : volume.real B ≤ 2 * spikeUncertainty τ τ' := by
      have hvol_le : volume B ≤ ENNReal.ofReal (2 * spikeUncertainty τ τ') := by
        calc
          volume B ≤ volume (⋃ j : Fin (n + 1), E j) := measure_mono Set.inter_subset_right
          _ ≤ ∑ j : Fin (n + 1), volume (E j) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ j : Fin (n + 1), ENNReal.ofReal (|spikeIntervalLo τ j - spikeIntervalLo τ' j| +
                if h : j.val < n then |τ ⟨j.val, h⟩ - τ' ⟨j.val, h⟩| else 0) :=
              Finset.sum_le_sum fun j _ ↦ volume_spikeInterval_sdiff_le τ τ' j
          _ = ENNReal.ofReal (∑ j : Fin (n + 1),
                (|spikeIntervalLo τ j - spikeIntervalLo τ' j| +
                  if h : j.val < n then |τ ⟨j.val, h⟩ - τ' ⟨j.val, h⟩| else 0)) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro j _
              refine add_nonneg (abs_nonneg _) ?_
              split_ifs <;> simp [abs_nonneg]
          _ = ENNReal.ofReal (2 * spikeUncertainty τ τ') := by
              rw [sum_spikeInterval_sdiff_bound]
      have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (spikeUncertainty_nonneg _ _))]
        at hle_real
    have hB_int_le : (∫ t in B, φ t) ≤ spikeUncertainty τ τ' * θ * (4 * n) := by
      have hB_int : IntegrableOn φ B := hφ_int_Ix.mono_set Set.inter_subset_left
      have hB_fin : volume B < ∞ := (measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top
      have hconst : IntegrableOn (fun _ : ℝ ↦ 2 * (n : ℝ) * θ) B :=
        integrableOn_const (hs := hB_fin.ne)
      have hae : φ ≤ᵐ[volume.restrict B] fun _ ↦ 2 * (n : ℝ) * θ := ae_of_all _ hB_bound
      have hle := integral_mono_ae hB_int hconst hae
      rw [setIntegral_const, smul_eq_mul] at hle
      have hprod_le : volume.real B * (2 * (n : ℝ) * θ) ≤
          (2 * spikeUncertainty τ τ') * (2 * (n : ℝ) * θ) :=
        mul_le_mul_of_nonneg_right hB_vol (by positivity)
      linarith
    calc
      ∫ t in Set.Icc (x - 1 / 2) (x + 1 / 2), φ t
        = ∫ t in I_x ∩ Set.Ici 0, φ t := hint_eq_Ici
      _ ≤ (∫ t in A, φ t) + (∫ t in B, φ t) := hsplit_le
      _ ≤ spikeUncertainty τ τ' * θ * α + spikeUncertainty τ τ' * θ * (4 * n) :=
          add_le_add hA_int_le hB_int_le
      _ = spikeUncertainty τ τ' * θ * (α + 4 * n) := by ring

/-- Wiener amalgam spike sensitivity bound:
`‖u_{τ,α} - u_{τ',α}‖_{W(L¹, L^∞)} ≤ Δ_t * θ * (α + 4 n)`. -/
theorem potential_spike_wienerAmalgam_bound {n : ℕ} (τ τ' : Fin n → ℝ) (hτ : StrictMono τ)
    (hτ' : StrictMono τ') (hτ_nn : ∀ k, 0 ≤ τ k) (hτ'_nn : ∀ k, 0 ≤ τ' k)
    {q : Fin n → ℂ} (hq : ∀ k, ‖q k‖ = 1) {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) :
    wienerAmalgamL1Linf (fun t ↦ potential τ q α θ t - potential τ' q α θ t) ≤
      spikeUncertainty τ τ' * θ * (α + 4 * n) := by
  have hnonneg : 0 ≤ spikeUncertainty τ τ' * θ * (α + 4 * (n : ℝ)) :=
    mul_nonneg (mul_nonneg (spikeUncertainty_nonneg τ τ') hθ) (by positivity)
  exact wienerAmalgamL1Linf_le_of_bound hnonneg
    (integral_norm_potential_sub_le τ τ' hτ hτ' hτ_nn hτ'_nn hq hα hθ)

/-- Combined convolution bound for spike-location perturbations:
`‖(α₀ ψ + ψ') * (u_{τ,α₀} - u_{τ',α₀})(t)‖ ≤ 7 * (α₀ + 1) * C * (Δ_t * θ * (α₀ + 4 n))`. -/
theorem norm_convolution_bandAnsatzKernel_potential_sub_le {ψ : ℝ → ℂ} {C : ℝ}
    (hψ : IsFreqCutoff ψ C) {n : ℕ} (τ τ' : Fin n → ℝ) (hτ : StrictMono τ)
    (hτ' : StrictMono τ') (hτ_nn : ∀ k, 0 ≤ τ k) (hτ'_nn : ∀ k, 0 ≤ τ' k)
    {q : Fin n → ℂ} (hq : ∀ k, ‖q k‖ = 1) {α₀ θ : ℝ} (hα₀ : 0 < α₀) (hθ : 0 ≤ θ) (t : ℝ) :
    ‖MeasureTheory.convolution (bandAnsatzKernel ψ 1 α₀)
        (fun y ↦ potential τ q α₀ θ y - potential τ' q α₀ θ y)
        (ContinuousLinearMap.mul ℂ ℂ) volume t‖ ≤
      wienerCutoffConst * (α₀ + 1) * C * (spikeUncertainty τ τ' * θ * (α₀ + 4 * n)) := by
  have hK_int := integrable_bandAnsatzKernel_one hψ α₀
  have hK_cont := continuous_bandAnsatzKernel_one hψ α₀
  have hK_sum := summable_linftyNormOn_bandAnsatzKernel_one hψ hα₀.le
  have hg : MemLp (fun y ↦ potential τ q α₀ θ y - potential τ' q α₀ θ y) ∞ volume :=
    (memLp_top_potential τ hq hα₀.le hθ).sub (memLp_top_potential τ' hq hα₀.le hθ)
  have hconv := convolution_wienerAmalgam_linfty_le_of_continuous hK_int hK_cont hK_sum hg t
  have hK_bd := wienerAmalgamLinfL1_bandAnsatzKernel_le hψ hα₀.le
  have hg_bd := potential_spike_wienerAmalgam_bound τ τ' hτ hτ' hτ_nn hτ'_nn hq hα₀ hθ
  refine hconv.trans ?_
  exact mul_le_mul hK_bd hg_bd (wienerAmalgamL1Linf_nonneg _)
    (mul_nonneg (mul_nonneg wienerCutoffConst_pos.le (by linarith)) hψ.pos.le)

/-- `L^∞` convolution bound for spike-location perturbations:
`‖(α₀ ψ + ψ') * (u_{τ,α₀} - u_{τ',α₀})‖_∞ ≤ 7 * (α₀ + 1) * C * (Δ_t * θ * (α₀ + 4 n))`. -/
theorem linftyNorm_convolution_bandAnsatzKernel_potential_sub_le {ψ : ℝ → ℂ} {C : ℝ}
    (hψ : IsFreqCutoff ψ C) {n : ℕ} (τ τ' : Fin n → ℝ) (hτ : StrictMono τ)
    (hτ' : StrictMono τ') (hτ_nn : ∀ k, 0 ≤ τ k) (hτ'_nn : ∀ k, 0 ≤ τ' k)
    {q : Fin n → ℂ} (hq : ∀ k, ‖q k‖ = 1) {α₀ θ : ℝ} (hα₀ : 0 < α₀) (hθ : 0 ≤ θ) :
    linftyNorm (MeasureTheory.convolution (bandAnsatzKernel ψ 1 α₀)
        (fun y ↦ potential τ q α₀ θ y - potential τ' q α₀ θ y)
        (ContinuousLinearMap.mul ℂ ℂ) volume) ≤
      wienerCutoffConst * (α₀ + 1) * C * (spikeUncertainty τ τ' * θ * (α₀ + 4 * n)) := by
  have hK_int := integrable_bandAnsatzKernel_one hψ α₀
  have hK_cont := continuous_bandAnsatzKernel_one hψ α₀
  have hK_sum := summable_linftyNormOn_bandAnsatzKernel_one hψ hα₀.le
  have hg : MemLp (fun y ↦ potential τ q α₀ θ y - potential τ' q α₀ θ y) ∞ volume :=
    (memLp_top_potential τ hq hα₀.le hθ).sub (memLp_top_potential τ' hq hα₀.le hθ)
  have hconv := linftyNorm_convolution_wienerAmalgam_le hK_int
    (fun _k ↦ memLp_top_Icc_of_continuous hK_cont _ _) hK_sum hg
  have hK_bd := wienerAmalgamLinfL1_bandAnsatzKernel_le hψ hα₀.le
  have hg_bd := potential_spike_wienerAmalgam_bound τ τ' hτ hτ' hτ_nn hτ'_nn hq hα₀ hθ
  refine hconv.trans ?_
  exact mul_le_mul hK_bd hg_bd (wienerAmalgamL1Linf_nonneg _)
    (mul_nonneg (mul_nonneg wienerCutoffConst_pos.le (by linarith)) hψ.pos.le)

end Papers.arxiv_2412_12994
