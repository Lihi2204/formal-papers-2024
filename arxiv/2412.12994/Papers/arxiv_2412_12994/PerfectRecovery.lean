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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Bandwidth-1 Perfect-Timing Reconstruction Bound for LIF Samplers

This module formalizes the core bandwidth-`1`, zero-timing/leakage-uncertainty reconstruction lemma
(`lem:perfect`, Section 3.2 of Carbajal–Romero, `arXiv:2412.12994`) in four steps:

1. **Exponential past integral (`expPastFilter`)**: `F_α(t) = ∫_{-∞}^t f(x) exp(α (x - t)) dx` as
   convolution with the causal exponential kernel `k_α(y) = 1_{[0, ∞)}(y) exp(-α y)`, together with
   continuity, `L^∞` membership, and the differential identity
   `((α ψ + ψ') * k_α) = ψ` yielding `‖f - (α ψ + ψ') * F_α‖_{L^∞} ≤ Δ₁` a.e.
2. **Spike-time identity**: `F_α(τ_k) - u_{τ,α}(τ_k) = exp(-α τ_k) F_α(0)` for every spike `k`.
3. **Window and global potential bounds**: `‖F_α(t) - u_{τ,α}(t)‖ ≤ 2 θ` on `[T̃₁, T]` and
   `‖F_α(t) - u_{τ,α}(t)‖ ≤ pu + max θ fu` globally on `ℝ`.
4. **Subexponential kernel tail integrals & final estimate**: exact evaluation
   `∫_{4σ²}^∞ exp(-√y) dy = 2 (2σ + 1) exp(-2σ)` and `∫_ℝ exp(-√|x|) dx = 4`, yielding
   `‖f - (α ψ + ψ') * u_{τ,α}‖_{L^∞[T₁, T₂]} ≤ Δ₁ + 28 C (α + 1) θ`.

## Main declarations

- `Papers.«arxiv-2412.12994».expPastFilter`, `Papers.«arxiv-2412.12994».expPastKernel`,
  `Papers.«arxiv-2412.12994».expPastFilter_eq_convolution`
- `Papers.«arxiv-2412.12994».convolution_bandAnsatzKernel_expPastKernel`,
  `Papers.«arxiv-2412.12994».ae_norm_sub_convolution_bandAnsatzKernel_expPastFilter_le`,
  `Papers.«arxiv-2412.12994».linftyNormOn_sub_convolution_bandAnsatzKernel_expPastFilter_le`
- `Papers.«arxiv-2412.12994».norm_expPastFilter_sub_potential_at_spike`,
  `Papers.«arxiv-2412.12994».norm_expPastFilter_sub_potential_on_window`,
  `Papers.«arxiv-2412.12994».norm_expPastFilter_sub_potential_outside`
- `Papers.«arxiv-2412.12994».integral_exp_neg_sqrt_Ioi`,
  `Papers.«arxiv-2412.12994».integral_exp_neg_sqrt_abs`,
  `Papers.«arxiv-2412.12994».integral_norm_bandAnsatzKernel_one_le`,
  `Papers.«arxiv-2412.12994».perfect_reconstruction_bound`,
  `Papers.«arxiv-2412.12994».perfect_reconstruction_bound_bandAnsatz`

## Source correspondence

Corresponds to Section 3.2 (`\label{lem:perfect}`, `\eqref{eq_e}`) of
`if_arxiv_v2.tex`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Convolution FourierTransform ENNReal RealInnerProductSpace

namespace Papers.arxiv_2412_12994

open Gevrey

/-! ### Section 1: Exponential Past Integral and Convolution Representation -/

/-- Exponentially damped past integral `F_α(t) = ∫_{-∞}^t f(x) exp(α (x - t)) dx`. -/
noncomputable def expPastFilter (f : ℝ → ℂ) (α t : ℝ) : ℂ :=
  ∫ x in Set.Iic t, f x * Complex.exp ((α : ℂ) * ((x : ℂ) - t))

theorem expPastFilter_def (f : ℝ → ℂ) (α t : ℝ) :
    expPastFilter f α t = ∫ x in Set.Iic t, f x * Complex.exp ((α : ℂ) * ((x : ℂ) - t)) := rfl

/-- Causal exponential convolution kernel `k_α(y) = 1_{[0, ∞)}(y) exp(-α y)`. -/
noncomputable def expPastKernel (α y : ℝ) : ℂ :=
  if 0 ≤ y then Complex.exp (-((α : ℂ) * y)) else 0

theorem expPastKernel_def (α y : ℝ) :
    expPastKernel α y = if 0 ≤ y then Complex.exp (-((α : ℂ) * y)) else 0 := rfl

theorem norm_expPastKernel_le {α : ℝ} (hα : 0 ≤ α) (y : ℝ) :
    ‖expPastKernel α y‖ ≤ 1 := by
  rw [expPastKernel_def]
  split_ifs with hy
  · rw [Complex.norm_exp]
    have hre : (-((α : ℂ) * y)).re = -(α * y) := by simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα hy))
  · norm_num

theorem measurable_expPastKernel (α : ℝ) : Measurable (expPastKernel α) := by
  unfold expPastKernel
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const

theorem integrable_expPastKernel {α : ℝ} (hα : 0 < α) : Integrable (expPastKernel α) := by
  have heq : expPastKernel α =
      (Set.Ici (0 : ℝ)).indicator (fun y : ℝ ↦ Complex.exp (-((α : ℂ) * y))) := by
    ext y
    by_cases hy : 0 ≤ y
    · simp [expPastKernel_def, hy]
    · simp [expPastKernel_def, hy]
  rw [heq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  have hreal : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * y)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0
  refine hreal.mono' ((by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (-((α : ℂ) * y))).aestronglyMeasurable.restrict) ?_
  filter_upwards with y
  rw [Complex.norm_exp]
  have hre : (-((α : ℂ) * y)).re = -α * y := by simp [Complex.mul_re]
  rw [hre]

theorem memLp_top_expPastKernel {α : ℝ} (hα : 0 ≤ α) : MemLp (expPastKernel α) ∞ volume :=
  memLp_top_of_bound (measurable_expPastKernel α).aestronglyMeasurable 1
    (ae_of_all _ (norm_expPastKernel_le hα))

/-- Convolution representation `F_α(t) = (k_α * f)(t)` for every `t : ℝ`. -/
theorem expPastFilter_eq_convolution (f : ℝ → ℂ) (α t : ℝ) :
    expPastFilter f α t =
      MeasureTheory.convolution (expPastKernel α) f (ContinuousLinearMap.mul ℂ ℂ) volume t := by
  rw [expPastFilter_def, MeasureTheory.convolution_mul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y : ℝ ↦ expPastKernel α (t - y) * f y) volume t
  have hpt : (fun y : ℝ ↦ expPastKernel α (t - (t - y)) * f (t - y)) =
      fun y : ℝ ↦ expPastKernel α y * f (t - y) := by
    ext y
    simp only [sub_sub_cancel]
  rw [hpt] at hsub
  rw [hsub, ← integral_indicator measurableSet_Iic]
  congr 1 with x
  by_cases hx : x ∈ Set.Iic t
  · have htx : 0 ≤ t - x := sub_nonneg.mpr hx
    simp only [Set.indicator_of_mem hx, expPastKernel_def, htx, ↓reduceIte]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · have htx : ¬ (0 ≤ t - x) := fun h ↦ hx (sub_nonneg.mp h)
    simp [Set.indicator_of_notMem hx, expPastKernel_def, htx]

theorem expPastFilter_eq_mul_Iic (f : ℝ → ℂ) (α t : ℝ) :
    expPastFilter f α t =
      Complex.exp (-((α : ℂ) * t)) * ∫ x in Set.Iic t, f x * Complex.exp ((α : ℂ) * x) := by
  rw [expPastFilter_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
  rw [show Complex.exp (-((α : ℂ) * t)) * (f x * Complex.exp ((α : ℂ) * x)) =
      f x * (Complex.exp ((α : ℂ) * x) * Complex.exp (-((α : ℂ) * t))) by ring,
    ← Complex.exp_add]
  congr 2
  ring

private lemma integrableOn_exp_mul_Iic_integrand {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α : ℝ}
    (hα : 0 < α) (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ f x * Complex.exp ((α : ℂ) * x)) (Set.Iic t) := by
  have hexp : IntegrableOn (fun x : ℝ ↦ linftyNorm f * Real.exp (α * x)) (Set.Iic t) :=
    (TauCeti.integrableOn_exp_mul_Iic_iff.mpr hα).const_mul _
  refine hexp.mono' ((hf.aestronglyMeasurable.mul (by fun_prop)).restrict) ?_
  filter_upwards [ae_restrict_of_ae (ae_norm_le_linftyNorm hf)] with x hx
  rw [norm_mul, Complex.norm_exp]
  have hre : ((α : ℂ) * x).re = α * x := by simp [Complex.mul_re]
  rw [hre]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

/-- Additivity of the exponential past integral:
`exp(α (a - b)) F_α(a) + leakyIntegral f α a b = F_α(b)`. -/
theorem expPastFilter_add_leakyIntegral {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α : ℝ}
    (hα : 0 < α) (a b : ℝ) :
    Complex.exp ((α : ℂ) * ((a : ℂ) - b)) * expPastFilter f α a + leakyIntegral f α a b =
      expPastFilter f α b := by
  rw [expPastFilter_eq_mul_Iic f α a, leakyIntegral_eq_mul_primitive α a b,
    expPastFilter_eq_mul_Iic f α b]
  have hdiff := intervalIntegral.integral_Iic_sub_Iic
    (integrableOn_exp_mul_Iic_integrand hf hα a)
    (integrableOn_exp_mul_Iic_integrand hf hα b)
  have hadd :
      (∫ x in Set.Iic a, f x * Complex.exp ((α : ℂ) * x)) +
          ∫ x in a..b, f x * Complex.exp ((α : ℂ) * x) =
        ∫ x in Set.Iic b, f x * Complex.exp ((α : ℂ) * x) := by
    rw [← hdiff]
    abel
  have hmul :
      Complex.exp ((α : ℂ) * ((a : ℂ) - b)) *
          (Complex.exp (-((α : ℂ) * a)) * ∫ x in Set.Iic a, f x * Complex.exp ((α : ℂ) * x)) =
        Complex.exp (-((α : ℂ) * b)) * ∫ x in Set.Iic a, f x * Complex.exp ((α : ℂ) * x) := by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hmul, ← mul_add, hadd]

/-- Continuity of the exponential past integral `t ↦ F_α(t)` for `f ∈ L^∞` and `α > 0`. -/
theorem continuous_expPastFilter {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α : ℝ} (hα : 0 < α) :
    Continuous (expPastFilter f α) := by
  have heq : expPastFilter f α = fun t : ℝ ↦
      Complex.exp (-((α : ℂ) * t)) *
        ((∫ x in Set.Iic 0, f x * Complex.exp ((α : ℂ) * x)) +
          ∫ x in (0 : ℝ)..t, f x * Complex.exp ((α : ℂ) * x)) := by
    ext t
    rw [expPastFilter_eq_mul_Iic]
    have hdiff := intervalIntegral.integral_Iic_sub_Iic
      (integrableOn_exp_mul_Iic_integrand hf hα 0)
      (integrableOn_exp_mul_Iic_integrand hf hα t)
    congr 1
    rw [← hdiff]
    abel
  rw [heq]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ ↦ f x * Complex.exp ((α : ℂ) * x))
      volume a b := fun a b ↦ (memLp_top_intervalIntegrable hf a b).mul_continuousOn (by fun_prop)
  exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-((α : ℂ) * t))).mul
    (continuous_const.add (intervalIntegral.continuous_primitive hint 0))

/-- Safe bound `‖F_α(t)‖ ≤ ‖f‖_∞ / α` for `f ∈ L^∞` and `α > 0`. -/
theorem norm_expPastFilter_le {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ‖expPastFilter f α t‖ ≤ linftyNorm f / α :=
  norm_integral_Iic_le_safe hf hα t

/-- Global `L^∞` membership of `expPastFilter f α` for `f ∈ L^∞` and `α > 0`. -/
theorem memLp_top_expPastFilter {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α : ℝ} (hα : 0 < α) :
    MemLp (expPastFilter f α) ∞ volume :=
  memLp_top_of_bound (continuous_expPastFilter hf hα).aestronglyMeasurable
    (linftyNorm f / α) (ae_of_all _ (norm_expPastFilter_le hf hα))

/-! ### Section 2: Step 1 — Frequency Cutoff Approximation via `F_α` -/

/-- A frequency cut-off satisfying `IsFreqCutoff ψ C` belongs to `L¹(ℝ, ℂ)`. -/
theorem integrable_of_isFreqCutoff {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) :
    Integrable ψ :=
  (integrable_exp_neg_sqrt_abs.const_mul C).mono' hψ.contDiff.continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ hψ.norm_le x)

/-- The derivative `deriv ψ` of a frequency cut-off satisfying `IsFreqCutoff ψ C` belongs to
`L¹(ℝ, ℂ)`. -/
theorem integrable_deriv_of_isFreqCutoff {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) :
    Integrable (deriv ψ) :=
  (integrable_exp_neg_sqrt_abs.const_mul C).mono'
    (hψ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ hψ.norm_deriv_le x)

/-- Fundamental ODE-cancellation convolution identity `(α ψ + ψ') * k_α = ψ` everywhere on `ℝ`. -/
theorem convolution_bandAnsatzKernel_expPastKernel {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {α : ℝ} (hα : 0 < α) (x : ℝ) :
    MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastKernel α)
        (ContinuousLinearMap.mul ℂ ℂ) volume x = ψ x := by
  have hcomm :
      MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastKernel α)
          (ContinuousLinearMap.mul ℂ ℂ) volume x =
        MeasureTheory.convolution (expPastKernel α) (bandAnsatzKernel ψ 1 α)
          (ContinuousLinearMap.mul ℂ ℂ) volume x := by
    rw [MeasureTheory.convolution_mul_swap, MeasureTheory.convolution_mul]
    congr 1 with y
    rw [mul_comm]
  rw [hcomm, MeasureTheory.convolution_mul]
  have hind :
      (fun y : ℝ ↦ expPastKernel α y * bandAnsatzKernel ψ 1 α (x - y)) =
        (Set.Ici (0 : ℝ)).indicator
          (fun y : ℝ ↦ Complex.exp (-((α : ℂ) * y)) * bandAnsatzKernel ψ 1 α (x - y)) := by
    ext y
    by_cases hy : 0 ≤ y
    · simp [expPastKernel_def, hy]
    · simp [expPastKernel_def, hy]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  let h : ℝ → ℂ := fun y ↦ -(Complex.exp (-((α : ℂ) * y)) * ψ (x - y))
  have hdiff : Differentiable ℝ ψ := hψ.contDiff.differentiable (by simp)
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt h (Complex.exp (-((α : ℂ) * y)) * bandAnsatzKernel ψ 1 α (x - y)) y := by
    intro y _
    have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((α : ℂ) * t)))
        (Complex.exp (-((α : ℂ) * y)) * (-(α : ℂ))) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (-α) * t) (-α) y := by
        simpa using (hasDerivAt_id y).const_mul (-α)
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg, neg_mul] using hlin.ofReal_comp.cexp
    have hd2 : HasDerivAt (fun t : ℝ ↦ ψ (x - t)) (-deriv ψ (x - y)) y := by
      have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1 : ℝ) y :=
        (hasDerivAt_id y).const_sub x
      have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (x - t)) ((-1 : ℝ) • deriv ψ (x - y)) y :=
        (hdiff (x - y)).hasDerivAt.scomp y hsub
      exact hcomp.congr_deriv (by simp)
    refine (hd1.mul hd2).neg.congr_deriv ?_
    rw [bandAnsatzKernel_one]
    ring
  have hint_deriv : IntegrableOn
      (fun y : ℝ ↦ Complex.exp (-((α : ℂ) * y)) * bandAnsatzKernel ψ 1 α (x - y))
      (Set.Ioi 0) := by
    have hcontK : Continuous (bandAnsatzKernel ψ 1 α) := by
      have heq : bandAnsatzKernel ψ 1 α = fun z : ℝ ↦ (α : ℂ) * ψ z + deriv ψ z :=
        funext (bandAnsatzKernel_one ψ α)
      rw [heq]
      exact (continuous_const.mul hψ.contDiff.continuous).add
        (hψ.contDiff.continuous_deriv (by simp))
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ Complex.exp (-((α : ℂ) * y)) * bandAnsatzKernel ψ 1 α (x - y))
        (volume.restrict (Set.Ioi 0)) :=
      ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-((α : ℂ) * y))).mul
        (hcontK.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.restrict
    have hdom : IntegrableOn (fun y : ℝ ↦ C * (α + 1) * Real.exp (-α * y)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0).const_mul _
    refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * y)).re = -α * y := by simp [Complex.mul_re]
    rw [hre]
    have hK_le : ‖bandAnsatzKernel ψ 1 α (x - y)‖ ≤ C * (α + 1) := by
      rw [bandAnsatzKernel_one]
      have h1 := hψ.norm_le (x - y)
      have h2 := hψ.norm_deriv_le (x - y)
      have hexp1 : Real.exp (-Real.sqrt |x - y|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
      have h1' : ‖ψ (x - y)‖ ≤ C :=
        h1.trans (mul_le_of_le_one_right hψ.pos.le hexp1)
      have h2' : ‖deriv ψ (x - y)‖ ≤ C :=
        h2.trans (mul_le_of_le_one_right hψ.pos.le hexp1)
      calc
        ‖(α : ℂ) * ψ (x - y) + deriv ψ (x - y)‖
          ≤ ‖(α : ℂ) * ψ (x - y)‖ + ‖deriv ψ (x - y)‖ := norm_add_le _ _
        _ = α * ‖ψ (x - y)‖ + ‖deriv ψ (x - y)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
        _ ≤ α * C + C := add_le_add (mul_le_mul_of_nonneg_left h1' hα.le) h2'
        _ = C * (α + 1) := by ring
    calc
      Real.exp (-α * y) * ‖bandAnsatzKernel ψ 1 α (x - y)‖
        ≤ Real.exp (-α * y) * (C * (α + 1)) :=
          mul_le_mul_of_nonneg_left hK_le (Real.exp_pos _).le
      _ = C * (α + 1) * Real.exp (-α * y) := by ring
  have htend : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ ↦ C * Real.exp (-α * y)) atTop (𝓝 (C * 0)) := by
      refine tendsto_const_nhds.mul ?_
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim
    simp only [h, norm_neg, norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * y)).re = -α * y := by simp [Complex.mul_re]
    rw [hre]
    have h1' : ‖ψ (x - y)‖ ≤ C :=
      (hψ.norm_le (x - y)).trans
        (mul_le_of_le_one_right hψ.pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (Real.sqrt_nonneg _))))
    calc
      Real.exp (-α * y) * ‖ψ (x - y)‖ ≤ Real.exp (-α * y) * C :=
        mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le
      _ = C * Real.exp (-α * y) := by ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_deriv htend
  have h0 : h 0 = -ψ x := by simp [h]
  rw [hftc, h0, zero_sub, neg_neg]

private lemma memLp_top_convolution_integrable {g h : ℝ → ℂ} (hg : Integrable g)
    (hh : MemLp h ∞ volume) :
    MemLp (MeasureTheory.convolution g h (ContinuousLinearMap.mul ℂ ℂ) volume) ∞ volume := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hmeas : AEStronglyMeasurable (MeasureTheory.convolution g h L volume) volume :=
    hg.aestronglyMeasurable.convolution L hh.aestronglyMeasurable
  refine memLp_top_of_bound hmeas (‖L‖ * (∫ x : ℝ, ‖g x‖) * linftyNorm h) (ae_of_all _ fun t ↦ ?_)
  have hen := MeasureTheory.eNorm_convolution_le (p := 1) (q := ∞) L hg.aestronglyMeasurable
    hh.aestronglyMeasurable t
  have h1 : eLpNorm g 1 volume = ENNReal.ofReal (∫ x : ℝ, ‖g x‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hg]
  have h2 : eLpNorm h ∞ volume = ENNReal.ofReal (linftyNorm h) := by
    rw [linftyNorm_def, ENNReal.ofReal_toReal hh.eLpNorm_lt_top.ne]
  rw [h1, h2] at hen
  have hconv_nn : 0 ≤ ‖L‖ * (∫ x : ℝ, ‖g x‖) * linftyNorm h :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
      (linftyNorm_nonneg h)
  have hfin :
      ‖L‖ₑ * ENNReal.ofReal (∫ x : ℝ, ‖g x‖) * ENNReal.ofReal (linftyNorm h) =
        ENNReal.ofReal (‖L‖ * (∫ x : ℝ, ‖g x‖) * linftyNorm h) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]
  rw [hfin, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hconv_nn] at hen
  exact hen

/-- Associativity identity `(α ψ + ψ') * F_α = ψ * f` everywhere on `ℝ`. -/
theorem convolution_bandAnsatzKernel_expPastFilter {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastFilter f α)
        (ContinuousLinearMap.mul ℂ ℂ) volume t =
      MeasureTheory.convolution ψ f (ContinuousLinearMap.mul ℂ ℂ) volume t := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let K := bandAnsatzKernel ψ 1 α
  let k := expPastKernel α
  have hF_eq : expPastFilter f α = MeasureTheory.convolution k f L volume :=
    funext (expPastFilter_eq_convolution f α)
  have hK1 : Integrable K := integrable_bandAnsatzKernel_one hψ α
  have hk1 : Integrable k := integrable_expPastKernel hα
  have hK_mem1 : MemLp K 1 volume := memLp_one_iff_integrable.mpr hK1
  have hk_memTop : MemLp k ∞ volume := memLp_top_expPastKernel hα.le
  have hfg : ∀ᵐ y ∂volume, MeasureTheory.ConvolutionExistsAt K k y L volume :=
    ae_of_all _ (MeasureTheory.ConvolutionExists.of_memLp_memLp L hK_mem1 hk_memTop)
  have hnorm_k1 : MemLp (fun x ↦ ‖k x‖) 1 volume := memLp_one_iff_integrable.mpr hk1.norm
  have hnorm_fTop : MemLp (fun x ↦ ‖f x‖) ∞ volume :=
    memLp_top_of_bound hf.aestronglyMeasurable.norm (linftyNorm f)
      (by filter_upwards [ae_norm_le_linftyNorm hf] with x hx; simpa using hx)
  have hgk : ∀ᵐ x ∂volume, MeasureTheory.ConvolutionExistsAt (fun y ↦ ‖k y‖)
      (fun y ↦ ‖f y‖) x (ContinuousLinearMap.mul ℝ ℝ) volume :=
    ae_of_all _ (MeasureTheory.ConvolutionExists.of_memLp_memLp
      (ContinuousLinearMap.mul ℝ ℝ) hnorm_k1 hnorm_fTop)
  have hkf_norm :
      MemLp ((fun y ↦ ‖k y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun y ↦ ‖f y‖) ∞ volume := by
    have hmeas : AEStronglyMeasurable
        ((fun y ↦ ‖k y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun y ↦ ‖f y‖) volume :=
      hnorm_k1.aestronglyMeasurable.convolution _ hnorm_fTop.aestronglyMeasurable
    refine memLp_top_of_bound hmeas ((∫ y : ℝ, ‖k y‖) * linftyNorm f) (ae_of_all _ fun x ↦ ?_)
    have hen := MeasureTheory.eNorm_convolution_le (p := 1) (q := ∞)
      (ContinuousLinearMap.mul ℝ ℝ) hnorm_k1.aestronglyMeasurable
      hnorm_fTop.aestronglyMeasurable x
    have hL_le : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have h1 : eLpNorm (fun y ↦ ‖k y‖) 1 volume = ENNReal.ofReal (∫ y : ℝ, ‖k y‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hk1.aestronglyMeasurable.norm,
        ← ofReal_integral_norm_eq_lintegral_eNorm hk1.norm]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp
    have h2 : eLpNorm (fun y ↦ ‖f y‖) ∞ volume = ENNReal.ofReal (linftyNorm f) := by
      have hbd : eLpNorm (fun y ↦ ‖f y‖) ∞ volume = eLpNorm f ∞ volume :=
        eLpNorm_norm f hf.aestronglyMeasurable
      rw [hbd, linftyNorm_def, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
    rw [h1, h2] at hen
    have hnn : (∫ y : ℝ, ‖k y‖) * linftyNorm f ≥ 0 :=
      mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (linftyNorm_nonneg f)
    have hle_mul :
        ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * ENNReal.ofReal (∫ y : ℝ, ‖k y‖) *
            ENNReal.ofReal (linftyNorm f) ≤
          ENNReal.ofReal ((∫ y : ℝ, ‖k y‖) * linftyNorm f) := by
      have hL1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.mpr hL_le
      calc
        ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * ENNReal.ofReal (∫ y : ℝ, ‖k y‖) *
            ENNReal.ofReal (linftyNorm f)
          ≤ 1 * ENNReal.ofReal (∫ y : ℝ, ‖k y‖) * ENNReal.ofReal (linftyNorm f) := by gcongr
        _ = ENNReal.ofReal ((∫ y : ℝ, ‖k y‖) * linftyNorm f) := by
            rw [one_mul, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hen' := hen.trans hle_mul
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hnn] at hen'
  have hnorm_K1 : MemLp (fun y ↦ ‖K y‖) 1 volume := memLp_one_iff_integrable.mpr hK1.norm
  have hfgk : MeasureTheory.ConvolutionExistsAt (fun y ↦ ‖K y‖)
      ((fun y ↦ ‖k y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun y ↦ ‖f y‖) t
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    MeasureTheory.ConvolutionExists.of_memLp_memLp _ hnorm_K1 hkf_norm t
  have hassoc := MeasureTheory.convolution_assoc L L L L
    (fun x y z ↦ mul_assoc x y z) hK1.aestronglyMeasurable hk1.aestronglyMeasurable
    hf.aestronglyMeasurable hfg hgk hfgk
  have hKk_eq : (K ⋆[L] k) = ψ := funext (convolution_bandAnsatzKernel_expPastKernel hψ hα)
  rw [hF_eq, ← hassoc, hKk_eq]

/-- Fubini identity for convolution with an `L¹` Fourier-inversion signal:
`(ψ * 𝓕⁻ fHat)(t) = 𝓕⁻ (𝓕 ψ * fHat)(t)`. -/
theorem convolution_cutoff_fourierInv {ψ fHat : ℝ → ℂ} (hψ : Integrable ψ)
    (hfHat : Integrable fHat) (t : ℝ) :
    MeasureTheory.convolution ψ (𝓕⁻ fHat) (ContinuousLinearMap.mul ℂ ℂ) volume t =
      𝓕⁻ (fun ξ : ℝ ↦ 𝓕 ψ ξ * fHat ξ) t := by
  rw [MeasureTheory.convolution_mul]
  let g : ℝ → ℂ := fun ξ ↦ 𝐞 ⟪ξ, t⟫ • fHat ξ
  have hg_int : Integrable g :=
    (Real.fourierIntegral_convergent_iff (V := ℝ) (E := ℂ) (-t)).mpr hfHat |>.congr
      (ae_of_all _ fun ξ ↦ by simp [g])
  have hg_four : ∀ y : ℝ, 𝓕 g y = 𝓕⁻ fHat (t - y) := fun y ↦ by
    rw [Real.fourier_eq, Real.fourierInv_eq]
    congr 1 with ξ
    simp only [g, smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right]
    congr 2
    ring
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [mul_comm]
  have hfub : (∫ y : ℝ, 𝓕 g y • ψ y) = ∫ ξ : ℝ, g ξ • 𝓕 ψ ξ := by
    have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hg_int hψ
    rw [hflip] at h1
    exact h1
  have heq_lhs :
      (∫ y : ℝ, ψ y * 𝓕⁻ fHat (t - y)) = ∫ y : ℝ, 𝓕 g y • ψ y := by
    congr 1 with y
    rw [hg_four y, smul_eq_mul, mul_comm]
  rw [heq_lhs, hfub, Real.fourierInv_eq]
  congr 1 with ξ
  simp only [g, smul_eq_mul]
  rw [smul_mul_assoc, mul_comm (fHat ξ)]

/-- Pointwise bound against the Fourier-inversion representative `𝓕⁻ fHat`:
`‖𝓕⁻ fHat t - ((α ψ + ψ') * F_α)(t)‖ ≤ Δ₁`. -/
theorem norm_fourierInv_sub_convolution_bandAnsatzKernel_expPastFilter_le
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Δ₁ : ℝ} (hbw : HasApproxBandwidth fHat 1 Δ₁) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ‖𝓕⁻ fHat t - MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastFilter f α)
        (ContinuousLinearMap.mul ℂ ℂ) volume t‖ ≤ Δ₁ := by
  have hψ1 : Integrable ψ := integrable_of_isFreqCutoff hψ
  have hfHat : Integrable fHat := hf.integrable_fourier
  have hae : f =ᵐ[volume] 𝓕⁻ fHat := hf.ae_eq_fourierInv
  have hcongr :
      MeasureTheory.convolution ψ f (ContinuousLinearMap.mul ℂ ℂ) volume =
        MeasureTheory.convolution ψ (𝓕⁻ fHat) (ContinuousLinearMap.mul ℂ ℂ) volume :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hae
  rw [convolution_bandAnsatzKernel_expPastFilter hψ hf.memLp_top hα t, hcongr,
    convolution_cutoff_fourierInv hψ1 hfHat t]
  have hprod_int : Integrable (fun ξ : ℝ ↦ 𝓕 ψ ξ * fHat ξ) := by
    refine hfHat.bdd_mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hψ1).aestronglyMeasurable (c := 2) (ae_of_all _ fun ξ ↦ ?_)
    have h1 := hψ.norm_fourier_sub_one_le ξ
    calc
      ‖𝓕 ψ ξ‖ = ‖(𝓕 ψ ξ - 1) + 1‖ := by ring_nf
      _ ≤ ‖𝓕 ψ ξ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by linarith [norm_one (α := ℂ)]
      _ = 2 := by norm_num
  have hsub_eq :
      𝓕⁻ fHat t - 𝓕⁻ (fun ξ : ℝ ↦ 𝓕 ψ ξ * fHat ξ) t =
        𝓕⁻ (fun ξ : ℝ ↦ (1 - 𝓕 ψ ξ) * fHat ξ) t := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_sub]
    · congr 1 with ξ
      rw [← smul_sub]
      congr 1
      ring
    · exact (Real.fourierIntegral_convergent_iff (V := ℝ) (E := ℂ) (-t)).mpr hfHat |>.congr
        (ae_of_all _ fun ξ ↦ by simp)
    · exact (Real.fourierIntegral_convergent_iff (V := ℝ) (E := ℂ) (-t)).mpr hprod_int |>.congr
        (ae_of_all _ fun ξ ↦ by simp)
  rw [hsub_eq, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ (-t)).trans ?_
  have hmeas_set : MeasurableSet {ξ : ℝ | (1 : ℝ) < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hdom : Integrable ({ξ : ℝ | (1 : ℝ) < |ξ|}.indicator (fun ξ : ℝ ↦ ‖fHat ξ‖)) :=
    (integrable_indicator_iff hmeas_set).mpr hfHat.norm.integrableOn
  have hint_lhs : Integrable (fun ξ : ℝ ↦ ‖(1 - 𝓕 ψ ξ) * fHat ξ‖) :=
    (hfHat.sub hprod_int).congr (ae_of_all _ fun ξ ↦ by simp only [Pi.sub_apply]; ring) |>.norm
  have hpt : ∀ ξ : ℝ, ‖(1 - 𝓕 ψ ξ) * fHat ξ‖ ≤
      {ξ : ℝ | (1 : ℝ) < |ξ|}.indicator (fun ξ : ℝ ↦ ‖fHat ξ‖) ξ := fun ξ ↦ by
    by_cases hξ : 1 < |ξ|
    · rw [Set.indicator_of_mem hξ, norm_mul, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ.norm_fourier_sub_one_le ξ)
    · push Not at hξ
      rw [Set.indicator_of_notMem (not_lt.mpr hξ), hψ.fourier_eq_one hξ, sub_self,
        zero_mul, norm_zero]
  refine (integral_mono hint_lhs hdom hpt).trans ?_
  rw [integral_indicator hmeas_set]
  exact hbw.2

/-- Almost-everywhere bound `‖f t - ((α ψ + ψ') * F_α)(t)‖ ≤ Δ₁` on `ℝ`. -/
theorem ae_norm_sub_convolution_bandAnsatzKernel_expPastFilter_le
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Δ₁ : ℝ} (hbw : HasApproxBandwidth fHat 1 Δ₁) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ t ∂volume,
      ‖f t - MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastFilter f α)
        (ContinuousLinearMap.mul ℂ ℂ) volume t‖ ≤ Δ₁ := by
  filter_upwards [hf.ae_eq_fourierInv] with t ht
  rw [ht]
  exact norm_fourierInv_sub_convolution_bandAnsatzKernel_expPastFilter_le hψ hf hbw hα t

/-- Essential supremum bound `‖f - (α ψ + ψ') * F_α‖_{L^∞(s)} ≤ Δ₁` on any set `s ⊆ ℝ`. -/
theorem linftyNormOn_sub_convolution_bandAnsatzKernel_expPastFilter_le
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Δ₁ : ℝ} (hbw : HasApproxBandwidth fHat 1 Δ₁) {α : ℝ} (hα : 0 < α) (s : Set ℝ) :
    linftyNormOn s
      (fun t ↦ f t - MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastFilter f α)
        (ContinuousLinearMap.mul ℂ ℂ) volume t) ≤ Δ₁ := by
  have hΔ₁ : 0 ≤ Δ₁ :=
    le_trans (setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
      fun _ _ ↦ norm_nonneg _) hbw.2
  have hconv_mem : MemLp
      (MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastFilter f α)
        (ContinuousLinearMap.mul ℂ ℂ) volume) ∞ volume :=
    memLp_top_convolution_integrable (integrable_bandAnsatzKernel_one hψ α)
      (memLp_top_expPastFilter hf.memLp_top hα)
  have hmeas : AEStronglyMeasurable
      (fun t ↦ f t - MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastFilter f α)
        (ContinuousLinearMap.mul ℂ ℂ) volume t)
      (volume.restrict s) :=
    (hf.memLp_top.aestronglyMeasurable.sub hconv_mem.aestronglyMeasurable).restrict
  exact linftyNormOn_le_of_ae_bound hΔ₁ hmeas
    (ae_restrict_of_ae (ae_norm_sub_convolution_bandAnsatzKernel_expPastFilter_le hψ hf hbw hα))

/-! ### Section 3: Steps 2 and 3 — Spike-Time Identity and Potential Error Bounds -/

private lemma potential_eq_exp_mul_potential {n : ℕ} {τ : Fin n → ℝ} (hmono : StrictMono τ)
    (q : Fin n → ℂ) (α θ : ℝ) {j₀ : Fin n} {t : ℝ} (ht : τ j₀ ≤ t)
    (hnext : ∀ k : Fin n, τ k ≤ t → k ≤ j₀) :
    potential τ q α θ t =
      Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) * potential τ q α θ (τ j₀) := by
  rw [potential_def, potential_def]
  have hcomm :
      Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) *
          ((θ : ℂ) * ∑ k : Fin n,
            if τ k ≤ τ j₀ then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - τ j₀)) else 0) =
        (θ : ℂ) * ∑ k : Fin n,
          if τ k ≤ τ j₀ then
            Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) *
              (q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - τ j₀)))
          else 0 := by
    rw [mul_left_comm (Complex.exp _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [mul_left_comm]
  rw [hcomm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : τ k ≤ t ↔ τ k ≤ τ j₀ := by
    refine ⟨fun hk ↦ hmono.monotone (hnext k hk), fun hk ↦ hk.trans ht⟩
  by_cases hkj : τ k ≤ τ j₀
  · have hkt : τ k ≤ t := hiff.mpr hkj
    simp only [hkt, hkj, ↓reduceIte]
    rw [show Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) *
        (q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - τ j₀))) =
        q k * (Complex.exp ((α : ℂ) * ((τ k : ℂ) - τ j₀)) *
          Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t))) by ring, ← Complex.exp_add]
    congr 2
    ring
  · have hkt : ¬ (τ k ≤ t) := fun h ↦ hkj (hiff.mp h)
    simp [hkt, hkj]

/-- Exact complex discrepancy identity at each firing time:
`F_α(τ_k) - u_{τ,α}(τ_k) = exp(-α τ_k) F_α(0)`. -/
theorem expPastFilter_sub_potential_at_spike {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α θ T : ℝ} {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) (k : Fin n) :
    expPastFilter f α (τ k) - potential τ q α θ (τ k) =
      Complex.exp (-((α : ℂ) * τ k)) * expPastFilter f α 0 := by
  have hind : ∀ m : ℕ, ∀ hm : m < n,
      expPastFilter f α (τ ⟨m, hm⟩) - potential τ q α θ (τ ⟨m, hm⟩) =
        Complex.exp (-((α : ℂ) * τ ⟨m, hm⟩)) * expPastFilter f α 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : NeZero n := ⟨hm.ne'⟩
      have h0 : (⟨0, hm⟩ : Fin n) = 0 := rfl
      rw [h0]
      have hadd := expPastFilter_add_leakyIntegral hf hlif.alpha_pos 0 (τ 0)
      have hfire : leakyIntegral f α 0 (τ 0) = q 0 * (θ : ℂ) := by
        have h1 := hlif.leakyIntegral_eq_phase_mul_theta 0
        rw [← h0, prevTime_zero] at h1
        exact h1
      have hpot : potential τ q α θ (τ 0) = q 0 * (θ : ℂ) := by
        rw [potential_def]
        have hsum : (∑ i : Fin n,
            if τ i ≤ τ 0 then
              q i * Complex.exp ((α : ℂ) * ((τ i : ℂ) - τ 0))
            else 0) = q 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hne
            have hlt : τ 0 < τ i :=
              hlif.strictMono_times (lt_of_le_of_ne (Fin.zero_le i) hne.symm)
            have hnot : ¬ (τ i ≤ τ 0) := not_le.mpr hlt
            simp [hnot]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hsum]
        ring
      rw [← hadd, hfire, hpot]
      simp
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hadd := expPastFilter_add_leakyIntegral hf hlif.alpha_pos (τ ⟨m, hm'⟩) (τ ⟨m + 1, hm⟩)
      have hfire : leakyIntegral f α (τ ⟨m, hm'⟩) (τ ⟨m + 1, hm⟩) = q ⟨m + 1, hm⟩ * (θ : ℂ) := by
        simpa [prevTime_succ τ hm] using hlif.leakyIntegral_eq_phase_mul_theta ⟨m + 1, hm⟩
      have hpot_step :
          potential τ q α θ (τ ⟨m + 1, hm⟩) =
            Complex.exp ((α : ℂ) * ((τ ⟨m, hm'⟩ : ℂ) - τ ⟨m + 1, hm⟩)) *
              potential τ q α θ (τ ⟨m, hm'⟩) + q ⟨m + 1, hm⟩ * (θ : ℂ) := by
        rw [potential_def, potential_def]
        have hsum_succ :
            (∑ i : Fin n, if τ i ≤ τ ⟨m + 1, hm⟩ then
                q i * Complex.exp ((α : ℂ) * ((τ i : ℂ) - τ ⟨m + 1, hm⟩)) else 0) =
              (∑ i : Fin n, if τ i ≤ τ ⟨m, hm'⟩ then
                  q i * Complex.exp ((α : ℂ) * ((τ i : ℂ) - τ ⟨m + 1, hm⟩)) else 0) +
                q ⟨m + 1, hm⟩ := by
          have hsplit :
              (fun i : Fin n ↦ if τ i ≤ τ ⟨m + 1, hm⟩ then
                  q i * Complex.exp ((α : ℂ) * ((τ i : ℂ) - τ ⟨m + 1, hm⟩)) else 0) =
                fun i : Fin n ↦
                  (if τ i ≤ τ ⟨m, hm'⟩ then
                    q i * Complex.exp ((α : ℂ) * ((τ i : ℂ) - τ ⟨m + 1, hm⟩)) else 0) +
                  (if i = ⟨m + 1, hm⟩ then q ⟨m + 1, hm⟩ else 0) := by
            ext i
            by_cases hi_eq : i = ⟨m + 1, hm⟩
            · subst hi_eq
              have hnot : ¬ (τ ⟨m + 1, hm⟩ ≤ τ ⟨m, hm'⟩) :=
                not_le.mpr (hlif.strictMono_times (by simp [Fin.lt_def]))
              simp [hnot]
            · simp only [hi_eq, ↓reduceIte, add_zero]
              have hiff : τ i ≤ τ ⟨m + 1, hm⟩ ↔ τ i ≤ τ ⟨m, hm'⟩ := by
                rw [hlif.strictMono_times.le_iff_le, hlif.strictMono_times.le_iff_le]
                have hne : i.val ≠ m + 1 := fun heq ↦ hi_eq (Fin.ext heq)
                simp only [Fin.le_def]
                omega
              by_cases hle : τ i ≤ τ ⟨m, hm'⟩
              · simp [hle, hiff.mpr hle]
              · simp [hle, mt hiff.mp hle]
          rw [hsplit, Finset.sum_add_distrib]
          simp
        rw [hsum_succ, mul_add]
        congr 1
        · rw [mul_left_comm (Complex.exp _)]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hle
          · rw [show Complex.exp ((α : ℂ) * ((τ ⟨m, hm'⟩ : ℂ) - τ ⟨m + 1, hm⟩)) *
                (q i * Complex.exp ((α : ℂ) * ((τ i : ℂ) - τ ⟨m, hm'⟩))) =
                q i * (Complex.exp ((α : ℂ) * ((τ i : ℂ) - τ ⟨m, hm'⟩)) *
                  Complex.exp ((α : ℂ) * ((τ ⟨m, hm'⟩ : ℂ) - τ ⟨m + 1, hm⟩))) by ring,
              ← Complex.exp_add]
            congr 2
            ring
          · simp
        · ring
      rw [← hadd, hfire, hpot_step]
      have hsub_eq :
          Complex.exp ((α : ℂ) * ((τ ⟨m, hm'⟩ : ℂ) - τ ⟨m + 1, hm⟩)) *
                expPastFilter f α (τ ⟨m, hm'⟩) +
              q ⟨m + 1, hm⟩ * (θ : ℂ) -
            (Complex.exp ((α : ℂ) * ((τ ⟨m, hm'⟩ : ℂ) - τ ⟨m + 1, hm⟩)) *
                potential τ q α θ (τ ⟨m, hm'⟩) +
              q ⟨m + 1, hm⟩ * (θ : ℂ)) =
          Complex.exp ((α : ℂ) * ((τ ⟨m, hm'⟩ : ℂ) - τ ⟨m + 1, hm⟩)) *
            (expPastFilter f α (τ ⟨m, hm'⟩) - potential τ q α θ (τ ⟨m, hm'⟩)) := by ring
      rw [hsub_eq, ih hm', ← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
  exact hind k.val k.isLt

/-- Spike-time norm identity `|F_α(τ_k) - u_{τ,α}(τ_k)| = exp(-α τ_k) |F_α(0)|`. -/
theorem norm_expPastFilter_sub_potential_at_spike {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α θ T : ℝ} {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) (k : Fin n) :
    ‖expPastFilter f α (τ k) - potential τ q α θ (τ k)‖ =
      Real.exp (-α * τ k) * ‖expPastFilter f α 0‖ := by
  rw [expPastFilter_sub_potential_at_spike hf hlif k, norm_mul, Complex.norm_exp]
  have hre : (-((α : ℂ) * τ k)).re = -α * τ k := by simp [Complex.mul_re]
  rw [hre]

private lemma expPastFilter_sub_potential_on_Icc_zero_T {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α θ T : ℝ} {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∃ a : ℝ,
      expPastFilter f α t - potential τ q α θ t =
        Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0 + leakyIntegral f α a t ∧
      ‖leakyIntegral f α a t‖ < θ := by
  classical
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_, ?_⟩
    · have hpot : potential τ q α θ t = 0 := potential_eq_zero_of_lt q α θ (fun k ↦ k.elim0)
      have hadd := expPastFilter_add_leakyIntegral hf hlif.alpha_pos 0 t
      rw [hpot, sub_zero, ← hadd]
      simp
    · have hmem : t ∈ Set.Icc (lastTime τ) T := by rw [lastTime_zero]; exact ⟨ht0, htT⟩
      have hsub := hlif.2.2.2.2.2.2.2.1 t hmem
      rwa [lastTime_zero] at hsub
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have : NeZero n := ⟨hn⟩
    by_cases ht_first : t < τ ⟨0, hn_pos⟩
    · refine ⟨0, ?_, ?_⟩
      · have hpot : potential τ q α θ t = 0 := potential_eq_zero_of_lt q α θ fun k ↦
          lt_of_lt_of_le ht_first (hlif.strictMono_times.monotone (Fin.zero_le k))
        have hadd := expPastFilter_add_leakyIntegral hf hlif.alpha_pos 0 t
        rw [hpot, sub_zero, ← hadd]
        simp
      · have hmem : t ∈ Set.Ico (prevTime τ ⟨0, hn_pos⟩) (τ ⟨0, hn_pos⟩) := by
          rw [prevTime_zero]
          exact ⟨ht0, ht_first⟩
        have hsub := hlif.2.2.2.2.2.2.1 ⟨0, hn_pos⟩ t hmem
        rwa [prevTime_zero] at hsub
    · push Not at ht_first
      let S : Finset (Fin n) := Finset.univ.filter fun j ↦ τ j ≤ t
      have hS : S.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_first⟩⟩
      let j₀ := S.max' hS
      have hj₀_le : τ j₀ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hnext : ∀ k : Fin n, τ k ≤ t → k ≤ j₀ := fun k hk ↦
        Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      refine ⟨τ j₀, ?_, ?_⟩
      · have hadd := expPastFilter_add_leakyIntegral hf hlif.alpha_pos (τ j₀) t
        have hpot := potential_eq_exp_mul_potential hlif.strictMono_times q α θ hj₀_le hnext
        rw [← hadd, hpot]
        have hsub :
            Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) * expPastFilter f α (τ j₀) +
                  leakyIntegral f α (τ j₀) t -
                Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) * potential τ q α θ (τ j₀) =
              Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) *
                  (expPastFilter f α (τ j₀) - potential τ q α θ (τ j₀)) +
                leakyIntegral f α (τ j₀) t := by ring
        rw [hsub, expPastFilter_sub_potential_at_spike hf hlif j₀, ← mul_assoc, ← Complex.exp_add]
        congr 3
        ring
      · by_cases hsucc : j₀.val + 1 < n
        · have ht_lt : t < τ ⟨j₀.val + 1, hsucc⟩ := by
            by_contra hge
            push Not at hge
            have hle := hnext ⟨j₀.val + 1, hsucc⟩ hge
            exact absurd hle (not_le.mpr (by simp [Fin.lt_def]))
          have hmem : t ∈ Set.Ico (prevTime τ ⟨j₀.val + 1, hsucc⟩) (τ ⟨j₀.val + 1, hsucc⟩) := by
            rw [prevTime_succ]
            exact ⟨hj₀_le, ht_lt⟩
          have hsub := hlif.2.2.2.2.2.2.1 ⟨j₀.val + 1, hsucc⟩ t hmem
          rwa [prevTime_succ] at hsub
        · have hj_lt : j₀.val < n := j₀.isLt
          have hj₀_last : j₀ = ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ := by
            apply Fin.ext
            dsimp only
            omega
          have hτj₀ : τ j₀ = lastTime τ := by
            rw [lastTime_pos hn_pos, hj₀_last]
          rw [hτj₀]
          exact hlif.2.2.2.2.2.2.2.1 t ⟨hτj₀ ▸ hj₀_le, htT⟩

private lemma expPastFilter_sub_potential_of_lastTime_le {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α θ T : ℝ} {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) {t : ℝ} (ht : lastTime τ ≤ t) :
    expPastFilter f α t - potential τ q α θ t =
      Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0 + leakyIntegral f α (lastTime τ) t := by
  by_cases hn : n = 0
  · subst hn
    have hlast : lastTime τ = 0 := lastTime_zero τ
    have hpot : potential τ q α θ t = 0 := potential_eq_zero_of_lt q α θ (fun k ↦ k.elim0)
    have hadd := expPastFilter_add_leakyIntegral hf hlif.alpha_pos 0 t
    rw [hlast, hpot, sub_zero, ← hadd]
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let j₀ : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
    have hτj₀ : τ j₀ = lastTime τ := (lastTime_pos hn_pos τ).symm
    have hj₀_le : τ j₀ ≤ t := hτj₀ ▸ ht
    have hnext : ∀ k : Fin n, τ k ≤ t → k ≤ j₀ := fun k _ ↦ by
      simp only [Fin.le_def, j₀]
      omega
    have hadd := expPastFilter_add_leakyIntegral hf hlif.alpha_pos (τ j₀) t
    have hpot := potential_eq_exp_mul_potential hlif.strictMono_times q α θ hj₀_le hnext
    rw [← hadd, hpot]
    have hsub :
        Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) * expPastFilter f α (τ j₀) +
              leakyIntegral f α (τ j₀) t -
            Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) * potential τ q α θ (τ j₀) =
          Complex.exp ((α : ℂ) * ((τ j₀ : ℂ) - t)) *
              (expPastFilter f α (τ j₀) - potential τ q α θ (τ j₀)) +
            leakyIntegral f α (τ j₀) t := by ring
    rw [hsub, expPastFilter_sub_potential_at_spike hf hlif j₀, ← mul_assoc, ← Complex.exp_add,
      hτj₀]
    congr 3
    ring

/-- On-window bound: for `t ∈ [T̃₁, T]`, `‖F_α(t) - u_{τ,α}(t)‖ ≤ 2 θ`. -/
theorem norm_expPastFilter_sub_potential_on_window {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α α θ T : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (hα_spec : |α - α₀| ≤ Δ_α) {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) :
    let pu := pastCharge f α₀ Δ_α
    let fu := futureCharge f (lastTime τ) α₀ Δ_α
    let σ := logUncertainty pu fu θ
    let T₁_tilde := earlyCutoff σ α₀ Δ_α
    ∀ t ∈ Set.Icc T₁_tilde T, ‖expPastFilter f α t - potential τ q α θ t‖ ≤ 2 * θ := by
  intro pu fu σ T₁_tilde t ht
  have hσ_nonneg : 0 ≤ σ := logUncertainty_nonneg pu fu θ
  have hT₁_nonneg : 0 ≤ T₁_tilde := div_nonneg hσ_nonneg hα_low.le
  have ht0 : 0 ≤ t := hT₁_nonneg.trans ht.1
  obtain ⟨a, heq, hlt⟩ := expPastFilter_sub_potential_on_Icc_zero_T hf hlif ht0 ht.2
  rw [heq]
  have hpu0 : ‖expPastFilter f α 0‖ ≤ pu :=
    norm_integral_Iic_le_pastCharge hf hΔ_nonneg hα_low le_rfl hα_spec
  have hα_ge : α₀ - Δ_α ≤ α := by linarith [(abs_le.mp hα_spec).1]
  have hσ_le_αt : σ ≤ α * t := by
    have h1 : σ ≤ (α₀ - Δ_α) * t := by
      have hmul := mul_le_mul_of_nonneg_left ht.1 hα_low.le
      have heq_mul : (α₀ - Δ_α) * T₁_tilde = σ := by
        dsimp only [T₁_tilde]
        rw [earlyCutoff_def]
        field_simp [hα_low.ne']
      exact heq_mul ▸ hmul
    exact h1.trans (mul_le_mul_of_nonneg_right hα_ge ht0)
  have hexp_le : Real.exp (-α * t) ≤ Real.exp (-σ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpu_le : pu ≤ θ * Real.exp σ :=
    (le_max_left pu fu).trans (max_le_theta_mul_exp_logUncertainty hlif.theta_pos)
  have hterm1 : ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0‖ ≤ θ := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * t)).re = -α * t := by simp [Complex.mul_re]
    rw [hre]
    calc
      Real.exp (-α * t) * ‖expPastFilter f α 0‖
        ≤ Real.exp (-σ) * pu := mul_le_mul hexp_le hpu0 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-σ) * (θ * Real.exp σ) :=
          mul_le_mul_of_nonneg_left hpu_le (Real.exp_pos _).le
      _ = θ * (Real.exp (-σ) * Real.exp σ) := by ring
      _ = θ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc
    ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0 + leakyIntegral f α a t‖
      ≤ ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0‖ + ‖leakyIntegral f α a t‖ :=
        norm_add_le _ _
    _ ≤ θ + θ := add_le_add hterm1 hlt.le
    _ = 2 * θ := by ring

/-- Global bound on all of `ℝ`: `‖F_α(t) - u_{τ,α}(t)‖ ≤ pu + max θ fu`. -/
theorem norm_expPastFilter_sub_potential_le {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α α θ T : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (hα_spec : |α - α₀| ≤ Δ_α) {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) (t : ℝ) :
    ‖expPastFilter f α t - potential τ q α θ t‖ ≤
      pastCharge f α₀ Δ_α + max θ (futureCharge f (lastTime τ) α₀ Δ_α) := by
  let pu := pastCharge f α₀ Δ_α
  let fu := futureCharge f (lastTime τ) α₀ Δ_α
  have hpu0 : ‖expPastFilter f α 0‖ ≤ pu :=
    norm_integral_Iic_le_pastCharge hf hΔ_nonneg hα_low le_rfl hα_spec
  rcases le_or_gt t 0 with ht0 | ht0
  · have hpot : potential τ q α θ t = 0 := potential_eq_zero_of_lt q α θ fun k ↦
      lt_of_le_of_lt ht0 (hlif.times_pos k)
    rw [hpot, sub_zero]
    have hpu_t : ‖expPastFilter f α t‖ ≤ pu :=
      norm_integral_Iic_le_pastCharge hf hΔ_nonneg hα_low ht0 hα_spec
    have hmax_nonneg : 0 ≤ max θ fu := le_trans hlif.theta_pos.le (le_max_left _ _)
    linarith
  · rcases le_or_gt t T with htT | htT
    · obtain ⟨a, heq, hlt⟩ := expPastFilter_sub_potential_on_Icc_zero_T hf hlif ht0.le htT
      rw [heq]
      have hexp : Real.exp (-α * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlif.alpha_pos, ht0])
      have hterm1 : ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0‖ ≤ pu := by
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((α : ℂ) * t)).re = -α * t := by simp [Complex.mul_re]
        rw [hre]
        exact (mul_le_mul hexp hpu0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc
        ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0 + leakyIntegral f α a t‖
          ≤ ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0‖ + ‖leakyIntegral f α a t‖ :=
            norm_add_le _ _
        _ ≤ pu + θ := add_le_add hterm1 hlt.le
        _ ≤ pu + max θ fu := add_le_add_right (le_max_left _ _) pu
    · have hlast_le : lastTime τ ≤ t := hlif.2.2.2.2.1.trans htT.le
      rw [expPastFilter_sub_potential_of_lastTime_le hf hlif hlast_le]
      have hexp : Real.exp (-α * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlif.alpha_pos, ht0])
      have hterm1 : ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0‖ ≤ pu := by
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((α : ℂ) * t)).re = -α * t := by simp [Complex.mul_re]
        rw [hre]
        exact (mul_le_mul hexp hpu0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hterm2 : ‖leakyIntegral f α (lastTime τ) t‖ ≤ fu :=
        norm_leakyIntegral_le_futureCharge hf hΔ_nonneg hα_low hlast_le hα_spec
      calc
        ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0 +
            leakyIntegral f α (lastTime τ) t‖
          ≤ ‖Complex.exp (-((α : ℂ) * t)) * expPastFilter f α 0‖ +
              ‖leakyIntegral f α (lastTime τ) t‖ := norm_add_le _ _
        _ ≤ pu + fu := add_le_add hterm1 hterm2
        _ ≤ pu + max θ fu := add_le_add_right (le_max_right _ _) pu

/-- Off-window bound: for `t ∉ [T̃₁, T]`, `‖F_α(t) - u_{τ,α}(t)‖ ≤ pu + max θ fu`. -/
theorem norm_expPastFilter_sub_potential_outside {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α α θ T : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (hα_spec : |α - α₀| ≤ Δ_α) {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) :
    let pu := pastCharge f α₀ Δ_α
    let fu := futureCharge f (lastTime τ) α₀ Δ_α
    let σ := logUncertainty pu fu θ
    let T₁_tilde := earlyCutoff σ α₀ Δ_α
    ∀ t ∉ Set.Icc T₁_tilde T, ‖expPastFilter f α t - potential τ q α θ t‖ ≤ pu + max θ fu :=
  fun t _ ↦ norm_expPastFilter_sub_potential_le hf hΔ_nonneg hα_low hα_spec hlif t

/-! ### Section 4: Subexponential Tail Integrals and Perfect-Timing Lemma -/

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
  exact (le_max_left b 0).trans
    ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx))

/-- Exact evaluation `∫_{4σ²}^∞ exp(-√y) dy = 2 (2σ + 1) exp(-2σ)` for `σ ≥ 0`. -/
theorem integral_exp_neg_sqrt_Ioi {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ y in Set.Ioi (4 * σ ^ 2), Real.exp (-Real.sqrt y) =
      2 * (2 * σ + 1) * Real.exp (-2 * σ) := by
  let F : ℝ → ℝ := fun y ↦ -2 * (Real.sqrt y + 1) * Real.exp (-Real.sqrt y)
  have hcont : ContinuousWithinAt F (Set.Ici (4 * σ ^ 2)) (4 * σ ^ 2) :=
    (by fun_prop : Continuous F).continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioi (4 * σ ^ 2), HasDerivAt F (Real.exp (-Real.sqrt y)) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_le_of_lt (by positivity) hy
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := Real.hasDerivAt_sqrt hy_pos.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (Real.sqrt t + 1))
        (-2 * (1 / (2 * Real.sqrt y))) y :=
      (hsq.add_const 1).const_mul (-2)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.sqrt t))
        (Real.exp (-Real.sqrt y) * -(1 / (2 * Real.sqrt y))) y :=
      hsq.neg.exp
    refine (h1.mul h2).congr_deriv ?_
    have hne : Real.sqrt y ≠ 0 := hsqrt_pos.ne'
    field_simp
    ring
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) (Set.Ioi (4 * σ ^ 2)) := by
    refine integrable_exp_neg_sqrt_abs.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy_pos : 0 < y := lt_of_le_of_lt (by positivity) hy
    dsimp only
    rw [abs_of_pos hy_pos]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hu1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hu0 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hG : Tendsto (fun u : ℝ ↦ -2 * (u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
      have heq : (fun u : ℝ ↦ -2 * (u + 1) * Real.exp (-u)) =
          fun u ↦ -2 * (u * Real.exp (-u)) + -2 * Real.exp (-u) := by
        ext u; ring
      rw [heq]
      simpa using (hu1.const_mul (-2)).add (hu0.const_mul (-2))
    exact hG.comp tendsto_sqrt_atTop
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hsqrt4 : Real.sqrt (4 * σ ^ 2) = 2 * σ := by
    rw [show 4 * σ ^ 2 = (2 * σ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hftc]
  simp only [F, hsqrt4, neg_mul]
  ring

/-- Exact integral `∫_ℝ exp(-√|x|) dx = 4`. -/
theorem integral_exp_neg_sqrt_abs :
    ∫ x : ℝ, Real.exp (-Real.sqrt |x|) = 4 := by
  rw [integral_comp_abs (f := fun x : ℝ ↦ Real.exp (-Real.sqrt x))]
  have h0 := integral_exp_neg_sqrt_Ioi le_rfl
  norm_num [Real.exp_zero] at h0
  rw [h0]
  norm_num

/-- Global `L¹` bound `∫_ℝ ‖(α ψ + ψ')(x)‖ dx ≤ 4 C (α + 1)` for `α ≥ 0`. -/
theorem integral_norm_bandAnsatzKernel_one_le {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {α : ℝ} (hα : 0 ≤ α) :
    ∫ x : ℝ, ‖bandAnsatzKernel ψ 1 α x‖ ≤ 4 * C * (α + 1) := by
  have hintK : Integrable (fun x : ℝ ↦ ‖bandAnsatzKernel ψ 1 α x‖) :=
    (integrable_bandAnsatzKernel_one hψ α).norm
  have hdom : Integrable (fun x : ℝ ↦ C * (α + 1) * Real.exp (-Real.sqrt |x|)) :=
    integrable_exp_neg_sqrt_abs.const_mul _
  have hpt : ∀ x : ℝ, ‖bandAnsatzKernel ψ 1 α x‖ ≤
      C * (α + 1) * Real.exp (-Real.sqrt |x|) := fun x ↦ by
    rw [bandAnsatzKernel_one]
    have h1 := hψ.norm_le x
    have h2 := hψ.norm_deriv_le x
    calc
      ‖(α : ℂ) * ψ x + deriv ψ x‖
        ≤ ‖(α : ℂ) * ψ x‖ + ‖deriv ψ x‖ := norm_add_le _ _
      _ = α * ‖ψ x‖ + ‖deriv ψ x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      _ ≤ α * (C * Real.exp (-Real.sqrt |x|)) + C * Real.exp (-Real.sqrt |x|) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hα) h2
      _ = C * (α + 1) * Real.exp (-Real.sqrt |x|) := by ring
  refine (integral_mono hintK hdom hpt).trans_eq ?_
  rw [integral_const_mul, integral_exp_neg_sqrt_abs]
  ring

/-- Tail `L¹` bound for `t ∈ [T₁, T₂]`:
`∫_{x ∉ [T̃₁, T]} ‖(α ψ + ψ')(t - x)‖ dx ≤ 8 C (α + 1) exp(-σ)`. -/
theorem integral_norm_bandAnsatzKernel_one_tail_le {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {α₀ Δ_α α T pu fu θ : ℝ} (hα : 0 ≤ α) :
    let σ := logUncertainty pu fu θ
    let T₁_tilde := earlyCutoff σ α₀ Δ_α
    let (T₁, T₂) := inferenceWindow σ α₀ Δ_α 1 T
    ∀ t ∈ Set.Icc T₁ T₂,
      ∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖bandAnsatzKernel ψ 1 α (t - x)‖ ≤
        8 * C * (α + 1) * Real.exp (-σ) := by
  intro σ T₁_tilde
  dsimp only
  intro t ht
  have hT₁_eq : (inferenceWindow σ α₀ Δ_α 1 T).1 = T₁_tilde + 4 * σ ^ 2 := by
    simp only [inferenceWindow_def, T₁_tilde, earlyCutoff_def, div_one]
  have hT₂_eq : (inferenceWindow σ α₀ Δ_α 1 T).2 = T - 4 * σ ^ 2 := by
    simp only [inferenceWindow_def, div_one]
  have hσ : 0 ≤ σ := logUncertainty_nonneg pu fu θ
  have hintK : Integrable (fun x : ℝ ↦ ‖bandAnsatzKernel ψ 1 α (t - x)‖) :=
    (integrable_bandAnsatzKernel_one hψ α).norm.comp_sub_left t
  have hmeas_compl : MeasurableSet (Set.Icc T₁_tilde T)ᶜ := measurableSet_Icc.compl
  rw [← integral_indicator hmeas_compl]
  let g : ℝ → ℝ := (Set.Ici (4 * σ ^ 2)).indicator (fun y : ℝ ↦ Real.exp (-Real.sqrt y))
  have hg_int : Integrable (fun y : ℝ ↦ C * (α + 1) * g |y|) := by
    refine (integrable_exp_neg_sqrt_abs.const_mul (C * (α + 1))).mono' ?_ ?_
    · have hg_meas : Measurable g :=
        Measurable.indicator (by fun_prop) measurableSet_Ici
      exact (measurable_const.mul (hg_meas.comp continuous_abs.measurable)).aestronglyMeasurable
    · refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hψ.pos.le (by linarith))]
      by_cases hy : 4 * σ ^ 2 ≤ |y|
      · simp [g, hy]
      · have hy_not : |y| ∉ Set.Ici (4 * σ ^ 2) := hy
        simp only [g, Set.indicator_of_notMem hy_not, mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg hψ.pos.le (by linarith)) (Real.exp_pos _).le
  have hdom_shift : Integrable (fun x : ℝ ↦ C * (α + 1) * g |t - x|) :=
    hg_int.comp_sub_left t
  have hpt : ∀ x : ℝ,
      (Set.Icc T₁_tilde T)ᶜ.indicator (fun x : ℝ ↦ ‖bandAnsatzKernel ψ 1 α (t - x)‖) x ≤
        C * (α + 1) * g |t - x| := fun x ↦ by
    by_cases hx : x ∈ Set.Icc T₁_tilde T
    · have hx_not : x ∉ (Set.Icc T₁_tilde T)ᶜ := notMem_compl_iff.mpr hx
      rw [Set.indicator_of_notMem hx_not]
      have hgnn : 0 ≤ g |t - x| := by
        by_cases hy : 4 * σ ^ 2 ≤ |t - x|
        · simp [g, hy, (Real.exp_pos _).le]
        · have hy_not : |t - x| ∉ Set.Ici (4 * σ ^ 2) := hy
          simp [g, hy_not]
      exact mul_nonneg (mul_nonneg hψ.pos.le (by linarith)) hgnn
    · have hmem_compl : x ∈ (Set.Icc T₁_tilde T)ᶜ := hx
      rw [Set.indicator_of_mem hmem_compl]
      have hdist : 4 * σ ^ 2 ≤ |t - x| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx1 | hx2
        · have ht1 : T₁_tilde + 4 * σ ^ 2 ≤ t := hT₁_eq ▸ ht.1
          exact (by linarith : 4 * σ ^ 2 ≤ t - x).trans (le_abs_self _)
        · have ht2 : t ≤ T - 4 * σ ^ 2 := hT₂_eq ▸ ht.2
          exact (by linarith : 4 * σ ^ 2 ≤ -(t - x)).trans (neg_le_abs _)
      have hK_le : ‖bandAnsatzKernel ψ 1 α (t - x)‖ ≤
          C * (α + 1) * Real.exp (-Real.sqrt |t - x|) := by
        rw [bandAnsatzKernel_one]
        have h1 := hψ.norm_le (t - x)
        have h2 := hψ.norm_deriv_le (t - x)
        calc
          ‖(α : ℂ) * ψ (t - x) + deriv ψ (t - x)‖
            ≤ ‖(α : ℂ) * ψ (t - x)‖ + ‖deriv ψ (t - x)‖ := norm_add_le _ _
          _ = α * ‖ψ (t - x)‖ + ‖deriv ψ (t - x)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
          _ ≤ α * (C * Real.exp (-Real.sqrt |t - x|)) + C * Real.exp (-Real.sqrt |t - x|) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hα) h2
          _ = C * (α + 1) * Real.exp (-Real.sqrt |t - x|) := by ring
      simpa [g, hdist] using hK_le
  have hint_lhs : Integrable
      ((Set.Icc T₁_tilde T)ᶜ.indicator (fun x : ℝ ↦ ‖bandAnsatzKernel ψ 1 α (t - x)‖)) :=
    (integrable_indicator_iff hmeas_compl).mpr hintK.integrableOn
  have hmono := integral_mono hint_lhs hdom_shift hpt
  have hshift :
      (∫ x : ℝ, C * (α + 1) * g |t - x|) = ∫ y : ℝ, C * (α + 1) * g |y| :=
    MeasureTheory.integral_sub_left_eq_self (fun y : ℝ ↦ C * (α + 1) * g |y|) volume t
  rw [hshift, integral_const_mul, integral_comp_abs (f := g)] at hmono
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), g x) =
      ∫ y in Set.Ioi (4 * σ ^ 2), Real.exp (-Real.sqrt y) := by
    have hsplit : (∫ x in Set.Ioi (0 : ℝ), g x) =
        ∫ x in Set.Ioi (0 : ℝ) ∩ Set.Ici (4 * σ ^ 2), Real.exp (-Real.sqrt x) := by
      have hind_eq : (fun x : ℝ ↦ g x) =
          (Set.Ici (4 * σ ^ 2)).indicator (fun y : ℝ ↦ Real.exp (-Real.sqrt y)) := rfl
      rw [hind_eq, setIntegral_indicator measurableSet_Ici]
    rw [hsplit]
    by_cases hσ0 : σ = 0
    · rw [hσ0]
      norm_num
    · have hσ_pos : 0 < 4 * σ ^ 2 := by positivity
      have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (4 * σ ^ 2) = Set.Ici (4 * σ ^ 2) :=
        Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hσ_pos)
      rw [hinter, integral_Ici_eq_integral_Ioi]
  rw [hIoi, integral_exp_neg_sqrt_Ioi hσ] at hmono
  have hexp_bound : (2 * σ + 1) * Real.exp (-2 * σ) ≤ 2 * Real.exp (-σ) := by
    have h1 : 2 * σ + 1 ≤ 2 * (σ + 1) := by linarith
    have h2 : σ + 1 ≤ Real.exp σ := by linarith [Real.add_one_le_exp σ]
    have h3 : 2 * σ + 1 ≤ 2 * Real.exp σ := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    calc
      (2 * σ + 1) * Real.exp (-2 * σ)
        ≤ (2 * Real.exp σ) * Real.exp (-2 * σ) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = 2 * (Real.exp σ * Real.exp (-2 * σ)) := by ring
      _ = 2 * Real.exp (-σ) := by rw [← Real.exp_add]; ring_nf
  have h4Cα_nn : 0 ≤ 4 * C * (α + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) hψ.pos.le) (by linarith)
  calc
    ∫ x : ℝ, (Set.Icc T₁_tilde T)ᶜ.indicator (fun x : ℝ ↦ ‖bandAnsatzKernel ψ 1 α (t - x)‖) x
      ≤ C * (α + 1) * (2 * (2 * (2 * σ + 1) * Real.exp (-2 * σ))) := hmono
    _ = 4 * C * (α + 1) * ((2 * σ + 1) * Real.exp (-2 * σ)) := by ring
    _ ≤ 4 * C * (α + 1) * (2 * Real.exp (-σ)) :=
        mul_le_mul_of_nonneg_left hexp_bound h4Cα_nn
    _ = 8 * C * (α + 1) * Real.exp (-σ) := by ring

/-- Pointwise Step 4 error bound for `t ∈ [T₁, T₂]`:
`‖((α ψ + ψ') * (F_α - u_{τ,α}))(t)‖ ≤ 28 C (α + 1) θ`. -/
theorem norm_convolution_bandAnsatzKernel_expPastFilter_sub_potential_le
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α α θ T : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (hα_spec : |α - α₀| ≤ Δ_α) {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) :
    let pu := pastCharge f α₀ Δ_α
    let fu := futureCharge f (lastTime τ) α₀ Δ_α
    let σ := logUncertainty pu fu θ
    let (T₁, T₂) := inferenceWindow σ α₀ Δ_α 1 T
    ∀ t ∈ Set.Icc T₁ T₂,
      ‖MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (expPastFilter f α)
          (ContinuousLinearMap.mul ℂ ℂ) volume t -
        MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (potential τ q α θ)
          (ContinuousLinearMap.mul ℂ ℂ) volume t‖ ≤
        28 * C * (α + 1) * θ := by
  intro pu fu σ
  dsimp only
  intro t ht
  let T₁_tilde := earlyCutoff σ α₀ Δ_α
  let K := bandAnsatzKernel ψ 1 α
  let F := expPastFilter f α
  let u := potential τ q α θ
  have hK1 : Integrable K := integrable_bandAnsatzKernel_one hψ α
  have hK_mem1 : MemLp K 1 volume := memLp_one_iff_integrable.mpr hK1
  have hF_mem : MemLp F ∞ volume := memLp_top_expPastFilter hf hlif.alpha_pos
  have hu_mem : MemLp u ∞ volume :=
    memLp_top_potential τ hlif.norm_phase hlif.alpha_pos.le hlif.theta_pos.le
  have hKF_ex : MeasureTheory.ConvolutionExistsAt K F t (ContinuousLinearMap.mul ℂ ℂ) volume :=
    MeasureTheory.ConvolutionExists.of_memLp_memLp _ hK_mem1 hF_mem t
  have hKu_ex : MeasureTheory.ConvolutionExistsAt K u t (ContinuousLinearMap.mul ℂ ℂ) volume :=
    MeasureTheory.ConvolutionExists.of_memLp_memLp _ hK_mem1 hu_mem t
  have hKF_int : Integrable (fun x : ℝ ↦ K (t - x) * F x) := hKF_ex.integrable_swap
  have hKu_int : Integrable (fun x : ℝ ↦ K (t - x) * u x) := hKu_ex.integrable_swap
  have hsub_eq :
      MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume t -
          MeasureTheory.convolution K u (ContinuousLinearMap.mul ℂ ℂ) volume t =
        ∫ x : ℝ, K (t - x) * (F x - u x) := by
    rw [MeasureTheory.convolution_mul_swap, MeasureTheory.convolution_mul_swap,
      ← integral_sub hKF_int hKu_int]
    congr 1 with x
    ring
  have hint_prod : Integrable (fun x : ℝ ↦ K (t - x) * (F x - u x)) := by
    have heq : (fun x : ℝ ↦ K (t - x) * (F x - u x)) =
        fun x : ℝ ↦ K (t - x) * F x - K (t - x) * u x := by
      ext x; ring
    rw [heq]
    exact hKF_int.sub hKu_int
  rw [hsub_eq]
  have hnorm_le : ‖∫ x : ℝ, K (t - x) * (F x - u x)‖ ≤ ∫ x : ℝ, ‖K (t - x) * (F x - u x)‖ :=
    norm_integral_le_integral_norm _
  have hint_norm_split : Integrable (fun x : ℝ ↦ ‖K (t - x) * (F x - u x)‖) := hint_prod.norm
  rw [← integral_add_compl (s := Set.Icc T₁_tilde T) measurableSet_Icc hint_norm_split]
    at hnorm_le
  have hint_K_shift : Integrable (fun x : ℝ ↦ ‖K (t - x)‖) := hK1.norm.comp_sub_left t
  have hin_bound :
      (∫ x in Set.Icc T₁_tilde T, ‖K (t - x) * (F x - u x)‖) ≤
        2 * θ * ∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_norm_split.integrableOn (hint_K_shift.integrableOn.const_mul _)
      measurableSet_Icc fun x hx ↦ ?_
    rw [norm_mul]
    have hwin := norm_expPastFilter_sub_potential_on_window hf hΔ_nonneg hα_low hα_spec hlif x hx
    exact (mul_le_mul_of_nonneg_left hwin (norm_nonneg _)).trans_eq (by ring)
  have hout_bound :
      (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x) * (F x - u x)‖) ≤
        (pu + max θ fu) * ∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_norm_split.integrableOn (hint_K_shift.integrableOn.const_mul _)
      measurableSet_Icc.compl fun x hx ↦ ?_
    rw [norm_mul]
    have hout := norm_expPastFilter_sub_potential_outside hf hΔ_nonneg hα_low hα_spec hlif x hx
    exact (mul_le_mul_of_nonneg_left hout (norm_nonneg _)).trans_eq (by ring)
  have hsplit_coeff : pu + max θ fu ≤ θ + 2 * max pu fu := by
    have hpu_nn : 0 ≤ pu := pastCharge_nonneg hf hΔ_nonneg hα_low
    have hfu_nn : 0 ≤ fu := futureCharge_nonneg hf (lastTime τ) hΔ_nonneg hα_low
    rcases le_total θ fu with hle | hle
    · rw [max_eq_right hle]
      linarith [le_max_left pu fu, le_max_right pu fu, hlif.theta_pos]
    · rw [max_eq_left hle]
      linarith [le_max_left pu fu, hfu_nn, le_max_right pu fu]
  have hint_compl_nn : 0 ≤ ∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖ :=
    setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ norm_nonneg _
  have hout_bound2 :
      (pu + max θ fu) * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) ≤
        θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) +
          2 * max pu fu * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) := by
    nlinarith
  have hcomb_K :
      2 * θ * (∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
          θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) ≤
        2 * θ * (4 * C * (α + 1)) := by
    have h1 : θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) ≤
        2 * θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) := by
      nlinarith [hlif.theta_pos]
    have hadd_K :
        (∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
            (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) =
          ∫ x : ℝ, ‖K x‖ := by
      rw [integral_add_compl measurableSet_Icc hint_K_shift]
      exact MeasureTheory.integral_sub_left_eq_self (fun y : ℝ ↦ ‖K y‖) volume t
    calc
      2 * θ * (∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
          θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖)
        ≤ 2 * θ * (∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
            2 * θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) := by gcongr
      _ = 2 * θ * ((∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
            (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖)) := by ring
      _ = 2 * θ * ∫ x : ℝ, ‖K x‖ := by rw [hadd_K]
      _ ≤ 2 * θ * (4 * C * (α + 1)) :=
          mul_le_mul_of_nonneg_left (integral_norm_bandAnsatzKernel_one_le hψ hlif.alpha_pos.le)
            (by linarith [hlif.theta_pos])
  have htail_K :
      2 * max pu fu * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) ≤
        16 * C * (α + 1) * θ := by
    have hmax_le : max pu fu ≤ θ * Real.exp σ :=
      max_le_theta_mul_exp_logUncertainty hlif.theta_pos
    have htail := integral_norm_bandAnsatzKernel_one_tail_le hψ
      (α₀ := α₀) (Δ_α := Δ_α) (T := T) (pu := pu) (fu := fu) (θ := θ) hlif.alpha_pos.le t ht
    have h2θ_nn : 0 ≤ 2 * (θ * Real.exp σ) :=
      mul_nonneg zero_le_two (mul_nonneg hlif.theta_pos.le (Real.exp_pos _).le)
    calc
      2 * max pu fu * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖)
        ≤ 2 * (θ * Real.exp σ) * (8 * C * (α + 1) * Real.exp (-σ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmax_le zero_le_two) htail
            hint_compl_nn h2θ_nn
      _ = 16 * C * (α + 1) * θ * (Real.exp σ * Real.exp (-σ)) := by ring
      _ = 16 * C * (α + 1) * θ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hCαθ : 0 ≤ C * (α + 1) * θ :=
    mul_nonneg (mul_nonneg hψ.pos.le (by linarith [hlif.alpha_pos])) hlif.theta_pos.le
  calc
    ‖∫ x : ℝ, K (t - x) * (F x - u x)‖
      ≤ (∫ x in Set.Icc T₁_tilde T, ‖K (t - x) * (F x - u x)‖) +
          (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x) * (F x - u x)‖) := hnorm_le
    _ ≤ 2 * θ * (∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
          (pu + max θ fu) * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) :=
        add_le_add hin_bound hout_bound
    _ ≤ 2 * θ * (∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
          (θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) +
            2 * max pu fu * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖)) := by gcongr
    _ = (2 * θ * (∫ x in Set.Icc T₁_tilde T, ‖K (t - x)‖) +
            θ * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖)) +
          2 * max pu fu * (∫ x in (Set.Icc T₁_tilde T)ᶜ, ‖K (t - x)‖) := by ring
    _ ≤ 2 * θ * (4 * C * (α + 1)) + 16 * C * (α + 1) * θ := add_le_add hcomb_K htail_K
    _ = 24 * (C * (α + 1) * θ) := by ring
    _ ≤ 28 * (C * (α + 1) * θ) := by linarith
    _ = 28 * C * (α + 1) * θ := by ring

/-- Bandwidth-`1`, zero-timing/leakage-uncertainty reconstruction error bound:
`‖f - (α ψ + ψ') * u_{τ,α}‖_{L^∞[T₁, T₂]} ≤ Δ₁ + 28 C (α + 1) θ`. -/
theorem perfect_reconstruction_bound
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Δ₁ : ℝ} (hbw : HasApproxBandwidth fHat 1 Δ₁)
    {α₀ Δ_α α θ T : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (hα_spec : |α - α₀| ≤ Δ_α)
    {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) :
    let pu := pastCharge f α₀ Δ_α
    let fu := futureCharge f (lastTime τ) α₀ Δ_α
    let σ := logUncertainty pu fu θ
    let (T₁, T₂) := inferenceWindow σ α₀ Δ_α 1 T
    linftyNormOn (Set.Icc T₁ T₂)
      (fun t ↦ f t - MeasureTheory.convolution (bandAnsatzKernel ψ 1 α)
        (potential τ q α θ) (ContinuousLinearMap.mul ℂ ℂ) volume t) ≤
      Δ₁ + 28 * C * (α + 1) * θ := by
  intro pu fu σ
  dsimp only
  let K := bandAnsatzKernel ψ 1 α
  let F := expPastFilter f α
  let u := potential τ q α θ
  let s := Set.Icc (inferenceWindow σ α₀ Δ_α 1 T).1 (inferenceWindow σ α₀ Δ_α 1 T).2
  have hK1 : Integrable K := integrable_bandAnsatzKernel_one hψ α
  have hKF_mem : MemLp (MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume)
      ∞ volume :=
    memLp_top_convolution_integrable hK1 (memLp_top_expPastFilter hf.memLp_top hlif.alpha_pos)
  have hu_mem : MemLp u ∞ volume :=
    memLp_top_potential τ hlif.norm_phase hlif.alpha_pos.le hlif.theta_pos.le
  have hKu_mem : MemLp (MeasureTheory.convolution K u (ContinuousLinearMap.mul ℂ ℂ) volume)
      ∞ volume :=
    memLp_top_convolution_integrable hK1 hu_mem
  have hsplit :
      (fun t : ℝ ↦ f t - MeasureTheory.convolution K u (ContinuousLinearMap.mul ℂ ℂ) volume t) =
        fun t : ℝ ↦
          (f t - MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume t) +
            (MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume t -
              MeasureTheory.convolution K u (ContinuousLinearMap.mul ℂ ℂ) volume t) := by
    ext t; ring
  rw [hsplit]
  have hm1 : MemLp
      (fun t : ℝ ↦ f t - MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume t)
      ∞ (volume.restrict s) :=
    (hf.memLp_top.sub hKF_mem).restrict s
  have hm2 : MemLp
      (fun t : ℝ ↦ MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume t -
        MeasureTheory.convolution K u (ContinuousLinearMap.mul ℂ ℂ) volume t)
      ∞ (volume.restrict s) :=
    (hKF_mem.sub hKu_mem).restrict s
  have htri := linftyNormOn_add_le hm1 hm2
  have hb1 : linftyNormOn s
      (fun t : ℝ ↦ f t - MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume t) ≤
        Δ₁ :=
    linftyNormOn_sub_convolution_bandAnsatzKernel_expPastFilter_le hψ hf hbw hlif.alpha_pos s
  have hb2 : linftyNormOn s
      (fun t : ℝ ↦ MeasureTheory.convolution K F (ContinuousLinearMap.mul ℂ ℂ) volume t -
        MeasureTheory.convolution K u (ContinuousLinearMap.mul ℂ ℂ) volume t) ≤
        28 * C * (α + 1) * θ := by
    have hbd_nn : 0 ≤ 28 * C * (α + 1) * θ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hψ.pos.le)
        (by linarith [hlif.alpha_pos])) hlif.theta_pos.le
    refine linftyNormOn_le_of_ae_bound hbd_nn hm2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_convolution_bandAnsatzKernel_expPastFilter_sub_potential_le hψ hf.memLp_top
      hΔ_nonneg hα_low hα_spec hlif t ht
  exact htri.trans (add_le_add hb1 hb2)

/-- Equivalent statement in terms of `bandAnsatz ψ 1 τ q α θ`. -/
theorem perfect_reconstruction_bound_bandAnsatz
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Δ₁ : ℝ} (hbw : HasApproxBandwidth fHat 1 Δ₁)
    {α₀ Δ_α α θ T : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (hα_spec : |α - α₀| ≤ Δ_α)
    {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ}
    (hlif : IsLIFOutput f α θ T n τ q) :
    let pu := pastCharge f α₀ Δ_α
    let fu := futureCharge f (lastTime τ) α₀ Δ_α
    let σ := logUncertainty pu fu θ
    let (T₁, T₂) := inferenceWindow σ α₀ Δ_α 1 T
    linftyNormOn (Set.Icc T₁ T₂) (fun t ↦ f t - bandAnsatz ψ 1 τ q α θ t) ≤
      Δ₁ + 28 * C * (α + 1) * θ := by
  have hK1 : Integrable (bandAnsatzKernel ψ 1 α) := integrable_bandAnsatzKernel_one hψ α
  have hfun : (fun t ↦ f t - bandAnsatz ψ 1 τ q α θ t) =
      fun t ↦ f t - MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (potential τ q α θ)
        (ContinuousLinearMap.mul ℂ ℂ) volume t := by
    ext t
    rw [bandAnsatz_eq_convolution_potential hK1 hlif.strictMono_times q hlif.alpha_pos.le θ t]
  rw [hfun]
  exact perfect_reconstruction_bound hψ hf hbw hΔ_nonneg hα_low hα_spec hlif

end Papers.arxiv_2412_12994
