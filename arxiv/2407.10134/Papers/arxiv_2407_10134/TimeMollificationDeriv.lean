module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10134.TimeMollification
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Derivatives, Adjointness, and Pointwise Bounds for Symmetric Time Mollification

Formalizes time differentiation across vanishing endpoints, `L²(0, T; H)` self-adjointness and
integration-by-parts duality, preservation of `[0, 1]` concentration bounds, and uniform-in-space
temporal Lipschitz regularity for `Papers.«arxiv-2407.10134».timeMollify`
(`main.tex`, `arXiv:2407.10134`).

## Main declarations

* `Papers.«arxiv-2407.10134».hasDerivAt_timeMollify`,
  `Papers.«arxiv-2407.10134».hasDerivAt_timeMollify_of_weakDeriv`,
  `Papers.«arxiv-2407.10134».deriv_timeMollify_eq_timeMollify_deriv`,
  `Papers.«arxiv-2407.10134».hasWeakLineDerivOn_timeMollify_of_weakDeriv`:
  differentiation of `timeMollify` and commutation with weak time derivatives.
* `Papers.«arxiv-2407.10134».integral_inner_timeMollify_eq`,
  `Papers.«arxiv-2407.10134».integral_mul_timeMollify_eq`,
  `Papers.«arxiv-2407.10134».integral_inner_deriv_timeMollify_eq`,
  `Papers.«arxiv-2407.10134».integral_inner_gradient_timeMollify_eq`:
  `L²(0, T; H)` symmetry and mollification adjointness with weak time derivatives and `W^{1,2}`
  spatial gradients.
* `Papers.«arxiv-2407.10134».ae_mem_Icc_timeMollify`,
  `Papers.«arxiv-2407.10134».exists_lipschitz_ae_timeMollify`:
  preservation of `[0, 1]` bounds and uniform-in-space temporal Lipschitz regularity.

## Source correspondence (`main.tex`)

* `\label{mol}` (lines 286--305) — `hasDerivAt_timeMollify_of_weakDeriv`,
  `integral_inner_timeMollify_eq`, `integral_inner_deriv_timeMollify_eq`,
  `integral_inner_gradient_timeMollify_eq`.
* Mollified-test regularity and `[0, 1]` bounds (lines 288--353) — `ae_mem_Icc_timeMollify`,
  `exists_lipschitz_ae_timeMollify`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped Convolution ENNReal InnerProductSpace Topology

/-! ### Differentiation and adjointness of `timeMollify` -/

section DerivativesAndAdjointness

/-- Classical time derivative formula for `timeMollify ε hε T v` when `v ∈ L¹(0, T; F)`. -/
theorem hasDerivAt_timeMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε T : ℝ} (hε : 0 < ε) {v : ℝ → F} (hv : IntegrableOn v (Ioo 0 T))
    (t : ℝ) :
    HasDerivAt (timeMollify ε hε T v)
      (∫ τ in Ioo 0 T, deriv (timeMollifyKernel ε hε) (t - τ) • v τ) t := by
  have heq : timeMollify ε hε T v =
      timeMollifyKernel ε hε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ioo 0 T).indicator v) :=
    funext (timeMollify_eq_convolution ε hε T v)
  have hloc : LocallyIntegrable ((Ioo 0 T).indicator v) volume :=
    (hv.integrable_indicator measurableSet_Ioo).locallyIntegrable
  have hder := (hasCompactSupport_timeMollifyKernel hε).hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_timeMollifyKernel hε) hloc t
  rw [← heq] at hder
  convert hder using 1
  rw [convolution_eq_swap, ← integral_indicator measurableSet_Ioo]
  congr 1
  ext τ
  simp only [ContinuousLinearMap.lsmul_apply, indicator_smul]

/-- Differentiation of `timeMollify ε hε T v` commutes with a weak time derivative `v'` when
`v` is continuous on `[0, T]` and vanishes at `0` and `T`. -/
theorem hasDerivAt_timeMollify_of_weakDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε T : ℝ} (hε : 0 < ε) {v v' : ℝ → F}
    (hv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ v v' 1)
    (hv' : IntegrableOn v' (Ioo 0 T)) (hvc : ContinuousOn v (Icc 0 T))
    (hv0 : v 0 = 0) (hvT : v T = 0) (t : ℝ) :
    HasDerivAt (timeMollify ε hε T v) (timeMollify ε hε T v' t) t := by
  rcases le_or_gt T 0 with hT | hT
  · have hzero : ∀ g : ℝ → F, timeMollify ε hε T g = fun _ ↦ 0 := fun g ↦ funext fun s ↦ by
      rw [timeMollify_def, Ioo_eq_empty (not_lt.2 hT), Measure.restrict_empty,
        integral_zero_measure]
    rw [hzero v, hzero v']
    exact hasDerivAt_const t (0 : F)
  · have hv_int : IntegrableOn v (Ioo 0 T) := hvc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hder := hasDerivAt_timeMollify hε hv_int t
    let φ : ℝ → ℝ := fun τ ↦ timeMollifyKernel ε hε (t - τ)
    have hφ : ContDiff ℝ 1 φ :=
      (contDiff_timeMollifyKernel hε).comp (contDiff_const.sub contDiff_id)
    have hibp := hv.integral_deriv_smul_eq_sub hv' hvc EventuallyEq.rfl hT.le hφ
    rw [hv0, hvT, smul_zero, smul_zero, sub_zero, zero_sub] at hibp
    have hneg : ∀ τ, deriv (timeMollifyKernel ε hε) (t - τ) = -deriv φ τ := fun τ ↦ by
      have hd1 : HasDerivAt (timeMollifyKernel ε hε) (deriv (timeMollifyKernel ε hε) (t - τ))
          (t - τ) :=
        ((contDiff_timeMollifyKernel hε (n := 1)).differentiable one_ne_zero (t - τ)).hasDerivAt
      have hd2 : HasDerivAt (fun s ↦ t - s) (-1) τ := (hasDerivAt_id τ).const_sub t
      have hdc : HasDerivAt φ (deriv (timeMollifyKernel ε hε) (t - τ) * (-1)) τ :=
        hd1.comp τ hd2
      rw [hdc.deriv]
      ring
    have heq_int : ∫ τ in Ioo 0 T, deriv (timeMollifyKernel ε hε) (t - τ) • v τ =
        timeMollify ε hε T v' t := by
      calc ∫ τ in Ioo 0 T, deriv (timeMollifyKernel ε hε) (t - τ) • v τ
          = ∫ τ in (0 : ℝ)..T, deriv (timeMollifyKernel ε hε) (t - τ) • v τ := by
              rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
        _ = ∫ τ in (0 : ℝ)..T, -(deriv φ τ • v τ) := by
              refine intervalIntegral.integral_congr fun τ _ ↦ ?_
              rw [hneg τ, neg_smul]
        _ = -∫ τ in (0 : ℝ)..T, deriv φ τ • v τ := intervalIntegral.integral_neg
        _ = ∫ τ in (0 : ℝ)..T, φ τ • v' τ := by rw [hibp, neg_neg]
        _ = timeMollify ε hε T v' t := by
              rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
                timeMollify_def]
    rwa [heq_int] at hder

/-- Derivative formula `deriv (timeMollify ε hε T v) t = timeMollify ε hε T v' t` for weak
derivatives vanishing at `0` and `T`. -/
theorem deriv_timeMollify_eq_timeMollify_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ε T : ℝ} (hε : 0 < ε) {v v' : ℝ → F}
    (hv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ v v' 1)
    (hv' : IntegrableOn v' (Ioo 0 T)) (hvc : ContinuousOn v (Icc 0 T))
    (hv0 : v 0 = 0) (hvT : v T = 0) (t : ℝ) :
    deriv (timeMollify ε hε T v) t = timeMollify ε hε T v' t :=
  (hasDerivAt_timeMollify_of_weakDeriv hε hv hv' hvc hv0 hvT t).deriv

/-- Weak time derivative on `(0, T)` of `timeMollify ε hε T v` equals `timeMollify ε hε T v'`
when `v` is continuous on `[0, T]` and vanishes at `0` and `T`. -/
theorem hasWeakLineDerivOn_timeMollify_of_weakDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ε T : ℝ} (hε : 0 < ε) {v v' : ℝ → F}
    (hv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ v v' 1)
    (hv' : IntegrableOn v' (Ioo 0 T)) (hvc : ContinuousOn v (Icc 0 T))
    (hv0 : v 0 = 0) (hvT : v T = 0) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (timeMollify ε hε T v) (timeMollify ε hε T v') 1 := by
  have := hv.completeSpace
  have hv_int : IntegrableOn v (Ioo 0 T) := hvc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((continuous_timeMollify hε hv_int).locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
    ((continuous_timeMollify hε hv').locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
    fun t _ ↦ ?_
  simpa using
    (hasDerivAt_timeMollify_of_weakDeriv hε hv hv' hvc hv0 hvT t).hasFDerivAt.hasLineDerivAt 1

/-- `timeMollify ε hε T` is self-adjoint on `L²(0, T; H)` (more generally for any
`v, w ∈ L¹(0, T; H)`). -/
theorem integral_inner_timeMollify_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ε T : ℝ} (hε : 0 < ε) {v w : ℝ → H}
    (hv : IntegrableOn v (Ioo 0 T)) (hw : IntegrableOn w (Ioo 0 T)) :
    ∫ t in Ioo 0 T, ⟪v t, timeMollify ε hε T w t⟫_ℝ =
      ∫ t in Ioo 0 T, ⟪timeMollify ε hε T v t, w t⟫_ℝ := by
  let μ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := (continuous_timeMollifyKernel hε).norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_timeMollifyKernel hε).norm
  have hL : ∀ t, ⟪v t, timeMollify ε hε T w t⟫_ℝ =
      ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) * ⟪v t, w τ⟫_ℝ := fun t ↦ by
    rw [timeMollify_def, ← innerSL_apply_apply,
      ← (innerSL ℝ (v t)).integral_comp_comm (integrable_timeMollifyKernel_smul hε hw t)]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_smul_right]
  have hR : ∀ τ, ⟪timeMollify ε hε T v τ, w τ⟫_ℝ =
      ∫ t in Ioo 0 T, timeMollifyKernel ε hε (t - τ) * ⟪v t, w τ⟫_ℝ := fun τ ↦ by
    rw [timeMollify_def, real_inner_comm, ← innerSL_apply_apply,
      ← (innerSL ℝ (w τ)).integral_comp_comm (integrable_timeMollifyKernel_smul hε hv τ)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm,
      show τ - t = -(t - τ) by ring, timeMollifyKernel_neg hε]
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ timeMollifyKernel ε hε (p.1 - p.2) * ⟪v p.1, w p.2⟫_ℝ) (μ.prod μ) :=
    ((continuous_timeMollifyKernel hε).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hv.aestronglyMeasurable.comp_fst.inner hw.aestronglyMeasurable.comp_snd)
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ timeMollifyKernel ε hε (p.1 - p.2) * ⟪v p.1, w p.2⟫_ℝ) (μ.prod μ) := by
    refine ((hv.norm.const_mul M).mul_prod hw.norm).mono' hmeas (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    refine mul_le_mul (hM ⟨p.1 - p.2, rfl⟩) (abs_real_inner_le_norm _ _) (abs_nonneg _) ?_
    exact (abs_nonneg _).trans (hM ⟨p.1 - p.2, rfl⟩)
  calc ∫ t in Ioo 0 T, ⟪v t, timeMollify ε hε T w t⟫_ℝ
      = ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) * ⟪v t, w τ⟫_ℝ :=
          integral_congr_ae (.of_forall hL)
    _ = ∫ τ in Ioo 0 T, ∫ t in Ioo 0 T, timeMollifyKernel ε hε (t - τ) * ⟪v t, w τ⟫_ℝ :=
          integral_integral_swap hint
    _ = ∫ τ in Ioo 0 T, ⟪timeMollify ε hε T v τ, w τ⟫_ℝ :=
          (integral_congr_ae (.of_forall hR)).symm

/-- Scalar self-adjointness of `timeMollify ε hε T` on `(0, T)`. -/
theorem integral_mul_timeMollify_eq {ε T : ℝ} (hε : 0 < ε) {a b : ℝ → ℝ}
    (ha : IntegrableOn a (Ioo 0 T)) (hb : IntegrableOn b (Ioo 0 T)) :
    ∫ t in Ioo 0 T, a t * timeMollify ε hε T b t =
      ∫ t in Ioo 0 T, timeMollify ε hε T a t * b t := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    (integral_inner_timeMollify_eq hε hb ha).symm

/-- Moving time differentiation and mollification onto `v` for test curves `φ` vanishing at `0`
and `T`: `∫ ⟪v, ∂_t φ^ε⟫ = ∫ ⟪v^ε, φ'⟫`. -/
theorem integral_inner_deriv_timeMollify_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ε T : ℝ} (hε : 0 < ε) {v φ φ' : ℝ → H}
    (hv : IntegrableOn v (Ioo 0 T))
    (hφ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ φ φ' 1)
    (hφ' : IntegrableOn φ' (Ioo 0 T)) (hφc : ContinuousOn φ (Icc 0 T))
    (hφ0 : φ 0 = 0) (hφT : φ T = 0) :
    ∫ t in Ioo 0 T, ⟪v t, deriv (timeMollify ε hε T φ) t⟫_ℝ =
      ∫ t in Ioo 0 T, ⟪timeMollify ε hε T v t, φ' t⟫_ℝ := by
  simp_rw [deriv_timeMollify_eq_timeMollify_deriv hε hφ hφ' hφc hφ0 hφT]
  exact integral_inner_timeMollify_eq hε hv hφ'

/-- Moving time mollification from a `W^{1,2}` test curve `φ` onto a vector field `v` inside the
spatial gradient pairing `∫ ⟪v, ∇(φ^ε)⟫ = ∫ ⟪v^ε, ∇φ⟫`. -/
theorem integral_inner_gradient_timeMollify_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {ε T : ℝ} (hε : 0 < ε)
    {v : ℝ → Lp E 2 (μ.restrict Ω)} (hv : IntegrableOn v (Ioo 0 T))
    {φ : ℝ → W1p μ Ω 2} (hφ : IntegrableOn φ (Ioo 0 T)) :
    ∫ t in Ioo 0 T, ⟪v t, W1p.gradient (timeMollify ε hε T φ t)⟫_ℝ =
      ∫ t in Ioo 0 T, ⟪timeMollify ε hε T v t, W1p.gradient (φ t)⟫_ℝ := by
  simp_rw [timeMollify_gradient_eq (p := 2) hε hφ]
  have hgrad : IntegrableOn (fun τ ↦ W1p.gradient (φ τ)) (Ioo 0 T) := by
    simpa only [W1p.gradientL_apply, IntegrableOn] using
      (W1p.gradientL (mu := μ) (Omega := Ω) (p := 2)).integrable_comp hφ
  exact integral_inner_timeMollify_eq hε hv hgrad

end DerivativesAndAdjointness

/-! ### Pointwise `[0, 1]` preservation and uniform-in-space temporal Lipschitz regularity -/

section Bounds

private lemma integrable_kernel_mul_setIntegral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ε T : ℝ} (hε : 0 < ε) {u : ℝ → Lp ℝ 2 ν} (hu : IntegrableOn u (Ioo 0 T))
    {S : Set α} (hS : MeasurableSet S) (hνS : ν S ≠ ⊤) (t : ℝ) :
    Integrable (fun τ ↦ timeMollifyKernel ε hε (t - τ) * ∫ x in S, (u τ) x ∂ν)
      (volume.restrict (Ioo 0 T)) := by
  let χ : Lp ℝ 2 ν := indicatorConstLp 2 hS hνS (1 : ℝ)
  have heq : (fun τ ↦ timeMollifyKernel ε hε (t - τ) * ∫ x in S, (u τ) x ∂ν) =
      fun τ ↦ (innerSL ℝ χ) (timeMollifyKernel ε hε (t - τ) • u τ) := by
    ext τ
    rw [innerSL_apply_apply, inner_smul_right, L2.inner_indicatorConstLp_one hS hνS]
  rw [heq]
  exact (innerSL ℝ χ).integrable_comp (integrable_timeMollifyKernel_smul hε hu t)

private lemma integral_set_timeMollify_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ε T : ℝ} (hε : 0 < ε) {u : ℝ → Lp ℝ 2 ν} (hu : IntegrableOn u (Ioo 0 T))
    {S : Set α} (hS : MeasurableSet S) (hνS : ν S < ⊤) (t : ℝ) :
    ∫ x in S, (timeMollify ε hε T u t) x ∂ν =
      ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) * ∫ x in S, (u τ) x ∂ν := by
  let χ : Lp ℝ 2 ν := indicatorConstLp 2 hS hνS.ne (1 : ℝ)
  rw [← L2.inner_indicatorConstLp_one hS hνS.ne (timeMollify ε hε T u t),
    ← timeMollify_inner_left χ hε hu t, timeMollify_def]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only [χ]
  rw [L2.inner_indicatorConstLp_one hS hνS.ne (u τ), smul_eq_mul]

private lemma setIntegral_ae_mem_Icc_bounds {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hνS : ν S ≠ ⊤) {f : Lp ℝ 2 ν}
    (hf : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ ∫ x in S, f x ∂ν ∧ ∫ x in S, f x ∂ν ≤ ν.real S := by
  have hint : IntegrableOn f S ν :=
    integrableOn_Lp_of_measure_ne_top f fact_one_le_two_ennreal.elim hνS
  refine ⟨setIntegral_nonneg_ae hS ?_, ?_⟩
  · filter_upwards [hf] with x hx _
    exact hx.1
  · calc ∫ x in S, f x ∂ν ≤ ∫ _ in S, (1 : ℝ) ∂ν := by
          refine setIntegral_mono_ae_restrict hint (integrableOn_const hνS) ?_
          filter_upwards [ae_restrict_of_ae hf] with x hx
          exact hx.2
      _ = ν.real S := by rw [setIntegral_const, smul_eq_mul, mul_one]

private lemma ae_le_const_of_setIntegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {f : α → ℝ} (hf : ∀ S, MeasurableSet S → ν S < ⊤ → IntegrableOn f S ν)
    {C : ℝ} (hC : ∀ S, MeasurableSet S → ν S < ⊤ → ∫ x in S, f x ∂ν ≤ C * ν.real S) :
    ∀ᵐ x ∂ν, f x ≤ C := by
  have hupp : ∀ᵐ x ∂ν, (0 : ℝ) ≤ C - f x := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun S hS hνS ↦ (integrableOn_const hνS.ne).sub (hf S hS hνS)) fun S hS hνS ↦ ?_
    rw [integral_sub (integrableOn_const hνS.ne) (hf S hS hνS), setIntegral_const, smul_eq_mul,
      mul_comm (ν.real S) C, sub_nonneg]
    exact hC S hS hνS
  filter_upwards [hupp] with x hx
  exact sub_nonneg.1 hx

/-- Preservation of pointwise `[0, 1]` concentration bounds under symmetric time mollification. -/
theorem ae_mem_Icc_timeMollify {α : Type*} [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν]
    {ε T : ℝ} (hε : 0 < ε) {u : ℝ → Lp ℝ 2 ν} (hu : IntegrableOn u (Ioo 0 T))
    (hb : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂ν, 0 ≤ u τ x ∧ u τ x ≤ 1) (t : ℝ) :
    ∀ᵐ x ∂ν, 0 ≤ (timeMollify ε hε T u t) x ∧ (timeMollify ε hε T u t) x ≤ 1 := by
  let g := timeMollify ε hε T u t
  have h1 : ∀ S, MeasurableSet S → ν S < ⊤ →
      0 ≤ ∫ x in S, g x ∂ν ∧ ∫ x in S, g x ∂ν ≤ ν.real S := by
    intro S hS hνS
    rw [integral_set_timeMollify_eq hε hu hS hνS t]
    have hτ : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        0 ≤ ∫ x in S, (u τ) x ∂ν ∧ ∫ x in S, (u τ) x ∂ν ≤ ν.real S := by
      filter_upwards [hb] with τ hτx
      exact setIntegral_ae_mem_Icc_bounds hS hνS.ne hτx
    have hint_k : IntegrableOn (fun τ ↦ timeMollifyKernel ε hε (t - τ) * ν.real S) (Ioo 0 T) :=
      ((integrable_timeMollifyKernel hε).comp_sub_left t).integrableOn.mul_const _
    have hint_g := integrable_kernel_mul_setIntegral hε hu hS hνS.ne t
    constructor
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hτ] with τ hτS
      exact mul_nonneg (timeMollifyKernel_nonneg hε _) hτS.1
    · calc ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) * ∫ x in S, (u τ) x ∂ν
          ≤ ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) * ν.real S := by
              refine integral_mono_ae hint_g hint_k ?_
              filter_upwards [hτ] with τ hτS
              exact mul_le_mul_of_nonneg_left hτS.2 (timeMollifyKernel_nonneg hε _)
        _ = (∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ)) * ν.real S :=
              integral_mul_const _ _
        _ ≤ (∫ τ, timeMollifyKernel ε hε (t - τ)) * ν.real S := by
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              exact setIntegral_le_integral
                ((integrable_timeMollifyKernel hε).comp_sub_left t)
                (.of_forall fun _ ↦ timeMollifyKernel_nonneg hε _)
        _ = ν.real S := by
              rw [integral_sub_left_eq_self (timeMollifyKernel ε hε) volume t,
                integral_timeMollifyKernel hε, one_mul]
  have hint_g : ∀ S, MeasurableSet S → ν S < ⊤ → IntegrableOn (g : α → ℝ) S ν :=
    fun S _ hνS ↦ integrableOn_Lp_of_measure_ne_top g fact_one_le_two_ennreal.elim hνS.ne
  have hlow : ∀ᵐ x ∂ν, (0 : ℝ) ≤ g x :=
    ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite hint_g fun S hS hνS ↦ (h1 S hS hνS).1
  have hupp : ∀ᵐ x ∂ν, g x ≤ (1 : ℝ) :=
    ae_le_const_of_setIntegral_le hint_g fun S hS hνS ↦ by
      simpa only [one_mul] using (h1 S hS hνS).2
  filter_upwards [hlow, hupp] with x hx1 hx2
  exact ⟨hx1, hx2⟩

/-- Uniform-in-space temporal Lipschitz bound for symmetric time mollifications of `[0, 1]`-valued
fields: there exists `C ≥ 0` (depending only on `ε, T`) such that for all `t₁, t₂`,
`|(timeMollify ε hε T u t₂) x - (timeMollify ε hε T u t₁) x| ≤ C * |t₂ - t₁|` for `ν`-a.e. `x`. -/
theorem exists_lipschitz_ae_timeMollify {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {ε T : ℝ} (hε : 0 < ε) {u : ℝ → Lp ℝ 2 ν} (hu : IntegrableOn u (Ioo 0 T))
    (hb : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂ν, 0 ≤ u τ x ∧ u τ x ≤ 1) :
    ∃ C ≥ 0, ∀ t₁ t₂ : ℝ, ∀ᵐ x ∂ν,
      |(timeMollify ε hε T u t₂) x - (timeMollify ε hε T u t₁) x| ≤ C * |t₂ - t₁| := by
  have hcd1 : ContDiff ℝ 1 (timeMollifyKernel ε hε) := contDiff_timeMollifyKernel hε
  have hsupp : HasCompactSupport (deriv (timeMollifyKernel ε hε)) := by
    have hts : tsupport (deriv (timeMollifyKernel ε hε)) ⊆ tsupport (timeMollifyKernel ε hε) := by
      refine closure_minimal (fun s hs ↦ ?_) (isClosed_tsupport _)
      by_contra hns
      exact hs (by simp [(notMem_tsupport_iff_eventuallyEq.1 hns).deriv_eq])
    exact HasCompactSupport.of_support_subset_isCompact
      (hasCompactSupport_timeMollifyKernel hε).isCompact ((subset_tsupport _).trans hts)
  obtain ⟨L, hL⟩ := (hcd1.continuous_deriv le_rfl).norm.bddAbove_range_of_hasCompactSupport
    hsupp.norm
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL ⟨0, rfl⟩)
  refine ⟨volume.real (Ioo 0 T) * L, mul_nonneg ENNReal.toReal_nonneg hL0, fun t₁ t₂ ↦ ?_⟩
  let g₁ := timeMollify ε hε T u t₁
  let g₂ := timeMollify ε hε T u t₂
  let M : ℝ := volume.real (Ioo 0 T) * L * |t₂ - t₁|
  have hdiff_k : ∀ s₁ s₂ : ℝ,
      |timeMollifyKernel ε hε s₂ - timeMollifyKernel ε hε s₁| ≤ L * |s₂ - s₁| := fun s₁ s₂ ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt)
      (fun s _ ↦ hL ⟨s, rfl⟩) (mem_univ s₁) (mem_univ s₂)
  have hbound : ∀ S, MeasurableSet S → ν S < ⊤ →
      |∫ x in S, (g₂ x - g₁ x) ∂ν| ≤ M * ν.real S := by
    intro S hS hνS
    have hint1 := integrable_kernel_mul_setIntegral hε hu hS hνS.ne t₁
    have hint2 := integrable_kernel_mul_setIntegral hε hu hS hνS.ne t₂
    have heq : ∫ x in S, (g₂ x - g₁ x) ∂ν =
        ∫ τ in Ioo 0 T, (timeMollifyKernel ε hε (t₂ - τ) - timeMollifyKernel ε hε (t₁ - τ)) *
          ∫ x in S, (u τ) x ∂ν := by
      rw [integral_sub
          (integrableOn_Lp_of_measure_ne_top g₂ fact_one_le_two_ennreal.elim hνS.ne)
          (integrableOn_Lp_of_measure_ne_top g₁ fact_one_le_two_ennreal.elim hνS.ne),
        integral_set_timeMollify_eq hε hu hS hνS t₂,
        integral_set_timeMollify_eq hε hu hS hνS t₁, ← integral_sub hint2 hint1]
      refine integral_congr_ae (.of_forall fun τ ↦ ?_)
      ring
    have hτ : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        ‖(timeMollifyKernel ε hε (t₂ - τ) - timeMollifyKernel ε hε (t₁ - τ)) *
          ∫ x in S, (u τ) x ∂ν‖ ≤ L * |t₂ - t₁| * ν.real S := by
      filter_upwards [hb] with τ hτx
      obtain ⟨hnonneg, hle⟩ := setIntegral_ae_mem_Icc_bounds hS hνS.ne hτx
      have habs : |∫ x in S, (u τ) x ∂ν| ≤ ν.real S := by rwa [abs_of_nonneg hnonneg]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ habs (abs_nonneg _) (mul_nonneg hL0 (abs_nonneg _))
      simpa only [sub_sub_sub_cancel_right] using hdiff_k (t₁ - τ) (t₂ - τ)
    rw [heq, ← Real.norm_eq_abs]
    calc ‖∫ τ in Ioo 0 T, (timeMollifyKernel ε hε (t₂ - τ) - timeMollifyKernel ε hε (t₁ - τ)) *
            ∫ x in S, (u τ) x ∂ν‖
        ≤ ∫ _ in Ioo 0 T, (L * |t₂ - t₁| * ν.real S) := by
            have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
              isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
            exact norm_integral_le_of_norm_le (integrableOn_const measure_Ioo_lt_top.ne) hτ
      _ = M * ν.real S := by
            rw [setIntegral_const, smul_eq_mul]
            dsimp only [M]
            ring
  have hint_diff : ∀ S, MeasurableSet S → ν S < ⊤ →
      IntegrableOn (fun x ↦ g₂ x - g₁ x) S ν := fun S _ hνS ↦
    (integrableOn_Lp_of_measure_ne_top g₂ fact_one_le_two_ennreal.elim hνS.ne).sub
      (integrableOn_Lp_of_measure_ne_top g₁ fact_one_le_two_ennreal.elim hνS.ne)
  have hupp : ∀ᵐ x ∂ν, g₂ x - g₁ x ≤ M :=
    ae_le_const_of_setIntegral_le hint_diff fun S hS hνS ↦ (abs_le.1 (hbound S hS hνS)).2
  have hlow : ∀ᵐ x ∂ν, -(g₂ x - g₁ x) ≤ M :=
    ae_le_const_of_setIntegral_le (fun S hS hνS ↦ (hint_diff S hS hνS).neg) fun S hS hνS ↦ by
      simp only [Pi.neg_apply, integral_neg]
      linarith [(abs_le.1 (hbound S hS hνS)).1]
  filter_upwards [hupp, hlow] with x hx1 hx2
  exact abs_le.2 ⟨by linarith, hx1⟩

end Bounds

end Papers.arxiv_2407_10134
