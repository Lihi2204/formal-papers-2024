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

public import PaperLib.Analysis.Calculus.GevreyBump.FourierCutoff
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Core Signal, Charge, Uncertainty, Potential, and Bandwidth-Ansatz Definitions

This module formalizes the core analytic definitions and foundational properties for the
model-agnostic analysis of the leaky integrate-and-fire (LIF) time-encoding machine:

1. **Signals, `L^∞` norms, Fourier transform, and approximate bandwidth**: `linftyNorm`,
   `linftyNormOn`, `IsBoundedMeasurable`, `HasFourierTransformL1` (via `TauCeti`'s
   tempered-distribution Fourier inversion on `L^∞(ℝ, ℂ)`), and `HasApproxBandwidth`.
2. **Leaky accumulated charge**: `leakyIntegral`, continuity, additivity, safe bounds, and
   dilation invariance `leakyIntegral_rescale`.
3. **Uncertainties, inference window, potential, and bandwidth-based Ansatz**: `pastCharge`,
   `futureCharge`, safe bounds `‖f‖_∞ / (α₀ - Δ_α)`, `posLog`, `logUncertainty`,
   `spikeUncertainty`, `earlyCutoff`, `inferenceWindow`, `potential` (`u_{τ,α}`),
   `scaledCutoff` (`ψ_Ω`), `bandAnsatzKernel`, and `bandAnsatz` (`f_Ω`), together with
   `bandAnsatz_eq_convolution_potential` and `bandAnsatz_rescale`.

## Main declarations

- `Papers.«arxiv-2412.12994».linftyNorm`, `Papers.«arxiv-2412.12994».linftyNormOn`,
  `Papers.«arxiv-2412.12994».IsBoundedMeasurable`,
  `Papers.«arxiv-2412.12994».HasFourierTransformL1`,
  `Papers.«arxiv-2412.12994».HasApproxBandwidth`
- `Papers.«arxiv-2412.12994».leakyIntegral`, `Papers.«arxiv-2412.12994».pastCharge`,
  `Papers.«arxiv-2412.12994».futureCharge`, `Papers.«arxiv-2412.12994».logUncertainty`,
  `Papers.«arxiv-2412.12994».spikeUncertainty`, `Papers.«arxiv-2412.12994».inferenceWindow`
- `Papers.«arxiv-2412.12994».potential`, `Papers.«arxiv-2412.12994».scaledCutoff`,
  `Papers.«arxiv-2412.12994».bandAnsatzKernel`, `Papers.«arxiv-2412.12994».bandAnsatz`,
  `Papers.«arxiv-2412.12994».bandAnsatz_eq_convolution_potential`,
  `Papers.«arxiv-2412.12994».bandAnsatz_rescale`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Convolution FourierTransform SchwartzMap ComplexOrder ENNReal

namespace Papers.arxiv_2412_12994

open Gevrey

/-! ### Section 1: `L^∞` Norms, Signals, Fourier Transform, and Approximate Bandwidth -/

/-- Global essential supremum norm `‖f‖_{L^∞(ℝ)}`. -/
noncomputable def linftyNorm (f : ℝ → ℂ) : ℝ :=
  (eLpNorm f ∞ volume).toReal

theorem linftyNorm_def (f : ℝ → ℂ) :
    linftyNorm f = (eLpNorm f ∞ volume).toReal := rfl

theorem linftyNorm_nonneg (f : ℝ → ℂ) : 0 ≤ linftyNorm f :=
  ENNReal.toReal_nonneg

/-- Essential supremum norm `‖f‖_{L^∞(s)}` on a subset `s ⊆ ℝ`. -/
noncomputable def linftyNormOn (s : Set ℝ) (f : ℝ → ℂ) : ℝ :=
  (eLpNorm f ∞ (volume.restrict s)).toReal

theorem linftyNormOn_def (s : Set ℝ) (f : ℝ → ℂ) :
    linftyNormOn s f = (eLpNorm f ∞ (volume.restrict s)).toReal := rfl

theorem linftyNormOn_nonneg (s : Set ℝ) (f : ℝ → ℂ) : 0 ≤ linftyNormOn s f :=
  ENNReal.toReal_nonneg

theorem linftyNormOn_empty (f : ℝ → ℂ) : linftyNormOn ∅ f = 0 := by
  simp [linftyNormOn]

theorem linftyNormOn_of_lt {a b : ℝ} (hab : b < a) (f : ℝ → ℂ) :
    linftyNormOn (Set.Icc a b) f = 0 := by
  rw [Set.Icc_eq_empty (not_le.mpr hab), linftyNormOn_empty]

theorem linftyNormOn_le_of_ae_bound {s : Set ℝ} {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f (volume.restrict s))
    (hbound : ∀ᵐ t ∂(volume.restrict s), ‖f t‖ ≤ M) :
    linftyNormOn s f ≤ M := by
  rw [linftyNormOn_def]
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound hbound

theorem linftyNorm_le_of_ae_bound {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f volume) (hbound : ∀ᵐ t ∂volume, ‖f t‖ ≤ M) :
    linftyNorm f ≤ M := by
  rw [linftyNorm_def]
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound hbound

theorem ae_norm_le_linftyNorm {f : ℝ → ℂ} (hf : MemLp f ∞ volume) :
    ∀ᵐ t ∂volume, ‖f t‖ ≤ linftyNorm f := by
  have hle : eLpNormEssSup f volume ≤ ENNReal.ofReal (linftyNorm f) := by
    rw [linftyNorm_def, ENNReal.ofReal_toReal (eLpNorm_exponent_top hf.aestronglyMeasurable ▸
      hf.eLpNorm_lt_top.ne), eLpNorm_exponent_top hf.aestronglyMeasurable]
  have hae := ae_le_eLpNormEssSup (f := f) (μ := volume)
  filter_upwards [hae] with t ht
  have h1 : ‖f t‖ₑ ≤ ENNReal.ofReal (linftyNorm f) := ht.trans hle
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (linftyNorm_nonneg f)] at h1

theorem memLp_top_integrableOn_of_finite_measure {s : Set ℝ} (hs : volume s < ∞)
    {f : ℝ → ℂ} (hf : MemLp f ∞ volume) :
    IntegrableOn f s volume := by
  refine (integrableOn_const (C := linftyNorm f) (hs := hs.ne)).mono'
    hf.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_of_ae (ae_norm_le_linftyNorm hf)] with x hx
  simpa [Real.norm_of_nonneg (linftyNorm_nonneg f)] using hx

theorem memLp_top_intervalIntegrable {f : ℝ → ℂ} (hf : MemLp f ∞ volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  ⟨memLp_top_integrableOn_of_finite_measure measure_Ioc_lt_top hf,
    memLp_top_integrableOn_of_finite_measure measure_Ioc_lt_top hf⟩

theorem memLp_top_intervalIntegrable_norm {f : ℝ → ℂ} (hf : MemLp f ∞ volume) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ ‖f x‖) volume a b :=
  (memLp_top_intervalIntegrable hf a b).norm

theorem memLp_top_integrableOn_Ioc_norm {f : ℝ → ℂ} (hf : MemLp f ∞ volume) (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Set.Ioc a b) volume :=
  (memLp_top_integrableOn_of_finite_measure measure_Ioc_lt_top hf).norm

theorem memLp_top_integrableOn_Icc_norm {f : ℝ → ℂ} (hf : MemLp f ∞ volume) (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Set.Icc a b) volume :=
  (memLp_top_integrableOn_of_finite_measure measure_Icc_lt_top hf).norm

theorem linftyNormOn_le_linftyNorm (s : Set ℝ) {f : ℝ → ℂ} (hf : MemLp f ∞ volume) :
    linftyNormOn s f ≤ linftyNorm f :=
  linftyNormOn_le_of_ae_bound (linftyNorm_nonneg f) hf.aestronglyMeasurable.restrict
    (ae_restrict_of_ae (ae_norm_le_linftyNorm hf))

theorem linftyNormOn_mono_set {s t : Set ℝ} (hst : s ⊆ t) {f : ℝ → ℂ}
    (hf : MemLp f ∞ (volume.restrict t)) :
    linftyNormOn s f ≤ linftyNormOn t f := by
  rw [linftyNormOn_def, linftyNormOn_def]
  have hle : eLpNorm f ∞ (volume.restrict s) ≤ eLpNorm f ∞ (volume.restrict t) :=
    eLpNorm_mono_measure f (Measure.restrict_mono hst le_rfl)
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hle

theorem linftyNormOn_add_le {s : Set ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f ∞ (volume.restrict s)) (hg : MemLp g ∞ (volume.restrict s)) :
    linftyNormOn s (fun x ↦ f x + g x) ≤ linftyNormOn s f + linftyNormOn s g := by
  rw [linftyNormOn_def, linftyNormOn_def, linftyNormOn_def,
    ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le (f := f) (g := g) le_top)

theorem linftyNormOn_sub_le {s : Set ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f ∞ (volume.restrict s)) (hg : MemLp g ∞ (volume.restrict s)) :
    linftyNormOn s (fun x ↦ f x - g x) ≤ linftyNormOn s f + linftyNormOn s g := by
  rw [linftyNormOn_def, linftyNormOn_def, linftyNormOn_def,
    ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  have hfg : (fun x ↦ f x - g x) = f + -g := by ext x; simp [sub_eq_add_neg]
  rw [hfg]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    ?_
  simpa only [eLpNorm_neg] using eLpNorm_add_le (f := f) (g := -g) le_top

theorem linftyNormOn_smul_real (s : Set ℝ) (c : ℝ) (f : ℝ → ℂ) :
    linftyNormOn s (fun x ↦ (c : ℂ) * f x) = |c| * linftyNormOn s f := by
  rw [linftyNormOn_def, linftyNormOn_def]
  have hfun : (fun x ↦ (c : ℂ) * f x) = (c : ℂ) • f := rfl
  rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, Complex.nnNorm_real,
    ENNReal.coe_toReal]
  simp

theorem linftyNormOn_Icc_comp_mul {Ω T₁ T₂ : ℝ} (hΩ : 0 < Ω) (g : ℝ → ℂ) :
    linftyNormOn (Set.Icc T₁ T₂) (fun x ↦ g (Ω * x)) =
      linftyNormOn (Set.Icc (Ω * T₁) (Ω * T₂)) g := by
  rw [linftyNormOn_def, linftyNormOn_def]
  congr 1
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ Ω * x
      invFun := fun y ↦ Ω⁻¹ * y
      left_inv := fun x ↦ by field_simp
      right_inv := fun y ↦ by field_simp
      map_add' := fun x y ↦ mul_add Ω x y
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hpre : e ⁻¹' Set.Icc (Ω * T₁) (Ω * T₂) = Set.Icc T₁ T₂ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, e, ContinuousLinearEquiv.coe_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_left h1 hΩ, le_of_mul_le_mul_left h2 hΩ⟩,
      fun ⟨h1, h2⟩ ↦ ⟨mul_le_mul_of_nonneg_left h1 hΩ.le, mul_le_mul_of_nonneg_left h2 hΩ.le⟩⟩
  have h := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage (volume : Measure ℝ) g e ∞
    (s := Set.Icc (Ω * T₁) (Ω * T₂))
  rw [hpre] at h
  change eLpNorm (g ∘ ⇑e) ∞ (volume.restrict (Set.Icc T₁ T₂)) =
    eLpNorm g ∞ (volume.restrict (Set.Icc (Ω * T₁) (Ω * T₂)))
  rw [h]
  simp

/-- A bounded measurable signal `f : ℝ → ℂ`. -/
def IsBoundedMeasurable (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M

theorem isBoundedMeasurable_def (f : ℝ → ℂ) :
    IsBoundedMeasurable f = (Measurable f ∧ ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M) := rfl

@[simp, grind =]
theorem isBoundedMeasurable_iff {f : ℝ → ℂ} :
    IsBoundedMeasurable f ↔ Measurable f ∧ ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := Iff.rfl

theorem IsBoundedMeasurable.memLp_top {f : ℝ → ℂ} (hf : IsBoundedMeasurable f) :
    MemLp f ∞ volume := by
  obtain ⟨hm, M, hM⟩ := hf
  exact memLp_top_of_bound hm.aestronglyMeasurable M (ae_of_all _ hM)

/-- Tempered-distribution integrable Fourier transform relation `𝓕 f = fHat` for `f ∈ L^∞(ℝ, ℂ)`
and `fHat ∈ L¹(ℝ, ℂ)`. -/
def HasFourierTransformL1 (f fHat : ℝ → ℂ) : Prop :=
  MemLp f ∞ volume ∧ Integrable fHat ∧
    ∀ (hf : MemLp f ∞ volume) (hfHat : Integrable fHat),
      𝓕 ((hf.toLp f : Lp ℂ ∞ volume) : 𝓢'(ℝ, ℂ)) =
        (((memLp_one_iff_integrable.mpr hfHat).toLp fHat : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ))

theorem hasFourierTransformL1_def (f fHat : ℝ → ℂ) :
    HasFourierTransformL1 f fHat =
      (MemLp f ∞ volume ∧ Integrable fHat ∧
        ∀ (hf : MemLp f ∞ volume) (hfHat : Integrable fHat),
          𝓕 ((hf.toLp f : Lp ℂ ∞ volume) : 𝓢'(ℝ, ℂ)) =
            (((memLp_one_iff_integrable.mpr hfHat).toLp fHat : Lp ℂ 1 volume) :
              𝓢'(ℝ, ℂ))) := rfl

@[simp, grind =]
theorem hasFourierTransformL1_iff {f fHat : ℝ → ℂ} :
    HasFourierTransformL1 f fHat ↔
      MemLp f ∞ volume ∧ Integrable fHat ∧
        ∀ (hf : MemLp f ∞ volume) (hfHat : Integrable fHat),
          𝓕 ((hf.toLp f : Lp ℂ ∞ volume) : 𝓢'(ℝ, ℂ)) =
            (((memLp_one_iff_integrable.mpr hfHat).toLp fHat : Lp ℂ 1 volume) :
              𝓢'(ℝ, ℂ)) := Iff.rfl

theorem HasFourierTransformL1.memLp_top {f fHat : ℝ → ℂ} (h : HasFourierTransformL1 f fHat) :
    MemLp f ∞ volume := h.1

theorem HasFourierTransformL1.integrable_fourier {f fHat : ℝ → ℂ}
    (h : HasFourierTransformL1 f fHat) : Integrable fHat := h.2.1

/-- Fourier inversion almost everywhere for any `L^∞` signal whose tempered Fourier transform
`fHat` belongs to `L¹(ℝ)`: `f =ᵐ[volume] 𝓕⁻ fHat`. -/
theorem HasFourierTransformL1.ae_eq_fourierInv {f fHat : ℝ → ℂ}
    (h : HasFourierTransformL1 f fHat) :
    f =ᵐ[volume] 𝓕⁻ fHat := by
  have hf := h.1
  have hfHat := h.2.1
  have hS := h.2.2 hf hfHat
  have hae := MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq hS
  have hfHat_lp := memLp_one_iff_integrable.mpr hfHat
  have hv : 𝓕⁻ ((hfHat_lp.toLp fHat : Lp ℂ 1 volume) : ℝ → ℂ) = 𝓕⁻ fHat := by
    ext x
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    refine integral_congr_ae ?_
    filter_upwards [hfHat_lp.coeFn_toLp] with ξ hξ
    rw [hξ]
  filter_upwards [hf.coeFn_toLp, hae] with x hx1 hx2
  rw [← hx1, hx2, hv]

theorem HasFourierTransformL1.of_ae_eq_fourierInv {f fHat : ℝ → ℂ}
    (hfHat : Integrable fHat) (hmeas : AEStronglyMeasurable f volume)
    (hae : f =ᵐ[volume] 𝓕⁻ fHat) : HasFourierTransformL1 f fHat := by
  have hbd : ∀ᵐ x ∂volume, ‖f x‖ ≤ ∫ ξ : ℝ, ‖fHat ξ‖ := by
    filter_upwards [hae] with x hx
    rw [hx, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm fHat (-x)
  have hf : MemLp f ∞ volume := memLp_top_of_bound hmeas _ hbd
  refine ⟨hf, hfHat, fun hf' hfHat' ↦ ?_⟩
  have hfHat_lp := memLp_one_iff_integrable.mpr hfHat'
  have hS : (hf'.toLp f : 𝓢'(ℝ, ℂ)) =
      𝓕⁻ ((hfHat_lp.toLp fHat : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ)) := by
    ext φ
    rw [MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply
      (hfHat_lp.toLp fHat) hfHat' hfHat_lp.coeFn_toLp φ,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hae] with x hx1 hx2
    rw [hx1, hx2]
  rw [hS, FourierTransform.fourier_fourierInv_eq]

theorem HasFourierTransformL1.of_integrable {f : ℝ → ℂ}
    (hf_top : MemLp f ∞ volume) (hf1 : Integrable f) (hfHat : Integrable (𝓕 f)) :
    HasFourierTransformL1 f (𝓕 f) := by
  refine ⟨hf_top, hfHat, fun hf' hfHat' ↦ ?_⟩
  have hf1_lp := memLp_one_iff_integrable.mpr hf1
  have hfHat_lp := memLp_one_iff_integrable.mpr hfHat'
  ext φ
  have hS : (hf'.toLp f : 𝓢'(ℝ, ℂ)) = ((hf1_lp.toLp f : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ)) := by
    ext ψ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hf1_lp.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [TemperedDistribution.fourier_apply, hS, ← TemperedDistribution.fourier_apply,
    MeasureTheory.Lp.fourier_toTemperedDistribution_apply (hf1_lp.toLp f) hf1 hf1_lp.coeFn_toLp φ,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hfHat_lp.coeFn_toLp] with ξ hξ
  rw [hξ]

theorem HasFourierTransformL1.of_memLp_two {f fHat : ℝ → ℂ}
    (hf_top : MemLp f ∞ volume) (hf2 : MemLp f 2 volume) (hfHat : Integrable fHat)
    (hF : (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] fHat) :
    HasFourierTransformL1 f fHat := by
  refine ⟨hf_top, hfHat, fun hf' hfHat' ↦ ?_⟩
  have hfHat_lp := memLp_one_iff_integrable.mpr hfHat'
  have hu : (hf'.toLp f : 𝓢'(ℝ, ℂ)) = ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) := by
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hf2.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hv : ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) =
      ((hfHat_lp.toLp fHat : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ)) := by
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hF, hfHat_lp.coeFn_toLp] with ξ h1 h2
    rw [h1, h2]
  rw [hu, MeasureTheory.Lp.fourier_toTemperedDistribution_eq, hv]

theorem HasFourierTransformL1.rescale {f fHat : ℝ → ℂ} {Ω : ℝ} (hΩ : 0 < Ω)
    (h : HasFourierTransformL1 f fHat) :
    HasFourierTransformL1 (fun x ↦ (Ω : ℂ)⁻¹ * f (x / Ω)) (fun ξ ↦ fHat (Ω * ξ)) := by
  have hfHat : Integrable fHat := h.2.1
  have hcomp_int : Integrable (fun ξ ↦ fHat (Ω * ξ)) :=
    hfHat.comp_mul_left' hΩ.ne'
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ Ω⁻¹ • x) volume volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hΩ.ne')
  have hqmp' : QuasiMeasurePreserving (fun x : ℝ ↦ x / Ω) volume volume := by
    simpa only [smul_eq_mul, inv_mul_eq_div] using hqmp
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Ω : ℂ)⁻¹ * f (x / Ω)) volume :=
    aestronglyMeasurable_const.mul (h.1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp')
  have hf_ae : (fun x : ℝ ↦ (Ω : ℂ)⁻¹ * f (x / Ω)) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ fHat (Ω * ξ)) := by
    have hae_comp := hqmp'.ae h.ae_eq_fourierInv
    filter_upwards [hae_comp] with x hx
    have hcov := TauCeti.fourierInv_comp_smul fHat Ω x
    rw [Module.finrank_self, pow_one, abs_of_pos hΩ, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_inv] at hcov
    have hcov' : 𝓕⁻ (fun ξ ↦ fHat (Ω * ξ)) x = (Ω : ℂ)⁻¹ * 𝓕⁻ fHat (x / Ω) := by
      simpa only [smul_eq_mul, inv_mul_eq_div] using hcov
    rw [hcov', hx]
  exact HasFourierTransformL1.of_ae_eq_fourierInv hcomp_int hmeas hf_ae

/-- Approximate bandwidth predicate: `fHat ∈ L¹(ℝ)` and `∫_{|ξ| > Ω} ‖fHat(ξ)‖ dξ ≤ Δ_Ω`. -/
def HasApproxBandwidth (fHat : ℝ → ℂ) (Ω Δ : ℝ) : Prop :=
  Integrable fHat ∧ (∫ ξ in {ξ : ℝ | Ω < |ξ|}, ‖fHat ξ‖) ≤ Δ

theorem hasApproxBandwidth_def (fHat : ℝ → ℂ) (Ω Δ : ℝ) :
    HasApproxBandwidth fHat Ω Δ =
      (Integrable fHat ∧ (∫ ξ in {ξ : ℝ | Ω < |ξ|}, ‖fHat ξ‖) ≤ Δ) := rfl

@[simp, grind =]
theorem hasApproxBandwidth_iff {fHat : ℝ → ℂ} {Ω Δ : ℝ} :
    HasApproxBandwidth fHat Ω Δ ↔
      Integrable fHat ∧ (∫ ξ in {ξ : ℝ | Ω < |ξ|}, ‖fHat ξ‖) ≤ Δ := Iff.rfl

theorem HasApproxBandwidth.mono_bandwidth {fHat : ℝ → ℂ} {Ω Ω' Δ : ℝ} (hΩ : Ω ≤ Ω')
    (h : HasApproxBandwidth fHat Ω Δ) : HasApproxBandwidth fHat Ω' Δ := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  refine setIntegral_mono_set h.1.norm.integrableOn ?_ ?_
  · exact ae_of_all _ fun _ ↦ norm_nonneg _
  · exact Eventually.of_forall fun ξ hξ ↦ lt_of_le_of_lt hΩ hξ

theorem HasApproxBandwidth.mono_tolerance {fHat : ℝ → ℂ} {Ω Δ Δ' : ℝ} (hΔ : Δ ≤ Δ')
    (h : HasApproxBandwidth fHat Ω Δ) : HasApproxBandwidth fHat Ω Δ' :=
  ⟨h.1, h.2.trans hΔ⟩

theorem HasApproxBandwidth.rescale {fHat : ℝ → ℂ} {Ω Δ : ℝ} (hΩ : 0 < Ω)
    (h : HasApproxBandwidth fHat Ω Δ) :
    HasApproxBandwidth (fun ξ ↦ fHat (Ω * ξ)) 1 (Δ / Ω) := by
  refine ⟨h.1.comp_mul_left' hΩ.ne', ?_⟩
  have hpre : (fun ξ : ℝ ↦ Ω * ξ) ⁻¹' {u : ℝ | Ω < |u|} = {ξ : ℝ | 1 < |ξ|} := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hΩ]
    exact lt_mul_iff_one_lt_right hΩ
  have hcov :
      (∫ ξ in {ξ : ℝ | 1 < |ξ|}, ‖fHat (Ω * ξ)‖) =
        Ω⁻¹ * ∫ u in {u : ℝ | Ω < |u|}, ‖fHat u‖ := by
    have hsmul := Measure.integral_comp_mul_left (fun u ↦
      ({u : ℝ | Ω < |u|}).indicator (fun y ↦ ‖fHat y‖) u) Ω
    rw [abs_inv, abs_of_pos hΩ, smul_eq_mul] at hsmul
    have hm1 : MeasurableSet {u : ℝ | Ω < |u|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hm2 : MeasurableSet {ξ : ℝ | (1 : ℝ) < |ξ|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [← integral_indicator hm2, ← integral_indicator hm1]
    have hcomp :
        (fun ξ ↦ ({u : ℝ | Ω < |u|}).indicator (fun y ↦ ‖fHat y‖) (Ω * ξ)) =
          {ξ : ℝ | (1 : ℝ) < |ξ|}.indicator (fun ξ ↦ ‖fHat (Ω * ξ)‖) := by
      ext ξ
      have hiff : Ω * ξ ∈ {u : ℝ | Ω < |u|} ↔ ξ ∈ {ξ : ℝ | (1 : ℝ) < |ξ|} := by
        rw [← hpre]; rfl
      by_cases hmem : Ω * ξ ∈ {u : ℝ | Ω < |u|}
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]
    rw [← hcomp]
    exact hsmul
  rw [hcov, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h.2 hΩ.le

/-! ### Section 2: The Leaky Accumulated Charge -/

/-- The leaky accumulated charge on `[a, b]` with leakage intensity `α`:
`∫_{a}^{b} f(x) exp(α (x - b)) dx`. -/
noncomputable def leakyIntegral (f : ℝ → ℂ) (α a b : ℝ) : ℂ :=
  ∫ x in a..b, f x * Complex.exp ((α : ℂ) * ((x : ℂ) - b))

theorem leakyIntegral_def (f : ℝ → ℂ) (α a b : ℝ) :
    leakyIntegral f α a b =
      ∫ x in a..b, f x * Complex.exp ((α : ℂ) * ((x : ℂ) - b)) := rfl

@[simp]
theorem leakyIntegral_self (f : ℝ → ℂ) (α a : ℝ) : leakyIntegral f α a a = 0 :=
  intervalIntegral.integral_same

theorem intervalIntegrable_leaky_integrand {f : ℝ → ℂ} (hf : MemLp f ∞ volume) (α b : ℝ)
    (a c : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ f x * Complex.exp ((α : ℂ) * ((x : ℂ) - b))) volume a c :=
  (memLp_top_intervalIntegrable hf a c).mul_continuousOn (by fun_prop)

theorem leakyIntegral_eq_mul_primitive {f : ℝ → ℂ} (α a b : ℝ) :
    leakyIntegral f α a b =
      Complex.exp (-((α : ℂ) * b)) * ∫ x in a..b, f x * Complex.exp ((α : ℂ) * x) := by
  rw [leakyIntegral_def, ← intervalIntegral.integral_const_mul]
  congr 1 with x
  rw [show Complex.exp (-((α : ℂ) * b)) * (f x * Complex.exp ((α : ℂ) * x)) =
      f x * (Complex.exp ((α : ℂ) * x) * Complex.exp (-((α : ℂ) * b))) by ring,
    ← Complex.exp_add]
  congr 2
  ring

theorem continuous_leakyIntegral {f : ℝ → ℂ} (hf : MemLp f ∞ volume) (α a : ℝ) :
    Continuous (fun b : ℝ ↦ leakyIntegral f α a b) := by
  have hfun : (fun b : ℝ ↦ leakyIntegral f α a b) =
      fun b : ℝ ↦ Complex.exp (-((α : ℂ) * b)) *
        ∫ x in a..b, f x * Complex.exp ((α : ℂ) * x) :=
    funext (leakyIntegral_eq_mul_primitive α a)
  rw [hfun]
  have hint : ∀ b₁ b₂ : ℝ, IntervalIntegrable
      (fun x : ℝ ↦ f x * Complex.exp ((α : ℂ) * x)) volume b₁ b₂ := fun b₁ b₂ ↦
    (memLp_top_intervalIntegrable hf b₁ b₂).mul_continuousOn (by fun_prop)
  have hexp : Continuous (fun b : ℝ ↦ Complex.exp (-((α : ℂ) * b))) := by fun_prop
  exact hexp.mul (intervalIntegral.continuous_primitive hint a)

theorem leakyIntegral_add {f : ℝ → ℂ} (hf : MemLp f ∞ volume) (α a b c : ℝ) :
    Complex.exp ((α : ℂ) * ((b : ℂ) - c)) * leakyIntegral f α a b + leakyIntegral f α b c =
      leakyIntegral f α a c := by
  rw [leakyIntegral_def, leakyIntegral_def, leakyIntegral_def,
    ← intervalIntegral.integral_const_mul]
  have heq :
      (fun x : ℝ ↦ Complex.exp ((α : ℂ) * ((b : ℂ) - c)) *
          (f x * Complex.exp ((α : ℂ) * ((x : ℂ) - b)))) =
        fun x : ℝ ↦ f x * Complex.exp ((α : ℂ) * ((x : ℂ) - c)) := by
    ext x
    rw [show Complex.exp ((α : ℂ) * ((b : ℂ) - c)) *
        (f x * Complex.exp ((α : ℂ) * ((x : ℂ) - b))) =
        f x * (Complex.exp ((α : ℂ) * ((x : ℂ) - b)) *
          Complex.exp ((α : ℂ) * ((b : ℂ) - c))) by ring, ← Complex.exp_add]
    congr 2
    ring
  rw [heq]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_leaky_integrand hf α c a b)
    (intervalIntegrable_leaky_integrand hf α c b c)

theorem norm_leakyIntegral_le_integral_norm {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α a b : ℝ} (hα : 0 ≤ α) (hab : a ≤ b) :
    ‖leakyIntegral f α a b‖ ≤ ∫ x in Set.Icc a b, ‖f x‖ := by
  rw [leakyIntegral_def, intervalIntegral.integral_of_le hab]
  have hint2 : IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Set.Ioc a b) :=
    memLp_top_integrableOn_Ioc_norm hf a b
  have hle : ‖∫ x in Set.Ioc a b, f x * Complex.exp ((α : ℂ) * ((x : ℂ) - b))‖ ≤
      ∫ x in Set.Ioc a b, ‖f x‖ := by
    refine norm_integral_le_of_norm_le hint2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, Complex.norm_exp]
    have hre : ((α : ℂ) * ((x : ℂ) - b)).re = α * (x - b) := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp : Real.exp (α * (x - b)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hx.2))
    exact mul_le_of_le_one_right (norm_nonneg _) hexp
  simpa only [integral_Icc_eq_integral_Ioc] using hle

theorem norm_leakyIntegral_le_linftyNorm {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α a b : ℝ} (hα : 0 ≤ α) (hab : a ≤ b) :
    ‖leakyIntegral f α a b‖ ≤ linftyNorm f * (b - a) := by
  refine (norm_leakyIntegral_le_integral_norm hf hα hab).trans ?_
  rw [integral_Icc_eq_integral_Ioc]
  have hint2 : IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Set.Ioc a b) :=
    memLp_top_integrableOn_Ioc_norm hf a b
  have hconst : IntegrableOn (fun _ : ℝ ↦ linftyNorm f) (Set.Ioc a b) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hae : (fun x : ℝ ↦ ‖f x‖) ≤ᵐ[volume.restrict (Set.Ioc a b)] fun _ ↦ linftyNorm f :=
    ae_restrict_of_ae (ae_norm_le_linftyNorm hf)
  have hmono : ∫ x in Set.Ioc a b, ‖f x‖ ≤ ∫ _ in Set.Ioc a b, linftyNorm f :=
    integral_mono_ae hint2 hconst hae
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]

theorem leakyIntegral_rescale {f : ℝ → ℂ} {α Ω a b : ℝ} (hΩ : 0 < Ω) :
    leakyIntegral (fun x ↦ (Ω : ℂ)⁻¹ * f (x / Ω)) (α / Ω) (Ω * a) (Ω * b) =
      leakyIntegral f α a b := by
  rw [leakyIntegral_def, leakyIntegral_def]
  have h1 :
      (fun x : ℝ ↦ ((Ω : ℂ)⁻¹ * f (x / Ω)) *
          Complex.exp (((α / Ω : ℝ) : ℂ) * ((x : ℂ) - ((Ω * b : ℝ) : ℂ)))) =
        fun x : ℝ ↦ (Ω : ℂ)⁻¹ *
          (f (x / Ω) * Complex.exp ((α : ℂ) * ((x / Ω : ℝ) - b))) := by
    ext x
    rw [mul_assoc]
    congr 2
    push_cast
    field_simp
  rw [h1, intervalIntegral.integral_const_mul]
  have hcov := intervalIntegral.integral_comp_div
    (f := fun u : ℝ ↦ f u * Complex.exp ((α : ℂ) * ((u : ℂ) - b)))
    (a := Ω * a) (b := Ω * b) hΩ.ne'
  rw [mul_div_cancel_left₀ a hΩ.ne', mul_div_cancel_left₀ b hΩ.ne'] at hcov
  rw [hcov, Complex.real_smul]
  have hne : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ### Section 3: Uncertainties, Potential Function, and Bandwidth-Based Ansatz -/

/-- Exponentially dampened signal past charge `\pu`:
`sup_{t ≤ 0, |α' - α₀| ≤ Δ_α} |∫_{-∞}^t f(x) exp(α' (x - t)) dx|`. -/
noncomputable def pastCharge (f : ℝ → ℂ) (α₀ Δ_α : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t ≤ (0 : ℝ), ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
    r = ‖∫ x in Set.Iic t, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))‖}

theorem pastCharge_def (f : ℝ → ℂ) (α₀ Δ_α : ℝ) :
    pastCharge f α₀ Δ_α = sSup {r : ℝ | ∃ t ≤ (0 : ℝ), ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
      r = ‖∫ x in Set.Iic t, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))‖} := rfl

lemma integrableOn_past_integrand {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α' : ℝ}
    (hα' : 0 < α') (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))) (Set.Iic t) := by
  have hexp : IntegrableOn (fun x : ℝ ↦ (linftyNorm f * Real.exp (-α' * t)) * Real.exp (α' * x))
      (Set.Iic t) :=
    (TauCeti.integrableOn_exp_mul_Iic_iff.mpr hα').const_mul _
  refine hexp.mono' ?_ ?_
  · exact (hf.aestronglyMeasurable.mul (by fun_prop)).restrict
  · filter_upwards [ae_restrict_of_ae (ae_norm_le_linftyNorm hf)] with x hx
    rw [norm_mul, Complex.norm_exp]
    have hre : ((α' : ℂ) * ((x : ℂ) - t)).re = α' * (x - t) := by simp [Complex.mul_re]
    rw [hre, show α' * (x - t) = -α' * t + α' * x by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
      (Real.exp_pos _).le

lemma norm_integral_Iic_le_safe {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α' : ℝ}
    (hα' : 0 < α') (t : ℝ) :
    ‖∫ x in Set.Iic t, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))‖ ≤ linftyNorm f / α' := by
  have hexp : IntegrableOn (fun x : ℝ ↦ (linftyNorm f * Real.exp (-α' * t)) * Real.exp (α' * x))
      (Set.Iic t) :=
    (TauCeti.integrableOn_exp_mul_Iic_iff.mpr hα').const_mul _
  have hle : ‖∫ x in Set.Iic t, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))‖ ≤
      ∫ x in Set.Iic t, (linftyNorm f * Real.exp (-α' * t)) * Real.exp (α' * x) := by
    refine norm_integral_le_of_norm_le hexp ?_
    filter_upwards [ae_restrict_of_ae (ae_norm_le_linftyNorm hf)] with x hx
    rw [norm_mul, Complex.norm_exp]
    have hre : ((α' : ℂ) * ((x : ℂ) - t)).re = α' * (x - t) := by simp [Complex.mul_re]
    rw [hre, show α' * (x - t) = -α' * t + α' * x by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
      (Real.exp_pos _).le
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Iic hα',
    show linftyNorm f * Real.exp (-α' * t) * (Real.exp (α' * t) / α') =
      linftyNorm f * (Real.exp (-α' * t) * Real.exp (α' * t)) / α' by ring,
    ← Real.exp_add, show -α' * t + α' * t = 0 by ring, Real.exp_zero, mul_one]

lemma pastCharge_nonempty_bddAbove {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α) :
    {r : ℝ | ∃ t ≤ (0 : ℝ), ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
      r = ‖∫ x in Set.Iic t, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))‖}.Nonempty ∧
    BddAbove {r : ℝ | ∃ t ≤ (0 : ℝ), ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
      r = ‖∫ x in Set.Iic t, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))‖} := by
  refine ⟨⟨_, 0, le_rfl, α₀, by simpa using hΔ_nonneg, rfl⟩,
    ⟨linftyNorm f / (α₀ - Δ_α), ?_⟩⟩
  rintro r ⟨t, _, α', hα', rfl⟩
  have hα'_ge : α₀ - Δ_α ≤ α' := by linarith [(abs_le.mp hα').1]
  have hα'_pos : 0 < α' := lt_of_lt_of_le hα_low hα'_ge
  exact (norm_integral_Iic_le_safe hf hα'_pos t).trans
    (div_le_div_of_nonneg_left (linftyNorm_nonneg f) hα_low hα'_ge)

theorem pastCharge_nonneg {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α) :
    0 ≤ pastCharge f α₀ Δ_α := by
  have ⟨_, hbdd⟩ := pastCharge_nonempty_bddAbove hf hΔ_nonneg hα_low
  rw [pastCharge_def]
  exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, le_rfl, α₀, by simpa using hΔ_nonneg, rfl⟩)

theorem norm_integral_Iic_le_pastCharge {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α t α' : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (ht : t ≤ 0) (hα' : |α' - α₀| ≤ Δ_α) :
    ‖∫ x in Set.Iic t, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - t))‖ ≤ pastCharge f α₀ Δ_α :=
  le_csSup (pastCharge_nonempty_bddAbove hf hΔ_nonneg hα_low).2 ⟨t, ht, α', hα', rfl⟩

/-- Conservative safe bound `\eqref{eq_pu_safe}`: `pu ≤ ‖f‖_∞ / (α₀ - Δ_α)`. -/
theorem pastCharge_le_safe {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α₀ Δ_α : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α) :
    pastCharge f α₀ Δ_α ≤ linftyNorm f / (α₀ - Δ_α) := by
  obtain ⟨hne, _⟩ := pastCharge_nonempty_bddAbove hf hΔ_nonneg hα_low
  refine csSup_le hne ?_
  rintro r ⟨t, _, α', hα', rfl⟩
  have hα'_ge : α₀ - Δ_α ≤ α' := by linarith [(abs_le.mp hα').1]
  exact (norm_integral_Iic_le_safe hf (lt_of_lt_of_le hα_low hα'_ge) t).trans
    (div_le_div_of_nonneg_left (linftyNorm_nonneg f) hα_low hα'_ge)

/-- Exponentially dampened signal future charge `\fu`:
`sup_{t > t_last, |α' - α₀| ≤ Δ_α} |∫_{t_last}^t f(x) exp(α' (x - t)) dx|`. -/
noncomputable def futureCharge (f : ℝ → ℂ) (t_last α₀ Δ_α : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t > t_last, ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
    r = ‖leakyIntegral f α' t_last t‖}

theorem futureCharge_def (f : ℝ → ℂ) (t_last α₀ Δ_α : ℝ) :
    futureCharge f t_last α₀ Δ_α = sSup {r : ℝ | ∃ t > t_last, ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
      r = ‖leakyIntegral f α' t_last t‖} := rfl

lemma norm_leakyIntegral_le_safe {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α' a b : ℝ}
    (hα' : 0 < α') (hab : a ≤ b) :
    ‖leakyIntegral f α' a b‖ ≤ linftyNorm f / α' := by
  rw [leakyIntegral_def, intervalIntegral.integral_of_le hab]
  have hcont : Continuous (fun x : ℝ ↦ (linftyNorm f * Real.exp (-α' * b)) * Real.exp (α' * x)) :=
    by fun_prop
  have hexp : IntegrableOn (fun x : ℝ ↦ (linftyNorm f * Real.exp (-α' * b)) * Real.exp (α' * x))
      (Set.Ioc a b) :=
    hcont.integrableOn_Ioc
  have hle : ‖∫ x in Set.Ioc a b, f x * Complex.exp ((α' : ℂ) * ((x : ℂ) - b))‖ ≤
      ∫ x in Set.Ioc a b, (linftyNorm f * Real.exp (-α' * b)) * Real.exp (α' * x) := by
    refine norm_integral_le_of_norm_le hexp ?_
    filter_upwards [ae_restrict_of_ae (ae_norm_le_linftyNorm hf)] with x hx
    rw [norm_mul, Complex.norm_exp]
    have hre : ((α' : ℂ) * ((x : ℂ) - b)).re = α' * (x - b) := by simp [Complex.mul_re]
    rw [hre, show α' * (x - b) = -α' * b + α' * x by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
      (Real.exp_pos _).le
  refine hle.trans ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
  have hint_exp : (∫ x in a..b, Real.exp (α' * x)) =
      (Real.exp (α' * b) - Real.exp (α' * a)) / α' := by
    have hcov := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp u) hα'.ne'
      (a := a) (b := b)
    rw [integral_exp, smul_eq_mul, inv_mul_eq_div] at hcov
    exact hcov
  rw [hint_exp]
  have hval : (Real.exp (α' * b) - Real.exp (α' * a)) / α' ≤ Real.exp (α' * b) / α' :=
    div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hα'.le
  calc
    (linftyNorm f * Real.exp (-α' * b)) * ((Real.exp (α' * b) - Real.exp (α' * a)) / α')
      ≤ (linftyNorm f * Real.exp (-α' * b)) * (Real.exp (α' * b) / α') :=
        mul_le_mul_of_nonneg_left hval (mul_nonneg (linftyNorm_nonneg f) (Real.exp_pos _).le)
    _ = linftyNorm f * (Real.exp (-α' * b) * Real.exp (α' * b)) / α' := by ring
    _ = linftyNorm f / α' := by
        rw [← Real.exp_add, show -α' * b + α' * b = 0 by ring, Real.exp_zero, mul_one]

lemma futureCharge_nonempty_bddAbove {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    (t_last : ℝ) {α₀ Δ_α : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α) :
    {r : ℝ | ∃ t > t_last, ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
      r = ‖leakyIntegral f α' t_last t‖}.Nonempty ∧
    BddAbove {r : ℝ | ∃ t > t_last, ∃ α' : ℝ, |α' - α₀| ≤ Δ_α ∧
      r = ‖leakyIntegral f α' t_last t‖} := by
  refine ⟨⟨_, t_last + 1, lt_add_one t_last, α₀, by simpa using hΔ_nonneg, rfl⟩,
    ⟨linftyNorm f / (α₀ - Δ_α), ?_⟩⟩
  rintro r ⟨t, ht, α', hα', rfl⟩
  have hα'_ge : α₀ - Δ_α ≤ α' := by linarith [(abs_le.mp hα').1]
  exact (norm_leakyIntegral_le_safe hf (lt_of_lt_of_le hα_low hα'_ge) ht.le).trans
    (div_le_div_of_nonneg_left (linftyNorm_nonneg f) hα_low hα'_ge)

theorem futureCharge_nonneg {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    (t_last : ℝ) {α₀ Δ_α : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α) :
    0 ≤ futureCharge f t_last α₀ Δ_α := by
  have ⟨_, hbdd⟩ := futureCharge_nonempty_bddAbove hf t_last hΔ_nonneg hα_low
  rw [futureCharge_def]
  exact le_trans (norm_nonneg _)
    (le_csSup hbdd ⟨t_last + 1, lt_add_one t_last, α₀, by simpa using hΔ_nonneg, rfl⟩)

theorem norm_leakyIntegral_le_futureCharge {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {t_last α₀ Δ_α t α' : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α)
    (ht : t_last ≤ t) (hα' : |α' - α₀| ≤ Δ_α) :
    ‖leakyIntegral f α' t_last t‖ ≤ futureCharge f t_last α₀ Δ_α := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simpa only [leakyIntegral_self, norm_zero] using
      futureCharge_nonneg hf t_last hΔ_nonneg hα_low
  · exact le_csSup (futureCharge_nonempty_bddAbove hf t_last hΔ_nonneg hα_low).2
      ⟨t, hlt, α', hα', rfl⟩

/-- Conservative safe bound `\eqref{eq_fu_safe}`: `fu ≤ ‖f‖_∞ / (α₀ - Δ_α)`. -/
theorem futureCharge_le_safe {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    (t_last : ℝ) {α₀ Δ_α : ℝ} (hΔ_nonneg : 0 ≤ Δ_α) (hα_low : 0 < α₀ - Δ_α) :
    futureCharge f t_last α₀ Δ_α ≤ linftyNorm f / (α₀ - Δ_α) := by
  obtain ⟨hne, _⟩ := futureCharge_nonempty_bddAbove hf t_last hΔ_nonneg hα_low
  refine csSup_le hne ?_
  rintro r ⟨t, ht, α', hα', rfl⟩
  have hα'_ge : α₀ - Δ_α ≤ α' := by linarith [(abs_le.mp hα').1]
  exact (norm_leakyIntegral_le_safe hf (lt_of_lt_of_le hα_low hα'_ge) ht.le).trans
    (div_le_div_of_nonneg_left (linftyNorm_nonneg f) hα_low hα'_ge)

private lemma integral_Iic_rescale {f : ℝ → ℂ} {α Ω t : ℝ} (hΩ : 0 < Ω) :
    ∫ x in Set.Iic (Ω * t), ((Ω : ℂ)⁻¹ * f (x / Ω)) *
        Complex.exp (((α / Ω : ℝ) : ℂ) * ((x : ℂ) - ((Ω * t : ℝ) : ℂ))) =
      ∫ u in Set.Iic t, f u * Complex.exp ((α : ℂ) * ((u : ℂ) - t)) := by
  have h1 :
      (fun x : ℝ ↦ ((Ω : ℂ)⁻¹ * f (x / Ω)) *
          Complex.exp (((α / Ω : ℝ) : ℂ) * ((x : ℂ) - ((Ω * t : ℝ) : ℂ)))) =
        fun x : ℝ ↦ (Ω : ℂ)⁻¹ *
          (f (x / Ω) * Complex.exp ((α : ℂ) * ((x / Ω : ℝ) - t))) := by
    ext x
    rw [mul_assoc]
    congr 2
    push_cast
    field_simp
  rw [h1, integral_const_mul, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  have hind :
      (Set.Iic (Ω * t)).indicator
          (fun x : ℝ ↦ f (x / Ω) * Complex.exp ((α : ℂ) * ((x / Ω : ℝ) - t))) =
        fun x : ℝ ↦ (Set.Iic t).indicator
          (fun u : ℝ ↦ f u * Complex.exp ((α : ℂ) * ((u : ℂ) - t))) (x / Ω) := by
    ext x
    have hmem : x ∈ Set.Iic (Ω * t) ↔ x / Ω ∈ Set.Iic t := by
      simp only [Set.mem_Iic]
      exact ⟨fun hx ↦ (div_le_iff₀ hΩ).mpr (by linarith),
        fun hx ↦ by have h := (div_le_iff₀ hΩ).mp hx; linarith⟩
    by_cases hx : x ∈ Set.Iic (Ω * t)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  rw [hind, Measure.integral_comp_div
    (fun u : ℝ ↦ (Set.Iic t).indicator
      (fun y : ℝ ↦ f y * Complex.exp ((α : ℂ) * ((y : ℂ) - t))) u) Ω,
    abs_of_pos hΩ, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hΩ.ne'), one_mul]

theorem pastCharge_rescale {f : ℝ → ℂ} {α₀ Δ_α Ω : ℝ} (hΩ : 0 < Ω) :
    pastCharge (fun x ↦ (Ω : ℂ)⁻¹ * f (x / Ω)) (α₀ / Ω) (Δ_α / Ω) =
      pastCharge f α₀ Δ_α := by
  rw [pastCharge_def, pastCharge_def]
  congr 1
  ext r
  constructor
  · rintro ⟨t, ht, α', hα', rfl⟩
    refine ⟨t / Ω, div_nonpos_of_nonpos_of_nonneg ht hΩ.le, Ω * α', ?_, ?_⟩
    · rw [show Ω * α' - α₀ = Ω * (α' - α₀ / Ω) by field_simp, abs_mul, abs_of_pos hΩ]
      exact (mul_le_mul_of_nonneg_left hα' hΩ.le).trans_eq (by field_simp)
    · have hcov := integral_Iic_rescale (f := f) (α := Ω * α') (t := t / Ω) hΩ
      rw [mul_div_cancel₀ t hΩ.ne', mul_div_cancel_left₀ α' hΩ.ne'] at hcov
      rw [hcov]
  · rintro ⟨t, ht, α', hα', rfl⟩
    refine ⟨Ω * t, mul_nonpos_of_nonneg_of_nonpos hΩ.le ht, α' / Ω, ?_, ?_⟩
    · rw [show α' / Ω - α₀ / Ω = (α' - α₀) / Ω by ring, abs_div, abs_of_pos hΩ]
      exact div_le_div_of_nonneg_right hα' hΩ.le
    · rw [integral_Iic_rescale hΩ]

theorem futureCharge_rescale {f : ℝ → ℂ} {t_last α₀ Δ_α Ω : ℝ} (hΩ : 0 < Ω) :
    futureCharge (fun x ↦ (Ω : ℂ)⁻¹ * f (x / Ω)) (Ω * t_last) (α₀ / Ω) (Δ_α / Ω) =
      futureCharge f t_last α₀ Δ_α := by
  rw [futureCharge_def, futureCharge_def]
  congr 1
  ext r
  constructor
  · rintro ⟨t, ht, α', hα', rfl⟩
    refine ⟨t / Ω, (lt_div_iff₀' hΩ).mpr ht, Ω * α', ?_, ?_⟩
    · rw [show Ω * α' - α₀ = Ω * (α' - α₀ / Ω) by field_simp, abs_mul, abs_of_pos hΩ]
      exact (mul_le_mul_of_nonneg_left hα' hΩ.le).trans_eq (by field_simp)
    · have hres := leakyIntegral_rescale (f := f) (α := Ω * α') (a := t_last) (b := t / Ω) hΩ
      rw [mul_div_cancel_left₀ α' hΩ.ne', mul_div_cancel₀ t hΩ.ne'] at hres
      rw [hres]
  · rintro ⟨t, ht, α', hα', rfl⟩
    refine ⟨Ω * t, mul_lt_mul_of_pos_left ht hΩ, α' / Ω, ?_, ?_⟩
    · rw [show α' / Ω - α₀ / Ω = (α' - α₀) / Ω by ring, abs_div, abs_of_pos hΩ]
      exact div_le_div_of_nonneg_right hα' hΩ.le
    · rw [leakyIntegral_rescale hΩ]

/-- Positive part of the natural logarithm `log⁺(x) = max 0 (log x)`. -/
noncomputable def posLog (x : ℝ) : ℝ :=
  max 0 (Real.log x)

theorem posLog_def (x : ℝ) : posLog x = max 0 (Real.log x) := rfl

theorem posLog_nonneg (x : ℝ) : 0 ≤ posLog x := le_max_left _ _

/-- Logarithmic inference uncertainty `σ = log⁺ (max pu fu / θ)`. -/
noncomputable def logUncertainty (pu fu θ : ℝ) : ℝ :=
  posLog (max pu fu / θ)

theorem logUncertainty_def (pu fu θ : ℝ) :
    logUncertainty pu fu θ = posLog (max pu fu / θ) := rfl

theorem logUncertainty_nonneg (pu fu θ : ℝ) : 0 ≤ logUncertainty pu fu θ :=
  posLog_nonneg _

theorem max_le_theta_mul_exp_logUncertainty {pu fu θ : ℝ} (hθ : 0 < θ) :
    max pu fu ≤ θ * Real.exp (logUncertainty pu fu θ) := by
  by_cases hle : max pu fu ≤ θ
  · exact hle.trans (le_mul_of_one_le_right hθ.le (Real.one_le_exp (logUncertainty_nonneg _ _ _)))
  · push Not at hle
    have hpos : 0 < max pu fu := lt_trans hθ hle
    have hgt1 : 1 < max pu fu / θ := (one_lt_div hθ).mpr hle
    have hlog : 0 < Real.log (max pu fu / θ) := Real.log_pos hgt1
    have hσ : logUncertainty pu fu θ = Real.log (max pu fu / θ) := max_eq_right hlog.le
    rw [hσ, Real.exp_log (div_pos hpos hθ), mul_div_cancel₀ _ hθ.ne']

/-- Total spike location uncertainty `Δ_t = ∑_{j} |t_j - t'_j|`. -/
def spikeUncertainty {n : ℕ} (t t' : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, |t k - t' k|

theorem spikeUncertainty_def {n : ℕ} (t t' : Fin n → ℝ) :
    spikeUncertainty t t' = ∑ k : Fin n, |t k - t' k| := rfl

theorem spikeUncertainty_nonneg {n : ℕ} (t t' : Fin n → ℝ) :
    0 ≤ spikeUncertainty t t' :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem spikeUncertainty_rescale {n : ℕ} (Ω : ℝ) (hΩ : 0 ≤ Ω) (t t' : Fin n → ℝ) :
    spikeUncertainty (fun k ↦ Ω * t k) (fun k ↦ Ω * t' k) = Ω * spikeUncertainty t t' := by
  simp only [spikeUncertainty_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hΩ]

/-- Inner time cutoff `\tilde{T}_1 = σ / (α₀ - Δ_α)`. -/
noncomputable def earlyCutoff (σ α₀ Δ_α : ℝ) : ℝ :=
  σ / (α₀ - Δ_α)

theorem earlyCutoff_def (σ α₀ Δ_α : ℝ) : earlyCutoff σ α₀ Δ_α = σ / (α₀ - Δ_α) := rfl

/-- Inference window endpoints `(T₁, T₂)` from `\eqref{eq_iw}`:
`T₁ = σ / (α₀ - Δ_α) + (4 / Ω) * σ²`, `T₂ = T - (4 / Ω) * σ²`. -/
noncomputable def inferenceWindow (σ α₀ Δ_α Ω T : ℝ) : ℝ × ℝ :=
  (σ / (α₀ - Δ_α) + (4 / Ω) * σ ^ 2, T - (4 / Ω) * σ ^ 2)

theorem inferenceWindow_def (σ α₀ Δ_α Ω T : ℝ) :
    inferenceWindow σ α₀ Δ_α Ω T =
      (σ / (α₀ - Δ_α) + (4 / Ω) * σ ^ 2, T - (4 / Ω) * σ ^ 2) := rfl

/-- Potential function `u_{τ,α}` from `\eqref{eq:u}`:
`θ * ∑_{k : Fin n} 1_{[τ_k, ∞)}(t) q_k exp(α (τ_k - t))`. -/
noncomputable def potential {n : ℕ} (τ : Fin n → ℝ) (q : Fin n → ℂ) (α θ : ℝ) (t : ℝ) : ℂ :=
  (θ : ℂ) * ∑ k : Fin n,
    if τ k ≤ t then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0

theorem potential_def {n : ℕ} (τ : Fin n → ℝ) (q : Fin n → ℂ) (α θ : ℝ) (t : ℝ) :
    potential τ q α θ t =
      (θ : ℂ) * ∑ k : Fin n,
        if τ k ≤ t then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0 := rfl

theorem potential_eq_zero_of_lt {n : ℕ} {τ : Fin n → ℝ}
    (q : Fin n → ℂ) (α θ : ℝ) {t : ℝ} (ht : ∀ k : Fin n, t < τ k) :
    potential τ q α θ t = 0 := by
  rw [potential_def]
  have hsum : ∑ k : Fin n,
      (if τ k ≤ t then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right_iff]; intro h; linarith [ht k]
  rw [hsum, mul_zero]

/-- Indicator set `[τ_j, τ_{j+1})` for `j + 1 < n` and `[τ_{n-1}, ∞)` for the final spike. -/
def nextTimeSet {n : ℕ} (τ : Fin n → ℝ) (j : Fin n) : Set ℝ :=
  if h : j.val + 1 < n then Set.Ico (τ j) (τ ⟨j.val + 1, h⟩) else Set.Ici (τ j)

private lemma mem_nextTimeSet_Ico {n : ℕ} {τ : Fin n → ℝ} {j : Fin n} (h : j.val + 1 < n)
    {t : ℝ} (ht : t ∈ nextTimeSet τ j) : t ∈ Set.Ico (τ j) (τ ⟨j.val + 1, h⟩) := by
  simpa [nextTimeSet, h] using ht

private lemma mem_nextTimeSet_left {n : ℕ} {τ : Fin n → ℝ} {j : Fin n}
    {t : ℝ} (ht : t ∈ nextTimeSet τ j) : τ j ≤ t := by
  by_cases h : j.val + 1 < n
  · exact (mem_nextTimeSet_Ico h ht).1
  · simpa [nextTimeSet, h] using ht

/-- Piecewise formula matching `\eqref{eq:u}` for strictly increasing spike times `τ`. -/
theorem potential_eq_piecewise {n : ℕ} {τ : Fin n → ℝ} (hmono : StrictMono τ)
    (q : Fin n → ℂ) (α θ t : ℝ) :
    potential τ q α θ t =
      (θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n,
        if k ≤ j then
          (nextTimeSet τ j).indicator (fun y ↦ q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - y))) t
        else 0 := by
  rw [potential_def]
  congr 1
  by_cases hn : n = 0
  · subst hn; simp
  · have : NeZero n := ⟨hn⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases ht0 : t < τ ⟨0, hn_pos⟩
    · have hL : ∀ k : Fin n, ¬ (τ k ≤ t) := fun k ↦
        not_le.mpr (lt_of_lt_of_le ht0 (hmono.monotone (Fin.zero_le k)))
      have hR : ∀ j : Fin n, t ∉ nextTimeSet τ j := fun j hj ↦
        hL j (mem_nextTimeSet_left hj)
      simp [hL, hR]
    · push Not at ht0
      have hex : ∃! j₀ : Fin n, t ∈ nextTimeSet τ j₀ := by
        let S : Finset (Fin n) := Finset.univ.filter fun j ↦ τ j ≤ t
        have hS : S.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩⟩
        let j₀ := S.max' hS
        have hj₀_mem : τ j₀ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        have hj₀_in : t ∈ nextTimeSet τ j₀ := by
          unfold nextTimeSet
          split_ifs with hlt
          · refine ⟨hj₀_mem, ?_⟩
            by_contra hge
            push Not at hge
            have hmem' : ⟨j₀.val + 1, hlt⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have hle : (⟨j₀.val + 1, hlt⟩ : Fin n) ≤ j₀ := Finset.le_max' S _ hmem'
            exact absurd hle (not_le.mpr (by simp [Fin.lt_def]))
          · exact hj₀_mem
        refine ⟨j₀, hj₀_in, fun j hj ↦ ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsucc : j.val + 1 < n := by omega
          have hj_lt : t < τ ⟨j.val + 1, hsucc⟩ := (mem_nextTimeSet_Ico hsucc hj).2
          have hj_le : (⟨j.val + 1, hsucc⟩ : Fin n) ≤ j₀ := by simp [Fin.le_def]; omega
          linarith [hmono.monotone hj_le]
        · have hsucc : j₀.val + 1 < n := by omega
          have hj₀_lt : t < τ ⟨j₀.val + 1, hsucc⟩ := (mem_nextTimeSet_Ico hsucc hj₀_in).2
          have hj_τ : τ j ≤ t := mem_nextTimeSet_left hj
          have hj₀_le : (⟨j₀.val + 1, hsucc⟩ : Fin n) ≤ j := by simp [Fin.le_def]; omega
          linarith [hmono.monotone hj₀_le]
      obtain ⟨j₀, hj₀_in, hj₀_uniq⟩ := hex
      have hj₀_τ : τ j₀ ≤ t := mem_nextTimeSet_left hj₀_in
      have hR : (∑ j : Fin n, ∑ k : Fin n,
          if k ≤ j then
            (nextTimeSet τ j).indicator
              (fun y ↦ q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - y))) t
          else 0) =
          ∑ k : Fin n, if k ≤ j₀ then
            q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0 := by
        rw [Finset.sum_eq_single j₀]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hkj
          · exact Set.indicator_of_mem hj₀_in _
          · rfl
        · intro j _ hne
          have hnot : t ∉ nextTimeSet τ j := fun h ↦ hne (hj₀_uniq j h)
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs
          · exact Set.indicator_of_notMem hnot _
          · rfl
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hR]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k ≤ j₀
      · have hτk : τ k ≤ t := (hmono.monotone hkj).trans hj₀_τ
        simp [hkj, hτk]
      · have hnot : ¬ (τ k ≤ t) := by
          push Not
          have hj_lt : j₀ < k := not_le.mp hkj
          by_cases hsucc : j₀.val + 1 < n
          · have hj₀_ub : t < τ ⟨j₀.val + 1, hsucc⟩ := (mem_nextTimeSet_Ico hsucc hj₀_in).2
            have hk_ge : (⟨j₀.val + 1, hsucc⟩ : Fin n) ≤ k := by simp [Fin.le_def]; omega
            exact lt_of_lt_of_le hj₀_ub (hmono.monotone hk_ge)
          · omega
        simp [hkj, hnot]

theorem norm_potential_le {n : ℕ} (τ : Fin n → ℝ) {q : Fin n → ℂ} (hq : ∀ k, ‖q k‖ = 1)
    {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) (t : ℝ) :
    ‖potential τ q α θ t‖ ≤ n * θ := by
  rw [potential_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hθ
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ k : Fin n, ‖if τ k ≤ t then q k * Complex.exp ((α : ℂ) * ((τ k : ℂ) - t)) else 0‖
      ≤ ∑ _k : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hk
        · rw [norm_mul, hq k, one_mul, Complex.norm_exp]
          have hre : ((α : ℂ) * ((τ k : ℂ) - t)).re = α * (τ k - t) := by
            simp [Complex.mul_re]
          rw [hre]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hk))
        · simp
    _ = (n : ℝ) := by simp

theorem measurable_potential {n : ℕ} (τ : Fin n → ℝ) (q : Fin n → ℂ) (α θ : ℝ) :
    Measurable (potential τ q α θ) := by
  unfold potential
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_const.mul (by fun_prop)) measurable_const

theorem memLp_top_potential {n : ℕ} (τ : Fin n → ℝ) {q : Fin n → ℂ} (hq : ∀ k, ‖q k‖ = 1)
    {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) :
    MemLp (potential τ q α θ) ∞ volume :=
  memLp_top_of_bound (measurable_potential τ q α θ).aestronglyMeasurable (n * θ)
    (ae_of_all _ (norm_potential_le τ hq hα hθ))

theorem potential_rescale {n : ℕ} (τ : Fin n → ℝ) (q : Fin n → ℂ) {α θ Ω : ℝ}
    (hΩ : 0 < Ω) (t : ℝ) :
    potential (fun k ↦ Ω * τ k) q (α / Ω) θ (Ω * t) = potential τ q α θ t := by
  rw [potential_def, potential_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : Ω * τ k ≤ Ω * t ↔ τ k ≤ t :=
    ⟨fun h ↦ le_of_mul_le_mul_left h hΩ, fun h ↦ mul_le_mul_of_nonneg_left h hΩ.le⟩
  by_cases hle : τ k ≤ t
  · have hle' : Ω * τ k ≤ Ω * t := hiff.mpr hle
    simp only [hle, hle', ↓reduceIte]
    congr 2
    push_cast
    field_simp
  · have hle' : ¬ (Ω * τ k ≤ Ω * t) := fun h ↦ hle (hiff.mp h)
    simp [hle, hle']

/-- Scaled frequency cut-off `ψ_Ω(x) = Ω * ψ(Ω * x)`. -/
noncomputable def scaledCutoff (ψ : ℝ → ℂ) (Ω x : ℝ) : ℂ :=
  (Ω : ℂ) * ψ (Ω * x)

theorem scaledCutoff_def (ψ : ℝ → ℂ) (Ω x : ℝ) :
    scaledCutoff ψ Ω x = (Ω : ℂ) * ψ (Ω * x) := rfl

/-- Convolution kernel `α₀ ψ_Ω + ψ_Ω'`. -/
noncomputable def bandAnsatzKernel (ψ : ℝ → ℂ) (Ω α₀ : ℝ) (x : ℝ) : ℂ :=
  (α₀ : ℂ) * scaledCutoff ψ Ω x + deriv (scaledCutoff ψ Ω) x

theorem bandAnsatzKernel_def (ψ : ℝ → ℂ) (Ω α₀ x : ℝ) :
    bandAnsatzKernel ψ Ω α₀ x = (α₀ : ℂ) * scaledCutoff ψ Ω x + deriv (scaledCutoff ψ Ω) x := rfl

theorem bandAnsatzKernel_one (ψ : ℝ → ℂ) (α₀ x : ℝ) :
    bandAnsatzKernel ψ 1 α₀ x = (α₀ : ℂ) * ψ x + deriv ψ x := by
  have h1 : scaledCutoff ψ 1 = ψ := by ext y; simp [scaledCutoff]
  simp [bandAnsatzKernel_def, h1]

theorem bandAnsatzKernel_rescale {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ) {Ω α₀ : ℝ}
    (hΩ : 0 < Ω) (x : ℝ) :
    bandAnsatzKernel ψ Ω α₀ x =
      ((Ω ^ 2 : ℝ) : ℂ) * bandAnsatzKernel ψ 1 (α₀ / Ω) (Ω * x) := by
  have hchain : HasDerivAt (fun y : ℝ ↦ ψ (Ω * y)) (Ω • deriv ψ (Ω * x)) x := by
    have h1 := (hψ (Ω * x)).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ ↦ Ω * y) Ω x := by
      simpa using (hasDerivAt_id x).const_mul Ω
    exact h1.scomp x h2
  have hderiv : deriv (scaledCutoff ψ Ω) x = ((Ω : ℂ) * Ω) * deriv ψ (Ω * x) := by
    have hd := hchain.const_mul (Ω : ℂ)
    rw [show (fun y : ℝ ↦ (Ω : ℂ) * ψ (Ω * y)) = scaledCutoff ψ Ω from rfl] at hd
    rw [hd.deriv, Complex.real_smul]
    ring
  rw [bandAnsatzKernel_def, bandAnsatzKernel_one, scaledCutoff_def, hderiv]
  push_cast
  field_simp

theorem integrable_exp_neg_sqrt_abs : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt |x|)) := by
  have h_ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.sqrt x)) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (0 : ℝ)) (p := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) one_pos
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp [Real.sqrt_eq_rpow]
  simpa using TauCeti.MeasureTheory.integrable_comp_abs h_ioi

lemma integrable_bandAnsatzKernel_one {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C) (α₀ : ℝ) :
    Integrable (bandAnsatzKernel ψ 1 α₀) := by
  have hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ := hψ.contDiff
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt |x|)) :=
    integrable_exp_neg_sqrt_abs
  have hmeas_psi : AEStronglyMeasurable ψ volume :=
    hψ_diff.continuous.aestronglyMeasurable
  have hmeas_dpsi : AEStronglyMeasurable (deriv ψ) volume :=
    (hψ_diff.continuous_deriv (by simp)).aestronglyMeasurable
  have hint_psi : Integrable ψ :=
    (hint_exp.const_mul C).mono' hmeas_psi (ae_of_all _ fun x ↦ hψ.norm_le x)
  have hint_dpsi : Integrable (deriv ψ) :=
    (hint_exp.const_mul C).mono' hmeas_dpsi (ae_of_all _ fun x ↦ hψ.norm_deriv_le x)
  have heq : bandAnsatzKernel ψ 1 α₀ = fun x ↦ (α₀ : ℂ) * ψ x + deriv ψ x :=
    funext (bandAnsatzKernel_one ψ α₀)
  rw [heq]
  exact (hint_psi.const_mul _).add hint_dpsi

lemma integrable_bandAnsatzKernel {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {Ω : ℝ} (hΩ : 0 < Ω) (α₀ : ℝ) :
    Integrable (bandAnsatzKernel ψ Ω α₀) := by
  have h1 := integrable_bandAnsatzKernel_one hψ (α₀ / Ω)
  have hcomp : Integrable (fun x : ℝ ↦ bandAnsatzKernel ψ 1 (α₀ / Ω) (Ω * x)) :=
    h1.comp_mul_left' hΩ.ne'
  have hfun : bandAnsatzKernel ψ Ω α₀ =
      fun x : ℝ ↦ ((Ω ^ 2 : ℝ) : ℂ) * bandAnsatzKernel ψ 1 (α₀ / Ω) (Ω * x) :=
    funext (bandAnsatzKernel_rescale (hψ.contDiff.differentiable (by simp)) hΩ)
  rw [hfun]
  exact hcomp.const_mul _

/-- Bandwidth-based Ansatz `f_Ω` from `\eqref{eq_ba}`:
`θ * ∑_{j=1}^n ∑_{k=1}^j q_k * ((α₀ ψ_Ω + ψ_Ω') * (e^{α₀(t'_k - ·)} 1_{[t'_j, t'_{j+1})}))`. -/
noncomputable def bandAnsatz (ψ : ℝ → ℂ) (Ω : ℝ) {n : ℕ} (τ' : Fin n → ℝ)
    (q : Fin n → ℂ) (α₀ θ : ℝ) (t : ℝ) : ℂ :=
  (θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n,
    if k ≤ j then
      MeasureTheory.convolution (bandAnsatzKernel ψ Ω α₀)
        (fun y ↦ (nextTimeSet τ' j).indicator
          (fun x ↦ q k * Complex.exp ((α₀ : ℂ) * ((τ' k : ℂ) - x))) y)
        (ContinuousLinearMap.mul ℂ ℂ) volume t
    else 0

theorem bandAnsatz_def (ψ : ℝ → ℂ) (Ω : ℝ) {n : ℕ} (τ' : Fin n → ℝ)
    (q : Fin n → ℂ) (α₀ θ : ℝ) (t : ℝ) :
    bandAnsatz ψ Ω τ' q α₀ θ t =
      (θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n,
        if k ≤ j then
          MeasureTheory.convolution (bandAnsatzKernel ψ Ω α₀)
            (fun y ↦ (nextTimeSet τ' j).indicator
              (fun x ↦ q k * Complex.exp ((α₀ : ℂ) * ((τ' k : ℂ) - x))) y)
            (ContinuousLinearMap.mul ℂ ℂ) volume t
        else 0 := rfl

lemma memLp_top_kernel_piece {n : ℕ} {τ' : Fin n → ℝ} (hmono : StrictMono τ')
    (q : Fin n → ℂ) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (j k : Fin n) :
    MemLp (fun y ↦ if k ≤ j then (nextTimeSet τ' j).indicator
      (fun x ↦ q k * Complex.exp ((α₀ : ℂ) * ((τ' k : ℂ) - x))) y else 0) ∞ volume := by
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte]
    have hmeas : AEStronglyMeasurable (fun y ↦ (nextTimeSet τ' j).indicator
        (fun x ↦ q k * Complex.exp ((α₀ : ℂ) * ((τ' k : ℂ) - x))) y) volume := by
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.indicator (measurable_const.mul (by fun_prop)) ?_
      unfold nextTimeSet
      split_ifs
      · exact measurableSet_Ico
      · exact measurableSet_Ici
    refine memLp_top_of_bound hmeas ‖q k‖ (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ nextTimeSet τ' j
    · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_exp]
      have hτjk : τ' k ≤ τ' j := hmono.monotone hkj
      have hx_ge : τ' j ≤ x := mem_nextTimeSet_left hx
      have hre : ((α₀ : ℂ) * ((τ' k : ℂ) - x)).re = α₀ * (τ' k - x) := by
        simp [Complex.mul_re]
      rw [hre]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα₀ (by linarith)))
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  · simp only [hkj, ↓reduceIte]
    exact memLp_top_of_bound aestronglyMeasurable_const 0 (ae_of_all _ fun _ ↦ by simp)

/-- Equivalence between the piecewise bandwidth-based Ansatz `f_Ω` from `\eqref{eq_ba}` and the
convolution `(α₀ ψ_Ω + ψ_Ω') * u_{τ', α₀}`. -/
theorem bandAnsatz_eq_convolution_potential {ψ : ℝ → ℂ} {Ω α₀ : ℝ}
    (hK : Integrable (bandAnsatzKernel ψ Ω α₀)) {n : ℕ} {τ' : Fin n → ℝ} (hmono : StrictMono τ')
    (q : Fin n → ℂ) (hα₀ : 0 ≤ α₀) (θ t : ℝ) :
    bandAnsatz ψ Ω τ' q α₀ θ t =
      MeasureTheory.convolution (bandAnsatzKernel ψ Ω α₀) (potential τ' q α₀ θ)
        (ContinuousLinearMap.mul ℂ ℂ) volume t := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let piece : Fin n → Fin n → ℝ → ℂ := fun j k y ↦
    if k ≤ j then (nextTimeSet τ' j).indicator
      (fun x ↦ q k * Complex.exp ((α₀ : ℂ) * ((τ' k : ℂ) - x))) y else 0
  have hpot : potential τ' q α₀ θ =
      fun y ↦ (θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n, piece j k y := by
    ext y
    exact potential_eq_piecewise hmono q α₀ θ y
  have hK1 : MemLp (bandAnsatzKernel ψ Ω α₀) 1 volume := memLp_one_iff_integrable.mpr hK
  have hex : ∀ j k : Fin n, ConvolutionExistsAt (bandAnsatzKernel ψ Ω α₀) (piece j k) t L volume :=
    fun j k ↦ ConvolutionExists.of_memLp_memLp L hK1
      (memLp_top_kernel_piece hmono q hα₀ j k) t
  have hint_pair : ∀ p : Fin n × Fin n, Integrable (fun u : ℝ ↦
      bandAnsatzKernel ψ Ω α₀ u * piece p.1 p.2 (t - u)) := fun p ↦ by
    simpa [ConvolutionExistsAt, L] using hex p.1 p.2
  rw [hpot]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  have hrhs :
      (∫ u : ℝ, bandAnsatzKernel ψ Ω α₀ u *
          ((θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n, piece j k (t - u))) =
        (θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n,
          ∫ u : ℝ, bandAnsatzKernel ψ Ω α₀ u * piece j k (t - u) := by
    have hmul : (fun u : ℝ ↦ bandAnsatzKernel ψ Ω α₀ u *
          ((θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n, piece j k (t - u))) =
        fun u : ℝ ↦ (θ : ℂ) * ∑ j : Fin n, ∑ k : Fin n,
          bandAnsatzKernel ψ Ω α₀ u * piece j k (t - u) := by
      ext u
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, integral_const_mul]
    congr 1
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable (fun u : ℝ ↦
        ∑ k : Fin n, bandAnsatzKernel ψ Ω α₀ u * piece j k (t - u)) := fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_pair (j, k)
    rw [integral_finsetSum Finset.univ hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_finsetSum Finset.univ fun k _ ↦ hint_pair (j, k)
  rw [hrhs, bandAnsatz_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : k ≤ j
  · simp [piece, hkj, MeasureTheory.convolution_def]
  · simp [piece, hkj]

/-- Rescaling identity for the bandwidth-based Ansatz: `Ω * \tilde{f}_1(Ω * t) = f_Ω(t)`. -/
theorem bandAnsatz_rescale {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {Ω : ℝ} (hΩ : 0 < Ω) {n : ℕ} {τ' : Fin n → ℝ} (hmono : StrictMono τ')
    (q : Fin n → ℂ) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (θ t : ℝ) :
    (Ω : ℂ) * bandAnsatz ψ 1 (fun k ↦ Ω * τ' k) q (α₀ / Ω) θ (Ω * t) =
      bandAnsatz ψ Ω τ' q α₀ θ t := by
  have hK1 := integrable_bandAnsatzKernel_one hψ (α₀ / Ω)
  have hK := integrable_bandAnsatzKernel hψ hΩ α₀
  have hmono' : StrictMono (fun k ↦ Ω * τ' k) := fun i j hij ↦
    mul_lt_mul_of_pos_left (hmono hij) hΩ
  rw [bandAnsatz_eq_convolution_potential hK1 hmono' q (div_nonneg hα₀ hΩ.le) θ (Ω * t),
    bandAnsatz_eq_convolution_potential hK hmono q hα₀ θ t]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  have hcov := Measure.integral_comp_mul_left (fun y : ℝ ↦
    bandAnsatzKernel ψ 1 (α₀ / Ω) y *
      potential (fun k ↦ Ω * τ' k) q (α₀ / Ω) θ (Ω * t - y)) Ω
  rw [abs_inv, abs_of_pos hΩ, Complex.real_smul] at hcov
  have heq : (fun u : ℝ ↦
      bandAnsatzKernel ψ 1 (α₀ / Ω) (Ω * u) *
        potential (fun k ↦ Ω * τ' k) q (α₀ / Ω) θ (Ω * t - Ω * u)) =
      fun u : ℝ ↦ ((Ω : ℂ) ^ 2)⁻¹ *
        (bandAnsatzKernel ψ Ω α₀ u * potential τ' q α₀ θ (t - u)) := by
    ext u
    have hk := bandAnsatzKernel_rescale (hψ.contDiff.differentiable (by simp)) (α₀ := α₀) hΩ u
    have hp := potential_rescale τ' q (α := α₀) (θ := θ) hΩ (t - u)
    rw [mul_sub] at hp
    rw [hp, hk]
    push_cast
    have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
    field_simp
  rw [heq, integral_const_mul] at hcov
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have hcov' := congrArg ((Ω : ℂ) * ·) hcov
  have hinv_eq : ((Ω⁻¹ : ℝ) : ℂ) = (Ω : ℂ)⁻¹ := Complex.ofReal_inv Ω
  rw [hinv_eq] at hcov'
  calc
    (Ω : ℂ) * ∫ t_1 : ℝ, bandAnsatzKernel ψ 1 (α₀ / Ω) t_1 *
        potential (fun k ↦ Ω * τ' k) q (α₀ / Ω) θ (Ω * t - t_1)
      = (Ω : ℂ) * (((Ω : ℂ) * (Ω : ℂ)⁻¹) *
          ∫ y : ℝ, bandAnsatzKernel ψ 1 (α₀ / Ω) y *
            potential (fun k ↦ Ω * τ' k) q (α₀ / Ω) θ (Ω * t - y)) := by
        rw [mul_inv_cancel₀ hΩc, one_mul]
    _ = (Ω : ℂ) * ((Ω : ℂ) * ((Ω : ℂ)⁻¹ *
          ∫ y : ℝ, bandAnsatzKernel ψ 1 (α₀ / Ω) y *
            potential (fun k ↦ Ω * τ' k) q (α₀ / Ω) θ (Ω * t - y))) := by
        ring
    _ = (Ω : ℂ) * ((Ω : ℂ) * (((Ω : ℂ) ^ 2)⁻¹ *
          ∫ a : ℝ, bandAnsatzKernel ψ Ω α₀ a * potential τ' q α₀ θ (t - a))) := by
        rw [hcov']
    _ = ∫ t_1 : ℝ, bandAnsatzKernel ψ Ω α₀ t_1 * potential τ' q α₀ θ (t - t_1) := by
        field_simp

end Papers.arxiv_2412_12994
