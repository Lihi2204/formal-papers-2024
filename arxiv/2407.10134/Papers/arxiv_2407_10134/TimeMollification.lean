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

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Symmetric Smooth Time Mollification on `(0, T)`

Formalizes the symmetric normalized smooth mollifier kernel `ρ_ε` and time mollification
`v^ε(t) = ∫_{(0, T)} ρ_ε(t - τ) • v(τ) dτ` on `(0, T)` (`main.tex`,
`arXiv:2407.10134`), proving CLM commutation, `C^∞` smoothness, `Lᵖ` contraction, `L²` convergence,
and a.e. pointwise convergence.

## Main declarations

* `Papers.«arxiv-2407.10134».timeMollifyBump`, `Papers.«arxiv-2407.10134».timeMollifyKernel`:
  symmetric normalized smooth bump kernel supported in `[-ε, ε]`.
* `Papers.«arxiv-2407.10134».timeMollify`: time mollification `(ρ_ε ⋆ (1_{(0, T)} v))` for
  Banach-valued maps.
* `Papers.«arxiv-2407.10134».timeMollify_clm_comp`,
  `Papers.«arxiv-2407.10134».contDiff_timeMollify`,
  `Papers.«arxiv-2407.10134».eLpNorm_timeMollify_le`,
  `Papers.«arxiv-2407.10134».tendsto_eLpNorm_timeMollify_sub`,
  `Papers.«arxiv-2407.10134».tendsto_toLp_timeMollify`,
  `Papers.«arxiv-2407.10134».tendsto_timeMollify_ae`: CLM commutation, smoothness, `Lᵖ`
  contraction, and convergence as `ε → 0⁺`.

## Source correspondence (`main.tex`)

* `\label{mol}` (lines 286--305) — `timeMollifyBump`, `timeMollifyKernel`, `timeMollify`.
* Time-mollification estimates (lines 344--396) — `contDiff_timeMollify`,
  `eLpNorm_timeMollify_le`, `tendsto_eLpNorm_timeMollify_sub`, `tendsto_toLp_timeMollify`,
  `tendsto_timeMollify_ae`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped Convolution ENNReal InnerProductSpace Topology

/-! ### Symmetric normalized smooth time mollifier kernel -/

section TimeMollifierKernel

/-- Symmetric smooth bump on `ℝ` with inner radius `ε / 2` and outer radius `ε`. -/
def timeMollifyBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Inner radius of `timeMollifyBump`. -/
@[simp]
theorem rIn_timeMollifyBump (ε : ℝ) (hε : 0 < ε) : (timeMollifyBump ε hε).rIn = ε / 2 := by
  rw [timeMollifyBump]

/-- Outer radius of `timeMollifyBump`. -/
@[simp]
theorem rOut_timeMollifyBump (ε : ℝ) (hε : 0 < ε) : (timeMollifyBump ε hε).rOut = ε := by
  rw [timeMollifyBump]

/-- Normalized symmetric smooth time mollifier `ρ_ε` supported in `[-ε, ε]`. -/
def timeMollifyKernel (ε : ℝ) (hε : 0 < ε) (s : ℝ) : ℝ :=
  (timeMollifyBump ε hε).normed volume s

/-- Unfolding equality for `timeMollifyKernel`. -/
theorem timeMollifyKernel_def (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    timeMollifyKernel ε hε s = (timeMollifyBump ε hε).normed volume s := by
  rw [timeMollifyKernel]

private lemma timeMollifyKernel_eq_normed (ε : ℝ) (hε : 0 < ε) :
    timeMollifyKernel ε hε = (timeMollifyBump ε hε).normed volume :=
  funext (timeMollifyKernel_def ε hε)

/-- Nonnegativity of `timeMollifyKernel`. -/
theorem timeMollifyKernel_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ timeMollifyKernel ε hε s := by
  rw [timeMollifyKernel_def]
  exact (timeMollifyBump ε hε).nonneg_normed s

/-- Unit mass of `timeMollifyKernel` on `ℝ`. -/
@[simp]
theorem integral_timeMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ s, timeMollifyKernel ε hε s = 1 := by
  rw [timeMollifyKernel_eq_normed]
  exact (timeMollifyBump ε hε).integral_normed

/-- Symmetry `ρ_ε(-s) = ρ_ε(s)` of `timeMollifyKernel`. -/
@[simp]
theorem timeMollifyKernel_neg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    timeMollifyKernel ε hε (-s) = timeMollifyKernel ε hε s := by
  rw [timeMollifyKernel_def, timeMollifyKernel_def]
  exact (timeMollifyBump ε hε).normed_neg s

/-- Support cutoff: `ρ_ε(s) = 0` whenever `ε ≤ |s|`. -/
theorem timeMollifyKernel_eq_zero_of_abs_ge {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : ε ≤ |s|) :
    timeMollifyKernel ε hε s = 0 := by
  rw [timeMollifyKernel_def, ContDiffBump.normed_def]
  have hz : (timeMollifyBump ε hε) s = 0 :=
    (timeMollifyBump ε hε).zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  rw [hz, zero_div]

/-- Smoothness (`C^n` for any `n : ℕ∞`, including `C^∞`) of `timeMollifyKernel`. -/
theorem contDiff_timeMollifyKernel {ε : ℝ} (hε : 0 < ε) {n : ℕ∞} :
    ContDiff ℝ n (timeMollifyKernel ε hε) := by
  rw [timeMollifyKernel_eq_normed]
  exact (timeMollifyBump ε hε).contDiff_normed

/-- Continuity of `timeMollifyKernel`. -/
theorem continuous_timeMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (timeMollifyKernel ε hε) := by
  rw [timeMollifyKernel_eq_normed]
  exact (timeMollifyBump ε hε).continuous_normed

/-- Integrability of `timeMollifyKernel` on `ℝ`. -/
theorem integrable_timeMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (timeMollifyKernel ε hε) volume := by
  rw [timeMollifyKernel_eq_normed]
  exact (timeMollifyBump ε hε).integrable_normed

/-- Compact support of `timeMollifyKernel`. -/
theorem hasCompactSupport_timeMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (timeMollifyKernel ε hε) := by
  rw [timeMollifyKernel_eq_normed]
  exact (timeMollifyBump ε hε).hasCompactSupport_normed

/-- Exact support `Ioo (-ε) ε` of `timeMollifyKernel`. -/
theorem support_timeMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    Function.support (timeMollifyKernel ε hε) = Ioo (-ε) ε := by
  rw [timeMollifyKernel_eq_normed, (timeMollifyBump ε hε).support_normed_eq, rOut_timeMollifyBump,
    Real.ball_eq_Ioo, zero_sub, zero_add]

/-- Exact topological support `Icc (-ε) ε` of `timeMollifyKernel`. -/
theorem tsupport_timeMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    tsupport (timeMollifyKernel ε hε) = Icc (-ε) ε := by
  rw [timeMollifyKernel_eq_normed, (timeMollifyBump ε hε).tsupport_normed_eq, rOut_timeMollifyBump,
    Real.closedBall_eq_Icc, zero_sub, zero_add]

end TimeMollifierKernel

/-! ### Time mollification of Banach-valued maps on `(0, T)` -/

section TimeMollify

/-- Symmetric time mollification `v^ε(t) = ∫_{(0, T)} ρ_ε(t - τ) • v(τ) dτ` on `(0, T)`. -/
def timeMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (hε : 0 < ε) (T : ℝ) (v : ℝ → F) (t : ℝ) : F :=
  ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) • v τ

/-- Unfolding equality for `timeMollify`. -/
theorem timeMollify_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (hε : 0 < ε) (T : ℝ) (v : ℝ → F) (t : ℝ) :
    timeMollify ε hε T v t = ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) • v τ := by
  rw [timeMollify]

/-- Identification of `timeMollify` with convolution against `1_{(0, T)} v`. -/
theorem timeMollify_eq_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (hε : 0 < ε) (T : ℝ) (v : ℝ → F) (t : ℝ) :
    timeMollify ε hε T v t =
      (timeMollifyKernel ε hε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ioo 0 T).indicator v)) t := by
  rw [timeMollify_def, convolution_eq_swap, ← integral_indicator measurableSet_Ioo]
  congr 1
  ext τ
  simp only [ContinuousLinearMap.lsmul_apply, indicator_smul]

/-- For `v ∈ L¹(0, T; F)`, the mollification integrand `τ ↦ ρ_ε(t - τ) • v τ` is integrable on
`(0, T)`. -/
theorem integrable_timeMollifyKernel_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε T : ℝ} (hε : 0 < ε) {v : ℝ → F} (hv : IntegrableOn v (Ioo 0 T)) (t : ℝ) :
    Integrable (fun τ ↦ timeMollifyKernel ε hε (t - τ) • v τ) (volume.restrict (Ioo 0 T)) := by
  obtain ⟨M, hM⟩ := (continuous_timeMollifyKernel hε).norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_timeMollifyKernel hε).norm
  refine (hv.norm.const_mul M).mono'
    (((continuous_timeMollifyKernel hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (.of_forall fun τ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM ⟨t - τ, rfl⟩) (norm_nonneg _)

/-- Time mollification of the zero map is zero. -/
@[simp]
theorem timeMollify_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (hε : 0 < ε) (T t : ℝ) :
    timeMollify ε hε T (0 : ℝ → F) t = 0 := by
  simp [timeMollify_def]

/-- Time mollification commutes with scalar multiplication. -/
theorem timeMollify_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (hε : 0 < ε) (T c : ℝ) (v : ℝ → F) (t : ℝ) :
    timeMollify ε hε T (fun τ ↦ c • v τ) t = c • timeMollify ε hε T v t := by
  simp only [timeMollify_def, smul_comm _ c, integral_smul]

/-- Time mollification preserves addition for `L¹(0, T; F)` functions. -/
theorem timeMollify_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε T : ℝ} (hε : 0 < ε) {u v : ℝ → F} (hu : IntegrableOn u (Ioo 0 T))
    (hv : IntegrableOn v (Ioo 0 T)) (t : ℝ) :
    timeMollify ε hε T (u + v) t = timeMollify ε hε T u t + timeMollify ε hε T v t := by
  simp only [timeMollify_def, Pi.add_apply, smul_add]
  exact integral_add (integrable_timeMollifyKernel_smul hε hu t)
    (integrable_timeMollifyKernel_smul hε hv t)

/-- Time mollification preserves subtraction for `L¹(0, T; F)` functions. -/
theorem timeMollify_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε T : ℝ} (hε : 0 < ε) {u v : ℝ → F} (hu : IntegrableOn u (Ioo 0 T))
    (hv : IntegrableOn v (Ioo 0 T)) (t : ℝ) :
    timeMollify ε hε T (u - v) t = timeMollify ε hε T u t - timeMollify ε hε T v t := by
  simp only [timeMollify_def, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_timeMollifyKernel_smul hε hu t)
    (integrable_timeMollifyKernel_smul hε hv t)

/-- Time mollification commutes with any continuous linear map `L : F →L[ℝ] G` on `L¹(0, T; F)`
functions. -/
theorem timeMollify_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) {ε T : ℝ} (hε : 0 < ε) {v : ℝ → F} (hv : IntegrableOn v (Ioo 0 T))
    (t : ℝ) :
    timeMollify ε hε T (fun τ ↦ L (v τ)) t = L (timeMollify ε hε T v t) := by
  rw [timeMollify_def, timeMollify_def,
    ← L.integral_comp_comm (integrable_timeMollifyKernel_smul hε hv t)]
  simp only [map_smul]

/-- Time mollification commutes with `TauCeti.W1p.value`. -/
theorem timeMollify_value_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε T : ℝ} (hε : 0 < ε)
    {u : ℝ → W1p μ Ω p} (hu : IntegrableOn u (Ioo 0 T)) (t : ℝ) :
    W1p.value (timeMollify ε hε T u t) =
      timeMollify ε hε T (fun τ ↦ W1p.value (u τ)) t := by
  simp only [← W1p.valueL_apply]
  exact (timeMollify_clm_comp (W1p.valueL (mu := μ) (Omega := Ω) (p := p)) hε hu t).symm

/-- Time mollification commutes with `TauCeti.W1p.gradient`. -/
theorem timeMollify_gradient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε T : ℝ} (hε : 0 < ε)
    {u : ℝ → W1p μ Ω p} (hu : IntegrableOn u (Ioo 0 T)) (t : ℝ) :
    W1p.gradient (timeMollify ε hε T u t) =
      timeMollify ε hε T (fun τ ↦ W1p.gradient (u τ)) t := by
  simp only [← W1p.gradientL_apply]
  exact (timeMollify_clm_comp (W1p.gradientL (mu := μ) (Omega := Ω) (p := p)) hε hu t).symm

/-- Time mollification commutes with inner pairing against a fixed vector `w : H`. -/
theorem timeMollify_inner_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (w : H) {ε T : ℝ} (hε : 0 < ε) {v : ℝ → H}
    (hv : IntegrableOn v (Ioo 0 T)) (t : ℝ) :
    timeMollify ε hε T (fun τ ↦ ⟪w, v τ⟫_ℝ) t = ⟪w, timeMollify ε hε T v t⟫_ℝ := by
  simpa only [innerSL_apply_apply] using timeMollify_clm_comp (innerSL ℝ w) hε hv t

/-- Time mollification reproduces constant functions on `[σ, T - σ]` whenever `ε ≤ σ`. -/
theorem timeMollify_const_of_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ε σ T : ℝ} (hε : 0 < ε) (hεσ : ε ≤ σ) (c : F)
    {t : ℝ} (ht : t ∈ Icc σ (T - σ)) :
    timeMollify ε hε T (fun _ ↦ c) t = c := by
  rw [timeMollify_def]
  have hset : ∫ τ in Ioo 0 T, timeMollifyKernel ε hε (t - τ) • c =
      ∫ τ, timeMollifyKernel ε hε (t - τ) • c := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ ?_
    have hge : ε ≤ |t - τ| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hτ
      rcases hτ with hle | hge
      · exact (hεσ.trans (by linarith [ht.1] : σ ≤ t - τ)).trans (le_abs_self _)
      · exact (hεσ.trans (by linarith [ht.2] : σ ≤ -(t - τ))).trans (neg_le_abs _)
    rw [timeMollifyKernel_eq_zero_of_abs_ge hε hge, zero_smul]
  rw [hset, integral_sub_left_eq_self (fun s ↦ timeMollifyKernel ε hε s • c) volume t,
    integral_smul_const, integral_timeMollifyKernel hε, one_smul]

/-- If `v` vanishes on `(0, T) \ [σ, T - σ]`, then `timeMollify ε hε T v` vanishes outside
`(σ - ε, T - σ + ε)`. -/
theorem timeMollify_eq_zero_of_notMem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε σ T : ℝ} (hε : 0 < ε) {v : ℝ → F}
    (hv : ∀ τ ∈ Ioo 0 T, τ ∉ Icc σ (T - σ) → v τ = 0)
    {t : ℝ} (ht : t ∉ Ioo (σ - ε) (T - σ + ε)) :
    timeMollify ε hε T v t = 0 := by
  rw [timeMollify_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
  by_cases hmem : τ ∈ Icc σ (T - σ)
  · have hge : ε ≤ |t - τ| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with hle | hge
      · exact (by linarith [hmem.1] : ε ≤ -(t - τ)).trans (neg_le_abs _)
      · exact (by linarith [hmem.2] : ε ≤ t - τ).trans (le_abs_self _)
    rw [timeMollifyKernel_eq_zero_of_abs_ge hε hge, zero_smul]
  · rw [hv τ hτ hmem, smul_zero]

/-- If `v` vanishes on `(0, T) \ [σ, T - σ]`, the topological support of `timeMollify ε hε T v`
is contained in `[σ - ε, T - σ + ε]`. -/
theorem tsupport_timeMollify_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε σ T : ℝ} (hε : 0 < ε) {v : ℝ → F}
    (hv : ∀ τ ∈ Ioo 0 T, τ ∉ Icc σ (T - σ) → v τ = 0) :
    tsupport (timeMollify ε hε T v) ⊆ Icc (σ - ε) (T - σ + ε) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hmem
  exact ht (timeMollify_eq_zero_of_notMem hε hv fun h ↦ hmem (Ioo_subset_Icc_self h))

/-- If `v` vanishes on `(0, T) \ [σ, T - σ]`, then `timeMollify ε hε T v` has compact support. -/
theorem hasCompactSupport_timeMollify_of_vanish {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ε σ T : ℝ} (hε : 0 < ε) {v : ℝ → F}
    (hv : ∀ τ ∈ Ioo 0 T, τ ∉ Icc σ (T - σ) → v τ = 0) :
    HasCompactSupport (timeMollify ε hε T v) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_timeMollify_subset hε hv))

/-- When `ε < σ` and `v` vanishes on `(0, T) \ [σ, T - σ]`, the topological support of
`timeMollify ε hε T v` is contained in `(0, T)`. -/
theorem tsupport_timeMollify_subset_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε σ T : ℝ} (hε : 0 < ε) (hεσ : ε < σ) {v : ℝ → F}
    (hv : ∀ τ ∈ Ioo 0 T, τ ∉ Icc σ (T - σ) → v τ = 0) :
    tsupport (timeMollify ε hε T v) ⊆ Ioo 0 T :=
  (tsupport_timeMollify_subset hε hv).trans fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Smoothness (`C^∞`) of `timeMollify ε hε T v` on `ℝ` for `v ∈ L¹(0, T; F)`. -/
theorem contDiff_timeMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε T : ℝ} (hε : 0 < ε) {v : ℝ → F} (hv : IntegrableOn v (Ioo 0 T)) :
    ContDiff ℝ (⊤ : ℕ∞) (timeMollify ε hε T v) := by
  have heq : timeMollify ε hε T v =
      timeMollifyKernel ε hε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ioo 0 T).indicator v) :=
    funext (timeMollify_eq_convolution ε hε T v)
  rw [heq]
  exact (hasCompactSupport_timeMollifyKernel hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_timeMollifyKernel hε)
    (hv.integrable_indicator measurableSet_Ioo).locallyIntegrable

/-- Continuity of `timeMollify ε hε T v` on `ℝ` for `v ∈ L¹(0, T; F)`. -/
theorem continuous_timeMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε T : ℝ} (hε : 0 < ε) {v : ℝ → F} (hv : IntegrableOn v (Ioo 0 T)) :
    Continuous (timeMollify ε hε T v) :=
  (contDiff_timeMollify hε hv).continuous

/-- `Lᵖ` contraction of time mollification on `ℝ` for `1 ≤ p < ∞`. -/
theorem eLpNorm_timeMollify_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ε T : ℝ} (hε : 0 < ε)
    {v : ℝ → F} (hv : MemLp v p (volume.restrict (Ioo 0 T))) :
    eLpNorm (timeMollify ε hε T v) p volume ≤ eLpNorm v p (volume.restrict (Ioo 0 T)) := by
  have heq : timeMollify ε hε T v =
      timeMollifyKernel ε hε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((Ioo 0 T).indicator v) :=
    funext (timeMollify_eq_convolution ε hε T v)
  have hmem : MemLp ((Ioo 0 T).indicator v) p volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact hv
  rw [heq]
  exact (eLpNorm_normed_convolution_le hp (timeMollifyBump ε hε) hmem).trans_eq
    (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet)

/-- `Lᵖ` contraction of time mollification restricted to `(0, T)` for `1 ≤ p < ∞`. -/
theorem eLpNorm_timeMollify_restrict_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ε T : ℝ} (hε : 0 < ε)
    {v : ℝ → F} (hv : MemLp v p (volume.restrict (Ioo 0 T))) :
    eLpNorm (timeMollify ε hε T v) p (volume.restrict (Ioo 0 T)) ≤
      eLpNorm v p (volume.restrict (Ioo 0 T)) :=
  (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_timeMollify_le hp hε hv)

/-- Time mollification maps `Lᵖ(0, T; F)` into `Lᵖ(ℝ; F)` for `1 ≤ p < ∞`. -/
theorem memLp_timeMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ε T : ℝ} (hε : 0 < ε)
    {v : ℝ → F} (hv : MemLp v p (volume.restrict (Ioo 0 T))) :
    MemLp (timeMollify ε hε T v) p volume :=
  (eLpNorm_timeMollify_le hp hε hv).trans_lt hv

/-- Time mollification maps `Lᵖ(0, T; F)` into `Lᵖ(0, T; F)` for `1 ≤ p < ∞`. -/
theorem memLp_timeMollify_restrict {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ε T : ℝ} (hε : 0 < ε)
    {v : ℝ → F} (hv : MemLp v p (volume.restrict (Ioo 0 T))) :
    MemLp (timeMollify ε hε T v) p (volume.restrict (Ioo 0 T)) :=
  (memLp_timeMollify hp hε hv).restrict (Ioo 0 T)

private def timeMollifyBumpFamily (ε : ℝ) : ContDiffBump (0 : ℝ) :=
  if hε : 0 < ε then timeMollifyBump ε hε else timeMollifyBump 1 zero_lt_one

/-- `Lᵖ(0, T; F)` convergence of time mollification as `ε → 0⁺` for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_timeMollify_sub_of_memLp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {T : ℝ}
    {v : ℝ → F} (hv : MemLp v p (volume.restrict (Ioo 0 T))) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        eLpNorm (timeMollify ε hε T v - v) p (volume.restrict (Ioo 0 T)) else 0)
      (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → F := (Ioo 0 T).indicator v
  have hf : MemLp f p volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact hv
  have hrOut : Tendsto (fun ε ↦ (timeMollifyBumpFamily ε).rOut) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [timeMollifyBumpFamily, hε]
  have hconv := tendsto_eLpNorm_normed_convolution_sub hp hrOut hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    (.of_forall fun ε ↦ by split_ifs <;> exact zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [dite_eq_left hε]
  have heq_bump : timeMollifyBumpFamily ε = timeMollifyBump ε hε := by
    simp [timeMollifyBumpFamily, hε]
  have hae : timeMollify ε hε T v - v =ᵐ[volume.restrict (Ioo 0 T)]
      ((timeMollifyBumpFamily ε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f) := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ ?_)
    simp only [Pi.sub_apply, heq_bump, timeMollify_eq_convolution, ← timeMollifyKernel_eq_normed]
    congr 2
    exact (indicator_of_mem ht v).symm
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- `L²(0, T; F)` convergence of time mollification as `ε → 0⁺`. -/
theorem tendsto_eLpNorm_timeMollify_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : ℝ} {v : ℝ → F} (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        eLpNorm (timeMollify ε hε T v - v) 2 (volume.restrict (Ioo 0 T)) else 0)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_timeMollify_sub_of_memLp (by simp) hv

/-- Norm convergence in `Lp F 2 (volume.restrict (Ioo 0 T))` of `timeMollify ε hε T v` to `v`. -/
theorem tendsto_norm_toLp_timeMollify_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : ℝ} {v : ℝ → F} (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        ‖(memLp_timeMollify_restrict (by simp) hε hv).toLp
            (timeMollify ε hε T v) - hv.toLp v‖ else 0)
      (𝓝[>] 0) (𝓝 0) := by
  have hreal : Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
      (eLpNorm (timeMollify ε hε T v - v) 2 (volume.restrict (Ioo 0 T))).toReal else 0)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_eLpNorm_timeMollify_sub hv)
    simpa only [ENNReal.toReal_zero] using h0.congr fun ε ↦ by
      by_cases hε : 0 < ε <;> simp [hε]
  refine hreal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [dite_eq_left hε, dite_eq_left hε, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [(memLp_timeMollify_restrict (by simp) hε hv).coeFn_toLp,
    hv.coeFn_toLp, Lp.coeFn_sub
      ((memLp_timeMollify_restrict (by simp) hε hv).toLp (timeMollify ε hε T v))
      (hv.toLp v)] with t ht1 ht2 hts
  simp only [Pi.sub_apply] at hts ⊢
  rw [hts, ht1, ht2]

/-- Convergence in `Lp F 2 (volume.restrict (Ioo 0 T))` of `timeMollify ε hε T v` to `v`. -/
theorem tendsto_toLp_timeMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : ℝ} {v : ℝ → F} (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        (memLp_timeMollify_restrict (by simp) hε hv).toLp (timeMollify ε hε T v) else 0)
      (𝓝[>] 0) (𝓝 (hv.toLp v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_norm_toLp_timeMollify_sub hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [dite_eq_left hε, dite_eq_left hε]

/-- Pointwise almost-everywhere convergence on `(0, T)` of `timeMollify ε hε T v` to `v` for
`v ∈ L¹(0, T; F)`. -/
theorem tendsto_timeMollify_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : ℝ} {v : ℝ → F} (hv : IntegrableOn v (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then timeMollify ε hε T v t else 0)
        (𝓝[>] 0) (𝓝 (v t)) := by
  let f : ℝ → F := (Ioo 0 T).indicator v
  have hf : LocallyIntegrable f volume :=
    (hv.integrable_indicator measurableSet_Ioo).locallyIntegrable
  have hrOut : Tendsto (fun ε ↦ (timeMollifyBumpFamily ε).rOut) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [timeMollifyBumpFamily, hε]
  have hratio : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (timeMollifyBumpFamily ε).rOut ≤ 2 * (timeMollifyBumpFamily ε).rIn := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [timeMollifyBumpFamily, hε]
    linarith
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hrOut
    hratio hf
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t ht htmem
  have hft : f t = v t := indicator_of_mem htmem v
  rw [hft] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have heq_bump : timeMollifyBumpFamily ε = timeMollifyBump ε hε := by
    simp [timeMollifyBumpFamily, hε]
  rw [dite_eq_left hε, heq_bump, timeMollify_eq_convolution, timeMollifyKernel_eq_normed]

end TimeMollify

end Papers.arxiv_2407_10134
