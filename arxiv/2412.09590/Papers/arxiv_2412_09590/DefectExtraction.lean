module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import PaperLib.MeasureTheory.Measure.VagueCompactness
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2412_09590.NonlocalAlignmentLimit

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Concentration Defect Extraction and Polarization Helpers

This module provides the Borel measure domination, Portmanteau interval sandwich, convective
polarization, Radon–Nikodym / `condKernel` disintegration helpers, and simultaneous subsequence
extraction of raw space-time energy/convective/pressure defect measures and the 1D nonlocal
alignment dissipation defect measure in Section 3 (`main.tex:790-801`) of `arXiv:2412.09590 (v1)`,
all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».measure_le_of_integral_le_compactlySupported`: Borel measure
  domination from nonnegative `C_c(α, ℝ)` test integrals.
- `Papers.«arxiv-2412.09590».ae_le_of_forall_compactlySupported_integral_le`: almost-everywhere
  real function inequality from nonnegative `C_c(ℝ, ℝ)` test integrals.
- `Papers.«arxiv-2412.09590».interval_sandwich_of_vague_tendsto_Ioo`: Portmanteau cumulative
  interval bounds for vague limits on `(0, T)`.
- `Papers.«arxiv-2412.09590».RawDefectExtraction`,
  `Papers.«arxiv-2412.09590».exists_raw_defect_measures`: simultaneous vague defect extraction for
  energy, polarized momentum observables, and nonlocal alignment dissipation.

## Source correspondence

- `arXiv:2412.09590 (v1)` (`main.tex`), Section 3
  (`\eqref{today9}`, `\eqref{today13}`, lines 790–801).
-/

public section

namespace Papers.arxiv_2412_09590

open CompactlySupportedContinuousMap Filter Function MeasureTheory Metric ProbabilityTheory Set
  Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal RealInnerProductSpace

/-! ### 1. Borel measure domination, support vanishing, and interval sandwich bounds -/

lemma integral_sub_fn' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x - g x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) := integral_sub hf hg

/-- If two finite Borel measures on a locally compact, second-countable Hausdorff space satisfy
`∫ x, f x ∂μ ≤ ∫ x, f x ∂ν` for every nonnegative `f : C_c(α, ℝ)`, then `μ ≤ ν`. -/
theorem measure_le_of_integral_le_compactlySupported {α : Type*} [TopologicalSpace α] [T2Space α]
    [LocallyCompactSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hle : ∀ f : C_c(α, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) :
    μ ≤ ν := by
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hK_le : ∀ ⦃K : Set α⦄, IsCompact K → μ K ≤ ν K := fun K hK ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨V, hKV, hV_open, hV_le⟩ :=
      exists_isOpen_le_add K ν (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨f0, hf1, hf2, hf3, hf4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
    let f : C_c(α, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
    have hfV : ∀ x, f x ≤ V.indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ tsupport (f : α → ℝ)
      · rw [Set.indicator_of_mem (hf3 hx), Pi.one_apply]; exact (hf4 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hfK : ∀ x, K.indicator 1 x ≤ f x := fun x ↦ by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact (hf1 hx).ge
      · rw [Set.indicator_of_notMem hx]; exact (hf4 x).1
    have hreal : μ.real K ≤ ν.real V := calc
      μ.real K = ∫ x, K.indicator 1 x ∂μ := (integral_indicator_one hK.measurableSet).symm
      _ ≤ ∫ x, f x ∂μ := integral_mono
          ((integrable_const (1 : ℝ)).indicator hK.measurableSet) f.integrable hfK
      _ ≤ ∫ x, f x ∂ν := hle f (fun x ↦ (hf4 x).1)
      _ ≤ ∫ x, V.indicator 1 x ∂ν := integral_mono f.integrable
          ((integrable_const (1 : ℝ)).indicator hV_open.measurableSet) hfV
      _ = ν.real V := integral_indicator_one hV_open.measurableSet
    have hμV : μ K ≤ ν V :=
      (ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν V)).mp hreal
    exact hμV.trans hV_le
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [hs.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ s)]
  exact iSup₂_le fun K hKs ↦ iSup_le fun hK ↦ (hK_le hK).trans (measure_mono hKs)

/-- Pointwise a.e. inequality on a finite Borel measure on `ℝ` from nonnegative `C_c(ℝ, ℝ)` test
integrals. -/
theorem ae_le_of_forall_compactlySupported_integral_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g₁ g₂ : ℝ → ℝ} (hg₁_nn : 0 ≤ᵐ[μ] g₁) (hg₂_nn : 0 ≤ᵐ[μ] g₂)
    (hg₁_int : Integrable g₁ μ) (hg₂_int : Integrable g₂ μ)
    (hle : ∀ f : C_c(ℝ, ℝ), (∀ t, 0 ≤ f t) → ∫ t, f t * g₁ t ∂μ ≤ ∫ t, f t * g₂ t ∂μ) :
    g₁ ≤ᵐ[μ] g₂ := by
  let ν₂ : Measure ℝ := μ.withDensity (fun t ↦ ENNReal.ofReal (g₂ t))
  have : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hg₂_int hg₂_nn]; exact ENNReal.ofReal_ne_top
  have hν₂_int : ∀ f : C_c(ℝ, ℝ), ∫ t, f t ∂ν₂ = ∫ t, f t * g₂ t ∂μ := fun f ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg₂_int.aemeasurable.ennreal_ofReal
      (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hg₂_nn.mono fun t ht ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm])
  have hmeas_le : μ.withDensity (fun t ↦ ENNReal.ofReal (g₁ t)) ≤ ν₂ :=
    withDensity_le_of_integral_le_compactlySupported hg₁_nn hg₁_int fun f hf ↦
      (hle f hf).trans_eq (hν₂_int f).symm
  let m₁ := hg₁_int.aestronglyMeasurable.aemeasurable
  let m₂ := hg₂_int.aestronglyMeasurable.aemeasurable
  have hae_enn : (fun t ↦ ENNReal.ofReal (g₁ t)) ≤ᵐ[μ] fun t ↦ ENNReal.ofReal (g₂ t) := by
    have hmk_le : (fun t ↦ ENNReal.ofReal (m₁.mk g₁ t)) ≤ᵐ[μ]
        fun t ↦ ENNReal.ofReal (m₂.mk g₂ t) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        (ENNReal.measurable_ofReal.comp m₁.measurable_mk) fun s hs _ ↦ ?_
      have h1 : ∫⁻ t in s, ENNReal.ofReal (m₁.mk g₁ t) ∂μ =
          (μ.withDensity (fun t ↦ ENNReal.ofReal (g₁ t))) s := by
        rw [withDensity_apply _ hs]
        exact setLIntegral_congr_fun_ae hs (m₁.ae_eq_mk.mono fun t ht _ ↦ by rw [ht])
      have h2 : ∫⁻ t in s, ENNReal.ofReal (m₂.mk g₂ t) ∂μ = ν₂ s := by
        rw [withDensity_apply _ hs]
        exact setLIntegral_congr_fun_ae hs (m₂.ae_eq_mk.mono fun t ht _ ↦ by rw [ht])
      rw [h1, h2]; exact hmeas_le s
    filter_upwards [hmk_le, m₁.ae_eq_mk, m₂.ae_eq_mk] with t h h1 h2
    rwa [h1, h2]
  filter_upwards [hae_enn, hg₂_nn] with t ht hg2
  exact (ENNReal.ofReal_le_ofReal_iff hg2).mp ht

/-- Any finite Borel measure on `ℝ` has `μ {τ} = 0` for Lebesgue-almost every `τ ∈ ℝ`. -/
theorem ae_measure_singleton_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ τ ∂(volume : Measure ℝ), μ {τ} = 0 := by
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  have hΔ : MeasurableSet Δ := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hm_ind : Measurable (Δ.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_const.indicator hΔ
  have hfn : (fun τ : ℝ ↦ μ {τ}) = fun τ ↦ ∫⁻ s, Δ.indicator 1 (τ, s) ∂μ := funext fun τ ↦ by
    have hset : (fun s : ℝ ↦ Δ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (τ, s)) = ({τ} : Set ℝ).indicator 1 :=
      funext fun s ↦ by by_cases h : τ = s <;> simp [Δ, h, eq_comm]
    rw [hset, lintegral_indicator_one (measurableSet_singleton τ)]
  have hm_fn : Measurable fun τ : ℝ ↦ μ {τ} := by
    rw [hfn]; exact hm_ind.lintegral_prod_right'
  refine (lintegral_eq_zero_iff hm_fn).mp ?_
  have hm_prod : AEMeasurable (uncurry fun τ s : ℝ ↦ Δ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (τ, s))
      ((volume : Measure ℝ).prod μ) := hm_ind.aemeasurable
  rw [hfn, lintegral_lintegral_swap hm_prod]
  have hinner : ∀ s : ℝ, ∫⁻ τ, Δ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (τ, s) ∂volume = 0 := fun s ↦ by
    have hset : (fun τ : ℝ ↦ Δ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (τ, s)) = ({s} : Set ℝ).indicator 1 :=
      funext fun τ ↦ by by_cases h : τ = s <;> simp [Δ, h]
    rw [hset, lintegral_indicator_one (measurableSet_singleton s), Real.volume_singleton]
  simp_rw [hinner, lintegral_zero]

/-- If `(μ k)` converges vaguely to a finite Borel measure `ν` and vanishes on an open set `U`,
then `ν U = 0`. -/
theorem vague_measure_open_eq_zero {α : Type*} [TopologicalSpace α] [T2Space α]
    [LocallyCompactSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : ℕ → Measure α} {ν : Measure α} [IsFiniteMeasure ν] {U : Set α} (hU : IsOpen U)
    (hzero : ∀ k, μ k U = 0)
    (hvague : ∀ f : C_c(α, ℝ), Tendsto (fun k ↦ ∫ x, f x ∂(μ k)) atTop (𝓝 (∫ x, f x ∂ν))) :
    ν U = 0 := by
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  rw [hU.measurableSet.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν U)]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_)
  obtain ⟨f0, hf1, hf2, hf3, hf4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let f : C_c(α, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
  have hfk : ∀ k, ∫ x, f x ∂(μ k) = 0 := fun k ↦ by
    refine integral_eq_zero_of_ae (ae_iff.mpr ?_)
    refine measure_mono_null (fun x hx ↦ ?_) (hzero k)
    exact hf3 (subset_tsupport (f : α → ℝ) hx)
  have hf_lim : ∫ x, f x ∂ν = 0 := by
    have ht := hvague f; simp_rw [hfk] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hfK : ∀ x, K.indicator (1 : α → ℝ) x ≤ f x := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact (hf1 hx).ge
    · rw [Set.indicator_of_notMem hx]; exact (hf4 x).1
  have hreal : ν.real K ≤ 0 := by
    rw [← hf_lim, ← integral_indicator_one hK.measurableSet]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) f.integrable hfK
  have h0 : ν.real K = 0 := le_antisymm hreal measureReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (ν K)).mp h0 |>.resolve_right (measure_ne_top ν K)).le

/-- Portmanteau interval sandwich for vague limits of finite Borel measures on `ℝ` supported in
`(0, T)`. -/
theorem interval_sandwich_of_vague_tendsto_Ioo {T : ℝ} {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hfin : ∀ k, IsFiniteMeasure (μ k)) [IsFiniteMeasure ν]
    (hsupp : ∀ k, μ k (Ioo 0 T)ᶜ = 0)
    (hvague : ∀ f : C_c(ℝ, ℝ), Tendsto (fun k ↦ ∫ t, f t ∂(μ k)) atTop (𝓝 (∫ t, f t ∂ν))) :
    ν (Iio 0) = 0 ∧
    (∀ τ ∈ Ioo 0 T,
      Filter.limsup (fun k ↦ ENNReal.ofReal ((μ k).real (Ioo 0 τ))) atTop ≤ ν (Iic τ)) ∧
    (∀ τ ∈ Ioo 0 T,
      ν (Iio τ) ≤ Filter.liminf (fun k ↦ ENNReal.ofReal ((μ k).real (Ioo 0 τ))) atTop) := by
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hIio0 : ν (Iio 0) = 0 := vague_measure_open_eq_zero isOpen_Iio
    (fun k ↦ measure_mono_null (show Iio (0 : ℝ) ⊆ (Ioo 0 T)ᶜ from fun t ht hmem ↦ by
      rw [mem_Iio] at ht; linarith [hmem.1]) (hsupp k)) hvague
  refine ⟨hIio0, fun τ _ ↦ ?_, fun τ _ ↦ ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨V, hKV, hV_open, hV_le⟩ :=
      exists_isOpen_le_add (Icc 0 τ) ν (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨f0, hf1, hf2, hf3, hf4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_Icc hV_open hKV
    let f : C_c(ℝ, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
    have hfk_le : ∀ k, (μ k).real (Ioo 0 τ) ≤ ∫ t, f t ∂(μ k) := fun k ↦ by
      have := hfin k
      rw [← integral_indicator_one measurableSet_Ioo]
      refine integral_mono ((integrable_const 1).indicator measurableSet_Ioo) f.integrable
        fun t ↦ ?_
      by_cases ht : t ∈ Ioo 0 τ
      · rw [Set.indicator_of_mem ht, Pi.one_apply]
        exact (hf1 (Ioo_subset_Icc_self ht)).symm.le
      · rw [Set.indicator_of_notMem ht]; exact (hf4 t).1
    have hfV : ∀ t, f t ≤ V.indicator (1 : ℝ → ℝ) t := fun t ↦ by
      by_cases ht : t ∈ tsupport (f : ℝ → ℝ)
      · rw [Set.indicator_of_mem (hf3 ht), Pi.one_apply]; exact (hf4 t).2
      · rw [image_eq_zero_of_notMem_tsupport ht]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have hf_le_V : ∫ t, f t ∂ν ≤ ν.real V :=
      (integral_mono f.integrable ((integrable_const 1).indicator hV_open.measurableSet) hfV
        ).trans_eq (integral_indicator_one hV_open.measurableSet)
    have htend_enn : Tendsto (fun k ↦ ENNReal.ofReal (∫ t, f t ∂(μ k))) atTop
        (𝓝 (ENNReal.ofReal (∫ t, f t ∂ν))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hvague f)
    calc Filter.limsup (fun k ↦ ENNReal.ofReal ((μ k).real (Ioo 0 τ))) atTop
        ≤ Filter.limsup (fun k ↦ ENNReal.ofReal (∫ t, f t ∂(μ k))) atTop :=
          limsup_le_limsup (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (hfk_le k))
      _ = ENNReal.ofReal (∫ t, f t ∂ν) := htend_enn.limsup_eq
      _ ≤ ENNReal.ofReal (ν.real V) := ENNReal.ofReal_le_ofReal hf_le_V
      _ = ν V := ENNReal.ofReal_toReal (measure_ne_top ν V)
      _ ≤ ν (Icc 0 τ) + ↑ε := hV_le
      _ ≤ ν (Iic τ) + ↑ε := add_le_add_left (measure_mono Icc_subset_Iic_self) _
  · rw [(isOpen_Iio (a := τ)).measurableSet.measure_eq_iSup_isCompact_of_ne_top
      (measure_ne_top ν (Iio τ))]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨f0, hf1, hf2, hf3, hf4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_Iio hKU
    let f : C_c(ℝ, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
    have hfk_le : ∀ k, ∫ t, f t ∂(μ k) ≤ (μ k).real (Ioo 0 τ) := fun k ↦ by
      have := hfin k
      rw [← integral_indicator_one measurableSet_Ioo]
      refine integral_mono_ae f.integrable ((integrable_const 1).indicator measurableSet_Ioo) ?_
      filter_upwards [show ∀ᵐ t ∂(μ k), t ∈ Ioo 0 T by rw [ae_iff]; exact hsupp k] with t htT
      by_cases ht : t ∈ tsupport (f : ℝ → ℝ)
      · have hmem_τ : t ∈ Ioo 0 τ := ⟨htT.1, hf3 ht⟩
        rw [Set.indicator_of_mem hmem_τ, Pi.one_apply]; exact (hf4 t).2
      · rw [image_eq_zero_of_notMem_tsupport ht]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have hfK : ∀ t, K.indicator (1 : ℝ → ℝ) t ≤ f t := fun t ↦ by
      by_cases ht : t ∈ K
      · rw [Set.indicator_of_mem ht, Pi.one_apply]; exact (hf1 ht).ge
      · rw [Set.indicator_of_notMem ht]; exact (hf4 t).1
    have hK_le_f : ν.real K ≤ ∫ t, f t ∂ν :=
      (integral_indicator_one hK.measurableSet).symm.trans_le
        (integral_mono ((integrable_const 1).indicator hK.measurableSet) f.integrable hfK)
    have htend_enn : Tendsto (fun k ↦ ENNReal.ofReal (∫ t, f t ∂(μ k))) atTop
        (𝓝 (ENNReal.ofReal (∫ t, f t ∂ν))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hvague f)
    calc ν K = ENNReal.ofReal (ν.real K) := (ENNReal.ofReal_toReal (measure_ne_top ν K)).symm
      _ ≤ ENNReal.ofReal (∫ t, f t ∂ν) := ENNReal.ofReal_le_ofReal hK_le_f
      _ = Filter.liminf (fun k ↦ ENNReal.ofReal (∫ t, f t ∂(μ k))) atTop :=
          htend_enn.liminf_eq.symm
      _ ≤ Filter.liminf (fun k ↦ ENNReal.ofReal ((μ k).real (Ioo 0 τ))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (hfk_le k))

/-! ### 2. Polarized convective and pressure defect observables -/

/-- Index type for pressure (`none`) and polarized convective (`some (b, i, j)`) defect
observables. -/
abbrev DefectIdx (d : ℕ) := Option (Bool × Fin d × Fin d)

/-- Nonnegative continuous state-space defect observable indexed by `DefectIdx d`. -/
@[expose] noncomputable def defectObs {d : ℕ} (γ : ℝ) : DefectIdx d → StateSpace d → ℝ
  | none => fun z ↦ pressure γ (stateDensity z)
  | some (true, i, j) =>
      fun z ↦ (1 / 4 : ℝ) * stateDensity z * (stateVel z i + stateVel z j) ^ 2
  | some (false, i, j) =>
      fun z ↦ (1 / 4 : ℝ) * stateDensity z * (stateVel z i - stateVel z j) ^ 2

/-- Energy-domination constant for `defectObs γ idx`. -/
@[expose] def defectDomConst {d : ℕ} (γ : ℝ) : DefectIdx d → ℝ
  | none => γ - 1
  | some _ => 2

lemma defectDomConst_nonneg {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ) (idx : DefectIdx d) :
    0 ≤ defectDomConst γ idx := by
  cases idx with
  | none => dsimp [defectDomConst]; linarith
  | some _ => dsimp [defectDomConst]; positivity

lemma continuous_defectObs {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ) (idx : DefectIdx d) :
    Continuous (defectObs γ idx) := by
  cases idx with
  | none =>
      dsimp only [defectObs]
      rw [funext fun z ↦ pressure_def γ (stateDensity z)]
      exact ((continuous_stateDensity d).abs.rpow_const fun _ ↦ Or.inr (by linarith))
  | some b =>
      rcases b with ⟨_ | _, i, j⟩
      · dsimp only [defectObs]
        exact (continuous_const.mul (continuous_stateDensity d)).mul
          ((((EuclideanSpace.proj i).continuous.comp (continuous_stateVel d)).sub
            ((EuclideanSpace.proj j).continuous.comp (continuous_stateVel d))).pow 2)
      · dsimp only [defectObs]
        exact (continuous_const.mul (continuous_stateDensity d)).mul
          ((((EuclideanSpace.proj i).continuous.comp (continuous_stateVel d)).add
            ((EuclideanSpace.proj j).continuous.comp (continuous_stateVel d))).pow 2)

lemma defectObs_nonneg {d : ℕ} {γ : ℝ} (idx : DefectIdx d) (z : StateSpace d) :
    0 ≤ defectObs γ idx z := by
  cases idx with
  | none => exact pressure_nonneg γ (stateDensity z)
  | some b =>
      rcases b with ⟨_ | _, _, _⟩ <;>
        exact mul_nonneg (mul_nonneg (by positivity) (stateDensity_nonneg z)) (sq_nonneg _)

lemma defectObs_le_energyIntegrand {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ) (idx : DefectIdx d)
    (z : StateSpace d) :
    defectObs γ idx z ≤ defectDomConst γ idx * energyIntegrand γ z := by
  have hs := stateDensity_nonneg z
  have hP0 := pressurePotential_nonneg (γ := γ) (by linarith) (stateDensity z)
  cases idx with
  | none =>
      dsimp only [defectObs, defectDomConst]
      rw [energyIntegrand_def, pressurePotential_eq_pressure_div]
      have hγ1 : 0 < γ - 1 := by linarith
      have hp_eq : (γ - 1) * (pressure γ (stateDensity z) / (γ - 1)) =
          pressure γ (stateDensity z) := mul_div_cancel₀ _ hγ1.ne'
      have hkin : 0 ≤ (γ - 1) * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) := by positivity
      linarith
  | some b =>
      have hv_coord : ∀ k : Fin d, (stateVel z k) ^ 2 ≤ ‖stateVel z‖ ^ 2 := fun k ↦ by
        have h1 := PiLp.norm_apply_le (stateVel z) k
        simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      rcases b with ⟨_ | _, i, j⟩
      · dsimp only [defectObs, defectDomConst]
        have hsq : (stateVel z i - stateVel z j) ^ 2 ≤ 4 * ‖stateVel z‖ ^ 2 := by
          have hi := hv_coord i; have hj := hv_coord j
          nlinarith [sq_nonneg (stateVel z i + stateVel z j)]
        rw [energyIntegrand_def]; nlinarith
      · dsimp only [defectObs, defectDomConst]
        have hsq : (stateVel z i + stateVel z j) ^ 2 ≤ 4 * ‖stateVel z‖ ^ 2 := by
          have hi := hv_coord i; have hj := hv_coord j
          nlinarith [sq_nonneg (stateVel z i - stateVel z j)]
        rw [energyIntegrand_def]; nlinarith

lemma convective_pressure_polarization {d : ℕ} {γ : ℝ}
    (φ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (x : PeriodicTorus d) (z : StateSpace d) :
    stateDensity z * ⟪torusConvDeriv φ x (stateVel z), stateVel z⟫ +
        pressure γ (stateDensity z) * torusDiv φ x =
      ∑ i : Fin d, ∑ j : Fin d,
        (defectObs γ (some (true, i, j)) z - defectObs γ (some (false, i, j)) z +
          if i = j then defectObs γ none z else 0) * torusPartDeriv j φ x i := by
  have hconv : stateDensity z * ⟪torusConvDeriv φ x (stateVel z), stateVel z⟫ =
      ∑ i : Fin d, ∑ j : Fin d,
        (defectObs γ (some (true, i, j)) z - defectObs γ (some (false, i, j)) z) *
          torusPartDeriv j φ x i := by
    rw [torusConvDeriv_def, sum_inner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [defectObs]; ring
  have hdiv : pressure γ (stateDensity z) * torusDiv φ x =
      ∑ i : Fin d, ∑ j : Fin d,
        (if i = j then defectObs γ none z else 0) * torusPartDeriv j φ x i := by
    rw [torusDiv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_j : (∑ j : Fin d, (if i = j then defectObs γ none z else 0) *
        torusPartDeriv j φ x i) = defectObs γ none z * torusPartDeriv i φ x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_j]; rfl
  rw [hconv, hdiv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 3. Clamp extension on `[0, T]`, product test functions, and disintegration -/

/-- Projection of `ℝ` onto `[0, T]`. -/
@[expose] def clampT (T t : ℝ) : ℝ := max 0 (min T t)

lemma continuous_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clampT_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampT T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

lemma clampT_of_mem_Icc {T t : ℝ} (ht : t ∈ Icc 0 T) : clampT T t = t := by
  dsimp only [clampT]; rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Compactly supported product test function `(t, x) ↦ g t * H (t, x)` on `ℝ × PeriodicTorus d`. -/
@[expose] def mkProdCc {d : ℕ} (g : C_c(ℝ, ℝ)) (H : ℝ × PeriodicTorus d → ℝ)
    (hH : Continuous H) : C_c(ℝ × PeriodicTorus d, ℝ) :=
  ⟨⟨fun q ↦ g q.1 * H q, (g.continuous.comp continuous_fst).mul hH⟩,
    HasCompactSupport.of_support_subset_isCompact (g.hasCompactSupport.prod isCompact_univ)
      fun _ hq ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hq), mem_univ _⟩⟩

@[simp] lemma mkProdCc_apply {d : ℕ} (g : C_c(ℝ, ℝ)) (H : ℝ × PeriodicTorus d → ℝ)
    (hH : Continuous H) (q : ℝ × PeriodicTorus d) :
    mkProdCc g H hH q = g q.1 * H q := by rfl

lemma rnDeriv_toReal_le_of_fst_le {d : ℕ} {σ σ_E : Measure (ℝ × PeriodicTorus d)}
    [IsFiniteMeasure σ] [IsFiniteMeasure σ_E] {C : ℝ} (hC0 : 0 ≤ C)
    (hσ : σ ≤ ENNReal.ofReal C • σ_E) (hE_ac : σ_E.fst ≪ volume) :
    σ.fst ≪ volume ∧
    ∀ᵐ t ∂(volume : Measure ℝ),
      (σ.fst.rnDeriv volume t).toReal ≤ C * (σ_E.fst.rnDeriv volume t).toReal := by
  have hfst_le : ∀ s : Set ℝ, MeasurableSet s → σ.fst s ≤ ENNReal.ofReal C * σ_E.fst s :=
    fun s hs ↦ by
      rw [Measure.fst_apply hs, Measure.fst_apply hs]
      exact (hσ (Prod.fst ⁻¹' s)).trans_eq (by simp)
  have hσ_ac : σ.fst ≪ volume := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦
    nonpos_iff_eq_zero.mp ((hfst_le s hs).trans_eq (by rw [hE_ac h0, mul_zero]))
  refine ⟨hσ_ac, ?_⟩
  have hrn_le : σ.fst.rnDeriv volume ≤ᵐ[volume]
      fun t ↦ ENNReal.ofReal C * σ_E.fst.rnDeriv volume t := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (σ.fst.measurable_rnDeriv volume) fun s hs _ ↦ ?_
    calc ∫⁻ t in s, σ.fst.rnDeriv volume t ∂volume
        ≤ σ.fst s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ ENNReal.ofReal C * σ_E.fst s := hfst_le s hs
      _ = ENNReal.ofReal C * ∫⁻ t in s, σ_E.fst.rnDeriv volume t ∂volume := by
          rw [Measure.setLIntegral_rnDeriv hE_ac s]
      _ = ∫⁻ t in s, ENNReal.ofReal C * σ_E.fst.rnDeriv volume t ∂volume :=
          (lintegral_const_mul _ (σ_E.fst.measurable_rnDeriv volume)).symm
  filter_upwards [hrn_le, σ.fst.rnDeriv_ne_top volume, σ_E.fst.rnDeriv_ne_top volume]
    with t hle _ ht2
  have htop : ENNReal.ofReal C * σ_E.fst.rnDeriv volume t ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht2
  exact (ENNReal.toReal_mono htop hle).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0])

lemma disintegrate_dominated_measure {d : ℕ} {T : ℝ}
    {σ σ_E : Measure (ℝ × PeriodicTorus d)} [IsFiniteMeasure σ] [IsFiniteMeasure σ_E]
    {C : ℝ} (hC0 : 0 ≤ C) (hσ : σ ≤ ENNReal.ofReal C • σ_E)
    (hE_supp : σ_E.fst (Ioo 0 T)ᶜ = 0) (hE_ac : σ_E.fst ≪ volume) :
    let w : ℝ → ℝ := fun t ↦ (σ.fst.rnDeriv volume t).toReal
    let ν_t : ℝ → Measure (PeriodicTorus d) :=
      fun t ↦ ENNReal.ofReal (w t) • (σ.condKernel t)
    Measurable w ∧
    (∀ t, 0 ≤ w t) ∧
    (∀ t, IsFiniteMeasure (ν_t t)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ),
      w t ≤ C * (σ_E.fst.rnDeriv volume t).toReal) ∧
    (∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo 0 T → w t = 0) ∧
    (∀ (H : ℝ × PeriodicTorus d → ℝ) (hH : Continuous H),
      StronglyMeasurable (fun t : ℝ ↦ ∫ x, H (t, x) ∂(ν_t t)) ∧
      (∀ (t : ℝ) {M : ℝ}, 0 ≤ M → (∀ x, |H (t, x)| ≤ M) →
        |∫ x, H (t, x) ∂(ν_t t)| ≤ w t * M) ∧
      ∀ g : C_c(ℝ, ℝ),
        ∫ q, mkProdCc g H hH q ∂σ =
          ∫ t in Ioo 0 T, g t * ∫ x, H (t, x) ∂(ν_t t)) := by
  let w : ℝ → ℝ := fun t ↦ (σ.fst.rnDeriv volume t).toReal
  let ν_t : ℝ → Measure (PeriodicTorus d) :=
    fun t ↦ ENNReal.ofReal (w t) • (σ.condKernel t)
  have hw_m : Measurable w := (σ.fst.measurable_rnDeriv volume).ennreal_toReal
  have hw_nn : ∀ t, 0 ≤ w t := fun _ ↦ ENNReal.toReal_nonneg
  obtain ⟨hσ_ac, hw_le⟩ := rnDeriv_toReal_le_of_fst_le hC0 hσ hE_ac
  have hσ_supp : σ.fst (Ioo 0 T)ᶜ = 0 := by
    have h1 := σ.fst_apply (s := (Ioo 0 T)ᶜ) measurableSet_Ioo.compl
    have h2 := σ_E.fst_apply (s := (Ioo 0 T)ᶜ) measurableSet_Ioo.compl
    refine nonpos_iff_eq_zero.mp ?_
    rw [h1]
    calc σ (Prod.fst ⁻¹' (Ioo 0 T)ᶜ)
        ≤ (ENNReal.ofReal C • σ_E) (Prod.fst ⁻¹' (Ioo 0 T)ᶜ) := hσ (Prod.fst ⁻¹' (Ioo 0 T)ᶜ)
      _ = ENNReal.ofReal C * σ_E.fst (Ioo 0 T)ᶜ := by rw [_root_.smul_apply, smul_eq_mul, ← h2]
      _ = 0 := by rw [hE_supp, mul_zero]
  have hw_out : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo 0 T → w t = 0 := by
    have hlint0 : ∫⁻ t in (Ioo 0 T)ᶜ, σ.fst.rnDeriv volume t ∂volume = 0 := by
      rw [Measure.setLIntegral_rnDeriv hσ_ac]; exact hσ_supp
    have hae0 : ∀ᵐ t ∂volume.restrict (Ioo 0 T)ᶜ, σ.fst.rnDeriv volume t = 0 :=
      (lintegral_eq_zero_iff (σ.fst.measurable_rnDeriv volume)).mp hlint0
    rw [ae_restrict_iff' measurableSet_Ioo.compl] at hae0
    exact hae0.mono fun t ht hnot ↦ by dsimp only [w]; rw [ht hnot, ENNReal.toReal_zero]
  have hfin_t : ∀ t, IsFiniteMeasure (ν_t t) := fun t ↦ by
    have := IsMarkovKernel.isProbabilityMeasure (κ := σ.condKernel) t
    dsimp only [ν_t]
    exact ⟨by simp⟩
  refine ⟨hw_m, hw_nn, hfin_t, hw_le, hw_out, fun H hH ↦ ?_⟩
  have hν_int_eq : ∀ t, ∫ x, H (t, x) ∂(ν_t t) = w t * ∫ x, H (t, x) ∂(σ.condKernel t) :=
    fun t ↦ by
      dsimp only [ν_t]
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn t)]
  have hsm_k : StronglyMeasurable (fun t : ℝ ↦ ∫ x, H (t, x) ∂(σ.condKernel t)) :=
    hH.stronglyMeasurable.integral_kernel_prod_right' (κ := σ.condKernel)
  have hsm_ν : StronglyMeasurable (fun t : ℝ ↦ ∫ x, H (t, x) ∂(ν_t t)) := by
    rw [funext hν_int_eq]; exact hw_m.stronglyMeasurable.mul hsm_k
  refine ⟨hsm_ν, fun t M _hM0 hHM ↦ ?_, fun g ↦ ?_⟩
  · rw [hν_int_eq t, abs_mul, abs_of_nonneg (hw_nn t)]
    have := IsMarkovKernel.isProbabilityMeasure (κ := σ.condKernel) t
    have hH_t_cont : Continuous (fun x ↦ H (t, x)) :=
      hH.comp (continuous_const.prodMk continuous_id)
    have hbd_k : |∫ x, H (t, x) ∂(σ.condKernel t)| ≤ M := by
      calc |∫ x, H (t, x) ∂(σ.condKernel t)|
          ≤ ∫ x, |H (t, x)| ∂(σ.condKernel t) :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ _x, M ∂(σ.condKernel t) := integral_mono
            (hH_t_cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const M) hHM
        _ = M := by simp
    exact mul_le_mul_of_nonneg_left hbd_k (hw_nn t)
  · let F := mkProdCc g H hH
    have hck := (Measure.integral_condKernel (ρ := σ) F.integrable).symm
    have hpull : ∀ t : ℝ, ∫ x, F (t, x) ∂(σ.condKernel t) =
        g t * ∫ x, H (t, x) ∂(σ.condKernel t) := fun t ↦ by
      dsimp only [F, mkProdCc_apply]; exact integral_const_mul (g t) _
    rw [hck, integral_congr_ae (Eventually.of_forall hpull),
      ← integral_toReal_rnDeriv_mul hσ_ac]
    have hcongr_vol : (fun t : ℝ ↦ (σ.fst.rnDeriv volume t).toReal *
        (g t * ∫ x, H (t, x) ∂(σ.condKernel t))) =
        fun t ↦ g t * ∫ x, H (t, x) ∂(ν_t t) := funext fun t ↦ by
      rw [hν_int_eq t]; change w t * (g t * _) = g t * (w t * _); ring
    rw [hcongr_vol]
    symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (hw_out.mono fun t ht hnot ↦ ?_)
    rw [hν_int_eq t, ht hnot, zero_mul, mul_zero]

/-! ### 4. Raw simultaneous defect extraction along a common subsequence -/

/-- Bundled raw space-time energy/observable defect measures and 1D nonlocal dissipation defect
measures extracted along a common subsequence `φ`. -/
structure RawDefectExtraction {d : ℕ} (T lam γ E₀ : ℝ)
    (ρ : ℕ → ℝ → PeriodicTorus d → ℝ)
    (u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (φ : ℕ → ℕ) (z_mk : ℕ → ℝ × PeriodicTorus d → StateSpace d)
    (σ_E : Measure (ℝ × PeriodicTorus d))
    (σ_obs : DefectIdx d → Measure (ℝ × PeriodicTorus d))
    (μ_nl_tot μ_nl : Measure ℝ) : Prop where
  z_meas : ∀ n, Measurable (z_mk n)
  z_ae : ∀ n, (fun q : ℝ × PeriodicTorus d ↦ mkState (ρ n q.1 q.2) (u n q.1 q.2)) =ᵐ[
    (volume.restrict (Ioo 0 T)).prod volume] z_mk n
  e_k_eq : ∀ n, (fun q : ℝ × PeriodicTorus d ↦ energyIntegrand γ (z_mk n q)) =ᵐ[
    (volume.restrict (Ioo 0 T)).prod volume]
    fun q ↦ (1 / 2 : ℝ) * ρ n q.1 q.2 * ‖u n q.1 q.2‖ ^ 2 + pressurePotential γ (ρ n q.1 q.2)
  e_k_int : ∀ n, Integrable (fun q ↦ energyIntegrand γ (z_mk n q))
    ((volume.restrict (Ioo 0 T)).prod volume)
  ae_e_ν : ∀ᵐ q ∂((volume.restrict (Ioo 0 T)).prod volume), Integrable (energyIntegrand γ) (ν q)
  σ_E_fin : IsFiniteMeasure σ_E
  σ_E_supp : σ_E.fst (Ioo 0 T)ᶜ = 0
  σ_E_vol_le : σ_E.fst ≤ ENNReal.ofReal (2 * E₀) • (volume : Measure ℝ)
  σ_E_ac : σ_E.fst ≪ volume
  E_tend : ∀ f : C_c(ℝ × PeriodicTorus d, ℝ),
    Tendsto (fun k ↦ ∫ q, f q * energyIntegrand γ (z_mk (φ k) q) ∂(
        (volume.restrict (Ioo 0 T)).prod volume)) atTop
      (𝓝 ((∫ q, f q * youngPairing (ν q) (energyIntegrand γ) ∂(
          (volume.restrict (Ioo 0 T)).prod volume)) + ∫ q, f q ∂σ_E))
  σ_obs_fin : ∀ idx : DefectIdx d, IsFiniteMeasure (σ_obs idx)
  σ_obs_dom : ∀ idx : DefectIdx d, σ_obs idx ≤ ENNReal.ofReal (defectDomConst γ idx) • σ_E
  obs_tend : ∀ (idx : DefectIdx d) (f : C_c(ℝ × PeriodicTorus d, ℝ)),
    Tendsto (fun k ↦ ∫ q, f q * defectObs γ idx (z_mk (φ k) q) ∂(
        (volume.restrict (Ioo 0 T)).prod volume)) atTop
      (𝓝 ((∫ q, f q * youngPairing (ν q) (defectObs γ idx) ∂(
          (volume.restrict (Ioo 0 T)).prod volume)) + ∫ q, f q ∂(σ_obs idx)))
  μ_nl_tot_fin : IsFiniteMeasure μ_nl_tot
  μ_nl_fin : IsFiniteMeasure μ_nl
  μ_nl_univ_le : μ_nl univ ≤ ENNReal.ofReal E₀
  Diss_lim_int : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) *
    ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) (volume.restrict (Ioo 0 T))
  μ_nl_decomp : μ_nl_tot = (volume.restrict (Ioo 0 T)).withDensity (fun t ↦ ENNReal.ofReal (
    (1 / 2 : ℝ) * ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2))) + μ_nl
  sand_liminf : ∀ τ ∈ Ioo 0 T,
    μ_nl_tot (Iio τ) ≤ Filter.liminf (fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
      ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ (φ k) t p.1 * ρ (φ k) t p.2 * ‖u (φ k) t p.1 - u (φ k) t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2))) atTop

/-- Simultaneously extracts the vague energy defect `σ_E`, dominated polarized defects `σ_obs`,
and 1D nonlocal alignment dissipation defect `μ_nl` along a common subsequence `φ`. -/
theorem exists_raw_defect_measures {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hnl_int : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume)
    (hnl_bd : ∀ k, (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (z_mk : ℕ → ℝ × PeriodicTorus d → StateSpace d)
      (σ_E : Measure (ℝ × PeriodicTorus d))
      (σ_obs : DefectIdx d → Measure (ℝ × PeriodicTorus d))
      (μ_nl_tot μ_nl : Measure ℝ),
      StrictMono φ ∧
      RawDefectExtraction T lam γ E₀ ρ u ν φ z_mk σ_E σ_obs μ_nl_tot μ_nl := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ_Q := inferInstance
  have : IsFiniteMeasure μ_P := inferInstance
  have hγ_gt1 : 1 < γ := by linarith
  have hγ_nn : 0 ≤ γ := by linarith
  obtain ⟨z_mk, hz_meas, hz_ae, hz_gen⟩ := hlim.young_gen_measurable
  have he_k_eq : ∀ k, (fun q : ℝ × PeriodicTorus d ↦ energyIntegrand γ (z_mk k q)) =ᵐ[μ_Q]
      fun q ↦ (1 / 2 : ℝ) * ρ k q.1 q.2 * ‖u k q.1 q.2‖ ^ 2 +
        pressurePotential γ (ρ k q.1 q.2) := fun k ↦ by
    filter_upwards [(hz_ae k).symm,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with q hq hqt
    have hnn := hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2
    rw [hq, energyIntegrand_def, stateDensity_mkState_of_nonneg hnn, stateVel_mkState]
  have he_slice_k : ∀ k, ∀ t ∈ G k,
      Integrable (fun x : PeriodicTorus d ↦
        (1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 + pressurePotential γ (ρ k t x)) volume ∧
      ∫ x : PeriodicTorus d,
        ((1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 + pressurePotential γ (ρ k t x)) ≤ 2 * E₀ := by
    intro k t htG
    obtain ⟨_, _, hργ_i, hργ_b, _, _, _, _, hkin_i, hkin_b, _, _, _, _⟩ :=
      hlim.slice_bounds k t htG
    have hnn_x : ∀ x, 0 ≤ ρ k t x :=
      fun x ↦ hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) x
    have hP_eq : (fun x ↦ pressurePotential γ (ρ k t x)) =
        fun x ↦ (1 / (γ - 1)) * ρ k t x ^ γ := funext fun x ↦ by
      rw [pressurePotential_of_nonneg (hnn_x x)]; ring
    have h1_i : Integrable (fun x ↦ (1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2) volume :=
      (hkin_i.const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have h2_i : Integrable (fun x ↦ pressurePotential γ (ρ k t x)) volume := by
      rw [hP_eq]; exact hργ_i.const_mul _
    refine ⟨int_add_fn h1_i h2_i, ?_⟩
    rw [integral_add_fn' h1_i h2_i]
    have h1_b : ∫ x, (1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 ≤ E₀ := by
      have hrew : (fun x ↦ (1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2) =
          fun x ↦ (1 / 2 : ℝ) * (ρ k t x * ‖u k t x‖ ^ 2) := funext fun _ ↦ by ring
      rw [hrew, integral_const_mul]; linarith
    have h2_b : ∫ x, pressurePotential γ (ρ k t x) ≤ E₀ := by
      have hγ1 : 0 < γ - 1 := by linarith
      rw [hP_eq, integral_const_mul]
      have hm := mul_le_mul_of_nonneg_left hργ_b (by positivity : 0 ≤ 1 / (γ - 1))
      rwa [← mul_assoc, one_div_mul_cancel hγ1.ne', one_mul] at hm
    linarith
  have he_k_int : ∀ k, Integrable (fun q ↦ energyIntegrand γ (z_mk k q)) μ_Q ∧
      ∫ q, energyIntegrand γ (z_mk k q) ∂μ_Q ≤ T * (2 * E₀) := fun k ↦ by
    have hm_e : AEStronglyMeasurable (fun q ↦ energyIntegrand γ (z_mk k q)) μ_Q :=
      ((continuous_energyIntegrand hγ_nn).measurable.comp (hz_meas k)).aestronglyMeasurable
    have hlint : ∫⁻ q, ‖energyIntegrand γ (z_mk k q)‖ₑ ∂μ_Q ≤ ENNReal.ofReal (T * (2 * E₀)) := by
      rw [lintegral_congr_ae ((he_k_eq k).mono fun _ h ↦ by dsimp only at h; rw [h]),
        lintegral_prod _ (hm_e.congr (he_k_eq k)).eNorm]
      calc ∫⁻ t, (∫⁻ x, ‖(1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 +
              pressurePotential γ (ρ k t x)‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal (2 * E₀) ∂μ_T :=
            lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
              have hnn_x : ∀ x, 0 ≤ (1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 +
                  pressurePotential γ (ρ k t x) := fun x ↦
                add_nonneg (mul_nonneg (mul_nonneg (by positivity)
                  (hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) x)) (sq_nonneg _))
                  (pressurePotential_nonneg hγ_gt1 _)
              have h1 : ∫⁻ x, ‖(1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 +
                  pressurePotential γ (ρ k t x)‖ₑ =
                  ENNReal.ofReal (∫ x, ((1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 +
                    pressurePotential γ (ρ k t x))) := by
                have hi := (ofReal_integral_eq_lintegral_ofReal (he_slice_k k t htG).1
                  (Eventually.of_forall hnn_x)).symm
                exact (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hnn_x x)).trans hi
              rw [h1]; exact ENNReal.ofReal_le_ofReal (he_slice_k k t htG).2)
        _ = ENNReal.ofReal (T * (2 * E₀)) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hint : Integrable (fun q ↦ energyIntegrand γ (z_mk k q)) μ_Q :=
      ⟨hm_e, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ T * (2 * E₀)),
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ energyIntegrand_nonneg hγ_gt1 _)]
    exact (lintegral_congr fun _ ↦
      (Real.eNorm_eq_ofReal (energyIntegrand_nonneg hγ_gt1 _)).symm).trans_le hlint
  let μ_E_seq : ℕ → Measure (ℝ × PeriodicTorus d) := fun k ↦
    μ_Q.withDensity (fun q ↦ ENNReal.ofReal (energyIntegrand γ (z_mk k q)))
  have hμE_mass : ∀ k, μ_E_seq k univ ≤ ENNReal.ofReal (T * (2 * E₀)) := fun k ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (he_k_int k).1
        (Eventually.of_forall fun _ ↦ energyIntegrand_nonneg hγ_gt1 _)]
    exact ENNReal.ofReal_le_ofReal (he_k_int k).2
  have hμE_int_cc : ∀ (k : ℕ) (f : C_c(ℝ × PeriodicTorus d, ℝ)),
      ∫ q, f q ∂(μ_E_seq k) = ∫ q, f q * energyIntegrand γ (z_mk k q) ∂μ_Q := fun k f ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (he_k_int k).1.aemeasurable.ennreal_ofReal
      (ae_of_all μ_Q fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (energyIntegrand_nonneg hγ_gt1 _), smul_eq_mul, mul_comm])
  obtain ⟨μ_E, φ₀, _, hμE_fin, _, hφ₀, hμE_vague⟩ :=
    exists_subseq_vague_tendsto μ_E_seq ENNReal.ofReal_ne_top hμE_mass
  have hlsc_E : ∀ f : C_c(ℝ × PeriodicTorus d, ℝ), (∀ q, 0 ≤ f q) →
      ∫ q, f q * youngPairing (ν q) (energyIntegrand γ) ∂μ_Q ≤ ∫ q, f q ∂μ_E := fun f hf_nn ↦ by
    have htend : Tendsto (fun k ↦ ∫ q, f q * energyIntegrand γ (z_mk (φ₀ k) q) ∂μ_Q)
        atTop (𝓝 (∫ q, f q ∂μ_E)) :=
      (hμE_vague f).congr fun k ↦ hμE_int_cc (φ₀ k) f
    have hf_le : ∀ q, f q ≤ ‖f.toBoundedContinuousFunction‖ := fun q ↦
      (le_abs_self _).trans
        (Real.norm_eq_abs _ ▸
          BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction q)
    have hint_k : ∀ k, Integrable (fun q ↦ f q * energyIntegrand γ (z_mk (φ₀ k) q)) μ_Q :=
      fun k ↦ (he_k_int (φ₀ k)).1.bdd_mul f.continuous.aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by rw [Real.norm_of_nonneg (hf_nn q)]; exact hf_le q)
    exact (youngMeasure_integral_le_of_tendsto_of_continuous_nonneg
      (fun k ↦ hz_meas (φ₀ k)) hlim.young_ν (fun g w hw ↦ (hz_gen g w hw).comp hφ₀.tendsto_atTop)
      (continuous_energyIntegrand hγ_nn) (energyIntegrand_nonneg hγ_gt1)
      f.continuous.measurable hf_nn hf_le hint_k htend).2.2
  obtain ⟨σ_E, hσE_fin, hμE_decomp, _, _, hE_tend⟩ :=
    exists_defectMeasure_of_vague_tendsto
      (Eventually.of_forall fun _ ↦ integral_nonneg (energyIntegrand_nonneg hγ_gt1))
      hlim.energy_integrable_prod hμE_vague hlsc_E
  have hE_tend' : ∀ f : C_c(ℝ × PeriodicTorus d, ℝ),
      Tendsto (fun k ↦ ∫ q, f q * energyIntegrand γ (z_mk (φ₀ k) q) ∂μ_Q) atTop
        (𝓝 ((∫ q, f q * youngPairing (ν q) (energyIntegrand γ) ∂μ_Q) + ∫ q, f q ∂σ_E)) :=
    fun f ↦ (hE_tend f).congr fun k ↦ hμE_int_cc (φ₀ k) f
  have hσE_fst_le : σ_E.fst ≤ ENNReal.ofReal (2 * E₀) • μ_T := by
    have : IsFiniteMeasure (ENNReal.ofReal (2 * E₀) • μ_T) :=
      ⟨by simp [ENNReal.mul_lt_top_iff, measure_lt_top μ_T univ]⟩
    have hμE_fst_le : μ_E.fst ≤ ENNReal.ofReal (2 * E₀) • μ_T := by
      refine measure_le_of_integral_le_compactlySupported fun f hf_nn ↦ ?_
      let F := mkProdCc (d := d) f (fun _ ↦ 1) continuous_const
      have hF_fst : ∫ t, f t ∂μ_E.fst = ∫ q, F q ∂μ_E := by
        rw [Measure.fst]
        refine (integral_map measurable_fst.aemeasurable (f := fun t : ℝ ↦ f t)
          f.continuous.aestronglyMeasurable).trans ?_
        exact integral_congr_ae (Eventually.of_forall fun q ↦ by simp [F])
      have hF_k_le : ∀ k, ∫ q, F q ∂(μ_E_seq (φ₀ k)) ≤
          ∫ t, f t ∂(ENNReal.ofReal (2 * E₀) • μ_T) := fun k ↦ by
        let n := φ₀ k
        rw [hμE_int_cc n F, integral_smul_measure, smul_eq_mul,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * E₀)]
        have hf_le : ∀ q : ℝ × PeriodicTorus d, |F q| ≤ ‖f.toBoundedContinuousFunction‖ :=
          fun q ↦ by
            simp only [F, mkProdCc_apply, mul_one]
            exact Real.norm_eq_abs _ ▸
              BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction q.1
        have hint_n : Integrable (fun q ↦ F q * energyIntegrand γ (z_mk n q)) μ_Q :=
          (he_k_int n).1.bdd_mul F.continuous.aestronglyMeasurable
            (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hf_le q)
        rw [integral_prod _ hint_n]
        have hslice_le : ∀ᵐ t ∂μ_T, ∫ x, F (t, x) * energyIntegrand γ (z_mk n (t, x)) ≤
            f t * (2 * E₀) := by
          filter_upwards [ae_mem_of_diff_null (hlim.G_null n),
            Measure.ae_ae_of_ae_prod (he_k_eq n)] with t htG ht_eq
          have hpull : (fun x ↦ F (t, x) * energyIntegrand γ (z_mk n (t, x))) =ᵐ[volume]
              fun x ↦ f t * ((1 / 2 : ℝ) * ρ n t x * ‖u n t x‖ ^ 2 +
                pressurePotential γ (ρ n t x)) :=
            ht_eq.mono fun x hx ↦ by simp only [F, mkProdCc_apply, mul_one]; rw [hx]
          rw [integral_congr_ae hpull, integral_const_mul]
          exact mul_le_mul_of_nonneg_left (he_slice_k n t htG).2 (hf_nn t)
        calc ∫ t, (∫ x, F (t, x) * energyIntegrand γ (z_mk n (t, x))) ∂μ_T
            ≤ ∫ t, f t * (2 * E₀) ∂μ_T :=
              integral_mono_ae hint_n.integral_prod_left (f.integrable.mul_const _) hslice_le
          _ = (2 * E₀) * ∫ t, f t ∂μ_T := by rw [integral_mul_const, mul_comm]
      rw [hF_fst]
      exact le_of_tendsto' (hμE_vague F) hF_k_le
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hσ_le_μE : σ_E ≤ μ_E := fun A ↦ by rw [hμE_decomp, _root_.add_apply]; exact le_add_self
    calc σ_E.fst s = σ_E (Prod.fst ⁻¹' s) := Measure.fst_apply hs
      _ ≤ μ_E (Prod.fst ⁻¹' s) := hσ_le_μE (Prod.fst ⁻¹' s)
      _ = μ_E.fst s := (Measure.fst_apply hs).symm
      _ ≤ (ENNReal.ofReal (2 * E₀) • μ_T) s := hμE_fst_le s
  have hσE_supp : σ_E.fst (Ioo 0 T)ᶜ = 0 := nonpos_iff_eq_zero.mp <|
    (hσE_fst_le (Ioo 0 T)ᶜ).trans_eq (by simp [μ_T])
  have hσE_vol_le : σ_E.fst ≤ ENNReal.ofReal (2 * E₀) • (volume : Measure ℝ) :=
    hσE_fst_le.trans fun s ↦ by
      simp only [_root_.smul_apply, smul_eq_mul, μ_T]
      exact mul_le_mul_right (Measure.restrict_le_self s) _
  have hσE_ac : σ_E.fst ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ h0 ↦
    nonpos_iff_eq_zero.mp ((hσE_vol_le s).trans_eq (by simp [h0]))
  have hae_e_ν : ∀ᵐ q ∂μ_Q, Integrable (energyIntegrand γ) (ν q) := by
    have h := hlim.energy_bdd_slice.mono fun _ ht ↦ ht.1
    have hs_meas : MeasurableSet {q : ℝ × PeriodicTorus d |
        Integrable (energyIntegrand γ) (ν q)} := by
      have hm : Measurable (fun p : (ℝ × PeriodicTorus d) × StateSpace d ↦
          ENNReal.ofReal (energyIntegrand γ p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_energyIntegrand hγ_nn).measurable.comp measurable_snd)
      have hbase : Measurable (fun q ↦ ∫⁻ z, ENNReal.ofReal (energyIntegrand γ z) ∂(ν q)) := by
        simpa only [IsYoungMeasure.toKernel_apply] using
          hm.lintegral_kernel_prod_right' (κ := hlim.young_ν.toKernel)
      have heq_set : {q : ℝ × PeriodicTorus d | Integrable (energyIntegrand γ) (ν q)} =
          {q | ∫⁻ z, ENNReal.ofReal (energyIntegrand γ z) ∂(ν q) < ⊤} := by
        ext q
        simp only [Set.mem_ofPred, Integrable,
          (continuous_energyIntegrand hγ_nn).aestronglyMeasurable, true_and, HasFiniteIntegral]
        have hcongr : ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν q) =
            ∫⁻ z, ENNReal.ofReal (energyIntegrand γ z) ∂(ν q) :=
          lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (energyIntegrand_nonneg hγ_gt1 z)
        rw [hcongr]
      rw [heq_set]
      exact measurableSet_lt hbase measurable_const
    exact (Measure.ae_prod_iff_ae_ae hs_meas).mpr h
  have hextract_one : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (idx : DefectIdx d),
      ∃ (τ : ℕ → ℕ) (σ_idx : Measure (ℝ × PeriodicTorus d)),
        StrictMono τ ∧ IsFiniteMeasure σ_idx ∧
        σ_idx ≤ ENNReal.ofReal (defectDomConst γ idx) • σ_E ∧
        ∀ f : C_c(ℝ × PeriodicTorus d, ℝ),
          Tendsto (fun k ↦ ∫ q, f q * defectObs γ idx (z_mk (φ₀ (ψ (τ k))) q) ∂μ_Q) atTop
            (𝓝 ((∫ q, f q * youngPairing (ν q) (defectObs γ idx) ∂μ_Q) +
              ∫ q, f q ∂σ_idx)) := by
    intro ψ hψ idx
    set C := defectDomConst γ idx
    have hC0 : 0 ≤ C := defectDomConst_nonneg hγ idx
    let Φ := defectObs γ idx
    have hΦ_cont : Continuous Φ := continuous_defectObs hγ idx
    have hΦ_nn : ∀ z, 0 ≤ Φ z := defectObs_nonneg idx
    have hΦ_le : ∀ z, Φ z ≤ C * energyIntegrand γ z := defectObs_le_energyIntegrand hγ idx
    have hΦ_k_int : ∀ n, Integrable (fun q ↦ Φ (z_mk n q)) μ_Q ∧
        ∫ q, Φ (z_mk n q) ∂μ_Q ≤ C * (T * (2 * E₀)) := fun n ↦ by
      have hm_Φ : AEStronglyMeasurable (fun q ↦ Φ (z_mk n q)) μ_Q :=
        (hΦ_cont.measurable.comp (hz_meas n)).aestronglyMeasurable
      have hint : Integrable (fun q ↦ Φ (z_mk n q)) μ_Q :=
        ((he_k_int n).1.const_mul C).mono' hm_Φ (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (hΦ_nn _)]; exact hΦ_le _)
      refine ⟨hint, (integral_mono hint ((he_k_int n).1.const_mul C) fun _ ↦ hΦ_le _).trans ?_⟩
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (he_k_int n).2 hC0
    have hΦ_ν_int : Integrable (fun q ↦ youngPairing (ν q) Φ) μ_Q := by
      have hsm : StronglyMeasurable (fun q ↦ youngPairing (ν q) Φ) :=
        hlim.young_ν.stronglyMeasurable_youngPairing hΦ_cont.stronglyMeasurable
      refine (hlim.energy_integrable_prod.const_mul C).mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hae_e_ν] with q hqe
      have := hlim.young_ν.isProbabilityMeasure q
      have hqΦ : Integrable Φ (ν q) := (hqe.const_mul C).mono' hΦ_cont.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hΦ_nn z)]; exact hΦ_le z)
      rw [youngPairing_apply, Real.norm_of_nonneg (integral_nonneg hΦ_nn), ← youngPairing_apply,
        ← youngPairing_const_mul]
      exact youngPairing_mono_ae hqΦ (hqe.const_mul C) (Eventually.of_forall hΦ_le)
    let μ_idx_seq : ℕ → Measure (ℝ × PeriodicTorus d) := fun k ↦
      μ_Q.withDensity (fun q ↦ ENNReal.ofReal (Φ (z_mk (φ₀ (ψ k)) q)))
    have hmass_idx : ∀ k, μ_idx_seq k univ ≤ ENNReal.ofReal (C * (T * (2 * E₀))) := fun k ↦ by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hΦ_k_int (φ₀ (ψ k))).1
          (Eventually.of_forall fun _ ↦ hΦ_nn _)]
      exact ENNReal.ofReal_le_ofReal (hΦ_k_int (φ₀ (ψ k))).2
    have hint_cc_idx : ∀ (k : ℕ) (f : C_c(ℝ × PeriodicTorus d, ℝ)),
        ∫ q, f q ∂(μ_idx_seq k) = ∫ q, f q * Φ (z_mk (φ₀ (ψ k)) q) ∂μ_Q := fun k f ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (hΦ_k_int (φ₀ (ψ k))).1.aemeasurable.ennreal_ofReal
        (ae_of_all μ_Q fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hΦ_nn _), smul_eq_mul, mul_comm])
    obtain ⟨μ_idx, τ, _, hμidx_fin, _, hτ, hμidx_vague⟩ :=
      exists_subseq_vague_tendsto μ_idx_seq ENNReal.ofReal_ne_top hmass_idx
    have hsub_mono : StrictMono (fun k ↦ φ₀ (ψ (τ k))) := hφ₀.comp (hψ.comp hτ)
    have hlsc_idx : ∀ f : C_c(ℝ × PeriodicTorus d, ℝ), (∀ q, 0 ≤ f q) →
        ∫ q, f q * youngPairing (ν q) Φ ∂μ_Q ≤ ∫ q, f q ∂μ_idx := fun f hf_nn ↦ by
      have htend : Tendsto (fun k ↦ ∫ q, f q * Φ (z_mk (φ₀ (ψ (τ k))) q) ∂μ_Q)
          atTop (𝓝 (∫ q, f q ∂μ_idx)) :=
        (hμidx_vague f).congr fun k ↦ hint_cc_idx (τ k) f
      have hf_le : ∀ q, f q ≤ ‖f.toBoundedContinuousFunction‖ := fun q ↦
        (le_abs_self _).trans
          (Real.norm_eq_abs _ ▸
            BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction q)
      have hint_k : ∀ k, Integrable (fun q ↦ f q * Φ (z_mk (φ₀ (ψ (τ k))) q)) μ_Q :=
        fun k ↦ (hΦ_k_int (φ₀ (ψ (τ k)))).1.bdd_mul f.continuous.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by rw [Real.norm_of_nonneg (hf_nn q)]; exact hf_le q)
      exact (youngMeasure_integral_le_of_tendsto_of_continuous_nonneg
        (fun k ↦ hz_meas (φ₀ (ψ (τ k)))) hlim.young_ν
        (fun g w hw ↦ (hz_gen g w hw).comp hsub_mono.tendsto_atTop)
        hΦ_cont hΦ_nn f.continuous.measurable hf_nn hf_le hint_k htend).2.2
    obtain ⟨σ_idx, hσidx_fin, _, _, _, hidx_tend⟩ :=
      exists_defectMeasure_of_vague_tendsto
        (Eventually.of_forall fun _ ↦ integral_nonneg hΦ_nn)
        hΦ_ν_int hμidx_vague hlsc_idx
    have hidx_tend' : ∀ f : C_c(ℝ × PeriodicTorus d, ℝ),
        Tendsto (fun k ↦ ∫ q, f q * Φ (z_mk (φ₀ (ψ (τ k))) q) ∂μ_Q) atTop
          (𝓝 ((∫ q, f q * youngPairing (ν q) Φ ∂μ_Q) + ∫ q, f q ∂σ_idx)) :=
      fun f ↦ (hidx_tend f).congr fun k ↦ hint_cc_idx (τ k) f
    have : IsFiniteMeasure (ENNReal.ofReal C • σ_E) :=
      ⟨by simp [ENNReal.mul_lt_top_iff, measure_lt_top σ_E univ]⟩
    have hσ_dom : σ_idx ≤ ENNReal.ofReal C • σ_E := by
      refine measure_le_of_integral_le_compactlySupported fun f hf_nn ↦ ?_
      let Ψ : StateSpace d → ℝ := fun z ↦ C * energyIntegrand γ z - Φ z
      have hΨ_cont : Continuous Ψ :=
        (continuous_const.mul (continuous_energyIntegrand hγ_nn)).sub hΦ_cont
      have hΨ_nn : ∀ z, 0 ≤ Ψ z := fun z ↦ sub_nonneg.mpr (hΦ_le z)
      have hf_le : ∀ q, f q ≤ ‖f.toBoundedContinuousFunction‖ := fun q ↦
        (le_abs_self _).trans
          (Real.norm_eq_abs _ ▸
            BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction q)
      have hf_bdd : ∀ q, ‖f q‖ ≤ ‖f.toBoundedContinuousFunction‖ := fun q ↦
        BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction q
      have hint_E_k : ∀ n, Integrable (fun q ↦ f q * energyIntegrand γ (z_mk n q)) μ_Q :=
        fun n ↦ (he_k_int n).1.bdd_mul f.continuous.aestronglyMeasurable
          (Eventually.of_forall hf_bdd)
      have hint_Φ_k : ∀ n, Integrable (fun q ↦ f q * Φ (z_mk n q)) μ_Q :=
        fun n ↦ (hΦ_k_int n).1.bdd_mul f.continuous.aestronglyMeasurable
          (Eventually.of_forall hf_bdd)
      have hint_Ψ_k : ∀ k, Integrable (fun q ↦ f q * Ψ (z_mk (φ₀ (ψ (τ k))) q)) μ_Q := fun k ↦
        (int_sub_fn ((hint_E_k (φ₀ (ψ (τ k)))).const_mul C)
          (hint_Φ_k (φ₀ (ψ (τ k))))).congr (Eventually.of_forall fun _ ↦ by
            dsimp only [Ψ]; ring)
      have htend_E_sub := (hE_tend' f).comp (hψ.comp hτ).tendsto_atTop
      have htend_Ψ : Tendsto (fun k ↦ ∫ q, f q * Ψ (z_mk (φ₀ (ψ (τ k))) q) ∂μ_Q) atTop
          (𝓝 (C * ((∫ q, f q * youngPairing (ν q) (energyIntegrand γ) ∂μ_Q) + ∫ q, f q ∂σ_E) -
            ((∫ q, f q * youngPairing (ν q) Φ ∂μ_Q) + ∫ q, f q ∂σ_idx))) := by
        refine ((htend_E_sub.const_mul C).sub (hidx_tend' f)).congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← integral_const_mul, ← integral_sub_fn'
          ((hint_E_k (φ₀ (ψ (τ k)))).const_mul C) (hint_Φ_k (φ₀ (ψ (τ k))))]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Ψ]; ring)
      have hlsc_Ψ := (youngMeasure_integral_le_of_tendsto_of_continuous_nonneg
        (fun k ↦ hz_meas (φ₀ (ψ (τ k)))) hlim.young_ν
        (fun g w hw ↦ (hz_gen g w hw).comp hsub_mono.tendsto_atTop)
        hΨ_cont hΨ_nn f.continuous.measurable hf_nn hf_le hint_Ψ_k htend_Ψ).2.2
      have hreg_eq : ∫ q, f q * youngPairing (ν q) Ψ ∂μ_Q =
          C * (∫ q, f q * youngPairing (ν q) (energyIntegrand γ) ∂μ_Q) -
            ∫ q, f q * youngPairing (ν q) Φ ∂μ_Q := by
        have hfE_i : Integrable (fun q ↦ f q * youngPairing (ν q) (energyIntegrand γ)) μ_Q :=
          hlim.energy_integrable_prod.bdd_mul f.continuous.aestronglyMeasurable
            (Eventually.of_forall hf_bdd)
        have hfΦ_i : Integrable (fun q ↦ f q * youngPairing (ν q) Φ) μ_Q :=
          hΦ_ν_int.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall hf_bdd)
        rw [← integral_const_mul, ← integral_sub_fn' (hfE_i.const_mul C) hfΦ_i]
        refine integral_congr_ae (hae_e_ν.mono fun q hqe ↦ ?_)
        dsimp only [Ψ]
        have := hlim.young_ν.isProbabilityMeasure q
        have hqΦ : Integrable Φ (ν q) := (hqe.const_mul C).mono' hΦ_cont.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hΦ_nn z)]; exact hΦ_le z)
        rw [youngPairing_sub (hqe.const_mul C) hqΦ, youngPairing_const_mul]; ring
      change ∫ q, f q * youngPairing (ν q) Ψ ∂μ_Q ≤ _ at hlsc_Ψ
      rw [hreg_eq] at hlsc_Ψ
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hC0]
      linarith
    exact ⟨τ, σ_idx, hτ, hσidx_fin, hσ_dom, hidx_tend'⟩
  have hextract_finset : ∀ S : Finset (DefectIdx d),
      ∃ (ψ : ℕ → ℕ) (σ_S : DefectIdx d → Measure (ℝ × PeriodicTorus d)),
        StrictMono ψ ∧
        ∀ idx ∈ S, IsFiniteMeasure (σ_S idx) ∧
          σ_S idx ≤ ENNReal.ofReal (defectDomConst γ idx) • σ_E ∧
          ∀ f : C_c(ℝ × PeriodicTorus d, ℝ),
            Tendsto (fun k ↦ ∫ q, f q * defectObs γ idx (z_mk (φ₀ (ψ k)) q) ∂μ_Q) atTop
              (𝓝 ((∫ q, f q * youngPairing (ν q) (defectObs γ idx) ∂μ_Q) +
                ∫ q, f q ∂(σ_S idx))) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨id, fun _ ↦ 0, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert a S ha ih =>
        obtain ⟨ψ, σ_S, hψ, hS⟩ := ih
        obtain ⟨τ, σ_a, hτ, hfin_a, hdom_a, htend_a⟩ := hextract_one ψ hψ a
        refine ⟨fun k ↦ ψ (τ k), fun idx ↦ if idx = a then σ_a else σ_S idx,
          hψ.comp hτ, fun idx hidx ↦ ?_⟩
        rcases Finset.mem_insert.mp hidx with rfl | hmem
        · simp only [↓reduceIte]; exact ⟨hfin_a, hdom_a, htend_a⟩
        · have hne : idx ≠ a := fun h ↦ ha (h ▸ hmem)
          simp only [hne, ↓reduceIte]
          obtain ⟨hf_i, hd_i, ht_i⟩ := hS idx hmem
          exact ⟨hf_i, hd_i, fun f ↦ (ht_i f).comp hτ.tendsto_atTop⟩
  obtain ⟨φ₁, σ_obs, hφ₁, hσ_obs⟩ := hextract_finset Finset.univ
  have hσ_all : ∀ idx : DefectIdx d, IsFiniteMeasure (σ_obs idx) ∧
      σ_obs idx ≤ ENNReal.ofReal (defectDomConst γ idx) • σ_E ∧
      ∀ f : C_c(ℝ × PeriodicTorus d, ℝ),
        Tendsto (fun k ↦ ∫ q, f q * defectObs γ idx (z_mk (φ₀ (φ₁ k)) q) ∂μ_Q) atTop
          (𝓝 ((∫ q, f q * youngPairing (ν q) (defectObs γ idx) ∂μ_Q) +
            ∫ q, f q ∂(σ_obs idx))) := fun idx ↦ hσ_obs idx (Finset.mem_univ idx)
  let φ₀₁ : ℕ → ℕ := fun k ↦ φ₀ (φ₁ k)
  have hφ₀₁ : StrictMono φ₀₁ := hφ₀.comp hφ₁
  let Diss_k : ℕ → ℝ → ℝ := fun n t ↦ (1 / 2 : ℝ) *
    ∫ p : PeriodicTorus d × PeriodicTorus d,
      ρ n t p.1 * ρ n t p.2 * ‖u n t p.1 - u n t p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)
  let Diss_lim : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
    ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)
  have hDk_int : ∀ n, Integrable (Diss_k n) μ_T ∧ ∫ t, Diss_k n t ∂μ_T ≤ E₀ ∧
      ∀ᵐ t ∂μ_T, 0 ≤ Diss_k n t := fun n ↦ by
    have hp_i : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ n q.1 q.2.1 * ρ n q.1 q.2.2 * ‖u n q.1 q.2.1 - u n q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
      have h := hnl_int n; rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at h
    have hi_t : Integrable (Diss_k n) μ_T := hp_i.integral_prod_left.const_mul (1 / 2 : ℝ)
    have hbd_t : ∫ t, Diss_k n t ∂μ_T ≤ E₀ := by
      dsimp only [Diss_k]; rw [integral_const_mul, ← integral_prod _ hp_i]
      have h := hnl_bd n; rwa [volume_restrict_Ioo_prod_univ] at h
    have hnn_t : ∀ᵐ t ∂μ_T, 0 ≤ Diss_k n t := (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      mul_nonneg (by positivity) (integral_nonneg fun p ↦
        mul_nonneg (mul_nonneg (mul_nonneg
          (hlim.ρ_nonneg n t (Ioo_subset_Icc_self ht) p.1)
          (hlim.ρ_nonneg n t (Ioo_subset_Icc_self ht) p.2)) (sq_nonneg _))
          (periodicFracKernel_nonneg lam _))
    exact ⟨hi_t, hbd_t, hnn_t⟩
  obtain ⟨hF_lim_on, _⟩ := nonlocal_dissipation_limit_integrable hT hlam0 hlam1 hγ hE₀ hlim
    hnl_int hnl_bd
  have hDlim_int : Integrable Diss_lim μ_T := by
    have hP : Integrable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) μ_P := by
      rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hF_lim_on
    exact hP.integral_prod_left.const_mul (1 / 2 : ℝ)
  have hDlim_nn : ∀ t, 0 ≤ Diss_lim t := fun _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      mul_nonneg (integral_nonneg fun w ↦
        mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
        (periodicFracKernel_nonneg lam _))
  let μ_nl_seq : ℕ → Measure ℝ := fun k ↦
    μ_T.withDensity (fun t ↦ ENNReal.ofReal (Diss_k (φ₀₁ k) t))
  have hμnl_mass : ∀ k, μ_nl_seq k univ ≤ ENNReal.ofReal E₀ := fun k ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hDk_int (φ₀₁ k)).1 (hDk_int (φ₀₁ k)).2.2]
    exact ENNReal.ofReal_le_ofReal (hDk_int (φ₀₁ k)).2.1
  have hμnl_fin : ∀ k, IsFiniteMeasure (μ_nl_seq k) := fun k ↦
    ⟨(hμnl_mass k).trans_lt ENNReal.ofReal_lt_top⟩
  have hμnl_supp : ∀ k, μ_nl_seq k (Ioo 0 T)ᶜ = 0 := fun k ↦ by
    rw [withDensity_apply _ measurableSet_Ioo.compl]
    simp [μ_T, Measure.restrict_restrict measurableSet_Ioo.compl]
  have hμnl_cc : ∀ (k : ℕ) (f : C_c(ℝ, ℝ)),
      ∫ t, f t ∂(μ_nl_seq k) = ∫ t, f t * Diss_k (φ₀₁ k) t ∂μ_T := fun k f ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (hDk_int (φ₀₁ k)).1.aemeasurable.ennreal_ofReal
      (ae_of_all μ_T fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae ((hDk_int (φ₀₁ k)).2.2.mono fun _ ht ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm])
  obtain ⟨μ_nl_tot, φ₂, _, hμnltot_fin, hμnltot_mass, hφ₂, hμnl_vague⟩ :=
    exists_subseq_vague_tendsto μ_nl_seq ENNReal.ofReal_ne_top hμnl_mass
  let φ : ℕ → ℕ := fun k ↦ φ₀₁ (φ₂ k)
  have hφ : StrictMono φ := hφ₀₁.comp hφ₂
  have hlsc_nl : ∀ f : C_c(ℝ, ℝ), (∀ t, 0 ≤ f t) →
      ∫ t, f t * Diss_lim t ∂μ_T ≤ ∫ t, f t ∂μ_nl_tot := fun f hf_nn ↦ by
    have htend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, f t * Diss_k (φ k) t)
        atTop (𝓝 (∫ t, f t ∂μ_nl_tot)) :=
      (hμnl_vague f).congr fun k ↦ hμnl_cc (φ₂ k) f
    have hf_le : ∀ t, f t ≤ ‖f.toBoundedContinuousFunction‖ := fun t ↦
      (le_abs_self _).trans
        (Real.norm_eq_abs _ ▸
          BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction t)
    exact nonlocal_dissipation_integral_le_of_tendsto hT hlam0 hlam1 hγ hE₀ (hlim.subseq hφ)
      (fun k ↦ hnl_int (φ k)) (fun k ↦ hnl_bd (φ k)) f.continuous.measurable hf_nn hf_le htend
  obtain ⟨μ_nl, hμnl_def_fin, hμnl_decomp, _, _, _⟩ :=
    exists_defectMeasure_of_vague_tendsto (Eventually.of_forall hDlim_nn) hDlim_int
      hμnl_vague hlsc_nl
  have hμnl_univ_le : μ_nl univ ≤ ENNReal.ofReal E₀ := by
    have hle : μ_nl ≤ μ_nl_tot := fun s ↦ by rw [hμnl_decomp, _root_.add_apply]; exact le_add_self
    exact (hle univ).trans hμnltot_mass
  obtain ⟨_, _, hsand⟩ := interval_sandwich_of_vague_tendsto_Ioo
    (fun k ↦ hμnl_fin (φ₂ k)) (fun k ↦ hμnl_supp (φ₂ k)) hμnl_vague
  have hsand_liminf : ∀ τ ∈ Ioo 0 T,
      μ_nl_tot (Iio τ) ≤ Filter.liminf (fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
        ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ (φ k) t p.1 * ρ (φ k) t p.2 * ‖u (φ k) t p.1 - u (φ k) t p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2))) atTop := fun τ hτ ↦ by
    have hseq_eq : ∀ k, (μ_nl_seq (φ₂ k)).real (Ioo 0 τ) =
        (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ (φ k) t p.1 * ρ (φ k) t p.2 * ‖u (φ k) t p.1 - u (φ k) t p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2) := fun k ↦ by
      have hinter : Ioo 0 τ ∩ Ioo 0 T = Ioo 0 τ :=
        inter_eq_left.mpr (Ioo_subset_Ioo_right hτ.2.le)
      have hsub_i : Integrable (Diss_k (φ k)) (volume.restrict (Ioo 0 τ)) :=
        IntegrableOn.mono_set (hDk_int (φ k)).1 (Ioo_subset_Ioo_right hτ.2.le)
      have hsub_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), 0 ≤ Diss_k (φ k) t :=
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          mul_nonneg (by positivity) (integral_nonneg fun p ↦
            mul_nonneg (mul_nonneg (mul_nonneg
              (hlim.ρ_nonneg (φ k) t ⟨ht.1.le, (ht.2.trans hτ.2).le⟩ p.1)
              (hlim.ρ_nonneg (φ k) t ⟨ht.1.le, (ht.2.trans hτ.2).le⟩ p.2)) (sq_nonneg _))
              (periodicFracKernel_nonneg lam _))
      have hint_nn : 0 ≤ ∫ t in Ioo 0 τ, Diss_k (φ k) t := integral_nonneg_of_ae hsub_nn
      dsimp only [Measure.real, μ_nl_seq]
      change ((μ_T.withDensity fun t ↦ ENNReal.ofReal (Diss_k (φ k) t)) (Ioo 0 τ)).toReal = _
      rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        hinter, ← ofReal_integral_eq_lintegral_ofReal hsub_i hsub_nn,
        ENNReal.toReal_ofReal hint_nn]
      exact integral_const_mul (1 / 2 : ℝ) _
    simpa only [hseq_eq] using hsand τ hτ
  refine ⟨φ, z_mk, σ_E, σ_obs, μ_nl_tot, μ_nl, hφ, ?_⟩
  exact
    { z_meas := hz_meas
      z_ae := hz_ae
      e_k_eq := he_k_eq
      e_k_int := fun n ↦ (he_k_int n).1
      ae_e_ν := hae_e_ν
      σ_E_fin := hσE_fin
      σ_E_supp := hσE_supp
      σ_E_vol_le := hσE_vol_le
      σ_E_ac := hσE_ac
      E_tend := fun f ↦ (hE_tend' f).comp (hφ₁.comp hφ₂).tendsto_atTop
      σ_obs_fin := fun idx ↦ (hσ_all idx).1
      σ_obs_dom := fun idx ↦ (hσ_all idx).2.1
      obs_tend := fun idx f ↦ ((hσ_all idx).2.2 f).comp hφ₂.tendsto_atTop
      μ_nl_tot_fin := hμnltot_fin
      μ_nl_fin := hμnl_def_fin
      μ_nl_univ_le := hμnl_univ_le
      Diss_lim_int := hDlim_int
      μ_nl_decomp := hμnl_decomp
      sand_liminf := hsand_liminf }

end Papers.arxiv_2412_09590
