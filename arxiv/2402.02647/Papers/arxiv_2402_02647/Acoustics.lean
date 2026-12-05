module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Venkateshwaran, Indu Kant Deo, Jasmin
   Jelovica, Rajeev K. Jaiman, "A multi-objective optimization framework for reducing the impact
   of ship noise on marine mammals", arXiv:2402.02647 (v1), https://arxiv.org/abs/2402.02647v1.
   Original paper copyright (c) 2024 Akash Venkateshwaran, Indu Kant Deo, Jasmin Jelovica,
   Rajeev K. Jaiman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# Underwater Radiated Noise, Ray-Tracing Propagation, and Mammalian Audiograms

This module formalizes under standard Lean axioms the underwater radiated noise (URN) acoustic
emission, ray-tracing sound propagation, and marine mammal auditory sensitivity models of
Venkateshwaran, Deo, Jelovica, and Jaiman (`arXiv:2402.02647v1`):

1. **Passive sonar equation, reference impedance, and spectral intensity**: decibel received
   levels, plane-wave reference intensity `refPressure ^ 2 / seawaterImpedance` (`(2 / 3) * 10⁻¹⁸`
   `W/m²`) alongside `0.67 × 10⁻¹⁸ W/m²`, discrete and Bochner-integrated broadband acoustic
   intensity, decibel shift scaling, and `3` dB half-power bounds.
2. **Ross near-field ship noise source level**: speed/displacement/frequency monotonicity,
   speed-ratio scaling, and the exact `(v / 10) ^ 5 * dt ^ (3 / 2) * f ^ (-2)` power law.
3. **Far-field 2D ray-tracing ODE, Snell's law, shadow zones, and eigenray pressure**: first-order
   slowness system `(r, z, ρ, ζ)` and second-order ray equation equivalence, eikonal unit-tangent
   conservation, Snell's law in range-independent media, upward-refraction shadow zones, `±45°`
   overhead ray exclusion, straight-line and circular-arc eigenray witnesses, coherent complex
   pressure superposition with two-ray interference, and transmission loss sonar consistency.
4. **Marine mammal audiograms**: the five underwater hearing groups (`hf`, `vhf`, `si`, `pcw`,
   `ocw`), strict convexity on `(0, ∞)`, boundary divergence at `0⁺` and `+∞`, existence and
   uniqueness of the optimal hearing frequency, and phocid (`pcw`) low-frequency sensitivity.
5. **Voyage URN objective and fifth-power factorization**: `rossVoyageNoiseObjective` factoring
   into `∑ i, legAcousticWeight ... i * (v i / 10) ^ 5`, strict positivity, strict convexity in
   vessel speeds `v_i` and slownesses `u_i = 1 / v_i`, and lower-audiogram dominance.

## Main declarations

* `receivedLevel`, `refPressure`, `seawaterImpedance`, `exactRefIntensity`, `refIntensity`,
  `spectralIntensity`, `totalAcousticIntensity`, `continuousAcousticIntensity`: passive sonar
  equation, seawater reference impedance, and discrete/continuous broadband sound intensity.
* `rossSourceLevel`, `rpow_ten_rossSourceLevel_div_ten`: Ross near-field ship noise source level
  and its `(v / 10) ^ 5 * dt ^ (3 / 2) * f ^ (-2)` power law.
* `IsAcousticRayOn`, `IsAcousticRay`, `IsAcousticRayOn.unit_tangent_conserved`,
  `IsAcousticRayOn.snell_law_horizontal_slowness`, `IsAcousticRayOn.upward_refraction_shadow_zone`,
  `IsAcousticRayOn.no_overhead_eigenray_of_launch_cone`, `totalSoundPressure`, `transmissionLoss`:
  2D ray-tracing ODE, eikonal conservation, Snell's law, shadow zones, and complex pressure sum.
* `UnderwaterHearingGroup`, `AudiogramParams`, `audiogram`, `strictConvexOn_audiogram`,
  `existsUnique_audiogram_min`, `hearingGroupParams`, `pcw_audiogram_lt_at_100hz`: mammalian
  audiograms, U-shaped curve theorems, and phocid low-frequency dominance.
* `voyageNoiseObjective`, `rossVoyageNoiseObjective`, `legAcousticWeight`,
  `rossVoyageNoiseObjective_eq_sum_fifth_pow`, `strictConvexOn_rossVoyageNoiseObjective`,
  `strictConvexOn_rossVoyageNoiseObjective_slowness`: voyage URN objective, fifth-power speed
  factorization, and strict convexity in speed and slowness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.02647v1`):
* Section 3.1, Eq. (1): `receivedLevel`.
* Section 3.1, Eq. (2): `refPressure`,
  `seawaterImpedance`, `exactRefIntensity`, `refIntensity`, `spectralIntensity`,
  `totalAcousticIntensity`, `continuousAcousticIntensity`.
* Section 3.1, Eq. (3): `voyageNoiseObjective`,
  `rossVoyageNoiseObjective`, `legAcousticWeight`, `rossVoyageNoiseObjective_eq_sum_fifth_pow`.
* Section 3.1.1, Eq. (4): `rossSourceLevel`,
  `rossSourceLevel_eq_simplified`, `rpow_ten_rossSourceLevel_div_ten`.
* Section 3.1.2, Eqs. (5)–(7): `IsAcousticRayOn`, `IsAcousticRay`, `totalSoundPressure`,
  `transmissionLoss`, `receivedLevel_transmissionLoss_eq`.
* Section 3.1.3, Eq. (8): `UnderwaterHearingGroup`,
  `AudiogramParams`, `audiogram`, `strictConvexOn_audiogram`, `existsUnique_audiogram_min`,
  `hearingGroupParams`.
* Section 6 (`\label{sec_results_d}`, lines 736, 739, 749, 753): `±45°` overhead ray exclusion,
  deep-water upward-refraction shadow zones, and phocid low-frequency susceptibility dominance.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_02647

/-! ### Part 1: Passive Sonar Equation, Reference Impedance, and Spectral Intensity -/

/-- Passive sonar equation giving far-field received noise level `NL = NLS - TL` (in dB re
`1 μPa`) from near-field source level `nls` and acoustic transmission loss `tl`. -/
def receivedLevel (nls tl : ℝ) : ℝ := nls - tl

theorem receivedLevel_def : receivedLevel = fun nls tl ↦ nls - tl := rfl

@[simp, grind =]
theorem receivedLevel_apply (nls tl : ℝ) : receivedLevel nls tl = nls - tl := rfl

/-- Zero transmission loss leaves the received noise level equal to the source level. -/
theorem receivedLevel_zero_right (nls : ℝ) : receivedLevel nls 0 = nls := sub_zero nls

/-- Received noise level is strictly increasing in the source level `nls`. -/
theorem strictMono_receivedLevel_left (tl : ℝ) : StrictMono fun nls ↦ receivedLevel nls tl :=
  fun _ _ h ↦ sub_lt_sub_right h tl

/-- Received noise level is strictly decreasing in the transmission loss `tl`. -/
theorem strictAnti_receivedLevel_right (nls : ℝ) : StrictAnti (receivedLevel nls) :=
  fun _ _ h ↦ sub_lt_sub_left h nls

/-- Underwater acoustic reference pressure `p_ref = 1 μPa = 10⁻⁶ Pa`. -/
def refPressure : ℝ := 1e-6

/-- Characteristic acoustic impedance of seawater `Z₀ = 1.5 × 10⁶ kg m⁻² s⁻¹`. -/
def seawaterImpedance : ℝ := 1.5e6

/-- Exact plane-wave reference acoustic intensity `I₀_exact = p_ref² / Z₀` (in `W / m²`)
corresponding to `0` dB re `1 μPa`. -/
noncomputable def exactRefIntensity : ℝ := refPressure ^ 2 / seawaterImpedance

/-- Rounded reference acoustic intensity `I₀ = 0.67 × 10⁻¹⁸ W / m²` corresponding to `0` dB re
`1 μPa` in seawater. -/
def refIntensity : ℝ := 0.67e-18

/-- The underwater reference pressure `1 μPa` is strictly positive. -/
theorem refPressure_pos : 0 < refPressure := by unfold refPressure; norm_num

/-- The characteristic acoustic impedance of seawater is strictly positive. -/
theorem seawaterImpedance_pos : 0 < seawaterImpedance := by unfold seawaterImpedance; norm_num

/-- Exact plane-wave reference intensity equals `(2 / 3) × 10⁻¹⁸ W / m²`. -/
theorem exactRefIntensity_eq : exactRefIntensity = (2 / 3 : ℝ) * 1e-18 := by
  unfold exactRefIntensity refPressure seawaterImpedance; norm_num

/-- Exact plane-wave reference intensity is strictly positive. -/
theorem exactRefIntensity_pos : 0 < exactRefIntensity := by rw [exactRefIntensity_eq]; norm_num

/-- The rounded seawater reference intensity `0.67 × 10⁻¹⁸ W / m²` is strictly positive. -/
theorem refIntensity_pos : 0 < refIntensity := by unfold refIntensity; norm_num

/-- Absolute rounding discrepancy between `refIntensity` (`0.67 × 10⁻¹⁸`) and
`exactRefIntensity` (`(2 / 3) × 10⁻¹⁸`) equals `(1 / 300) × 10⁻¹⁸ W / m²`. -/
theorem abs_refIntensity_sub_exactRefIntensity :
    |refIntensity - exactRefIntensity| = (1 / 300 : ℝ) * 1e-18 := by
  rw [exactRefIntensity_eq]; unfold refIntensity; norm_num

/-- Spectral acoustic intensity `I(f) = I₀ · 10^(SPL / 10)` converting a decibel sound pressure
level `spl` relative to reference intensity `i0` into linear intensity units. -/
noncomputable def spectralIntensity (i0 spl : ℝ) : ℝ := i0 * (10 : ℝ) ^ (spl / 10)

theorem spectralIntensity_def : spectralIntensity = fun i0 spl ↦ i0 * (10 : ℝ) ^ (spl / 10) := rfl

@[simp, grind =]
theorem spectralIntensity_apply (i0 spl : ℝ) :
    spectralIntensity i0 spl = i0 * (10 : ℝ) ^ (spl / 10) := rfl

/-- At `0` dB sound pressure level, spectral intensity equals the reference intensity `i0`. -/
theorem spectralIntensity_zero_spl (i0 : ℝ) : spectralIntensity i0 0 = i0 := by
  simp [spectralIntensity]

/-- Spectral intensity is nonnegative whenever reference intensity `i0` is nonnegative. -/
theorem spectralIntensity_nonneg {i0 : ℝ} (hi0 : 0 ≤ i0) (spl : ℝ) :
    0 ≤ spectralIntensity i0 spl :=
  mul_nonneg hi0 (Real.rpow_nonneg (by norm_num) _)

/-- Spectral intensity is strictly positive whenever reference intensity `i0` is positive. -/
theorem spectralIntensity_pos {i0 : ℝ} (hi0 : 0 < i0) (spl : ℝ) :
    0 < spectralIntensity i0 spl :=
  mul_pos hi0 (Real.rpow_pos_of_pos (by norm_num) _)

/-- Spectral intensity is strictly increasing in sound pressure level `spl` when `0 < i0`. -/
theorem strictMono_spectralIntensity {i0 : ℝ} (hi0 : 0 < i0) :
    StrictMono (spectralIntensity i0) := fun _ _ hxy ↦
  mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right hxy (by norm_num)))
    hi0

/-- Shifting sound pressure level by `delta` dB scales spectral intensity by `10^(delta / 10)`. -/
theorem spectralIntensity_add_spl (i0 spl delta : ℝ) :
    spectralIntensity i0 (spl + delta) =
      spectralIntensity i0 spl * (10 : ℝ) ^ (delta / 10) := by
  simp only [spectralIntensity_apply, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 10),
    mul_assoc]

/-- A `3` dB reduction in sound pressure level multiplies spectral intensity by `10^(-3 / 10)`. -/
theorem spectralIntensity_sub_three_db (i0 spl : ℝ) :
    spectralIntensity i0 (spl - 3) =
      spectralIntensity i0 spl * (10 : ℝ) ^ (-(3 : ℝ) / 10) := by
  simpa [sub_eq_add_neg, neg_div] using spectralIntensity_add_spl i0 spl (-3)

/-- The `3` dB attenuation factor `10^(-3 / 10)` lies strictly between `1 / 2` (`0.500`) and
`502 / 1000` (`0.502`), quantifying the half-intensity rule for a `3` dB drop. -/
theorem three_db_attenuation_factor_mem_Ioo :
    (10 : ℝ) ^ (-(3 : ℝ) / 10) ∈ Set.Ioo (1 / 2 : ℝ) (502 / 1000 : ℝ) := by
  have hpos : 0 < (10 : ℝ) ^ (-(3 : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow10 : ((10 : ℝ) ^ (-(3 : ℝ) / 10)) ^ (10 : ℕ) = 1 / 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have h1 := pow_le_pow_left₀ hpos.le (not_lt.mp h) 10; rw [hpow10] at h1; norm_num at h1
  · have h2 := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 10; rw [hpow10] at h2; norm_num at h2

/-- Quadrature-summed broadband total acoustic intensity `I_total = ∑_k I₀ · 10^(SPL_k / 10) Δf_k`
over a finite frequency grid `κ`. -/
noncomputable def totalAcousticIntensity {κ : Type*} [Fintype κ]
    (i0 : ℝ) (spl df : κ → ℝ) : ℝ :=
  ∑ k, spectralIntensity i0 (spl k) * df k

theorem totalAcousticIntensity_def {κ : Type*} [Fintype κ] (i0 : ℝ) (spl df : κ → ℝ) :
    totalAcousticIntensity i0 spl df = ∑ k, spectralIntensity i0 (spl k) * df k := rfl

@[simp, grind =]
theorem totalAcousticIntensity_apply {κ : Type*} [Fintype κ] (i0 : ℝ) (spl df : κ → ℝ) :
    totalAcousticIntensity i0 spl df = ∑ k, i0 * (10 : ℝ) ^ (spl k / 10) * df k := rfl

/-- Total broadband acoustic intensity is strictly positive on a nonempty grid when `0 < i0` and
all bandwidth weights `df k` are strictly positive. -/
theorem totalAcousticIntensity_pos {κ : Type*} [Fintype κ] [Nonempty κ] {i0 : ℝ} {spl df : κ → ℝ}
    (hi0 : 0 < i0) (hdf : ∀ k, 0 < df k) :
    0 < totalAcousticIntensity i0 spl df :=
  Finset.sum_pos (fun k _ ↦ mul_pos (spectralIntensity_pos hi0 (spl k)) (hdf k))
    Finset.univ_nonempty

/-- Strict pointwise-dominance monotonicity of `totalAcousticIntensity` with respect to `spl`
when `0 < i0` and `∀ k, 0 < df k`. -/
theorem totalAcousticIntensity_lt_of_spl_lt {κ : Type*} [Fintype κ] {i0 : ℝ}
    {spl₁ spl₂ df : κ → ℝ} (hi0 : 0 < i0) (hdf : ∀ k, 0 < df k)
    (hle : ∀ k, spl₁ k ≤ spl₂ k) (hlt : ∃ k, spl₁ k < spl₂ k) :
    totalAcousticIntensity i0 spl₁ df < totalAcousticIntensity i0 spl₂ df := by
  obtain ⟨k₀, hk₀⟩ := hlt
  exact Finset.sum_lt_sum
    (fun k _ ↦ mul_le_mul_of_nonneg_right
      ((strictMono_spectralIntensity hi0).monotone (hle k)) (hdf k).le)
    ⟨k₀, Finset.mem_univ k₀,
      mul_lt_mul_of_pos_right (strictMono_spectralIntensity hi0 hk₀) (hdf k₀)⟩

/-- Uniformly shifting every frequency band's SPL by `delta` dB scales `totalAcousticIntensity`
by `10^(delta / 10)`. -/
theorem totalAcousticIntensity_shift_spl {κ : Type*} [Fintype κ]
    (i0 : ℝ) (spl df : κ → ℝ) (delta : ℝ) :
    totalAcousticIntensity i0 (fun k ↦ spl k + delta) df =
      totalAcousticIntensity i0 spl df * (10 : ℝ) ^ (delta / 10) := by
  rw [totalAcousticIntensity_def, totalAcousticIntensity_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [spectralIntensity_add_spl]; ring

/-- Continuous broadband acoustic intensity `∫ f, I₀ · 10^(SPL(f) / 10) ∂μ` integrated against a
frequency measure `μ`. -/
noncomputable def continuousAcousticIntensity
    (i0 : ℝ) (spl : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ f, spectralIntensity i0 (spl f) ∂μ

theorem continuousAcousticIntensity_def (i0 : ℝ) (spl : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ) :
    continuousAcousticIntensity i0 spl μ = ∫ f, spectralIntensity i0 (spl f) ∂μ := rfl

@[simp, grind =]
theorem continuousAcousticIntensity_apply (i0 : ℝ) (spl : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ) :
    continuousAcousticIntensity i0 spl μ = ∫ f, i0 * (10 : ℝ) ^ (spl f / 10) ∂μ := rfl

/-- Exact quadrature bridge between continuous and discrete broadband intensity: when `spl` takes
constant value `splBand k` on pairwise disjoint measurable frequency bands `band k` of finite
measure, the integral over `⋃ k, band k` equals `totalAcousticIntensity` with bandwidths
`μ.real (band k)`. -/
theorem continuousAcousticIntensity_piecewise_eq_totalAcousticIntensity
    {κ : Type*} [Fintype κ] (i0 : ℝ) (spl : ℝ → ℝ) (splBand : κ → ℝ)
    (band : κ → Set ℝ) (μ : MeasureTheory.Measure ℝ)
    (hmeas : ∀ k, MeasurableSet (band k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (band k₁) (band k₂))
    (hfin : ∀ k, μ (band k) ≠ ⊤)
    (hconst : ∀ k, ∀ f ∈ band k, spl f = splBand k) :
    continuousAcousticIntensity i0 spl (μ.restrict (⋃ k, band k)) =
      totalAcousticIntensity i0 splBand (fun k ↦ μ.real (band k)) := by
  classical
  have hiUnion : ⋃ k, band k = ⋃ k ∈ (Finset.univ : Finset κ), band k := by simp
  have hint : ∀ k ∈ (Finset.univ : Finset κ),
      MeasureTheory.IntegrableOn (fun f ↦ spectralIntensity i0 (spl f)) (band k) μ := by
    intro k _
    have heq : Set.EqOn (fun _ ↦ spectralIntensity i0 (splBand k))
        (fun f ↦ spectralIntensity i0 (spl f)) (band k) :=
      fun f hf ↦ congrArg (spectralIntensity i0) (hconst k f hf).symm
    exact (MeasureTheory.integrableOn_const (hs := hfin k)).congr_fun heq (hmeas k)
  rw [continuousAcousticIntensity_def, hiUnion,
    MeasureTheory.integral_biUnion_finset Finset.univ (fun k _ ↦ hmeas k)
      (hdisj.set_pairwise _) hint,
    totalAcousticIntensity_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : Set.EqOn (fun f ↦ spectralIntensity i0 (spl f))
      (fun _ ↦ spectralIntensity i0 (splBand k)) (band k) :=
    fun f hf ↦ congrArg (spectralIntensity i0) (hconst k f hf)
  rw [MeasureTheory.setIntegral_congr_fun (hmeas k) heq,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]

/-! ### Part 2: Ross Near-Field Source Level Model -/

/-- Ross's near-field empirical ship noise source level `NLS(f; v, dt)` (in dB re `1 μPa` at `1 m`)
for vessel speed `v` (kt), displacement `dt` (MT), and acoustic frequency `f` (Hz). -/
noncomputable def rossSourceLevel (v dt f : ℝ) : ℝ :=
  112 + 50 * Real.logb 10 (v / 10) + 15 * Real.logb 10 dt + 20 - 20 * Real.logb 10 f

theorem rossSourceLevel_def :
    rossSourceLevel = fun v dt f ↦
      112 + 50 * Real.logb 10 (v / 10) + 15 * Real.logb 10 dt + 20 - 20 * Real.logb 10 f := rfl

@[simp, grind =]
theorem rossSourceLevel_apply (v dt f : ℝ) :
    rossSourceLevel v dt f =
      112 + 50 * Real.logb 10 (v / 10) + 15 * Real.logb 10 dt + 20 - 20 * Real.logb 10 f := rfl

/-- Simplified algebraic form combining the constant offsets `112 + 20 = 132` in
`rossSourceLevel`. -/
theorem rossSourceLevel_eq_simplified (v dt f : ℝ) :
    rossSourceLevel v dt f =
      132 + 50 * Real.logb 10 (v / 10) + 15 * Real.logb 10 dt - 20 * Real.logb 10 f := by
  rw [rossSourceLevel_apply]; ring

/-- `rossSourceLevel` is strictly increasing in vessel speed `v` on `(0, ∞)`. -/
theorem strictMonoOn_rossSourceLevel_speed (dt f : ℝ) :
    StrictMonoOn (fun v ↦ rossSourceLevel v dt f) (Set.Ioi 0) := by
  intro v₁ hv₁ v₂ _ hvlt
  simp only [rossSourceLevel_eq_simplified]
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (div_pos hv₁ (by norm_num))
    (div_lt_div_of_pos_right hvlt (by norm_num : (0 : ℝ) < 10))
  linarith

/-- `rossSourceLevel` is strictly increasing in vessel displacement `dt` on `(0, ∞)`. -/
theorem strictMonoOn_rossSourceLevel_displacement (v f : ℝ) :
    StrictMonoOn (fun dt ↦ rossSourceLevel v dt f) (Set.Ioi 0) := by
  intro dt₁ hdt₁ dt₂ _ hlt
  simp only [rossSourceLevel_eq_simplified]
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hdt₁ hlt
  linarith

/-- `rossSourceLevel` is strictly decreasing in frequency `f` on `(0, ∞)`. -/
theorem strictAntiOn_rossSourceLevel_freq (v dt : ℝ) :
    StrictAntiOn (fun f ↦ rossSourceLevel v dt f) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ _ hlt
  simp only [rossSourceLevel_eq_simplified]
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hf₁ hlt
  linarith

/-- Speed-ratio scaling law for Ross's source level: changing vessel speed from `v₁ > 0` to
`v₂ > 0` shifts `rossSourceLevel` by `50 log₁₀(v₂ / v₁)` dB independently of `dt` and `f`. -/
theorem rossSourceLevel_sub_speed_ratio {v₁ v₂ : ℝ} (dt f : ℝ)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    rossSourceLevel v₂ dt f - rossSourceLevel v₁ dt f = 50 * Real.logb 10 (v₂ / v₁) := by
  rw [rossSourceLevel_eq_simplified, rossSourceLevel_eq_simplified]
  have hdiv : (v₂ / 10) / (v₁ / 10) = v₂ / v₁ := by field_simp
  have hlog : Real.logb 10 (v₂ / 10) - Real.logb 10 (v₁ / 10) = Real.logb 10 (v₂ / v₁) := by
    rw [← Real.logb_div (div_pos hv₂ (by norm_num)).ne' (div_pos hv₁ (by norm_num)).ne', hdiv]
  linarith

/-- Exact power-law exponentiation of Ross's near-field source level for `0 < v`, `0 < dt`, and
`0 < f`: `10^(NLS / 10) = 10^(132 / 10) · (v / 10)⁵ · dt^(3 / 2) · f⁻²`. -/
theorem rpow_ten_rossSourceLevel_div_ten {v dt f : ℝ}
    (hv : 0 < v) (hdt : 0 < dt) (hf : 0 < f) :
    (10 : ℝ) ^ (rossSourceLevel v dt f / 10) =
      (10 : ℝ) ^ ((132 : ℝ) / 10) * (v / 10) ^ (5 : ℕ) * dt ^ ((3 : ℝ) / 2) * f ^ (-2 : ℝ) := by
  have h10pos : (0 : ℝ) < 10 := by norm_num
  have h10ne : (10 : ℝ) ≠ 1 := by norm_num
  have hsplit : rossSourceLevel v dt f / 10 =
      (132 : ℝ) / 10 + Real.logb 10 (v / 10) * (5 : ℝ) +
        Real.logb 10 dt * ((3 : ℝ) / 2) + Real.logb 10 f * (-2 : ℝ) := by
    rw [rossSourceLevel_eq_simplified]; ring
  rw [hsplit, Real.rpow_add h10pos, Real.rpow_add h10pos, Real.rpow_add h10pos]
  have hv_term : (10 : ℝ) ^ (Real.logb 10 (v / 10) * (5 : ℝ)) = (v / 10) ^ (5 : ℕ) := by
    rw [Real.rpow_mul h10pos.le, Real.rpow_logb h10pos h10ne (div_pos hv h10pos)]; norm_cast
  have hdt_term : (10 : ℝ) ^ (Real.logb 10 dt * ((3 : ℝ) / 2)) = dt ^ ((3 : ℝ) / 2) := by
    rw [Real.rpow_mul h10pos.le, Real.rpow_logb h10pos h10ne hdt]
  have hf_term : (10 : ℝ) ^ (Real.logb 10 f * (-2 : ℝ)) = f ^ (-2 : ℝ) := by
    rw [Real.rpow_mul h10pos.le, Real.rpow_logb h10pos h10ne hf]
  rw [hv_term, hdt_term, hf_term]

/-! ### Part 3: Far-Field Ray-Tracing ODE, Snell's Law, Shadow Zones, and Eigenray Pressure -/

/-- First-order 2D cylindrical range-depth acoustic ray-slowness system on an arc-length set `S`:
`r'(s) = c(r(s), z(s)) ρ(s)`, `z'(s) = c(r(s), z(s)) ζ(s)`,
`ρ'(s) = -c_r(r(s), z(s)) / c(r(s), z(s))²`, `ζ'(s) = -c_z(r(s), z(s)) / c(r(s), z(s))²`,
together with nonvanishing sound speed and chain-rule differentiability of `s ↦ c(r(s), z(s))`. -/
def IsAcousticRayOn (S : Set ℝ) (c cr cz : ℝ → ℝ → ℝ) (r z ρ ζ : ℝ → ℝ) : Prop :=
  ∀ s ∈ S,
    c (r s) (z s) ≠ 0 ∧
    HasDerivAt r (c (r s) (z s) * ρ s) s ∧
    HasDerivAt z (c (r s) (z s) * ζ s) s ∧
    HasDerivAt ρ (-cr (r s) (z s) / c (r s) (z s) ^ 2) s ∧
    HasDerivAt ζ (-cz (r s) (z s) / c (r s) (z s) ^ 2) s ∧
    HasDerivAt (fun t ↦ c (r t) (z t))
      (cr (r s) (z s) * (c (r s) (z s) * ρ s) + cz (r s) (z s) * (c (r s) (z s) * ζ s)) s

@[simp, grind =]
theorem isAcousticRayOn_iff (S : Set ℝ) (c cr cz : ℝ → ℝ → ℝ) (r z ρ ζ : ℝ → ℝ) :
    IsAcousticRayOn S c cr cz r z ρ ζ ↔
      ∀ s ∈ S,
        c (r s) (z s) ≠ 0 ∧
        HasDerivAt r (c (r s) (z s) * ρ s) s ∧
        HasDerivAt z (c (r s) (z s) * ζ s) s ∧
        HasDerivAt ρ (-cr (r s) (z s) / c (r s) (z s) ^ 2) s ∧
        HasDerivAt ζ (-cz (r s) (z s) / c (r s) (z s) ^ 2) s ∧
        HasDerivAt (fun t ↦ c (r t) (z t))
          (cr (r s) (z s) * (c (r s) (z s) * ρ s) + cz (r s) (z s) * (c (r s) (z s) * ζ s)) s :=
  Iff.rfl

/-- Global first-order 2D cylindrical range-depth acoustic ray-slowness trajectory on `ℝ`. -/
def IsAcousticRay (c cr cz : ℝ → ℝ → ℝ) (r z ρ ζ : ℝ → ℝ) : Prop :=
  IsAcousticRayOn Set.univ c cr cz r z ρ ζ

@[simp, grind =]
theorem isAcousticRay_iff_isAcousticRayOn_univ (c cr cz : ℝ → ℝ → ℝ) (r z ρ ζ : ℝ → ℝ) :
    IsAcousticRay c cr cz r z ρ ζ ↔ IsAcousticRayOn Set.univ c cr cz r z ρ ζ :=
  Iff.rfl

/-- Along any solution of `IsAcousticRayOn` on an open set `S`, the horizontal slowness quotient
`(1 / c(r(s), z(s))) dr/ds` satisfies the second-order ray equation
`d/ds ((dr/ds) / c) = -c_r / c²`. -/
theorem IsAcousticRayOn.hasDerivAt_slowness_r {S : Set ℝ} {c cr cz : ℝ → ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ} (hray : IsAcousticRayOn S c cr cz r z ρ ζ)
    (hopen : IsOpen S) {s : ℝ} (hs : s ∈ S) :
    HasDerivAt (fun t ↦ deriv r t / c (r t) (z t))
      (-cr (r s) (z s) / c (r s) (z s) ^ 2) s := by
  refine (hray s hs).2.2.2.1.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hs] with t ht
  obtain ⟨hc, hr, _, _, _, _⟩ := hray t ht
  rw [hr.deriv, mul_div_cancel_left₀ _ hc]

/-- Along any solution of `IsAcousticRayOn` on an open set `S`, the vertical slowness quotient
`(1 / c(r(s), z(s))) dz/ds` satisfies the second-order ray equation
`d/ds ((dz/ds) / c) = -c_z / c²`. -/
theorem IsAcousticRayOn.hasDerivAt_slowness_z {S : Set ℝ} {c cr cz : ℝ → ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ} (hray : IsAcousticRayOn S c cr cz r z ρ ζ)
    (hopen : IsOpen S) {s : ℝ} (hs : s ∈ S) :
    HasDerivAt (fun t ↦ deriv z t / c (r t) (z t))
      (-cz (r s) (z s) / c (r s) (z s) ^ 2) s := by
  refine (hray s hs).2.2.2.2.1.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hs] with t ht
  obtain ⟨hc, _, hz, _, _, _⟩ := hray t ht
  rw [hz.deriv, mul_div_cancel_left₀ _ hc]

private lemma eq_of_convex_hasDerivAt_zero {S : Set ℝ} {f : ℝ → ℝ}
    (hconv : Convex ℝ S) (hderiv : ∀ s ∈ S, HasDerivAt f 0 s)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) :
    f s₁ = f s₂ := by
  have hlip : LipschitzOnWith 0 f S :=
    hconv.lipschitzOnWith_of_nnNorm_deriv_le
      (fun s hs ↦ (hderiv s hs).differentiableAt)
      (fun s hs ↦ by simp [(hderiv s hs).deriv])
  simpa using hlip.dist_le_mul s₁ hs₁ s₂ hs₂

/-- Pointwise Hamiltonian eikonal derivative identity: along any solution of the first-order
ray-slowness system, `(d/ds) (ρ(s)² + ζ(s)² - 1 / c(r(s), z(s))²) = 0`. -/
theorem IsAcousticRayOn.hasDerivAt_eikonal_zero {S : Set ℝ} {c cr cz : ℝ → ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ} (hray : IsAcousticRayOn S c cr cz r z ρ ζ) {s : ℝ} (hs : s ∈ S) :
    HasDerivAt (fun t ↦ ρ t ^ 2 + ζ t ^ 2 - 1 / c (r t) (z t) ^ 2) 0 s := by
  obtain ⟨hc, _, _, hρ, hζ, hcd⟩ := hray s hs
  convert ((hρ.fun_pow 2).fun_add (hζ.fun_pow 2)).fun_sub
    ((hasDerivAt_const s (1 : ℝ)).fun_div (hcd.fun_pow 2) (pow_ne_zero 2 hc)) using 1
  field_simp [hc]; ring

/-- Eikonal Hamiltonian conservation along convex arc-length intervals:
`ρ(s)² + ζ(s)² - 1 / c(r(s), z(s))²` is constant along any acoustic ray on a convex domain `S`. -/
theorem IsAcousticRayOn.eikonal_invariant_eq {S : Set ℝ} {c cr cz : ℝ → ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ} (hray : IsAcousticRayOn S c cr cz r z ρ ζ) (hconv : Convex ℝ S)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) :
    ρ s₁ ^ 2 + ζ s₁ ^ 2 - 1 / c (r s₁) (z s₁) ^ 2 =
      ρ s₂ ^ 2 + ζ s₂ ^ 2 - 1 / c (r s₂) (z s₂) ^ 2 :=
  eq_of_convex_hasDerivAt_zero hconv (fun _ hs ↦ hray.hasDerivAt_eikonal_zero hs) hs₁ hs₂

/-- Unit-tangent arc-length conservation: if an acoustic ray has unit tangent speed
`r'(s₀)² + z'(s₀)² = 1` at `s₀ ∈ S`, then `r'(s)² + z'(s)² = 1` for every `s ∈ S`. -/
theorem IsAcousticRayOn.unit_tangent_conserved {S : Set ℝ} {c cr cz : ℝ → ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ} (hray : IsAcousticRayOn S c cr cz r z ρ ζ) (hconv : Convex ℝ S)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S)
    (hunit : deriv r s₀ ^ 2 + deriv z s₀ ^ 2 = 1) :
    deriv r s ^ 2 + deriv z s ^ 2 = 1 := by
  obtain ⟨hc₀, hr₀, hz₀, _, _, _⟩ := hray s₀ hs₀
  obtain ⟨hcs, hrs, hzs, _, _, _⟩ := hray s hs
  have h₀ : c (r s₀) (z s₀) ^ 2 * (ρ s₀ ^ 2 + ζ s₀ ^ 2) = 1 := by
    rw [hr₀.deriv, hz₀.deriv] at hunit; nlinarith
  have heq := hray.eikonal_invariant_eq hconv hs hs₀
  have hzero : ρ s₀ ^ 2 + ζ s₀ ^ 2 - 1 / c (r s₀) (z s₀) ^ 2 = 0 := by
    field_simp [hc₀]; linarith
  rw [hzero] at heq
  rw [hrs.deriv, hzs.deriv]
  field_simp [hcs] at heq
  nlinarith

/-- Global unit-tangent conservation for `IsAcousticRay` over `ℝ`. -/
theorem IsAcousticRay.unit_tangent_conserved {c cr cz : ℝ → ℝ → ℝ} {r z ρ ζ : ℝ → ℝ}
    (hray : IsAcousticRay c cr cz r z ρ ζ) (s₀ s : ℝ)
    (hunit : deriv r s₀ ^ 2 + deriv z s₀ ^ 2 = 1) :
    deriv r s ^ 2 + deriv z s ^ 2 = 1 :=
  IsAcousticRayOn.unit_tangent_conserved hray convex_univ (Set.mem_univ s₀) (Set.mem_univ s) hunit

/-- Snell's law in range-independent ocean media (`cr = 0`): horizontal slowness
`ρ(s) = r'(s) / c(r(s), z(s))` is constant along any ray on a convex interval `S`. -/
theorem IsAcousticRayOn.snell_law_horizontal_slowness {S : Set ℝ} {c cz : ℝ → ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ} (hray : IsAcousticRayOn S c (fun _ _ ↦ 0) cz r z ρ ζ)
    (hconv : Convex ℝ S) {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    ρ s = ρ s₀ ∧ deriv r s / c (r s) (z s) = deriv r s₀ / c (r s₀) (z s₀) := by
  have hρeq : ρ s = ρ s₀ :=
    eq_of_convex_hasDerivAt_zero hconv (fun _ ht ↦ by simpa using (hray _ ht).2.2.2.1) hs hs₀
  obtain ⟨hcs, hrs, _, _, _, _⟩ := hray s hs
  obtain ⟨hc₀, hr₀, _, _, _, _⟩ := hray s₀ hs₀
  exact ⟨hρeq, by rw [hrs.deriv, mul_div_cancel_left₀ _ hcs, hr₀.deriv,
    mul_div_cancel_left₀ _ hc₀, hρeq]⟩

/-- Upward-refraction turning-point and shadow-zone theorem: in a range-independent sound speed
profile `cz(z) > 0`, a unit-tangent ray launched at grazing angle `θ₀` with `0 < cos θ₀` and
initial slowness `(cos θ₀ / cz(z(s₀)), sin θ₀ / cz(z(s₀)))` satisfies
`cz(z(s)) ≤ cz(z(s₀)) / cos θ₀` at every `s ∈ S`. -/
theorem IsAcousticRayOn.upward_refraction_shadow_zone {S : Set ℝ} {cz cz' : ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ}
    (hray : IsAcousticRayOn S (fun _ z ↦ cz z) (fun _ _ ↦ 0) (fun _ z ↦ cz' z) r z ρ ζ)
    (hconv : Convex ℝ S) {s₀ s θ₀ : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S)
    (hc₀ : 0 < cz (z s₀)) (hcs : 0 < cz (z s)) (hcos : 0 < Real.cos θ₀)
    (hρ₀ : ρ s₀ = Real.cos θ₀ / cz (z s₀)) (hζ₀ : ζ s₀ = Real.sin θ₀ / cz (z s₀)) :
    cz (z s) ≤ cz (z s₀) / Real.cos θ₀ := by
  have hunit₀ : deriv r s₀ ^ 2 + deriv z s₀ ^ 2 = 1 := by
    rw [(hray s₀ hs₀).2.1.deriv, (hray s₀ hs₀).2.2.1.deriv, hρ₀, hζ₀]
    field_simp [hc₀.ne']; exact Real.cos_sq_add_sin_sq θ₀
  have hunits := hray.unit_tangent_conserved hconv hs₀ hs hunit₀
  have hdr_le_one : cz (z s) * (Real.cos θ₀ / cz (z s₀)) ≤ 1 := by
    have h1 : deriv r s ≤ 1 := by nlinarith [sq_nonneg (deriv z s)]
    rwa [(hray s hs).2.1.deriv, (hray.snell_law_horizontal_slowness hconv hs₀ hs).1, hρ₀] at h1
  rw [le_div_iff₀ hcos]
  have hmul := mul_le_mul_of_nonneg_right hdr_le_one hc₀.le
  have h2 : cz (z s) * (Real.cos θ₀ / cz (z s₀)) * cz (z s₀) = cz (z s) * Real.cos θ₀ := by
    field_simp [hc₀.ne']
  nlinarith [hcs]

/-- Strict range increase under the `±45°` launch-angle fan (`|θ₀| ≤ π / 4`): in a
range-independent medium with `cz(z(s)) > 0`, horizontal range `r` is strictly increasing along
arc length `s`. -/
theorem IsAcousticRayOn.range_strictMono_of_launch_cone {S : Set ℝ} {cz cz' : ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ}
    (hray : IsAcousticRayOn S (fun _ z ↦ cz z) (fun _ _ ↦ 0) (fun _ z ↦ cz' z) r z ρ ζ)
    (hconv : Convex ℝ S) {s₀ θ₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hcpos : ∀ s ∈ S, 0 < cz (z s)) (hcone : |θ₀| ≤ Real.pi / 4)
    (hρ₀ : ρ s₀ = Real.cos θ₀ / cz (z s₀)) :
    StrictMonoOn r S := by
  have hcos_pos : 0 < Real.cos θ₀ := by
    apply Real.cos_pos_of_mem_Ioo; rw [abs_le] at hcone; constructor <;> linarith [Real.pi_pos]
  refine strictMonoOn_of_deriv_pos hconv
    (fun s hs ↦ (hray s hs).2.1.continuousAt.continuousWithinAt) fun s hs ↦ ?_
  have hMem : s ∈ S := interior_subset hs
  rw [(hray s hMem).2.1.deriv, (hray.snell_law_horizontal_slowness hconv hs₀ hMem).1, hρ₀]
  exact mul_pos (hcpos s hMem) (div_pos hcos_pos (hcpos s₀ hs₀))

/-- Overhead eigenray exclusion under the `±45°` launch-angle fan (`|θ₀| ≤ π / 4`): any ray
launched from `(r(0), z(0))` at `s = 0` with `|θ₀| ≤ π / 4` in a positive range-independent medium
cannot pass through a receiver directly beneath the ship (`r_rec = r(0)`, `z_rec ≠ z(0)`) at any
forward arc length `s ≥ 0`. -/
theorem IsAcousticRayOn.no_overhead_eigenray_of_launch_cone {S : Set ℝ} {cz cz' : ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ}
    (hray : IsAcousticRayOn S (fun _ z ↦ cz z) (fun _ _ ↦ 0) (fun _ z ↦ cz' z) r z ρ ζ)
    (hconv : Convex ℝ S) {θ₀ s : ℝ} (h0 : (0 : ℝ) ∈ S) (hs : s ∈ S) (hs_nonneg : 0 ≤ s)
    (hcpos : ∀ t ∈ S, 0 < cz (z t)) (hcone : |θ₀| ≤ Real.pi / 4)
    (hρ₀ : ρ 0 = Real.cos θ₀ / cz (z 0)) (hz_diff : z s ≠ z 0) :
    r s ≠ r 0 := by
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg fun h ↦ hz_diff (by rw [← h])
  exact (hray.range_strictMono_of_launch_cone hconv h0 hcpos hcone hρ₀ h0 hs hs_pos).ne'

/-- Quantitative `45°` refraction-cone bound: when `|θ₀| ≤ π / 4` and `cz(z(0)) ≤ cz(z(t))` along
the ray, vertical excursion satisfies `|z(s) - z(0)| ≤ r(s) - r(0)` for all `s ≥ 0` in `S`. -/
theorem IsAcousticRayOn.cone_depth_le_range_of_upward_refracting {S : Set ℝ} {cz cz' : ℝ → ℝ}
    {r z ρ ζ : ℝ → ℝ}
    (hray : IsAcousticRayOn S (fun _ z ↦ cz z) (fun _ _ ↦ 0) (fun _ z ↦ cz' z) r z ρ ζ)
    (hconv : Convex ℝ S) {θ₀ s : ℝ} (h0 : (0 : ℝ) ∈ S) (hs : s ∈ S) (hs_nonneg : 0 ≤ s)
    (hc₀ : 0 < cz (z 0)) (hcrefr : ∀ t ∈ S, cz (z 0) ≤ cz (z t))
    (hcone : |θ₀| ≤ Real.pi / 4)
    (hρ₀ : ρ 0 = Real.cos θ₀ / cz (z 0)) (hζ₀ : ζ 0 = Real.sin θ₀ / cz (z 0)) :
    |z s - z 0| ≤ r s - r 0 := by
  have hsq2 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos θ₀ := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs θ₀]
    exact Real.antitoneOn_cos ⟨abs_nonneg θ₀, hcone.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hcone
  have hunit₀ : deriv r 0 ^ 2 + deriv z 0 ^ 2 = 1 := by
    rw [(hray 0 h0).2.1.deriv, (hray 0 h0).2.2.1.deriv, hρ₀, hζ₀]
    field_simp [hc₀.ne']; exact Real.cos_sq_add_sin_sq θ₀
  have hderiv_bound : ∀ t ∈ S, -deriv r t ≤ deriv z t ∧ deriv z t ≤ deriv r t := fun t ht ↦ by
    have hunitt := hray.unit_tangent_conserved hconv h0 ht hunit₀
    have hrt_ge : Real.sqrt 2 / 2 ≤ deriv r t := by
      rw [(hray t ht).2.1.deriv, (hray.snell_law_horizontal_slowness hconv h0 ht).1, hρ₀]
      calc Real.sqrt 2 / 2 = (Real.sqrt 2 / 2) * 1 := (mul_one _).symm
        _ ≤ Real.cos θ₀ * (cz (z t) / cz (z 0)) :=
          mul_le_mul hcos_ge ((one_le_div hc₀).mpr (hcrefr t ht)) zero_le_one (by linarith)
        _ = cz (z t) * (Real.cos θ₀ / cz (z 0)) := by ring
    have hrt_nn : 0 ≤ deriv r t := hsq2.trans hrt_ge
    have hrt_sq : 1 / 2 ≤ deriv r t ^ 2 := by
      have hsq := pow_le_pow_left₀ hsq2 hrt_ge 2
      have hhalf : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hmono_lin : ∀ σ : ℝ, σ ^ 2 = 1 → MonotoneOn (fun t ↦ r t + σ * z t) S := fun σ hσ ↦
    monotoneOn_of_deriv_nonneg hconv
      (fun t ht ↦ ((hray t ht).2.1.fun_add
        ((hray t ht).2.2.1.const_mul σ)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hray t (interior_subset ht)).2.1.fun_add
        ((hray t (interior_subset ht)).2.2.1.const_mul σ)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hMem := interior_subset ht
        rw [((hray t hMem).2.1.fun_add ((hray t hMem).2.2.1.const_mul σ)).deriv]
        have hr := (hray t hMem).2.1.deriv
        have hz := (hray t hMem).2.2.1.deriv
        have hb := hderiv_bound t hMem
        rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> linarith
  rw [abs_le]
  exact ⟨by have h := hmono_lin 1 (by norm_num) h0 hs hs_nonneg; linarith,
    by have h := hmono_lin (-1) (by norm_num) h0 hs hs_nonneg; linarith⟩

/-- Non-vacuity witness 1: in a homogeneous ocean medium `c(r, z) = c₀` (`c₀ ≠ 0`), every
straight-line ray `r(s) = r₀ + s cos θ₀`, `z(s) = z₀ + s sin θ₀` satisfies `IsAcousticRay`
globally on `ℝ`. -/
theorem isAcousticRay_homogeneous {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (r₀ z₀ θ₀ : ℝ) :
    IsAcousticRay (fun _ _ ↦ c₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun s ↦ r₀ + s * Real.cos θ₀) (fun s ↦ z₀ + s * Real.sin θ₀)
      (fun _ ↦ Real.cos θ₀ / c₀) (fun _ ↦ Real.sin θ₀ / c₀) := by
  intro s _
  refine ⟨hc₀, ?_, ?_, by simpa using hasDerivAt_const s _,
    by simpa using hasDerivAt_const s _, by simpa using hasDerivAt_const s c₀⟩
  · convert (hasDerivAt_const s r₀).fun_add ((hasDerivAt_id' s).mul_const (Real.cos θ₀)) using 1
    field_simp [hc₀]; ring
  · convert (hasDerivAt_const s z₀).fun_add ((hasDerivAt_id' s).mul_const (Real.sin θ₀)) using 1
    field_simp [hc₀]; ring

/-- Non-vacuity witness 2: in a linear depth-dependent sound speed profile `c(r, z) = c₀ + g z`
with `g ≠ 0` and horizontal slowness `p > 0`, the curved circular-arc trajectory is an exact
non-degenerate solution of `IsAcousticRayOn` on `{s | 0 < cos(θ₀ - p g s)}`. -/
theorem isAcousticRayOn_linear_gradient {c₀ g p : ℝ} (hg : g ≠ 0) (hp : 0 < p) (r₀ θ₀ : ℝ) :
    IsAcousticRayOn {s : ℝ | 0 < Real.cos (θ₀ - p * g * s)}
      (fun _ z ↦ c₀ + g * z) (fun _ _ ↦ 0) (fun _ _ ↦ g)
      (fun s ↦ r₀ + (Real.sin θ₀ - Real.sin (θ₀ - p * g * s)) / (p * g))
      (fun s ↦ (Real.cos (θ₀ - p * g * s) - c₀ * p) / (p * g))
      (fun _ ↦ p)
      (fun s ↦ p * Real.sin (θ₀ - p * g * s) / Real.cos (θ₀ - p * g * s)) := by
  have hpg : p * g ≠ 0 := mul_ne_zero hp.ne' hg
  intro s (hcos : 0 < Real.cos (θ₀ - p * g * s))
  have hcs : c₀ + g * ((Real.cos (θ₀ - p * g * s) - c₀ * p) / (p * g)) =
      Real.cos (θ₀ - p * g * s) / p := by field_simp [hp.ne', hg]; ring
  have hθ : HasDerivAt (fun t ↦ θ₀ - p * g * t) (-p * g) s := by
    simpa [neg_mul] using ((hasDerivAt_id s).const_mul (p * g)).const_sub θ₀
  have hrd : HasDerivAt (fun t ↦ r₀ + (Real.sin θ₀ - Real.sin (θ₀ - p * g * t)) / (p * g))
      (Real.cos (θ₀ - p * g * s)) s := by
    convert ((hθ.sin.const_sub (Real.sin θ₀)).div_const (p * g)).const_add r₀ using 1
    field_simp [hpg]
  have hzd : HasDerivAt (fun t ↦ (Real.cos (θ₀ - p * g * t) - c₀ * p) / (p * g))
      (Real.sin (θ₀ - p * g * s)) s := by
    convert (hθ.cos.sub_const (c₀ * p)).div_const (p * g) using 1; field_simp [hpg]
  refine ⟨by dsimp only; rw [hcs]; exact div_ne_zero hcos.ne' hp.ne',
    by convert hrd using 1; dsimp only; rw [hcs, div_mul_cancel₀ _ hp.ne'],
    by convert hzd using 1; dsimp only; rw [hcs]; field_simp [hp.ne', hcos.ne'],
    by simpa using hasDerivAt_const s p, ?_,
    by convert (hzd.const_mul g).const_add c₀ using 1
       dsimp only; rw [hcs]; field_simp [hp.ne', hcos.ne']; ring⟩
  convert (hθ.sin.const_mul p).fun_div hθ.cos hcos.ne' using 1
  dsimp only; rw [hcs]
  have hnum : p * (Real.cos (θ₀ - p * g * s) * (-p * g)) * Real.cos (θ₀ - p * g * s) -
      p * Real.sin (θ₀ - p * g * s) * (-Real.sin (θ₀ - p * g * s) * (-p * g)) =
      -p ^ 2 * g * (Real.cos (θ₀ - p * g * s) ^ 2 + Real.sin (θ₀ - p * g * s) ^ 2) := by ring
  rw [hnum, Real.cos_sq_add_sin_sq]; field_simp [hp.ne', hcos.ne']

/-- Total coherent complex acoustic pressure `p(r, z) = ∑_{k=0}^{N-1} p_k(r, z)` summed over the
`N` eigenrays reaching the receiver, preserving both amplitude and phase. -/
def totalSoundPressure (N : ℕ) (pRay : ℕ → ℂ) : ℂ := ∑ k ∈ Finset.range N, pRay k

theorem totalSoundPressure_def (N : ℕ) (pRay : ℕ → ℂ) :
    totalSoundPressure N pRay = ∑ k ∈ Finset.range N, pRay k := rfl

/-- In a ray-tracing shadow zone or outside the launch-angle fan (`N = 0` eigenrays), total sound
pressure vanishes identically. -/
@[simp, grind =]
theorem totalSoundPressure_zero (pRay : ℕ → ℂ) : totalSoundPressure 0 pRay = 0 := by
  simp [totalSoundPressure]

/-- Squared magnitude of the coherent superposition of two polar complex ray pressures
`A₁ exp(i φ₁) + A₂ exp(i φ₂)` equals `A₁² + A₂² + 2 A₁ A₂ cos(φ₁ - φ₂)`. -/
theorem norm_polar_add_sq (A₁ A₂ φ₁ φ₂ : ℝ) :
    ‖(A₁ : ℂ) * Complex.exp (Complex.I * φ₁) +
        (A₂ : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ 2 =
      A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * Real.cos (φ₁ - φ₂) := by
  rw [← Complex.normSq_eq_norm_sq]
  have he (θ : ℝ) : Complex.exp (Complex.I * θ) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [he φ₁, he φ₂, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, zero_add, add_zero, Real.cos_sub]
  nlinarith [Real.cos_sq_add_sin_sq φ₁, Real.cos_sq_add_sin_sq φ₂]

/-- Two-eigenray interference law in terms of ray pressure norms `‖p₁‖` and `‖p₂‖` for nonnegative
amplitudes `A₁, A₂ ≥ 0`: `‖p₁ + p₂‖² = ‖p₁‖² + ‖p₂‖² + 2 ‖p₁‖ ‖p₂‖ cos(φ₁ - φ₂)`. -/
theorem two_ray_interference_norm_sq {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (φ₁ φ₂ : ℝ) :
    let p₁ : ℂ := (A₁ : ℂ) * Complex.exp (Complex.I * φ₁)
    let p₂ : ℂ := (A₂ : ℂ) * Complex.exp (Complex.I * φ₂)
    ‖p₁ + p₂‖ ^ 2 = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 + 2 * ‖p₁‖ * ‖p₂‖ * Real.cos (φ₁ - φ₂) := by
  have hn {A : ℝ} (hA : 0 ≤ A) (φ : ℝ) : ‖(A : ℂ) * Complex.exp (Complex.I * φ)‖ = A := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  dsimp only; rw [hn hA₁ φ₁, hn hA₂ φ₂, norm_polar_add_sq]

/-- Destructive two-ray interference: two equal-amplitude rays arriving `π` radians out of phase
cancel completely. -/
theorem two_ray_destructive_cancel (A φ : ℝ) :
    (A : ℂ) * Complex.exp (Complex.I * ↑(φ + Real.pi)) +
      (A : ℂ) * Complex.exp (Complex.I * φ) = 0 := by
  have hsq := norm_polar_add_sq A A (φ + Real.pi) φ
  rw [show φ + Real.pi - φ = Real.pi by ring, Real.cos_pi] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

/-- Acoustic transmission loss `TL = -20 log₁₀(‖p‖ / p₀)` (in dB) at a receiver with complex
pressure `p` relative to the `1 m` source pressure amplitude `p₀`. -/
noncomputable def transmissionLoss (p : ℂ) (p0 : ℝ) : ℝ := -20 * Real.logb 10 (‖p‖ / p0)

theorem transmissionLoss_def :
    transmissionLoss = fun (p : ℂ) (p0 : ℝ) ↦ -20 * Real.logb 10 (‖p‖ / p0) := rfl

@[simp, grind =]
theorem transmissionLoss_apply (p : ℂ) (p0 : ℝ) :
    transmissionLoss p p0 = -20 * Real.logb 10 (‖p‖ / p0) := rfl

/-- `transmissionLoss` agrees unconditionally with `-20 log₁₀ |‖p‖ / p₀|`. -/
theorem transmissionLoss_eq_abs (p : ℂ) (p0 : ℝ) :
    transmissionLoss p p0 = -20 * Real.logb 10 |‖p‖ / p0| := by
  rw [transmissionLoss_apply, Real.logb_abs]

/-- Linear intensity attenuation law for transmission loss: for `p ≠ 0` and `0 < p0`,
`10^(-TL / 10) = (‖p‖ / p₀)²`. -/
theorem rpow_ten_neg_transmissionLoss_div_ten {p : ℂ} {p0 : ℝ}
    (hp : p ≠ 0) (hp0 : 0 < p0) :
    (10 : ℝ) ^ (-transmissionLoss p p0 / 10) = (‖p‖ / p0) ^ (2 : ℕ) := by
  have hexp : -transmissionLoss p p0 / 10 = Real.logb 10 (‖p‖ / p0) * (2 : ℝ) := by
    rw [transmissionLoss_apply]; ring
  rw [hexp, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
    (div_pos (norm_pos_iff.mpr hp) hp0)]; norm_cast

/-- Exact consistency of `receivedLevel` and `transmissionLoss`: for `p ≠ 0`, `0 < p0`, and
`0 < pRef`, subtracting `transmissionLoss p p0` from `NLS = 20 log₁₀(p₀ / pRef)` yields
`NL = 20 log₁₀(‖p‖ / pRef)`. -/
theorem receivedLevel_transmissionLoss_eq {p : ℂ} {p0 pRef : ℝ}
    (hp : p ≠ 0) (hp0 : 0 < p0) (hpRef : 0 < pRef) :
    receivedLevel (20 * Real.logb 10 (p0 / pRef)) (transmissionLoss p p0) =
      20 * Real.logb 10 (‖p‖ / pRef) := by
  rw [receivedLevel_apply, transmissionLoss_apply]
  have hlog : Real.logb 10 (p0 / pRef) + Real.logb 10 (‖p‖ / p0) =
      Real.logb 10 (‖p‖ / pRef) := by
    rw [← Real.logb_mul (div_pos hp0 hpRef).ne' (div_pos (norm_pos_iff.mpr hp) hp0).ne',
      show (p0 / pRef) * (‖p‖ / p0) = ‖p‖ / pRef by field_simp [hp0.ne', hpRef.ne']]
  linarith

/-- Plane-wave intensity recovery: combining `exactRefIntensity = p_ref² / Z₀` with the passive
sonar equation and `transmissionLoss` recovers `‖p‖² / seawaterImpedance`. -/
theorem spectralIntensity_receivedLevel_eq_plane_wave {p : ℂ} {p0 : ℝ}
    (hp : p ≠ 0) (hp0 : 0 < p0) :
    spectralIntensity exactRefIntensity
        (receivedLevel (20 * Real.logb 10 (p0 / refPressure)) (transmissionLoss p p0)) =
      ‖p‖ ^ (2 : ℕ) / seawaterImpedance := by
  rw [receivedLevel_transmissionLoss_eq hp hp0 refPressure_pos, spectralIntensity_apply]
  have hexp : 20 * Real.logb 10 (‖p‖ / refPressure) / 10 =
      Real.logb 10 (‖p‖ / refPressure) * (2 : ℝ) := by ring
  have hpow : (10 : ℝ) ^ (Real.logb 10 (‖p‖ / refPressure) * (2 : ℝ)) =
      (‖p‖ / refPressure) ^ (2 : ℕ) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (div_pos (norm_pos_iff.mpr hp) refPressure_pos)]; norm_cast
  rw [hexp, hpow]; unfold exactRefIntensity
  field_simp [refPressure_pos.ne', seawaterImpedance_pos.ne']

/-- Spherical geometric spreading law: for `‖p‖ = p₀ / R` with `0 < p₀` and `0 < R`, transmission
loss equals `20 log₁₀ R` dB. -/
theorem transmissionLoss_spherical_spreading {p : ℂ} {p0 R : ℝ}
    (hp0 : 0 < p0) (hR : 0 < R) (hsph : ‖p‖ = p0 / R) :
    transmissionLoss p p0 = 20 * Real.logb 10 R := by
  rw [transmissionLoss_apply, hsph, show (p0 / R) / p0 = R⁻¹ by field_simp [hp0.ne', hR.ne'],
    Real.logb_inv]; ring

/-! ### Part 4: Marine Mammal Audiogram Functions and U-Shaped Curve Theorem -/

/-- The five underwater marine mammal hearing groups (with in-air carnivore groups omitted):
high-frequency cetaceans (`hf`), very-high-frequency cetaceans (`vhf`), sirenians (`si`),
phocid carnivores in water (`pcw`), and other marine carnivores in water (`ocw`). -/
inductive UnderwaterHearingGroup : Type
  | hf | vhf | si | pcw | ocw
  deriving DecidableEq, Repr

/-- Enumeration of all five `UnderwaterHearingGroup` values. -/
instance instFintypeUnderwaterHearingGroup : Fintype UnderwaterHearingGroup where
  elems := {.hf, .vhf, .si, .pcw, .ocw}
  complete x := by cases x <;> simp

@[simp]
theorem card_underwaterHearingGroup : Fintype.card UnderwaterHearingGroup = 5 := rfl

/-- Parameter tuple `(α₀, P₁, P₂, P₃, P₄)` for a composite mammalian audiogram curve. -/
@[ext]
structure AudiogramParams where
  /-- Baseline threshold offset parameter `α₀` (in dB re `1 μPa`). -/
  α0 : ℝ
  /-- Low-frequency roll-off slope parameter `P₁` (in dB per decade). -/
  p1 : ℝ
  /-- Low-frequency corner parameter `P₂` (in the same frequency unit as `f`). -/
  p2 : ℝ
  /-- High-frequency scale parameter `P₃` (in the same frequency unit as `f`). -/
  p3 : ℝ
  /-- High-frequency roll-off exponent `P₄` (dimensionless). -/
  p4 : ℝ

/-- Parameterized marine mammal detection-threshold audiogram
`α(f) = α₀ + P₁ log₁₀(1 + P₂ / f) + (f / P₃)^(P₄)` (in dB re `1 μPa`). -/
noncomputable def audiogram (q : AudiogramParams) (f : ℝ) : ℝ :=
  q.α0 + q.p1 * Real.logb 10 (1 + q.p2 / f) + (f / q.p3) ^ q.p4

theorem audiogram_def (q : AudiogramParams) :
    audiogram q = fun f ↦ q.α0 + q.p1 * Real.logb 10 (1 + q.p2 / f) + (f / q.p3) ^ q.p4 := rfl

@[simp, grind =]
theorem audiogram_apply (q : AudiogramParams) (f : ℝ) :
    audiogram q f = q.α0 + q.p1 * Real.logb 10 (1 + q.p2 / f) + (f / q.p3) ^ q.p4 := rfl

/-- Analytic derivative formula for `audiogram q` on `(0, ∞)`:
`α'(f) = -P₁ P₂ / (ln(10) · f · (f + P₂)) + (P₄ / P₃) · (f / P₃)^(P₄ - 1)`. -/
noncomputable def audiogramDeriv (q : AudiogramParams) (f : ℝ) : ℝ :=
  -q.p1 * q.p2 / (Real.log 10 * f * (f + q.p2)) + (q.p4 / q.p3) * (f / q.p3) ^ (q.p4 - 1)

theorem audiogramDeriv_def (q : AudiogramParams) :
    audiogramDeriv q = fun f ↦
      -q.p1 * q.p2 / (Real.log 10 * f * (f + q.p2)) +
        (q.p4 / q.p3) * (f / q.p3) ^ (q.p4 - 1) := rfl

@[simp, grind =]
theorem audiogramDeriv_apply (q : AudiogramParams) (f : ℝ) :
    audiogramDeriv q f =
      -q.p1 * q.p2 / (Real.log 10 * f * (f + q.p2)) +
        (q.p4 / q.p3) * (f / q.p3) ^ (q.p4 - 1) := rfl

/-- Exact differentiability of `audiogram q` at every positive frequency `f > 0` when `0 < q.p2`
and `0 < q.p3`. -/
theorem hasDerivAt_audiogram {q : AudiogramParams} {f : ℝ}
    (hp2 : 0 < q.p2) (hp3 : 0 < q.p3) (hf : 0 < f) :
    HasDerivAt (audiogram q) (audiogramDeriv q f) f := by
  have h1p : 0 < 1 + q.p2 / f := by positivity
  have hlog10 : Real.log 10 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hquot : HasDerivAt (fun x ↦ 1 + q.p2 / x) (-q.p2 / f ^ 2) f := by
    convert ((hasDerivAt_inv hf.ne').const_mul q.p2).const_add 1 using 1
    · ext x; rw [div_eq_mul_inv]
    · ring
  have hlogb : HasDerivAt (fun x ↦ q.α0 + q.p1 * Real.logb 10 (1 + q.p2 / x))
      (-q.p1 * q.p2 / (Real.log 10 * f * (f + q.p2))) f := by
    convert (((hquot.log h1p.ne').div_const (Real.log 10)).const_mul q.p1).const_add q.α0 using 1
    · ext x; simp [Real.logb]
    · have hfp2 : f + q.p2 ≠ 0 := (add_pos hf hp2).ne'
      field_simp [hf.ne', hfp2, hlog10, h1p.ne']
  have hlin : HasDerivAt (fun x ↦ x / q.p3) (1 / q.p3) f := by
    simpa using (hasDerivAt_id f).div_const q.p3
  have hrpow : HasDerivAt (fun x ↦ (x / q.p3) ^ q.p4)
      ((q.p4 / q.p3) * (f / q.p3) ^ (q.p4 - 1)) f := by
    convert hlin.rpow_const (Or.inl (div_pos hf hp3).ne') using 1; ring
  exact hlogb.fun_add hrpow

/-- Continuity of `audiogram q` on `(0, ∞)` when `0 < q.p2` and `0 < q.p3`. -/
theorem continuousOn_audiogram {q : AudiogramParams} (hp2 : 0 < q.p2) (hp3 : 0 < q.p3) :
    ContinuousOn (audiogram q) (Set.Ioi 0) :=
  fun _ hf ↦ (hasDerivAt_audiogram hp2 hp3 hf).continuousAt.continuousWithinAt

/-- Strict monotonicity of `audiogramDeriv q` on `(0, ∞)` for `0 < q.p1`, `0 < q.p2`, `0 < q.p3`,
and `1 ≤ q.p4`. -/
theorem strictMonoOn_audiogramDeriv {q : AudiogramParams}
    (hp1 : 0 < q.p1) (hp2 : 0 < q.p2) (hp3 : 0 < q.p3) (hp4 : 1 ≤ q.p4) :
    StrictMonoOn (audiogramDeriv q) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  simp only [Set.mem_Ioi] at hf₁ hf₂
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hden₁ : 0 < Real.log 10 * f₁ * (f₁ + q.p2) := by positivity
  have hden_lt : Real.log 10 * f₁ * (f₁ + q.p2) < Real.log 10 * f₂ * (f₂ + q.p2) := by
    have hmul : f₁ * (f₁ + q.p2) < f₂ * (f₂ + q.p2) :=
      mul_lt_mul'' hlt (by linarith) hf₁.le (by positivity)
    calc Real.log 10 * f₁ * (f₁ + q.p2) = Real.log 10 * (f₁ * (f₁ + q.p2)) := by ring
      _ < Real.log 10 * (f₂ * (f₂ + q.p2)) := mul_lt_mul_of_pos_left hmul hlog10
      _ = Real.log 10 * f₂ * (f₂ + q.p2) := by ring
  have hterm1 : -q.p1 * q.p2 / (Real.log 10 * f₁ * (f₁ + q.p2)) <
      -q.p1 * q.p2 / (Real.log 10 * f₂ * (f₂ + q.p2)) := by
    have hdiv := div_lt_div_of_pos_left (mul_pos hp1 hp2) hden₁ hden_lt
    linarith [show -q.p1 * q.p2 / (Real.log 10 * f₁ * (f₁ + q.p2)) =
        -(q.p1 * q.p2 / (Real.log 10 * f₁ * (f₁ + q.p2))) by ring,
      show -q.p1 * q.p2 / (Real.log 10 * f₂ * (f₂ + q.p2)) =
        -(q.p1 * q.p2 / (Real.log 10 * f₂ * (f₂ + q.p2))) by ring]
  have hterm2 : (q.p4 / q.p3) * (f₁ / q.p3) ^ (q.p4 - 1) ≤
      (q.p4 / q.p3) * (f₂ / q.p3) ^ (q.p4 - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hlt.le hp3.le) (by linarith))
      (div_nonneg (by linarith) hp3.le)
  exact add_lt_add_of_lt_of_le hterm1 hterm2

/-- Strict convexity of the marine mammal audiogram `audiogram q` across all positive frequencies
`Set.Ioi 0` whenever `0 < q.p1`, `0 < q.p2`, `0 < q.p3`, and `1 ≤ q.p4`. -/
theorem strictConvexOn_audiogram {q : AudiogramParams}
    (hp1 : 0 < q.p1) (hp2 : 0 < q.p2) (hp3 : 0 < q.p3) (hp4 : 1 ≤ q.p4) :
    StrictConvexOn ℝ (Set.Ioi 0) (audiogram q) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (continuousOn_audiogram hp2 hp3) ?_
  rw [interior_Ioi]
  exact (strictMonoOn_audiogramDeriv hp1 hp2 hp3 hp4).congr fun f hf ↦
    ((hasDerivAt_audiogram hp2 hp3 hf).deriv).symm

/-- Low-frequency boundary divergence of the audiogram: as `f → 0⁺`, `audiogram q f → +∞` when
`0 < q.p1`, `0 < q.p2`, and `0 < q.p3`. -/
theorem tendsto_audiogram_zero_right_atTop {q : AudiogramParams}
    (hp1 : 0 < q.p1) (hp2 : 0 < q.p2) (hp3 : 0 < q.p3) :
    Filter.Tendsto (audiogram q) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv : Filter.Tendsto (fun f : ℝ ↦ 1 + q.p2 / f)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.tendsto_atTop_add_const_left _ 1
      (Filter.Tendsto.const_mul_atTop hp2 tendsto_inv_nhdsGT_zero)
  have hlog : Filter.Tendsto (fun f : ℝ ↦ q.α0 + q.p1 * Real.logb 10 (1 + q.p2 / f))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ q.α0
      (Filter.Tendsto.const_mul_atTop hp1 ((Real.tendsto_logb_atTop (by norm_num)).comp hinv))
  refine Filter.tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
  simp only [audiogram_apply]; linarith [Real.rpow_nonneg (div_pos hf hp3).le q.p4]

/-- High-frequency boundary divergence of the audiogram: as `f → +∞`, `audiogram q f → +∞` when
`0 ≤ q.p1`, `0 ≤ q.p2`, `0 < q.p3`, and `0 < q.p4`. -/
theorem tendsto_audiogram_atTop_atTop {q : AudiogramParams}
    (hp1 : 0 ≤ q.p1) (hp2 : 0 ≤ q.p2) (hp3 : 0 < q.p3) (hp4 : 0 < q.p4) :
    Filter.Tendsto (audiogram q) Filter.atTop Filter.atTop := by
  have hrpow : Filter.Tendsto (fun f : ℝ ↦ q.α0 + (f / q.p3) ^ q.p4)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ q.α0
      ((tendsto_rpow_atTop hp4).comp (Filter.Tendsto.atTop_div_const hp3 Filter.tendsto_id))
  refine Filter.tendsto_atTop_mono' _ ?_ hrpow
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with f hf
  simp only [audiogram_apply]
  have hlog : 0 ≤ Real.logb 10 (1 + q.p2 / f) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (div_nonneg hp2 hf.le))
  nlinarith

/-- U-shaped curve theorem for marine mammal audiograms: for `0 < q.p1`, `0 < q.p2`, `0 < q.p3`,
and `1 ≤ q.p4`, there exists a unique optimal hearing frequency `f₀ > 0` where `audiogram q`
attains its global minimum on `(0, ∞)`. -/
theorem existsUnique_audiogram_min {q : AudiogramParams}
    (hp1 : 0 < q.p1) (hp2 : 0 < q.p2) (hp3 : 0 < q.p3) (hp4 : 1 ≤ q.p4) :
    ∃! f₀ : ℝ, 0 < f₀ ∧ ∀ f > 0, audiogram q f₀ ≤ audiogram q f := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hp4_pos : 0 < q.p4 := by linarith
  let f_low : ℝ := min (min q.p2 q.p3) (q.p1 * q.p3 / (4 * Real.log 10 * q.p4))
  have hfl_pos : 0 < f_low := lt_min (lt_min hp2 hp3) (by positivity)
  have hfl_le_p2 : f_low ≤ q.p2 := (min_le_left _ _).trans (min_le_left _ _)
  have hfl_le_p3 : f_low ≤ q.p3 := (min_le_left _ _).trans (min_le_right _ _)
  have hderiv_low : audiogramDeriv q f_low ≤ 0 := by
    rw [audiogramDeriv_apply]
    have h2_le : (q.p4 / q.p3) * (f_low / q.p3) ^ (q.p4 - 1) ≤ q.p4 / q.p3 :=
      mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one (by positivity) ((div_le_one hp3).mpr hfl_le_p3) (by linarith))
    have hden_le : Real.log 10 * f_low * (f_low + q.p2) ≤ 2 * Real.log 10 * q.p2 * f_low := by
      linarith [mul_le_mul_of_nonneg_left (show f_low + q.p2 ≤ 2 * q.p2 by linarith)
        (mul_nonneg hlog10.le hfl_pos.le)]
    have hfl_mul : f_low * (4 * Real.log 10 * q.p4) ≤ q.p1 * q.p3 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hden_pos : 0 < Real.log 10 * f_low * (f_low + q.p2) := by positivity
    have h1_ge : q.p4 / q.p3 ≤ q.p1 * q.p2 / (Real.log 10 * f_low * (f_low + q.p2)) := by
      rw [div_le_div_iff₀ hp3 hden_pos]; nlinarith [hp2, hden_le, hfl_mul]
    linarith [show -q.p1 * q.p2 / (Real.log 10 * f_low * (f_low + q.p2)) =
        -(q.p1 * q.p2 / (Real.log 10 * f_low * (f_low + q.p2))) by ring]
  let f_high : ℝ := max (max f_low q.p3) (q.p1 * q.p3 / (Real.log 10 * q.p4) + 1)
  have hfh_ge_fl : f_low ≤ f_high := (le_max_left _ _).trans (le_max_left _ _)
  have hfh_ge_p3 : q.p3 ≤ f_high := (le_max_right _ _).trans (le_max_left _ _)
  have hfh_pos : 0 < f_high := hfl_pos.trans_le hfh_ge_fl
  have hderiv_high : 0 ≤ audiogramDeriv q f_high := by
    rw [audiogramDeriv_apply]
    have h2_ge : q.p4 / q.p3 ≤ (q.p4 / q.p3) * (f_high / q.p3) ^ (q.p4 - 1) :=
      le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow ((one_le_div hp3).mpr hfh_ge_p3) (by linarith))
    have hfh_mul : q.p1 * q.p3 < f_high * (Real.log 10 * q.p4) :=
      (div_lt_iff₀ (by positivity)).mp
        (by linarith [le_max_right (max f_low q.p3) (q.p1 * q.p3 / (Real.log 10 * q.p4) + 1)])
    have hden_pos : 0 < Real.log 10 * f_high * (f_high + q.p2) := by positivity
    have h1_le : q.p1 * q.p2 / (Real.log 10 * f_high * (f_high + q.p2)) ≤ q.p4 / q.p3 := by
      rw [div_le_div_iff₀ hden_pos hp3]
      have hsub : Real.log 10 * q.p2 * f_high ≤ Real.log 10 * f_high * (f_high + q.p2) := by
        nlinarith [mul_pos hlog10 hfh_pos]
      nlinarith [hp2, hp4_pos, hfh_mul, hsub]
    linarith [show -q.p1 * q.p2 / (Real.log 10 * f_high * (f_high + q.p2)) =
        -(q.p1 * q.p2 / (Real.log 10 * f_high * (f_high + q.p2))) by ring]
  have hcont_deriv : ContinuousOn (audiogramDeriv q) (Set.Icc f_low f_high) := fun f hf ↦ by
    have hf_pos : 0 < f := hfl_pos.trans_le hf.1
    have hden_ne : Real.log 10 * f * (f + q.p2) ≠ 0 := by positivity
    exact ((continuousAt_const.div ((continuousAt_const.mul continuousAt_id).mul
      (continuousAt_id.add continuousAt_const)) hden_ne).add
      (continuousAt_const.mul ((continuousAt_id.div_const q.p3).rpow continuousAt_const
        (Or.inl (div_pos hf_pos hp3).ne')))).continuousWithinAt
  obtain ⟨f₀, hf₀_mem, hf₀_zero⟩ := intermediate_value_Icc hfh_ge_fl hcont_deriv
    ⟨hderiv_low, hderiv_high⟩
  have hf₀_pos : 0 < f₀ := hfl_pos.trans_le hf₀_mem.1
  have hmono_deriv := strictMonoOn_audiogramDeriv hp1 hp2 hp3 hp4
  have hanti_left : StrictAntiOn (audiogram q) (Set.Ioc 0 f₀) :=
    strictAntiOn_of_deriv_neg (convex_Ioc 0 f₀)
      ((continuousOn_audiogram hp2 hp3).mono Set.Ioc_subset_Ioi_self) fun f hf ↦ by
        have hf_ioo : f ∈ Set.Ioo 0 f₀ := by simpa [interior_Ioc] using hf
        rw [(hasDerivAt_audiogram hp2 hp3 hf_ioo.1).deriv, ← hf₀_zero]
        exact hmono_deriv hf_ioo.1 hf₀_pos hf_ioo.2
  have hmono_right : StrictMonoOn (audiogram q) (Set.Ici f₀) :=
    strictMonoOn_of_deriv_pos (convex_Ici f₀)
      ((continuousOn_audiogram hp2 hp3).mono fun _ hx ↦ hf₀_pos.trans_le hx) fun f hf ↦ by
        have hf_gt : f₀ < f := by simpa [interior_Ici] using hf
        rw [(hasDerivAt_audiogram hp2 hp3 (hf₀_pos.trans hf_gt)).deriv, ← hf₀_zero]
        exact hmono_deriv hf₀_pos (hf₀_pos.trans hf_gt) hf_gt
  have hstrict_min : ∀ f > 0, f ≠ f₀ → audiogram q f₀ < audiogram q f := fun f hf hne ↦
    hne.lt_or_gt.elim (fun hlt ↦ hanti_left ⟨hf, hlt.le⟩ ⟨hf₀_pos, le_rfl⟩ hlt)
      (fun hgt ↦ hmono_right le_rfl hgt.le hgt)
  refine ⟨f₀, ⟨hf₀_pos, fun f hf ↦ ?_⟩, fun f₁ ⟨hf₁_pos, hf₁_min⟩ ↦ ?_⟩
  · exact (eq_or_ne f f₀).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hstrict_min f hf hne).le
  · by_contra hne; exact (hstrict_min f₁ hf₁_pos hne).not_ge (hf₁_min f₀ hf₀_pos)

/-- Composite underwater mammalian audiogram parameters in **kilohertz (kHz)** following Southall
et al. (2019) for the five underwater hearing groups (`hf`, `vhf`, `si`, `pcw`, `ocw`). -/
def hearingGroupParamsKHz : UnderwaterHearingGroup → AudiogramParams
  | .hf  => { α0 := 46.2, p1 := 35.5, p2 := 25.9, p3 := 47.8, p4 := 3.56 }
  | .vhf => { α0 := 46.4, p1 := 42.3, p2 := 7.57, p3 := 126.0, p4 := 17.1 }
  | .si  => { α0 := 40.5, p1 := 37.3, p2 := 39.9, p3 := 3.8, p4 := 1.7 }
  | .pcw => { α0 := 43.7, p1 := 25.4, p2 := 1.52, p3 := 36.6, p4 := 2.46 }
  | .ocw => { α0 := 63.1, p1 := 30.1, p2 := 3.06, p3 := 11.8, p4 := 3.23 }

/-- Composite underwater mammalian audiogram parameters converted to **hertz (Hz)** (`P₂` and `P₃`
scaled by `1000` Hz/kHz) so `audiogram (hearingGroupParams g) f` evaluates directly at frequency
`f` in Hz, matching `rossSourceLevel`. -/
def hearingGroupParams (g : UnderwaterHearingGroup) : AudiogramParams :=
  let q := hearingGroupParamsKHz g
  { α0 := q.α0, p1 := q.p1, p2 := 1000 * q.p2, p3 := 1000 * q.p3, p4 := q.p4 }

/-- Unit-conversion invariance: evaluating `hearingGroupParams g` at `1000 * f_kHz` Hz equals
evaluating `hearingGroupParamsKHz g` at `f_kHz` kHz for every `f_kHz : ℝ`. -/
theorem audiogram_hearingGroupParams_eq_khz (g : UnderwaterHearingGroup) (f_kHz : ℝ) :
    audiogram (hearingGroupParams g) (1000 * f_kHz) =
      audiogram (hearingGroupParamsKHz g) f_kHz := by
  simp only [audiogram_apply, hearingGroupParams]
  rw [mul_div_mul_left _ _ (by norm_num : (1000 : ℝ) ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (1000 : ℝ) ≠ 0)]

/-- Every underwater hearing group satisfies the physical parameter bounds `0 < p1`, `0 < p2`,
`0 < p3`, and `1 ≤ p4`. -/
theorem hearingGroupParams_valid (g : UnderwaterHearingGroup) :
    0 < (hearingGroupParams g).p1 ∧ 0 < (hearingGroupParams g).p2 ∧
      0 < (hearingGroupParams g).p3 ∧ 1 ≤ (hearingGroupParams g).p4 := by
  cases g <;> simp [hearingGroupParams, hearingGroupParamsKHz] <;> norm_num

/-- For every one of the five underwater hearing groups, `audiogram (hearingGroupParams g)` is
strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_hearingGroup_audiogram (g : UnderwaterHearingGroup) :
    StrictConvexOn ℝ (Set.Ioi 0) (audiogram (hearingGroupParams g)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hearingGroupParams_valid g
  exact strictConvexOn_audiogram h1 h2 h3 h4

private lemma logb_ten_lt_three_halves_of_sq_lt {x : ℝ} (hx : 0 < x) (hsq : x ^ 2 < 1000) :
    Real.logb 10 x < 3 / 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx]
  have hrpow_pos : 0 < (10 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow_sq : ((10 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  by_contra! hge; linarith [pow_le_pow_left₀ hrpow_pos.le hge 2]

private lemma three_halves_lt_logb_ten_of_lt_sq {x : ℝ} (hx : 0 < x) (hsq : 1000 < x ^ 2) :
    (3 : ℝ) / 2 < Real.logb 10 x := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx]
  have hrpow_sq : ((10 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  by_contra! hle; linarith [pow_le_pow_left₀ hx.le hle 2]

/-- Phocid carnivores in water (`pcw`) exhibit a strictly lower detection-threshold audiogram at
low shipping frequency (`100` Hz) than all four other underwater hearing groups (`hf`, `vhf`, `si`,
`ocw`). -/
theorem pcw_audiogram_lt_at_100hz {g : UnderwaterHearingGroup} (hg : g ≠ .pcw) :
    audiogram (hearingGroupParams .pcw) 100 < audiogram (hearingGroupParams g) 100 := by
  have hpcw_lt : audiogram (hearingGroupParams .pcw) 100 < 82.8 := by
    simp only [audiogram_apply, hearingGroupParams, hearingGroupParamsKHz]
    have hlog := logb_ten_lt_three_halves_of_sq_lt (x := 1 + 1000 * (1.52 : ℝ) / 100)
      (by norm_num) (by norm_num)
    linarith [Real.rpow_lt_one (x := (100 : ℝ) / (1000 * 36.6)) (z := 2.46)
      (by norm_num) (by norm_num) (by norm_num)]
  cases g with
  | pcw => exact absurd rfl hg
  | hf =>
      refine hpcw_lt.trans (by
        simp only [audiogram_apply, hearingGroupParams, hearingGroupParamsKHz]
        have hlog : (2 : ℝ) < Real.logb 10 (1 + 1000 * (25.9 : ℝ) / 100) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / (1000 * 47.8)) (3.56 : ℝ)])
  | vhf =>
      refine hpcw_lt.trans (by
        simp only [audiogram_apply, hearingGroupParams, hearingGroupParamsKHz]
        have hlog := three_halves_lt_logb_ten_of_lt_sq (x := 1 + 1000 * (7.57 : ℝ) / 100)
          (by norm_num) (by norm_num)
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / (1000 * 126.0)) (17.1 : ℝ)])
  | si =>
      refine hpcw_lt.trans (by
        simp only [audiogram_apply, hearingGroupParams, hearingGroupParamsKHz]
        have hlog : (2 : ℝ) < Real.logb 10 (1 + 1000 * (39.9 : ℝ) / 100) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / (1000 * 3.8)) (1.7 : ℝ)])
  | ocw =>
      refine hpcw_lt.trans (by
        simp only [audiogram_apply, hearingGroupParams, hearingGroupParamsKHz]
        have hlog : (1 : ℝ) < Real.logb 10 (1 + 1000 * (3.06 : ℝ) / 100) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100 / (1000 * 11.8)) (3.23 : ℝ)])

/-! ### Part 5: Voyage URN Objective and Exact Fifth-Power Speed Factorization -/

/-- Voyage underwater radiated noise (URN) objective `J₁` summing audiogram-exceedance acoustic
intensity across `L` sailing legs (`i : Fin L`), `m` marine mammals (`j : Fin m`), and grid `κ`. -/
noncomputable def voyageNoiseObjective {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 : ℝ) (nls : Fin L → κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (df : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, i0 * (10 : ℝ) ^ ((receivedLevel (nls i k) (tl i j k) - α j k) / 10) * df k

theorem voyageNoiseObjective_def {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 : ℝ) (nls : Fin L → κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) (df : κ → ℝ) :
    voyageNoiseObjective i0 nls tl α df =
      ∑ i, ∑ j, ∑ k, i0 * (10 : ℝ) ^ ((receivedLevel (nls i k) (tl i j k) - α j k) / 10) *
        df k := rfl

@[simp, grind =]
theorem voyageNoiseObjective_apply {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 : ℝ) (nls : Fin L → κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) (df : κ → ℝ) :
    voyageNoiseObjective i0 nls tl α df =
      ∑ i, ∑ j, ∑ k, i0 * (10 : ℝ) ^ ((nls i k - tl i j k - α j k) / 10) * df k := rfl

/-- `voyageNoiseObjective` equals the leg-and-mammal sum of `totalAcousticIntensity` evaluated at
the audiogram-exceedance sound pressure levels `receivedLevel (nls i k) (tl i j k) - α j k`. -/
theorem voyageNoiseObjective_eq_sum_totalAcousticIntensity {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 : ℝ) (nls : Fin L → κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) (df : κ → ℝ) :
    voyageNoiseObjective i0 nls tl α df =
      ∑ i, ∑ j, totalAcousticIntensity i0 (fun k ↦ receivedLevel (nls i k) (tl i j k) - α j k)
        df := rfl

/-- Voyage URN objective `J₁(v)` specialized to Ross's near-field source level model as a function
of leg speed profile `v : Fin L → ℝ`. -/
noncomputable def rossVoyageNoiseObjective {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (v : Fin L → ℝ) : ℝ :=
  voyageNoiseObjective i0 (fun i k ↦ rossSourceLevel (v i) dt (freq k)) tl α df

theorem rossVoyageNoiseObjective_def {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (v : Fin L → ℝ) :
    rossVoyageNoiseObjective i0 dt freq df tl α v =
      voyageNoiseObjective i0 (fun i k ↦ rossSourceLevel (v i) dt (freq k)) tl α df := rfl

@[simp, grind =]
theorem rossVoyageNoiseObjective_apply {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (v : Fin L → ℝ) :
    rossVoyageNoiseObjective i0 dt freq df tl α v =
      ∑ i, ∑ j, ∑ k,
        i0 * (10 : ℝ) ^ ((rossSourceLevel (v i) dt (freq k) - tl i j k - α j k) / 10) * df k := rfl

/-- Per-leg speed-independent acoustic susceptibility weight `W_i` aggregating transmission loss
and mammalian audiogram sensitivity across all `m` mammals on sailing leg `i`. -/
noncomputable def legAcousticWeight {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (i : Fin L) : ℝ :=
  ∑ j, ∑ k, i0 * (10 : ℝ) ^ ((132 - tl i j k - α j k) / 10) *
    dt ^ ((3 : ℝ) / 2) * (freq k) ^ (-2 : ℝ) * df k

theorem legAcousticWeight_def {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) (i : Fin L) :
    legAcousticWeight i0 dt freq df tl α i =
      ∑ j, ∑ k, i0 * (10 : ℝ) ^ ((132 - tl i j k - α j k) / 10) *
        dt ^ ((3 : ℝ) / 2) * (freq k) ^ (-2 : ℝ) * df k := rfl

@[simp, grind =]
theorem legAcousticWeight_apply {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 dt : ℝ) (freq df : κ → ℝ) (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) (i : Fin L) :
    legAcousticWeight i0 dt freq df tl α i =
      ∑ j, ∑ k, i0 * (10 : ℝ) ^ ((132 - tl i j k - α j k) / 10) *
        dt ^ ((3 : ℝ) / 2) * (freq k) ^ (-2 : ℝ) * df k := rfl

/-- Fundamental fifth-power speed factorization of the Ross voyage noise objective: for positive
leg speeds `0 < v i`, positive displacement `0 < dt`, and positive frequencies `0 < freq k`,
`rossVoyageNoiseObjective` factors into `∑ i, W_i · (v_i / 10)⁵`. -/
theorem rossVoyageNoiseObjective_eq_sum_fifth_pow {L m : ℕ} {κ : Type*} [Fintype κ]
    (i0 : ℝ) {dt : ℝ} {freq : κ → ℝ} (df : κ → ℝ)
    (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) {v : Fin L → ℝ}
    (hv : ∀ i, 0 < v i) (hdt : 0 < dt) (hfreq : ∀ k, 0 < freq k) :
    rossVoyageNoiseObjective i0 dt freq df tl α v =
      ∑ i, legAcousticWeight i0 dt freq df tl α i * (v i / 10) ^ (5 : ℕ) := by
  have h10pos : (0 : ℝ) < 10 := by norm_num
  rw [rossVoyageNoiseObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [legAcousticWeight_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : (rossSourceLevel (v i) dt (freq k) - tl i j k - α j k) / 10 =
      rossSourceLevel (v i) dt (freq k) / 10 + (-tl i j k - α j k) / 10 := by ring
  have h132 : (132 - tl i j k - α j k) / 10 =
      (132 : ℝ) / 10 + (-tl i j k - α j k) / 10 := by ring
  rw [hexp, Real.rpow_add h10pos, rpow_ten_rossSourceLevel_div_ten (hv i) hdt (hfreq k),
    h132, Real.rpow_add h10pos]; ring

/-- Every per-leg acoustic susceptibility weight `legAcousticWeight` is strictly positive when
`[NeZero m]`, `[Nonempty κ]`, `0 < i0`, `0 < dt`, `∀ k, 0 < freq k`, and `∀ k, 0 < df k`. -/
theorem legAcousticWeight_pos {L m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] [Nonempty κ]
    {i0 dt : ℝ} {freq df : κ → ℝ} (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) (i : Fin L)
    (hi0 : 0 < i0) (hdt : 0 < dt) (hfreq : ∀ k, 0 < freq k) (hdf : ∀ k, 0 < df k) :
    0 < legAcousticWeight i0 dt freq df tl α i := by
  rw [legAcousticWeight_apply]
  refine Finset.sum_pos (fun j _ ↦ Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  exact mul_pos (mul_pos (mul_pos (mul_pos hi0 (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos hdt _)) (Real.rpow_pos_of_pos (hfreq k) _)) (hdf k)

/-- `rossVoyageNoiseObjective` is strictly positive when `[NeZero L]`, `[NeZero m]`,
`[Nonempty κ]`, `0 < i0`, and `∀ k, 0 < df k`. -/
theorem rossVoyageNoiseObjective_pos {L m : ℕ} [NeZero L] [NeZero m]
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {i0 : ℝ} (dt : ℝ) (freq : κ → ℝ) {df : κ → ℝ}
    (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ) (v : Fin L → ℝ)
    (hi0 : 0 < i0) (hdf : ∀ k, 0 < df k) :
    0 < rossVoyageNoiseObjective i0 dt freq df tl α v := by
  rw [rossVoyageNoiseObjective_apply]
  refine Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ Finset.sum_pos (fun k _ ↦ ?_)
    Finset.univ_nonempty) Finset.univ_nonempty) Finset.univ_nonempty
  exact mul_pos (mul_pos hi0 (Real.rpow_pos_of_pos (by norm_num) _)) (hdf k)

/-- Strict monotonicity of `rossVoyageNoiseObjective` in leg velocities on `(0, ∞)^L`: if
`0 < v₁ i ≤ v₂ i` for all legs `i` and `v₁ i₀ < v₂ i₀` on at least one leg `i₀`, then
`rossVoyageNoiseObjective` strictly increases. -/
theorem rossVoyageNoiseObjective_lt_of_speed_lt {L m : ℕ} [NeZero m]
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {i0 dt : ℝ} {freq df : κ → ℝ} (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    {v₁ v₂ : Fin L → ℝ} (hi0 : 0 < i0) (hdt : 0 < dt)
    (hfreq : ∀ k, 0 < freq k) (hdf : ∀ k, 0 < df k)
    (hv₁ : ∀ i, 0 < v₁ i) (hle : ∀ i, v₁ i ≤ v₂ i) (hlt : ∃ i, v₁ i < v₂ i) :
    rossVoyageNoiseObjective i0 dt freq df tl α v₁ <
      rossVoyageNoiseObjective i0 dt freq df tl α v₂ := by
  have hv₂ : ∀ i, 0 < v₂ i := fun i ↦ (hv₁ i).trans_le (hle i)
  rw [rossVoyageNoiseObjective_eq_sum_fifth_pow i0 df tl α hv₁ hdt hfreq,
    rossVoyageNoiseObjective_eq_sum_fifth_pow i0 df tl α hv₂ hdt hfreq]
  obtain ⟨i₀, hi₀⟩ := hlt
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (hv₁ i).le (by norm_num))
        (div_le_div_of_nonneg_right (hle i) (by norm_num)) 5)
      (legAcousticWeight_pos tl α i hi0 hdt hfreq hdf).le
  · exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (div_lt_div_of_pos_right hi₀ (by norm_num))
        (div_nonneg (hv₁ i₀).le (by norm_num)) (by norm_num))
      (legAcousticWeight_pos tl α i₀ hi0 hdt hfreq hdf)

private lemma strictConvexOn_pi_weighted_sum {L : ℕ} {D : Set ℝ} {φ : ℝ → ℝ} {W : Fin L → ℝ}
    (hφ : StrictConvexOn ℝ D φ) (hW : ∀ i, 0 < W i) :
    StrictConvexOn ℝ {x : Fin L → ℝ | ∀ i, x i ∈ D} (fun x ↦ ∑ i, W i * φ (x i)) := by
  have hconv_dom : Convex ℝ {x : Fin L → ℝ | ∀ i, x i ∈ D} :=
    fun x hx y hy a b ha hb hab i ↦ hφ.1 (hx i) (hy i) ha hb hab
  refine ⟨hconv_dom, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hc := hφ.convexOn.2 (hx i) (hy i) ha.le hb.le hab
    simp only [smul_eq_mul] at hc
    linarith [mul_le_mul_of_nonneg_left hc (hW i).le]
  · have hsc := hφ.2 (hx i₀) (hy i₀) hi₀ ha hb hab
    simp only [smul_eq_mul] at hsc
    linarith [mul_lt_mul_of_pos_left hsc (hW i₀)]

/-- Any positively weighted fifth-power speed functional `v ↦ ∑ i, W i * (v i / 10) ^ 5` is
strictly convex on `{v : Fin L → ℝ | ∀ i, 0 ≤ v i}`. -/
theorem strictConvexOn_weighted_fifth_pow {L : ℕ} {W : Fin L → ℝ} (hW : ∀ i, 0 < W i) :
    StrictConvexOn ℝ {v : Fin L → ℝ | ∀ i, 0 ≤ v i}
      (fun v ↦ ∑ i, W i * (v i / 10) ^ (5 : ℕ)) := by
  have hsingle : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ (x / 10) ^ (5 : ℕ)) := by
    have hpow := strictConvexOn_pow (n := 5) (by norm_num)
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hcomb : (a * x + b * y) / 10 = a * (x / 10) + b * (y / 10) := by ring
    simpa [smul_eq_mul, hcomb] using hpow.2 (div_nonneg hx (by norm_num))
      (div_nonneg hy (by norm_num)) (fun h ↦ hxy (by linarith)) ha hb hab
  exact strictConvexOn_pi_weighted_sum hsingle hW

/-- Strict convexity of `rossVoyageNoiseObjective` on the positive speed orthant
`{v : Fin L → ℝ | ∀ i, 0 < v i}` when `[NeZero m]`, `[Nonempty κ]`, `0 < i0`, `0 < dt`,
`∀ k, 0 < freq k`, and `∀ k, 0 < df k`. -/
theorem strictConvexOn_rossVoyageNoiseObjective {L m : ℕ} [NeZero m]
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {i0 dt : ℝ} {freq df : κ → ℝ} (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (hi0 : 0 < i0) (hdt : 0 < dt) (hfreq : ∀ k, 0 < freq k) (hdf : ∀ k, 0 < df k) :
    StrictConvexOn ℝ {v : Fin L → ℝ | ∀ i, 0 < v i}
      (rossVoyageNoiseObjective i0 dt freq df tl α) := by
  have hW : ∀ i, 0 < legAcousticWeight i0 dt freq df tl α i :=
    fun i ↦ legAcousticWeight_pos tl α i hi0 hdt hfreq hdf
  have hconv_pos : Convex ℝ {v : Fin L → ℝ | ∀ i, 0 < v i} :=
    fun _ hx _ hy _ _ ha hb hab i ↦ (convex_Ioi (0 : ℝ)) (hx i) (hy i) ha hb hab
  exact ((strictConvexOn_weighted_fifth_pow hW).subset (fun _ hv i ↦ (hv i).le) hconv_pos).congr
    fun v hv ↦ (rossVoyageNoiseObjective_eq_sum_fifth_pow i0 df tl α hv hdt hfreq).symm

/-- Single-leg slowness convexity: in slowness `u = 1 / v > 0`, the fifth-power kernel
`u ↦ ((1 / u) / 10) ^ 5 = 10⁻⁵ · u⁻⁵` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_slowness_fifth_pow_single :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ ((1 / u) / 10) ^ (5 : ℕ)) := by
  have hzpow : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u ^ (-5 : ℤ)) :=
    strictConvexOn_zpow (by norm_num) (by norm_num)
  have hrew : ∀ w : ℝ, w ≠ 0 →
      ((1 / w) / 10) ^ (5 : ℕ) = (10 : ℝ) ^ (-5 : ℤ) * w ^ (-5 : ℤ) := by
    intro w hw
    have hneg : (-5 : ℤ) = -((5 : ℕ) : ℤ) := rfl
    rw [hneg, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; field_simp [hw]
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hz := hzpow.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  have hpx : 0 < x := hx
  have hpy : 0 < y := hy
  have hcomb : 0 < a * x + b * y := by positivity
  rw [hrew _ hcomb.ne', hrew x hpx.ne', hrew y hpy.ne']
  linarith [mul_lt_mul_of_pos_left hz (by norm_num : (0 : ℝ) < (10 : ℝ) ^ (-5 : ℤ))]

/-- Any positively weighted slowness functional `u ↦ ∑ i, W i * ((1 / u i) / 10) ^ 5` is strictly
convex on `{u : Fin L → ℝ | ∀ i, 0 < u i}`. -/
theorem strictConvexOn_weighted_slowness_fifth_pow {L : ℕ} {W : Fin L → ℝ}
    (hW : ∀ i, 0 < W i) :
    StrictConvexOn ℝ {u : Fin L → ℝ | ∀ i, 0 < u i}
      (fun u ↦ ∑ i, W i * ((1 / u i) / 10) ^ (5 : ℕ)) :=
  strictConvexOn_pi_weighted_sum strictConvexOn_slowness_fifth_pow_single hW

/-- Strict convexity of `rossVoyageNoiseObjective` in leg slowness coordinates `u_i = 1 / v_i` on
`{u : Fin L → ℝ | ∀ i, 0 < u i}` when `[NeZero m]`, `[Nonempty κ]`, `0 < i0`, `0 < dt`,
`∀ k, 0 < freq k`, and `∀ k, 0 < df k`. -/
theorem strictConvexOn_rossVoyageNoiseObjective_slowness {L m : ℕ} [NeZero m]
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {i0 dt : ℝ} {freq df : κ → ℝ} (tl : Fin L → Fin m → κ → ℝ) (α : Fin m → κ → ℝ)
    (hi0 : 0 < i0) (hdt : 0 < dt) (hfreq : ∀ k, 0 < freq k) (hdf : ∀ k, 0 < df k) :
    StrictConvexOn ℝ {u : Fin L → ℝ | ∀ i, 0 < u i}
      (fun u ↦ rossVoyageNoiseObjective i0 dt freq df tl α (fun i ↦ 1 / u i)) := by
  have hW : ∀ i, 0 < legAcousticWeight i0 dt freq df tl α i :=
    fun i ↦ legAcousticWeight_pos tl α i hi0 hdt hfreq hdf
  refine (strictConvexOn_weighted_slowness_fifth_pow hW).congr fun u hu ↦ ?_
  exact (rossVoyageNoiseObjective_eq_sum_fifth_pow i0 df tl α
    (fun i ↦ one_div_pos.mpr (hu i)) hdt hfreq).symm

/-- Lowering mammal audiogram thresholds (`α' ≤ α` pointwise with strict inequality for at least
one mammal and frequency) strictly increases the per-leg weight `legAcousticWeight`. -/
theorem legAcousticWeight_lt_of_audiogram_lt {L m : ℕ} {κ : Type*} [Fintype κ]
    {i0 dt : ℝ} {freq df : κ → ℝ} (tl : Fin L → Fin m → κ → ℝ) {α' α : Fin m → κ → ℝ}
    (i : Fin L) (hi0 : 0 < i0) (hdt : 0 < dt)
    (hfreq : ∀ k, 0 < freq k) (hdf : ∀ k, 0 < df k)
    (hle : ∀ j k, α' j k ≤ α j k) (hlt : ∃ j k, α' j k < α j k) :
    legAcousticWeight i0 dt freq df tl α i <
      legAcousticWeight i0 dt freq df tl α' i := by
  obtain ⟨j₀, k₀, hjk₀⟩ := hlt
  have hterm_le : ∀ j k,
      i0 * (10 : ℝ) ^ ((132 - tl i j k - α j k) / 10) *
          dt ^ ((3 : ℝ) / 2) * (freq k) ^ (-2 : ℝ) * df k ≤
        i0 * (10 : ℝ) ^ ((132 - tl i j k - α' j k) / 10) *
          dt ^ ((3 : ℝ) / 2) * (freq k) ^ (-2 : ℝ) * df k := fun j k ↦ by
    have hr : (10 : ℝ) ^ ((132 - tl i j k - α j k) / 10) ≤
        (10 : ℝ) ^ ((132 - tl i j k - α' j k) / 10) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hle j k])
    have hc : 0 ≤ dt ^ ((3 : ℝ) / 2) * (freq k) ^ (-2 : ℝ) * df k :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hdt.le _) (Real.rpow_nonneg (hfreq k).le _))
        (hdf k).le
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hi0.le) hc]
  rw [legAcousticWeight_apply, legAcousticWeight_apply]
  refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_le j k)
    ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum (fun k _ ↦ hterm_le j₀ k)
      ⟨k₀, Finset.mem_univ k₀, ?_⟩⟩
  have hr : (10 : ℝ) ^ ((132 - tl i j₀ k₀ - α j₀ k₀) / 10) <
      (10 : ℝ) ^ ((132 - tl i j₀ k₀ - α' j₀ k₀) / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hc : 0 < dt ^ ((3 : ℝ) / 2) * (freq k₀) ^ (-2 : ℝ) * df k₀ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hdt _) (Real.rpow_pos_of_pos (hfreq k₀) _)) (hdf k₀)
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr hi0) hc]

/-- At `100` Hz under identical transmission loss, a phocid carnivore in water (`pcw`) yields a
strictly larger `legAcousticWeight` than any of the other four underwater hearing groups. -/
theorem pcw_legAcousticWeight_gt_at_100hz {i0 dt df₀ : ℝ}
    (tl : Fin 1 → Fin 1 → Unit → ℝ) (hi0 : 0 < i0) (hdt : 0 < dt) (hdf₀ : 0 < df₀)
    {g : UnderwaterHearingGroup} (hg : g ≠ .pcw) :
    legAcousticWeight i0 dt (fun _ : Unit ↦ 100) (fun _ ↦ df₀) tl
        (fun _ _ ↦ audiogram (hearingGroupParams g) 100) 0 <
      legAcousticWeight i0 dt (fun _ : Unit ↦ 100) (fun _ ↦ df₀) tl
        (fun _ _ ↦ audiogram (hearingGroupParams .pcw) 100) 0 :=
  legAcousticWeight_lt_of_audiogram_lt tl 0 hi0 hdt (fun _ ↦ by norm_num) (fun _ ↦ hdf₀)
    (fun _ _ ↦ (pcw_audiogram_lt_at_100hz hg).le) ⟨0, (), pcw_audiogram_lt_at_100hz hg⟩

end Papers.arxiv_2402_02647
