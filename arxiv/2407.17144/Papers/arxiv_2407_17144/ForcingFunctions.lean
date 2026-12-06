module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Benson, Justin T. Webster, "Resonance
   and Periodic Solutions for Harmonic Oscillators with General Forcing", arXiv:2407.17144 (v1),
   https://arxiv.org/abs/2407.17144v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17144.PeriodicCalculus

import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Non-Sinusoidal and Irrational-Period Forcing Profiles

Concrete periodic forcing functions for simple harmonic oscillators, establishing regularity,
boundedness, symmetries, minimal positive periods on `ℝ` and `[0, ∞)` (pointwise and
Lebesgue-almost-everywhere), piecewise-continuity structure, and exact Fourier mode integrals:
1. **Sawtooth / triangle-wave forcing**: `sawtoothUnit` and `sawtoothForcing`, with
   piecewise-linear formulas on `[0, 1]`, half-period anti-symmetry, continuity, minimal periods,
   and Fourier integrals (`integral_sawtoothForcing_four_sin`,
   `integral_sawtoothForcing_six_sin`, `integral_sin_pi_div_three_mul_sin_pi_eq_zero`,
   `integral_sawtoothForcing_two_pi_cos_half_pos`).
2. **Symmetric discontinuous step forcing**: `symmetricStepForcing`, with piecewise values on
   `[0, T₂)`, right-continuity, left-hand limits, finite interior breakpoint sets on `(0, T)`, jump
   discontinuity at `T₂ / 4`, minimal periods, and cosine/sine Fourier integrals for `T₂ = 2`.
3. **Half-wave rectified sine forcing**: `halfWaveSineForcing`, with continuity,
   nonnegativity, minimal period `4`, and cosine Fourier integral `-4 / (3 * π)`.
4. **Mode-cancelling step forcing**: `modeCancellingCoeffB > 1 / 2` and
   `modeCancellingStepForcing`, with right-continuity, left-hand limits, finite interior
   breakpoint sets, minimal period `1`, and vanishing of both `cos (2π t)` and `sin (2π t)` modes.
5. **Irrational period-ratio forcings**: `irrationalSineForcing` (minimal period `2`) and
   `absSineForcing` (minimal period `1 / 2`), with irrationality relative to `2π`
   (`irrational_two_div_two_pi`, `irrational_half_div_two_pi`) and nonvanishing cosine Fourier
   modes (`integral_irrationalSineForcing_cos_pos`, `integral_absSineForcing_cos_pos`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17144`:

* `sawtoothUnit`, `sawtoothForcing`, `continuous_sawtoothUnit`,
  `sawtoothUnit_add_half`, `hasMinimalPeriod_sawtoothForcing`,
  `hasAeMinimalPeriodOnIci_sawtoothForcing`, `integral_sawtoothForcing_four_sin`,
  `integral_sawtoothForcing_six_sin`, `integral_sin_pi_div_three_mul_sin_pi_eq_zero`,
  `integral_sawtoothForcing_two_pi_cos_half_pos`
* `symmetricStepForcing`, `rightContinuous_symmetricStepForcing`,
  `exists_leftLimit_symmetricStepForcing`,
  `exists_finset_Ioo_continuousAt_symmetricStepForcing`,
  `not_continuous_symmetricStepForcing`, `hasMinimalPeriod_symmetricStepForcing`,
  `hasAeMinimalPeriodOnIci_symmetricStepForcing`,
  `integral_symmetricStepForcing_two_cos`, `integral_symmetricStepForcing_two_sin`
* `halfWaveSineForcing`, `continuous_halfWaveSineForcing`,
  `hasMinimalPeriod_halfWaveSineForcing`, `hasAeMinimalPeriodOnIci_halfWaveSineForcing`,
  `integral_halfWaveSineForcing_cos`
* `modeCancellingCoeffB`, `half_lt_modeCancellingCoeffB`,
  `modeCancellingStepForcing`, `rightContinuous_modeCancellingStepForcing`,
  `exists_leftLimit_modeCancellingStepForcing`,
  `exists_finset_Ioo_continuousAt_modeCancellingStepForcing`,
  `hasMinimalPeriod_modeCancellingStepForcing`,
  `hasAeMinimalPeriodOnIci_modeCancellingStepForcing`,
  `integral_modeCancellingStepForcing_cos`, `integral_modeCancellingStepForcing_sin`
* `irrationalSineForcing`, `hasMinimalPeriod_irrationalSineForcing`,
  `hasAeMinimalPeriodOnIci_irrationalSineForcing`, `irrational_two_div_two_pi`,
  `integral_irrationalSineForcing_cos_pos`, `absSineForcing`, `hasMinimalPeriod_absSineForcing`,
  `hasAeMinimalPeriodOnIci_absSineForcing`, `irrational_half_div_two_pi`,
  `integral_absSineForcing_cos_pos`

## Source correspondence

* Isaac Benson and Justin T. Webster, *Resonance and Periodic Solutions for Harmonic Oscillators
  with General Forcing*, arXiv:2407.17144 (v1), Sections 4.1 and 4.2.1–4.2.5:
  * Sections 4.1 & 4.2.1 ($f_{st}$): `sawtoothUnit`, `sawtoothForcing`,
    `integral_sawtoothForcing_four_sin`, `integral_sawtoothForcing_six_sin`,
    `integral_sin_pi_div_three_mul_sin_pi_eq_zero`,
    `integral_sawtoothForcing_two_pi_cos_half_pos`.
  * Section 4.2.2 ($f_s$): `symmetricStepForcing`,
    `integral_symmetricStepForcing_two_cos`, `integral_symmetricStepForcing_two_sin`.
  * Section 4.2.3 ($f_a$): `halfWaveSineForcing`, `integral_halfWaveSineForcing_cos`.
  * Section 4.2.4 ($f_m$): `modeCancellingCoeffB`, `modeCancellingStepForcing`,
    `integral_modeCancellingStepForcing_cos`, `integral_modeCancellingStepForcing_sin`.
  * Section 4.2.5 ($f_i$, $f_j$): `irrationalSineForcing`, `irrational_two_div_two_pi`,
    `integral_irrationalSineForcing_cos_pos`, `absSineForcing`, `irrational_half_div_two_pi`,
    `integral_absSineForcing_cos_pos`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_17144
public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Private integration and unit-periodic step-function helpers -/

private lemma hasAeMinimalPeriodOnIci_of_continuous {f : ℝ → ℝ} {T : ℝ}
    (hf : HasMinimalPeriod f T) (hc : Continuous f) :
    HasAeMinimalPeriodOnIci f T :=
  hf.hasMinimalPeriodOnIci.hasAeMinimalPeriodOnIci_of_rightContinuous
    fun _ _ ↦ hc.continuousAt.continuousWithinAt
private lemma hasDerivAt_const_mul_cos (c ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.cos (ω * s)) (-c * ω * Real.sin (ω * t)) t := by
  convert ((hasDerivAt_const_mul ω).cos).const_mul c using 1; ring
private lemma hasDerivAt_const_mul_sin (c ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.sin (ω * s)) (c * ω * Real.cos (ω * t)) t := by
  convert ((hasDerivAt_const_mul ω).sin).const_mul c using 1; ring

private lemma integral_cos_mul {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.cos (ω * t)) = (Real.sin (ω * b) - Real.sin (ω * a)) / ω := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ (1 / ω) * Real.sin (ω * s))
      (Real.cos (ω * t)) t := fun t _ ↦ by
    convert hasDerivAt_const_mul_sin (1 / ω) ω t using 1; field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t ↦ Real.cos (ω * t)).intervalIntegrable a b)]; ring

private lemma integral_sin_mul {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.sin (ω * t)) = (Real.cos (ω * a) - Real.cos (ω * b)) / ω := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ (-1 / ω) * Real.cos (ω * s))
      (Real.sin (ω * t)) t := fun t _ ↦ by
    convert hasDerivAt_const_mul_cos (-1 / ω) ω t using 1; field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t ↦ Real.sin (ω * t)).intervalIntegrable a b)]; ring

private lemma integral_linear_mul_sin {ω : ℝ} (hω : ω ≠ 0) (p q a b : ℝ) :
    (∫ t in a..b, (p + q * t) * Real.sin (ω * t)) =
      (-(p + q * b) * Real.cos (ω * b) / ω + q * Real.sin (ω * b) / ω ^ 2) -
        (-(p + q * a) * Real.cos (ω * a) / ω + q * Real.sin (ω * a) / ω ^ 2) := by
  let F : ℝ → ℝ := fun s ↦ ((-p - q * s) / ω) * Real.cos (ω * s) + (q / ω ^ 2) * Real.sin (ω * s)
  have hd : ∀ t ∈ uIcc a b, HasDerivAt F ((p + q * t) * Real.sin (ω * t)) t := fun t _ ↦ by
    have hA : HasDerivAt (fun s ↦ (-p - q * s) / ω) (-q / ω) t := by
      convert ((hasDerivAt_const_mul q).const_sub (-p)).div_const ω using 1
    have hB : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
      convert (hasDerivAt_const_mul ω).cos using 1; ring
    have hd0 : HasDerivAt F ((-q / ω) * Real.cos (ω * t) +
        ((-p - q * t) / ω) * (-ω * Real.sin (ω * t)) +
        (q / ω ^ 2) * ω * Real.cos (ω * t)) t :=
      ((hA.mul hB).add (hasDerivAt_const_mul_sin (q / ω ^ 2) ω t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    convert hd0 using 1; field_simp [hω]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t ↦ (p + q * t) * Real.sin (ω * t)).intervalIntegrable a b)]
  dsimp only [F]; field_simp [hω]; ring

private lemma integral_linear_mul_cos {ω : ℝ} (hω : ω ≠ 0) (p q a b : ℝ) :
    (∫ t in a..b, (p + q * t) * Real.cos (ω * t)) =
      ((p + q * b) * Real.sin (ω * b) / ω + q * Real.cos (ω * b) / ω ^ 2) -
        ((p + q * a) * Real.sin (ω * a) / ω + q * Real.cos (ω * a) / ω ^ 2) := by
  let F : ℝ → ℝ := fun s ↦ ((p + q * s) / ω) * Real.sin (ω * s) + (q / ω ^ 2) * Real.cos (ω * s)
  have hd : ∀ t ∈ uIcc a b, HasDerivAt F ((p + q * t) * Real.cos (ω * t)) t := fun t _ ↦ by
    have hA : HasDerivAt (fun s ↦ (p + q * s) / ω) (q / ω) t := by
      convert ((hasDerivAt_const_mul q).const_add p).div_const ω using 1
    have hB : HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
      convert (hasDerivAt_const_mul ω).sin using 1; ring
    have hd0 : HasDerivAt F ((q / ω) * Real.sin (ω * t) +
        ((p + q * t) / ω) * (ω * Real.cos (ω * t)) +
        -(q / ω ^ 2) * ω * Real.sin (ω * t)) t :=
      ((hA.mul hB).add (hasDerivAt_const_mul_cos (q / ω ^ 2) ω t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    convert hd0 using 1; field_simp [hω]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t ↦ (p + q * t) * Real.cos (ω * t)).intervalIntegrable a b)]
  dsimp only [F]; field_simp [hω]

private lemma step_integral_piece {f φ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hφ : Continuous φ)
    (hf : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable (fun t ↦ f t * φ t) volume a b ∧
      (∫ t in a..b, f t * φ t) = c * ∫ t in a..b, φ t := by
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → f t * φ t = c * φ t := by
    rw [uIoc_of_le hab]
    have hno : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
    filter_upwards [hno] with t ht_ne ht_mem
    rw [hf t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩]
  have hae_rest : (fun t ↦ c * φ t) =ᵐ[volume.restrict (uIoc a b)] fun t ↦ f t * φ t :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun _ h hm ↦ (h hm).symm)
  exact ⟨((continuous_const.mul hφ).intervalIntegrable a b).congr_ae hae_rest,
    (intervalIntegral.integral_congr_ae hae).trans (intervalIntegral.integral_const_mul c _)⟩

private def StepRegularOn (g : ℝ → ℝ) (F : Finset ℝ) (a b : ℝ) : Prop :=
  (∀ u ∈ Ico a b, ∃ δ > 0, ∀ v ∈ Ico u (u + δ), g v = g u) ∧
  (∀ u ∈ Ioc a b, ∃ δ > 0, ∃ L : ℝ, ∀ v ∈ Ioo (u - δ) u, g v = L) ∧
  (∀ u ∈ Ico a b, u ∉ F → ContinuousAt g u)

private lemma stepRegularOn_const {g : ℝ → ℝ} {F : Finset ℝ} {a b c : ℝ} (ha : a ∈ F)
    (hg : ∀ t ∈ Ico a b, g t = c) : StepRegularOn g F a b :=
  ⟨fun u hu ↦ ⟨b - u, sub_pos.mpr hu.2, fun v hv ↦ by
      rw [hg v ⟨hu.1.trans hv.1, by linarith [hv.2]⟩, hg u hu]⟩,
   fun u hu ↦ ⟨u - a, sub_pos.mpr hu.1, c, fun v hv ↦
      hg v ⟨by linarith [hv.1], lt_of_lt_of_le hv.2 hu.2⟩⟩,
   fun u hu huF ↦ (continuousAt_const (y := c)).congr (Filter.mem_of_superset
      (Ioo_mem_nhds (lt_of_le_of_ne hu.1 fun h ↦ huF (h ▸ ha)) hu.2)
      fun v hv ↦ (hg v ⟨hv.1.le, hv.2⟩).symm)⟩

private lemma StepRegularOn.trans {g : ℝ → ℝ} {F : Finset ℝ} {a m b : ℝ}
    (h1 : StepRegularOn g F a m) (h2 : StepRegularOn g F m b) : StepRegularOn g F a b :=
  ⟨fun u hu ↦ if hum : u < m then h1.1 u ⟨hu.1, hum⟩ else h2.1 u ⟨not_lt.mp hum, hu.2⟩,
   fun u hu ↦ if hum : u ≤ m then h1.2.1 u ⟨hu.1, hum⟩ else h2.2.1 u ⟨not_le.mp hum, hu.2⟩,
   fun u hu huF ↦ if hum : u < m then h1.2.2 u ⟨hu.1, hum⟩ huF
      else h2.2.2 u ⟨not_lt.mp hum, hu.2⟩ huF⟩

private lemma StepRegularOn.rightContinuous_div {g : ℝ → ℝ} {F : Finset ℝ}
    (hreg : StepRegularOn g F 0 1) (hper : Function.Periodic g 1) {T₂ : ℝ} (hT₂ : 0 < T₂)
    (t : ℝ) : ContinuousWithinAt (fun s ↦ g (s / T₂)) (Ici t) t := by
  have hrc : ∀ x : ℝ, ContinuousWithinAt g (Ici x) x := fun x ↦ by
    let k : ℤ := ⌊x⌋
    let u : ℝ := x - (k : ℝ)
    obtain ⟨δ, hδ, hconst⟩ := hreg.1 u ⟨sub_nonneg.mpr (Int.floor_le x),
      by dsimp only [u]; linarith [Int.lt_floor_add_one x]⟩
    refine continuousWithinAt_const.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ico_mem_nhdsGE (lt_add_of_pos_right x hδ)) fun s hs ↦ ?_) rfl
    have h1 : g (s - (k : ℝ)) = g s := by simpa using hper.sub_int_mul_eq k
    have h2 : g u = g x := by simpa only [u, mul_one] using hper.sub_int_mul_eq k
    exact h1.symm.trans ((hconst (s - (k : ℝ))
      ⟨by dsimp only [u]; linarith [hs.1], by dsimp only [u]; linarith [hs.2]⟩).trans h2)
  exact (hrc (t / T₂)).comp (f := fun s : ℝ ↦ s / T₂)
    (continuous_id.div_const T₂).continuousWithinAt fun s hs ↦ div_le_div_of_nonneg_right hs hT₂.le

private lemma StepRegularOn.exists_leftLimit_div {g : ℝ → ℝ} {F : Finset ℝ}
    (hreg : StepRegularOn g F 0 1) (hper : Function.Periodic g 1) {T₂ : ℝ} (hT₂ : 0 < T₂)
    (t : ℝ) : ∃ L : ℝ, Tendsto (fun s ↦ g (s / T₂)) (𝓝[<] t) (𝓝 L) := by
  let m : ℤ := ⌈t / T₂⌉ - 1
  let u : ℝ := t / T₂ - (m : ℝ)
  have hu_mem : u ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> { dsimp only [u, m]; push_cast
                          linarith [Int.ceil_lt_add_one (t / T₂), Int.le_ceil (t / T₂)] }
  obtain ⟨δ, hδ, L, hconst⟩ := hreg.2.1 u hu_mem
  have hlim : Tendsto g (𝓝[<] (t / T₂)) (𝓝 L) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (t / T₂) hδ)] with s hs
    have hper_s : g (s - (m : ℝ)) = g s := by simpa using hper.sub_int_mul_eq m
    exact (hconst (s - (m : ℝ))
      ⟨by dsimp only [u]; linarith [hs.1], by dsimp only [u]; linarith [hs.2]⟩).symm.trans hper_s
  refine ⟨L, hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.div_const T₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with s hs using (div_lt_div_iff_of_pos_right hT₂).mpr hs

private lemma StepRegularOn.exists_finset_Ioo_continuousAt {g : ℝ → ℝ} {F : Finset ℝ}
    (hreg : StepRegularOn g F 0 1) (hper : Function.Periodic g 1)
    {T₂ : ℝ} (hT₂ : 0 < T₂) (T : ℝ) :
    ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
      ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt (fun s ↦ g (s / T₂)) t := by
  classical
  let N : ℕ := ⌊T / T₂⌋₊ + 1
  let B : Finset ℝ :=
    (((Finset.range N).product F).image fun p : ℕ × ℝ ↦ ((p.1 : ℝ) + p.2) * T₂).filter
      fun t : ℝ ↦ 0 < t ∧ t < T
  refine ⟨B, fun t ht ↦ (Finset.mem_filter.mp ht).2, fun t ht htB ↦ ?_⟩
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (div_pos ht.1 hT₂).le)
  let u : ℝ := t / T₂ - (k : ℝ)
  have hk_cast : (⌊t / T₂⌋ : ℝ) = (k : ℝ) := by exact_mod_cast hk
  have hk_lt : k < N := by
    have hle : (k : ℝ) ≤ T / T₂ := by
      rw [← hk_cast]
      exact (Int.floor_le (t / T₂)).trans ((div_lt_div_iff_of_pos_right hT₂).mpr ht.2).le
    have hk_le : k ≤ ⌊T / T₂⌋₊ := Nat.le_floor (by exact_mod_cast hle)
    dsimp only [N]; omega
  have hu_mem : u ∈ Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> { dsimp only [u]; rw [← hk_cast]
                          linarith [Int.floor_le (t / T₂), Int.lt_floor_add_one (t / T₂)] }
  have huF : u ∉ F := fun hu_in ↦ htB <| Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(k, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt, hu_in⟩, by
      dsimp only [u]; field_simp [hT₂.ne']; ring⟩, ht⟩
  have hg_shift : ContinuousAt (fun x : ℝ ↦ g (x - (k : ℝ))) (t / T₂) :=
    ContinuousAt.comp (g := g) (f := fun x : ℝ ↦ x - (k : ℝ)) (hreg.2.2 u hu_mem huF)
      (continuous_id.sub continuous_const).continuousAt
  have hg_div : ContinuousAt g (t / T₂) :=
    hg_shift.congr (Eventually.of_forall fun x ↦ by simpa using hper.sub_int_mul_eq (k : ℤ))
  exact ContinuousAt.comp (g := g) (f := fun s : ℝ ↦ s / T₂) hg_div
    (continuous_id.div_const T₂).continuousAt

private lemma not_continuousAt_of_left_jump {f : ℝ → ℝ} {a δ c : ℝ} (hδ : 0 < δ)
    (hleft : ∀ t ∈ Ico (a - δ) a, f t = c) (hne : f a ≠ c) : ¬ ContinuousAt f a := fun hc ↦ by
  let s : ℕ → ℝ := fun k ↦ a - δ * (1 / ((k : ℝ) + 1))
  have hs_lim : Tendsto s atTop (𝓝 a) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    simpa only [s, mul_zero, sub_zero] using (tendsto_const_nhds (x := a)).sub h0
  have hs_val : ∀ k : ℕ, f (s k) = c := fun k ↦ hleft (s k) <| by
    have hpos : 0 < δ * (1 / ((k : ℝ) + 1)) := by positivity
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact ⟨by dsimp only [s]; nlinarith, by dsimp only [s]; linarith⟩
  exact hne (tendsto_nhds_unique (hc.tendsto.comp hs_lim)
    (tendsto_const_nhds.congr fun k ↦ (hs_val k).symm))

private lemma hasMinimalPeriod_one_of_isolated_step {g : ℝ → ℝ} {a b val : ℝ}
    (hper : Function.Periodic g 1) (ha : 0 < a) (hab : a < b)
    (hon : ∀ u ∈ Ico a b, g u = val) (hleft : ∀ u ∈ Ico 0 a, g u ≠ val)
    (hright : ∀ u ∈ Ico b 1, g u ≠ val) : HasMinimalPeriod g 1 := by
  rw [hasMinimalPeriod_iff]
  refine ⟨zero_lt_one, hper, fun S hS₀ hS₁ hS ↦ ?_⟩
  rcases lt_or_ge S (b - a) with h1 | h1
  · let δ : ℝ := min (S / 2) (a / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hS₀) (half_pos ha)
    have hδ_S : δ ≤ S / 2 := min_le_left _ _
    have hδ_a : δ ≤ a / 2 := min_le_right _ _
    exact hleft (a - δ) ⟨by linarith, by linarith⟩
      ((hS (a - δ)).symm.trans (hon (a - δ + S) ⟨by linarith, by linarith⟩))
  · rcases lt_or_ge S (1 - a) with h2 | h2
    · exact hright (a + S) ⟨by linarith, by linarith⟩ ((hS a).trans (hon a ⟨le_rfl, hab⟩))
    · exact hleft (a + S - 1) ⟨by linarith, by linarith⟩ ((hper (a + S - 1)).symm.trans
        (by rw [sub_add_cancel]; exact (hS a).trans (hon a ⟨le_rfl, hab⟩)))

/-! ### Section 1: Sawtooth / triangle-wave forcing $f_{st}$ -/

/-- Unit-period symmetric triangle / sawtooth wave taking values in `[-1, 1]`, with zeros at
integers and half-integers, peak `1` at `1 / 4`, and trough `-1` at `3 / 4`. -/
@[nolint defsWithUnderscore]
noncomputable def sawtoothUnit (u : ℝ) : ℝ := 1 - 4 * |u - 1 / 4 - (⌊u + 1 / 4⌋ : ℝ)|

lemma sawtoothUnit_def (u : ℝ) :
    sawtoothUnit u = 1 - 4 * |u - 1 / 4 - (⌊u + 1 / 4⌋ : ℝ)| := by unfold sawtoothUnit; rfl

private lemma sawtoothUnit_eq_on_Icc_neg_quarter_three_quarters {u : ℝ}
    (hu : u ∈ Icc (-1 / 4 : ℝ) (3 / 4)) : sawtoothUnit u = 1 - 4 * |u - 1 / 4| := by
  rw [sawtoothUnit_def]
  rcases lt_or_eq_of_le hu.2 with hlt | rfl
  · have hfl : ⌊u + 1 / 4⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hu.1], by push_cast; linarith⟩
    rw [hfl, Int.cast_zero, sub_zero]
  · rw [show ⌊(3 / 4 : ℝ) + 1 / 4⌋ = 1 by norm_num]; norm_num

/-- On `[0, 1 / 4]`, `sawtoothUnit u = 4 * u`. -/
theorem sawtoothUnit_eq_of_mem_Icc_zero_quarter {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 4)) :
    sawtoothUnit u = 4 * u := by
  rw [sawtoothUnit_eq_on_Icc_neg_quarter_three_quarters ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    abs_of_nonpos (by linarith [hu.2])]; ring

/-- On `[1 / 4, 3 / 4]`, `sawtoothUnit u = 2 - 4 * u`. -/
theorem sawtoothUnit_eq_of_mem_Icc_quarter_three_quarters {u : ℝ}
    (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : sawtoothUnit u = 2 - 4 * u := by
  rw [sawtoothUnit_eq_on_Icc_neg_quarter_three_quarters ⟨by linarith [hu.1], hu.2⟩,
    abs_of_nonneg (by linarith [hu.1])]; ring

/-- On `[3 / 4, 1]`, `sawtoothUnit u = 4 * u - 4`. -/
theorem sawtoothUnit_eq_of_mem_Icc_three_quarters_one {u : ℝ} (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    sawtoothUnit u = 4 * u - 4 := by
  rw [sawtoothUnit_def]
  have hfl : ⌊u + 1 / 4⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩
  rw [hfl, Int.cast_one, abs_of_nonpos (by linarith [hu.2])]; ring

@[simp, grind =] lemma sawtoothUnit_zero : sawtoothUnit 0 = 0 := by
  rw [sawtoothUnit_eq_of_mem_Icc_zero_quarter ⟨le_rfl, by norm_num⟩]; ring
@[simp, grind =] lemma sawtoothUnit_quarter : sawtoothUnit 4⁻¹ = 1 := by
  rw [sawtoothUnit_eq_of_mem_Icc_zero_quarter ⟨by norm_num, by norm_num⟩]; ring
@[simp, grind =] lemma sawtoothUnit_half : sawtoothUnit 2⁻¹ = 0 := by
  rw [sawtoothUnit_eq_of_mem_Icc_quarter_three_quarters ⟨by norm_num, by norm_num⟩]; ring
@[simp, grind =] lemma sawtoothUnit_three_quarters : sawtoothUnit (3 / 4) = -1 := by
  rw [sawtoothUnit_eq_of_mem_Icc_quarter_three_quarters ⟨by norm_num, le_rfl⟩]; ring
@[simp, grind =] lemma sawtoothUnit_one : sawtoothUnit 1 = 0 := by
  rw [sawtoothUnit_eq_of_mem_Icc_three_quarters_one ⟨by norm_num, le_rfl⟩]; ring

/-- `sawtoothUnit` is periodic with period `1` on `ℝ`. -/
theorem sawtoothUnit_periodic : Function.Periodic sawtoothUnit 1 := fun u ↦ by
  rw [sawtoothUnit_def, sawtoothUnit_def, show u + 1 + 1 / 4 = (u + 1 / 4) + 1 by ring,
    Int.floor_add_one, Int.cast_add, Int.cast_one]; congr 2; ring_nf

private lemma sawtoothUnit_eq_on_Icc_quarter_five_quarters {u : ℝ}
    (hu : u ∈ Icc (1 / 4 : ℝ) (5 / 4)) : sawtoothUnit u = 4 * |u - 3 / 4| - 1 := by
  rcases le_total u (3 / 4) with hle | hge
  · rw [sawtoothUnit_eq_of_mem_Icc_quarter_three_quarters ⟨hu.1, hle⟩,
      abs_of_nonpos (by linarith)]; ring
  · have hper := sawtoothUnit_periodic (u - 1)
    rw [sub_add_cancel] at hper
    rw [hper, sawtoothUnit_eq_on_Icc_neg_quarter_three_quarters ⟨by linarith, by linarith [hu.2]⟩,
      abs_of_nonpos (by linarith [hu.2]), abs_of_nonneg (by linarith)]; ring

/-- `sawtoothUnit` is continuous on `ℝ`. -/
theorem continuous_sawtoothUnit : Continuous sawtoothUnit := by
  rw [continuous_iff_continuousAt]; intro x
  let k : ℤ := ⌊x⌋
  let u : ℝ := x - (k : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have hu1 : u < 1 := by dsimp only [u]; linarith [Int.lt_floor_add_one x]
  rcases lt_or_ge u (1 / 2) with hlt | hge
  · have hmem : Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 3 / 4) ∈ 𝓝 x :=
      Ioo_mem_nhds (by dsimp only [u] at hu0; linarith) (by dsimp only [u] at hlt; linarith)
    refine (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - 4 * |t - (k : ℝ) - 1 / 4|) x).congr
      (Filter.mem_of_superset hmem fun t ht ↦ ?_)
    exact (sawtoothUnit_eq_on_Icc_neg_quarter_three_quarters
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm.trans
      (by simpa using sawtoothUnit_periodic.sub_int_mul_eq k)
  · have hmem : Ioo ((k : ℝ) + 1 / 4) ((k : ℝ) + 5 / 4) ∈ 𝓝 x :=
      Ioo_mem_nhds (by dsimp only [u] at hge; linarith) (by dsimp only [u] at hu1; linarith)
    refine (by fun_prop : ContinuousAt (fun t : ℝ ↦ 4 * |t - (k : ℝ) - 3 / 4| - 1) x).congr
      (Filter.mem_of_superset hmem fun t ht ↦ ?_)
    exact (sawtoothUnit_eq_on_Icc_quarter_five_quarters
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm.trans
      (by simpa using sawtoothUnit_periodic.sub_int_mul_eq k)

/-- `sawtoothUnit` is bounded in magnitude by `1` everywhere on `ℝ`. -/
theorem abs_sawtoothUnit_le_one (u : ℝ) : |sawtoothUnit u| ≤ 1 := by
  rw [sawtoothUnit_def]
  have hlo : 0 ≤ u + 1 / 4 - (⌊u + 1 / 4⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
  have hhi : u + 1 / 4 - (⌊u + 1 / 4⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one (u + 1 / 4)]
  have habs : |u - 1 / 4 - (⌊u + 1 / 4⌋ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (u - 1 / 4 - (⌊u + 1 / 4⌋ : ℝ))]⟩

/-- `sawtoothUnit` is anti-periodic under translation by a half-period `1 / 2`. -/
theorem sawtoothUnit_add_half (u : ℝ) : sawtoothUnit (u + 1 / 2) = -sawtoothUnit u := by
  rw [sawtoothUnit_def, sawtoothUnit_def]
  let k : ℤ := ⌊u + 1 / 4⌋
  have hlo : (k : ℝ) ≤ u + 1 / 4 := Int.floor_le (u + 1 / 4)
  have hhi : u + 1 / 4 < (k : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 4)
  rcases lt_or_ge (u + 1 / 4) ((k : ℝ) + 1 / 2) with hlt | hge
  · have hfl : ⌊u + 1 / 2 + 1 / 4⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl, show (⌊u + 1 / 4⌋ : ℝ) = (k : ℝ) from rfl,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · have hfl : ⌊u + 1 / 2 + 1 / 4⌋ = k + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl, Int.cast_add, Int.cast_one, show (⌊u + 1 / 4⌋ : ℝ) = (k : ℝ) from rfl,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

/-- `sawtoothUnit` has minimal positive period `1` on `ℝ`. -/
theorem hasMinimalPeriod_sawtoothUnit : HasMinimalPeriod sawtoothUnit 1 := by
  rw [hasMinimalPeriod_iff]
  refine ⟨zero_lt_one, sawtoothUnit_periodic, fun S hS₀ hS₁ hper ↦ ?_⟩
  have hval := hper (1 / 4)
  rw [one_div, sawtoothUnit_quarter, sawtoothUnit_eq_on_Icc_quarter_five_quarters
    ⟨by norm_num; linarith, by norm_num; linarith⟩] at hval
  linarith [(abs_lt.mpr ⟨by linarith, by linarith⟩ : |1 / 4 + S - 3 / 4| < 1 / 2)]

/-- Scaled sawtooth / triangle-wave forcing of period `T₂`: `sawtoothUnit (t / T₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def sawtoothForcing (T₂ t : ℝ) : ℝ := sawtoothUnit (t / T₂)
lemma sawtoothForcing_def (T₂ t : ℝ) : sawtoothForcing T₂ t = sawtoothUnit (t / T₂) := by
  unfold sawtoothForcing; rfl
@[simp, grind =] lemma sawtoothForcing_zero (T₂ : ℝ) : sawtoothForcing T₂ 0 = 0 := by
  rw [sawtoothForcing_def, zero_div, sawtoothUnit_zero]
/-- `sawtoothForcing T₂` is continuous on `ℝ`. -/
theorem continuous_sawtoothForcing (T₂ : ℝ) : Continuous (sawtoothForcing T₂) := by
  unfold sawtoothForcing; exact continuous_sawtoothUnit.comp (continuous_id.div_const T₂)
/-- `sawtoothForcing T₂` is bounded in magnitude by `1` everywhere on `ℝ`. -/
theorem abs_sawtoothForcing_le_one (T₂ t : ℝ) : |sawtoothForcing T₂ t| ≤ 1 := by
  rw [sawtoothForcing_def]; exact abs_sawtoothUnit_le_one (t / T₂)
/-- For `T₂ > 0`, `sawtoothForcing T₂` has minimal positive period `T₂` on `ℝ`. -/
theorem hasMinimalPeriod_sawtoothForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    HasMinimalPeriod (sawtoothForcing T₂) T₂ := by
  have h := hasMinimalPeriod_sawtoothUnit.comp_mul_left (one_div_pos.mpr hT₂)
  rw [one_div_one_div] at h; convert h using 1; ext t; rw [sawtoothForcing_def, one_div_mul_eq_div]
/-- For `T₂ > 0`, `sawtoothForcing T₂` is periodic with period `T₂` on `ℝ`. -/
theorem periodic_sawtoothForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    Function.Periodic (sawtoothForcing T₂) T₂ := (hasMinimalPeriod_sawtoothForcing hT₂).periodic
/-- For `T₂ > 0`, `sawtoothForcing T₂` has minimal positive period `T₂` on `[0, ∞)`. -/
theorem hasMinimalPeriodOnIci_sawtoothForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    HasMinimalPeriodOnIci (sawtoothForcing T₂) T₂ :=
  (hasMinimalPeriod_sawtoothForcing hT₂).hasMinimalPeriodOnIci
/-- For `T₂ > 0`, `sawtoothForcing T₂` has almost-everywhere minimal positive period `T₂` on
`[0, ∞)`. -/
theorem hasAeMinimalPeriodOnIci_sawtoothForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    HasAeMinimalPeriodOnIci (sawtoothForcing T₂) T₂ :=
  hasAeMinimalPeriodOnIci_of_continuous (hasMinimalPeriod_sawtoothForcing hT₂)
    (continuous_sawtoothForcing T₂)

private lemma sawtoothForcing_split_three {T₂ : ℝ} (hT₂ : 0 < T₂) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t in (0 : ℝ)..T₂, sawtoothForcing T₂ t * φ t) =
      (∫ t in (0 : ℝ)..(T₂ / 4), (0 + (4 / T₂) * t) * φ t) +
      ((∫ t in (T₂ / 4)..(3 * T₂ / 4), (2 + (-4 / T₂) * t) * φ t) +
        ∫ t in (3 * T₂ / 4)..T₂, (-4 + (4 / T₂) * t) * φ t) := by
  have hcont : Continuous fun t : ℝ ↦ sawtoothForcing T₂ t * φ t :=
    (continuous_sawtoothForcing T₂).mul hφ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := T₂ / 4)
      (hcont.intervalIntegrable 0 (T₂ / 4)) (hcont.intervalIntegrable (T₂ / 4) T₂),
    ← intervalIntegral.integral_add_adjacent_intervals (a := T₂ / 4) (b := 3 * T₂ / 4)
      (hcont.intervalIntegrable (T₂ / 4) (3 * T₂ / 4))
      (hcont.intervalIntegrable (3 * T₂ / 4) T₂)]
  refine congrArg₂ _ (intervalIntegral.integral_congr fun t ht ↦ ?_)
    (congrArg₂ _ (intervalIntegral.integral_congr fun t ht ↦ ?_)
      (intervalIntegral.integral_congr fun t ht ↦ ?_))
  · rw [uIcc_of_le (by linarith)] at ht
    rw [sawtoothForcing_def, sawtoothUnit_eq_of_mem_Icc_zero_quarter
      ⟨div_nonneg ht.1 hT₂.le, (div_le_div_iff₀ hT₂ (by norm_num)).mpr (by linarith [ht.2])⟩]; ring
  · rw [uIcc_of_le (by linarith)] at ht
    rw [sawtoothForcing_def, sawtoothUnit_eq_of_mem_Icc_quarter_three_quarters
      ⟨(div_le_div_iff₀ (by norm_num) hT₂).mpr (by linarith [ht.1]),
        (div_le_div_iff₀ hT₂ (by norm_num)).mpr (by linarith [ht.2])⟩]; ring
  · rw [uIcc_of_le (by linarith)] at ht
    rw [sawtoothForcing_def, sawtoothUnit_eq_of_mem_Icc_three_quarters_one
      ⟨(div_le_div_iff₀ (by norm_num) hT₂).mpr (by linarith [ht.1]),
        (div_le_one hT₂).mpr ht.2⟩]; ring

private lemma integral_sawtoothForcing_mul_sin {T₂ ω : ℝ} (hT₂ : 0 < T₂) (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..T₂, sawtoothForcing T₂ t * Real.sin (ω * t)) =
      4 / (T₂ * ω ^ 2) * (2 * Real.sin (ω * (T₂ / 4)) -
        2 * Real.sin (ω * (3 * T₂ / 4)) + Real.sin (ω * T₂)) := by
  rw [sawtoothForcing_split_three hT₂ (by fun_prop), integral_linear_mul_sin hω,
    integral_linear_mul_sin hω, integral_linear_mul_sin hω]
  simp only [mul_zero, add_zero, Real.sin_zero]; field_simp [hT₂.ne', hω]; ring

/-- Period-matched sawtooth Fourier sine integral (`T₂ = 4`, `ω₀ = π / 2`):
`∫ t in 0..4, sawtoothForcing 4 t * sin (π / 2 * t) = 16 / π ^ 2`. -/
theorem integral_sawtoothForcing_four_sin :
    ∫ t in (0 : ℝ)..4, sawtoothForcing 4 t * Real.sin (Real.pi / 2 * t) = 16 / Real.pi ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_sawtoothForcing_mul_sin (by norm_num) (div_ne_zero hpi two_ne_zero),
    show Real.pi / 2 * (4 / 4) = Real.pi / 2 by ring,
    show Real.pi / 2 * (3 * 4 / 4) = Real.pi + Real.pi / 2 by ring,
    show Real.pi / 2 * 4 = 2 * Real.pi by ring,
    Real.sin_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi, Real.sin_two_pi]
  field_simp [hpi]; ring

/-- The period-matched sawtooth Fourier sine integral over `[0, 4]` is nonzero. -/
theorem integral_sawtoothForcing_four_sin_ne_zero :
    ∫ t in (0 : ℝ)..4, sawtoothForcing 4 t * Real.sin (Real.pi / 2 * t) ≠ 0 := by
  rw [integral_sawtoothForcing_four_sin]; positivity

/-- Integer-multiple-period sawtooth Fourier sine integral (`T₂ = 6`, `ω₀ = π`, `T₂ / T₁ = 3`):
`∫ t in 0..6, sawtoothForcing 6 t * sin (π * t) = -8 / (3 * π ^ 2)`. -/
theorem integral_sawtoothForcing_six_sin :
    ∫ t in (0 : ℝ)..6, sawtoothForcing 6 t * Real.sin (Real.pi * t) =
      -8 / (3 * Real.pi ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_sawtoothForcing_mul_sin (by norm_num) hpi,
    show Real.pi * (6 / 4) = Real.pi + Real.pi / 2 by ring,
    show Real.pi * (3 * 6 / 4) = Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
    show Real.pi * 6 = (6 : ℕ) * Real.pi by push_cast; ring,
    Real.sin_add_pi_div_two, Real.cos_pi, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two,
    Real.sin_nat_mul_pi]
  field_simp [hpi]; ring

/-- The integer-multiple-period sawtooth Fourier sine integral over `[0, 6]` is nonzero. -/
theorem integral_sawtoothForcing_six_sin_ne_zero :
    ∫ t in (0 : ℝ)..6, sawtoothForcing 6 t * Real.sin (Real.pi * t) ≠ 0 := by
  rw [integral_sawtoothForcing_six_sin]; exact div_ne_zero (by norm_num) (by positivity)

/-- Orthogonality contrast on `[0, 6]`: unlike `sawtoothForcing 6`, the pure sinusoid
`sin (π / 3 * t)` of period `6` is orthogonal to `sin (π * t)` over `[0, 6]`. -/
theorem integral_sin_pi_div_three_mul_sin_pi_eq_zero :
    ∫ t in (0 : ℝ)..6, Real.sin (Real.pi / 3 * t) * Real.sin (Real.pi * t) = 0 := by
  refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
    (integral_sin_two_pi_div_mul_sin_eq_zero (by norm_num : (0 : ℝ) < 6)
      (m := 3) (n := 1) (by decide))
  congr 1 <;> { congr 1; push_cast; ring }

/-- For `T₂ = 2π` and `ω₀ = 1 / 2`, the cosine projection over `[0, 2π]` is strictly positive:
`0 < ∫ t in 0..(2π), sawtoothForcing (2π) t * cos (1 / 2 * t)`. -/
theorem integral_sawtoothForcing_two_pi_cos_half_pos :
    0 < ∫ t in (0 : ℝ)..(2 * Real.pi), sawtoothForcing (2 * Real.pi) t * Real.cos (1 / 2 * t) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hω : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hval : (∫ t in (0 : ℝ)..(2 * Real.pi),
      sawtoothForcing (2 * Real.pi) t * Real.cos (1 / 2 * t)) =
      16 * (Real.sqrt 2 - 1) / Real.pi := by
    rw [sawtoothForcing_split_three Real.two_pi_pos (by fun_prop), integral_linear_mul_cos hω,
      integral_linear_mul_cos hω, integral_linear_mul_cos hω]
    simp only [mul_zero, add_zero, Real.sin_zero, Real.cos_zero]
    rw [show (1 / 2 : ℝ) * (2 * Real.pi / 4) = Real.pi / 4 by ring,
      show (1 / 2 : ℝ) * (3 * (2 * Real.pi) / 4) = Real.pi - Real.pi / 4 by ring,
      show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi, Real.cos_pi, Real.cos_pi_div_four]
    field_simp [hpi]; ring
  rw [hval]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  exact div_pos (by linarith) Real.pi_pos

/-! ### Section 2: Symmetric discontinuous step forcing $f_s$ -/

/-- Symmetric discontinuous step forcing of period `T₂`, equal to `1` on `[0, T₂ / 4)` and
`[3 * T₂ / 4, T₂)` and `0` on `[T₂ / 4, 3 * T₂ / 4)`. -/
@[nolint defsWithUnderscore]
noncomputable def symmetricStepForcing (T₂ t : ℝ) : ℝ :=
  let u := t - (⌊t / T₂⌋ : ℝ) * T₂
  if u < T₂ / 4 ∨ 3 * T₂ / 4 ≤ u then 1 else 0

lemma symmetricStepForcing_def (T₂ t : ℝ) :
    symmetricStepForcing T₂ t =
      let u := t - (⌊t / T₂⌋ : ℝ) * T₂
      if u < T₂ / 4 ∨ 3 * T₂ / 4 ≤ u then 1 else 0 := by unfold symmetricStepForcing; rfl

@[simp, grind =] lemma symmetricStepForcing_zero (T₂ : ℝ) : symmetricStepForcing T₂ 0 = 1 := by
  rw [symmetricStepForcing_def]
  simp only [zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero, ite_eq_left_iff, not_or,
    not_lt, not_le]; intro h; linarith [h.1, h.2]

private lemma symmetricStepForcing_eq_one_div {T₂ : ℝ} (hT₂ : 0 < T₂) (t : ℝ) :
    symmetricStepForcing T₂ t = symmetricStepForcing 1 (t / T₂) := by
  rw [symmetricStepForcing_def, symmetricStepForcing_def]; dsimp only; simp only [div_one, mul_one]
  have h1 : t - (⌊t / T₂⌋ : ℝ) * T₂ < T₂ / 4 ↔ t / T₂ - (⌊t / T₂⌋ : ℝ) < 1 / 4 := by
    rw [show t / T₂ - (⌊t / T₂⌋ : ℝ) = (t - (⌊t / T₂⌋ : ℝ) * T₂) / T₂ by
      field_simp [hT₂.ne'], div_lt_iff₀ hT₂]; ring_nf
  have h2 : 3 * T₂ / 4 ≤ t - (⌊t / T₂⌋ : ℝ) * T₂ ↔ 3 / 4 ≤ t / T₂ - (⌊t / T₂⌋ : ℝ) := by
    rw [show t / T₂ - (⌊t / T₂⌋ : ℝ) = (t - (⌊t / T₂⌋ : ℝ) * T₂) / T₂ by
      field_simp [hT₂.ne'], le_div_iff₀ hT₂]; ring_nf
  split_ifs with ha hb hb <;> tauto

private lemma symmetricStepForcing_on_Ico (T₂ t : ℝ) (hT₂ : 0 < T₂) (ht : t ∈ Ico 0 T₂) :
    symmetricStepForcing T₂ t = if t < T₂ / 4 ∨ 3 * T₂ / 4 ≤ t then 1 else 0 := by
  have hfl : ⌊t / T₂⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact div_nonneg ht.1 hT₂.le,
    by push_cast; rw [zero_add, div_lt_one hT₂]; exact ht.2⟩
  rw [symmetricStepForcing_def]; dsimp only; rw [hfl, Int.cast_zero, zero_mul, sub_zero]

/-- On `[0, T₂ / 4)`, `symmetricStepForcing T₂ t = 1`. -/
theorem symmetricStepForcing_eq_one_of_mem_Ico_zero_quarter {T₂ t : ℝ}
    (ht : t ∈ Ico 0 (T₂ / 4)) : symmetricStepForcing T₂ t = 1 := by
  have hT₂ : 0 < T₂ := by linarith [ht.1, ht.2]
  rw [symmetricStepForcing_on_Ico T₂ t hT₂ ⟨ht.1, by linarith [ht.2]⟩]
  split_ifs with h <;> [rfl; exact absurd (Or.inl ht.2) h]

/-- On `[T₂ / 4, 3 * T₂ / 4)`, `symmetricStepForcing T₂ t = 0`. -/
theorem symmetricStepForcing_eq_zero_of_mem_Ico_quarter_three_quarters {T₂ t : ℝ}
    (ht : t ∈ Ico (T₂ / 4) (3 * T₂ / 4)) : symmetricStepForcing T₂ t = 0 := by
  have hT₂ : 0 < T₂ := by linarith [ht.1, ht.2]
  rw [symmetricStepForcing_on_Ico T₂ t hT₂ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  split_ifs with h
  · rcases h with h | h <;> linarith [ht.1, ht.2]
  · rfl

/-- On `[3 * T₂ / 4, T₂)`, `symmetricStepForcing T₂ t = 1`. -/
theorem symmetricStepForcing_eq_one_of_mem_Ico_three_quarters_period {T₂ t : ℝ}
    (ht : t ∈ Ico (3 * T₂ / 4) T₂) : symmetricStepForcing T₂ t = 1 := by
  have hT₂ : 0 < T₂ := by linarith [ht.1, ht.2]
  rw [symmetricStepForcing_on_Ico T₂ t hT₂ ⟨by linarith [ht.1], ht.2⟩]
  split_ifs with h <;> [rfl; exact absurd (Or.inr ht.1) h]

/-- `symmetricStepForcing T₂` is nonnegative everywhere on `ℝ`. -/
theorem symmetricStepForcing_nonneg (T₂ t : ℝ) : 0 ≤ symmetricStepForcing T₂ t := by
  rw [symmetricStepForcing_def]; dsimp only; split_ifs <;> norm_num
/-- `symmetricStepForcing T₂` is bounded in magnitude by `1` everywhere on `ℝ`. -/
theorem abs_symmetricStepForcing_le_one (T₂ t : ℝ) : |symmetricStepForcing T₂ t| ≤ 1 := by
  rw [symmetricStepForcing_def]; dsimp only; split_ifs <;> norm_num

private lemma periodic_symmetricStepForcing_one :
    Function.Periodic (symmetricStepForcing 1) 1 := fun x ↦ by
  rw [symmetricStepForcing_def, symmetricStepForcing_def]; dsimp only; simp only [div_one, mul_one]
  have hsub : x + 1 - (⌊x + 1⌋ : ℝ) = x - (⌊x⌋ : ℝ) := by
    rw [Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  rw [hsub]

private lemma exists_stepRegularOn_symmetricStepForcing_one :
    ∃ F : Finset ℝ, StepRegularOn (symmetricStepForcing 1) F 0 1 := by
  classical
  refine ⟨{0, 1 / 4, 3 / 4}, StepRegularOn.trans (m := 1 / 4)
    (stepRegularOn_const (by simp) fun _ ↦ symmetricStepForcing_eq_one_of_mem_Ico_zero_quarter) <|
    StepRegularOn.trans (m := 3 / 4)
      (stepRegularOn_const (by simp) fun _ hv ↦
        symmetricStepForcing_eq_zero_of_mem_Ico_quarter_three_quarters ⟨hv.1, by linarith [hv.2]⟩)
      (stepRegularOn_const (by simp) fun _ hv ↦
        symmetricStepForcing_eq_one_of_mem_Ico_three_quarters_period ⟨by linarith [hv.1], hv.2⟩)⟩

/-- For `T₂ > 0`, `symmetricStepForcing T₂` is periodic with period `T₂` on `ℝ`. -/
theorem periodic_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    Function.Periodic (symmetricStepForcing T₂) T₂ := fun t ↦ by
  rw [symmetricStepForcing_eq_one_div hT₂, symmetricStepForcing_eq_one_div hT₂,
    show (t + T₂) / T₂ = t / T₂ + 1 by field_simp [hT₂.ne'], periodic_symmetricStepForcing_one]

/-- For `T₂ > 0`, `symmetricStepForcing T₂` is right-continuous at every `t ∈ ℝ`. -/
theorem rightContinuous_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) (t : ℝ) :
    ContinuousWithinAt (symmetricStepForcing T₂) (Ici t) t := by
  obtain ⟨_, hreg⟩ := exists_stepRegularOn_symmetricStepForcing_one
  exact (hreg.rightContinuous_div periodic_symmetricStepForcing_one hT₂ t).congr
    (fun s _ ↦ symmetricStepForcing_eq_one_div hT₂ s) (symmetricStepForcing_eq_one_div hT₂ t)

/-- For `T₂ > 0`, `symmetricStepForcing T₂` admits a finite left-hand limit at every `t ∈ ℝ`. -/
theorem exists_leftLimit_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) (t : ℝ) :
    ∃ L : ℝ, Tendsto (symmetricStepForcing T₂) (𝓝[<] t) (𝓝 L) := by
  obtain ⟨_, hreg⟩ := exists_stepRegularOn_symmetricStepForcing_one
  obtain ⟨L, hL⟩ := hreg.exists_leftLimit_div periodic_symmetricStepForcing_one hT₂ t
  exact ⟨L, hL.congr fun s ↦ (symmetricStepForcing_eq_one_div hT₂ s).symm⟩

/-- For `T₂ > 0` and every `T`, `symmetricStepForcing T₂` is continuous at all points of `(0, T)`
outside a finite interior breakpoint set `B ⊆ (0, T)`. -/
theorem exists_finset_Ioo_continuousAt_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) (T : ℝ) :
    ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
      ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt (symmetricStepForcing T₂) t := by
  obtain ⟨_, hreg⟩ := exists_stepRegularOn_symmetricStepForcing_one
  obtain ⟨B, hB_sub, hB_cont⟩ :=
    hreg.exists_finset_Ioo_continuousAt periodic_symmetricStepForcing_one hT₂ T
  exact ⟨B, hB_sub, fun t ht htB ↦ (hB_cont t ht htB).congr
    (Eventually.of_forall fun s ↦ (symmetricStepForcing_eq_one_div hT₂ s).symm)⟩

/-- For `T₂ > 0`, `symmetricStepForcing T₂` has a jump discontinuity at `T₂ / 4`. -/
theorem not_continuousAt_symmetricStepForcing_quarter {T₂ : ℝ} (hT₂ : 0 < T₂) :
    ¬ ContinuousAt (symmetricStepForcing T₂) (T₂ / 4) :=
  not_continuousAt_of_left_jump (δ := T₂ / 4) (c := 1) (by positivity)
    (fun _ ht ↦ symmetricStepForcing_eq_one_of_mem_Ico_zero_quarter ⟨by linarith [ht.1], ht.2⟩)
    (by rw [symmetricStepForcing_eq_zero_of_mem_Ico_quarter_three_quarters ⟨le_rfl, by linarith⟩]
        norm_num)

/-- For `T₂ > 0`, `symmetricStepForcing T₂` is not continuous on `ℝ`. -/
theorem not_continuous_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    ¬ Continuous (symmetricStepForcing T₂) :=
  fun hc ↦ not_continuousAt_symmetricStepForcing_quarter hT₂ hc.continuousAt

/-- For `T₂ > 0`, `symmetricStepForcing T₂` has minimal positive period `T₂` on `ℝ`. -/
theorem hasMinimalPeriod_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    HasMinimalPeriod (symmetricStepForcing T₂) T₂ := by
  have h1 : HasMinimalPeriod (symmetricStepForcing 1) 1 :=
    hasMinimalPeriod_one_of_isolated_step (a := 1 / 4) (b := 3 / 4) (val := 0)
      periodic_symmetricStepForcing_one (by norm_num) (by norm_num)
      (fun _ hu ↦ symmetricStepForcing_eq_zero_of_mem_Ico_quarter_three_quarters
        ⟨hu.1, by linarith [hu.2]⟩)
      (fun _ hu ↦ by rw [symmetricStepForcing_eq_one_of_mem_Ico_zero_quarter hu]; norm_num)
      (fun _ hu ↦ by rw [symmetricStepForcing_eq_one_of_mem_Ico_three_quarters_period
        ⟨by linarith [hu.1], hu.2⟩]; norm_num)
  have h := h1.comp_mul_left (one_div_pos.mpr hT₂)
  rw [one_div_one_div] at h
  convert h using 1; ext t; rw [symmetricStepForcing_eq_one_div hT₂, one_div_mul_eq_div]

/-- For `T₂ > 0`, `symmetricStepForcing T₂` has minimal positive period `T₂` on `[0, ∞)`. -/
theorem hasMinimalPeriodOnIci_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    HasMinimalPeriodOnIci (symmetricStepForcing T₂) T₂ :=
  (hasMinimalPeriod_symmetricStepForcing hT₂).hasMinimalPeriodOnIci

/-- For `T₂ > 0`, `symmetricStepForcing T₂` has almost-everywhere minimal positive period `T₂` on
`[0, ∞)`. -/
theorem hasAeMinimalPeriodOnIci_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    HasAeMinimalPeriodOnIci (symmetricStepForcing T₂) T₂ :=
  (hasMinimalPeriodOnIci_symmetricStepForcing hT₂).hasAeMinimalPeriodOnIci_of_rightContinuous
    fun t _ ↦ rightContinuous_symmetricStepForcing hT₂ t

private lemma integral_symmetricStepForcing_two_mul_trig {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t in (0 : ℝ)..2, symmetricStepForcing 2 t * φ t) =
      (∫ t in (0 : ℝ)..(1 / 2), φ t) + ∫ t in (3 / 2 : ℝ)..2, φ t := by
  obtain ⟨hi1, hI1⟩ := step_integral_piece (f := symmetricStepForcing 2) (c := 1) (a := 0)
    (b := 1 / 2) (by norm_num) hφ fun _ ht ↦
      symmetricStepForcing_eq_one_of_mem_Ico_zero_quarter ⟨ht.1.le, by linarith [ht.2]⟩
  obtain ⟨hi2, hI2⟩ := step_integral_piece (f := symmetricStepForcing 2) (c := 0) (a := 1 / 2)
    (b := 3 / 2) (by norm_num) hφ fun _ ht ↦
      symmetricStepForcing_eq_zero_of_mem_Ico_quarter_three_quarters
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hi3, hI3⟩ := step_integral_piece (f := symmetricStepForcing 2) (c := 1) (a := 3 / 2)
    (b := 2) (by norm_num) hφ fun _ ht ↦
      symmetricStepForcing_eq_one_of_mem_Ico_three_quarters_period ⟨by linarith [ht.1], ht.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
    ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3, hI1, hI2, hI3]; ring

/-- Period-matched symmetric step cosine Fourier integral (`T₂ = 2`, `ω₀ = π`):
`∫ t in 0..2, symmetricStepForcing 2 t * cos (π * t) = 2 / π`. -/
theorem integral_symmetricStepForcing_two_cos :
    ∫ t in (0 : ℝ)..2, symmetricStepForcing 2 t * Real.cos (Real.pi * t) = 2 / Real.pi := by
  rw [integral_symmetricStepForcing_two_mul_trig (by fun_prop),
    integral_cos_mul Real.pi_ne_zero, integral_cos_mul Real.pi_ne_zero, mul_zero, Real.sin_zero,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show Real.pi * (3 / 2) = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi,
    show Real.pi * 2 = 2 * Real.pi by ring, Real.sin_two_pi]; ring

/-- The period-matched symmetric step cosine Fourier integral over `[0, 2]` is nonzero. -/
theorem integral_symmetricStepForcing_two_cos_ne_zero :
    ∫ t in (0 : ℝ)..2, symmetricStepForcing 2 t * Real.cos (Real.pi * t) ≠ 0 := by
  rw [integral_symmetricStepForcing_two_cos]; positivity

/-- Evenness of `symmetricStepForcing 2` across `t = 1` makes its sine Fourier integral vanish:
`∫ t in 0..2, symmetricStepForcing 2 t * sin (π * t) = 0`. -/
theorem integral_symmetricStepForcing_two_sin :
    ∫ t in (0 : ℝ)..2, symmetricStepForcing 2 t * Real.sin (Real.pi * t) = 0 := by
  rw [integral_symmetricStepForcing_two_mul_trig (by fun_prop),
    integral_sin_mul Real.pi_ne_zero, integral_sin_mul Real.pi_ne_zero, mul_zero, Real.cos_zero,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    show Real.pi * (3 / 2) = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two, Real.sin_pi,
    show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi]; ring

/-! ### Section 3: Half-wave rectified sine forcing $f_a$ -/

/-- Half-wave rectified sine forcing `t ↦ max (sin (π / 2 * t)) 0` of minimal period `4`. -/
@[nolint defsWithUnderscore]
noncomputable def halfWaveSineForcing (t : ℝ) : ℝ := max (Real.sin (Real.pi / 2 * t)) 0
lemma halfWaveSineForcing_def (t : ℝ) :
    halfWaveSineForcing t = max (Real.sin (Real.pi / 2 * t)) 0 := by unfold halfWaveSineForcing; rfl
@[simp, grind =] lemma halfWaveSineForcing_zero : halfWaveSineForcing 0 = 0 := by
  rw [halfWaveSineForcing_def, mul_zero, Real.sin_zero, max_self]
@[simp, grind =] lemma halfWaveSineForcing_one : halfWaveSineForcing 1 = 1 := by
  rw [halfWaveSineForcing_def, mul_one, Real.sin_pi_div_two, max_eq_left zero_le_one]
@[simp, grind =] lemma halfWaveSineForcing_two : halfWaveSineForcing 2 = 0 := by
  rw [halfWaveSineForcing_def, show Real.pi / 2 * 2 = Real.pi by ring, Real.sin_pi, max_self]
/-- `halfWaveSineForcing` is continuous on `ℝ`. -/
theorem continuous_halfWaveSineForcing : Continuous halfWaveSineForcing := by
  unfold halfWaveSineForcing; fun_prop
/-- `halfWaveSineForcing` is nonnegative everywhere on `ℝ`. -/
theorem halfWaveSineForcing_nonneg (t : ℝ) : 0 ≤ halfWaveSineForcing t := by
  rw [halfWaveSineForcing_def]; exact le_max_right _ _
/-- `halfWaveSineForcing` is bounded in magnitude by `1` everywhere on `ℝ`. -/
theorem abs_halfWaveSineForcing_le_one (t : ℝ) : |halfWaveSineForcing t| ≤ 1 := by
  rw [abs_of_nonneg (halfWaveSineForcing_nonneg t), halfWaveSineForcing_def]
  exact max_le (Real.sin_le_one _) zero_le_one
/-- `halfWaveSineForcing` is periodic with period `4` on `ℝ`. -/
theorem periodic_halfWaveSineForcing : Function.Periodic halfWaveSineForcing 4 := fun t ↦ by
  rw [halfWaveSineForcing_def, halfWaveSineForcing_def,
    show Real.pi / 2 * (t + 4) = Real.pi / 2 * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- `halfWaveSineForcing` has minimal positive period `4` on `ℝ`. -/
theorem hasMinimalPeriod_halfWaveSineForcing :
    HasMinimalPeriod halfWaveSineForcing 4 := by
  rw [hasMinimalPeriod_iff]
  refine ⟨by norm_num, periodic_halfWaveSineForcing, fun S hS₀ hS₄ hper ↦ ?_⟩
  have h1 := hper 1; rw [halfWaveSineForcing_one, halfWaveSineForcing_def] at h1
  have hsin : Real.sin (Real.pi / 2 * (1 + S)) = 1 := by
    rcases max_choice (Real.sin (Real.pi / 2 * (1 + S))) 0 with hmax | hmax <;> linarith
  have hcos : Real.cos (Real.pi / 2 * S) = 1 := by
    rwa [show Real.pi / 2 * (1 + S) = Real.pi / 2 * S + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two] at hsin
  have hpos : 0 < Real.pi / 2 * S := mul_pos (half_pos Real.pi_pos) hS₀
  have hlt : Real.pi / 2 * S < 2 * Real.pi := by nlinarith [Real.pi_pos]
  linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) hlt).mp hcos]

/-- `halfWaveSineForcing` has minimal positive period `4` on `[0, ∞)`. -/
theorem hasMinimalPeriodOnIci_halfWaveSineForcing :
    HasMinimalPeriodOnIci halfWaveSineForcing 4 :=
  hasMinimalPeriod_halfWaveSineForcing.hasMinimalPeriodOnIci

/-- `halfWaveSineForcing` has almost-everywhere minimal positive period `4` on `[0, ∞)`. -/
theorem hasAeMinimalPeriodOnIci_halfWaveSineForcing :
    HasAeMinimalPeriodOnIci halfWaveSineForcing 4 :=
  hasAeMinimalPeriodOnIci_of_continuous hasMinimalPeriod_halfWaveSineForcing
    continuous_halfWaveSineForcing

/-- Nonnegative half-wave rectified sine cosine Fourier integral (`T₂ = 4`, `ω₀ = π`,
`T₂ / T₁ = 2`): `∫ t in 0..4, halfWaveSineForcing t * cos (π * t) = -4 / (3 * π)`. -/
theorem integral_halfWaveSineForcing_cos :
    ∫ t in (0 : ℝ)..4, halfWaveSineForcing t * Real.cos (Real.pi * t) = -4 / (3 * Real.pi) := by
  have hcont : Continuous fun t : ℝ ↦ halfWaveSineForcing t * Real.cos (Real.pi * t) :=
    continuous_halfWaveSineForcing.mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (2 : ℝ))
      (hcont.intervalIntegrable 0 2) (hcont.intervalIntegrable 2 4)]
  have h1 : (∫ t in (0 : ℝ)..2, halfWaveSineForcing t * Real.cos (Real.pi * t)) =
      ∫ t in (0 : ℝ)..2, ((1 / 2 : ℝ) * Real.sin (3 * Real.pi / 2 * t) -
        (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rw [halfWaveSineForcing_def, max_eq_left (Real.sin_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩)]
    have hadd := Real.sin_add (Real.pi / 2 * t) (Real.pi * t)
    have hsub := Real.sin_sub (Real.pi / 2 * t) (Real.pi * t)
    rw [show Real.pi / 2 * t + Real.pi * t = 3 * Real.pi / 2 * t by ring] at hadd
    rw [show Real.pi / 2 * t - Real.pi * t = -(Real.pi / 2 * t) by ring, Real.sin_neg] at hsub
    linarith
  have h2 : (∫ t in (2 : ℝ)..4, halfWaveSineForcing t * Real.cos (Real.pi * t)) = 0 := by
    rw [show (∫ t in (2 : ℝ)..4, halfWaveSineForcing t * Real.cos (Real.pi * t)) =
        ∫ _ in (2 : ℝ)..4, (0 : ℝ) from intervalIntegral.integral_congr fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by norm_num)] at ht
    have hnn := Real.sin_nonneg_of_mem_Icc (x := Real.pi / 2 * t - Real.pi)
      ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
    rw [Real.sin_sub_pi] at hnn; rw [halfWaveSineForcing_def, max_eq_right (by linarith), zero_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h1, h2, add_zero,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 2)
      ((by fun_prop : Continuous _).intervalIntegrable 0 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_mul (by positivity : 3 * Real.pi / 2 ≠ 0),
    integral_sin_mul (by positivity : Real.pi / 2 ≠ 0), mul_zero, mul_zero, Real.cos_zero,
    show 3 * Real.pi / 2 * 2 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi,
    show Real.pi / 2 * 2 = Real.pi by ring, Real.cos_pi]
  field_simp [hpi]; ring

/-- The half-wave rectified sine cosine Fourier integral over `[0, 4]` is nonzero. -/
theorem integral_halfWaveSineForcing_cos_ne_zero :
    ∫ t in (0 : ℝ)..4, halfWaveSineForcing t * Real.cos (Real.pi * t) ≠ 0 := by
  rw [integral_halfWaveSineForcing_cos]; exact div_ne_zero (by norm_num) (by positivity)

/-! ### Section 4: Mode-cancelling step forcing $f_m$ -/

/-- Upper step amplitude `B` of the unit-period mode-cancelling step forcing, calibrated against
`A = 1 / 2` on `[3 / 8, 7 / 8)` so that the `cos (2π x)` mode cancels over `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def modeCancellingCoeffB : ℝ :=
  -(∫ x in (3 / 8 : ℝ)..(7 / 8 : ℝ), Real.cos (2 * Real.pi * x)) /
    (2 * ∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x))

lemma modeCancellingCoeffB_def :
    modeCancellingCoeffB =
      -(∫ x in (3 / 8 : ℝ)..(7 / 8 : ℝ), Real.cos (2 * Real.pi * x)) /
        (2 * ∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x)) := by
  unfold modeCancellingCoeffB; rfl

private lemma integral_cos_one_sixteenth_three_sixteenths :
    (∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x)) =
      (Real.sin (3 * Real.pi / 8) - Real.sin (Real.pi / 8)) / (2 * Real.pi) := by
  rw [integral_cos_mul Real.two_pi_pos.ne',
    show 2 * Real.pi * (3 / 16) = 3 * Real.pi / 8 by ring,
    show 2 * Real.pi * (1 / 16) = Real.pi / 8 by ring]

private lemma integral_cos_one_sixteenth_three_sixteenths_pos :
    0 < ∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x) := by
  rw [integral_cos_one_sixteenth_three_sixteenths]
  exact div_pos (sub_pos.mpr (Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
    Real.two_pi_pos

private lemma integral_cos_three_eighths_seven_eighths :
    (∫ x in (3 / 8 : ℝ)..(7 / 8 : ℝ), Real.cos (2 * Real.pi * x)) =
      (Real.sin (7 * Real.pi / 4) - Real.sin (3 * Real.pi / 4)) / (2 * Real.pi) := by
  rw [integral_cos_mul Real.two_pi_pos.ne',
    show 2 * Real.pi * (7 / 8) = 7 * Real.pi / 4 by ring,
    show 2 * Real.pi * (3 / 8) = 3 * Real.pi / 4 by ring]

/-- Strict amplitude ordering `1 / 2 < modeCancellingCoeffB` (`0 < A < B` for `A = 1 / 2`). -/
theorem half_lt_modeCancellingCoeffB : (1 / 2 : ℝ) < modeCancellingCoeffB := by
  rw [modeCancellingCoeffB_def,
    lt_div_iff₀ (mul_pos two_pos integral_cos_one_sixteenth_three_sixteenths_pos)]
  have hI₁ : 1 / 2 * (2 * ∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x)) <
      1 / (2 * Real.pi) := by
    rw [show (1 / 2 : ℝ) * (2 * ∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x)) =
        ∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x) by ring,
      integral_cos_one_sixteenth_three_sixteenths]
    refine div_lt_div_of_pos_right ?_ Real.two_pi_pos
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 8) (by positivity)
      (by linarith [Real.pi_pos])
    linarith [Real.sin_le_one (3 * Real.pi / 8)]
  have hI₂ : 1 / (2 * Real.pi) <
      -(∫ x in (3 / 8 : ℝ)..(7 / 8 : ℝ), Real.cos (2 * Real.pi * x)) := by
    rw [integral_cos_three_eighths_seven_eighths,
      show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_four,
      show (-(Real.sqrt 2 / 2) - Real.sqrt 2 / 2) / (2 * Real.pi) =
        -(Real.sqrt 2 / (2 * Real.pi)) by ring, neg_neg]
    refine div_lt_div_of_pos_right ?_ Real.two_pi_pos
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  exact hI₁.trans hI₂

/-- `modeCancellingCoeffB` is strictly positive. -/
theorem modeCancellingCoeffB_pos : 0 < modeCancellingCoeffB :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans half_lt_modeCancellingCoeffB

/-- Unit-period mode-cancelling step forcing equal to `modeCancellingCoeffB` on `[1 / 16, 3 / 16)`,
`1 / 2` on `[3 / 8, 7 / 8)`, and `0` elsewhere on `[0, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def modeCancellingStepForcing (t : ℝ) : ℝ :=
  let u := t - (⌊t⌋ : ℝ)
  if 1 / 16 ≤ u ∧ u < 3 / 16 then modeCancellingCoeffB
  else if 3 / 8 ≤ u ∧ u < 7 / 8 then (1 / 2 : ℝ)
  else 0

lemma modeCancellingStepForcing_def (t : ℝ) :
    modeCancellingStepForcing t =
      let u := t - (⌊t⌋ : ℝ)
      if 1 / 16 ≤ u ∧ u < 3 / 16 then modeCancellingCoeffB
      else if 3 / 8 ≤ u ∧ u < 7 / 8 then (1 / 2 : ℝ)
      else 0 := by unfold modeCancellingStepForcing; rfl

private lemma modeCancellingStepForcing_on_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    modeCancellingStepForcing t =
      if 1 / 16 ≤ t ∧ t < 3 / 16 then modeCancellingCoeffB
      else if 3 / 8 ≤ t ∧ t < 7 / 8 then (1 / 2 : ℝ)
      else 0 := by
  rw [modeCancellingStepForcing_def]; dsimp only
  have hfl : ⌊t⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
  rw [hfl, Int.cast_zero, sub_zero]

@[simp, grind =] lemma modeCancellingStepForcing_zero : modeCancellingStepForcing 0 = 0 := by
  rw [modeCancellingStepForcing_on_Ico ⟨le_rfl, zero_lt_one⟩]; norm_num

private lemma modeCancelling_Ico₁ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 16)) :
    modeCancellingStepForcing t = 0 := by
  rw [modeCancellingStepForcing_on_Ico ⟨ht.1, by linarith [ht.2]⟩]
  split_ifs with h1 h2 <;> [linarith [h1.1, ht.2]; linarith [h2.1, ht.2]; rfl]
private lemma modeCancelling_Ico₂ {t : ℝ} (ht : t ∈ Ico (1 / 16 : ℝ) (3 / 16)) :
    modeCancellingStepForcing t = modeCancellingCoeffB := by
  rw [modeCancellingStepForcing_on_Ico ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  split_ifs with h1 <;> first | rfl | exact absurd ⟨ht.1, ht.2⟩ h1
private lemma modeCancelling_Ico₃ {t : ℝ} (ht : t ∈ Ico (3 / 16 : ℝ) (3 / 8)) :
    modeCancellingStepForcing t = 0 := by
  rw [modeCancellingStepForcing_on_Ico ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  split_ifs with h1 h2 <;> [linarith [h1.2, ht.1]; linarith [h2.1, ht.2]; rfl]
private lemma modeCancelling_Ico₄ {t : ℝ} (ht : t ∈ Ico (3 / 8 : ℝ) (7 / 8)) :
    modeCancellingStepForcing t = 1 / 2 := by
  rw [modeCancellingStepForcing_on_Ico ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  split_ifs with h1 h2 <;> [linarith [h1.2, ht.1]; rfl; exact absurd ⟨ht.1, ht.2⟩ h2]
private lemma modeCancelling_Ico₅ {t : ℝ} (ht : t ∈ Ico (7 / 8 : ℝ) 1) :
    modeCancellingStepForcing t = 0 := by
  rw [modeCancellingStepForcing_on_Ico ⟨by linarith [ht.1], ht.2⟩]
  split_ifs with h1 h2 <;> [linarith [h1.2, ht.1]; linarith [h2.2, ht.1]; rfl]

/-- `modeCancellingStepForcing` is nonnegative everywhere on `ℝ`. -/
theorem modeCancellingStepForcing_nonneg (t : ℝ) : 0 ≤ modeCancellingStepForcing t := by
  rw [modeCancellingStepForcing_def]; dsimp only
  split_ifs <;> [exact modeCancellingCoeffB_pos.le; norm_num; exact le_rfl]
/-- `modeCancellingStepForcing` is bounded in magnitude by `modeCancellingCoeffB` on `ℝ`. -/
theorem abs_modeCancellingStepForcing_le (t : ℝ) :
    |modeCancellingStepForcing t| ≤ modeCancellingCoeffB := by
  rw [abs_of_nonneg (modeCancellingStepForcing_nonneg t), modeCancellingStepForcing_def]; dsimp only
  split_ifs <;>
    [exact le_rfl; exact half_lt_modeCancellingCoeffB.le; exact modeCancellingCoeffB_pos.le]

/-- `modeCancellingStepForcing` is periodic with period `1` on `ℝ`. -/
theorem periodic_modeCancellingStepForcing :
    Function.Periodic modeCancellingStepForcing 1 := fun t ↦ by
  rw [modeCancellingStepForcing_def, modeCancellingStepForcing_def]; dsimp only
  have hsub : t + 1 - (⌊t + 1⌋ : ℝ) = t - (⌊t⌋ : ℝ) := by
    rw [Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  rw [hsub]

private lemma exists_stepRegularOn_modeCancelling :
    ∃ F : Finset ℝ, StepRegularOn modeCancellingStepForcing F 0 1 := by
  classical
  refine ⟨{0, 1 / 16, 3 / 16, 3 / 8, 7 / 8}, StepRegularOn.trans (m := 1 / 16)
    (stepRegularOn_const (by simp) fun _ ↦ modeCancelling_Ico₁) <|
    StepRegularOn.trans (m := 3 / 16) (stepRegularOn_const (by simp) fun _ ↦ modeCancelling_Ico₂) <|
    StepRegularOn.trans (m := 3 / 8) (stepRegularOn_const (by simp) fun _ ↦ modeCancelling_Ico₃) <|
    StepRegularOn.trans (m := 7 / 8) (stepRegularOn_const (by simp) fun _ ↦ modeCancelling_Ico₄)
      (stepRegularOn_const (by simp) fun _ ↦ modeCancelling_Ico₅)⟩

/-- `modeCancellingStepForcing` is right-continuous at every `t ∈ ℝ`. -/
theorem rightContinuous_modeCancellingStepForcing (t : ℝ) :
    ContinuousWithinAt modeCancellingStepForcing (Ici t) t := by
  obtain ⟨_, hreg⟩ := exists_stepRegularOn_modeCancelling
  simpa only [div_one] using
    hreg.rightContinuous_div periodic_modeCancellingStepForcing zero_lt_one t

/-- `modeCancellingStepForcing` admits a finite left-hand limit at every `t ∈ ℝ`. -/
theorem exists_leftLimit_modeCancellingStepForcing (t : ℝ) :
    ∃ L : ℝ, Tendsto modeCancellingStepForcing (𝓝[<] t) (𝓝 L) := by
  obtain ⟨_, hreg⟩ := exists_stepRegularOn_modeCancelling
  simpa only [div_one] using
    hreg.exists_leftLimit_div periodic_modeCancellingStepForcing zero_lt_one t

/-- For every `T`, `modeCancellingStepForcing` is continuous at all points of `(0, T)` outside a
finite interior breakpoint set `B ⊆ (0, T)`. -/
theorem exists_finset_Ioo_continuousAt_modeCancellingStepForcing (T : ℝ) :
    ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ Ioo 0 T ∧
      ∀ t ∈ Ioo 0 T, t ∉ B → ContinuousAt modeCancellingStepForcing t := by
  obtain ⟨_, hreg⟩ := exists_stepRegularOn_modeCancelling
  obtain ⟨B, hB_sub, hB_cont⟩ :=
    hreg.exists_finset_Ioo_continuousAt periodic_modeCancellingStepForcing zero_lt_one T
  exact ⟨B, hB_sub, fun t ht htB ↦ by simpa only [div_one] using hB_cont t ht htB⟩

/-- `modeCancellingStepForcing` is not continuous on `ℝ` (jump discontinuity at `1 / 16`). -/
theorem not_continuous_modeCancellingStepForcing : ¬ Continuous modeCancellingStepForcing :=
  fun hc ↦ not_continuousAt_of_left_jump (a := 1 / 16) (δ := 1 / 16) (c := 0) (by norm_num)
    (fun _ ht ↦ modeCancelling_Ico₁ ⟨by linarith [ht.1], ht.2⟩)
    (by rw [modeCancelling_Ico₂ ⟨le_rfl, by norm_num⟩]; exact modeCancellingCoeffB_pos.ne')
    hc.continuousAt

/-- `modeCancellingStepForcing` has minimal positive period `1` on `ℝ`. -/
theorem hasMinimalPeriod_modeCancellingStepForcing :
    HasMinimalPeriod modeCancellingStepForcing 1 :=
  hasMinimalPeriod_one_of_isolated_step (a := 1 / 16) (b := 3 / 16) (val := modeCancellingCoeffB)
    periodic_modeCancellingStepForcing (by norm_num) (by norm_num)
    (fun _ hu ↦ modeCancelling_Ico₂ hu)
    (fun _ hu ↦ by rw [modeCancelling_Ico₁ hu]; exact modeCancellingCoeffB_pos.ne)
    (fun u hu ↦ by
      rw [modeCancellingStepForcing_on_Ico ⟨by linarith [hu.1], hu.2⟩]
      split_ifs with h1 <;>
        [linarith [h1.2, hu.1]; linarith [half_lt_modeCancellingCoeffB];
          linarith [modeCancellingCoeffB_pos]])

/-- `modeCancellingStepForcing` has minimal positive period `1` on `[0, ∞)`. -/
theorem hasMinimalPeriodOnIci_modeCancellingStepForcing :
    HasMinimalPeriodOnIci modeCancellingStepForcing 1 :=
  hasMinimalPeriod_modeCancellingStepForcing.hasMinimalPeriodOnIci

/-- `modeCancellingStepForcing` has almost-everywhere minimal positive period `1` on `[0, ∞)`. -/
theorem hasAeMinimalPeriodOnIci_modeCancellingStepForcing :
    HasAeMinimalPeriodOnIci modeCancellingStepForcing 1 :=
  hasMinimalPeriodOnIci_modeCancellingStepForcing.hasAeMinimalPeriodOnIci_of_rightContinuous
    fun t _ ↦ rightContinuous_modeCancellingStepForcing t

private lemma integral_modeCancellingStepForcing_mul_trig {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t in (0 : ℝ)..1, modeCancellingStepForcing t * φ t) =
      modeCancellingCoeffB * (∫ t in (1 / 16 : ℝ)..(3 / 16 : ℝ), φ t) +
        (1 / 2 : ℝ) * (∫ t in (3 / 8 : ℝ)..(7 / 8 : ℝ), φ t) := by
  obtain ⟨hi1, hI1⟩ := step_integral_piece (f := modeCancellingStepForcing) (c := 0) (a := 0)
    (b := 1 / 16) (by norm_num) hφ fun _ ht ↦ modeCancelling_Ico₁ ⟨ht.1.le, ht.2⟩
  obtain ⟨hi2, hI2⟩ := step_integral_piece (f := modeCancellingStepForcing)
    (c := modeCancellingCoeffB) (a := 1 / 16) (b := 3 / 16) (by norm_num) hφ fun _ ht ↦
      modeCancelling_Ico₂ ⟨ht.1.le, ht.2⟩
  obtain ⟨hi3, hI3⟩ := step_integral_piece (f := modeCancellingStepForcing) (c := 0) (a := 3 / 16)
    (b := 3 / 8) (by norm_num) hφ fun _ ht ↦ modeCancelling_Ico₃ ⟨ht.1.le, ht.2⟩
  obtain ⟨hi4, hI4⟩ := step_integral_piece (f := modeCancellingStepForcing) (c := 1 / 2)
    (a := 3 / 8) (b := 7 / 8) (by norm_num) hφ fun _ ht ↦ modeCancelling_Ico₄ ⟨ht.1.le, ht.2⟩
  obtain ⟨hi5, hI5⟩ := step_integral_piece (f := modeCancellingStepForcing) (c := 0) (a := 7 / 8)
    (b := 1) (by norm_num) hφ fun _ ht ↦ modeCancelling_Ico₅ ⟨ht.1.le, ht.2⟩
  have hi25 := (hi2.trans hi3).trans (hi4.trans hi5)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi25,
    ← intervalIntegral.integral_add_adjacent_intervals hi2 (hi3.trans (hi4.trans hi5)),
    ← intervalIntegral.integral_add_adjacent_intervals hi3 (hi4.trans hi5),
    ← intervalIntegral.integral_add_adjacent_intervals hi4 hi5, hI1, hI2, hI3, hI4, hI5]; ring

/-- Exact cancellation of the fundamental cosine Fourier mode (`T₁ = T₂ = 1`, `ω₀ = 2π`):
`∫ t in 0..1, modeCancellingStepForcing t * cos (2π * t) = 0`. -/
theorem integral_modeCancellingStepForcing_cos :
    ∫ t in (0 : ℝ)..1, modeCancellingStepForcing t * Real.cos (2 * Real.pi * t) = 0 := by
  rw [integral_modeCancellingStepForcing_mul_trig (by fun_prop), modeCancellingCoeffB_def]
  have hne := integral_cos_one_sixteenth_three_sixteenths_pos.ne'
  generalize (∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x)) = I₁ at hne ⊢
  field_simp [hne]; ring

/-- Exact cancellation of the fundamental sine Fourier mode (`T₁ = T₂ = 1`, `ω₀ = 2π`):
`∫ t in 0..1, modeCancellingStepForcing t * sin (2π * t) = 0`. -/
theorem integral_modeCancellingStepForcing_sin :
    ∫ t in (0 : ℝ)..1, modeCancellingStepForcing t * Real.sin (2 * Real.pi * t) = 0 := by
  rw [integral_modeCancellingStepForcing_mul_trig (by fun_prop)]
  have hJ₁ : (∫ t in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.sin (2 * Real.pi * t)) =
      ∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x) := by
    rw [integral_sin_mul Real.two_pi_pos.ne', integral_cos_one_sixteenth_three_sixteenths,
      show 2 * Real.pi * (1 / 16) = Real.pi / 2 - 3 * Real.pi / 8 by ring,
      show 2 * Real.pi * (3 / 16) = Real.pi / 2 - Real.pi / 8 by ring,
      Real.cos_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hJ₂ : (∫ t in (3 / 8 : ℝ)..(7 / 8 : ℝ), Real.sin (2 * Real.pi * t)) =
      ∫ x in (3 / 8 : ℝ)..(7 / 8 : ℝ), Real.cos (2 * Real.pi * x) := by
    rw [integral_sin_mul Real.two_pi_pos.ne', integral_cos_three_eighths_seven_eighths,
      show 2 * Real.pi * (3 / 8) = Real.pi - Real.pi / 4 by ring,
      show 2 * Real.pi * (7 / 8) = 2 * Real.pi - Real.pi / 4 by ring,
      show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [hJ₁, hJ₂, modeCancellingCoeffB_def]
  have hne := integral_cos_one_sixteenth_three_sixteenths_pos.ne'
  generalize (∫ x in (1 / 16 : ℝ)..(3 / 16 : ℝ), Real.cos (2 * Real.pi * x)) = I₁ at hne ⊢
  field_simp [hne]; ring

/-! ### Section 5: Irrational period-ratio forcings $f_i$ and $f_j$ -/

/-- Sinusoidal forcing `t ↦ sin (π * t)` of minimal period `2`, incommensurate with natural period
`2π` when `ω₀ = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def irrationalSineForcing (t : ℝ) : ℝ := Real.sin (Real.pi * t)
lemma irrationalSineForcing_def (t : ℝ) : irrationalSineForcing t = Real.sin (Real.pi * t) := by
  unfold irrationalSineForcing; rfl
@[simp, grind =] lemma irrationalSineForcing_zero : irrationalSineForcing 0 = 0 := by
  rw [irrationalSineForcing_def, mul_zero, Real.sin_zero]
/-- `irrationalSineForcing` is continuous on `ℝ`. -/
theorem continuous_irrationalSineForcing : Continuous irrationalSineForcing := by
  unfold irrationalSineForcing; fun_prop
/-- `irrationalSineForcing` is bounded in magnitude by `1` everywhere on `ℝ`. -/
theorem abs_irrationalSineForcing_le_one (t : ℝ) : |irrationalSineForcing t| ≤ 1 := by
  rw [irrationalSineForcing_def]; exact Real.abs_sin_le_one (Real.pi * t)
/-- `irrationalSineForcing` has minimal positive period `2` on `ℝ`. -/
theorem hasMinimalPeriod_irrationalSineForcing :
    HasMinimalPeriod irrationalSineForcing 2 := by
  have h := hasMinimalPeriod_sin_mul Real.pi_pos
  rwa [mul_div_cancel_right₀ 2 Real.pi_ne_zero] at h
/-- `irrationalSineForcing` is periodic with period `2` on `ℝ`. -/
theorem periodic_irrationalSineForcing : Function.Periodic irrationalSineForcing 2 :=
  hasMinimalPeriod_irrationalSineForcing.periodic
/-- `irrationalSineForcing` has minimal positive period `2` on `[0, ∞)`. -/
theorem hasMinimalPeriodOnIci_irrationalSineForcing :
    HasMinimalPeriodOnIci irrationalSineForcing 2 :=
  hasMinimalPeriod_irrationalSineForcing.hasMinimalPeriodOnIci
/-- `irrationalSineForcing` has almost-everywhere minimal positive period `2` on `[0, ∞)`. -/
theorem hasAeMinimalPeriodOnIci_irrationalSineForcing :
    HasAeMinimalPeriodOnIci irrationalSineForcing 2 :=
  hasAeMinimalPeriodOnIci_of_continuous hasMinimalPeriod_irrationalSineForcing
    continuous_irrationalSineForcing
/-- For forcing period `T₂ = 2` and natural period `T₁ = 2π / 1`, the period ratio `T₂ / T₁` is
irrational. -/
theorem irrational_two_div_two_pi : Irrational ((2 : ℝ) / (2 * Real.pi / 1)) := by
  rw [div_one, show (2 : ℝ) / (2 * Real.pi) = (Real.pi)⁻¹ by field_simp [Real.pi_ne_zero]]
  exact irrational_inv_iff.mpr irrational_pi

/-- For `ω₀ = 1`, the cosine Fourier mode of `irrationalSineForcing` over `[0, 2]` is strictly
positive: `0 < ∫ t in 0..2, irrationalSineForcing t * cos t`. -/
theorem integral_irrationalSineForcing_cos_pos :
    0 < ∫ t in (0 : ℝ)..2, irrationalSineForcing t * Real.cos t := by
  have htrig : ∀ t : ℝ, irrationalSineForcing t * Real.cos t =
      (Real.sin ((Real.pi + 1) * t) + Real.sin ((Real.pi - 1) * t)) / 2 := fun t ↦ by
    rw [irrationalSineForcing_def,
      show (Real.pi + 1) * t = Real.pi * t + t by ring,
      show (Real.pi - 1) * t = Real.pi * t - t by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hadd_ne : Real.pi + 1 ≠ 0 := by linarith
  have hsub_ne : Real.pi - 1 ≠ 0 := by linarith
  have hsq_ne : Real.pi ^ 2 - 1 ≠ 0 := by nlinarith
  have hval : (∫ t in (0 : ℝ)..2, irrationalSineForcing t * Real.cos t) =
      Real.pi * (1 - Real.cos 2) / (Real.pi ^ 2 - 1) := by
    simp_rw [htrig, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 2)
        ((by fun_prop : Continuous _).intervalIntegrable 0 2),
      integral_sin_mul hadd_ne, integral_sin_mul hsub_ne, mul_zero, mul_zero, Real.cos_zero,
      show (Real.pi + 1) * 2 = 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      show (Real.pi - 1) * 2 = 2 * Real.pi - 2 by ring, Real.cos_two_pi_sub]
    field_simp [hadd_ne, hsub_ne, hsq_ne]
    ring
  rw [hval]
  have hcos_ne : Real.cos 2 ≠ 1 := fun h1 ↦ by
    have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (x := 2) (by linarith) (by linarith)).mp h1
    norm_num at h2
  have hcos_lt : Real.cos 2 < 1 := (Real.cos_le_one 2).lt_of_ne hcos_ne
  exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hcos_lt)) (by nlinarith)

/-- Full-wave rectified sine forcing `t ↦ |sin (2π * t)|` of minimal period `1 / 2`,
incommensurate with natural period `2π` when `ω₀ = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def absSineForcing (t : ℝ) : ℝ := |Real.sin (2 * Real.pi * t)|
lemma absSineForcing_def (t : ℝ) : absSineForcing t = |Real.sin (2 * Real.pi * t)| := by
  unfold absSineForcing; rfl
@[simp, grind =] lemma absSineForcing_zero : absSineForcing 0 = 0 := by
  rw [absSineForcing_def, mul_zero, Real.sin_zero, abs_zero]
/-- `absSineForcing` is continuous on `ℝ`. -/
theorem continuous_absSineForcing : Continuous absSineForcing := by
  unfold absSineForcing; fun_prop
/-- `absSineForcing` is nonnegative everywhere on `ℝ`. -/
theorem absSineForcing_nonneg (t : ℝ) : 0 ≤ absSineForcing t := by
  rw [absSineForcing_def]; exact abs_nonneg _
/-- `absSineForcing` is bounded in magnitude by `1` everywhere on `ℝ`. -/
theorem abs_absSineForcing_le_one (t : ℝ) : |absSineForcing t| ≤ 1 := by
  rw [absSineForcing_def, abs_abs]; exact Real.abs_sin_le_one (2 * Real.pi * t)
/-- `absSineForcing` is periodic with period `1 / 2` on `ℝ`. -/
theorem periodic_absSineForcing : Function.Periodic absSineForcing (1 / 2) := fun t ↦ by
  rw [absSineForcing_def, absSineForcing_def,
    show 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi by ring, Real.sin_add_pi, abs_neg]
/-- `absSineForcing` has minimal positive period `1 / 2` on `ℝ`. -/
theorem hasMinimalPeriod_absSineForcing :
    HasMinimalPeriod absSineForcing (1 / 2) := by
  rw [hasMinimalPeriod_iff]
  refine ⟨by norm_num, periodic_absSineForcing, fun S hS₀ hS_lt hper ↦ ?_⟩
  have h0 := hper 0
  rw [zero_add, absSineForcing_zero, absSineForcing_def, abs_eq_zero] at h0
  linarith [Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hS₀) (by nlinarith [Real.pi_pos])]
/-- `absSineForcing` has minimal positive period `1 / 2` on `[0, ∞)`. -/
theorem hasMinimalPeriodOnIci_absSineForcing :
    HasMinimalPeriodOnIci absSineForcing (1 / 2) :=
  hasMinimalPeriod_absSineForcing.hasMinimalPeriodOnIci
/-- `absSineForcing` has almost-everywhere minimal positive period `1 / 2` on `[0, ∞)`. -/
theorem hasAeMinimalPeriodOnIci_absSineForcing :
    HasAeMinimalPeriodOnIci absSineForcing (1 / 2) :=
  hasAeMinimalPeriodOnIci_of_continuous hasMinimalPeriod_absSineForcing continuous_absSineForcing
/-- For forcing period `T₂ = 1 / 2` and natural period `T₁ = 2π / 1`, the period ratio `T₂ / T₁` is
irrational. -/
theorem irrational_half_div_two_pi : Irrational ((1 / 2 : ℝ) / (2 * Real.pi / 1)) := by
  rw [show ((1 / 2 : ℝ) / (2 * Real.pi / 1)) = ((1 / 4 : ℚ) : ℝ) * ((2 : ℝ) / (2 * Real.pi / 1))
    by push_cast; ring]
  exact irrational_two_div_two_pi.ratCast_mul (by norm_num)

/-- For `ω₀ = 1`, the cosine Fourier mode of `absSineForcing` over `[0, 1 / 2]` is strictly
positive: `0 < ∫ t in 0..(1 / 2), absSineForcing t * cos t`. -/
theorem integral_absSineForcing_cos_pos :
    0 < ∫ t in (0 : ℝ)..(1 / 2), absSineForcing t * Real.cos t := by
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hcont : Continuous fun t : ℝ ↦ absSineForcing t * Real.cos t :=
    continuous_absSineForcing.mul Real.continuous_cos
  refine intervalIntegral.integral_pos (by norm_num) hcont.continuousOn (fun t ht ↦ ?_)
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact mul_nonneg (absSineForcing_nonneg t)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  · have hsin : absSineForcing (1 / 4) = 1 := by
      rw [absSineForcing_def, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
        Real.sin_pi_div_two, abs_one]
    rw [hsin, one_mul]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

end
end Papers.arxiv_2407_17144
