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

public import Papers.arxiv_2407_17144.ForcingFunctions
public import Papers.arxiv_2407_17144.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Non-Sinusoidal Forcing Responses and Classification Witnesses

Concrete oscillator response theorems applying the general periodic-forcing classification to all
non-sinusoidal and irrational-period forcing profiles on `[0, ∞)`, proved under standard Lean
axioms:
1. **Piecewise-right-continuity bridges**: lifting pointwise right-continuity, left-hand limits,
   and finite interior jump sets for `symmetricStepForcing` and `modeCancellingStepForcing` to
   `IsPiecewiseRightContinuousOnIci`.
2. **Vertical-translation superposition**: exact Duhamel shift formula under adding a constant `c`
   to the forcing `f`, and invariance of `IsResonantOnIci` under vertical forcing translation.
3. **Sawtooth and contrasting sinusoidal responses**: period-matched resonance (`ω₀ = π / 2`,
   `T₂ = 4`), rational non-integer minimal periodicity (`ω₀ = 1 / 2`, `T₂ = 2π`, minimal period
   `T₃ = 4π`, together with a refutation of `2π`-periodicity), integer-multiple resonance
   (`ω₀ = π`, `T₂ = 6`), and the orthogonal periodic sinusoid `sin (π / 3 * t)`.
4. **Symmetric discontinuous step forcing**: period-matched resonance for `symmetricStepForcing 2`
   with `ω₀ = π`.
5. **Half-wave rectified sine forcing**: non-negative integer-multiple resonance for
   `halfWaveSineForcing` (`T₂ = 4`, `ω₀ = π`).
6. **Mode-cancelling discontinuous step forcing**: period-matched bounded `1`-periodic response for
   `modeCancellingStepForcing` (`T₁ = T₂ = 1`, `ω₀ = 2π`) despite period matching.
7. **Irrational period-ratio forcings**: bounded non-periodic responses for `irrationalSineForcing`
   (`T₂ = 2`) and `absSineForcing` (`T₂ = 1 / 2`) with `ω₀ = 1` (`T₁ = 2π`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17144`:

* `isPiecewiseRightContinuousOnIci_symmetricStepForcing`,
  `isPiecewiseRightContinuousOnIci_modeCancellingStepForcing`
* `duhamelParticular_add_const`, `isResonantOnIci_duhamelParticular_add_const_iff`
* `example_sawtooth_period_matched_resonant`, `example_sawtooth_rational_noninteger_periodic`,
  `example_sawtooth_rational_noninteger_not_two_pi_periodic`,
  `example_sawtooth_integer_multiple_resonant`,
  `example_sin_pi_div_three_integer_multiple_periodic`
* `example_symmetricStep_resonant`
* `example_halfWaveSine_resonant`
* `example_modeCancellingStep_periodic`
* `example_irrationalSine_bdd_not_periodic`, `example_absSine_bdd_not_periodic`

## Source correspondence

Correspondence with Isaac Benson and Justin T. Webster, *Resonance and Periodic Solutions for
Harmonic Oscillators with General Forcing*, `arXiv:2407.17144 (v1)`, Section 4:

* Section 4.1 (vertical-translation remark): `duhamelParticular_add_const`,
  `isResonantOnIci_duhamelParticular_add_const_iff`.
* Section 4.2.1 (sawtooth forcing $f_{st}$ and contrasting sinusoid $\sin(\frac{\pi}{3} t)$):
  `example_sawtooth_period_matched_resonant`, `example_sawtooth_rational_noninteger_periodic`,
  `example_sawtooth_rational_noninteger_not_two_pi_periodic`,
  `example_sawtooth_integer_multiple_resonant`,
  `example_sin_pi_div_three_integer_multiple_periodic`.
* Section 4.2.2 (symmetric discontinuous step forcing $f_s$):
  `isPiecewiseRightContinuousOnIci_symmetricStepForcing`, `example_symmetricStep_resonant`.
* Section 4.2.3 (half-wave rectified sine forcing $f_a$): `example_halfWaveSine_resonant`.
* Section 4.2.4 (mode-cancelling discontinuous step forcing $f_m$):
  `isPiecewiseRightContinuousOnIci_modeCancellingStepForcing`,
  `example_modeCancellingStep_periodic`.
* Section 4.2.5 (irrational period-ratio forcings $f_i$ and $f_j$):
  `example_irrationalSine_bdd_not_periodic`, `example_absSine_bdd_not_periodic`.

## Formalization Notes

* In `arXiv:2407.17144 (v1)`, Section 4.2.1 (line 484), for the sawtooth forcing with forcing
  period `T₂ = 2π` and natural period `T₁ = 4π` (`ω₀ = 1 / 2`, ratio `α = T₂ / T₁ = 1 / 2`), the
  text states that the solution has period `T₃ = 2π`. By the lowest-terms formula
  `T₃ = n * T₂ = m * T₁` with `m = 1` and `n = 2`, the minimal period is `T₃ = 4π`
  (`example_sawtooth_rational_noninteger_periodic`), and the zero-data solution is not
  `2π`-periodic on `[0, ∞)` (`example_sawtooth_rational_noninteger_not_two_pi_periodic`).
-/

namespace Papers.arxiv_2407_17144
public section

open MeasureTheory

/-! ### Section 1: Piecewise-right-continuity bridges for discontinuous step forcings -/

/-- For every `T₂ > 0`, the symmetric step forcing `symmetricStepForcing T₂` is piecewise
right-continuous on `[0, ∞)`. -/
theorem isPiecewiseRightContinuousOnIci_symmetricStepForcing {T₂ : ℝ} (hT₂ : 0 < T₂) :
    IsPiecewiseRightContinuousOnIci (symmetricStepForcing T₂) :=
  isPiecewiseRightContinuousOnIci_iff.mpr
    ⟨fun T _ ↦ exists_finset_Ioo_continuousAt_symmetricStepForcing hT₂ T,
     fun t _ ↦ rightContinuous_symmetricStepForcing hT₂ t,
     fun t _ ↦ exists_leftLimit_symmetricStepForcing hT₂ t⟩

/-- The unit-period mode-cancelling step forcing `modeCancellingStepForcing` is piecewise
right-continuous on `[0, ∞)`. -/
theorem isPiecewiseRightContinuousOnIci_modeCancellingStepForcing :
    IsPiecewiseRightContinuousOnIci modeCancellingStepForcing :=
  isPiecewiseRightContinuousOnIci_iff.mpr
    ⟨fun T _ ↦ exists_finset_Ioo_continuousAt_modeCancellingStepForcing T,
     fun t _ ↦ rightContinuous_modeCancellingStepForcing t,
     fun t _ ↦ exists_leftLimit_modeCancellingStepForcing t⟩

/-! ### Section 2: Vertical-translation superposition and resonance invariance -/

/-- Adding a constant `c` to a locally integrable forcing `f` shifts the zero-data particular
solution `duhamelParticular ω₀ f t` (`ω₀ ≠ 0`, `t ≥ 0`) by the bounded oscillation
`(c / ω₀ ^ 2) * (1 - cos (ω₀ * t))`. -/
theorem duhamelParticular_add_const {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhamelParticular ω₀ (fun τ ↦ f τ + c) t =
      duhamelParticular ω₀ f t + (c / ω₀ ^ 2) * (1 - Real.cos (ω₀ * t)) := by
  have hcos_int : IntervalIntegrable (fun τ ↦ Real.cos (ω₀ * τ) * f τ) volume 0 t :=
    (hloc t ht).continuousOn_mul
      (by fun_prop : Continuous fun τ ↦ Real.cos (ω₀ * τ)).continuousOn
  have hsin_int : IntervalIntegrable (fun τ ↦ Real.sin (ω₀ * τ) * f τ) volume 0 t :=
    (hloc t ht).continuousOn_mul
      (by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * τ)).continuousOn
  have hcos_c_int : IntervalIntegrable (fun τ ↦ Real.cos (ω₀ * τ) * c) volume 0 t :=
    (by fun_prop : Continuous fun τ ↦ Real.cos (ω₀ * τ) * c).intervalIntegrable 0 t
  have hsin_c_int : IntervalIntegrable (fun τ ↦ Real.sin (ω₀ * τ) * c) volume 0 t :=
    (by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * τ) * c).intervalIntegrable 0 t
  have hIcos : (∫ τ in (0 : ℝ)..t, Real.cos (ω₀ * τ) * c) = c * Real.sin (ω₀ * t) / ω₀ := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_mul_left Real.cos hω₀, mul_zero, integral_cos,
      Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp [hω₀]
  have hIsin :
      (∫ τ in (0 : ℝ)..t, Real.sin (ω₀ * τ) * c) = c * (1 - Real.cos (ω₀ * t)) / ω₀ := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_mul_left Real.sin hω₀, mul_zero, integral_sin,
      Real.cos_zero, smul_eq_mul]
    field_simp [hω₀]
  have hcos_split : (∫ τ in (0 : ℝ)..t, Real.cos (ω₀ * τ) * (f τ + c)) =
      (∫ τ in (0 : ℝ)..t, Real.cos (ω₀ * τ) * f τ) + c * Real.sin (ω₀ * t) / ω₀ := by
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add hcos_int hcos_c_int, hIcos]
  have hsin_split : (∫ τ in (0 : ℝ)..t, Real.sin (ω₀ * τ) * (f τ + c)) =
      (∫ τ in (0 : ℝ)..t, Real.sin (ω₀ * τ) * f τ) + c * (1 - Real.cos (ω₀ * t)) / ω₀ := by
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add hsin_int hsin_c_int, hIsin]
  rw [duhamelParticular_def, duhamelParticular_def, hcos_split, hsin_split]
  have htrig := Real.sin_sq_add_cos_sq (ω₀ * t)
  field_simp [hω₀]
  linear_combination c * htrig

/-- Translating a locally integrable forcing `f` vertically by any constant `c` preserves resonance
of `duhamelParticular ω₀ f` on `[0, ∞)` (`ω₀ ≠ 0`). -/
theorem isResonantOnIci_duhamelParticular_add_const_iff {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) (c : ℝ) :
    IsResonantOnIci (duhamelParticular ω₀ (fun τ ↦ f τ + c)) ↔
      IsResonantOnIci (duhamelParticular ω₀ f) := by
  rw [isResonantOnIci_iff_not_bdd, isResonantOnIci_iff_not_bdd]
  have hshift_bd : ∀ t : ℝ, |(c / ω₀ ^ 2) * (1 - Real.cos (ω₀ * t))| ≤ 2 * |c| / ω₀ ^ 2 :=
    fun t ↦ by
      rw [abs_mul, abs_div, abs_sq]
      have hcos : |1 - Real.cos (ω₀ * t)| ≤ 2 := by
        have := abs_sub (1 : ℝ) (Real.cos (ω₀ * t))
        rw [abs_one] at this
        linarith [Real.abs_cos_le_one (ω₀ * t)]
      calc |c| / ω₀ ^ 2 * |1 - Real.cos (ω₀ * t)|
          ≤ |c| / ω₀ ^ 2 * 2 := mul_le_mul_of_nonneg_left hcos (by positivity)
        _ = 2 * |c| / ω₀ ^ 2 := by ring
  refine not_congr ⟨fun ⟨M, hM⟩ ↦ ⟨M + 2 * |c| / ω₀ ^ 2, fun t ht ↦ ?_⟩,
    fun ⟨M, hM⟩ ↦ ⟨M + 2 * |c| / ω₀ ^ 2, fun t ht ↦ ?_⟩⟩
  · have hsub : duhamelParticular ω₀ f t = duhamelParticular ω₀ (fun τ ↦ f τ + c) t +
        -((c / ω₀ ^ 2) * (1 - Real.cos (ω₀ * t))) := by
      linarith [duhamelParticular_add_const hω₀ hloc c ht]
    rw [hsub]
    exact (abs_add_le _ _).trans (add_le_add (hM t ht) (by rw [abs_neg]; exact hshift_bd t))
  · rw [duhamelParticular_add_const hω₀ hloc c ht]
    exact (abs_add_le _ _).trans (add_le_add (hM t ht) (hshift_bd t))

/-! ### Section 3: Sawtooth forcing and contrasting sinusoidal responses -/

/-- With period matching (`ω₀ = π / 2`, `T₁ = T₂ = 4`), the sawtooth forcing `sawtoothForcing 4`
produces a resonant, non-periodic zero-data solution on `[0, ∞)`. -/
theorem example_sawtooth_period_matched_resonant :
    IsResonantOnIci (duhamelParticular (Real.pi / 2) (sawtoothForcing 4)) ∧
      ¬ IsPosPeriodicOnIci (duhamelParticular (Real.pi / 2) (sawtoothForcing 4)) :=
  mainTheorem_case4_of_rightContinuous (m := 1) (half_pos Real.pi_pos)
    (isPiecewiseRightContinuousOnIci_of_continuous (continuous_sawtoothForcing 4))
    (hasMinimalPeriodOnIci_sawtoothForcing (by norm_num))
    Nat.one_pos (by push_cast; field_simp [Real.pi_ne_zero]; norm_num)
    (Or.inr integral_sawtoothForcing_four_sin_ne_zero)

/-- With rational non-integer period ratio `α = 1 / 2` (`ω₀ = 1 / 2`, `T₁ = 4π`, `T₂ = 2π`), the
sawtooth forcing `sawtoothForcing (2π)` produces a bounded zero-data solution with minimal positive
period `T₃ = 4π` on `[0, ∞)`. -/
theorem example_sawtooth_rational_noninteger_periodic :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t →
        |duhamelParticular (1 / 2) (sawtoothForcing (2 * Real.pi)) t| ≤ B) ∧
      HasMinimalPeriodOnIci (duhamelParticular (1 / 2) (sawtoothForcing (2 * Real.pi)))
        (4 * Real.pi) := by
  have h2 := mainTheorem_case2_hasMinimalPeriodOnIci_of_rightContinuous (m := 1) (n := 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (isPiecewiseRightContinuousOnIci_of_continuous (continuous_sawtoothForcing (2 * Real.pi)))
    (hasMinimalPeriodOnIci_sawtoothForcing Real.two_pi_pos)
    Nat.one_pos le_rfl (Nat.coprime_one_left 2)
    (by push_cast; field_simp [Real.pi_ne_zero])
  refine ⟨h2.1, ?_⟩
  have hmin := h2.2.2.1 (Or.inl integral_sawtoothForcing_two_pi_cos_half_pos.ne')
  rwa [show ((2 : ℕ) : ℝ) * (2 * Real.pi) = 4 * Real.pi by push_cast; ring] at hmin

/-- The zero-data solution forced by `sawtoothForcing (2π)` with `ω₀ = 1 / 2` is not `2π`-periodic
on `[0, ∞)` because its minimal positive period is `4π`. -/
theorem example_sawtooth_rational_noninteger_not_two_pi_periodic :
    ¬ IsPeriodicOnIci (duhamelParticular (1 / 2) (sawtoothForcing (2 * Real.pi)))
      (2 * Real.pi) :=
  example_sawtooth_rational_noninteger_periodic.2.not_isPeriodicOnIci_of_lt
    Real.two_pi_pos (by linarith [Real.pi_pos])

/-- With integer period ratio `α = 3` (`ω₀ = π`, `T₁ = 2`, `T₂ = 6`), the sawtooth forcing
`sawtoothForcing 6` produces a resonant, non-periodic zero-data solution on `[0, ∞)` despite the
absence of period matching. -/
theorem example_sawtooth_integer_multiple_resonant :
    IsResonantOnIci (duhamelParticular Real.pi (sawtoothForcing 6)) ∧
      ¬ IsPosPeriodicOnIci (duhamelParticular Real.pi (sawtoothForcing 6)) :=
  mainTheorem_case4_of_rightContinuous (m := 3) Real.pi_pos
    (isPiecewiseRightContinuousOnIci_of_continuous (continuous_sawtoothForcing 6))
    (hasMinimalPeriodOnIci_sawtoothForcing (by norm_num))
    (by decide) (by push_cast; field_simp [Real.pi_ne_zero]; norm_num)
    (Or.inr integral_sawtoothForcing_six_sin_ne_zero)

/-- In contrast with `sawtoothForcing 6`, the pure sinusoid `t ↦ sin (π / 3 * t)` of minimal
period `T₂ = 6` driven at `ω₀ = π` (`α = 3`) is orthogonal to both `cos (π t)` and `sin (π t)` on
`[0, 6]` and therefore yields a bounded zero-data solution with minimal period `6` on `[0, ∞)`. -/
theorem example_sin_pi_div_three_integer_multiple_periodic :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t →
        |duhamelParticular Real.pi (fun t ↦ Real.sin (Real.pi / 3 * t)) t| ≤ B) ∧
      HasMinimalPeriodOnIci
        (duhamelParticular Real.pi (fun t ↦ Real.sin (Real.pi / 3 * t))) 6 := by
  have hmin_f : HasMinimalPeriodOnIci (fun t : ℝ ↦ Real.sin (Real.pi / 3 * t)) 6 := by
    have h :=
      (hasMinimalPeriod_sin_mul (by positivity : (0 : ℝ) < Real.pi / 3)).hasMinimalPeriodOnIci
    rwa [show 2 * Real.pi / (Real.pi / 3) = 6 by field_simp [Real.pi_ne_zero]; ring] at h
  have hcos : (∫ τ in (0 : ℝ)..6, Real.sin (Real.pi / 3 * τ) * Real.cos (Real.pi * τ)) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
      (integral_sin_two_pi_div_mul_cos_eq_zero (by norm_num : (0 : ℝ) < 6) 3 1)
    congr 1 <;> { congr 1; push_cast; ring }
  exact mainTheorem_case3_of_rightContinuous (m := 3) Real.pi_pos
    (isPiecewiseRightContinuousOnIci_of_continuous (by fun_prop)) hmin_f
    (by decide) (by push_cast; field_simp [Real.pi_ne_zero]; norm_num)
    hcos integral_sin_pi_div_three_mul_sin_pi_eq_zero

/-! ### Section 4: Symmetric discontinuous step forcing response -/

/-- With period matching (`ω₀ = π`, `T₁ = T₂ = 2`), the discontinuous symmetric step forcing
`symmetricStepForcing 2` produces a resonant, non-periodic zero-data solution on `[0, ∞)`. -/
theorem example_symmetricStep_resonant :
    IsResonantOnIci (duhamelParticular Real.pi (symmetricStepForcing 2)) ∧
      ¬ IsPosPeriodicOnIci (duhamelParticular Real.pi (symmetricStepForcing 2)) :=
  mainTheorem_case4_of_rightContinuous (m := 1) Real.pi_pos
    (isPiecewiseRightContinuousOnIci_symmetricStepForcing (by norm_num))
    (hasMinimalPeriodOnIci_symmetricStepForcing (by norm_num))
    Nat.one_pos (by push_cast; field_simp [Real.pi_ne_zero])
    (Or.inl integral_symmetricStepForcing_two_cos_ne_zero)

/-! ### Section 5: Half-wave rectified sine forcing response -/

/-- With integer period ratio `α = 2` (`ω₀ = π`, `T₁ = 2`, `T₂ = 4`), the nonnegative half-wave
rectified sine forcing `halfWaveSineForcing` produces a resonant, non-periodic zero-data solution
on `[0, ∞)`. -/
theorem example_halfWaveSine_resonant :
    IsResonantOnIci (duhamelParticular Real.pi halfWaveSineForcing) ∧
      ¬ IsPosPeriodicOnIci (duhamelParticular Real.pi halfWaveSineForcing) :=
  mainTheorem_case4_of_rightContinuous (m := 2) Real.pi_pos
    (isPiecewiseRightContinuousOnIci_of_continuous continuous_halfWaveSineForcing)
    hasMinimalPeriodOnIci_halfWaveSineForcing
    (by decide) (by push_cast; field_simp [Real.pi_ne_zero]; norm_num)
    (Or.inl integral_halfWaveSineForcing_cos_ne_zero)

/-! ### Section 6: Mode-cancelling discontinuous step forcing response -/

/-- Despite exact period matching (`ω₀ = 2π`, `T₁ = T₂ = 1`), the mode-cancelling discontinuous
step forcing `modeCancellingStepForcing` has vanishing cosine and sine projections on `[0, 1]` and
yields a bounded zero-data solution with minimal positive period `1` on `[0, ∞)`. -/
theorem example_modeCancellingStep_periodic :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t →
        |duhamelParticular (2 * Real.pi) modeCancellingStepForcing t| ≤ B) ∧
      HasMinimalPeriodOnIci (duhamelParticular (2 * Real.pi) modeCancellingStepForcing) 1 :=
  mainTheorem_case3_of_rightContinuous (m := 1) Real.two_pi_pos
    isPiecewiseRightContinuousOnIci_modeCancellingStepForcing
    hasMinimalPeriodOnIci_modeCancellingStepForcing
    Nat.one_pos (by push_cast; field_simp [Real.pi_ne_zero])
    integral_modeCancellingStepForcing_cos integral_modeCancellingStepForcing_sin

/-! ### Section 7: Irrational period-ratio forcing responses -/

/-- With irrational period ratio `α = 2 / (2π) = 1 / π` (`ω₀ = 1`, `T₁ = 2π`, `T₂ = 2`), the
sinusoidal forcing `irrationalSineForcing` produces a uniformly bounded zero-data solution that is
not positively periodic on `[0, ∞)`. -/
theorem example_irrationalSine_bdd_not_periodic :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular 1 irrationalSineForcing t| ≤ B) ∧
      ¬ IsPosPeriodicOnIci (duhamelParticular 1 irrationalSineForcing) :=
  mainTheorem_case1_not_isPosPeriodicOnIci zero_lt_one
    (isPiecewiseRightContinuousOnIci_of_continuous
      continuous_irrationalSineForcing).isPiecewiseContinuousOnIci
    hasAeMinimalPeriodOnIci_irrationalSineForcing irrational_two_div_two_pi
    (Or.inl (by simpa only [one_mul] using integral_irrationalSineForcing_cos_pos.ne'))

/-- With irrational period ratio `α = (1 / 2) / (2π) = 1 / (4π)` (`ω₀ = 1`, `T₁ = 2π`,
`T₂ = 1 / 2`), the full-wave rectified sine forcing `absSineForcing` produces a uniformly bounded
zero-data solution that is not positively periodic on `[0, ∞)`. -/
theorem example_absSine_bdd_not_periodic :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular 1 absSineForcing t| ≤ B) ∧
      ¬ IsPosPeriodicOnIci (duhamelParticular 1 absSineForcing) :=
  mainTheorem_case1_not_isPosPeriodicOnIci zero_lt_one
    (isPiecewiseRightContinuousOnIci_of_continuous
      continuous_absSineForcing).isPiecewiseContinuousOnIci
    hasAeMinimalPeriodOnIci_absSineForcing irrational_half_div_two_pi
    (Or.inl (by simpa only [one_mul] using integral_absSineForcing_cos_pos.ne'))

end
end Papers.arxiv_2407_17144
