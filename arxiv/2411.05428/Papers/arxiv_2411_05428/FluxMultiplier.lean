module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Exact
   Non-Local Hydrodynamics Predict Rarefaction Effects", arXiv:2411.05428 (v1),
   https://arxiv.org/abs/2411.05428. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05428.BGKSpectrum
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# BGK Half-Space Flux Multiplier and Boundary-Condition Coefficient `η(L)`

This module formalizes the BGK half-space flux multiplier `ŝ(k)` and the boundary-condition
coefficient function `η(L)` from Kogelbauer and Karlin, *Exact Non-Local Hydrodynamics Predict
Rarefaction Effects* (`arXiv:2411.05428v1`, eqs. (11)–(13), (16), (23), Fig. 1, and line 280):

- `bgkFluxMultiplier`: BGK half-space flux multiplier `ŝ(k)`, its identity with
  `halfSpaceFluxMultiplier (bgkShearEigenfunction τ) k` for all `k ∈ ℝ`, its closed-form
  expression in terms of `incompletePlasmaDispersion` (eq. (23)), its supercritical reduction
  `(2 i k τ)⁻¹` (Fig. 1), continuity on `ℝ`, `ŝ(0) = 1 / √(2π)`, and small-`k` expansions
  `Re ŝ(k) = (√(2π))⁻¹ + O(k²)` and `Im ŝ(k) = -τ k / 2 + O(k³)`.
- `etaBGKIntegrand` and `etaBGK`: the integral coefficient `η(L)` of eq. (16), convergence of
  the improper integral `2 ∫₀^R etaBGKIntegrand → etaBGK`, exact even/odd decompositions
  `η(L) + η(-L)` and `η(L) - η(-L)`, and strict negativity `η(L) + η(-L) < 0` for all
  `τ > 0`, `α > 0`, and `L ≠ 0`.
-/

public section

namespace Papers.arxiv_2411_05428

open scoped Real Complex
open MeasureTheory Set Filter Topology Asymptotics

/-! ### BGK Half-Space Flux Multiplier -/

/-- Half-space flux multiplier `ŝ(k)` for the 1D BGK shear mode (eq. (11), eq. (23), Fig. 1). -/
noncomputable def bgkFluxMultiplier (τ k : ℝ) : ℂ :=
  if |k| < bgkCriticalWaveNumber τ then
    halfSpaceFluxMultiplier (bgkShearEigenfunction τ) k
  else
    (2 * Complex.I * (k : ℂ) * (τ : ℂ))⁻¹

theorem bgkFluxMultiplier_of_lt {τ k : ℝ} (hk : |k| < bgkCriticalWaveNumber τ) :
    bgkFluxMultiplier τ k = halfSpaceFluxMultiplier (bgkShearEigenfunction τ) k := by
  unfold bgkFluxMultiplier
  simp only [hk, ↓reduceIte]

theorem bgkFluxMultiplier_of_ge {τ k : ℝ} (hk : bgkCriticalWaveNumber τ ≤ |k|) :
    bgkFluxMultiplier τ k = (2 * Complex.I * (k : ℂ) * (τ : ℂ))⁻¹ := by
  unfold bgkFluxMultiplier
  have hnot : ¬ |k| < bgkCriticalWaveNumber τ := not_lt.mpr hk
  simp only [hnot, ↓reduceIte]

private theorem inv_two_I_mul_eq (k τ : ℝ) :
    (2 * Complex.I * (k : ℂ) * (τ : ℂ))⁻¹ = -Complex.I * (((2 * k * τ : ℝ)⁻¹ : ℝ) : ℂ) := by
  by_cases h0 : (2 * k * τ : ℝ) = 0
  · have h0C : (2 * (k : ℂ) * (τ : ℂ)) = 0 := by exact_mod_cast h0
    have h1 : 2 * Complex.I * (k : ℂ) * (τ : ℂ) = 0 := by
      calc 2 * Complex.I * (k : ℂ) * (τ : ℂ) = Complex.I * (2 * (k : ℂ) * (τ : ℂ)) := by ring
        _ = 0 := by rw [h0C, mul_zero]
    rw [h1, h0, inv_zero, inv_zero, Complex.ofReal_zero, mul_zero]
  · have h0C : (2 * (k : ℂ) * (τ : ℂ)) ≠ 0 := by exact_mod_cast h0
    have hden : 2 * Complex.I * (k : ℂ) * (τ : ℂ) ≠ 0 := by
      intro h; apply h0C
      have : Complex.I * (2 * (k : ℂ) * (τ : ℂ)) = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
    apply mul_left_cancel₀ hden
    rw [mul_inv_cancel₀ hden]
    push_cast
    symm
    calc (2 * Complex.I * (k : ℂ) * (τ : ℂ)) * (-Complex.I * (2 * (k : ℂ) * (τ : ℂ))⁻¹)
        = -(Complex.I ^ 2) * ((2 * (k : ℂ) * (τ : ℂ)) * (2 * (k : ℂ) * (τ : ℂ))⁻¹) := by ring
      _ = 1 := by rw [Complex.I_sq, mul_inv_cancel₀ h0C]; ring

/-- Supercritical real part `Re ŝ(k) = 0` for `|k| ≥ k_crit` (Fig. 1, main.tex line 171). -/
theorem bgkFluxMultiplier_re_of_ge {τ k : ℝ} (hk : bgkCriticalWaveNumber τ ≤ |k|) :
    (bgkFluxMultiplier τ k).re = 0 := by
  rw [bgkFluxMultiplier_of_ge hk, inv_two_I_mul_eq]
  simp

/-- Supercritical imaginary part `Im ŝ(k) = -(2 k τ)⁻¹` for `|k| ≥ k_crit`
(Fig. 1, main.tex line 171). -/
theorem bgkFluxMultiplier_im_of_ge {τ k : ℝ} (hk : bgkCriticalWaveNumber τ ≤ |k|) :
    (bgkFluxMultiplier τ k).im = -(2 * k * τ)⁻¹ := by
  rw [bgkFluxMultiplier_of_ge hk, inv_two_I_mul_eq]
  simp

/-- Value at `k = 0`: `ŝ(0) = 1 / √(2π)` (main.tex line 280). -/
theorem bgkFluxMultiplier_zero {τ : ℝ} (hτ : 0 < τ) :
    bgkFluxMultiplier τ 0 = ((√(2 * π))⁻¹ : ℝ) := by
  have hlt : |(0 : ℝ)| < bgkCriticalWaveNumber τ := by
    rw [abs_zero]; exact bgkCriticalWaveNumber_pos hτ
  rw [bgkFluxMultiplier_of_lt hlt, halfSpaceFluxMultiplier_def]
  have hcongr : ∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v 0 =
      ∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [bgkShearEigenfunction_zero, mul_one]
  rw [hcongr]
  have hint : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
    simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hcomm, integral_Ioi_mul_maxwellian]

/-- Conjugate symmetry `ŝ(-k) = ŝ(k)*` (eq. (12), main.tex line 181). -/
theorem bgkFluxMultiplier_neg (τ k : ℝ) :
    bgkFluxMultiplier τ (-k) = star (bgkFluxMultiplier τ k) := by
  by_cases hk : |k| < bgkCriticalWaveNumber τ
  · have hneg : |-k| < bgkCriticalWaveNumber τ := by rwa [abs_neg]
    rw [bgkFluxMultiplier_of_lt hneg, bgkFluxMultiplier_of_lt hk]
    exact halfSpaceFluxMultiplier_neg fun v _ => bgkShearEigenfunction_neg_k τ v k
  · push Not at hk
    have hneg : bgkCriticalWaveNumber τ ≤ |-k| := by rwa [abs_neg]
    rw [bgkFluxMultiplier_of_ge hneg, bgkFluxMultiplier_of_ge hk]
    change (2 * Complex.I * ((-k : ℝ) : ℂ) * (τ : ℂ))⁻¹ =
      starRingEnd ℂ ((2 * Complex.I * (k : ℂ) * (τ : ℂ))⁻¹)
    simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    congr 1; ring

/-- `bgkFluxMultiplier τ k` agrees with `halfSpaceFluxMultiplier (bgkShearEigenfunction τ) k`
for EVERY `k ∈ ℝ` (both subcritical and supercritical). -/
theorem bgkFluxMultiplier_eq_halfSpaceFluxMultiplier {τ k : ℝ} (hτ : 0 < τ) :
    bgkFluxMultiplier τ k = halfSpaceFluxMultiplier (bgkShearEigenfunction τ) k := by
  by_cases hk : |k| < bgkCriticalWaveNumber τ
  · exact bgkFluxMultiplier_of_lt hk
  · push Not at hk
    rw [bgkFluxMultiplier_of_ge hk, halfSpaceFluxMultiplier_def]
    have hlam : bgkShearMode τ k = -τ⁻¹ := bgkShearMode_eq_neg_inv_of_ge hτ hk
    have ha : 1 + τ * bgkShearMode τ k = 0 := by rw [hlam]; field_simp [hτ.ne']; ring
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hk
      exact not_lt_of_ge hk (bgkCriticalWaveNumber_pos hτ)
    have hcongr : ∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v k =
        (Complex.I * (τ : ℂ) * (k : ℂ))⁻¹ * ∫ v in Ioi (0 : ℝ), (maxwellian v : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [bgkShearEigenfunction_def, ha]
      simp only [Complex.ofReal_zero, zero_add]
      have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk_ne
      push_cast
      field_simp [Complex.I_ne_zero, hτC, hkC, hvC]
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (integrable_maxwellian.integrableOn (s := Ioi 0))
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcongr, hcomm, integral_Ioi_maxwellian]
    have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk_ne
    push_cast
    field_simp [Complex.I_ne_zero, hτC, hkC]

/-- Closed-form BGK half-space flux multiplier in terms of the incomplete plasma dispersion
function `Z^+` (eq. (23), main.tex line 245). -/
theorem bgkFluxMultiplier_eq_incompletePlasmaDispersion {τ k : ℝ} (hτ : 0 < τ)
    (hk0 : k ≠ 0) (hk : |k| < bgkCriticalWaveNumber τ) :
    bgkFluxMultiplier τ k =
      (2 * Complex.I * (k : ℂ) * (τ : ℂ))⁻¹ +
      (((τ * bgkShearMode τ k + 1 : ℝ) : ℂ) / ((τ ^ 2 * k ^ 2 : ℝ) : ℂ)) *
        incompletePlasmaDispersion
          (Complex.I * (((τ * bgkShearMode τ k + 1 : ℝ) : ℂ) / ((τ * k : ℝ) : ℂ))) := by
  rw [bgkFluxMultiplier_of_lt hk, halfSpaceFluxMultiplier_def, incompletePlasmaDispersion_def]
  set a : ℝ := 1 + τ * bgkShearMode τ k
  have ha_pos : 0 < a := by
    have hgt := bgkShearMode_gt_neg_inv hτ hk
    have hmul := mul_lt_mul_of_pos_left hgt hτ
    rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at hmul
    linarith
  set b : ℝ := τ * k
  have hb_ne : b ≠ 0 := mul_ne_zero hτ.ne' hk0
  set ζ : ℂ := Complex.I * ((a : ℂ) / (b : ℂ))
  have hζ_im : ζ.im ≠ 0 := by
    have : ζ.im = a / b := by
      simp only [ζ, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    rw [this]; exact div_ne_zero ha_pos.ne' hb_ne
  have hint1 : IntegrableOn (fun v : ℝ => (Complex.I * (b : ℂ))⁻¹ * (maxwellian v : ℂ)) (Ioi 0) :=
    (Complex.ofRealCLM.integrable_comp integrable_maxwellian).integrableOn.const_mul _
  have hint2 : IntegrableOn (fun v : ℝ =>
      ((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((maxwellian v : ℂ) / ((v : ℂ) - ζ))) (Ioi 0) :=
    (integrableOn_Ioi_maxwellian_div hζ_im).const_mul _
  have hsplit : ∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v k =
      (∫ v in Ioi (0 : ℝ), (Complex.I * (b : ℂ))⁻¹ * (maxwellian v : ℂ)) +
      (∫ v in Ioi (0 : ℝ),
        ((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((maxwellian v : ℂ) / ((v : ℂ) - ζ))) := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [bgkShearEigenfunction_def]
    have hden2 : (v : ℂ) - ζ ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
      exact hζ_im him
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb_ne
    have hrel : (a : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ) =
        Complex.I * (b : ℂ) * ((v : ℂ) - ζ) := by
      simp only [ζ, b]
      push_cast
      have h1 : Complex.I * ((τ : ℂ) * (k : ℂ)) * (Complex.I * ((a : ℂ) / ((τ : ℂ) * (k : ℂ)))) =
          -(a : ℂ) := by
        calc Complex.I * ((τ : ℂ) * (k : ℂ)) * (Complex.I * ((a : ℂ) / ((τ : ℂ) * (k : ℂ))))
            = Complex.I ^ 2 * (((τ : ℂ) * (k : ℂ)) * ((a : ℂ) / ((τ : ℂ) * (k : ℂ)))) := by ring
          _ = -(a : ℂ) := by rw [Complex.I_sq, mul_div_cancel₀ _ (by exact_mod_cast hb_ne)]; ring
      rw [mul_sub, h1]
      ring
    have hkey : (v : ℂ) * ((a : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹ =
        (Complex.I * (b : ℂ))⁻¹ + ((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((v : ℂ) - ζ)⁻¹ := by
      rw [hrel]
      have hIb : Complex.I * (b : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hbC
      have hden : Complex.I * (b : ℂ) * ((v : ℂ) - ζ) ≠ 0 := mul_ne_zero hIb hden2
      apply mul_left_cancel₀ hden
      have hmulL : (Complex.I * (b : ℂ) * ((v : ℂ) - ζ)) *
          ((v : ℂ) * (Complex.I * (b : ℂ) * ((v : ℂ) - ζ))⁻¹) = (v : ℂ) := by
        rw [mul_comm (v : ℂ), ← mul_assoc, mul_inv_cancel₀ hden, one_mul]
      have hmulR : (Complex.I * (b : ℂ) * ((v : ℂ) - ζ)) *
          ((Complex.I * (b : ℂ))⁻¹ +
            ((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((v : ℂ) - ζ)⁻¹) = (v : ℂ) := by
        rw [mul_add]
        have ht1 : Complex.I * (b : ℂ) * ((v : ℂ) - ζ) * (Complex.I * (b : ℂ))⁻¹ = (v : ℂ) - ζ := by
          rw [mul_comm (Complex.I * (b : ℂ)), mul_assoc, mul_inv_cancel₀ hIb, mul_one]
        have ht2 : Complex.I * (b : ℂ) * ((v : ℂ) - ζ) *
            (((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((v : ℂ) - ζ)⁻¹) = ζ := by
          rw [show Complex.I * (b : ℂ) * ((v : ℂ) - ζ) *
              (((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((v : ℂ) - ζ)⁻¹) =
              Complex.I * (b : ℂ) * ((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) *
                (((v : ℂ) - ζ) * ((v : ℂ) - ζ)⁻¹) by ring,
            mul_inv_cancel₀ hden2, mul_one]
          simp only [ζ]; push_cast; field_simp [hbC]
        rw [ht1, ht2]; ring
      rw [hmulL, hmulR]
    calc ((v * maxwellian v : ℝ) : ℂ) * ((a : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹
        = (maxwellian v : ℂ) * ((v : ℂ) * ((a : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹) := by
          push_cast; ring
      _ = (maxwellian v : ℂ) *
            ((Complex.I * (b : ℂ))⁻¹ + ((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((v : ℂ) - ζ)⁻¹) := by
          rw [hkey]
      _ = (Complex.I * (b : ℂ))⁻¹ * (maxwellian v : ℂ) +
            ((a : ℂ) / ((b ^ 2 : ℝ) : ℂ)) * ((maxwellian v : ℂ) / ((v : ℂ) - ζ)) := by ring
  have hcomm := Complex.ofRealCLM.integral_comp_comm
    (integrable_maxwellian.integrableOn (s := Ioi 0))
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hsplit, integral_const_mul, integral_const_mul, hcomm, integral_Ioi_maxwellian]
  have hterm1 : (Complex.I * (b : ℂ))⁻¹ * (((1 / 2 : ℝ) : ℂ)) =
      (2 * Complex.I * (k : ℂ) * (τ : ℂ))⁻¹ := by
    have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
    simp only [b]; push_cast; field_simp [Complex.I_ne_zero, hτC, hkC]
  rw [hterm1]
  congr 1
  have ha_comm : τ * bgkShearMode τ k + 1 = a := by simp only [a]; ring
  have hb_sq : τ ^ 2 * k ^ 2 = b ^ 2 := by simp only [b]; ring
  rw [ha_comm, hb_sq]

private theorem integrableOn_bgkFlux_integrand {τ k : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v k)
      (Ioi 0) := by
  by_cases hk : |k| < bgkCriticalWaveNumber τ
  · set a : ℝ := 1 + τ * bgkShearMode τ k
    have ha_pos : 0 < a := by
      have hmul := mul_lt_mul_of_pos_left (bgkShearMode_gt_neg_inv hτ hk) hτ
      rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at hmul; linarith
    have hmeas : AEStronglyMeasurable
        (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v k)
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_maxwellian)).continuousOn.mul ?_
      simp only [bgkShearEigenfunction_def]
      refine ContinuousOn.inv₀ (by fun_prop) fun v _ => ?_
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
      linarith
    have hdom : IntegrableOn (fun v : ℝ => a⁻¹ * (v * maxwellian v)) (Ioi 0) := by
      have h1 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
        simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
      exact h1.const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hv (maxwellian_pos v)), bgkShearEigenfunction_def, norm_inv]
    have hre : a ≤
        ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖ := by
      have := Complex.abs_re_le_norm
        ((((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ)))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at this
      exact le_trans (le_abs_self a) this
    have hinv : ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖⁻¹ ≤
        a⁻¹ := inv_anti₀ ha_pos hre
    calc v * maxwellian v *
          ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖⁻¹
        ≤ v * maxwellian v * a⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hv (maxwellian_pos v)).le
      _ = a⁻¹ * (v * maxwellian v) := by ring
  · push Not at hk
    have ha : 1 + τ * bgkShearMode τ k = 0 := by
      rw [bgkShearMode_eq_neg_inv_of_ge hτ hk]; field_simp [hτ.ne']; ring
    have hk_ne : k ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hk
      exact not_lt_of_ge hk (bgkCriticalWaveNumber_pos hτ)
    have hcongr : EqOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v k)
        (fun v : ℝ => (Complex.I * (τ : ℂ) * (k : ℂ))⁻¹ * (maxwellian v : ℂ)) (Ioi 0) := by
      intro v hv
      dsimp only
      rw [bgkShearEigenfunction_def, ha]
      simp only [Complex.ofReal_zero, zero_add]
      have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk_ne
      push_cast; field_simp [Complex.I_ne_zero, hτC, hkC, hvC]
    have hint : IntegrableOn
        (fun v : ℝ => (Complex.I * (τ : ℂ) * (k : ℂ))⁻¹ * (maxwellian v : ℂ)) (Ioi 0) :=
      (Complex.ofRealCLM.integrable_comp integrable_maxwellian).integrableOn.const_mul _
    exact hint.congr_fun hcongr.symm measurableSet_Ioi

/-- Explicit real-part integral formula for `bgkFluxMultiplier τ k` when `|k| < k_crit`. -/
theorem bgkFluxMultiplier_re_eq {τ k : ℝ} (hτ : 0 < τ) (hk : |k| < bgkCriticalWaveNumber τ) :
    (bgkFluxMultiplier τ k).re =
      ∫ v in Ioi (0 : ℝ), v * maxwellian v *
        ((1 + τ * bgkShearMode τ k) /
          ((1 + τ * bgkShearMode τ k) ^ 2 + (τ * k * v) ^ 2)) := by
  rw [bgkFluxMultiplier_of_lt hk, halfSpaceFluxMultiplier_def]
  have hcomm := Complex.reCLM.integral_comp_comm (integrableOn_bgkFlux_integrand (k := k) hτ)
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [bgkShearEigenfunction_def]
  set a : ℝ := 1 + τ * bgkShearMode τ k
  set b : ℝ := τ * k * v
  have h1 : (((v * maxwellian v : ℝ) : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))⁻¹).re =
      v * maxwellian v * (((a : ℂ) + Complex.I * (b : ℂ))⁻¹).re := by
    simp [Complex.mul_re]
  rw [h1]
  congr 1
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [sq]

/-- Explicit imaginary-part integral formula for `bgkFluxMultiplier τ k` when `|k| < k_crit`. -/
theorem bgkFluxMultiplier_im_eq {τ k : ℝ} (hτ : 0 < τ) (hk : |k| < bgkCriticalWaveNumber τ) :
    (bgkFluxMultiplier τ k).im =
      -∫ v in Ioi (0 : ℝ), v * maxwellian v *
        ((τ * k * v) / ((1 + τ * bgkShearMode τ k) ^ 2 + (τ * k * v) ^ 2)) := by
  rw [bgkFluxMultiplier_of_lt hk, halfSpaceFluxMultiplier_def]
  have hcomm := Complex.imCLM.integral_comp_comm (integrableOn_bgkFlux_integrand (k := k) hτ)
  simp only [Complex.imCLM_apply] at hcomm
  rw [← hcomm, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [bgkShearEigenfunction_def]
  set a : ℝ := 1 + τ * bgkShearMode τ k
  set b : ℝ := τ * k * v
  have h1 : (((v * maxwellian v : ℝ) : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))⁻¹).im =
      v * maxwellian v * (((a : ℂ) + Complex.I * (b : ℂ))⁻¹).im := by
    simp [Complex.mul_im]
  rw [h1]
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_re, zero_add, Complex.add_re, Complex.mul_re, mul_zero,
    sub_zero, add_zero, sq]
  ring

/-- Strict positivity `0 < Re ŝ(k)` in the subcritical regime `|k| < k_crit`. -/
theorem bgkFluxMultiplier_re_pos {τ k : ℝ} (hτ : 0 < τ) (hk : |k| < bgkCriticalWaveNumber τ) :
    0 < (bgkFluxMultiplier τ k).re := by
  rw [bgkFluxMultiplier_re_eq hτ hk]
  set a : ℝ := 1 + τ * bgkShearMode τ k
  have ha_pos : 0 < a := by
    have hmul := mul_lt_mul_of_pos_left (bgkShearMode_gt_neg_inv hτ hk) hτ
    rw [mul_neg, mul_inv_cancel₀ hτ.ne'] at hmul; linarith
  set f : ℝ → ℝ := fun v => v * maxwellian v * (a / (a ^ 2 + (τ * k * v) ^ 2))
  have hf_int : IntegrableOn f (Ioi 0) := by
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (continuous_id.mul continuous_maxwellian).continuousOn.mul
        (continuousOn_const.div (by fun_prop) fun v _ => by positivity)
    have hdom : IntegrableOn (fun v : ℝ => a⁻¹ * (v * maxwellian v)) (Ioi 0) := by
      have h1 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
        simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
      exact h1.const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [Real.norm_eq_abs, abs_of_pos (by have := maxwellian_pos v; positivity)]
    have hfrac : a / (a ^ 2 + (τ * k * v) ^ 2) ≤ a⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : a⁻¹ * (a ^ 2 + (τ * k * v) ^ 2) = a + a⁻¹ * (τ * k * v) ^ 2 := by
        field_simp [ha_pos.ne']
      nlinarith [sq_nonneg (τ * k * v), inv_pos.mpr ha_pos]
    calc v * maxwellian v * (a / (a ^ 2 + (τ * k * v) ^ 2))
        ≤ v * maxwellian v * a⁻¹ :=
          mul_le_mul_of_nonneg_left hfrac (mul_pos hv0 (maxwellian_pos v)).le
      _ = a⁻¹ * (v * maxwellian v) := by ring
  have hf_nonneg : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ f v := fun v hv => by
    have hv0 : 0 < v := hv
    have := maxwellian_pos v
    dsimp only [f]
    positivity
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun v hv => lt_of_lt_of_le zero_lt_one hv.1
  have hmono : ∫ v in Icc (1 : ℝ) 2, f v ≤ ∫ v in Ioi (0 : ℝ), f v :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf_nonneg)
      (Eventually.of_forall hsub)
  have hlow : ∀ v ∈ Icc (1 : ℝ) 2,
      1 * maxwellian 2 * (a / (a ^ 2 + (τ * k * 2) ^ 2)) ≤ f v := by
    intro v hv
    have hv1 : 1 ≤ v := hv.1
    have hv2 : v ≤ 2 := hv.2
    have hm : maxwellian 2 ≤ maxwellian v := by
      rw [maxwellian_def, maxwellian_def]
      gcongr
    have hden : a ^ 2 + (τ * k * v) ^ 2 ≤ a ^ 2 + (τ * k * 2) ^ 2 := by
      have : (τ * k * v) ^ 2 ≤ (τ * k * 2) ^ 2 :=
        calc (τ * k * v) ^ 2 = (τ * k) ^ 2 * v ^ 2 := by ring
          _ ≤ (τ * k) ^ 2 * 2 ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hv2 2) (sq_nonneg _)
          _ = (τ * k * 2) ^ 2 := by ring
      linarith
    have hfrac : a / (a ^ 2 + (τ * k * 2) ^ 2) ≤ a / (a ^ 2 + (τ * k * v) ^ 2) :=
      div_le_div_of_nonneg_left ha_pos.le (by positivity) hden
    have hvm : 1 * maxwellian 2 ≤ v * maxwellian v :=
      mul_le_mul hv1 hm (maxwellian_pos 2).le (by linarith)
    exact mul_le_mul hvm hfrac (by positivity) (mul_nonneg (by linarith) (maxwellian_pos v).le)
  have hc_pos : 0 < 1 * maxwellian 2 * (a / (a ^ 2 + (τ * k * 2) ^ 2)) := by
    have := maxwellian_pos 2; positivity
  have hIcc : 1 * maxwellian 2 * (a / (a ^ 2 + (τ * k * 2) ^ 2)) ≤ ∫ v in Icc (1 : ℝ) 2, f v := by
    have hle := setIntegral_mono_on (integrableOn_const (by simp)) (hf_int.mono_set hsub)
      measurableSet_Icc hlow
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2),
      show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at hle
    exact hle
  exact lt_of_lt_of_le hc_pos (le_trans hIcc hmono)

theorem bgkFluxMultiplier_re_nonneg {τ : ℝ} (hτ : 0 < τ) (k : ℝ) :
    0 ≤ (bgkFluxMultiplier τ k).re := by
  by_cases hk : |k| < bgkCriticalWaveNumber τ
  · exact (bgkFluxMultiplier_re_pos hτ hk).le
  · push Not at hk; rw [bgkFluxMultiplier_re_of_ge hk]

/-- Global continuity of the BGK half-space flux multiplier `k ↦ ŝ(k)` on `ℝ` (including
across the critical wave numbers `k = ±k_crit`). -/
theorem continuous_bgkFluxMultiplier {τ : ℝ} (hτ : 0 < τ) :
    Continuous (bgkFluxMultiplier τ) := by
  rw [show bgkFluxMultiplier τ = fun k => halfSpaceFluxMultiplier (bgkShearEigenfunction τ) k from
    funext fun k => bgkFluxMultiplier_eq_halfSpaceFluxMultiplier hτ]
  simp only [halfSpaceFluxMultiplier_def]
  refine continuous_iff_continuousAt.mpr fun k₀ => ?_
  by_cases hk0 : k₀ = 0
  · subst hk0
    have ha_cont : Continuous (fun k : ℝ => 1 + τ * bgkShearMode τ k) :=
      continuous_const.add (continuous_const.mul (continuous_bgkShearMode hτ))
    have ha0 : (1 + τ * bgkShearMode τ 0 : ℝ) = 1 := by simp [bgkShearMode_zero]
    have hnhds : ∀ᶠ k : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < 1 + τ * bgkShearMode τ k :=
      ha_cont.continuousAt.eventually (by dsimp only; rw [ha0]; exact Ioi_mem_nhds (by norm_num))
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨r, hr, hball⟩
    have hdom : IntegrableOn (fun v : ℝ => 2 * (v * maxwellian v)) (Ioi 0) := by
      have h1 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
        simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
      exact h1.const_mul 2
    refine MeasureTheory.continuousAt_of_dominated (bound := fun v => 2 * (v * maxwellian v))
      ?_ ?_ hdom ?_
    · filter_upwards [Metric.ball_mem_nhds 0 hr] with k _
      exact (integrableOn_bgkFlux_integrand hτ).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds 0 hr] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have ha_gt : (1 / 2 : ℝ) < 1 + τ * bgkShearMode τ k := hball hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hv (maxwellian_pos v)), bgkShearEigenfunction_def, norm_inv]
      have hre : (1 / 2 : ℝ) ≤
          ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖ := by
        have h1 := Complex.abs_re_le_norm
          (((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at h1
        exact le_trans ha_gt.le (le_trans (le_abs_self _) h1)
      have hinv : ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖⁻¹ ≤
          2 := le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hre) (by norm_num)
      calc v * maxwellian v *
            ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖⁻¹
          ≤ v * maxwellian v * 2 :=
            mul_le_mul_of_nonneg_left hinv (mul_pos hv (maxwellian_pos v)).le
        _ = 2 * (v * maxwellian v) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      simp only [bgkShearEigenfunction_def]
      refine continuousAt_const.mul (ContinuousAt.inv₀ ?_ ?_)
      · exact (Complex.continuous_ofReal.comp ha_cont).continuousAt.add
          (continuousAt_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).continuousAt)
      · simp [bgkShearMode_zero]
  · set r : ℝ := |k₀| / 2
    have hr : 0 < r := half_pos (abs_pos.mpr hk0)
    have hdom : IntegrableOn (fun v : ℝ => (τ * r)⁻¹ * maxwellian v) (Ioi 0) :=
      integrable_maxwellian.integrableOn.const_mul _
    refine MeasureTheory.continuousAt_of_dominated (bound := fun v => (τ * r)⁻¹ * maxwellian v)
      ?_ ?_ hdom ?_
    · filter_upwards [Metric.ball_mem_nhds k₀ hr] with k _
      exact (integrableOn_bgkFlux_integrand hτ).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds k₀ hr] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      have hk_ge : r ≤ |k| := by
        have hdist : |k - k₀| < r := by rwa [Metric.mem_ball, Real.dist_eq] at hk
        have htri := abs_sub_abs_le_abs_sub k₀ k
        rw [abs_sub_comm] at htri
        have hr_eq : r = |k₀| / 2 := rfl
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos hv0 (maxwellian_pos v)), bgkShearEigenfunction_def, norm_inv]
      have him : τ * r * v ≤
          ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖ := by
        have h1 := Complex.abs_im_le_norm
          (((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_re, zero_add] at h1
        rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hv0] at h1
        have : τ * r * v ≤ τ * |k| * v := by gcongr
        exact le_trans this h1
      have hinv : ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖⁻¹ ≤
          (τ * r * v)⁻¹ := inv_anti₀ (by positivity) him
      calc v * maxwellian v *
            ‖(((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))‖⁻¹
          ≤ v * maxwellian v * (τ * r * v)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (mul_pos hv0 (maxwellian_pos v)).le
        _ = (τ * r)⁻¹ * maxwellian v := by field_simp [hτ.ne', hr.ne', hv0.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      simp only [bgkShearEigenfunction_def]
      refine continuousAt_const.mul (ContinuousAt.inv₀ ?_ ?_)
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.add
            (continuous_const.mul (continuous_bgkShearMode hτ)))).continuousAt.add
          (continuousAt_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).continuousAt)
      · intro h0
        have him := congr_arg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_re, zero_add, Complex.zero_im] at him
        exact mul_ne_zero (mul_ne_zero hτ.ne' hk0) hv.ne' him

/-- Small-wavenumber expansion of the real part: `Re ŝ(k) = (√(2π))⁻¹ + O(k²)` near `k = 0`. -/
theorem bgkFluxMultiplier_re_isBigO_sub {τ : ℝ} (hτ : 0 < τ) :
    (fun k : ℝ => (bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹) =O[𝓝 0] (fun k : ℝ => k ^ 2) := by
  rcases Asymptotics.isBigO_iff.mp (bgkShearMode_isBigO_sq hτ) with ⟨C₀, hC₀⟩
  rcases Metric.eventually_nhds_iff.mp hC₀ with ⟨r₁, hr₁, hball₁⟩
  have ha_cont : Continuous (fun k : ℝ => 1 + τ * bgkShearMode τ k) :=
    continuous_const.add (continuous_const.mul (continuous_bgkShearMode hτ))
  have ha0 : (1 + τ * bgkShearMode τ 0 : ℝ) = 1 := by simp [bgkShearMode_zero]
  have hnhds₁ : ∀ᶠ k : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < 1 + τ * bgkShearMode τ k :=
    ha_cont.continuousAt.eventually (by dsimp only; rw [ha0]; exact Ioi_mem_nhds (by norm_num))
  have hnhds₂ : ∀ᶠ k : ℝ in 𝓝 (0 : ℝ), 1 + τ * bgkShearMode τ k < 2 :=
    ha_cont.continuousAt.eventually
      (by dsimp only; rw [ha0]; exact Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hnhds := hnhds₁.and hnhds₂
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨r₂, hr₂, hball₂⟩
  set C₁ := max C₀ 0
  set r := min (min r₁ r₂) (bgkCriticalWaveNumber τ)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (bgkCriticalWaveNumber_pos hτ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * τ * C₁ / √(2 * π) + 8 * τ ^ 2 / √(2 * π), ?_⟩
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero] at hk
  have hk_lt : |k| < bgkCriticalWaveNumber τ := lt_of_lt_of_le hk (min_le_right _ _)
  have hk1 : dist k 0 < r₁ := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hk (le_trans (min_le_left _ _) (min_le_left _ _))
  have hk2 : dist k 0 < r₂ := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hk (le_trans (min_le_left _ _) (min_le_right _ _))
  have hlam_le : |bgkShearMode τ k| ≤ C₁ * k ^ 2 := by
    have h := hball₁ hk1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg k)] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg k))
  rcases hball₂ hk2 with ⟨ha_lo, ha_hi⟩
  set a : ℝ := 1 + τ * bgkShearMode τ k
  have hsub : (bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹ =
      ∫ v in Ioi (0 : ℝ), v * maxwellian v * (a / (a ^ 2 + (τ * k * v) ^ 2) - 1) := by
    rw [bgkFluxMultiplier_re_eq hτ hk_lt, ← integral_Ioi_mul_maxwellian]
    have hint1 : IntegrableOn (fun v : ℝ => v * maxwellian v * (a / (a ^ 2 + (τ * k * v) ^ 2)))
        (Ioi 0) := by
      have hre_int : IntegrableOn
          (fun v : ℝ => (((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v k).re)
          (Ioi 0) :=
        Complex.reCLM.integrable_comp (integrableOn_bgkFlux_integrand (k := k) hτ)
      refine hre_int.congr_fun (fun v _ => ?_) measurableSet_Ioi
      simp only [bgkShearEigenfunction_def]
      rw [show (((v * maxwellian v : ℝ) : ℂ) *
          (((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹).re =
          v * maxwellian v *
            ((((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹).re
          by simp [Complex.mul_re]]
      congr 1; rw [Complex.inv_re, Complex.normSq_apply]; simp [a, sq]
    have hint2 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
      simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg k), hsub]
  have hint_dom : IntegrableOn
      (fun v : ℝ => (8 * τ * C₁ * (v * maxwellian v) + 4 * τ ^ 2 * (v ^ 3 * maxwellian v)) * k ^ 2)
      (Ioi 0) := by
    have h1 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
      simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
    have h3 : IntegrableOn (fun v : ℝ => v ^ 3 * maxwellian v) (Ioi 0) :=
      integrableOn_Ioi_pow_mul_maxwellian 3
    exact ((h1.const_mul _).add (h3.const_mul _)).mul_const _
  have hpt : ∀ v ∈ Ioi (0 : ℝ),
      ‖v * maxwellian v * (a / (a ^ 2 + (τ * k * v) ^ 2) - 1)‖ ≤
      (8 * τ * C₁ * (v * maxwellian v) + 4 * τ ^ 2 * (v ^ 3 * maxwellian v)) * k ^ 2 := by
    intro v hv
    have hv0 : 0 < v := hv
    have hC₁ : 0 ≤ C₁ := le_max_right C₀ 0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hv0 (maxwellian_pos v))]
    have hden_ge : (1 / 4 : ℝ) ≤ a ^ 2 + (τ * k * v) ^ 2 := by nlinarith [sq_nonneg (τ * k * v)]
    have hden_pos : 0 < a ^ 2 + (τ * k * v) ^ 2 := by linarith
    have hfrac : a / (a ^ 2 + (τ * k * v) ^ 2) - 1 =
        (a * (1 - a) - (τ * k * v) ^ 2) / (a ^ 2 + (τ * k * v) ^ 2) := by
      field_simp [hden_pos.ne']; ring
    rw [hfrac, abs_div, abs_of_pos hden_pos]
    have hnum : |a * (1 - a) - (τ * k * v) ^ 2| ≤ 2 * τ * C₁ * k ^ 2 + τ ^ 2 * v ^ 2 * k ^ 2 := by
      calc |a * (1 - a) - (τ * k * v) ^ 2|
          ≤ |a * (1 - a)| + |(τ * k * v) ^ 2| := abs_sub _ _
        _ = a * (τ * |bgkShearMode τ k|) + τ ^ 2 * v ^ 2 * k ^ 2 := by
            rw [abs_mul, abs_of_pos (by linarith), show 1 - a = -(τ * bgkShearMode τ k) by
              simp only [a]; ring, abs_neg, abs_mul, abs_of_pos hτ,
              abs_of_nonneg (sq_nonneg (τ * k * v))]
            ring
        _ ≤ 2 * (τ * (C₁ * k ^ 2)) + τ ^ 2 * v ^ 2 * k ^ 2 := by
            have : a * (τ * |bgkShearMode τ k|) ≤ 2 * (τ * (C₁ * k ^ 2)) :=
              mul_le_mul ha_hi.le (mul_le_mul_of_nonneg_left hlam_le hτ.le) (by positivity)
                (by norm_num)
            linarith
        _ = 2 * τ * C₁ * k ^ 2 + τ ^ 2 * v ^ 2 * k ^ 2 := by ring
    have hq : |a * (1 - a) - (τ * k * v) ^ 2| / (a ^ 2 + (τ * k * v) ^ 2) ≤
        (8 * τ * C₁ + 4 * τ ^ 2 * v ^ 2) * k ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      calc |a * (1 - a) - (τ * k * v) ^ 2|
          ≤ 2 * τ * C₁ * k ^ 2 + τ ^ 2 * v ^ 2 * k ^ 2 := hnum
        _ = (8 * τ * C₁ + 4 * τ ^ 2 * v ^ 2) * k ^ 2 * (1 / 4) := by ring
        _ ≤ (8 * τ * C₁ + 4 * τ ^ 2 * v ^ 2) * k ^ 2 * (a ^ 2 + (τ * k * v) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    calc v * maxwellian v * (|a * (1 - a) - (τ * k * v) ^ 2| / (a ^ 2 + (τ * k * v) ^ 2))
        ≤ v * maxwellian v * ((8 * τ * C₁ + 4 * τ ^ 2 * v ^ 2) * k ^ 2) :=
          mul_le_mul_of_nonneg_left hq (mul_pos hv0 (maxwellian_pos v)).le
      _ = (8 * τ * C₁ * (v * maxwellian v) + 4 * τ ^ 2 * (v ^ 3 * maxwellian v)) * k ^ 2 := by ring
  have hle := MeasureTheory.norm_integral_le_of_norm_le hint_dom
    (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  rw [Real.norm_eq_abs] at hle
  have h1 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
    simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
  have h3 : IntegrableOn (fun v : ℝ => v ^ 3 * maxwellian v) (Ioi 0) :=
    integrableOn_Ioi_pow_mul_maxwellian 3
  have hval : ∫ v in Ioi (0 : ℝ),
      (8 * τ * C₁ * (v * maxwellian v) + 4 * τ ^ 2 * (v ^ 3 * maxwellian v)) * k ^ 2 =
      (8 * τ * C₁ / √(2 * π) + 8 * τ ^ 2 / √(2 * π)) * k ^ 2 := by
    rw [integral_mul_const, integral_add (h1.const_mul _) (h3.const_mul _),
      integral_const_mul, integral_const_mul, integral_Ioi_mul_maxwellian,
      integral_Ioi_cube_mul_maxwellian]
    ring
  linarith

/-- Small-wavenumber expansion of the imaginary part: `Im ŝ(k) = -τ k / 2 + O(k³)` near `k = 0`. -/
theorem bgkFluxMultiplier_im_isBigO_add {τ : ℝ} (hτ : 0 < τ) :
    (fun k : ℝ => (bgkFluxMultiplier τ k).im + τ * k / 2) =O[𝓝 0] (fun k : ℝ => k ^ 3) := by
  rcases Asymptotics.isBigO_iff.mp (bgkShearMode_isBigO_sq hτ) with ⟨C₀, hC₀⟩
  rcases Metric.eventually_nhds_iff.mp hC₀ with ⟨r₁, hr₁, hball₁⟩
  have ha_cont : Continuous (fun k : ℝ => 1 + τ * bgkShearMode τ k) :=
    continuous_const.add (continuous_const.mul (continuous_bgkShearMode hτ))
  have ha0 : (1 + τ * bgkShearMode τ 0 : ℝ) = 1 := by simp [bgkShearMode_zero]
  have hnhds₁ : ∀ᶠ k : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < 1 + τ * bgkShearMode τ k :=
    ha_cont.continuousAt.eventually (by dsimp only; rw [ha0]; exact Ioi_mem_nhds (by norm_num))
  have hnhds₂ : ∀ᶠ k : ℝ in 𝓝 (0 : ℝ), 1 + τ * bgkShearMode τ k < 2 :=
    ha_cont.continuousAt.eventually
      (by dsimp only; rw [ha0]; exact Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hnhds := hnhds₁.and hnhds₂
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨r₂, hr₂, hball₂⟩
  set C₁ := max C₀ 0
  set r := min (min r₁ r₂) (bgkCriticalWaveNumber τ)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (bgkCriticalWaveNumber_pos hτ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * τ ^ 2 * C₁ + 6 * τ ^ 3, ?_⟩
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero] at hk
  have hk_lt : |k| < bgkCriticalWaveNumber τ := lt_of_lt_of_le hk (min_le_right _ _)
  have hk1 : dist k 0 < r₁ := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hk (le_trans (min_le_left _ _) (min_le_left _ _))
  have hk2 : dist k 0 < r₂ := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hk (le_trans (min_le_left _ _) (min_le_right _ _))
  have hlam_le : |bgkShearMode τ k| ≤ C₁ * k ^ 2 := by
    have h := hball₁ hk1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg k)] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg k))
  rcases hball₂ hk2 with ⟨ha_lo, ha_hi⟩
  set a : ℝ := 1 + τ * bgkShearMode τ k
  have hsub : (bgkFluxMultiplier τ k).im + τ * k / 2 =
      -∫ v in Ioi (0 : ℝ), v * maxwellian v *
        ((τ * k * v) / (a ^ 2 + (τ * k * v) ^ 2) - τ * k * v) := by
    rw [bgkFluxMultiplier_im_eq hτ hk_lt]
    have hint1 : IntegrableOn (fun v : ℝ => v * maxwellian v *
        ((τ * k * v) / (a ^ 2 + (τ * k * v) ^ 2))) (Ioi 0) := by
      have him_int : IntegrableOn
          (fun v : ℝ => -(((v * maxwellian v : ℝ) : ℂ) * bgkShearEigenfunction τ v k).im)
          (Ioi 0) :=
        (Complex.imCLM.integrable_comp (integrableOn_bgkFlux_integrand (k := k) hτ)).neg
      refine him_int.congr_fun (fun v _ => ?_) measurableSet_Ioi
      simp only [bgkShearEigenfunction_def]
      rw [show (((v * maxwellian v : ℝ) : ℂ) *
          (((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹).im =
          v * maxwellian v *
            ((((1 + τ * bgkShearMode τ k : ℝ) : ℂ) + Complex.I * ((τ * k * v : ℝ) : ℂ))⁻¹).im
          by simp [Complex.mul_im]]
      rw [Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_re, zero_add, Complex.add_re, Complex.mul_re,
        mul_zero, sub_zero, add_zero, sq]
      simp only [a]; ring
    have hint2 : IntegrableOn (fun v : ℝ => v * maxwellian v * (τ * k * v)) (Ioi 0) := by
      have h2 : IntegrableOn (fun v : ℝ => (τ * k) * (v ^ 2 * maxwellian v)) (Ioi 0) :=
        (integrableOn_Ioi_pow_mul_maxwellian 2).const_mul (τ * k)
      refine h2.congr_fun (fun v _ => by ring) measurableSet_Ioi
    have hval2 : ∫ v in Ioi (0 : ℝ), v * maxwellian v * (τ * k * v) = τ * k / 2 := by
      have heq : (fun v : ℝ => v * maxwellian v * (τ * k * v)) =
          fun v => (τ * k) * (v ^ 2 * maxwellian v) := by ext v; ring
      rw [heq, integral_const_mul, integral_Ioi_sq_mul_maxwellian]; ring
    have hdiff : ∫ v in Ioi (0 : ℝ), v * maxwellian v *
        ((τ * k * v) / (a ^ 2 + (τ * k * v) ^ 2) - τ * k * v) =
        (∫ v in Ioi (0 : ℝ), v * maxwellian v * ((τ * k * v) / (a ^ 2 + (τ * k * v) ^ 2))) -
        (∫ v in Ioi (0 : ℝ), v * maxwellian v * (τ * k * v)) := by
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
    rw [hdiff, hval2]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hsub, abs_neg]
  have h2 := integrableOn_Ioi_pow_mul_maxwellian 2
  have h4 := integrableOn_Ioi_pow_mul_maxwellian 4
  have hint_dom : IntegrableOn
      (fun v : ℝ => (12 * τ ^ 2 * C₁ * (v ^ 2 * maxwellian v) +
        4 * τ ^ 3 * (v ^ 4 * maxwellian v)) * |k| ^ 3) (Ioi 0) :=
    ((h2.const_mul _).add (h4.const_mul _)).mul_const _
  have hpt : ∀ v ∈ Ioi (0 : ℝ),
      ‖v * maxwellian v * ((τ * k * v) / (a ^ 2 + (τ * k * v) ^ 2) - τ * k * v)‖ ≤
      (12 * τ ^ 2 * C₁ * (v ^ 2 * maxwellian v) +
        4 * τ ^ 3 * (v ^ 4 * maxwellian v)) * |k| ^ 3 := by
    intro v hv
    have hv0 : 0 < v := hv
    have hC₁ : 0 ≤ C₁ := le_max_right C₀ 0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hv0 (maxwellian_pos v))]
    have hden_ge : (1 / 4 : ℝ) ≤ a ^ 2 + (τ * k * v) ^ 2 := by nlinarith [sq_nonneg (τ * k * v)]
    have hden_pos : 0 < a ^ 2 + (τ * k * v) ^ 2 := by linarith
    have hfrac : (τ * k * v) / (a ^ 2 + (τ * k * v) ^ 2) - τ * k * v =
        (τ * k * v) * ((1 - a ^ 2) - (τ * k * v) ^ 2) / (a ^ 2 + (τ * k * v) ^ 2) := by
      field_simp [hden_pos.ne']; ring
    rw [hfrac, abs_div, abs_mul, abs_of_pos hden_pos]
    have h1a2 : |1 - a ^ 2| ≤ 3 * τ * C₁ * k ^ 2 := by
      rw [show 1 - a ^ 2 = (1 + a) * (1 - a) by ring, abs_mul, abs_of_pos (by linarith),
        show 1 - a = -(τ * bgkShearMode τ k) by simp only [a]; ring,
        abs_neg, abs_mul, abs_of_pos hτ]
      calc (1 + a) * (τ * |bgkShearMode τ k|)
          ≤ 3 * (τ * (C₁ * k ^ 2)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlam_le hτ.le) (by positivity)
              (by norm_num)
        _ = 3 * τ * C₁ * k ^ 2 := by ring
    have hnum : |(1 - a ^ 2) - (τ * k * v) ^ 2| ≤ 3 * τ * C₁ * k ^ 2 + τ ^ 2 * v ^ 2 * k ^ 2 := by
      calc |(1 - a ^ 2) - (τ * k * v) ^ 2|
          ≤ |1 - a ^ 2| + |(τ * k * v) ^ 2| := abs_sub _ _
        _ ≤ 3 * τ * C₁ * k ^ 2 + τ ^ 2 * v ^ 2 * k ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg (τ * k * v))]; linarith
    have habs_tkv : |τ * k * v| = τ * |k| * v := by
      rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hv0]
    have hq : |τ * k * v| * |(1 - a ^ 2) - (τ * k * v) ^ 2| / (a ^ 2 + (τ * k * v) ^ 2) ≤
        (12 * τ ^ 2 * C₁ * v + 4 * τ ^ 3 * v ^ 3) * |k| ^ 3 := by
      rw [div_le_iff₀ hden_pos, habs_tkv]
      have hk3 : |k| * k ^ 2 = |k| ^ 3 := by rw [← sq_abs k]; ring
      have hprod : (τ * |k| * v) * |(1 - a ^ 2) - (τ * k * v) ^ 2| ≤
          (3 * τ ^ 2 * C₁ * v + τ ^ 3 * v ^ 3) * |k| ^ 3 := by
        calc (τ * |k| * v) * |(1 - a ^ 2) - (τ * k * v) ^ 2|
            ≤ (τ * |k| * v) * (3 * τ * C₁ * k ^ 2 + τ ^ 2 * v ^ 2 * k ^ 2) :=
              mul_le_mul_of_nonneg_left hnum (by positivity)
          _ = (3 * τ ^ 2 * C₁ * v + τ ^ 3 * v ^ 3) * (|k| * k ^ 2) := by ring
          _ = (3 * τ ^ 2 * C₁ * v + τ ^ 3 * v ^ 3) * |k| ^ 3 := by rw [hk3]
      calc (τ * |k| * v) * |(1 - a ^ 2) - (τ * k * v) ^ 2|
          ≤ (3 * τ ^ 2 * C₁ * v + τ ^ 3 * v ^ 3) * |k| ^ 3 := hprod
        _ = (12 * τ ^ 2 * C₁ * v + 4 * τ ^ 3 * v ^ 3) * |k| ^ 3 * (1 / 4) := by ring
        _ ≤ (12 * τ ^ 2 * C₁ * v + 4 * τ ^ 3 * v ^ 3) * |k| ^ 3 * (a ^ 2 + (τ * k * v) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    calc v * maxwellian v *
          (|τ * k * v| * |(1 - a ^ 2) - (τ * k * v) ^ 2| / (a ^ 2 + (τ * k * v) ^ 2))
        ≤ v * maxwellian v * ((12 * τ ^ 2 * C₁ * v + 4 * τ ^ 3 * v ^ 3) * |k| ^ 3) :=
          mul_le_mul_of_nonneg_left hq (mul_pos hv0 (maxwellian_pos v)).le
      _ = (12 * τ ^ 2 * C₁ * (v ^ 2 * maxwellian v) + 4 * τ ^ 3 * (v ^ 4 * maxwellian v)) *
            |k| ^ 3 := by ring
  have hle := MeasureTheory.norm_integral_le_of_norm_le hint_dom
    (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  rw [Real.norm_eq_abs] at hle
  have hval : ∫ v in Ioi (0 : ℝ),
      (12 * τ ^ 2 * C₁ * (v ^ 2 * maxwellian v) + 4 * τ ^ 3 * (v ^ 4 * maxwellian v)) * |k| ^ 3 =
      (6 * τ ^ 2 * C₁ + 6 * τ ^ 3) * |k| ^ 3 := by
    rw [integral_mul_const, integral_add (h2.const_mul _) (h4.const_mul _),
      integral_const_mul, integral_const_mul, integral_Ioi_sq_mul_maxwellian,
      integral_Ioi_pow_four_mul_maxwellian]
    ring
  linarith

/-! ### Boundary-Condition Coefficient Function `η(L)` (Eq. (16)) -/

/-- Real part of the integrand of eq. (16) (main.tex line 208) for the BGK shear mode:
`Re (((1 - e^{-i L k}) / λ̂(k)) (ŝ(k) - (1 - α) ŝ(k)*))`. -/
noncomputable def etaBGKIntegrand (τ α L k : ℝ) : ℝ :=
  (((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (bgkShearMode τ k : ℂ)) *
    (bgkFluxMultiplier τ k - ((1 - α : ℝ) : ℂ) * star (bgkFluxMultiplier τ k))).re

theorem etaBGKIntegrand_def (τ α L k : ℝ) :
    etaBGKIntegrand τ α L k =
      (((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (bgkShearMode τ k : ℂ)) *
        (bgkFluxMultiplier τ k - ((1 - α : ℝ) : ℂ) * star (bgkFluxMultiplier τ k))).re := by rfl

/-- Explicit real-imaginary splitting of `etaBGKIntegrand`. -/
theorem etaBGKIntegrand_eq (τ α L k : ℝ) :
    etaBGKIntegrand τ α L k =
      ((1 - Real.cos (L * k)) * α * (bgkFluxMultiplier τ k).re -
        Real.sin (L * k) * (2 - α) * (bgkFluxMultiplier τ k).im) / bgkShearMode τ k := by
  rw [etaBGKIntegrand_def]
  have hexp : Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) =
      (Real.cos (L * k) : ℂ) - Complex.I * (Real.sin (L * k) : ℂ) := by
    rw [show -Complex.I * (L : ℂ) * (k : ℂ) = (((-(L * k) : ℝ) : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  set s := bgkFluxMultiplier τ k
  have hstar : star s = ⟨s.re, -s.im⟩ := by
    change starRingEnd ℂ s = ⟨s.re, -s.im⟩
    apply Complex.ext <;> simp
  have hdiff : s - ((1 - α : ℝ) : ℂ) * star s =
      ⟨α * s.re, (2 - α) * s.im⟩ := by
    rw [hstar]
    apply Complex.ext <;> simp <;> ring
  have hnum : (1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) *
      (s - ((1 - α : ℝ) : ℂ) * star s) =
      ⟨(1 - Real.cos (L * k)) * α * s.re - Real.sin (L * k) * (2 - α) * s.im,
        (1 - Real.cos (L * k)) * (2 - α) * s.im + Real.sin (L * k) * α * s.re⟩ := by
    rw [hexp, hdiff]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;>
      ring
  rw [div_mul_eq_mul_div, hnum, Complex.div_ofReal_re]

/-- Supercritical simplification: for `k ≥ k_crit`,
`etaBGKIntegrand τ α L k = -((2 - α) / 2) * (sin(L k) / k)`. -/
theorem etaBGKIntegrand_of_ge {τ α L k : ℝ} (hτ : 0 < τ)
    (hk : bgkCriticalWaveNumber τ ≤ k) :
    etaBGKIntegrand τ α L k = -((2 - α) / 2) * (Real.sin (L * k) / k) := by
  have hk_pos : 0 < k := lt_of_lt_of_le (bgkCriticalWaveNumber_pos hτ) hk
  have hk_abs : bgkCriticalWaveNumber τ ≤ |k| := by rwa [abs_of_pos hk_pos]
  rw [etaBGKIntegrand_eq, bgkFluxMultiplier_re_of_ge hk_abs, bgkFluxMultiplier_im_of_ge hk_abs,
    bgkShearMode_eq_neg_inv_of_ge hτ hk_abs]
  field_simp [hτ.ne', hk_pos.ne']
  ring

/-- Small-wavenumber lower bound `|bgkShearMode τ k| ≥ (τ / 2) k²` on `(0, δ)`. -/
private theorem exists_bgkShearMode_quad_bounds {τ : ℝ} (hτ : 0 < τ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ bgkCriticalWaveNumber τ / 2 ∧
      ∀ k ∈ Ioo (0 : ℝ) δ,
        |bgkShearMode τ k + τ * k ^ 2| ≤ C * k ^ 4 ∧ (τ / 2) * k ^ 2 ≤ |bgkShearMode τ k| := by
  rcases Asymptotics.isBigO_iff.mp (bgkShearMode_isBigO_sub_quad hτ) with ⟨C₀, hC₀⟩
  rcases Metric.eventually_nhds_iff.mp hC₀ with ⟨r, hr, hball⟩
  set C := |C₀| + 1
  have hC : 0 < C := by positivity
  set δ := min (min r (bgkCriticalWaveNumber τ / 2)) (√(τ / (2 * C)))
  have hδ : 0 < δ := lt_min (lt_min hr (half_pos (bgkCriticalWaveNumber_pos hτ))) (by positivity)
  refine ⟨C, δ, hC, hδ, le_trans (min_le_left _ _) (min_le_right _ _), fun k hk => ?_⟩
  have hdist : dist k 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hk.1]
    exact lt_of_lt_of_le hk.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hCk := hball hdist
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (show (0 : ℝ) ≤ k ^ 4 by positivity)] at hCk
  have hrem : |bgkShearMode τ k + τ * k ^ 2| ≤ C * k ^ 4 :=
    le_trans hCk (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀]) (by positivity))
  have hksq_le : k ^ 2 ≤ τ / (2 * C) := by
    have h1 : k ≤ √(τ / (2 * C)) := le_trans hk.2.le (min_le_right _ _)
    calc k ^ 2 ≤ (√(τ / (2 * C))) ^ 2 := by gcongr; exact hk.1.le
      _ = τ / (2 * C) := Real.sq_sqrt (by positivity)
  have hCk4 : C * k ^ 4 ≤ (τ / 2) * k ^ 2 := by
    calc C * k ^ 4 = (C * k ^ 2) * k ^ 2 := by ring
      _ ≤ (C * (τ / (2 * C))) * k ^ 2 := by gcongr
      _ = (τ / 2) * k ^ 2 := by field_simp [hC.ne']
  have hlam_abs : (τ / 2) * k ^ 2 ≤ |bgkShearMode τ k| := by
    have h1 := (abs_le.mp hrem).2
    have hneg : bgkShearMode τ k ≤ -(τ / 2) * k ^ 2 := by linarith
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
    rw [abs_of_neg (by nlinarith)]; linarith
  exact ⟨hrem, hlam_abs⟩

/-- Integrability of the even (cosine) part of `etaBGK` on `(0, k_crit)`. -/
theorem integrableOn_etaBGK_even {τ : ℝ} (L : ℝ) (hτ : 0 < τ) :
    IntegrableOn (fun k : ℝ =>
      (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k)
      (Ioo 0 (bgkCriticalWaveNumber τ)) := by
  set kc := bgkCriticalWaveNumber τ
  have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
  rcases exists_bgkShearMode_quad_bounds hτ with ⟨C, δ, hC, hδ, hδ_le, hquad⟩
  have hcont_re : Continuous (fun k : ℝ => (bgkFluxMultiplier τ k).re) :=
    Complex.continuous_re.comp (continuous_bgkFluxMultiplier hτ)
  rcases isCompact_Icc.exists_bound_of_continuousOn
      (hcont_re.continuousOn (s := Icc 0 kc)) with ⟨Ms, hMs⟩
  have hcont_cos : Continuous (fun k : ℝ => 1 - Real.cos (L * k)) := by fun_prop
  have hcont_tail : ContinuousOn
      (fun k : ℝ => (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k)
      (Icc δ kc) := by
    refine ContinuousOn.div (hcont_cos.continuousOn.mul hcont_re.continuousOn)
      (continuous_bgkShearMode hτ).continuousOn fun k hk => ?_
    exact (bgkShearMode_lt_zero hτ (lt_of_lt_of_le hδ hk.1).ne').ne
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_tail with ⟨M₂, hM₂⟩
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ => (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k)
      (volume.restrict (Ioo 0 kc)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact ContinuousOn.div (hcont_cos.continuousOn.mul hcont_re.continuousOn)
      (continuous_bgkShearMode hτ).continuousOn fun k hk =>
        (bgkShearMode_lt_zero hτ hk.1.ne').ne
  set M₁ := L ^ 2 * max Ms 0 / τ
  refine (integrableOn_const (C := max M₁ (max M₂ 0)) (by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
  rw [Real.norm_eq_abs]
  by_cases hlt : k < δ
  · have hlam_abs := (hquad k ⟨hk.1, hlt⟩).2
    have hcos : |1 - Real.cos (L * k)| ≤ L ^ 2 * k ^ 2 / 2 := by
      have h1 : 1 - Real.cos (L * k) = 2 * (Real.sin (L * k / 2)) ^ 2 := by
        have h2 := Real.cos_two_mul' (L * k / 2)
        rw [show 2 * (L * k / 2) = L * k by ring] at h2
        linarith [Real.sin_sq_add_cos_sq (L * k / 2)]
      rw [h1, abs_of_nonneg (by positivity)]
      have hsin : (Real.sin (L * k / 2)) ^ 2 ≤ (L * k / 2) ^ 2 := by
        have := Real.abs_sin_le_abs (x := L * k / 2)
        nlinarith [sq_abs (Real.sin (L * k / 2)), sq_abs (L * k / 2),
          abs_nonneg (Real.sin (L * k / 2))]
      linarith
    have hs_le : |(bgkFluxMultiplier τ k).re| ≤ max Ms 0 := by
      have hb := hMs k ⟨hk.1.le, hk.2.le⟩
      rw [Real.norm_eq_abs] at hb; exact le_trans hb (le_max_left _ _)
    rw [abs_div, abs_mul]
    have hden_pos : 0 < (τ / 2) * k ^ 2 := by have := sq_pos_of_pos hk.1; positivity
    have hq : |1 - Real.cos (L * k)| * |(bgkFluxMultiplier τ k).re| / |bgkShearMode τ k| ≤ M₁ := by
      calc |1 - Real.cos (L * k)| * |(bgkFluxMultiplier τ k).re| / |bgkShearMode τ k|
          ≤ ((L ^ 2 * k ^ 2 / 2) * max Ms 0) / ((τ / 2) * k ^ 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hcos hs_le (abs_nonneg _) (by positivity)) hden_pos hlam_abs
        _ = M₁ := by simp only [M₁]; field_simp [hτ.ne', hk.1.ne']
    exact le_trans hq (le_max_left _ _)
  · push Not at hlt
    have hb := hM₂ k ⟨hlt, hk.2.le⟩
    rw [Real.norm_eq_abs] at hb
    exact le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Integrability of the odd-part remainder `(Im ŝ(k)) / λ̂(k) - 1/(2k)` on `(0, k_crit)`. -/
theorem integrableOn_etaBGK_odd_rem {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun k : ℝ =>
      (bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)
      (Ioo 0 (bgkCriticalWaveNumber τ)) := by
  set kc := bgkCriticalWaveNumber τ
  have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
  rcases exists_bgkShearMode_quad_bounds hτ with ⟨C₁, δ₁, hC₁, hδ₁, hδ₁_le, hquad⟩
  rcases Asymptotics.isBigO_iff.mp (bgkFluxMultiplier_im_isBigO_add hτ) with ⟨C₂₀, hC₂₀⟩
  rcases Metric.eventually_nhds_iff.mp hC₂₀ with ⟨r₂, hr₂, hball₂⟩
  set C₂ := max C₂₀ 0
  set δ := min δ₁ r₂
  have hδ : 0 < δ := lt_min hδ₁ hr₂
  have hcont_im : Continuous (fun k : ℝ => (bgkFluxMultiplier τ k).im) :=
    Complex.continuous_im.comp (continuous_bgkFluxMultiplier hτ)
  have hcont_tail : ContinuousOn
      (fun k : ℝ => (bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹) (Icc δ kc) := by
    refine ContinuousOn.sub
      (hcont_im.continuousOn.div (continuous_bgkShearMode hτ).continuousOn fun k hk =>
        (bgkShearMode_lt_zero hτ (lt_of_lt_of_le hδ hk.1).ne').ne)
      ((continuousOn_const.mul continuousOn_id).inv₀ fun k hk =>
        mul_ne_zero (by norm_num) (lt_of_lt_of_le hδ hk.1).ne')
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_tail with ⟨M₂, hM₂⟩
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ => (bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)
      (volume.restrict (Ioo 0 kc)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact ContinuousOn.sub
      (hcont_im.continuousOn.div (continuous_bgkShearMode hτ).continuousOn fun k hk =>
        (bgkShearMode_lt_zero hτ hk.1.ne').ne)
      ((continuousOn_const.mul continuousOn_id).inv₀ fun k hk =>
        mul_ne_zero (by norm_num) hk.1.ne')
  set M₁ := (2 * C₂ + C₁) * kc / τ
  refine (integrableOn_const (C := max M₁ (max M₂ 0)) (by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
  rw [Real.norm_eq_abs]
  by_cases hlt : k < δ
  · have hk0 : 0 < k := hk.1
    rcases hquad k ⟨hk0, lt_of_lt_of_le hlt (min_le_left _ _)⟩ with ⟨hlam_rem, hlam_abs⟩
    have hdist : dist k 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk0]; exact lt_of_lt_of_le hlt (min_le_right _ _)
    have him_rem : |(bgkFluxMultiplier τ k).im + τ * k / 2| ≤ C₂ * k ^ 3 := by
      have h := hball₂ hdist
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ k ^ 3)] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hlam_ne : bgkShearMode τ k ≠ 0 := (bgkShearMode_lt_zero hτ hk0.ne').ne
    have hident : (bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹ =
        (2 * k * ((bgkFluxMultiplier τ k).im + τ * k / 2) - (bgkShearMode τ k + τ * k ^ 2)) /
          (2 * k * bgkShearMode τ k) := by
      field_simp [hlam_ne, hk0.ne']; ring
    rw [hident, abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk0)]
    have hnum : |2 * k * ((bgkFluxMultiplier τ k).im + τ * k / 2) -
        (bgkShearMode τ k + τ * k ^ 2)| ≤ (2 * C₂ + C₁) * k ^ 4 := by
      calc |2 * k * ((bgkFluxMultiplier τ k).im + τ * k / 2) - (bgkShearMode τ k + τ * k ^ 2)|
          ≤ |2 * k * ((bgkFluxMultiplier τ k).im + τ * k / 2)| +
            |bgkShearMode τ k + τ * k ^ 2| := abs_sub _ _
        _ = 2 * k * |(bgkFluxMultiplier τ k).im + τ * k / 2| + |bgkShearMode τ k + τ * k ^ 2| := by
            rw [abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk0)]
        _ ≤ 2 * k * (C₂ * k ^ 3) + C₁ * k ^ 4 :=
            add_le_add (mul_le_mul_of_nonneg_left him_rem (by positivity)) hlam_rem
        _ = (2 * C₂ + C₁) * k ^ 4 := by ring
    have hden_pos : 0 < (2 * k) * ((τ / 2) * k ^ 2) := by
      have := sq_pos_of_pos hk0; positivity
    have hden_le : (2 * k) * ((τ / 2) * k ^ 2) ≤ 2 * k * |bgkShearMode τ k| :=
      mul_le_mul_of_nonneg_left hlam_abs (by positivity)
    have hq : |2 * k * ((bgkFluxMultiplier τ k).im + τ * k / 2) -
        (bgkShearMode τ k + τ * k ^ 2)| / (2 * k * |bgkShearMode τ k|) ≤ M₁ := by
      calc _ ≤ ((2 * C₂ + C₁) * k ^ 4) / ((2 * k) * ((τ / 2) * k ^ 2)) :=
            div_le_div₀ (by positivity) hnum hden_pos hden_le
        _ = (2 * C₂ + C₁) * k / τ := by field_simp [hτ.ne', hk0.ne']
        _ ≤ M₁ := by simp only [M₁]; gcongr; exact hk.2.le
    exact le_trans hq (le_max_left _ _)
  · push Not at hlt
    have hb := hM₂ k ⟨hlt, hk.2.le⟩
    rw [Real.norm_eq_abs] at hb
    exact le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Boundary-condition integral coefficient `η(L)` for the BGK shear mode
(eq. (16), main.tex line 208), written in its explicitly convergent decomposed form. -/
noncomputable def etaBGK (τ α L : ℝ) : ℝ :=
  2 * α * (∫ k in Ioo (0 : ℝ) (bgkCriticalWaveNumber τ),
    (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
  (2 - α) * (π / 2) * Real.sign L -
  2 * (2 - α) * (∫ k in Ioo (0 : ℝ) (bgkCriticalWaveNumber τ),
    Real.sin (L * k) * ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))

theorem etaBGK_def (τ α L : ℝ) :
    etaBGK τ α L =
      2 * α * (∫ k in Ioo (0 : ℝ) (bgkCriticalWaveNumber τ),
        (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
      (2 - α) * (π / 2) * Real.sign L -
      2 * (2 - α) * (∫ k in Ioo (0 : ℝ) (bgkCriticalWaveNumber τ),
        Real.sin (L * k) * ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) := by rfl

/-- Exact improper-integral convergence establishing that `etaBGK τ α L` equals the
principal-value integral `∫_{-∞}^∞ etaBGKIntegrand = 2 ∫₀^∞ etaBGKIntegrand` of eq. (16). -/
theorem tendsto_etaBGK_truncation {τ α L : ℝ} (hτ : 0 < τ) :
    Tendsto (fun R : ℝ => 2 * ∫ k in (0 : ℝ)..R, etaBGKIntegrand τ α L k)
      atTop (𝓝 (etaBGK τ α L)) := by
  set kc := bgkCriticalWaveNumber τ
  have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
  have heven_int : IntegrableOn
      (fun k : ℝ => (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k)
      (Ioo 0 kc) := integrableOn_etaBGK_even L hτ
  have hodd_rem_int : IntegrableOn
      (fun k : ℝ => Real.sin (L * k) * ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))
      (Ioo 0 kc) := by
    have hrem := integrableOn_etaBGK_odd_rem hτ
    refine hrem.norm.mono'
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hrem.aestronglyMeasurable) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |Real.sin (L * k)| * |(bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹|
        ≤ 1 * |(bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |(bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹| := one_mul _
  have hsin_int : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable (fun k : ℝ => Real.sin (L * k) / k) volume 0 b := fun b _ => by
    have hmeas : AEStronglyMeasurable (fun k : ℝ => Real.sin (L * k) / k)
        (volume.restrict (uIoc 0 b)) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
        measurable_id).aestronglyMeasurable
    refine (intervalIntegrable_const (c := |L|)).mono_fun hmeas ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hk0)]
      calc |Real.sin (L * k)| ≤ |L * k| := Real.abs_sin_le_abs
        _ = |L| * |k| := abs_mul L k
  have hsub_int : IntervalIntegrable (etaBGKIntegrand τ α L) volume 0 kc := by
    have h1 : IntegrableOn (fun k : ℝ =>
        α * ((1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
        (2 - α) * (Real.sin (L * k) *
          ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) -
        ((2 - α) / 2) * (Real.sin (L * k) / k)) (Ioc 0 kc) := by
      have ha : IntegrableOn (fun k : ℝ =>
          α * ((1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k))
          (Ioc 0 kc) := (heven_int.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul α
      have hb : IntegrableOn (fun k : ℝ =>
          (2 - α) * (Real.sin (L * k) *
            ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))) (Ioc 0 kc) :=
        (hodd_rem_int.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul (2 - α)
      have hc : IntegrableOn (fun k : ℝ => ((2 - α) / 2) * (Real.sin (L * k) / k)) (Ioc 0 kc) :=
        (hsin_int kc hkc.le).1.const_mul ((2 - α) / 2)
      exact (ha.sub hb).sub hc
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hkc.le).mpr ?_
    refine h1.congr_fun (fun k _ => ?_) measurableSet_Ioc
    rw [etaBGKIntegrand_eq]; ring
  have hsub_val : 2 * ∫ k in (0 : ℝ)..kc, etaBGKIntegrand τ α L k =
      2 * α * (∫ k in Ioo (0 : ℝ) kc,
        (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
      2 * (2 - α) * (∫ k in Ioo (0 : ℝ) kc,
        Real.sin (L * k) * ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) -
      (2 - α) * (∫ k in (0 : ℝ)..kc, Real.sin (L * k) / k) := by
    have ha : IntegrableOn (fun k : ℝ =>
        α * ((1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k))
        (Ioc 0 kc) := (heven_int.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul α
    have hb : IntegrableOn (fun k : ℝ =>
        (2 - α) * (Real.sin (L * k) *
          ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))) (Ioc 0 kc) :=
      (hodd_rem_int.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul (2 - α)
    have hc : IntegrableOn (fun k : ℝ => ((2 - α) / 2) * (Real.sin (L * k) / k)) (Ioc 0 kc) :=
      (hsin_int kc hkc.le).1.const_mul ((2 - α) / 2)
    rw [intervalIntegral.integral_of_le hkc.le]
    have hcongr : ∫ k in Ioc (0 : ℝ) kc, etaBGKIntegrand τ α L k =
        ∫ k in Ioc (0 : ℝ) kc,
          (α * ((1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
            (2 - α) * (Real.sin (L * k) *
              ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))) -
          ((2 - α) / 2) * (Real.sin (L * k) / k) :=
      setIntegral_congr_fun measurableSet_Ioc fun k _ => by rw [etaBGKIntegrand_eq]; ring
    have hab : IntegrableOn (fun k : ℝ =>
        α * ((1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
        (2 - α) * (Real.sin (L * k) *
          ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))) (Ioc 0 kc) :=
      ha.sub hb
    rw [hcongr, integral_sub hab hc, integral_sub ha hb,
      integral_const_mul, integral_const_mul, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      ← intervalIntegral.integral_of_le hkc.le]
    ring
  have hev : ∀ᶠ R : ℝ in atTop,
      2 * ∫ k in (0 : ℝ)..R, etaBGKIntegrand τ α L k =
      2 * α * (∫ k in Ioo (0 : ℝ) kc,
        (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
      2 * (2 - α) * (∫ k in Ioo (0 : ℝ) kc,
        Real.sin (L * k) * ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) -
      (2 - α) * (∫ k in (0 : ℝ)..R, Real.sin (L * k) / k) := by
    filter_upwards [eventually_ge_atTop kc] with R hR
    have htail_int : IntervalIntegrable (etaBGKIntegrand τ α L) volume kc R := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr ?_
      have h1 : IntegrableOn (fun k : ℝ => -((2 - α) / 2) * (Real.sin (L * k) / k)) (Ioc kc R) :=
        ((hsin_int R (le_trans hkc.le hR)).1.mono_set
          (Ioc_subset_Ioc_left hkc.le)).const_mul _
      exact h1.congr_fun (fun k hk => (etaBGKIntegrand_of_ge hτ hk.1.le).symm) measurableSet_Ioc
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hsub_int htail_int
    have htail_val : ∫ k in kc..R, etaBGKIntegrand τ α L k =
        -((2 - α) / 2) * ∫ k in kc..R, Real.sin (L * k) / k := by
      rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun k hk => etaBGKIntegrand_of_ge hτ hk.1.le
    have hsin_split := intervalIntegral.integral_add_adjacent_intervals
      (hsin_int kc hkc.le)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        ((hsin_int R (le_trans hkc.le hR)).1.mono_set (Ioc_subset_Ioc_left hkc.le)))
    rw [← hsplit, mul_add, hsub_val, htail_val]
    linear_combination -(2 - α) * hsin_split
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have hsin_lim : Tendsto (fun R : ℝ => ∫ k in (0 : ℝ)..R, Real.sin (L * k) / k)
      atTop (𝓝 ((π / 2) * Real.sign L)) := by
    rcases lt_trichotomy L 0 with hL | rfl | hL
    · rw [Real.sign_of_neg hL, mul_neg_one]
      refine (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (neg_pos.mpr hL)).neg.congr
        fun R => ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun k _ => ?_
      rw [neg_mul, Real.sin_neg, neg_div, neg_neg]
    · simp [Real.sign_zero]
    · rw [Real.sign_of_pos hL, mul_one]
      exact TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hL
  have hlim := (tendsto_const_nhds (x :=
      2 * α * (∫ k in Ioo (0 : ℝ) kc,
        (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
      2 * (2 - α) * (∫ k in Ioo (0 : ℝ) kc,
        Real.sin (L * k) *
          ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)))).sub
    (hsin_lim.const_mul (2 - α))
  convert hlim using 2
  rw [etaBGK_def]; ring

/-- Exact even part `η(L) + η(-L)` of the BGK boundary-condition coefficient. -/
theorem etaBGK_add_neg (τ α L : ℝ) :
    etaBGK τ α L + etaBGK τ α (-L) =
      4 * α * ∫ k in Ioo (0 : ℝ) (bgkCriticalWaveNumber τ),
        (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k := by
  rw [etaBGK_def, etaBGK_def]
  have hcos : (fun k : ℝ =>
      (1 - Real.cos ((-L) * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) =
      fun k => (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k := by
    ext k; rw [neg_mul, Real.cos_neg]
  have hsin : (fun k : ℝ => Real.sin ((-L) * k) *
        ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) =
      fun k => -(Real.sin (L * k) *
        ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) := by
    ext k; rw [neg_mul, Real.sin_neg]; ring
  rw [hcos, hsin, integral_neg, Real.sign_neg]
  ring

/-- Exact odd part `η(L) - η(-L)` of the BGK boundary-condition coefficient. -/
theorem etaBGK_sub_neg (τ α L : ℝ) :
    etaBGK τ α L - etaBGK τ α (-L) =
      -(2 - α) * π * Real.sign L -
      4 * (2 - α) * ∫ k in Ioo (0 : ℝ) (bgkCriticalWaveNumber τ),
        Real.sin (L * k) * ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹) := by
  rw [etaBGK_def, etaBGK_def]
  have hcos : (fun k : ℝ =>
      (1 - Real.cos ((-L) * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) =
      fun k => (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k := by
    ext k; rw [neg_mul, Real.cos_neg]
  have hsin : (fun k : ℝ => Real.sin ((-L) * k) *
        ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) =
      fun k => -(Real.sin (L * k) *
        ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) := by
    ext k; rw [neg_mul, Real.sin_neg]; ring
  rw [hcos, hsin, integral_neg, Real.sign_neg]
  ring

/-- Strict negativity `η(L) + η(-L) < 0` for all `τ > 0`, `α > 0`, and `L ≠ 0`, guaranteeing
non-degeneracy of the 2×2 boundary-value linear system eq. (15). -/
theorem etaBGK_add_neg_lt_zero {τ α L : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hL : L ≠ 0) :
    etaBGK τ α L + etaBGK τ α (-L) < 0 := by
  rw [etaBGK_add_neg]
  set kc := bgkCriticalWaveNumber τ
  have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
  set g : ℝ → ℝ := fun k =>
    (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / (-bgkShearMode τ k)
  have hg_int : IntegrableOn g (Ioo 0 kc) := by
    have h := (integrableOn_etaBGK_even L hτ).neg
    refine h.congr_fun (fun k _ => by simp only [Pi.neg_apply, g]; rw [div_neg]) measurableSet_Ioo
  have hg_eq : ∫ k in Ioo (0 : ℝ) kc,
      (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k =
      -(∫ k in Ioo (0 : ℝ) kc, g k) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun k _ => by
      simp only [g]; rw [div_neg, neg_neg]
  rw [hg_eq]
  suffices hpos : 0 < ∫ k in Ioo (0 : ℝ) kc, g k by nlinarith
  have hg_nonneg : ∀ k ∈ Ioo (0 : ℝ) kc, 0 ≤ g k := fun k hk => by
    have h1 : 0 ≤ 1 - Real.cos (L * k) := sub_nonneg.mpr (Real.cos_le_one _)
    have h2 : 0 ≤ (bgkFluxMultiplier τ k).re := bgkFluxMultiplier_re_nonneg hτ k
    have h3 : 0 < -bgkShearMode τ k := neg_pos.mpr (bgkShearMode_lt_zero hτ hk.1.ne')
    exact div_nonneg (mul_nonneg h1 h2) h3.le
  -- Pick a subinterval `[a, b] ⊂ (0, kc)` where `|L * k| ∈ (0, π)` so `1 - cos(L*k) > 0`.
  set b : ℝ := min (kc / 2) (π / (2 * |L|))
  have hb_pos : 0 < b := lt_min (half_pos hkc) (by have := abs_pos.mpr hL; positivity)
  set a : ℝ := b / 2
  have ha_pos : 0 < a := half_pos hb_pos
  have hab : a < b := half_lt_self hb_pos
  have hsub : Icc a b ⊆ Ioo 0 kc := fun k hk =>
    ⟨lt_of_lt_of_le ha_pos hk.1,
      lt_of_le_of_lt hk.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hkc))⟩
  have hcont_cos : Continuous (fun k : ℝ => 1 - Real.cos (L * k)) := by fun_prop
  have hcont_g : ContinuousOn g (Icc a b) := by
    refine ContinuousOn.div (hcont_cos.continuousOn.mul
      (Complex.continuous_re.comp (continuous_bgkFluxMultiplier hτ)).continuousOn)
      (continuous_bgkShearMode hτ).neg.continuousOn fun k hk =>
        neg_ne_zero.mpr (bgkShearMode_lt_zero hτ (lt_of_lt_of_le ha_pos hk.1).ne').ne
  have hg_pos_on : ∀ k ∈ Icc a b, 0 < g k := fun k hk => by
    have hk_mem := hsub hk
    have hk_lt : |k| < kc := by rw [abs_of_pos hk_mem.1]; exact hk_mem.2
    have hLk_pos : 0 < |L| * k := mul_pos (abs_pos.mpr hL) hk_mem.1
    have hLk_le : |L| * k ≤ π / 2 := by
      have hk_b : k ≤ π / (2 * |L|) := le_trans hk.2 (min_le_right _ _)
      have hL_pos : 0 < |L| := abs_pos.mpr hL
      calc |L| * k ≤ |L| * (π / (2 * |L|)) := mul_le_mul_of_nonneg_left hk_b hL_pos.le
        _ = π / 2 := by field_simp [hL_pos.ne']
    have hcos_lt : Real.cos (L * k) < 1 := by
      have hcos_eq : Real.cos (L * k) = Real.cos (|L| * k) := by
        rcases lt_or_gt_of_ne hL with hneg | hpos
        · rw [abs_of_neg hneg, neg_mul, Real.cos_neg]
        · rw [abs_of_pos hpos]
      rw [hcos_eq]
      have := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 π from ⟨le_refl _, Real.pi_pos.le⟩)
        (show |L| * k ∈ Icc 0 π from ⟨hLk_pos.le, by linarith [Real.pi_pos]⟩) hLk_pos
      simpa using this
    exact div_pos (mul_pos (sub_pos.mpr hcos_lt) (bgkFluxMultiplier_re_pos hτ hk_lt))
      (neg_pos.mpr (bgkShearMode_lt_zero hτ hk_mem.1.ne'))
  rcases isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcont_g with ⟨k₀, hk₀, hmin⟩
  have hmin_pos : 0 < g k₀ := hg_pos_on k₀ hk₀
  have hmono := setIntegral_mono_set hg_int
    (ae_restrict_of_forall_mem measurableSet_Ioo hg_nonneg) (Eventually.of_forall hsub)
  have hIcc : g k₀ * (b - a) ≤ ∫ k in Icc a b, g k := by
    have hle := setIntegral_mono_on (integrableOn_const (by simp)) (hg_int.mono_set hsub)
      measurableSet_Icc (fun k hk => hmin hk)
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul, mul_comm] at hle
    exact hle
  exact lt_of_lt_of_le (mul_pos hmin_pos (sub_pos.mpr hab)) (le_trans hIcc hmono)

theorem etaBGK_add_neg_ne_zero {τ α L : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hL : L ≠ 0) :
    etaBGK τ α (-L) + etaBGK τ α L ≠ 0 := by
  rw [add_comm]
  exact (etaBGK_add_neg_lt_zero hτ hα hL).ne

end Papers.arxiv_2411_05428
