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

public import Papers.arxiv_2411_05428.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Stress Fourier Multiplier, Constant Stress Inversion, and Half-Space Flux Balance

This module formalizes the stress Fourier inversion and direct half-space flux balance of
Kogelbauer and Karlin, *Exact Non-Local Hydrodynamics Predict Rarefaction Effects*
(`arXiv:2411.05428v1`, eqs. (5), (9)–(10), and (15)–(16)):

- `stressMultiplier` (eq. (9)), its small-wavenumber `O(k)` regularity (`stressMultiplier_isBigO`),
  and exact steady-state evaluation `stressMultiplier_steadyState`.
- Exact Fourier inversion `tendsto_stress_integral_eq_const` proving `σ(x) = σ̄` on `(0, L)`
  (eq. (10)) and `0` outside `[0, L]` (`tendsto_stress_integral_eq_zero_of_lt`,
  `tendsto_stress_integral_eq_zero_of_gt`).
- Direct half-space flux balance of eq. (5) (`kineticBC_halfSpaceFlux_equations`) and comparison
  against eq. (15) (`boundaryMatrix_ne_directFluxMatrix`).
-/

public section

namespace Papers.arxiv_2411_05428

open scoped Real Complex Matrix
open MeasureTheory Set Filter Topology Asymptotics

/-! ### Stress Fourier Multiplier and Constant Stress on `(0, L)` -/

/-- Stress Fourier multiplier `σ̂(k) = -(λ̂(k) / (i k)) û(k)` (eq. (9), main.tex line 154). -/
noncomputable def stressMultiplier (lam : ℝ → ℝ) (u_hat : ℝ → ℂ) (k : ℝ) : ℂ :=
  -((lam k : ℂ) / (Complex.I * (k : ℂ))) * u_hat k

theorem stressMultiplier_def (lam : ℝ → ℝ) (u_hat : ℝ → ℂ) (k : ℝ) :
    stressMultiplier lam u_hat k = -((lam k : ℂ) / (Complex.I * (k : ℂ))) * u_hat k := by rfl

/-- Small-wavenumber regularity of the stress multiplier (main.tex line 156): if
`λ̂(k) = O(k²)` and `û(k) = O(1)` near `k = 0`, then `σ̂(k) = O(k)`. -/
theorem stressMultiplier_isBigO {lam : ℝ → ℝ} {u_hat : ℝ → ℂ}
    (hlam : lam =O[𝓝 0] (fun k : ℝ => k ^ 2))
    (hu : u_hat =O[𝓝 0] (fun _ : ℝ => (1 : ℂ))) :
    stressMultiplier lam u_hat =O[𝓝 0] (fun k : ℝ => (k : ℂ)) := by
  rcases Asymptotics.isBigO_iff.mp hlam with ⟨C₁, hC₁⟩
  rcases Asymptotics.isBigO_iff.mp hu with ⟨C₂, hC₂⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C₁ 0 * max C₂ 0, ?_⟩
  filter_upwards [hC₁, hC₂] with k hk1 hk2
  rw [stressMultiplier_def, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg k)] at hk1
  rw [norm_one, mul_one] at hk2
  have h1 : |lam k| ≤ max C₁ 0 * k ^ 2 := le_trans hk1
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg k))
  have h2 : ‖u_hat k‖ ≤ max C₂ 0 := le_trans hk2 (le_max_left _ _)
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hdiv : |lam k| / |k| ≤ max C₁ 0 * |k| := by
      rw [div_le_iff₀ (abs_pos.mpr hk0)]
      calc |lam k| ≤ max C₁ 0 * k ^ 2 := h1
        _ = max C₁ 0 * |k| * |k| := by rw [← sq_abs k]; ring
    calc |lam k| / |k| * ‖u_hat k‖
        ≤ (max C₁ 0 * |k|) * max C₂ 0 :=
          mul_le_mul hdiv h2 (norm_nonneg _) (by positivity)
      _ = max C₁ 0 * max C₂ 0 * |k| := by ring

/-- Exact Fourier-space stress of the steady-state velocity field (main.tex line 156):
`σ̂(k) = σ̄ (1 - e^{-i L k}) / (i k)` for `k ≠ 0` and `λ̂(k) ≠ 0`. -/
theorem stressMultiplier_steadyState {lam : ℝ → ℝ} {L σ_bar k : ℝ}
    (hlam : lam k ≠ 0) :
    stressMultiplier lam
      (fun k => (σ_bar : ℂ) * (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ))
      k =
      (σ_bar : ℂ) *
        ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) := by
  rw [stressMultiplier_def]
  have hlamC : (lam k : ℂ) ≠ 0 := by exact_mod_cast hlam
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
    field_simp [hlamC, Complex.I_ne_zero, hkC]
    ring

private theorem norm_cexp_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  rw [Complex.norm_def]
  have hns : Complex.normSq (Complex.exp ((t : ℂ) * Complex.I) - 1) ≤ t ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      have h3 := Real.sin_sq_add_cos_sq (t / 2)
      nlinarith
    rw [htrig]
    have hsin : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      have := Real.abs_sin_le_abs (x := t / 2)
      nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2))]
    linarith
  calc √(Complex.normSq (Complex.exp ((t : ℂ) * Complex.I) - 1))
      ≤ √(t ^ 2) := Real.sqrt_le_sqrt hns
    _ = |t| := Real.sqrt_sq_eq_abs t

private theorem stress_integrand_symm (L x k : ℝ) :
    ((1 - Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ))) / (Complex.I * ((-k : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) +
      ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      2 * (((Real.sin (x * k) / k + Real.sin ((L - x) * k) / k : ℝ)) : ℂ) := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hsin : ∀ θ : ℝ,
        Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
        2 * Complex.I * (Real.sin θ : ℂ) := fun θ => by
      rw [Complex.ofReal_sin, Complex.sin,
        show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))
          = -(Complex.I ^ 2) *
              (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
            rw [hI2]; ring
        _ = 2 * Complex.I *
              ((Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.I / 2) := by ring
    have h1 : Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        Complex.exp (-((((L - x) * k : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) =
        Complex.exp ((((L - x) * k : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        Complex.exp (((x * k : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    have h4 : Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) =
        Complex.exp (-(((x * k : ℝ) : ℂ) * Complex.I)) := by congr 1; push_cast; ring
    have hnum : -((1 - Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ))) +
        (1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        (Complex.exp (((x * k : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((x * k : ℝ) : ℂ) * Complex.I))) +
        (Complex.exp ((((L - x) * k : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((((L - x) * k : ℝ) : ℂ) * Complex.I))) := by
      rw [sub_mul, sub_mul, one_mul, one_mul, h1, h2, h3, h4]; ring
    have hrewrite :
        ((1 - Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ))) / (Complex.I * ((-k : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) +
        ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        (-((1 - Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ))) +
          (1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) /
          (Complex.I * (k : ℂ)) := by
      push_cast; field_simp [Complex.I_ne_zero, hkC]
    rw [hrewrite, hnum, hsin (x * k), hsin ((L - x) * k)]
    push_cast; field_simp [Complex.I_ne_zero, hkC]

private theorem stress_integral_eq_sines (L σ_bar x R : ℝ) (hR : 0 ≤ R) :
    (2 * π : ℂ)⁻¹ * ∫ k in (-R)..R,
        (σ_bar : ℂ) *
          ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      ((σ_bar / π : ℝ) : ℂ) *
        (((∫ k in (0 : ℝ)..R, Real.sin (x * k) / k) +
          (∫ k in (0 : ℝ)..R, Real.sin ((L - x) * k) / k) : ℝ) : ℂ) := by
  set F : ℝ → ℂ := fun k =>
    ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have hpull : ∫ k in (-R)..R,
      (σ_bar : ℂ) *
        ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      (σ_bar : ℂ) * ∫ k in (-R)..R, F k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k _ => by simp only [F]; ring
  have hF_bound : ∀ k : ℝ, ‖F k‖ ≤ |L| := fun k => by
    simp only [F, norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real]
    rw [show Complex.I * (k : ℂ) * (x : ℂ) = (((k * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
    by_cases hk : k = 0
    · simp [hk]
    · rw [div_le_iff₀ (abs_pos.mpr hk)]
      have hnum : ‖1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))‖ ≤ |L * k| := by
        rw [show -Complex.I * (L : ℂ) * (k : ℂ) = (((-(L * k) : ℝ) : ℂ) * Complex.I)
          by push_cast; ring, norm_sub_rev]
        simpa [abs_neg] using norm_cexp_mul_I_sub_one_le (-(L * k))
      simpa [abs_mul] using hnum
  have hF_meas : Measurable F :=
    (((by fun_prop : Continuous fun k : ℝ =>
        1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))).measurable.div
      (by fun_prop : Continuous fun k : ℝ => Complex.I * (k : ℂ)).measurable).mul
      (by fun_prop : Continuous fun k : ℝ =>
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).measurable)
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    (intervalIntegrable_const (c := |L|)).mono_fun hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_abs]; exact hF_bound k)
  have hF_neg_int : IntervalIntegrable (fun k => F (-k)) volume 0 R :=
    (intervalIntegrable_const (c := |L|)).mono_fun
      (hF_meas.comp measurable_neg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_abs]; exact hF_bound (-k))
  have hsplit : ∫ k in (-R)..R, F k = (∫ k in (-R)..0, F k) + (∫ k in (0 : ℝ)..R, F k) :=
    (intervalIntegral.integral_add_adjacent_intervals (hF_int (-R) 0) (hF_int 0 R)).symm
  have hneg : ∫ k in (-R)..0, F k = ∫ k in (0 : ℝ)..R, F (-k) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := F)
    simp only [neg_zero] at h; exact h.symm
  have hsin_int : ∀ a : ℝ, IntervalIntegrable (fun k : ℝ => Real.sin (a * k) / k) volume 0 R :=
    fun a => by
      have hmeas : AEStronglyMeasurable (fun k : ℝ => Real.sin (a * k) / k)
          (volume.restrict (uIoc 0 R)) :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
          measurable_id).aestronglyMeasurable
      refine (intervalIntegrable_const (c := |a|)).mono_fun hmeas ?_
      filter_upwards with k
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      by_cases hk : k = 0
      · simp [hk]
      · rw [abs_div, div_le_iff₀ (abs_pos.mpr hk)]
        calc |Real.sin (a * k)| ≤ |a * k| := Real.abs_sin_le_abs
          _ = |a| * |k| := abs_mul a k
  have hsum : ∫ k in (-R)..R, F k =
      2 * (((∫ k in (0 : ℝ)..R, Real.sin (x * k) / k) +
        (∫ k in (0 : ℝ)..R, Real.sin ((L - x) * k) / k) : ℝ) : ℂ) := by
    rw [hsplit, hneg, ← intervalIntegral.integral_add hF_neg_int (hF_int 0 R)]
    have hcongr : ∫ k in (0 : ℝ)..R, (F (-k) + F k) =
        ∫ k in (0 : ℝ)..R,
          (2 : ℂ) * (((Real.sin (x * k) / k + Real.sin ((L - x) * k) / k : ℝ)) : ℂ) :=
      intervalIntegral.integral_congr fun k _ => stress_integrand_symm L x k
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR]
    congr 1
    have hint_sum : IntegrableOn (fun k => Real.sin (x * k) / k + Real.sin ((L - x) * k) / k)
        (Ioc 0 R) := ((hsin_int x).add (hsin_int (L - x))).1
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_sum
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_add (hsin_int x) (hsin_int (L - x))]
  rw [hpull, hsum]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast; field_simp [hpi]

private theorem tendsto_integral_sin_mul_div_of_neg {a : ℝ} (ha : a < 0) :
    Tendsto (fun R : ℝ => ∫ k in (0 : ℝ)..R, Real.sin (a * k) / k) atTop (𝓝 (-(π / 2))) := by
  refine (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (neg_pos.mpr ha)).neg.congr fun R => ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun k _ => ?_
  rw [neg_mul, Real.sin_neg, neg_div, neg_neg]

private theorem tendsto_stress_integral_of_sines {L x s : ℝ} (σ_bar : ℝ)
    (hsum : Tendsto (fun R : ℝ =>
      (∫ k in (0 : ℝ)..R, Real.sin (x * k) / k) +
      (∫ k in (0 : ℝ)..R, Real.sin ((L - x) * k) / k)) atTop (𝓝 s)) :
    Tendsto (fun R : ℝ =>
      (2 * π : ℂ)⁻¹ * ∫ k in (-R)..R,
        (σ_bar : ℂ) *
          ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      atTop (𝓝 (((σ_bar / π : ℝ) : ℂ) * (s : ℂ))) := by
  have hev : ∀ᶠ R : ℝ in atTop,
      (2 * π : ℂ)⁻¹ * ∫ k in (-R)..R,
        (σ_bar : ℂ) *
          ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      ((σ_bar / π : ℝ) : ℂ) *
        (((∫ k in (0 : ℝ)..R, Real.sin (x * k) / k) +
          (∫ k in (0 : ℝ)..R, Real.sin ((L - x) * k) / k) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact stress_integral_eq_sines L σ_bar x R hR
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  exact (tendsto_const_nhds (x := ((σ_bar / π : ℝ) : ℂ))).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hsum)

/-- Exact Fourier inversion of the steady-state stress (eq. (10), main.tex line 158):
for `0 < x < L`, the symmetric Fourier integral converges to the constant stress `σ̄`. -/
theorem tendsto_stress_integral_eq_const {L x : ℝ} (σ_bar : ℝ) (hx0 : 0 < x) (hxL : x < L) :
    Tendsto (fun R : ℝ =>
      (2 * π : ℂ)⁻¹ * ∫ k in (-R)..R,
        (σ_bar : ℂ) *
          ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      atTop (𝓝 (σ_bar : ℂ)) := by
  have hsum : Tendsto (fun R : ℝ =>
      (∫ k in (0 : ℝ)..R, Real.sin (x * k) / k) +
      (∫ k in (0 : ℝ)..R, Real.sin ((L - x) * k) / k)) atTop (𝓝 π) := by
    convert (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hx0).add
      (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (sub_pos.mpr hxL)) using 2; ring
  have hlim := tendsto_stress_integral_of_sines σ_bar hsum
  have htarget : ((σ_bar / π : ℝ) : ℂ) * (π : ℂ) = (σ_bar : ℂ) := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  rwa [htarget] at hlim

/-- Outside the channel (`x < 0`), the steady-state stress Fourier integral converges to `0`. -/
theorem tendsto_stress_integral_eq_zero_of_lt {L x : ℝ} (σ_bar : ℝ) (hL : 0 < L) (hx : x < 0) :
    Tendsto (fun R : ℝ =>
      (2 * π : ℂ)⁻¹ * ∫ k in (-R)..R,
        (σ_bar : ℂ) *
          ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun R : ℝ =>
      (∫ k in (0 : ℝ)..R, Real.sin (x * k) / k) +
      (∫ k in (0 : ℝ)..R, Real.sin ((L - x) * k) / k)) atTop (𝓝 0) := by
    convert (tendsto_integral_sin_mul_div_of_neg hx).add
      (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (show 0 < L - x by linarith)) using 2
    ring
  simpa using tendsto_stress_integral_of_sines σ_bar hsum

/-- Outside the channel (`L < x`), the steady-state stress Fourier integral converges to `0`. -/
theorem tendsto_stress_integral_eq_zero_of_gt {L x : ℝ} (σ_bar : ℝ) (hL : 0 < L) (hx : L < x) :
    Tendsto (fun R : ℝ =>
      (2 * π : ℂ)⁻¹ * ∫ k in (-R)..R,
        (σ_bar : ℂ) *
          ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (Complex.I * (k : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun R : ℝ =>
      (∫ k in (0 : ℝ)..R, Real.sin (x * k) / k) +
      (∫ k in (0 : ℝ)..R, Real.sin ((L - x) * k) / k)) atTop (𝓝 0) := by
    convert (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (lt_trans hL hx)).add
      (tendsto_integral_sin_mul_div_of_neg (sub_neg.mpr hx)) using 2
    ring
  simpa using tendsto_stress_integral_of_sines σ_bar hsum

/-! ### Direct Half-Space Flux Balance vs. Eq. (15) -/

private theorem cexp_neg_I_mul_conj (L k : ℝ) :
    star (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) =
      Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Direct half-space flux balance of the kinetic boundary conditions eq. (5) (main.tex
lines 117–122) on the slow manifold with conjugate-symmetric flux multiplier `s(-k) = s(k)*`
and even real `λ̂(k)`. Evaluating the truncated half-space fluxes
`J⁺(0) - (1 - α) J⁻(0)` and `J⁻(L) - (1 - α) J⁺(L)` over any symmetric principal-value cutoff
`[-R, -ε] ∪ [ε, R]` (`0 < ε ≤ R`, excising the `O(1/k)` principal-value singularity at `k = 0`)
produces the `2 × 2` linear system with first column `(α s₀, α s₀)` and second column
`(-(2π)⁻¹ η_{ε,R}(L), (2π)⁻¹ η_{ε,R}(L))`, where `η_{ε,R}(L) ∈ ℝ` is the real truncated integral
matching eq. (16) (with the same `η_{ε,R}(L)` in both rows rather than `η(L)` and `-η(-L)`). -/
theorem kineticBC_halfSpaceFlux_equations
    {lam : ℝ → ℝ} {s : ℝ → ℂ} {α s₀ L u_bar σ_bar ε R : ℝ}
    (hεR : ε ≤ R)
    (hlam_even : ∀ k : ℝ, lam (-k) = lam k)
    (hs_neg : ∀ k : ℝ, s (-k) = star (s k))
    (hJ0p : IntervalIntegrable (fun k : ℝ =>
      ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * s k) volume ε R)
    (hJ0m : IntervalIntegrable (fun k : ℝ =>
      ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * star (s k))
      volume ε R) :
    let Jp0 : ℂ := (u_bar * s₀ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * s k) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * s k))
    let Jm0 : ℂ := (u_bar * s₀ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * star (s k)) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * star (s k)))
    let JpL : ℂ := (u_bar * s₀ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * s k) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * s k))
    let JmL : ℂ := (u_bar * s₀ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * star (s k)) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * star (s k)))
    let ηER : ℝ := 2 * ∫ k in ε..R,
      (((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (lam k : ℂ)) *
        (s k - ((1 - α : ℝ) : ℂ) * star (s k))).re
    (!![((α * s₀ : ℝ) : ℂ), -((ηER / (2 * π) : ℝ) : ℂ);
        ((α * s₀ : ℝ) : ℂ), ((ηER / (2 * π) : ℝ) : ℂ)]).mulVec ![(u_bar : ℂ), (σ_bar : ℂ)] =
      ![Jp0 - ((1 - α : ℝ) : ℂ) * Jm0, JmL - ((1 - α : ℝ) : ℂ) * JpL] := by
  intro Jp0 Jm0 JpL JmL ηER
  set g0p : ℝ → ℂ := fun k =>
    ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * s k
  set g0m : ℝ → ℂ := fun k =>
    ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * star (s k)
  set gLp : ℝ → ℂ := fun k =>
    ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * s k
  set gLm : ℝ → ℂ := fun k =>
    ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * star (s k)
  set H : ℝ → ℂ := fun k =>
    ((1 - Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) / (lam k : ℂ)) *
      (s k - ((1 - α : ℝ) : ℂ) * star (s k))
  have hg0p_neg : ∀ k : ℝ, g0p (-k) = star (g0p k) := fun k => by
    simp only [g0p, hlam_even, hs_neg, ← cexp_neg_I_mul_conj]
    change ((starRingEnd ℂ (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) - 1) / (lam k : ℂ)) *
        starRingEnd ℂ (s k) =
      starRingEnd ℂ (((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * s k)
    simp [map_mul, map_div₀, map_sub, Complex.conj_ofReal]
  have hg0m_neg : ∀ k : ℝ, g0m (-k) = star (g0m k) := fun k => by
    simp only [g0m, hlam_even, hs_neg, star_star, ← cexp_neg_I_mul_conj]
    change ((starRingEnd ℂ (Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ))) - 1) / (lam k : ℂ)) *
        s k =
      starRingEnd ℂ
        (((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * starRingEnd ℂ (s k))
    simp [map_mul, map_div₀, map_sub, Complex.conj_ofReal]
  have hexp_prod : ∀ k : ℝ,
      Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) = 1 := fun k => by
    rw [← Complex.exp_add, show -Complex.I * (L : ℂ) * (k : ℂ) +
      Complex.I * (k : ℂ) * (L : ℂ) = 0 by ring, Complex.exp_zero]
  have hexp_flip : ∀ k : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) =
        Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) := fun k => by
    congr 1; push_cast; ring
  have hgLm_neg : ∀ k : ℝ, gLm (-k) = -g0p k := fun k => by
    simp only [gLm, g0p, hlam_even, hs_neg, star_star]
    have h1 := hexp_prod (-k)
    have h2 : Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) =
        Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) := by congr 1; push_cast; ring
    have hnum : (Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) =
        -(Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) := by
      rw [sub_mul, one_mul, h1, h2]; ring
    calc ((Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) / (lam k : ℂ)) *
          Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) * s k
        = ((Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
            Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) / (lam k : ℂ)) * s k := by ring
      _ = -(((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * s k) := by
          rw [hnum]; ring
  have hgLp_neg : ∀ k : ℝ, gLp (-k) = -g0m k := fun k => by
    simp only [gLp, g0m, hlam_even, hs_neg]
    have h1 := hexp_prod (-k)
    have h2 : Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) =
        Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) := by congr 1; push_cast; ring
    have hnum : (Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) =
        -(Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) := by
      rw [sub_mul, one_mul, h1, h2]; ring
    calc ((Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) / (lam k : ℂ)) *
          Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) * star (s k)
        = ((Complex.exp (-Complex.I * (L : ℂ) * ((-k : ℝ) : ℂ)) - 1) *
            Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (L : ℂ)) / (lam k : ℂ)) * star (s k) := by
          ring
      _ = -(((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (lam k : ℂ)) * star (s k)) := by
          rw [hnum]; ring
  have hgLm_pos : ∀ k : ℝ, gLm k = -star (g0p k) := fun k => by
    simpa [hg0p_neg, neg_neg] using hgLm_neg (-k)
  have hgLp_pos : ∀ k : ℝ, gLp k = -star (g0m k) := fun k => by
    simpa [hg0m_neg, neg_neg] using hgLp_neg (-k)
  have hneg_int : ∀ f : ℝ → ℂ, (∫ k in (-R)..(-ε), f k) = ∫ k in ε..R, f (-k) := fun f => by
    have h := intervalIntegral.integral_comp_neg (a := ε) (b := R) (f := f)
    exact h.symm
  have hH_int : IntervalIntegrable H volume ε R := by
    have hH_eq : H = fun k => -(g0p k - ((1 - α : ℝ) : ℂ) * g0m k) := by
      ext k; simp only [H, g0p, g0m]; ring
    rw [hH_eq]
    exact (hJ0p.sub (hJ0m.const_mul ((1 - α : ℝ) : ℂ))).neg
  have hH_real : (∫ k in ε..R, (star (H k) + H k)) = (ηER : ℂ) := by
    have hcongr : ∫ k in ε..R, (star (H k) + H k) =
        ∫ k in ε..R, (2 : ℂ) * ((H k).re : ℂ) := by
      refine intervalIntegral.integral_congr fun k _ => ?_
      change starRingEnd ℂ (H k) + H k = (2 : ℂ) * ((H k).re : ℂ)
      rw [add_comm, Complex.add_conj]
      push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hεR]
    have hre_int : IntegrableOn (fun k : ℝ => (H k).re) (Ioc ε R) :=
      Complex.reCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mp hH_int)
    have hcomm := Complex.ofRealCLM.integral_comp_comm hre_int
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, ← intervalIntegral.integral_of_le hεR]
    simp only [ηER, H]
    push_cast; rfl
  have hstar_g0p : IntervalIntegrable (fun k : ℝ => star (g0p k)) volume ε R :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hJ0p.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hJ0p.2⟩
  have hstar_g0m : IntervalIntegrable (fun k : ℝ => star (g0m k)) volume ε R :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hJ0m.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hJ0m.2⟩
  have hcomb0 : ((∫ k in (-R)..(-ε), g0p k) + (∫ k in ε..R, g0p k)) -
      ((1 - α : ℝ) : ℂ) * ((∫ k in (-R)..(-ε), g0m k) + (∫ k in ε..R, g0m k)) = -(ηER : ℂ) := by
    rw [hneg_int g0p, hneg_int g0m,
      intervalIntegral.integral_congr (fun k _ => hg0p_neg k),
      intervalIntegral.integral_congr (fun k _ => hg0m_neg k),
      ← intervalIntegral.integral_add hstar_g0p hJ0p,
      ← intervalIntegral.integral_add hstar_g0m hJ0m,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hstar_g0p.add hJ0p) ((hstar_g0m.add hJ0m).const_mul _),
      ← hH_real, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun k _ => ?_
    have hstarH : star (H k) = -(star (g0p k) - ((1 - α : ℝ) : ℂ) * star (g0m k)) := by
      have hH_eq : H k = -(g0p k - ((1 - α : ℝ) : ℂ) * g0m k) := by
        simp only [H, g0p, g0m]; ring
      rw [hH_eq]
      change starRingEnd ℂ (-(g0p k - ((1 - α : ℝ) : ℂ) * g0m k)) =
        -(starRingEnd ℂ (g0p k) - ((1 - α : ℝ) : ℂ) * starRingEnd ℂ (g0m k))
      simp [map_sub, map_mul, Complex.conj_ofReal]
    have hH_eq : H k = -(g0p k - ((1 - α : ℝ) : ℂ) * g0m k) := by
      simp only [H, g0p, g0m]; ring
    rw [hstarH, hH_eq]; ring
  have hcombL : ((∫ k in (-R)..(-ε), gLm k) + (∫ k in ε..R, gLm k)) -
      ((1 - α : ℝ) : ℂ) * ((∫ k in (-R)..(-ε), gLp k) + (∫ k in ε..R, gLp k)) = (ηER : ℂ) := by
    rw [hneg_int gLm, hneg_int gLp,
      intervalIntegral.integral_congr (fun k _ => hgLm_neg k),
      intervalIntegral.integral_congr (fun k _ => hgLm_pos k),
      intervalIntegral.integral_congr (fun k _ => hgLp_neg k),
      intervalIntegral.integral_congr (fun k _ => hgLp_pos k),
      intervalIntegral.integral_neg, intervalIntegral.integral_neg,
      intervalIntegral.integral_neg, intervalIntegral.integral_neg]
    have hneg_comb : (-(∫ k in ε..R, g0p k) + -(∫ k in ε..R, star (g0p k))) -
        ((1 - α : ℝ) : ℂ) * (-(∫ k in ε..R, g0m k) + -(∫ k in ε..R, star (g0m k))) =
        -(((∫ k in ε..R, star (g0p k)) + (∫ k in ε..R, g0p k)) -
          ((1 - α : ℝ) : ℂ) * ((∫ k in ε..R, star (g0m k)) + (∫ k in ε..R, g0m k))) := by ring
    rw [hneg_comb]
    have h0' : ((∫ k in ε..R, star (g0p k)) + (∫ k in ε..R, g0p k)) -
        ((1 - α : ℝ) : ℂ) * ((∫ k in ε..R, star (g0m k)) + (∫ k in ε..R, g0m k)) = -(ηER : ℂ) := by
      rw [← hcomb0, hneg_int g0p, hneg_int g0m,
        intervalIntegral.integral_congr (fun k _ => hg0p_neg k),
        intervalIntegral.integral_congr (fun k _ => hg0m_neg k)]
    rw [h0', neg_neg]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    change ((α * s₀ : ℝ) : ℂ) * (u_bar : ℂ) + -((ηER / (2 * π) : ℝ) : ℂ) * (σ_bar : ℂ) =
      Jp0 - ((1 - α : ℝ) : ℂ) * Jm0
    have hsub : Jp0 - ((1 - α : ℝ) : ℂ) * Jm0 =
        ((α * s₀ : ℝ) : ℂ) * (u_bar : ℂ) + ((σ_bar / (2 * π) : ℝ) : ℂ) * (-(ηER : ℂ)) := by
      simp only [Jp0, Jm0]; rw [← hcomb0]; push_cast; ring
    rw [hsub]; push_cast; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    change ((α * s₀ : ℝ) : ℂ) * (u_bar : ℂ) + ((ηER / (2 * π) : ℝ) : ℂ) * (σ_bar : ℂ) =
      JmL - ((1 - α : ℝ) : ℂ) * JpL
    have hsub : JmL - ((1 - α : ℝ) : ℂ) * JpL =
        ((α * s₀ : ℝ) : ℂ) * (u_bar : ℂ) + ((σ_bar / (2 * π) : ℝ) : ℂ) * (ηER : ℂ) := by
      simp only [JmL, JpL]; rw [← hcombL]; push_cast; ring
    rw [hsub]; push_cast; ring

/-- Concrete matrix-level comparison between eq. (15)'s `boundaryMatrix` and the direct
half-space flux-balance matrix from eq. (5): when `α ≠ 0` and `s₀ = (√(2π))⁻¹`, the two
`2 × 2` matrices are strictly unequal (the `(0, 0)` entries are `α` vs. `α / √(2π)`). -/
theorem boundaryMatrix_ne_directFluxMatrix {α ηL ηNegL : ℝ} (hα : α ≠ 0) :
    boundaryMatrix α ηL ηNegL ≠
      !![α * (√(2 * π))⁻¹, -(ηL / (2 * π)); α * (√(2 * π))⁻¹, ηL / (2 * π)] := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [boundaryMatrix_def] at h00
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero] at h00
  have hsqrt_ne : (√(2 * π) : ℝ) ≠ 1 := by
    intro h1
    have hsq := congr_arg (fun t : ℝ => t ^ 2) h1
    rw [Real.sq_sqrt (by positivity), one_pow] at hsq
    linarith [Real.pi_gt_three]
  have hinv_eq : (√(2 * π) : ℝ)⁻¹ = 1 :=
    mul_left_cancel₀ hα (by linarith [mul_one α])
  exact hsqrt_ne (by simpa using congr_arg Inv.inv hinv_eq)

end Papers.arxiv_2411_05428
