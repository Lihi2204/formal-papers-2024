module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16401.ApproxError
public import Papers.arxiv_2407_16401.BesselJ1Bounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Error Bounds for the $\sinh$-Type Regularized Shannon Sampling Formula

Formalizes Section 4 of Kircheis, Potts, and Tasche (*Some remarks on regularized Shannon sampling
formulas*, `arXiv:2407.16401`):

* `integrable_sinhWindow_complex`, `integrable_bochnerFourier_sinhWindow_complex`,
  `errorConstE2_sinhWindow_eq_zero`: $L^1(\mathbb{R})$ integrability and $E_2(m) = 0$.
* `sinhWindow_inner_bound`, `norm_one_sub_aliasingCoeff_sinhWindow_le`,
  `tsum_norm_aliasingCoeff_ne_zero_sinhWindow_le`, `sinhWindow_aliasing_sum_le`: inner $I_1$
  integral, outer $J_1$ bound (`estimate_integralJ1_of_one_le`), aliasing tail bound
  (`integral_abs_besselJ_one_div_sqrt_sharp_le`), and envelope $(4 + 9\sqrt{\beta}) e^{-\beta}$.
* `approxerrorsinh`, `SinhWindowAchievesDecayRate`, `approxerrorsinh_decay_rate`,
  `OptSinhShapeConjecture`, `sinh_testFunction_error_le`, `nonvacuity_approxerrorsinh`:
  `Theorem:approxerrorsinh` (`eq:err_sinh`), decay rate $\pi - \delta$, `conj:opt_sinh`,
  `ex:opt_params_sinh` (`testFunction`), and joint non-vacuity.

## Source correspondence

* `arxiv.tex`: Section 4 (`sec:sinh`, lines 602–862):
  `Theorem:approxerrorsinh` (`eq:err_sinh`, `eq:Deltasinh`, `eq:hatvarphisinh`,
  `eq:Deltasinh_subst`, `eq:nu1`, `eq:shapecond1`, `eq:shapecond2`), `conj:opt_sinh`, and
  `ex:opt_params_sinh`.

## Formalization Notes

None in Section 4 itself; `approxerrorsinh` proves `(4 + 9 √(m (π - δ))) exp (-m (π - δ))` via
the repaired Section 2 bound `approxerror_repaired_of_bound_le` (accounting for nonzero aliasing).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology FourierTransform

namespace Papers.arxiv_2407_16401

/-! ### Integrability and vanishing truncation error for `Real.sinhWindow` -/

/-- Spatial $L^1(\mathbb{R})$ integrability of the complexified $\sinh$-type window
`t ↦ (Real.sinhWindow β m t : ℂ)` for `0 < m`. -/
theorem integrable_sinhWindow_complex {β m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ ↦ (Real.sinhWindow β m t : ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp (Real.integrable_sinhWindow β hm)

/-- Fourier $L^1(\mathbb{R})$ integrability of
`bochnerFourier (fun t ↦ (Real.sinhWindow β m t : ℂ))` for `1 ≤ β` and `0 < m`. -/
theorem integrable_bochnerFourier_sinhWindow_complex {β : ℝ} (hβ : 1 ≤ β) {m : ℝ} (hm : 0 < m) :
    Integrable (bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β m t : ℂ))) volume :=
  MeasureTheory.integrable_bochnerFourier_sinhWindow hβ hm

/-- Vanishing of the truncation error constant `errorConstE2` for the compactly supported
$\sinh$-type window `Real.sinhWindow β m` when `0 < m`. -/
theorem errorConstE2_sinhWindow_eq_zero {β : ℝ} {m : ℕ} (hm : 0 < m) :
    errorConstE2 (Real.sinhWindow β (m : ℝ)) m = 0 := by
  refine errorConstE2_eq_zero_of_support fun t ht ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le (ht.trans (le_abs_self t)) with heq | hlt
  · exact Real.sinhWindow_eq_zero_of_abs_eq hm_pos.ne' heq.symm
  · exact Real.sinhWindow_eq_zero_of_lt hlt

/-! ### Algebraic, scaling, and numerical constant helpers -/

private lemma sinh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.sinh β := by
  rw [Real.sinh_eq]
  linarith [Real.one_lt_exp_iff.mpr hβ, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)]

private lemma pi_le_beta_of_le {m : ℕ} (hm : 1 ≤ m) {δ β : ℝ}
    (hδpi : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ)) :
    Real.pi ≤ β := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmul : (m : ℝ) * δ ≤ ((m : ℝ) - 1) * Real.pi := by
    have h1 := mul_le_mul_of_nonneg_left hδpi hm0.le
    simpa [hm0.ne'] using h1.trans_eq (by field_simp [hm0.ne'])
  rw [hβ]; linarith

private lemma lt_pi_of_le_sub_one_div_mul_pi {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδpi : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi) : δ < Real.pi := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ((m : ℝ) - 1) / (m : ℝ) < 1 := (div_lt_one hm0).mpr (by linarith)
  exact hδpi.trans_lt (by simpa using mul_lt_mul_of_pos_right h1 Real.pi_pos)

private lemma two_pi_rpow_mul_scale_sinh_pref {β m : ℝ} (hm : m ≠ 0) :
    ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ((β / m) * (m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β))) =
      β / (2 * Real.sinh β) := by
  rw [two_pi_rpow_neg_half_eq_inv_sqrt, Real.sqrt_mul two_pos.le, inv_eq_one_div]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  by_cases hsh : Real.sinh β = 0
  · simp [hsh]
  · calc (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) *
          ((β / m) * (m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)))
        = β * Real.sqrt Real.pi * m /
            ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi * m * Real.sinh β) := by ring
      _ = β * Real.sqrt Real.pi * m / (2 * Real.sqrt Real.pi * m * Real.sinh β) := by
            rw [Real.mul_self_sqrt two_pos.le]
      _ = β / (2 * Real.sinh β) := by field_simp [hm, hpi, hsh]

private lemma one_sub_two_sinh_half_sq_div_sinh {β : ℝ} (hβ : 0 < β) :
    1 - 2 * Real.sinh (β / 2) ^ 2 / Real.sinh β = 2 * Real.exp (-β) / (1 + Real.exp (-β)) := by
  let u : ℝ := Real.exp (β / 2)
  have hu_pos : 0 < u := Real.exp_pos (β / 2)
  have hu2 : 1 < u ^ 2 := by have : 1 < u := Real.one_lt_exp_iff.mpr (half_pos hβ); nlinarith
  have hu_sq : Real.exp β = u ^ 2 := by dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsh_half : Real.sinh (β / 2) = (u ^ 2 - 1) / (2 * u) := by
    rw [Real.sinh_eq, Real.exp_neg]; dsimp only [u]; field_simp [(Real.exp_pos _).ne']
  have hsh_full : Real.sinh β = (u ^ 4 - 1) / (2 * u ^ 2) := by
    rw [Real.sinh_eq, Real.exp_neg, hu_sq]; field_simp [hu_pos.ne']
  have hexp_neg : Real.exp (-β) = 1 / u ^ 2 := by rw [Real.exp_neg, hu_sq, one_div]
  rw [hsh_half, hsh_full, hexp_neg, eq_div_iff (by positivity : 1 + 1 / u ^ 2 ≠ 0)]
  have hfac : u ^ 4 - 1 = (u ^ 2 - 1) * (u ^ 2 + 1) := by ring
  have hu2_ne : u ^ 2 - 1 ≠ 0 := by linarith
  have hu2_p1 : u ^ 2 + 1 ≠ 0 := by positivity
  rw [hfac]; field_simp [hu_pos.ne', hu2_ne, hu2_p1]; ring

private lemma inv_sinh_le_two_div_one_sub_exp_mul_exp {β : ℝ} (hβ : Real.pi ≤ β) :
    (Real.sinh β)⁻¹ ≤ (2 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-β) := by
  have hden_pi : 0 < 1 - Real.exp (-2 * Real.pi) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hden_β : 1 - Real.exp (-2 * Real.pi) ≤ 1 - Real.exp (-2 * β) := by
    linarith [Real.exp_le_exp.mpr (by linarith : -2 * β ≤ -2 * Real.pi)]
  have hsinh_eq : Real.sinh β = Real.exp β * (1 - Real.exp (-2 * β)) / 2 := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]; congr 2; ring_nf
  rw [hsinh_eq, inv_div, div_eq_mul_inv (2 : ℝ), mul_inv, ← Real.exp_neg]
  have hle_inv := inv_anti₀ hden_pi hden_β
  calc 2 * (Real.exp (-β) * (1 - Real.exp (-2 * β))⁻¹)
      = 2 * (1 - Real.exp (-2 * β))⁻¹ * Real.exp (-β) := by ring
    _ ≤ (2 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-β) := by
          rw [div_eq_mul_inv]; gcongr

private lemma exp_neg_two_pi_lt_inv_64 : Real.exp (-2 * Real.pi) < 1 / 64 := by
  have h2 : (64 : ℝ) < Real.exp 6 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_two (by positivity) (by norm_num)
  have hpi : Real.exp 6 < Real.exp (2 * Real.pi) :=
    Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three])
  rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)

private lemma sinh_const_one_le_four :
    2 + (6 - 4 * Real.sqrt 2) / (1 - Real.exp (-2 * Real.pi)) ≤ 4 := by
  have hden_lb : (63 / 64 : ℝ) < 1 - Real.exp (-2 * Real.pi) := by
    linarith [exp_neg_two_pi_lt_inv_64]
  have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 : (6 - 4 * Real.sqrt 2) / (1 - Real.exp (-2 * Real.pi)) ≤ (0.4 : ℝ) / (63 / 64) :=
    (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_lb.le)
  linarith [h1, (by norm_num : (0.4 : ℝ) / (63 / 64) ≤ 2)]

private lemma sinh_const_two_le_nine : 8 / (1 - Real.exp (-2 * Real.pi)) ≤ 9 := by
  have hden_lb : (63 / 64 : ℝ) < 1 - Real.exp (-2 * Real.pi) := by
    linarith [exp_neg_two_pi_lt_inv_64]
  have h1 : 8 / (1 - Real.exp (-2 * Real.pi)) ≤ (8 : ℝ) / (63 / 64) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_lb.le
  linarith [h1, (by norm_num : (8 : ℝ) / (63 / 64) ≤ 9)]

private lemma intervalIntegral_scale_Ioo {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ τ in (c * a)..(c * b), g τ = c * ∫ ν in a..b, g (c * ν) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have himg : (fun ν : ℝ ↦ c * ν) '' Set.Ioo a b = Set.Ioo (c * a) (c * b) := by
      ext τ; refine ⟨by rintro ⟨ν, hν, rfl⟩; exact ⟨mul_lt_mul_of_pos_left hν.1 hc,
        mul_lt_mul_of_pos_left hν.2 hc⟩, fun hτ ↦ ⟨c⁻¹ * τ, ⟨?_, ?_⟩, ?_⟩⟩
      · simpa [hc.ne'] using mul_lt_mul_of_pos_left hτ.1 (inv_pos.mpr hc)
      · simpa [hc.ne'] using mul_lt_mul_of_pos_left hτ.2 (inv_pos.mpr hc)
      · exact mul_inv_cancel_left₀ hc.ne' τ
    have hderiv : ∀ ν ∈ Set.Ioo a b, HasDerivWithinAt (fun x : ℝ ↦ c * x) c (Set.Ioo a b) ν :=
      fun ν _ ↦ (((hasDerivAt_id' ν).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hderiv (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) g
    rw [himg] at hsub
    rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hlt.le hc.le),
      integral_Ioc_eq_integral_Ioo, hsub]
    simp_rw [abs_of_pos hc, smul_eq_mul]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le]

/-! ### Inner and outer Fourier integral estimates for `Real.sinhWindow` -/

/-- Exact evaluation and exponential bound for the inner frequency integral of `Real.sinhWindow`
over `[-(β / m), β / m]` for `π ≤ β` and `1 ≤ m`:
`|1 - (2π)^{-1/2} ∫_{-(β/m)}^{β/m} Re(\hat φ_{sinh}(τ)) dτ| ≤ 2 e^{-β}`. -/
theorem sinhWindow_inner_bound {β : ℝ} (hβ : Real.pi ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    |1 - ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ∫ τ in (-(β / m))..(β / m),
          (bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β (m : ℝ) t : ℂ)) τ).re| ≤
      2 * Real.exp (-β) := by
  have hβ0 : 0 < β := Real.pi_pos.trans_le hβ
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbm_pos : 0 < β / (m : ℝ) := div_pos hβ0 hm0
  let g : ℝ → ℝ := fun τ ↦
    (bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β (m : ℝ) t : ℂ)) τ).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (MeasureTheory.continuous_bochnerFourier_sinhWindow β hm0)
  have hsplit : ∫ τ in (-(β / (m : ℝ)))..(β / (m : ℝ)), g τ =
      2 * ∫ τ in (0 : ℝ)..(β / (m : ℝ)), g τ := by
    have hneg : ∫ τ in (-(β / (m : ℝ)))..(0 : ℝ), g τ = ∫ τ in (0 : ℝ)..(β / (m : ℝ)), g τ := by
      have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := β / (m : ℝ)) g).symm
      rw [neg_zero] at h
      exact h.trans (intervalIntegral.integral_congr fun τ _ ↦ by
        dsimp only [g]; rw [MeasureTheory.bochnerFourier_sinhWindow_neg])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _), hneg, two_mul]
  have hinner_eq : ∫ τ in (0 : ℝ)..(β / (m : ℝ)), g τ =
      (β / (m : ℝ)) * ((m : ℝ) * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) *
        ∫ ν in (0 : ℝ)..1,
          Real.besselI 1 (β * Real.sqrt (1 - ν ^ 2)) / Real.sqrt (1 - ν ^ 2) := by
    have hsc := intervalIntegral_scale_Ioo hbm_pos zero_le_one g
    rw [mul_zero, mul_one] at hsc
    rw [hsc, mul_assoc]; congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ν hν ↦ ?_
    have hmw : (m : ℝ) * |(β / (m : ℝ)) * ν| < β := by
      rw [abs_of_pos (mul_pos hbm_pos hν.1),
        show (m : ℝ) * ((β / (m : ℝ)) * ν) = β * ν by field_simp [hm0.ne']]
      nlinarith [hν.2]
    have hbf := congrArg Complex.re (bochnerFourier_sinhWindow_inner hβ0 hm0 hmw)
    dsimp only [g] at hbf ⊢
    rw [hbf, Complex.ofReal_re, show (m : ℝ) * ((β / (m : ℝ)) * ν) / β = ν by
      field_simp [hβ0.ne', hm0.ne']]
  have hval : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
      ∫ τ in (-(β / (m : ℝ)))..(β / (m : ℝ)), g τ =
      2 * Real.sinh (β / 2) ^ 2 / Real.sinh β := by
    have hpref := two_pi_rpow_mul_scale_sinh_pref (β := β) hm0.ne'
    rw [hsplit, hinner_eq, integral_besselI_one_div_sqrt_one_sub_sq hβ0]
    have hsh_ne : Real.sinh β ≠ 0 := (sinh_pos_of_pos hβ0).ne'
    calc ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (2 * ((β / (m : ℝ)) *
            ((m : ℝ) * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) *
            ((2 / β) * Real.sinh (β / 2) ^ 2)))
        = 2 * (β / (2 * Real.sinh β)) * ((2 / β) * Real.sinh (β / 2) ^ 2) := by
            linear_combination (4 * Real.sinh (β / 2) ^ 2 / β) * hpref
      _ = 2 * Real.sinh (β / 2) ^ 2 / Real.sinh β := by field_simp [hβ0.ne', hsh_ne]
  change |1 - ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
      ∫ τ in (-(β / (m : ℝ)))..(β / (m : ℝ)), g τ| ≤ 2 * Real.exp (-β)
  rw [hval, one_sub_two_sinh_half_sq_div_sinh hβ0,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (-β) / (1 + Real.exp (-β)))]
  exact div_le_self (by positivity) (by linarith [Real.exp_pos (-β)])

private lemma sinhWindow_outer_interval_re_abs_le {β : ℝ} (hβ : Real.pi ≤ β) {m : ℕ}
    (hm : 1 ≤ m) {u : ℝ} (hu : β / (m : ℝ) ≤ u) :
    |((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ∫ τ in (β / (m : ℝ))..u,
          (bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β (m : ℝ) t : ℂ)) τ).re| ≤
      (Real.sinh β)⁻¹ := by
  have hβ0 : 0 < β := Real.pi_pos.trans_le hβ
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbm_pos : 0 < β / (m : ℝ) := div_pos hβ0 hm0
  have hsh_pos : 0 < Real.sinh β := sinh_pos_of_pos hβ0
  rcases eq_or_lt_of_le hu with rfl | hult
  · simp [hsh_pos.le]
  · let g : ℝ → ℝ := fun τ ↦
      (bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β (m : ℝ) t : ℂ)) τ).re
    let W : ℝ := (m : ℝ) / β * u
    have hW : 1 < W := by
      have hmul := mul_lt_mul_of_pos_left hult (div_pos hm0 hβ0)
      simpa [W, hβ0.ne', hm0.ne'] using hmul
    have hu_eq : (β / (m : ℝ)) * W = u := by dsimp [W]; field_simp [hβ0.ne', hm0.ne']
    have hsc := intervalIntegral_scale_Ioo hbm_pos hW.le g
    rw [mul_one, hu_eq] at hsc
    have hcongr : ∫ ν in (1 : ℝ)..W, g ((β / (m : ℝ)) * ν) =
        ((m : ℝ) * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) *
          ∫ ν in (1 : ℝ)..W,
            Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1) := by
      rw [intervalIntegral.integral_of_le hW.le, intervalIntegral.integral_of_le hW.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun ν hν ↦ ?_
      have hmw : β < (m : ℝ) * |(β / (m : ℝ)) * ν| := by
        rw [abs_of_pos (mul_pos hbm_pos (zero_lt_one.trans hν.1)),
          show (m : ℝ) * ((β / (m : ℝ)) * ν) = β * ν by field_simp [hm0.ne']]
        nlinarith [hν.1]
      have hbf := congrArg Complex.re (MeasureTheory.bochnerFourier_sinhWindow_eq hβ0 hm0 hmw)
      dsimp only [g] at hbf ⊢
      rw [hbf, Complex.ofReal_re, show (m : ℝ) * ((β / (m : ℝ)) * ν) / β = ν by
        field_simp [hβ0.ne', hm0.ne']]
    have heq_int : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ τ in (β / (m : ℝ))..u, g τ =
        (β / (2 * Real.sinh β)) * ∫ ν in (1 : ℝ)..W,
          Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1) := by
      rw [hsc, hcongr]
      linear_combination (∫ ν in (1 : ℝ)..W,
        Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1)) *
        two_pi_rpow_mul_scale_sinh_pref (β := β) hm0.ne'
    change |((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ τ in (β / (m : ℝ))..u, g τ| ≤ (Real.sinh β)⁻¹
    rw [heq_int, abs_mul, abs_of_pos (div_pos hβ0 (by positivity))]
    calc (β / (2 * Real.sinh β)) *
          |∫ ν in (1 : ℝ)..W, Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1)|
        ≤ (β / (2 * Real.sinh β)) * (2 / β) := mul_le_mul_of_nonneg_left
            (estimate_integralJ1_of_one_le hW (by linarith [Real.pi_gt_three])) (by positivity)
      _ = (Real.sinh β)⁻¹ := by field_simp [hβ0.ne', hsh_pos.ne']

/-- Upper bound on the central aliasing discrepancy `‖1 - c_0(ω)‖` for `Real.sinhWindow β m`
when `β = m * (π - δ) ≥ π` and `ω ∈ [-δ, δ]`. -/
theorem norm_one_sub_aliasingCoeff_sinhWindow_le {m : ℕ} (hm : 2 ≤ m) {δ β : ℝ}
    (hδpi : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ))
    {ω : ℝ} (hω : ω ∈ Set.Icc (-δ) δ) :
    ‖1 - aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω 0‖ ≤
      (2 + 4 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-β) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hβ_pi : Real.pi ≤ β := pi_le_beta_of_le hm1 hδpi hβ
  have hβ0 : 0 < β := Real.pi_pos.trans_le hβ_pi
  have hbm_eq : β / (m : ℝ) = Real.pi - δ := by rw [hβ]; field_simp [hm0.ne']
  let F : ℝ → ℂ := bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β (m : ℝ) t : ℂ))
  let g : ℝ → ℝ := fun τ ↦ (F τ).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (MeasureTheory.continuous_bochnerFourier_sinhWindow β hm0)
  have hcoeff_real : aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω 0 =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ τ in (ω - Real.pi)..(ω + Real.pi), g τ : ℝ) : ℂ) := by
    rw [aliasingCoeff_def, Int.cast_zero, mul_zero, add_zero]
    have heq : ∫ τ in (ω - Real.pi)..(ω + Real.pi), F τ =
        ∫ τ in (ω - Real.pi)..(ω + Real.pi), (g τ : ℂ) :=
      intervalIntegral.integral_congr fun τ _ ↦ Complex.ext rfl (by
        dsimp only [g, F]; rw [bochnerFourier_sinhWindow_eq_besselJReduced hβ0 hm0 τ]; rfl)
    rw [heq, intervalIntegral.integral_ofReal, Complex.ofReal_mul]
  rw [hcoeff_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hsplit : ∫ τ in (ω - Real.pi)..(ω + Real.pi), g τ =
      (∫ τ in (ω - Real.pi)..(-(β / (m : ℝ))), g τ) +
        (∫ τ in (-(β / (m : ℝ)))..(β / (m : ℝ)), g τ) +
        (∫ τ in (β / (m : ℝ))..(ω + Real.pi), g τ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (ω - Real.pi) (-(β / (m : ℝ))))
      (hg_cont.intervalIntegrable (-(β / (m : ℝ))) (β / (m : ℝ)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (ω - Real.pi) (β / (m : ℝ)))
      (hg_cont.intervalIntegrable (β / (m : ℝ)) (ω + Real.pi))
    linarith
  have hneg_eq : ∫ τ in (ω - Real.pi)..(-(β / (m : ℝ))), g τ =
      ∫ τ in (β / (m : ℝ))..(Real.pi - ω), g τ := by
    have h := (intervalIntegral.integral_comp_neg (a := β / (m : ℝ)) (b := Real.pi - ω) g).symm
    rw [show -(Real.pi - ω) = ω - Real.pi by ring] at h
    exact h.trans (intervalIntegral.integral_congr fun τ _ ↦ by
      dsimp only [g, F]; rw [MeasureTheory.bochnerFourier_sinhWindow_neg])
  set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  let Δ1 : ℝ := 1 - c * (∫ τ in (-(β / (m : ℝ)))..(β / (m : ℝ)), g τ)
  let Δ2 : ℝ := c * (∫ τ in (β / (m : ℝ))..(Real.pi - ω), g τ) +
      c * (∫ τ in (β / (m : ℝ))..(ω + Real.pi), g τ)
  have hΔ1 : |Δ1| ≤ 2 * Real.exp (-β) := sinhWindow_inner_bound hβ_pi hm1
  have hΔ2 : |Δ2| ≤ (4 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-β) := by
    have hA : |c * ∫ τ in (β / (m : ℝ))..(Real.pi - ω), g τ| ≤ (Real.sinh β)⁻¹ :=
      sinhWindow_outer_interval_re_abs_le hβ_pi hm1 (by linarith [hω.2, hbm_eq])
    have hB : |c * ∫ τ in (β / (m : ℝ))..(ω + Real.pi), g τ| ≤ (Real.sinh β)⁻¹ :=
      sinhWindow_outer_interval_re_abs_le hβ_pi hm1 (by linarith [hω.1, hbm_eq])
    calc |Δ2| ≤ |c * ∫ τ in (β / (m : ℝ))..(Real.pi - ω), g τ| +
          |c * ∫ τ in (β / (m : ℝ))..(ω + Real.pi), g τ| := abs_add_le _ _
      _ ≤ 2 * (Real.sinh β)⁻¹ := by linarith
      _ ≤ 2 * ((2 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-β)) :=
            mul_le_mul_of_nonneg_left (inv_sinh_le_two_div_one_sub_exp_mul_exp hβ_pi) zero_le_two
      _ = (4 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-β) := by ring
  rw [show 1 - c * (∫ τ in (ω - Real.pi)..(ω + Real.pi), g τ) = Δ1 - Δ2 by
    rw [hsplit, hneg_eq]; dsimp only [Δ1, Δ2]; ring]
  exact (abs_sub _ _).trans (by linarith)

private lemma sinhWindow_tail_integral_eq {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
        ∫ τ in Set.Ioi (β / m),
          ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) τ‖ =
      (β / (2 * Real.sinh β)) *
        ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) := by
  let F : ℝ → ℂ := bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ))
  let ψ : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 2 + β ^ 2) / m
  let ψ' : ℝ → ℝ := fun s ↦ s / (m * Real.sqrt (s ^ 2 + β ^ 2))
  have hsh_pos : 0 < Real.sinh β := sinh_pos_of_pos hβ
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' s) (Set.Ioi 0) s := fun s _ ↦ by
    have hpos : 0 < s ^ 2 + β ^ 2 := by positivity
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + β ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (β ^ 2)
    refine ((hq.sqrt hpos.ne').div_const m).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp only [ψ']; field_simp [hm.ne', (Real.sqrt_pos.mpr hpos).ne']
  have hinj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := fun s₁ (hs₁ : 0 < s₁) s₂ (hs₂ : 0 < s₂) h12 ↦ by
    have heq : Real.sqrt (s₁ ^ 2 + β ^ 2) = Real.sqrt (s₂ ^ 2 + β ^ 2) := by
      simpa [ψ, hm.ne'] using congrArg (· * m) h12
    have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; nlinarith
  have himg : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (β / m) := by
    ext τ; constructor
    · rintro ⟨s, (hs : 0 < s), rfl⟩
      exact Set.mem_Ioi.mpr (div_lt_div_of_pos_right (Real.lt_sqrt_of_sq_lt (by nlinarith)) hm)
    · intro hτ
      have hbm : β < m * τ := (div_lt_iff₀' hm).mp hτ
      have hsq_pos : 0 < (m * τ) ^ 2 - β ^ 2 := by nlinarith
      refine ⟨Real.sqrt ((m * τ) ^ 2 - β ^ 2), Real.sqrt_pos.mpr hsq_pos, ?_⟩
      dsimp only [ψ]; rw [Real.sq_sqrt hsq_pos.le, sub_add_cancel, Real.sqrt_sq (by linarith)]
      field_simp [hm.ne']
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun τ ↦ ‖F τ‖)
  rw [himg] at hsub
  have hcongr : ∫ s in Set.Ioi (0 : ℝ), |ψ' s| • ‖F (ψ s)‖ =
      ∫ s in Set.Ioi (0 : ℝ), ((β / m) * (m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β))) *
          (|Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs0 : 0 < s) ↦ ?_
    have hψ_gt : β / m < ψ s := div_lt_div_of_pos_right (Real.lt_sqrt_of_sq_lt (by nlinarith)) hm
    have hmw : β < m * |ψ s| := by
      rw [abs_of_pos ((div_pos hβ hm).trans hψ_gt)]; exact (div_lt_iff₀' hm).mp hψ_gt
    have hrad : Real.sqrt ((m * ψ s / β) ^ 2 - 1) = s / β := by
      have heq : (m * ψ s / β) ^ 2 - 1 = (s / β) ^ 2 := by
        dsimp only [ψ]
        rw [show m * (Real.sqrt (s ^ 2 + β ^ 2) / m) / β = Real.sqrt (s ^ 2 + β ^ 2) / β by
          field_simp [hm.ne'], div_pow, Real.sq_sqrt (by positivity), div_pow]
        field_simp [hβ.ne']; ring
      rw [heq, Real.sqrt_sq (div_pos hs0 hβ).le]
    have harg : β * Real.sqrt ((m * ψ s / β) ^ 2 - 1) = s := by rw [hrad]; field_simp [hβ.ne']
    have hnorm : ‖F (ψ s)‖ = (m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) *
        (|Real.besselJ 1 s| / (s / β)) := by
      dsimp only [F]
      rw [MeasureTheory.bochnerFourier_sinhWindow_eq hβ hm hmw, Complex.norm_real, Real.norm_eq_abs,
        harg, hrad, abs_mul, abs_div, abs_div,
        abs_of_pos (mul_pos hm (Real.sqrt_pos.mpr Real.pi_pos)),
        abs_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hsh_pos), abs_of_pos (div_pos hs0 hβ)]
    rw [smul_eq_mul, abs_of_pos (by dsimp only [ψ']; positivity : 0 < ψ' s), hnorm]
    dsimp only [ψ']
    field_simp [hm.ne', hβ.ne', hs0.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < s ^ 2 + β ^ 2)).ne']
  rw [hsub, hcongr, integral_const_mul, ← mul_assoc,
    two_pi_rpow_mul_scale_sinh_pref (β := β) hm.ne']

private lemma aliasingCoeff_sinhWindow_neg (β : ℝ) (m : ℕ) (ω : ℝ) (n : ℤ) :
    aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω (-n) =
      aliasingCoeff (Real.sinhWindow β (m : ℝ)) (-ω) n := by
  rw [aliasingCoeff_def, aliasingCoeff_def]; congr 1
  have h := (intervalIntegral.integral_comp_neg (a := -ω + 2 * Real.pi * (n : ℝ) - Real.pi)
    (b := -ω + 2 * Real.pi * (n : ℝ) + Real.pi)
    (fun τ ↦ bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β (m : ℝ) t : ℂ)) τ)).symm
  push_cast at h ⊢
  rw [show ω + 2 * Real.pi * -(n : ℝ) - Real.pi = -(-ω + 2 * Real.pi * (n : ℝ) + Real.pi) by ring,
    show ω + 2 * Real.pi * -(n : ℝ) + Real.pi = -(-ω + 2 * Real.pi * (n : ℝ) - Real.pi) by ring]
  exact h.trans (intervalIntegral.integral_congr fun τ _ ↦
    MeasureTheory.bochnerFourier_sinhWindow_neg β (m : ℝ) τ)

private lemma tsum_pos_aliasingCoeff_sinhWindow_le {β : ℝ} (hβ : 1 ≤ β) {m : ℕ} (hm : 1 ≤ m)
    {ω : ℝ} (hω : β / (m : ℝ) ≤ ω + Real.pi) :
    ∑' k : ℕ, ‖aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω ((k : ℤ) + 1)‖ ≤
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ τ in Set.Ioi (β / (m : ℝ)),
          ‖bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β (m : ℝ) t : ℂ)) τ‖ := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let φ : ℝ → ℝ := Real.sinhWindow β (m : ℝ)
  let F : ℝ → ℂ := bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))
  have hF_int : Integrable F volume := integrable_bochnerFourier_sinhWindow_complex hβ hm0
  let Ipos : ℕ → Set ℝ := fun k ↦
    Set.Ioc (ω + 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) - Real.pi)
      (ω + 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) + Real.pi)
  have hdisj : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (Ipos k₁) (Ipos k₂) := fun k₁ k₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      exact Set.Ioc_disjoint_Ioc_of_le (by push_cast; nlinarith [Real.pi_pos])
    · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      exact (Set.Ioc_disjoint_Ioc_of_le (by push_cast; nlinarith [Real.pi_pos])).symm
  have hhas := MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
    (hF_int.norm.integrableOn (s := ⋃ k, Ipos k))
  have hsub : (⋃ k : ℕ, Ipos k) ⊆ Set.Ioi (β / (m : ℝ)) := Set.iUnion_subset fun k _ hτ ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact Set.mem_Ioi.mpr (lt_of_le_of_lt (by push_cast; nlinarith [Real.pi_pos, hω] :
      β / (m : ℝ) ≤ ω + 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) - Real.pi) hτ.1)
  set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hterm : ∀ k : ℕ, ‖aliasingCoeff φ ω ((k : ℤ) + 1)‖ ≤ c * ∫ τ in Ipos k, ‖F τ‖ := fun k ↦ by
    rw [aliasingCoeff_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    refine mul_le_mul_of_nonneg_left ?_ hc_nn
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact norm_integral_le_integral_norm _
  have hsum_pos : Summable fun k : ℕ ↦ ‖aliasingCoeff φ ω ((k : ℤ) + 1)‖ :=
    (summable_norm_aliasingCoeff hF_int ω).comp_injective
      ((add_left_injective (1 : ℤ)).comp Nat.cast_injective)
  have hle1 := hsum_pos.tsum_le_tsum hterm (hhas.summable.mul_left c)
  rw [tsum_mul_left, hhas.tsum_eq] at hle1
  exact hle1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hF_int.norm.integrableOn
    (.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset) hc_nn)

/-- Sharp bound on the nonzero aliasing sum `∑_{n ≠ 0} ‖c_n(ω)‖` for `Real.sinhWindow β m`
when `β = m * (π - δ) ≥ π` and `ω ∈ [-δ, δ]`. -/
theorem tsum_norm_aliasingCoeff_ne_zero_sinhWindow_le {m : ℕ} (hm : 2 ≤ m) {δ β : ℝ}
    (hδpi : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ))
    {ω : ℝ} (hω : ω ∈ Set.Icc (-δ) δ) :
    ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω n.1‖ ≤
      (2 * β / (1 - Real.exp (-2 * Real.pi))) *
        (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β) * Real.exp (-β) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hβ_pi : Real.pi ≤ β := pi_le_beta_of_le hm1 hδpi hβ
  have hβ0 : 0 < β := Real.pi_pos.trans_le hβ_pi
  have hβ1 : 1 ≤ β := by linarith [Real.pi_gt_three]
  have hbm_eq : β / (m : ℝ) = Real.pi - δ := by rw [hβ]; field_simp [hm0.ne']
  let φ : ℝ → ℝ := Real.sinhWindow β (m : ℝ)
  let F : ℝ → ℂ := bochnerFourier (fun t : ℝ ↦ (φ t : ℂ))
  have hF_int : Integrable F volume := integrable_bochnerFourier_sinhWindow_complex hβ1 hm0
  let e : ℕ ⊕ ℕ ≃ {n : ℤ // n ≠ 0} :=
    { toFun := Sum.elim (fun k : ℕ ↦ ⟨(k : ℤ) + 1, by omega⟩)
        (fun k : ℕ ↦ ⟨-((k : ℤ) + 1), by omega⟩)
      invFun := fun n ↦ if 0 < n.1 then Sum.inl (n.1 - 1).toNat else Sum.inr ((-n.1) - 1).toNat
      left_inv := fun s ↦ by rcases s with k | k <;> simp
      right_inv := fun ⟨n, hn⟩ ↦ by
        by_cases hpos : 0 < n
        · simp only [hpos, ↓reduceIte, Sum.elim_inl, Subtype.mk.injEq]; omega
        · simp only [hpos, ↓reduceIte, Sum.elim_inr, Subtype.mk.injEq]; omega }
  have hsum_split : ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖ =
      (∑' k : ℕ, ‖aliasingCoeff φ ω ((k : ℤ) + 1)‖) +
        (∑' k : ℕ, ‖aliasingCoeff φ (-ω) ((k : ℤ) + 1)‖) := by
    have hsum_e : Summable fun s : ℕ ⊕ ℕ ↦ ‖aliasingCoeff φ ω (e s).1‖ :=
      (e.summable_iff).mpr ((summable_norm_aliasingCoeff hF_int ω).comp_injective
        Subtype.coe_injective)
    rw [← e.tsum_eq]
    refine (Summable.tsum_sum (hsum_e.comp_injective Sum.inl_injective)
      (hsum_e.comp_injective Sum.inr_injective)).trans ?_
    congr 1; refine tsum_congr fun k ↦ ?_
    change ‖aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω (-((k : ℤ) + 1))‖ =
      ‖aliasingCoeff (Real.sinhWindow β (m : ℝ)) (-ω) ((k : ℤ) + 1)‖
    rw [aliasingCoeff_sinhWindow_neg]
  have hpos := tsum_pos_aliasingCoeff_sinhWindow_le hβ1 hm1 (ω := ω) (by linarith [hω.1, hbm_eq])
  have hneg := tsum_pos_aliasingCoeff_sinhWindow_le hβ1 hm1 (ω := -ω) (by linarith [hω.2, hbm_eq])
  have htail_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsharp := integral_abs_besselJ_one_div_sqrt_sharp_le (by linarith [Real.pi_gt_three] : 2 ≤ β)
  have hsh_pos : 0 < Real.sinh β := sinh_pos_of_pos hβ0
  calc ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff φ ω n.1‖
      = (∑' k : ℕ, ‖aliasingCoeff φ ω ((k : ℤ) + 1)‖) +
          (∑' k : ℕ, ‖aliasingCoeff φ (-ω) ((k : ℤ) + 1)‖) := hsum_split
    _ ≤ (β * (Real.sinh β)⁻¹) *
          ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) := by
          have h2 : 2 * (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ τ in Set.Ioi (β / (m : ℝ)), ‖F τ‖) =
              (β * (Real.sinh β)⁻¹) *
                ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) := by
            rw [sinhWindow_tail_integral_eq hβ0 hm0]; field_simp [hsh_pos.ne']
          linarith [hpos, hneg]
    _ ≤ (β * (Real.sinh β)⁻¹) * (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β) :=
          mul_le_mul_of_nonneg_left hsharp (by positivity)
    _ ≤ (2 * β / (1 - Real.exp (-2 * Real.pi))) *
          (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β) * Real.exp (-β) := by
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (inv_sinh_le_two_div_one_sub_exp_mul_exp hβ_pi) hβ0.le) (htail_nn.trans hsharp)
          linarith [show (β * ((2 / (1 - Real.exp (-2 * Real.pi))) * Real.exp (-β))) *
              (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β) =
            (2 * β / (1 - Real.exp (-2 * Real.pi))) *
              (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β) * Real.exp (-β) by ring]

/-- Combined aliasing envelope bound for `Real.sinhWindow β m`:
`‖1 - c_0(ω)‖ + ∑_{n ≠ 0} ‖c_n(ω)‖ ≤ (4 + 9 * √β) * exp (-β)`
for `β = m * (π - δ) ≥ π` and `ω ∈ [-δ, δ]`. -/
theorem sinhWindow_aliasing_sum_le {m : ℕ} (hm : 2 ≤ m) {δ β : ℝ}
    (hδpi : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ))
    {ω : ℝ} (hω : ω ∈ Set.Icc (-δ) δ) :
    ‖1 - aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω 0‖ +
        ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff (Real.sinhWindow β (m : ℝ)) ω n.1‖ ≤
      (4 + 9 * Real.sqrt β) * Real.exp (-β) := by
  have hβ0 : 0 < β := Real.pi_pos.trans_le (pi_le_beta_of_le (by omega) hδpi hβ)
  have hsqrt_β_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  set D : ℝ := 1 - Real.exp (-2 * Real.pi)
  have hdiv_sqrt : β / Real.sqrt β = Real.sqrt β :=
    (div_eq_iff hsqrt_β_pos.ne').mpr (Real.mul_self_sqrt hβ0.le).symm
  have halg : (2 + 4 / D) * Real.exp (-β) +
      (2 * β / D) * (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β) * Real.exp (-β) =
      ((2 + (6 - 4 * Real.sqrt 2) / D) + (8 / D) * Real.sqrt β) * Real.exp (-β) := by
    have h1 : (2 * β / D) * (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β) =
        (2 - 4 * Real.sqrt 2) / D + (8 / D) * Real.sqrt β := by
      calc (2 * β / D) * (1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β)
          = (2 * (β / β) + 8 * (β / Real.sqrt β) - 4 * Real.sqrt 2 * (β / β)) / D := by ring
        _ = (2 - 4 * Real.sqrt 2) / D + (8 / D) * Real.sqrt β := by
              rw [div_self hβ0.ne', hdiv_sqrt]; ring
    linear_combination Real.exp (-β) * h1
  have hconst : (2 + (6 - 4 * Real.sqrt 2) / D) + (8 / D) * Real.sqrt β ≤ 4 + 9 * Real.sqrt β :=
    add_le_add sinh_const_one_le_four (mul_le_mul_of_nonneg_right sinh_const_two_le_nine
      (Real.sqrt_nonneg β))
  have hle := add_le_add (norm_one_sub_aliasingCoeff_sinhWindow_le hm hδpi hβ hω)
    (tsum_norm_aliasingCoeff_ne_zero_sinhWindow_le hm hδpi hβ hω)
  rw [halg] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hconst (Real.exp_pos (-β)).le)

/-! ### Main uniform error theorem (`Theorem:approxerrorsinh`, `eq:err_sinh`) -/

/-- **Main $\sinh$-type approximation error theorem (`Theorem:approxerrorsinh`, `eq:err_sinh`)**:
for `m ≥ 2`, bandwidth `δ ∈ (0, (m - 1) / m * π]`, shape parameter `β = m * (π - δ)`, and any
continuous `δ`-bandlimited function `f ∈ L²(ℝ) ∩ C(ℝ)`,
`‖f - R_{sinh, m} f‖_{C₀(ℝ)} ≤ (4 + 9 √(m (π - δ))) exp (-m (π - δ)) ‖f‖_{L²(ℝ)}`. -/
theorem approxerrorsinh {m : ℕ} (hm : 2 ≤ m) {δ β : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ))
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    ‖approxErrorC0 (Real.sinhWindow β (m : ℝ))
        (Real.continuous_sinhWindow β (Nat.cast_pos.mpr (by omega))) (m := m) (by omega)
        f hf_cont hf_bl‖ ≤
      (4 + 9 * Real.sqrt ((m : ℝ) * (Real.pi - δ))) * Real.exp (-((m : ℝ) * (Real.pi - δ))) *
        ‖hf_bl.memLp_two.toLp f‖ := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hβ_pi : Real.pi ≤ β := pi_le_beta_of_le hm1 hδpi hβ
  have hβ0 : 0 < β := Real.pi_pos.trans_le hβ_pi
  have hβ1 : 1 ≤ β := by linarith [Real.pi_gt_three]
  have hbound := approxerror_repaired_of_bound_le (isWindowFunction_sinhWindow hβ0 hm1)
    (integrable_sinhWindow_complex (β := β) hm0)
    (integrable_bochnerFourier_sinhWindow_complex hβ1 hm0)
    hδ0 (lt_pi_of_le_sub_one_div_mul_pi hm hδpi) hf_cont hf_bl hm1
    (fun _ hω ↦ sinhWindow_aliasing_sum_le hm hδpi hβ hω)
  rw [errorConstE2_sinhWindow_eq_zero hm1, add_zero] at hbound
  refine hbound.trans_eq ?_; rw [hβ]

/-! ### Exponential decay rate, `conj:opt_sinh`, and `ex:opt_params_sinh` -/

/-- Exponential uniform approximation error decay rate `r` for the $\sinh$-type regularized
Shannon sampling formula with shape-parameter schedule `β : ℕ → ℝ` on `δ`-bandlimited functions. -/
def SinhWindowAchievesDecayRate (β : ℕ → ℝ) (δ r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (hm : 2 ≤ m)
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f),
      ‖approxErrorC0 (Real.sinhWindow (β m) (m : ℝ))
          (Real.continuous_sinhWindow (β m) (Nat.cast_pos.mpr (by omega)))
          (m := m) (by omega) f hf_cont hf_bl‖ ≤
        C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖

/-- Definitional unfolding of `SinhWindowAchievesDecayRate`. -/
theorem sinhWindowAchievesDecayRate_def (β : ℕ → ℝ) (δ r : ℝ) :
    SinhWindowAchievesDecayRate β δ r =
      (∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (hm : 2 ≤ m)
        (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f),
          ‖approxErrorC0 (Real.sinhWindow (β m) (m : ℝ))
              (Real.continuous_sinhWindow (β m) (Nat.cast_pos.mpr (by omega)))
              (m := m) (by omega) f hf_cont hf_bl‖ ≤
            C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖) := by
  unfold SinhWindowAchievesDecayRate; rfl

/-- Characterization of `SinhWindowAchievesDecayRate`. -/
@[simp]
theorem sinhWindowAchievesDecayRate_iff (β : ℕ → ℝ) (δ r : ℝ) :
    SinhWindowAchievesDecayRate β δ r ↔
      ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (hm : 2 ≤ m)
        (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f),
          ‖approxErrorC0 (Real.sinhWindow (β m) (m : ℝ))
              (Real.continuous_sinhWindow (β m) (Nat.cast_pos.mpr (by omega)))
              (m := m) (by omega) f hf_cont hf_bl‖ ≤
            C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖ := by
  rw [sinhWindowAchievesDecayRate_def]

/-- Achievable exponential decay rate `π - δ`: for every `δ ∈ (0, π)` and every `r < π - δ`,
the shape-parameter schedule `β(m) = m * (π - δ)` satisfies `SinhWindowAchievesDecayRate`. -/
theorem approxerrorsinh_decay_rate {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) {r : ℝ}
    (hr : r < Real.pi - δ) :
    SinhWindowAchievesDecayRate (fun m : ℕ ↦ (m : ℝ) * (Real.pi - δ)) δ r := by
  have hpiδ : 0 < Real.pi - δ := sub_pos.mpr hδpi
  let ε : ℝ := (Real.pi - δ) - r
  have hε : 0 < ε := sub_pos.mpr hr
  let C : ℝ := 4 + 9 * Real.sqrt (Real.pi - δ) / ε
  refine ⟨C, by positivity, max 2 ⌈Real.pi / (Real.pi - δ)⌉₊, fun m hm hm2 f hf_cont hf_bl ↦ ?_⟩
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_le : Real.pi / (Real.pi - δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈Real.pi / (Real.pi - δ)⌉₊).trans hm)
  have hδ_le : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi := by
    have hmul : Real.pi ≤ (m : ℝ) * (Real.pi - δ) := (div_le_iff₀ hpiδ).mp hpi_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]; linarith
  have hm_exp : (m : ℝ) ≤ Real.exp (ε * (m : ℝ)) / ε := by
    rw [le_div_iff₀ hε]; linarith [Real.add_one_le_exp (ε * (m : ℝ)), mul_comm ε (m : ℝ)]
  have hsqrt_le : Real.sqrt ((m : ℝ) * (Real.pi - δ)) ≤
      (Real.sqrt (Real.pi - δ) / ε) * Real.exp (ε * (m : ℝ)) := by
    have hm_sq : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hm0.le, by exact_mod_cast Nat.le_self_pow (by norm_num) m⟩
    rw [Real.sqrt_mul hm0.le]
    calc Real.sqrt (m : ℝ) * Real.sqrt (Real.pi - δ)
        ≤ (m : ℝ) * Real.sqrt (Real.pi - δ) := mul_le_mul_of_nonneg_right hm_sq (Real.sqrt_nonneg _)
      _ ≤ (Real.exp (ε * (m : ℝ)) / ε) * Real.sqrt (Real.pi - δ) :=
            mul_le_mul_of_nonneg_right hm_exp (Real.sqrt_nonneg _)
      _ = (Real.sqrt (Real.pi - δ) / ε) * Real.exp (ε * (m : ℝ)) := by ring
  have hsum : 4 + 9 * Real.sqrt ((m : ℝ) * (Real.pi - δ)) ≤ C * Real.exp (ε * (m : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 4 * Real.exp (ε * (m : ℝ)) := by
      nlinarith [Real.add_one_le_exp (ε * (m : ℝ))]
    have h9 := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 9)
    linarith [show C * Real.exp (ε * (m : ℝ)) = 4 * Real.exp (ε * (m : ℝ)) +
      9 * ((Real.sqrt (Real.pi - δ) / ε) * Real.exp (ε * (m : ℝ))) by dsimp only [C]; ring]
  have hcoeff_le : (4 + 9 * Real.sqrt ((m : ℝ) * (Real.pi - δ))) *
      Real.exp (-((m : ℝ) * (Real.pi - δ))) ≤ C * Real.exp (-r * (m : ℝ)) := by
    have hexp_eq : Real.exp (ε * (m : ℝ)) * Real.exp (-((m : ℝ) * (Real.pi - δ))) =
        Real.exp (-r * (m : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [ε]; ring
    exact (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, hexp_eq])
  exact (approxerrorsinh hm2 hδ0 hδ_le rfl hf_cont hf_bl).trans
    (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _))

/-- **Conjecture (`conj:opt_sinh`)**: for every bandwidth `δ ∈ (0, π)`, the shape-parameter
schedule `β(m) = m * (π - δ)` achieves every exponential decay rate `< π - δ` and no positive
shape-parameter schedule `β : ℕ → ℝ` achieves a strictly faster exponential decay rate `> π - δ`
for the $\sinh$-type regularized Shannon sampling formula. -/
def OptSinhShapeConjecture : Prop :=
  ∀ ⦃δ : ℝ⦄, 0 < δ → δ < Real.pi →
    (∀ r : ℝ, r < Real.pi - δ →
      SinhWindowAchievesDecayRate (fun m : ℕ ↦ (m : ℝ) * (Real.pi - δ)) δ r) ∧
    (∀ (β : ℕ → ℝ), (∀ m : ℕ, 2 ≤ m → 0 < β m) → ∀ r : ℝ,
      SinhWindowAchievesDecayRate β δ r → r ≤ Real.pi - δ)

/-- Definitional unfolding of `OptSinhShapeConjecture`. -/
theorem optSinhShapeConjecture_def :
    OptSinhShapeConjecture ↔
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < Real.pi →
        (∀ r : ℝ, r < Real.pi - δ →
          SinhWindowAchievesDecayRate (fun m : ℕ ↦ (m : ℝ) * (Real.pi - δ)) δ r) ∧
        (∀ (β : ℕ → ℝ), (∀ m : ℕ, 2 ≤ m → 0 < β m) → ∀ r : ℝ,
          SinhWindowAchievesDecayRate β δ r → r ≤ Real.pi - δ) := by
  unfold OptSinhShapeConjecture; rfl

/-- Numerical benchmark instantiation (`ex:opt_params_sinh`): instantiates `approxerrorsinh` on
the unit-$L^2$-norm bandlimited function `testFunction δ` (`eq:testfunction`). -/
theorem sinh_testFunction_error_le {m : ℕ} (hm : 2 ≤ m) {δ β : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ)) :
    ‖approxErrorC0 (Real.sinhWindow β (m : ℝ))
        (Real.continuous_sinhWindow β (Nat.cast_pos.mpr (by omega))) (m := m) (by omega)
        (testFunction δ) (continuous_testFunction δ) (isBandLimited_testFunction hδ0)‖ ≤
      (4 + 9 * Real.sqrt ((m : ℝ) * (Real.pi - δ))) *
        Real.exp (-((m : ℝ) * (Real.pi - δ))) := by
  have hmain := approxerrorsinh hm hδ0 hδpi hβ (continuous_testFunction δ)
    (isBandLimited_testFunction hδ0)
  rwa [norm_toLp_testFunction hδ0 (lt_pi_of_le_sub_one_div_mul_pi hm hδpi).le, mul_one] at hmain

/-- Non-vacuity check: all hypotheses of `approxerrorsinh` and `sinh_testFunction_error_le` hold
simultaneously on `m = 2`, `δ = π / 4`, `β = 2 * (π - π / 4)`, and the nonzero function
`testFunction (π / 4)`. -/
theorem nonvacuity_approxerrorsinh :
    ∃ (m : ℕ) (δ β : ℝ) (f : ℝ → ℂ) (hf_bl : IsBandLimited δ f),
      2 ≤ m ∧ 0 < δ ∧ δ ≤ ((m : ℝ) - 1) / (m : ℝ) * Real.pi ∧
        β = (m : ℝ) * (Real.pi - δ) ∧ Continuous f ∧ f ≠ 0 ∧
        ‖hf_bl.memLp_two.toLp f‖ = 1 := by
  have hδ0 : 0 < Real.pi / 4 := by positivity
  have hδpi : Real.pi / 4 ≤ ((2 : ℕ) - 1 : ℝ) / (2 : ℕ) * Real.pi := by
    norm_num; linarith [Real.pi_pos]
  refine ⟨2, Real.pi / 4, (2 : ℝ) * (Real.pi - Real.pi / 4), testFunction (Real.pi / 4),
    isBandLimited_testFunction hδ0, le_rfl, hδ0, hδpi, rfl, continuous_testFunction _, ?_,
    norm_toLp_testFunction hδ0 (by linarith [Real.pi_pos])⟩
  intro hzero
  have h1 := norm_toLp_testFunction hδ0 (by linarith [Real.pi_pos])
  have h0 : (isBandLimited_testFunction hδ0).memLp_two.toLp (testFunction (Real.pi / 4)) = 0 :=
    ((isBandLimited_testFunction hδ0).memLp_two.toLp_congr MemLp.zero
      (.of_forall fun t ↦ congrFun hzero t)).trans (MemLp.toLp_zero _)
  rw [h0, norm_zero] at h1; norm_num at h1

end Papers.arxiv_2407_16401
