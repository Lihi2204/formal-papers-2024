module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg

/-!
# Hankel Asymptotics and Laplace Remainder Bounds for `J_0`

Formalization of the `J_0` Hankel asymptotic decomposition, large-argument `O(r^{-3/2})` remainder
bound, repaired global Laplace-integral bound on `(0, ∞)`, and counterexample refuting the `1 / t`
tail integrand (`bg.tex`, `\label{lem:Jasym}` and `\label{eqn:J0asym}`--`\label{eqn:J0errorlarger}`)
from Acosta Babb, *A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of
order zero* (`arXiv:2410.17681v1`).

## Main declarations

* `Papers.arxiv_2410_17681.besselJRemainder0`,
  `Papers.arxiv_2410_17681.besselJRemainder0_def`,
  `Papers.arxiv_2410_17681.besselJ_zero_eq_cos_add_remainder`:
  asymptotic remainder `R(r) = J_0(r) - √(2 / π) cos(r - π / 4) / √r`.
* `Papers.arxiv_2410_17681.exists_abs_besselJRemainder0_le_rpow`:
  large-argument bound `|R(r)| ≤ C * r ^ (-3 / 2)` for `r ≥ 1`.
* `Papers.arxiv_2410_17681.exists_abs_besselJRemainder0_le_integral`:
  repaired global Laplace-integral bound on `(0, ∞)` with tail integrand `exp (-r * t) / sqrt t`.
* `Papers.arxiv_2410_17681.not_exists_abs_besselJRemainder0_le_integral_div`:
  counterexample refuting the source's `1 / t` tail integrand near `r = 0`.

## Source correspondence

* `bg.tex`:
  - `\label{lem:Jasym}`, `\label{eqn:J0asym}`:
    `Papers.arxiv_2410_17681.besselJRemainder0*`,
    `Papers.arxiv_2410_17681.besselJ_zero_eq_cos_add_remainder`.
  - `\label{eqn:J0err}`:
    `Papers.arxiv_2410_17681.exists_abs_besselJRemainder0_le_integral` (repaired) and
    `Papers.arxiv_2410_17681.not_exists_abs_besselJRemainder0_le_integral_div` (refutation of
    the `1 / t` tail).
  - `\label{eqn:J0errorlarger}`:
    `Papers.arxiv_2410_17681.exists_abs_besselJRemainder0_le_rpow`.

## Formalization Notes

* In `\label{eqn:J0asym}` (`bg.tex` line 8), `x` is printed in place of `r`; formalized in `r`.
* In `\label{eqn:J0err}` (`bg.tex` lines 12--13), `\int_2^\infty e^{-r t}/t dt` grows as
  `\log(1/r)` as `r → 0+` while `|R(r)| ~ (\pi r)^{-1/2}`, refuting a uniform constant on `r > 0`
  (`Papers.arxiv_2410_17681.not_exists_abs_besselJRemainder0_le_integral_div`). Repaired with
  `t^{-1/2}` in `Papers.arxiv_2410_17681.exists_abs_besselJRemainder0_le_integral`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### Asymptotics and Laplace remainder bounds for `J_0` -/

/-- Asymptotic remainder `R(r) = J_0(r) - √(2 / π) cos(r - π / 4) / √r` for `J_0`. -/
def besselJRemainder0 (r : ℝ) : ℝ :=
  besselJ 0 r - sqrt (2 / π) * cos (r - π / 4) / sqrt r

/-- Unfolding formula for `Papers.arxiv_2410_17681.besselJRemainder0`. -/
lemma besselJRemainder0_def (r : ℝ) :
    besselJRemainder0 r = besselJ 0 r - sqrt (2 / π) * cos (r - π / 4) / sqrt r := by
  rfl

/-- Asymptotic decomposition `J_0(r) = √(2 / π) cos(r - π / 4) / √r + R(r)`. -/
theorem besselJ_zero_eq_cos_add_remainder (r : ℝ) :
    besselJ 0 r = sqrt (2 / π) * cos (r - π / 4) / sqrt r + besselJRemainder0 r := by
  rw [besselJRemainder0_def]; ring

private lemma hankelCosApprox_zero_one (r : ℝ) :
    hankelCosApprox 0 1 r = sqrt (2 / π) * cos (r - π / 4) / sqrt r +
      sqrt (2 / π) * sin (r - π / 4) / (8 * r * sqrt r) := by
  rw [hankelCosApprox_def, hankelPhase_def, hankelEvenPoly_def, hankelOddPoly_def,
    Finset.sum_range_one, Finset.sum_range_one]
  simp only [zero_mul, mul_zero, pow_zero, hankelCoeff_zero, one_mul, inv_one,
    mul_one, zero_add, pow_one, hankelCoeff_one, zero_pow two_ne_zero, zero_div, sub_zero]
  rw [show 2 / (π * r) = (2 / π) / r by ring, sqrt_div (by positivity)]; ring

/-- Large-argument remainder bound: there exists `C > 0` such that
`|R(r)| ≤ C * r ^ (-3 / 2)` for all `r ≥ 1`. -/
theorem exists_abs_besselJRemainder0_le_rpow :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → |besselJRemainder0 r| ≤ C * r ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, _, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le (ν := 0) (by norm_num) 1
  refine ⟨C₁ + sqrt (2 / π) / 8, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have htri : |besselJRemainder0 r| ≤
      |besselJ 0 r - hankelCosApprox 0 1 r| +
        |sqrt (2 / π) * sin (r - π / 4) / (8 * r * sqrt r)| := by
    rw [besselJRemainder0_def, hankelCosApprox_zero_one r,
      show besselJ 0 r - sqrt (2 / π) * cos (r - π / 4) / sqrt r =
        (besselJ 0 r - (sqrt (2 / π) * cos (r - π / 4) / sqrt r +
          sqrt (2 / π) * sin (r - π / 4) / (8 * r * sqrt r))) +
          sqrt (2 / π) * sin (r - π / 4) / (8 * r * sqrt r) by ring]
    exact abs_add_le _ _
  have hr32 : (r * sqrt r)⁻¹ = r ^ (-(3 / 2 : ℝ)) := by
    rw [rpow_neg hr0.le, sqrt_eq_rpow]
    nth_rw 1 [← rpow_one r]; rw [← rpow_add hr0, show (1 : ℝ) + 1 / 2 = 3 / 2 by ring]
  have h1 : |besselJ 0 r - hankelCosApprox 0 1 r| ≤ C₁ * r ^ (-(3 / 2 : ℝ)) := by
    have h0 := hbd r hr; norm_num at h0
    exact h0.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hr (by norm_num)) (by assumption))
  have h2 : |sqrt (2 / π) * sin (r - π / 4) / (8 * r * sqrt r)| ≤
      (sqrt (2 / π) / 8) * r ^ (-(3 / 2 : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_of_pos (by positivity : 0 < 8 * r * sqrt r),
      show sqrt (2 / π) * |sin (r - π / 4)| / (8 * r * sqrt r) =
        (sqrt (2 / π) / 8) * |sin (r - π / 4)| * (r * sqrt r)⁻¹ by ring, hr32]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)) (rpow_nonneg hr0.le _)
  linarith

private lemma norm_one_add_I_mul_cpow_neg_le (s : ℝ) {p : ℝ} (hp : p ≤ 0) :
    ‖(1 + Complex.I * (s : ℂ)) ^ (p : ℂ)‖ ≤ 1 := by
  have hw_re : (1 + Complex.I * (s : ℂ)).re = 1 := by simp
  have hw_ne : 1 + Complex.I * (s : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hw_re; norm_num at hw_re
  have h1 : 1 ≤ ‖1 + Complex.I * (s : ℂ)‖ := by
    simpa [hw_re] using Complex.abs_re_le_norm (1 + Complex.I * (s : ℂ))
  rw [Complex.norm_cpow_of_ne_zero hw_ne, Complex.ofReal_im, mul_zero, exp_zero, div_one,
    Complex.ofReal_re]
  exact rpow_le_one_of_one_le_of_nonpos h1 hp

private lemma norm_one_add_I_mul_cpow_neg_half_sub_one_le {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 + Complex.I * (s : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖ ≤ s / 2 := by
  let φ : ℝ → ℂ := fun t ↦ (1 + Complex.I * (t : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivWithinAt φ
      (((-(1 / 2 : ℝ) : ℝ) : ℂ) *
        (1 + Complex.I * (t : ℂ)) ^ ((-(3 / 2 : ℝ) : ℝ) : ℂ) * Complex.I)
      (Icc 0 s) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + Complex.I * (y : ℂ)) Complex.I t :=
      (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_add 1).congr_deriv
        (by simp)
    have hslit : 1 + Complex.I * (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hcp := ((hasDerivAt_id (1 + Complex.I * (t : ℂ))).cpow_const
      (c := ((-(1 / 2 : ℝ) : ℝ) : ℂ)) hslit).comp t hlin
    refine (hcp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv ?_).hasDerivWithinAt
    rw [id_eq, show ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1 = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
    ring
  have hnorm_deriv : ∀ t ∈ Ico (0 : ℝ) s,
      ‖((-(1 / 2 : ℝ) : ℝ) : ℂ) *
        (1 + Complex.I * (t : ℂ)) ^ ((-(3 / 2 : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ 1 / 2 :=
    fun t _ ↦ by
      have hcp := norm_one_add_I_mul_cpow_neg_le t (p := -(3 / 2 : ℝ)) (by norm_num)
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hnorm_deriv s ⟨hs, le_rfl⟩
  have h0 : φ 0 = 1 := by simp [φ]
  rw [h0, sub_zero] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma integrableOn_exp_neg_mul_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ exp (-r * t) * t ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
  have hgam : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    (GammaIntegral_convergent (s := (1 / 2 : ℝ)) (by norm_num)).congr_fun
      (fun u _ ↦ by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]) measurableSet_Ioi
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (f := fun u : ℝ ↦ exp (-u) * u ^ (-(1 / 2 : ℝ))) 0 hr).mpr (by simpa using hgam)
  refine IntegrableOn.congr_fun (hcomp.const_mul (r ^ (1 / 2 : ℝ))) (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  rw [mul_rpow hr.le ht.le, ← mul_assoc, mul_comm (r ^ (1 / 2 : ℝ)), mul_assoc,
    ← mul_assoc (r ^ (1 / 2 : ℝ)), ← rpow_add hr, add_neg_cancel, rpow_zero, one_mul, neg_mul]

private lemma integrableOn_exp_neg_div_sqrt_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ exp (-r * t) / sqrt t) (Ioi 2) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 2).div_const (sqrt 2)).mono' ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) continuous_sqrt.continuousOn
      fun t (ht : 2 < t) ↦ (sqrt_pos.mpr (by linarith)).ne').aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
    rw [norm_eq_abs, abs_div, abs_of_pos (exp_pos _), abs_of_pos (sqrt_pos.mpr (by linarith))]
    exact div_le_div_of_nonneg_left (exp_pos _).le (sqrt_pos.mpr zero_lt_two) (sqrt_le_sqrt ht.le)

/-- Repaired Laplace-integral remainder bound: there exists `C > 0` such that
for all `r > 0`,
`|R(r)| ≤ C * (∫ t in 0..2, exp (-r * t) * sqrt t + ∫ t in Ioi 2, exp (-r * t) / sqrt t)`. -/
theorem exists_abs_besselJRemainder0_le_integral :
    ∃ C > 0, ∀ r : ℝ, 0 < r →
      |besselJRemainder0 r| ≤
        C * ((∫ t in (0 : ℝ)..2, exp (-r * t) * sqrt t) +
          (∫ t in Ioi (2 : ℝ), exp (-r * t) / sqrt t)) := by
  refine ⟨2 * sqrt 2 / π, by positivity, fun r hr ↦ ?_⟩
  have hr_sqrt_ne : sqrt r ≠ 0 := (sqrt_pos.mpr hr).ne'
  have hpi_sqrt_ne : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hrem_eq : besselJRemainder0 r = sqrt (2 / (π * r)) *
      (Complex.exp (Complex.I * (hankelPhase 0 r : ℂ)) *
        (Complex.hankelAmplitude 0 r - 1)).re := by
    rw [besselJRemainder0_def, besselJ_eq_sqrt_mul_re_hankelAmplitude (ν := 0) (by norm_num) hr,
      hankelPhase_def, zero_mul, zero_div, sub_zero,
      show 2 / (π * r) = (2 / π) / r by ring, sqrt_div (by positivity),
      mul_sub, mul_one, Complex.sub_re,
      show Complex.I * ((r - π / 4 : ℝ) : ℂ) = ((r - π / 4 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
    ring
  have hrem_norm :
      |besselJRemainder0 r| ≤ sqrt (2 / (π * r)) * ‖Complex.hankelAmplitude 0 r - 1‖ := by
    rw [hrem_eq, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    calc |(Complex.exp (Complex.I * (hankelPhase 0 r : ℂ)) *
            (Complex.hankelAmplitude 0 r - 1)).re|
        ≤ ‖Complex.exp (Complex.I * (hankelPhase 0 r : ℂ)) *
            (Complex.hankelAmplitude 0 r - 1)‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.hankelAmplitude 0 r - 1‖ := by
          rw [norm_mul, Complex.norm_exp, show (Complex.I * (hankelPhase 0 r : ℂ)).re = 0 by simp,
            exp_zero, one_mul]
  have hgam_eq : ∫ u in Ioi (0 : ℝ), (exp (-u) : ℂ) * ((u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2)) =
      (sqrt π : ℂ) := by
    have hR : ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (-(1 / 2 : ℝ)) = sqrt π := by
      have h1 := (Gamma_eq_integral (s := (1 / 2 : ℝ)) (by norm_num)).symm
      rw [Gamma_one_half_eq] at h1
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans h1
      rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by ring]
    have hcongr : ∫ u in Ioi (0 : ℝ), (exp (-u) : ℂ) * ((u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2)) =
        ∫ u in Ioi (0 : ℝ), ((exp (-u) * u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        rw [Complex.ofReal_mul, show (((0 : ℝ) : ℂ) - 1 / 2) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_cpow hu.le]
    rw [hcongr, integral_complex_ofReal, hR]
  have hgam_int : IntegrableOn
      (fun u : ℝ ↦ (exp (-u) : ℂ) * ((u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2))) (Ioi 0) := by
    have hR' : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_neg_half zero_lt_one).congr_fun
        (fun u _ ↦ by dsimp only; rw [neg_one_mul]) measurableSet_Ioi
    refine IntegrableOn.congr_fun (hR'.ofReal (𝕜 := ℂ)) (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul,
      show (((0 : ℝ) : ℂ) - 1 / 2) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hu.le]
  have hA_int := Complex.hankelAmplitudeIntegrable_of_pos (ν := 0) (by norm_num) hr
  rw [Complex.hankelAmplitudeIntegrable_def] at hA_int
  have hA_sub : Complex.hankelAmplitude 0 r - 1 = (sqrt π : ℂ)⁻¹ *
      ∫ u in Ioi (0 : ℝ), (exp (-u) : ℂ) * ((u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2)) *
        ((1 + Complex.I * (u : ℂ) / (2 * (r : ℂ))) ^ (((0 : ℝ) : ℂ) - 1 / 2) - 1) := by
    rw [Complex.hankelAmplitude_def,
      show ((0 : ℝ) : ℂ) + 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Gamma_one_half_eq]
    have hsub_fn : (fun u : ℝ ↦ (exp (-u) : ℂ) * ((u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2)) *
        ((1 + Complex.I * (u : ℂ) / (2 * (r : ℂ))) ^ (((0 : ℝ) : ℂ) - 1 / 2) - 1)) =
        fun u ↦ (exp (-u) : ℂ) * ((u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2)) *
          (1 + Complex.I * (u : ℂ) / (2 * (r : ℂ))) ^ (((0 : ℝ) : ℂ) - 1 / 2) -
          (exp (-u) : ℂ) * ((u : ℂ) ^ (((0 : ℝ) : ℂ) - 1 / 2)) := by ext u; ring
    rw [hsub_fn, integral_sub hA_int hgam_int, mul_sub, hgam_eq, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr hpi_sqrt_ne)]
  have hA_norm : ‖Complex.hankelAmplitude 0 r - 1‖ ≤ (sqrt π)⁻¹ *
      ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (-(1 / 2 : ℝ)) *
        ‖(1 + Complex.I * ((u / (2 * r) : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖ := by
    rw [hA_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sqrt_pos.mpr pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sqrt_nonneg π))
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
      fun u (hu : 0 < u) ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      show (((0 : ℝ) : ℂ) - 1 / 2) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hu.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (rpow_pos_of_pos hu _),
      show 1 + Complex.I * (u : ℂ) / (2 * (r : ℂ)) =
        1 + Complex.I * ((u / (2 * r) : ℝ) : ℂ) by push_cast; ring]
  let g_ker : ℝ → ℝ := fun t ↦ exp (-r * t) * t ^ (-(1 / 2 : ℝ)) *
    ‖(1 + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖
  have hchg : ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (-(1 / 2 : ℝ)) *
      ‖(1 + Complex.I * ((u / (2 * r) : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖ =
      sqrt r * ∫ t in Ioi (0 : ℝ), g_ker t := by
    have hsc := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ exp (-u) * u ^ (-(1 / 2 : ℝ)) *
        ‖(1 + Complex.I * ((u / (2 * r) : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖) 0 hr
    rw [mul_zero, smul_eq_mul] at hsc
    have hmul := congrArg (r * ·) hsc
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hmul
    rw [← hmul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g_ker]
    rw [mul_rpow hr.le ht.le, show r * t / (2 * r) = t / 2 by field_simp [hr.ne'],
      show -(r * t) = -r * t by ring]
    have hr12 : r * r ^ (-(1 / 2 : ℝ)) = sqrt r := by
      rw [sqrt_eq_rpow]; nth_rw 1 [← rpow_one r]; rw [← rpow_add hr]; norm_num
    linear_combination exp (-r * t) * t ^ (-(1 / 2 : ℝ)) *
      ‖(1 + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖ * hr12
  have hint_t : IntegrableOn g_ker (Ioi 0) := by
    have hc_cpow : Continuous fun t : ℝ ↦
        ‖(1 + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖ :=
      ((Continuous.cpow (by fun_prop) continuous_const fun _ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))).sub continuous_const).norm
    have hcont : ContinuousOn g_ker (Ioi 0) :=
      (ContinuousOn.mul (by fun_prop)
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')).mul
        hc_cpow.continuousOn
    refine ((integrableOn_exp_neg_mul_rpow_neg_half hr).const_mul 2).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h2 : ‖(1 + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_one]; linarith [norm_one_add_I_mul_cpow_neg_le (t / 2)
          (p := -(1 / 2 : ℝ)) (by norm_num)])
    dsimp only [g_ker]
    rw [norm_of_nonneg (by positivity)]
    nlinarith [show 0 ≤ exp (-r * t) * t ^ (-(1 / 2 : ℝ)) by positivity]
  have hsplit : ∫ t in Ioi (0 : ℝ), g_ker t =
      (∫ t in Ioc (0 : ℝ) 2, g_ker t) + ∫ t in Ioi (2 : ℝ), g_ker t := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_t.mono_set Ioc_subset_Ioi_self) (hint_t.mono_set (Ioi_subset_Ioi (by norm_num))),
      Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have hpart1 : ∫ t in Ioc (0 : ℝ) 2, g_ker t ≤ 2 * ∫ t in (0 : ℝ)..2, exp (-r * t) * sqrt t := by
    have hint_sqrt : IntegrableOn (fun t : ℝ ↦ exp (-r * t) * sqrt t) (Ioc 0 2) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ exp (-r * t) * sqrt t).continuousOn.integrableOn_Icc
        ).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_const_mul]
    refine setIntegral_mono_on (hint_t.mono_set Ioc_subset_Ioi_self) (hint_sqrt.const_mul 2)
      measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hmvt := norm_one_add_I_mul_cpow_neg_half_sub_one_le (s := t / 2) (by linarith)
    have ht_sqrt : t ^ (-(1 / 2 : ℝ)) * t = sqrt t := by
      rw [sqrt_eq_rpow]; nth_rw 2 [← rpow_one t]; rw [← rpow_add ht0]; norm_num
    dsimp only [g_ker]
    have h1 := mul_le_mul_of_nonneg_left hmvt
      (by positivity : 0 ≤ exp (-r * t) * t ^ (-(1 / 2 : ℝ)))
    have h2 : exp (-r * t) * t ^ (-(1 / 2 : ℝ)) * (t / 2 / 2) =
        (1 / 4) * (exp (-r * t) * sqrt t) := by
      rw [show exp (-r * t) * t ^ (-(1 / 2 : ℝ)) * (t / 2 / 2) =
        (1 / 4) * (exp (-r * t) * (t ^ (-(1 / 2 : ℝ)) * t)) by ring, ht_sqrt]
    linarith [show 0 ≤ exp (-r * t) * sqrt t by positivity]
  have hpart2 : ∫ t in Ioi (2 : ℝ), g_ker t ≤ 2 * ∫ t in Ioi (2 : ℝ), exp (-r * t) / sqrt t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_t.mono_set (Ioi_subset_Ioi (by norm_num)))
      ((integrableOn_exp_neg_div_sqrt_Ioi hr).const_mul 2) measurableSet_Ioi
      fun t (ht : 2 < t) ↦ ?_
    have ht0 : 0 < t := by linarith
    have h2 : ‖(1 + Complex.I * ((t / 2 : ℝ) : ℂ)) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) - 1‖ ≤ 2 := by
      have h1 := norm_one_add_I_mul_cpow_neg_le (t / 2) (p := -(1 / 2 : ℝ)) (by norm_num)
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    dsimp only [g_ker]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (by rw [rpow_neg ht0.le, sqrt_eq_rpow, div_eq_mul_inv]; ring)
  have hpref : sqrt (2 / (π * r)) * ((sqrt π)⁻¹ * sqrt r) = sqrt 2 / π := by
    rw [sqrt_div zero_le_two, sqrt_mul pi_pos.le]; field_simp [hpi_sqrt_ne, hr_sqrt_ne]
    rw [sq_sqrt pi_pos.le]
  set S_tot : ℝ := (∫ t in (0 : ℝ)..2, exp (-r * t) * sqrt t) +
    (∫ t in Ioi (2 : ℝ), exp (-r * t) / sqrt t)
  calc |besselJRemainder0 r|
      ≤ sqrt (2 / (π * r)) * ‖Complex.hankelAmplitude 0 r - 1‖ := hrem_norm
    _ ≤ sqrt (2 / (π * r)) * ((sqrt π)⁻¹ * (sqrt r * (2 * S_tot))) := by
        refine mul_le_mul_of_nonneg_left (hA_norm.trans <| mul_le_mul_of_nonneg_left ?_
          (inv_nonneg.mpr (sqrt_nonneg π))) (sqrt_nonneg _)
        rw [hchg, hsplit]; refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg r)
        dsimp only [S_tot]; linarith
    _ = 2 * sqrt 2 / π * S_tot := by linear_combination 2 * S_tot * hpref

private lemma integrableOn_exp_neg_div_Ioi {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ exp (-s * x) / x) (Ioi a) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) a).const_mul a⁻¹).mono' ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) continuousOn_id
      fun x hx ↦ (ha.trans hx).ne').aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : a < x)
    rw [norm_eq_abs, abs_div, abs_of_pos (exp_pos _), abs_of_pos (ha.trans hx), div_eq_mul_inv,
      mul_comm a⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hx.le) (exp_pos _).le

/-- Counterexample refuting the `1 / t` tail integrand in `\label{eqn:J0err}` (`bg.tex` lines
12--13): as `r → 0+`, `|R(r)| ~ (π r)^{-1/2}` while `\int_0^2 e^{-rt}\sqrt{t}\,dt +
\int_2^\infty e^{-rt}/t\,dt = O(\log(1/r))`, so no constant `C` bounds `|R(r)|` uniformly on
`r > 0`. -/
theorem not_exists_abs_besselJRemainder0_le_integral_div :
    ¬ ∃ C : ℝ, ∀ r : ℝ, 0 < r →
      |besselJRemainder0 r| ≤
        C * ((∫ t in (0 : ℝ)..2, exp (-r * t) * sqrt t) +
          (∫ t in Ioi (2 : ℝ), exp (-r * t) / t)) := by
  rintro ⟨C, hC⟩
  have hlim_lhs : Tendsto (fun r : ℝ ↦ sqrt r * |besselJRemainder0 r|) (𝓝[>] 0)
      (𝓝 (1 / sqrt π)) := by
    have hcont : Continuous fun r : ℝ ↦ |sqrt r * besselJ 0 r - sqrt (2 / π) * cos (r - π / 4)| :=
      ((continuous_sqrt.mul (by simpa using continuous_besselJ_natCast 0)).sub
        (continuous_const.mul (continuous_cos.comp (continuous_id.sub continuous_const)))).abs
    have h0 : |sqrt 0 * besselJ 0 0 - sqrt (2 / π) * cos (0 - π / 4)| = 1 / sqrt π := by
      rw [sqrt_zero, zero_mul, zero_sub, abs_neg, zero_sub, cos_neg, cos_pi_div_four,
        sqrt_div zero_le_two, abs_of_nonneg (by positivity)]
      field_simp [(sqrt_pos.mpr zero_lt_two).ne']; rw [sq_sqrt zero_le_two]
    have hlim0 : Tendsto
        (fun r : ℝ ↦ |sqrt r * besselJ 0 r - sqrt (2 / π) * cos (r - π / 4)|) (𝓝[>] 0)
        (𝓝 (1 / sqrt π)) := by
      rw [← h0]; exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim0.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    dsimp only
    have h1 : sqrt r * besselJ 0 r - sqrt (2 / π) * cos (r - π / 4) =
        sqrt r * besselJRemainder0 r := by
      rw [besselJRemainder0_def]; field_simp [(sqrt_pos.mpr hr).ne']
    rw [h1, abs_mul, abs_of_pos (sqrt_pos.mpr hr)]
  have hbound_small : ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      sqrt r * |besselJRemainder0 r| ≤
        max C 0 * (sqrt r * (2 * sqrt 2 + 1) + 4 * r ^ (1 / 4 : ℝ)) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have h2r : 0 < 2 * r := by positivity
    have h2r1 : 2 * r < 1 := by linarith [hr.2]
    have hI1_nn : 0 ≤ ∫ t in (0 : ℝ)..2, exp (-r * t) * sqrt t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ by positivity
    have hI1_le : ∫ t in (0 : ℝ)..2, exp (-r * t) * sqrt t ≤ 2 * sqrt 2 := by
      have hcont : Continuous fun t : ℝ ↦ exp (-r * t) * sqrt t := by fun_prop
      refine (intervalIntegral.integral_mono_on (μ := volume) (g := fun _ : ℝ ↦ sqrt 2)
        (by norm_num) (hcont.intervalIntegrable 0 2) intervalIntegrable_const fun t ht ↦ ?_
        ).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
      nlinarith [exp_le_one_iff.mpr (by nlinarith [ht.1] : -r * t ≤ 0),
        sqrt_le_sqrt ht.2, exp_pos (-r * t), sqrt_nonneg t]
    have hint_u : IntegrableOn (fun u : ℝ ↦ exp (-u) / u) (Ioi (2 * r)) := by
      simpa only [neg_one_mul] using integrableOn_exp_neg_div_Ioi zero_lt_one h2r
    have hint_1 : IntegrableOn (fun u : ℝ ↦ exp (-u) / u) (Ioi 1) := by
      simpa only [neg_one_mul] using integrableOn_exp_neg_div_Ioi zero_lt_one zero_lt_one
    have hI2_eq : ∫ t in Ioi (2 : ℝ), exp (-r * t) / t = ∫ u in Ioi (2 * r), exp (-u) / u := by
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ exp (-u) / u) 2 hr0
      rw [smul_eq_mul, mul_comm r 2] at hsc
      have hmul := congrArg (r * ·) hsc
      rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul] at hmul
      rw [← hmul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]; field_simp [hr0.ne']
    have hI2_nn : 0 ≤ ∫ t in Ioi (2 : ℝ), exp (-r * t) / t :=
      setIntegral_nonneg measurableSet_Ioi fun _ (ht : 2 < _) ↦
        div_nonneg (exp_pos _).le (by linarith)
    have hI2_le : ∫ t in Ioi (2 : ℝ), exp (-r * t) / t ≤ log (1 / (2 * r)) + 1 := by
      rw [hI2_eq, ← Ioc_union_Ioi_eq_Ioi h2r1.le, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint_u.mono_set Ioc_subset_Ioi_self) hint_1]
      have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc (2 * r) 1) :=
        (ContinuousOn.inv₀ continuousOn_id fun u (hu : u ∈ Icc (2 * r) 1) ↦
          (h2r.trans_le hu.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hA : ∫ u in Ioc (2 * r) 1, exp (-u) / u ≤ log (1 / (2 * r)) :=
        (setIntegral_mono_on (hint_u.mono_set Ioc_subset_Ioi_self) hinv_int measurableSet_Ioc
          fun u hu ↦ by
            rw [div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr (h2r.trans hu.1).le)
              (exp_le_one_iff.mpr (by linarith [h2r.trans hu.1]))).trans_eq <| by
          rw [← intervalIntegral.integral_of_le h2r1.le, integral_inv_of_pos h2r zero_lt_one,
            one_div]
      have hB : ∫ u in Ioi (1 : ℝ), exp (-u) / u ≤ 1 := by
        have hmono := setIntegral_mono_on hint_1
          (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1) measurableSet_Ioi
          fun u (hu : 1 < u) ↦ by rw [neg_one_mul]; exact div_le_self (exp_pos _).le hu.le
        have hexp1 : ∫ u in Ioi (1 : ℝ), exp (-1 * u) = exp (-1) := by
          rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1]; ring_nf
        exact hmono.trans (hexp1.trans_le (exp_le_one_iff.mpr (by norm_num)))
      linarith
    have hlog_le : log (1 / (2 * r)) ≤ 4 * r ^ (-(1 / 4 : ℝ)) := by
      have hy0 : 0 < 1 / (2 * r) := by positivity
      have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos hy0 (1 / 4 : ℝ))
      rw [log_rpow hy0] at h1
      have hpow_le : (1 / (2 * r)) ^ (1 / 4 : ℝ) ≤ r ^ (-(1 / 4 : ℝ)) := by
        rw [one_div, inv_rpow h2r.le, ← rpow_neg h2r.le]
        exact rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num)
      linarith
    have hr_comb : sqrt r * r ^ (-(1 / 4 : ℝ)) = r ^ (1 / 4 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_add hr0]; norm_num
    have hmul1 : |besselJRemainder0 r| ≤
        max C 0 * (2 * sqrt 2 + 1 + 4 * r ^ (-(1 / 4 : ℝ))) :=
      (hC r hr0).trans <| (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg hI1_nn hI2_nn)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hmul1 (sqrt_nonneg r)).trans_eq
      (by linear_combination 4 * max C 0 * hr_comb)
  have hlim_rhs : Tendsto
      (fun r : ℝ ↦ max C 0 * (sqrt r * (2 * sqrt 2 + 1) + 4 * r ^ (1 / 4 : ℝ))) (𝓝[>] 0)
      (𝓝 0) := by
    have hc : Continuous
        fun r : ℝ ↦ max C 0 * (sqrt r * (2 * sqrt 2 + 1) + 4 * r ^ (1 / 4 : ℝ)) :=
      continuous_const.mul ((continuous_sqrt.mul continuous_const).add
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))))
    have hlim_c : Tendsto
        (fun r : ℝ ↦ max C 0 * (sqrt r * (2 * sqrt 2 + 1) + 4 * r ^ (1 / 4 : ℝ))) (𝓝[>] 0)
        (𝓝 (max C 0 * (sqrt 0 * (2 * sqrt 2 + 1) + 4 * (0 : ℝ) ^ (1 / 4 : ℝ)))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [sqrt_zero, zero_mul, zero_add, zero_rpow (by norm_num), mul_zero, mul_zero] at hlim_c
  have hle : 1 / sqrt π ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs <| by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    exact hbound_small r hr
  linarith [show (0 : ℝ) < 1 / sqrt π by positivity]

end Papers.arxiv_2410_17681
