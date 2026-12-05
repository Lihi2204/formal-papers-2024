module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Semicircle–Bessel Chebyshev Integrals

This module evaluates the semicircle Laplace and cosine integrals against `√(a^2 - x^2)` and
`x^2 √(a^2 - x^2)` in terms of the modified Bessel functions `I_1, I_2` and Bessel functions
`J_1, J_2`, supporting Section 4.1 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of
fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), under standard Lean axioms.

## Main results

* `integral_exp_mul_sqrt_sub_sq`: `∫ e^{-x t} √(a^2 - x^2) dx = (π a / t) I_1(a t)`.
* `integral_sq_mul_exp_mul_sqrt_sub_sq`: `∫ x^2 e^{-x t} √(a^2 - x^2) dx` in terms of `I_1, I_2`.
* `integral_cos_mul_sqrt_sub_sq`: `∫ cos(ξ x) √(a^2 - x^2) dx = (π a / ξ) J_1(a ξ)`.
* `integral_sq_mul_cos_mul_sqrt_sub_sq`: `∫ x^2 cos(ξ x) √(a^2 - x^2) dx` in terms of `J_1, J_2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set

/-! ## Semicircle–Bessel Chebyshev Integrals -/

private theorem intervalIntegral_even_neg_pi_to_pi {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ θ, f (-θ) = f θ) :
    (∫ θ in (-Real.pi)..Real.pi, f θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := -Real.pi) (b := 0) (c := Real.pi)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hneg : (∫ θ in (-Real.pi)..(0 : ℝ), f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hc := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) (f := f)
    rw [neg_zero, neg_neg] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun θ _ ↦ (heven θ).symm
  rw [hneg, two_mul]

private theorem integral_semicircle_subst {a : ℝ} (ha : 0 ≤ a) {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ x : ℝ, h x * Real.sqrt (a ^ 2 - x ^ 2)) =
      a ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, h (-a * Real.cos θ) * Real.sin θ ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [zero_pow (by decide : 2 ≠ 0), zero_sub,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)), mul_zero, integral_zero,
      zero_mul]
  · have hcompl : ∀ x ∉ Icc (-a) a, h x * Real.sqrt (a ^ 2 - x ^ 2) = 0 := fun x hx ↦ by
      have habs : a < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hgt)
      have hsq : a ^ 2 < x ^ 2 := by
        simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg x]) habs
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    let φ : ℝ → ℝ := fun θ ↦ -a * Real.cos θ
    let φ' : ℝ → ℝ := fun θ ↦ a * Real.sin θ
    let g : ℝ → ℝ := fun x ↦ h x * Real.sqrt (a ^ 2 - x ^ 2)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt φ (φ' θ) θ := fun θ _ ↦ by
      simpa [φ, φ', neg_mul] using ((Real.hasDerivAt_cos θ).const_mul (-a))
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
      hderiv (by fun_prop : Continuous φ').continuousOn (by fun_prop : Continuous g)
    have h0 : φ 0 = -a := by simp [φ]
    have hpi : φ Real.pi = a := by simp [φ]
    rw [h0, hpi] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsqrt : Real.sqrt (a ^ 2 - (-a * Real.cos θ) ^ 2) = a * Real.sin θ := by
      have htrig : a ^ 2 - (-a * Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 := by
        calc a ^ 2 - (-a * Real.cos θ) ^ 2
            = a ^ 2 * (1 - Real.cos θ ^ 2) := by ring
          _ = a ^ 2 * Real.sin θ ^ 2 := by rw [Real.sin_sq]
          _ = (a * Real.sin θ) ^ 2 := by ring
      rw [htrig, Real.sqrt_sq (by positivity)]
    dsimp [g, φ, φ']
    rw [hsqrt]
    ring

/-- Semicircle Laplace transform in terms of `Real.besselI`:
`∫ e^{-x t} √(a^2 - x^2) dx = (π a / t) I_1(a t)` for `0 ≤ a` and `t ≠ 0`. -/
theorem integral_exp_mul_sqrt_sub_sq {a t : ℝ} (ha : 0 ≤ a) (ht : t ≠ 0) :
    (∫ x : ℝ, Real.exp (-(x * t)) * Real.sqrt (a ^ 2 - x ^ 2)) =
      (Real.pi * a / t) * Real.besselI 1 (a * t) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)), Real.besselI_zero]
  · rw [integral_semicircle_subst ha (by fun_prop)]
    have hcongr :
        (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-((-a * Real.cos θ) * t)) * Real.sin θ ^ 2) =
          (1 / 2 : ℝ) *
            ∫ θ in (0 : ℝ)..Real.pi,
              Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (2 * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hs : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
        rw [Real.cos_two_mul, Real.sin_sq]; ring
      rw [hs, show -((-a * Real.cos θ) * t) = (a * t) * Real.cos θ by ring]; ring
    have heven := intervalIntegral_even_neg_pi_to_pi
      (f := fun θ ↦ Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (2 * θ))) (by fun_prop)
      (fun θ ↦ by simp [Real.cos_neg])
    have hsplit :
        (∫ θ in (-Real.pi)..Real.pi,
            Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (2 * θ))) =
          2 * Real.pi * (Real.besselI 0 (a * t) - Real.besselI 2 (a * t)) := by
      have hsub : (fun θ ↦ Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (2 * θ))) =
          fun θ ↦ Real.exp ((a * t) * Real.cos θ) * Real.cos ((0 : ℕ) * θ) -
            Real.exp ((a * t) * Real.cos θ) * Real.cos ((2 : ℕ) * θ) := by
        ext θ; simp; ring
      rw [hsub, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        Real.integral_exp_mul_cos_mul_cos (a * t) 0,
        Real.integral_exp_mul_cos_mul_cos (a * t) 2]
      norm_num; ring
    have hat : a * t ≠ 0 := mul_ne_zero ha_pos.ne' ht
    have hbessel : Real.besselI 0 (a * t) - Real.besselI 2 (a * t) =
        2 / (a * t) * Real.besselI 1 (a * t) := by
      have hb := Real.besselI_sub_besselI 1 hat
      norm_num at hb
      exact hb
    rw [hcongr]
    have h0pi : (∫ θ in (0 : ℝ)..Real.pi,
          Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (2 * θ))) =
        Real.pi * (Real.besselI 0 (a * t) - Real.besselI 2 (a * t)) := by
      linarith [heven, hsplit]
    rw [h0pi, hbessel]
    field_simp [ha_pos.ne', ht]

/-- Second-moment semicircle Laplace transform in terms of `Real.besselI`:
`∫ x^2 e^{-x t} √(a^2 - x^2) dx = (π a^3 / t) I_1(a t) - (3 π a^2 / t^2) I_2(a t)`
for `0 ≤ a` and `t ≠ 0`. -/
theorem integral_sq_mul_exp_mul_sqrt_sub_sq {a t : ℝ} (ha : 0 ≤ a) (ht : t ≠ 0) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-(x * t)) * Real.sqrt (a ^ 2 - x ^ 2)) =
      (Real.pi * a ^ 3 / t) * Real.besselI 1 (a * t) -
        (3 * Real.pi * a ^ 2 / t ^ 2) * Real.besselI 2 (a * t) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)), Real.besselI_zero]
  · rw [integral_semicircle_subst ha (h := fun x ↦ x ^ 2 * Real.exp (-(x * t))) (by fun_prop)]
    have hcongr :
        (∫ θ in (0 : ℝ)..Real.pi,
            ((-a * Real.cos θ) ^ 2 * Real.exp (-((-a * Real.cos θ) * t))) * Real.sin θ ^ 2) =
          (a ^ 2 / 8) *
            ∫ θ in (0 : ℝ)..Real.pi,
              Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (4 * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hc4 : Real.cos θ ^ 2 * Real.sin θ ^ 2 = (1 - Real.cos (4 * θ)) / 8 := by
        have h1 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
          rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
        rw [h1, Real.cos_two_mul, Real.sin_sq]; ring
      rw [show -((-a * Real.cos θ) * t) = (a * t) * Real.cos θ by ring]
      calc ((-a * Real.cos θ) ^ 2 * Real.exp ((a * t) * Real.cos θ)) * Real.sin θ ^ 2
          = a ^ 2 * Real.exp ((a * t) * Real.cos θ) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) := by ring
        _ = (a ^ 2 / 8) * (Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (4 * θ))) := by
            rw [hc4]; ring
    have heven := intervalIntegral_even_neg_pi_to_pi
      (f := fun θ ↦ Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (4 * θ))) (by fun_prop)
      (fun θ ↦ by simp [Real.cos_neg])
    have hsplit :
        (∫ θ in (-Real.pi)..Real.pi,
            Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (4 * θ))) =
          2 * Real.pi * (Real.besselI 0 (a * t) - Real.besselI 4 (a * t)) := by
      have hsub : (fun θ ↦ Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (4 * θ))) =
          fun θ ↦ Real.exp ((a * t) * Real.cos θ) * Real.cos ((0 : ℕ) * θ) -
            Real.exp ((a * t) * Real.cos θ) * Real.cos ((4 : ℕ) * θ) := by
        ext θ; simp; ring
      rw [hsub, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        Real.integral_exp_mul_cos_mul_cos (a * t) 0,
        Real.integral_exp_mul_cos_mul_cos (a * t) 4]
      norm_num; ring
    have hat : a * t ≠ 0 := mul_ne_zero ha_pos.ne' ht
    have hb1 : Real.besselI 0 (a * t) - Real.besselI 2 (a * t) =
        2 / (a * t) * Real.besselI 1 (a * t) := by
      have hb := Real.besselI_sub_besselI 1 hat
      norm_num at hb
      exact hb
    have hb2 : Real.besselI 1 (a * t) - Real.besselI 3 (a * t) =
        4 / (a * t) * Real.besselI 2 (a * t) := by
      simpa [ (by norm_num : (2 : ℝ) - 1 = 1), (by norm_num : (2 : ℝ) + 1 = 3),
        (by norm_num : (2 : ℝ) * 2 = 4) ] using Real.besselI_sub_besselI 2 hat
    have hb3 : Real.besselI 2 (a * t) - Real.besselI 4 (a * t) =
        6 / (a * t) * Real.besselI 3 (a * t) := by
      simpa [ (by norm_num : (3 : ℝ) - 1 = 2), (by norm_num : (3 : ℝ) + 1 = 4),
        (by norm_num : (2 : ℝ) * 3 = 6) ] using Real.besselI_sub_besselI 3 hat
    have hb04 : Real.besselI 0 (a * t) - Real.besselI 4 (a * t) =
        (8 / (a * t)) * Real.besselI 1 (a * t) -
          (24 / (a * t) ^ 2) * Real.besselI 2 (a * t) := by
      have hi3 : Real.besselI 3 (a * t) =
          Real.besselI 1 (a * t) - (4 / (a * t)) * Real.besselI 2 (a * t) := by linarith [hb2]
      calc Real.besselI 0 (a * t) - Real.besselI 4 (a * t)
          = (Real.besselI 0 (a * t) - Real.besselI 2 (a * t)) +
              (Real.besselI 2 (a * t) - Real.besselI 4 (a * t)) := by ring
        _ = 2 / (a * t) * Real.besselI 1 (a * t) +
              6 / (a * t) * (Real.besselI 1 (a * t) -
                (4 / (a * t)) * Real.besselI 2 (a * t)) := by rw [hb1, hb3, hi3]
        _ = (8 / (a * t)) * Real.besselI 1 (a * t) -
              (24 / (a * t) ^ 2) * Real.besselI 2 (a * t) := by field_simp [hat]; ring
    have h0pi : (∫ θ in (0 : ℝ)..Real.pi,
          Real.exp ((a * t) * Real.cos θ) * (1 - Real.cos (4 * θ))) =
        Real.pi * (Real.besselI 0 (a * t) - Real.besselI 4 (a * t)) := by
      linarith [heven, hsplit]
    rw [hcongr, h0pi, hb04]
    field_simp [ha_pos.ne', ht]
    ring

private theorem integral_cos_mul_cos_jacobiAnger (k : ℕ) (z : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, Real.cos ((2 * k : ℕ) * θ) * Real.cos (z * Real.cos θ)) =
      2 * Real.pi * (-1 : ℝ) ^ k * Real.besselJ ((2 * k : ℕ) : ℝ) z := by
  have hja := congrArg Complex.re (Real.integral_jacobiAnger_neg_pi_to_pi (2 * k) z)
  have hlhs :
      (∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((2 * k : ℕ) : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (z : ℂ) * (Real.cos θ : ℂ))).re =
        ∫ θ in (-Real.pi)..Real.pi,
          (Real.cos ((2 * k : ℕ) * θ) * Real.cos (z * Real.cos θ) -
            Real.sin ((2 * k : ℕ) * θ) * Real.sin (z * Real.cos θ)) := by
    rw [← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have he1 : Complex.exp (Complex.I * ((2 * k : ℕ) : ℂ) * (θ : ℂ)) =
        Complex.exp (↑(((2 * k : ℕ) : ℝ) * θ) * Complex.I) := by congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * (z : ℂ) * (Real.cos θ : ℂ)) =
        Complex.exp (↑(z * Real.cos θ) * Complex.I) := by congr 1; push_cast; ring
    rw [RCLike.re_eq_complex_re, he1, he2, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Real.cos_add]
  have hodd : (∫ θ in (-Real.pi)..Real.pi,
      Real.sin ((2 * k : ℕ) * θ) * Real.sin (z * Real.cos θ)) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (f := fun θ ↦ Real.sin ((2 * k : ℕ) * θ) * Real.sin (z * Real.cos θ))
    simp only [neg_neg, mul_neg, Real.sin_neg, Real.cos_neg, neg_mul,
      intervalIntegral.integral_neg] at h
    linarith
  have hsub := intervalIntegral.integral_sub (μ := volume) (a := -Real.pi) (b := Real.pi)
    ((by fun_prop : Continuous fun θ ↦
      Real.cos ((2 * k : ℕ) * θ) * Real.cos (z * Real.cos θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ ↦
      Real.sin ((2 * k : ℕ) * θ) * Real.sin (z * Real.cos θ)).intervalIntegrable _ _)
  have hrhs : (Complex.I ^ (2 * k)).re = (-1 : ℝ) ^ k := by
    rw [pow_mul, Complex.I_sq,
      show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hlhs, hsub, hodd, sub_zero] at hja
  simpa [hrhs] using hja

/-- Semicircle cosine transform in terms of `Real.besselJ`:
`∫ cos(ξ x) √(a^2 - x^2) dx = (π a / ξ) J_1(a ξ)` for `0 ≤ a` and `ξ ≠ 0`. -/
theorem integral_cos_mul_sqrt_sub_sq {a ξ : ℝ} (ha : 0 ≤ a) (hξ : ξ ≠ 0) :
    (∫ x : ℝ, Real.cos (ξ * x) * Real.sqrt (a ^ 2 - x ^ 2)) =
      (Real.pi * a / ξ) * Real.besselJ 1 (a * ξ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _))]
  · rw [integral_semicircle_subst ha (by fun_prop)]
    have hcongr :
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos (ξ * (-a * Real.cos θ)) * Real.sin θ ^ 2) =
          (1 / 2 : ℝ) *
            ∫ θ in (0 : ℝ)..Real.pi,
              Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (2 * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hs : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
        rw [Real.cos_two_mul, Real.sin_sq]; ring
      have hc : Real.cos (ξ * (-a * Real.cos θ)) = Real.cos ((a * ξ) * Real.cos θ) := by
        rw [show ξ * (-a * Real.cos θ) = -((a * ξ) * Real.cos θ) by ring, Real.cos_neg]
      rw [hs, hc]; ring
    have heven := intervalIntegral_even_neg_pi_to_pi
      (f := fun θ ↦ Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (2 * θ))) (by fun_prop)
      (fun θ ↦ by simp [Real.cos_neg])
    have hsplit :
        (∫ θ in (-Real.pi)..Real.pi,
            Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (2 * θ))) =
          2 * Real.pi * (Real.besselJ 0 (a * ξ) + Real.besselJ 2 (a * ξ)) := by
      have hsub : (fun θ ↦ Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (2 * θ))) =
          fun θ ↦ Real.cos ((2 * 0 : ℕ) * θ) * Real.cos ((a * ξ) * Real.cos θ) -
            Real.cos ((2 * 1 : ℕ) * θ) * Real.cos ((a * ξ) * Real.cos θ) := by
        ext θ; simp; ring
      rw [hsub, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        integral_cos_mul_cos_jacobiAnger 0 (a * ξ),
        integral_cos_mul_cos_jacobiAnger 1 (a * ξ)]
      norm_num; ring
    have haξ : a * ξ ≠ 0 := mul_ne_zero ha_pos.ne' hξ
    have hbessel : Real.besselJ 0 (a * ξ) + Real.besselJ 2 (a * ξ) =
        2 / (a * ξ) * Real.besselJ 1 (a * ξ) := by
      have h := Real.two_mul_self_mul_besselJ 1 (a * ξ)
      norm_num at h
      field_simp [haξ]
      linarith
    have h0pi : (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (2 * θ))) =
        Real.pi * (Real.besselJ 0 (a * ξ) + Real.besselJ 2 (a * ξ)) := by
      linarith [heven, hsplit]
    rw [hcongr, h0pi, hbessel]
    field_simp [ha_pos.ne', hξ]

/-- Second-moment semicircle cosine transform in terms of `Real.besselJ`:
`∫ x^2 cos(ξ x) √(a^2 - x^2) dx = (π a^3 / ξ) J_1(a ξ) - (3 π a^2 / ξ^2) J_2(a ξ)`
for `0 ≤ a` and `ξ ≠ 0`. -/
theorem integral_sq_mul_cos_mul_sqrt_sub_sq {a ξ : ℝ} (ha : 0 ≤ a) (hξ : ξ ≠ 0) :
    (∫ x : ℝ, x ^ 2 * Real.cos (ξ * x) * Real.sqrt (a ^ 2 - x ^ 2)) =
      (Real.pi * a ^ 3 / ξ) * Real.besselJ 1 (a * ξ) -
        (3 * Real.pi * a ^ 2 / ξ ^ 2) * Real.besselJ 2 (a * ξ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _))]
  · rw [integral_semicircle_subst ha (h := fun x ↦ x ^ 2 * Real.cos (ξ * x)) (by fun_prop)]
    have hcongr :
        (∫ θ in (0 : ℝ)..Real.pi,
            ((-a * Real.cos θ) ^ 2 * Real.cos (ξ * (-a * Real.cos θ))) * Real.sin θ ^ 2) =
          (a ^ 2 / 8) *
            ∫ θ in (0 : ℝ)..Real.pi,
              Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (4 * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hc4 : Real.cos θ ^ 2 * Real.sin θ ^ 2 = (1 - Real.cos (4 * θ)) / 8 := by
        have h1 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
          rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
        rw [h1, Real.cos_two_mul, Real.sin_sq]; ring
      have hc : Real.cos (ξ * (-a * Real.cos θ)) = Real.cos ((a * ξ) * Real.cos θ) := by
        rw [show ξ * (-a * Real.cos θ) = -((a * ξ) * Real.cos θ) by ring, Real.cos_neg]
      rw [hc]
      calc ((-a * Real.cos θ) ^ 2 * Real.cos ((a * ξ) * Real.cos θ)) * Real.sin θ ^ 2
          = a ^ 2 * Real.cos ((a * ξ) * Real.cos θ) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) := by ring
        _ = (a ^ 2 / 8) * (Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (4 * θ))) := by
            rw [hc4]; ring
    have heven := intervalIntegral_even_neg_pi_to_pi
      (f := fun θ ↦ Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (4 * θ))) (by fun_prop)
      (fun θ ↦ by simp [Real.cos_neg])
    have hsplit :
        (∫ θ in (-Real.pi)..Real.pi,
            Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (4 * θ))) =
          2 * Real.pi * (Real.besselJ 0 (a * ξ) - Real.besselJ 4 (a * ξ)) := by
      have hsub : (fun θ ↦ Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (4 * θ))) =
          fun θ ↦ Real.cos ((2 * 0 : ℕ) * θ) * Real.cos ((a * ξ) * Real.cos θ) -
            Real.cos ((2 * 2 : ℕ) * θ) * Real.cos ((a * ξ) * Real.cos θ) := by
        ext θ; simp; ring
      rw [hsub, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        integral_cos_mul_cos_jacobiAnger 0 (a * ξ),
        integral_cos_mul_cos_jacobiAnger 2 (a * ξ)]
      norm_num; ring
    have haξ : a * ξ ≠ 0 := mul_ne_zero ha_pos.ne' hξ
    have hj1 := Real.two_mul_self_mul_besselJ 1 (a * ξ)
    have hj2 := Real.two_mul_self_mul_besselJ 2 (a * ξ)
    have hj3 := Real.two_mul_self_mul_besselJ 3 (a * ξ)
    norm_num at hj1 hj2 hj3
    have hb04 : Real.besselJ 0 (a * ξ) - Real.besselJ 4 (a * ξ) =
        (8 / (a * ξ)) * Real.besselJ 1 (a * ξ) -
          (24 / (a * ξ) ^ 2) * Real.besselJ 2 (a * ξ) := by
      have h1 : Real.besselJ 0 (a * ξ) =
          (2 / (a * ξ)) * Real.besselJ 1 (a * ξ) - Real.besselJ 2 (a * ξ) := by
        field_simp [haξ]; linarith
      have h2 : Real.besselJ 3 (a * ξ) =
          (4 / (a * ξ)) * Real.besselJ 2 (a * ξ) - Real.besselJ 1 (a * ξ) := by
        field_simp [haξ]; linarith
      have h3 : Real.besselJ 4 (a * ξ) =
          (6 / (a * ξ)) * Real.besselJ 3 (a * ξ) - Real.besselJ 2 (a * ξ) := by
        field_simp [haξ]; linarith
      rw [h1, h3, h2]
      field_simp [haξ]; ring
    have h0pi : (∫ θ in (0 : ℝ)..Real.pi,
          Real.cos ((a * ξ) * Real.cos θ) * (1 - Real.cos (4 * θ))) =
        Real.pi * (Real.besselJ 0 (a * ξ) - Real.besselJ 4 (a * ξ)) := by
      linarith [heven, hsplit]
    rw [hcongr, h0pi, hb04]
    field_simp [ha_pos.ne', hξ]
    ring

end Papers.arxiv_2405_05056
