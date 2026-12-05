module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas G. Underwood, Fabien Paillusson,
   "One and two sample Dvoretzky-Kiefer-Wolfowitz-Massart type inequalities for differing
   underlying distributions", arXiv:2409.18087, https://arxiv.org/abs/2409.18087. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18087.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Integral Evaluations for Two-Sample DKWM-Type Bounds

This module evaluates the two-dimensional Gaussian-type integrals over `omega1` and `omega2`
appearing in Propositions 2a and 2b of Underwood–Paillusson (arXiv:2409.18087), together with
their equal-sample-size specializations `alpha1` and `alpha2`.

The core one-dimensional Gaussian integral is evaluated directly by the fundamental theorem of
calculus using an explicit antiderivative involving `TauCeti.Real.erf`, and the two-dimensional
integrals are reduced to iterated interval integrals via `MeasureTheory.integral_prod`.
All results depend only on standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_18087

/-! ### Elementary Threshold and Exponential Identities -/

private lemma exp_neg_two_mul_dkwmThreshold_sq {n : ℕ} (hn : 0 < n) :
    Real.exp (-2 * (n : ℝ) * (dkwmThreshold n) ^ 2) = 1 / 2 := by
  have hsq : -2 * (n : ℝ) * (dkwmThreshold n) ^ 2 = -Real.log 2 := by
    have h := two_mul_nat_mul_dkwmThreshold_sq hn
    linarith
  rw [hsq, Real.exp_neg, Real.exp_log zero_lt_two, one_div]

private lemma two_mul_dkwmThreshold_eq {n : ℕ} (hn : 0 < n) :
    2 * dkwmThreshold n = Real.sqrt (Real.log 4 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  calc
    2 * dkwmThreshold n
        = Real.sqrt (2 ^ 2) * Real.sqrt (Real.log 2 / (2 * (n : ℝ))) := by
          rw [dkwmThreshold_def, Real.sqrt_sq zero_le_two]
    _ = Real.sqrt (2 ^ 2 * (Real.log 2 / (2 * (n : ℝ)))) :=
          (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (Real.log 4 / (n : ℝ)) := by
          congr 1
          rw [hlog4]
          field_simp

private lemma exp_shifted_sq_eq_rpow {n m : ℕ} (hn : 0 < n) (z : ℝ) :
    Real.exp (-2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2) =
      (2 : ℝ) ^ (-(m : ℝ) / (n : ℝ)) *
        Real.exp (-2 * (m : ℝ) * z * (z - Real.sqrt (Real.log 4 / (n : ℝ)))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2c := two_mul_dkwmThreshold_eq hn
  have hsq := two_mul_nat_mul_dkwmThreshold_sq hn
  have hexp :
      -2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2 =
        Real.log 2 * (-(m : ℝ) / (n : ℝ)) +
          -2 * (m : ℝ) * z * (z - Real.sqrt (Real.log 4 / (n : ℝ))) := by
    rw [← h2c]
    have hmc : 2 * (m : ℝ) * (dkwmThreshold n) ^ 2 = (m : ℝ) / (n : ℝ) * Real.log 2 := by
      rw [← hsq]
      field_simp
    have hneg : Real.log 2 * (-(m : ℝ) / (n : ℝ)) = -((m : ℝ) / (n : ℝ) * Real.log 2) := by ring
    rw [hneg, ← hmc]
    ring
  rw [hexp, Real.exp_add, ← Real.rpow_def_of_pos zero_lt_two]

private lemma two_mul_rpow_neg_div (n m : ℕ) :
    2 * (2 : ℝ) ^ (-(m : ℝ) / (n : ℝ)) = (2 : ℝ) ^ (1 - (m : ℝ) / (n : ℝ)) := by
  calc
    2 * (2 : ℝ) ^ (-(m : ℝ) / (n : ℝ))
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (n : ℝ)) := by rw [Real.rpow_one]
    _ = (2 : ℝ) ^ ((1 : ℝ) + -(m : ℝ) / (n : ℝ)) := (Real.rpow_add zero_lt_two _ _).symm
    _ = (2 : ℝ) ^ (1 - (m : ℝ) / (n : ℝ)) := by ring_nf

/-! ### Core 1D Gaussian Integral by Explicit Antiderivative and FTC -/

private def coreIntegrand (n m : ℕ) (z x : ℝ) : ℝ :=
  4 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2 - 2 * (m : ℝ) * (z - x) ^ 2)

private def coreAntideriv (n m : ℕ) (z x : ℝ) : ℝ :=
  -((n : ℝ) / ((m : ℝ) + (n : ℝ))) *
      Real.exp (-2 * (n : ℝ) * x ^ 2 - 2 * (m : ℝ) * (z - x) ^ 2) +
    Real.sqrt (2 * Real.pi) * z *
      (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
      TauCeti.Real.erf
        (Real.sqrt (2 * ((m : ℝ) + (n : ℝ))) * (x - (m : ℝ) * z / ((m : ℝ) + (n : ℝ))))

private lemma rpow_three_halves_eq {s : ℝ} (hs : 0 ≤ s) :
    s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
  have h : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  · rw [h, Real.rpow_add hs_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma hasDerivAt_coreAntideriv {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (z x : ℝ) :
    HasDerivAt (coreAntideriv n m z) (coreIntegrand n m z x) x := by
  set a : ℝ := (n : ℝ)
  set b : ℝ := (m : ℝ)
  set s : ℝ := b + a
  have ha : 0 < a := Nat.cast_pos.mpr hn
  have hb : 0 < b := Nat.cast_pos.mpr hm
  have hs : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Derivative of the first term
  have hg1 : HasDerivAt (fun t ↦ -2 * a * t ^ 2 - 2 * b * (z - t) ^ 2)
      (-4 * a * x + 4 * b * (z - x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * a * t ^ 2) (-2 * a * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-2 * a)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * b * (z - t) ^ 2)
        (2 * b * (2 * (z - x) * (-1))) x := by
      have hzx : HasDerivAt (fun t : ℝ ↦ z - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub z
      have hsq : HasDerivAt (fun t : ℝ ↦ (z - t) ^ 2) (2 * (z - x) * (-1)) x := by
        simpa using hzx.fun_pow 2
      exact hsq.const_mul (2 * b)
    convert h1.fun_sub h2 using 1
    ring
  have hf1 : HasDerivAt
      (fun t ↦ -(a / s) * Real.exp (-2 * a * t ^ 2 - 2 * b * (z - t) ^ 2))
      (-(a / s) * (Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) *
        (-4 * a * x + 4 * b * (z - x)))) x :=
    (hg1.exp).const_mul (-(a / s))
  -- Derivative of the second term
  set c2 : ℝ := Real.sqrt (2 * Real.pi) * z * ((b * a) / (s ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * b * a * z ^ 2 / s)
  have hu : HasDerivAt (fun t ↦ Real.sqrt (2 * s) * (t - b * z / s)) (Real.sqrt (2 * s)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - b * z / s) 1 x :=
      (hasDerivAt_id x).sub_const (b * z / s)
    simpa using hlin.const_mul (Real.sqrt (2 * s))
  have herf : HasDerivAt
      (fun t ↦ TauCeti.Real.erf (Real.sqrt (2 * s) * (t - b * z / s)))
      (2 / Real.sqrt Real.pi *
        Real.exp (-(Real.sqrt (2 * s) * (x - b * z / s)) ^ 2) * Real.sqrt (2 * s)) x :=
    (TauCeti.Real.hasDerivAt_erf (Real.sqrt (2 * s) * (x - b * z / s))).comp x hu
  have hf2 := herf.const_mul c2
  -- Combine derivatives
  have hsum := hf1.fun_add hf2
  have hcore : coreAntideriv n m z = fun i ↦
      -(a / s) * Real.exp (-2 * a * i ^ 2 - 2 * b * (z - i) ^ 2) +
        c2 * TauCeti.Real.erf (Real.sqrt (2 * s) * (i - b * z / s)) := rfl
  rw [hcore]
  convert hsum using 1
  -- Show the algebraic sum of derivatives equals `coreIntegrand n m z x`
  have hexp_eq :
      Real.exp (-2 * b * a * z ^ 2 / s) *
          Real.exp (-(Real.sqrt (2 * s) * (x - b * z / s)) ^ 2) =
        Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]
    field_simp [hs_ne]
    simp only [s]
    ring
  have hcoeff :
      Real.sqrt (2 * Real.pi) * (2 / Real.sqrt Real.pi) * Real.sqrt (2 * s) /
          (s ^ (3 / 2 : ℝ)) =
        4 / s := by
    rw [rpow_three_halves_eq hs.le, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsqrts : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    field_simp [hsqrtpi, hsqrts, hs_ne]
    nlinarith [hsqrt2]
  have hterm2 :
      c2 * (2 / Real.sqrt Real.pi *
          Real.exp (-(Real.sqrt (2 * s) * (x - b * z / s)) ^ 2) * Real.sqrt (2 * s)) =
        (4 * b * a * z / s) * Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) := by
    calc
      c2 * (2 / Real.sqrt Real.pi *
            Real.exp (-(Real.sqrt (2 * s) * (x - b * z / s)) ^ 2) * Real.sqrt (2 * s))
          = (Real.sqrt (2 * Real.pi) * (2 / Real.sqrt Real.pi) * Real.sqrt (2 * s) /
              (s ^ (3 / 2 : ℝ))) * (b * a * z) *
            (Real.exp (-2 * b * a * z ^ 2 / s) *
              Real.exp (-(Real.sqrt (2 * s) * (x - b * z / s)) ^ 2)) := by
              simp only [c2]; ring
      _ = (4 / s) * (b * a * z) *
            Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) := by
              rw [hcoeff, hexp_eq]
      _ = (4 * b * a * z / s) * Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) := by ring
  rw [hterm2]
  simp only [coreIntegrand]
  have halg :
      -(a / s) * (-4 * a * x + 4 * b * (z - x)) + 4 * b * a * z / s = 4 * a * x := by
    field_simp [hs_ne]
    simp only [s]
    ring
  calc
    4 * a * x * Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2)
        = (-(a / s) * (-4 * a * x + 4 * b * (z - x)) + 4 * b * a * z / s) *
            Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) := by rw [halg]
    _ = -(a / s) * (Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) *
            (-4 * a * x + 4 * b * (z - x))) +
          4 * b * a * z / s * Real.exp (-2 * a * x ^ 2 - 2 * b * (z - x) ^ 2) := by ring

private lemma erf_arg_at_left {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {z : ℝ} (hz : 0 ≤ z) :
    Real.sqrt (2 * ((m : ℝ) + (n : ℝ))) *
        (dkwmThreshold n - (m : ℝ) * z / ((m : ℝ) + (n : ℝ))) =
      -(Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
        Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  have h1 : Real.sqrt (2 * ((m : ℝ) + (n : ℝ))) * dkwmThreshold n =
      Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ)) := by
    rw [dkwmThreshold_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h2 : Real.sqrt (2 * ((m : ℝ) + (n : ℝ))) * ((m : ℝ) * z / ((m : ℝ) + (n : ℝ))) =
      Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) := by
    have hnn : 0 ≤ (m : ℝ) * z / ((m : ℝ) + (n : ℝ)) := by positivity
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [mul_sub, h1, h2]
  ring

private lemma erf_arg_at_right {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {z : ℝ} (hz : 0 ≤ z) :
    Real.sqrt (2 * ((m : ℝ) + (n : ℝ))) *
        (z - dkwmThreshold m - (m : ℝ) * z / ((m : ℝ) + (n : ℝ))) =
      Real.sqrt (2 * (n : ℝ) ^ 2 * z ^ 2 / ((n : ℝ) + (m : ℝ))) -
        Real.sqrt (((n : ℝ) + (m : ℝ)) * Real.log 2 / (m : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  have hsub : z - dkwmThreshold m - (m : ℝ) * z / ((m : ℝ) + (n : ℝ)) =
      (n : ℝ) * z / ((m : ℝ) + (n : ℝ)) - dkwmThreshold m := by
    field_simp
    ring
  rw [hsub, mul_sub]
  have h1 : Real.sqrt (2 * ((m : ℝ) + (n : ℝ))) * ((n : ℝ) * z / ((m : ℝ) + (n : ℝ))) =
      Real.sqrt (2 * (n : ℝ) ^ 2 * z ^ 2 / ((n : ℝ) + (m : ℝ))) := by
    have hnn : 0 ≤ (n : ℝ) * z / ((m : ℝ) + (n : ℝ)) := by positivity
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  have h2 : Real.sqrt (2 * ((m : ℝ) + (n : ℝ))) * dkwmThreshold m =
      Real.sqrt (((n : ℝ) + (m : ℝ)) * Real.log 2 / (m : ℝ)) := by
    rw [dkwmThreshold_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [h1, h2]

private lemma integral_coreIntegrand {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {z : ℝ}
    (hz : 0 ≤ z) :
    ∫ x in dkwmThreshold n..(z - dkwmThreshold m), coreIntegrand n m z x =
      ((n : ℝ) / (2 * ((m : ℝ) + (n : ℝ)))) *
          Real.exp (-2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2) -
        ((n : ℝ) / (2 * ((m : ℝ) + (n : ℝ)))) *
          Real.exp (-2 * (n : ℝ) * (z - dkwmThreshold m) ^ 2) +
        Real.sqrt (2 * Real.pi) * z *
          (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
          Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
          (TauCeti.Real.erf
              (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
                Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) +
            TauCeti.Real.erf
              (Real.sqrt (2 * (n : ℝ) ^ 2 * z ^ 2 / ((n : ℝ) + (m : ℝ))) -
                Real.sqrt (((n : ℝ) + (m : ℝ)) * Real.log 2 / (m : ℝ)))) := by
  have hcont : Continuous (coreIntegrand n m z) := by
    unfold coreIntegrand
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_coreAntideriv hn hm z x) (hcont.intervalIntegrable _ _)]
  simp only [coreAntideriv]
  rw [erf_arg_at_left hn hm hz, erf_arg_at_right hn hm hz, TauCeti.Real.erf_neg]
  have hexp_right :
      Real.exp (-2 * (n : ℝ) * (z - dkwmThreshold m) ^ 2 -
          2 * (m : ℝ) * (z - (z - dkwmThreshold m)) ^ 2) =
        (1 / 2 : ℝ) * Real.exp (-2 * (n : ℝ) * (z - dkwmThreshold m) ^ 2) := by
    rw [sub_sub_cancel, sub_eq_add_neg, Real.exp_add,
      show -(2 * (m : ℝ) * (dkwmThreshold m) ^ 2) = -2 * (m : ℝ) * (dkwmThreshold m) ^ 2 by ring,
      exp_neg_two_mul_dkwmThreshold_sq hm, mul_comm]
  have hexp_left :
      Real.exp (-2 * (n : ℝ) * (dkwmThreshold n) ^ 2 -
          2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2) =
        (1 / 2 : ℝ) * Real.exp (-2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add, exp_neg_two_mul_dkwmThreshold_sq hn,
      show -(2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2) =
        -2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2 by ring]
  have hdiv : (n : ℝ) / (2 * ((m : ℝ) + (n : ℝ))) =
      ((n : ℝ) / ((m : ℝ) + (n : ℝ))) * (1 / 2 : ℝ) := by
    have hmn : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
    field_simp [hmn]
  rw [hexp_right, hexp_left, hdiv]
  ring

/-! ### Elementary 1D Integrals of `mu1` and `mu2` -/

private lemma integral_mu2_interval (k : ℕ) (a b : ℝ) :
    ∫ y in a..b, mu2 k y =
      Real.exp (-2 * (k : ℝ) * a ^ 2) - Real.exp (-2 * (k : ℝ) * b ^ 2) := by
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t ↦ -Real.exp (-2 * (k : ℝ) * t ^ 2)) (mu2 k y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (k : ℝ) * t ^ 2) (-2 * (k : ℝ) * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_mul (-2 * (k : ℝ))
    convert h1.exp.neg using 1
    rw [mu2_def]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_mu2 k).intervalIntegrable _ _)]
  ring

private lemma integral_eight_mul_exp (k : ℕ) (a b : ℝ) :
    ∫ y in a..b, 8 * (k : ℝ) * y * Real.exp (-2 * (k : ℝ) * y ^ 2) =
      2 * Real.exp (-2 * (k : ℝ) * a ^ 2) - 2 * Real.exp (-2 * (k : ℝ) * b ^ 2) := by
  have h : (fun y ↦ 8 * (k : ℝ) * y * Real.exp (-2 * (k : ℝ) * y ^ 2)) =
      fun y ↦ 2 * mu2 k y := by
    ext y
    rw [mu2_def]
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_mu2_interval]
  ring

/-! ### 2D Integral Over `omega1` (Proposition 2a) -/

/-- The integral of $\mu_1(n, x)\mu_1(m, y)$ over the half-plane $\{x + y \le z\}$ equals its
integral over the triangle $\omega_1(z) = \{x \ge 0, y \ge 0, x + y \le z\}$, because $\mu_1$
vanishes on $(-\infty, \sqrt{\log 2 / (2n)})$. -/
theorem integral_omega1_eq_full {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (z : ℝ) :
    ∫ p in {p : ℝ × ℝ | p.1 + p.2 ≤ z}, mu1 n p.1 * mu1 m p.2 =
      ∫ p in omega1 z, mu1 n p.1 * mu1 m p.2 := by
  have hmeas_half : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ z} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  rw [← integral_indicator hmeas_half, ← integral_indicator (measurableSet_omega1 z)]
  congr 1
  ext ⟨x, y⟩
  by_cases h1 : (x, y) ∈ omega1 z
  · have h2 : (x, y) ∈ {p : ℝ × ℝ | p.1 + p.2 ≤ z} := by
      rw [omega1_def] at h1
      exact h1.2.2
    rw [indicator_of_mem h2, indicator_of_mem h1]
  · rw [indicator_of_notMem h1]
    by_cases h2 : (x, y) ∈ {p : ℝ × ℝ | p.1 + p.2 ≤ z}
    · rw [indicator_of_mem h2]
      rw [omega1_def] at h1
      simp only [mem_ofPred_eq, not_and] at h1 h2
      by_cases hx : 0 ≤ x
      · have hy : y < 0 := not_le.mp fun hy0 ↦ h1 hx hy0 h2
        rw [mu1_eq_zero_of_lt (hy.trans (dkwmThreshold_pos hm)), mul_zero]
      · have hxlt : x < 0 := not_le.mp hx
        rw [mu1_eq_zero_of_lt (hxlt.trans (dkwmThreshold_pos hn)), zero_mul]
    · rw [indicator_of_notMem h2]

private lemma integrable_indicator_omega1_mu1 (n m : ℕ) (z : ℝ) :
    Integrable ((omega1 z).indicator fun p : ℝ × ℝ ↦ mu1 n p.1 * mu1 m p.2) := by
  rw [integrable_indicator_iff (measurableSet_omega1 z)]
  have hsub : omega1 z ⊆ Icc 0 (max 0 z) ×ˢ Icc 0 (max 0 z) := by
    intro ⟨x, y⟩ h
    rw [omega1_def] at h
    rcases h with ⟨hx, hy, hxy⟩
    exact ⟨⟨hx, le_max_of_le_right (by linarith)⟩, ⟨hy, le_max_of_le_right (by linarith)⟩⟩
  have hfin : volume (omega1 z) < ⊤ :=
    (measure_mono hsub).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ mu1 n p.1 * mu1 m p.2) volume :=
    (((measurable_mu1 n).comp measurable_fst).mul
      ((measurable_mu1 m).comp measurable_snd)).aestronglyMeasurable
  refine Measure.integrableOn_of_bounded hfin.ne hmeas
    (M := (8 * (n : ℝ) * max 0 z) * (8 * (m : ℝ) * max 0 z)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_omega1 z)] with p hp
  have hp_box := hsub hp
  have hbound : ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 (max 0 z) → mu1 k t ≤ 8 * (k : ℝ) * max 0 z := by
    intro k t ht
    rw [mu1_def]
    split_ifs
    · have ht0 : 0 ≤ t := ht.1
      have hexp : Real.exp (-2 * (k : ℝ) * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), sq_nonneg t])
      have h1 : 8 * (k : ℝ) * t * Real.exp (-2 * (k : ℝ) * t ^ 2) ≤ 8 * (k : ℝ) * t :=
        mul_le_of_le_one_right (by positivity) hexp
      have h2 : 8 * (k : ℝ) * t ≤ 8 * (k : ℝ) * max 0 z :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      exact h1.trans h2
    · positivity
  rw [Real.norm_of_nonneg (mul_nonneg (mu1_nonneg n p.1) (mu1_nonneg m p.2))]
  exact mul_le_mul (hbound n p.1 hp_box.1) (hbound m p.2 hp_box.2)
    (mu1_nonneg m p.2) (by positivity)

private lemma integral_omega1_eq_interval {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {z : ℝ}
    (hz : dkwmThreshold n + dkwmThreshold m ≤ z) :
    ∫ p in omega1 z, mu1 n p.1 * mu1 m p.2 =
      (1 - 2 * Real.exp (-2 * (n : ℝ) * (z - dkwmThreshold m) ^ 2)) -
        4 * ∫ x in dkwmThreshold n..(z - dkwmThreshold m), coreIntegrand n m z x := by
  have hcn_pos : 0 < dkwmThreshold n := dkwmThreshold_pos hn
  have hcm_pos : 0 < dkwmThreshold m := dkwmThreshold_pos hm
  have hle : dkwmThreshold n ≤ z - dkwmThreshold m := by linarith
  rw [← integral_indicator (measurableSet_omega1 z), Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ (by
      simpa [← Measure.volume_eq_prod] using integrable_indicator_omega1_mu1 n m z)]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, (omega1 z).indicator (fun p : ℝ × ℝ ↦ mu1 n p.1 * mu1 m p.2) (x, y)) =
        (Icc (dkwmThreshold n) (z - dkwmThreshold m)).indicator
          (fun x ↦ 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) *
            (1 - 2 * Real.exp (-2 * (m : ℝ) * (z - x) ^ 2))) x := by
    intro x
    by_cases hx : x ∈ Icc (dkwmThreshold n) (z - dkwmThreshold m)
    · rw [indicator_of_mem hx]
      have hx0 : 0 ≤ x := hcn_pos.le.trans hx.1
      have hcm_le : dkwmThreshold m ≤ z - x := by linarith [hx.2]
      have hfun_eq :
          (fun y : ℝ ↦ (omega1 z).indicator (fun p : ℝ × ℝ ↦ mu1 n p.1 * mu1 m p.2) (x, y)) =
            (Icc (dkwmThreshold m) (z - x)).indicator
              (fun y ↦ (8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2)) *
                (8 * (m : ℝ) * y * Real.exp (-2 * (m : ℝ) * y ^ 2))) := by
        ext y
        by_cases hy : y ∈ Icc (dkwmThreshold m) (z - x)
        · have hmem : (x, y) ∈ omega1 z := by
            rw [omega1_def]
            exact ⟨hx0, hcm_pos.le.trans hy.1, by linarith [hy.2]⟩
          rw [indicator_of_mem hmem, indicator_of_mem hy, mu1_def, mu1_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hx.1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hy.1 h]
        · rw [indicator_of_notMem hy]
          by_cases hmem : (x, y) ∈ omega1 z
          · rw [indicator_of_mem hmem]
            rw [omega1_def] at hmem
            have hylt : y < dkwmThreshold m := by
              by_contra hge
              exact hy ⟨not_lt.mp hge, by linarith [hmem.2.2]⟩
            rw [mu1_eq_zero_of_lt hylt, mul_zero]
          · rw [indicator_of_notMem hmem]
      rw [hfun_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hcm_le, intervalIntegral.integral_const_mul,
        integral_eight_mul_exp m (dkwmThreshold m) (z - x),
        exp_neg_two_mul_dkwmThreshold_sq hm]
      ring
    · rw [indicator_of_notMem hx]
      have hzero : ∀ y : ℝ,
          (omega1 z).indicator (fun p : ℝ × ℝ ↦ mu1 n p.1 * mu1 m p.2) (x, y) = 0 := by
        intro y
        by_cases hmem : (x, y) ∈ omega1 z
        · rw [indicator_of_mem hmem]
          rw [omega1_def] at hmem
          by_cases hx1 : dkwmThreshold n ≤ x
          · have hx2 : z - dkwmThreshold m < x := not_le.mp fun hle2 ↦ hx ⟨hx1, hle2⟩
            have hylt : y < dkwmThreshold m := by linarith [hmem.2.2]
            rw [mu1_eq_zero_of_lt hylt, mul_zero]
          · rw [mu1_eq_zero_of_lt (not_le.mp hx1), zero_mul]
        · exact indicator_of_notMem hmem _
      simp_rw [hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  have hsplit :
      (fun x : ℝ ↦ 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) *
          (1 - 2 * Real.exp (-2 * (m : ℝ) * (z - x) ^ 2))) =
        fun x ↦ (8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2)) -
          4 * coreIntegrand n m z x := by
    ext x
    unfold coreIntegrand
    have hmul : Real.exp (-2 * (n : ℝ) * x ^ 2) * Real.exp (-2 * (m : ℝ) * (z - x) ^ 2) =
        Real.exp (-2 * (n : ℝ) * x ^ 2 - 2 * (m : ℝ) * (z - x) ^ 2) := by
      rw [← Real.exp_add, sub_eq_add_neg]
      ring_nf
    calc
      8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) *
          (1 - 2 * Real.exp (-2 * (m : ℝ) * (z - x) ^ 2))
          = 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) -
            16 * (n : ℝ) * x *
              (Real.exp (-2 * (n : ℝ) * x ^ 2) * Real.exp (-2 * (m : ℝ) * (z - x) ^ 2)) := by
              ring
      _ = 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) -
            4 * (4 * (n : ℝ) * x *
              Real.exp (-2 * (n : ℝ) * x ^ 2 - 2 * (m : ℝ) * (z - x) ^ 2)) := by
              rw [hmul]; ring
  have hc1 : Continuous fun x : ℝ ↦ 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) := by
    fun_prop
  have hc2 : Continuous fun x : ℝ ↦ 4 * coreIntegrand n m z x := by
    unfold coreIntegrand
    fun_prop
  rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_eight_mul_exp n (dkwmThreshold n) (z - dkwmThreshold m),
    exp_neg_two_mul_dkwmThreshold_sq hn]
  ring

/-- Closed-form evaluation of $1 - \int_{\omega_1(z)} \mu_1(n, x)\mu_1(m, y)\,dx\,dy$ for
$z \ge \sqrt{\log 2 / (2n)} + \sqrt{\log 2 / (2m)}$, yielding `twoSampleBound1 n m z`. -/
theorem one_sub_integral_omega1_eq_twoSampleBound1 {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {z : ℝ} (hz : dkwmThreshold n + dkwmThreshold m ≤ z) :
    1 - ∫ p in omega1 z, mu1 n p.1 * mu1 m p.2 = twoSampleBound1 n m z := by
  have hz0 : 0 ≤ z := by linarith [dkwmThreshold_nonneg n, dkwmThreshold_nonneg m]
  have hmn : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
  rw [integral_omega1_eq_interval hn hm hz, integral_coreIntegrand hn hm hz0,
    twoSampleBound1_def, twoSampleBound1Term_def, twoSampleBound1Term_def]
  have h32 : 4 * Real.sqrt (2 * Real.pi) = Real.sqrt (32 * Real.pi) := by
    calc
      4 * Real.sqrt (2 * Real.pi)
          = Real.sqrt (4 ^ 2) * Real.sqrt (2 * Real.pi) := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      _ = Real.sqrt (4 ^ 2 * (2 * Real.pi)) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (32 * Real.pi) := by congr 1; ring
  have hlin : ∀ (E1 E2 c R : ℝ),
      1 - (1 - 2 * E2 - 4 * (c * E1 - c * E2 + R)) =
        (4 * c) * E1 + (2 - 4 * c) * E2 + 4 * R := fun _ _ _ _ ↦ by ring
  rw [hlin]
  have hcoeff1 :
      4 * ((n : ℝ) / (2 * ((m : ℝ) + (n : ℝ)))) =
        2 * ((n : ℝ) / ((m : ℝ) + (n : ℝ))) := by
    field_simp [hmn]; ring
  have hcoeff2 :
      2 - 2 * ((n : ℝ) / ((m : ℝ) + (n : ℝ))) =
        2 * ((m : ℝ) / ((m : ℝ) + (n : ℝ))) := by
    field_simp [hmn]; ring
  have hsym_add : (n : ℝ) + (m : ℝ) = (m : ℝ) + (n : ℝ) := add_comm _ _
  have hsym_mul : (n : ℝ) * (m : ℝ) = (m : ℝ) * (n : ℝ) := mul_comm _ _
  have hsym_exp :
      -2 * (n : ℝ) * (m : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ)) =
        -2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ)) := by ring
  rw [hcoeff1, hcoeff2, exp_shifted_sq_eq_rpow hn (m := m) z,
    exp_shifted_sq_eq_rpow hm (m := n) z, hsym_add, hsym_mul, hsym_exp]
  rw [show 4 * (Real.sqrt (2 * Real.pi) * z *
      (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
      (TauCeti.Real.erf
          (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) +
        TauCeti.Real.erf
          (Real.sqrt (2 * (n : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (m : ℝ))))) =
    (4 * Real.sqrt (2 * Real.pi)) * z *
      (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
      (TauCeti.Real.erf
          (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) +
        TauCeti.Real.erf
          (Real.sqrt (2 * (n : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (m : ℝ)))) by ring, h32]
  rw [← two_mul_rpow_neg_div n m, ← two_mul_rpow_neg_div m n]
  ring

/-! ### 2D Integral Over `omega2` (Proposition 2b) -/

private lemma integrable_indicator_omega2_mu2 (n m : ℕ) (z : ℝ) :
    Integrable ((omega2 n m z).indicator fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) := by
  rw [integrable_indicator_iff (measurableSet_omega2 n m z)]
  have hsub : omega2 n m z ⊆ Icc 0 (max 0 z) ×ˢ Icc 0 (max 0 z) := by
    intro ⟨x, y⟩ h
    rw [omega2_def] at h
    rcases h with ⟨hx, hy, hxy, _, _⟩
    exact ⟨⟨hx, le_max_of_le_right (by linarith)⟩, ⟨hy, le_max_of_le_right (by linarith)⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) :=
    ((continuous_mu2 n).comp continuous_fst).mul ((continuous_mu2 m).comp continuous_snd)
  exact (hcont.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

private lemma alpha3_eq_interval {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {z : ℝ}
    (hz : dkwmThreshold n + dkwmThreshold m ≤ z) :
    alpha3 n m z =
      1 - (1 / 2 : ℝ) * Real.exp (-2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2) -
        Real.exp (-2 * (n : ℝ) * (z - dkwmThreshold m) ^ 2) -
        ∫ x in dkwmThreshold n..(z - dkwmThreshold m), coreIntegrand n m z x := by
  have hcn_pos : 0 < dkwmThreshold n := dkwmThreshold_pos hn
  have hcm_pos : 0 < dkwmThreshold m := dkwmThreshold_pos hm
  have hle : dkwmThreshold n ≤ z - dkwmThreshold m := by linarith
  have hzm_nonneg : 0 ≤ z - dkwmThreshold m := hcn_pos.le.trans hle
  have hzn_pos : 0 < z - dkwmThreshold n := by linarith
  rw [alpha3_def, ← integral_indicator (measurableSet_omega2 n m z), Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ (by
      simpa [← Measure.volume_eq_prod] using integrable_indicator_omega2_mu2 n m z)]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) (x, y)) =
        (Icc 0 (z - dkwmThreshold m)).indicator
          (fun x ↦ mu2 n x *
            (1 - Real.exp (-2 * (m : ℝ) * (min (z - x) (z - dkwmThreshold n)) ^ 2))) x := by
    intro x
    by_cases hx : x ∈ Icc 0 (z - dkwmThreshold m)
    · rw [indicator_of_mem hx]
      have hmin_nonneg : 0 ≤ min (z - x) (z - dkwmThreshold n) :=
        le_min (by linarith [hx.2]) hzn_pos.le
      have hfun_eq :
          (fun y : ℝ ↦ (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) (x, y)) =
            (Icc 0 (min (z - x) (z - dkwmThreshold n))).indicator
              (fun y ↦ mu2 n x * mu2 m y) := by
        ext y
        have hiff : (x, y) ∈ omega2 n m z ↔ y ∈ Icc 0 (min (z - x) (z - dkwmThreshold n)) := by
          rw [omega2_def, mem_ofPred_eq, mem_Icc, le_min_iff]
          constructor
          · rintro ⟨_, hy0, hxy, _, hyn⟩
            exact ⟨hy0, by linarith, hyn⟩
          · rintro ⟨hy0, hyx, hyn⟩
            exact ⟨hx.1, hy0, by linarith, hx.2, hyn⟩
        by_cases hy : y ∈ Icc 0 (min (z - x) (z - dkwmThreshold n))
        · rw [indicator_of_mem (hiff.mpr hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (mt hiff.mp hy), indicator_of_notMem hy]
      rw [hfun_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hmin_nonneg, intervalIntegral.integral_const_mul,
        integral_mu2_interval m 0 (min (z - x) (z - dkwmThreshold n))]
      simp
    · rw [indicator_of_notMem hx]
      have hzero : ∀ y : ℝ,
          (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) (x, y) = 0 := by
        intro y
        refine indicator_of_notMem ?_ _
        intro hmem
        rw [omega2_def] at hmem
        exact hx ⟨hmem.1, hmem.2.2.2.1⟩
      simp_rw [hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hzm_nonneg]
  have hcont_full : Continuous fun x : ℝ ↦
      mu2 n x * (1 - Real.exp (-2 * (m : ℝ) * (min (z - x) (z - dkwmThreshold n)) ^ 2)) :=
    (continuous_mu2 n).mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := dkwmThreshold n) (c := z - dkwmThreshold m)
    (hcont_full.intervalIntegrable _ _) (hcont_full.intervalIntegrable _ _)]
  -- Part 1: integral on [0, c_n]
  have hpart1 :
      ∫ x in (0 : ℝ)..dkwmThreshold n,
        mu2 n x * (1 - Real.exp (-2 * (m : ℝ) * (min (z - x) (z - dkwmThreshold n)) ^ 2)) =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2)) := by
    have hcongr :
        ∫ x in (0 : ℝ)..dkwmThreshold n,
          mu2 n x * (1 - Real.exp (-2 * (m : ℝ) * (min (z - x) (z - dkwmThreshold n)) ^ 2)) =
        ∫ x in (0 : ℝ)..dkwmThreshold n,
          mu2 n x * (1 - Real.exp (-2 * (m : ℝ) * (z - dkwmThreshold n) ^ 2)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hcn_pos.le] at hx
      rw [min_eq_right (by linarith [hx.2])]
    rw [hcongr, intervalIntegral.integral_mul_const, integral_mu2_interval n 0 (dkwmThreshold n),
      exp_neg_two_mul_dkwmThreshold_sq hn]
    norm_num
  -- Part 2: integral on [c_n, z - c_m]
  have hpart2 :
      ∫ x in dkwmThreshold n..(z - dkwmThreshold m),
        mu2 n x * (1 - Real.exp (-2 * (m : ℝ) * (min (z - x) (z - dkwmThreshold n)) ^ 2)) =
      (1 / 2 : ℝ) - Real.exp (-2 * (n : ℝ) * (z - dkwmThreshold m) ^ 2) -
        ∫ x in dkwmThreshold n..(z - dkwmThreshold m), coreIntegrand n m z x := by
    have hcongr :
        ∫ x in dkwmThreshold n..(z - dkwmThreshold m),
          mu2 n x * (1 - Real.exp (-2 * (m : ℝ) * (min (z - x) (z - dkwmThreshold n)) ^ 2)) =
        ∫ x in dkwmThreshold n..(z - dkwmThreshold m),
          (mu2 n x - coreIntegrand n m z x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hle] at hx
      rw [min_eq_left (by linarith [hx.1]), mu2_def]
      unfold coreIntegrand
      have hmul : Real.exp (-2 * (n : ℝ) * x ^ 2) * Real.exp (-2 * (m : ℝ) * (z - x) ^ 2) =
          Real.exp (-2 * (n : ℝ) * x ^ 2 - 2 * (m : ℝ) * (z - x) ^ 2) := by
        rw [← Real.exp_add, sub_eq_add_neg]
        ring_nf
      calc
        4 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) *
            (1 - Real.exp (-2 * (m : ℝ) * (z - x) ^ 2))
            = 4 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) -
              4 * (n : ℝ) * x *
                (Real.exp (-2 * (n : ℝ) * x ^ 2) * Real.exp (-2 * (m : ℝ) * (z - x) ^ 2)) := by
                ring
        _ = 4 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) -
              4 * (n : ℝ) * x *
                Real.exp (-2 * (n : ℝ) * x ^ 2 - 2 * (m : ℝ) * (z - x) ^ 2) := by
                rw [hmul]
    have hcore_cont : Continuous (coreIntegrand n m z) := by
      unfold coreIntegrand
      fun_prop
    rw [hcongr, intervalIntegral.integral_sub ((continuous_mu2 n).intervalIntegrable _ _)
      (hcore_cont.intervalIntegrable _ _),
      integral_mu2_interval n (dkwmThreshold n) (z - dkwmThreshold m),
      exp_neg_two_mul_dkwmThreshold_sq hn]
  rw [hpart1, hpart2]
  ring

/-- Closed-form evaluation of $2 - 2\alpha_3(n, m, z)$ for
$z \ge \sqrt{\log 2 / (2n)} + \sqrt{\log 2 / (2m)}$, yielding
`twoSampleBound2Term n m z + twoSampleBound2Term m n z`. -/
theorem two_sub_two_mul_alpha3_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {z : ℝ}
    (hz : dkwmThreshold n + dkwmThreshold m ≤ z) :
    2 - 2 * alpha3 n m z = twoSampleBound2Term n m z + twoSampleBound2Term m n z := by
  have hz0 : 0 ≤ z := by linarith [dkwmThreshold_nonneg n, dkwmThreshold_nonneg m]
  have hmn : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
  rw [alpha3_eq_interval hn hm hz, integral_coreIntegrand hn hm hz0,
    twoSampleBound2Term_def, twoSampleBound2Term_def]
  have h8 : 2 * Real.sqrt (2 * Real.pi) = Real.sqrt (8 * Real.pi) := by
    calc
      2 * Real.sqrt (2 * Real.pi)
          = Real.sqrt (2 ^ 2) * Real.sqrt (2 * Real.pi) := by rw [Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (2 ^ 2 * (2 * Real.pi)) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (8 * Real.pi) := by congr 1; ring
  have hlin : ∀ (E1 E2 c R : ℝ),
      2 - 2 * (1 - (1 / 2 : ℝ) * E1 - E2 - (c * E1 - c * E2 + R)) =
        (1 + 2 * c) * E1 + (2 - 2 * c) * E2 + 2 * R := fun _ _ _ _ ↦ by ring
  rw [hlin]
  have hcoeff1 :
      1 + 2 * ((n : ℝ) / (2 * ((m : ℝ) + (n : ℝ)))) =
        1 + (n : ℝ) / ((m : ℝ) + (n : ℝ)) := by
    field_simp [hmn]
  have hcoeff2 :
      2 - 2 * ((n : ℝ) / (2 * ((m : ℝ) + (n : ℝ)))) =
        1 + (m : ℝ) / ((m : ℝ) + (n : ℝ)) := by
    field_simp [hmn]; ring
  have hsym_add : (n : ℝ) + (m : ℝ) = (m : ℝ) + (n : ℝ) := add_comm _ _
  have hsym_mul : (n : ℝ) * (m : ℝ) = (m : ℝ) * (n : ℝ) := mul_comm _ _
  have hsym_exp :
      -2 * (n : ℝ) * (m : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ)) =
        -2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ)) := by ring
  rw [hcoeff1, hcoeff2, exp_shifted_sq_eq_rpow hn (m := m) z,
    exp_shifted_sq_eq_rpow hm (m := n) z, hsym_add, hsym_mul, hsym_exp]
  rw [show 2 * (Real.sqrt (2 * Real.pi) * z *
      (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
      (TauCeti.Real.erf
          (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) +
        TauCeti.Real.erf
          (Real.sqrt (2 * (n : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (m : ℝ))))) =
    (2 * Real.sqrt (2 * Real.pi)) * z *
      (((m : ℝ) * (n : ℝ)) / (((m : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) *
      Real.exp (-2 * (m : ℝ) * (n : ℝ) * z ^ 2 / ((m : ℝ) + (n : ℝ))) *
      (TauCeti.Real.erf
          (Real.sqrt (2 * (m : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ))) +
        TauCeti.Real.erf
          (Real.sqrt (2 * (n : ℝ) ^ 2 * z ^ 2 / ((m : ℝ) + (n : ℝ))) -
            Real.sqrt (((m : ℝ) + (n : ℝ)) * Real.log 2 / (m : ℝ)))) by ring, h8]
  ring

/-! ### Equal-Sample-Size Specializations (`alpha1` and `alpha2`) -/

private lemma equal_sample_exp1 {n : ℕ} (hn : 0 < n) (z : ℝ) :
    -2 * (n : ℝ) * (z * Real.sqrt (2 / (n : ℝ))) *
        (z * Real.sqrt (2 / (n : ℝ)) - Real.sqrt (Real.log 4 / (n : ℝ))) =
      -4 * z * (z - Real.sqrt (Real.log 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hsqrt4 : Real.sqrt (Real.log 4 / (n : ℝ)) =
      Real.sqrt (2 / (n : ℝ)) * Real.sqrt (Real.log 2) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))]
    congr 1
    rw [hlog4]
    ring
  rw [hsqrt4]
  have hsq : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc
    -2 * (n : ℝ) * (z * Real.sqrt (2 / (n : ℝ))) *
        (z * Real.sqrt (2 / (n : ℝ)) - Real.sqrt (2 / (n : ℝ)) * Real.sqrt (Real.log 2))
        = -2 * (n : ℝ) * (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) * z *
            (z - Real.sqrt (Real.log 2)) := by ring
    _ = -2 * (n : ℝ) * (2 / (n : ℝ)) * z * (z - Real.sqrt (Real.log 2)) := by rw [hsq]
    _ = -4 * z * (z - Real.sqrt (Real.log 2)) := by field_simp [hn'.ne']; ring

private lemma equal_sample_exp2 {n : ℕ} (hn : 0 < n) (z : ℝ) :
    -2 * (n : ℝ) * (n : ℝ) * (z * Real.sqrt (2 / (n : ℝ))) ^ 2 / ((n : ℝ) + (n : ℝ)) =
      -2 * z ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))]
  field_simp [hn'.ne']
  ring

private lemma equal_sample_erf_arg {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    Real.sqrt (2 * (n : ℝ) ^ 2 * (z * Real.sqrt (2 / (n : ℝ))) ^ 2 / ((n : ℝ) + (n : ℝ))) -
        Real.sqrt (((n : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ)) =
      Real.sqrt 2 * (z - Real.sqrt (Real.log 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 :
      Real.sqrt (2 * (n : ℝ) ^ 2 * (z * Real.sqrt (2 / (n : ℝ))) ^ 2 / ((n : ℝ) + (n : ℝ))) =
        Real.sqrt 2 * z := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))]
    have hsimp : 2 * (n : ℝ) ^ 2 * (z ^ 2 * (2 / (n : ℝ))) / ((n : ℝ) + (n : ℝ)) = 2 * z ^ 2 := by
      field_simp [hn'.ne']
      ring
    rw [hsimp, Real.sqrt_mul zero_le_two, Real.sqrt_sq hz]
  have h2 : Real.sqrt (((n : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ)) =
      Real.sqrt 2 * Real.sqrt (Real.log 2) := by
    have hsimp : ((n : ℝ) + (n : ℝ)) * Real.log 2 / (n : ℝ) = 2 * Real.log 2 := by
      field_simp [hn'.ne']
      ring
    rw [hsimp, Real.sqrt_mul zero_le_two]
  rw [h1, h2, mul_sub]

private lemma equal_sample_erf_scale {n : ℕ} (hn : 0 < n) :
    Real.sqrt (2 / (n : ℝ)) * (((n : ℝ) * (n : ℝ)) / (((n : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) =
      1 / 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n : (n : ℝ) + (n : ℝ) = 2 * (n : ℝ) := by ring
  rw [h2n, rpow_three_halves_eq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
    Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrtn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn'.le
  field_simp [hsqrt2, hsqrtn, hn'.ne']
  nlinarith [hsqn]

/-- Equal-sample-size specialization of `twoSampleBound1` at $m = n$ and
$z \mapsto z\sqrt{2 / n}$, recovering `alpha1 z`. -/
theorem twoSampleBound1_eq_alpha1 {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    twoSampleBound1 n n (z * Real.sqrt (2 / (n : ℝ))) = alpha1 z := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [twoSampleBound1_def, twoSampleBound1Term_def, alpha1_def,
    equal_sample_exp1 hn z, equal_sample_exp2 hn z, equal_sample_erf_arg hn hz]
  have hratio : (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 := by
    field_simp [hn']
    ring
  have hpow : (2 : ℝ) ^ (1 - (n : ℝ) / (n : ℝ)) = 1 := by
    rw [div_self hn', sub_self, Real.rpow_zero]
  rw [hratio, hpow]
  have hscale := equal_sample_erf_scale hn
  have hterm :
      Real.sqrt (32 * Real.pi) * (z * Real.sqrt (2 / (n : ℝ))) *
          (((n : ℝ) * (n : ℝ)) / (((n : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) =
        (1 / 2 : ℝ) * (Real.sqrt (32 * Real.pi) * z) := by
    calc
      Real.sqrt (32 * Real.pi) * (z * Real.sqrt (2 / (n : ℝ))) *
          (((n : ℝ) * (n : ℝ)) / (((n : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ)))
          = (Real.sqrt (2 / (n : ℝ)) *
              (((n : ℝ) * (n : ℝ)) / (((n : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ)))) *
            (Real.sqrt (32 * Real.pi) * z) := by ring
      _ = (1 / 2 : ℝ) * (Real.sqrt (32 * Real.pi) * z) := by rw [hscale]
  rw [hterm]
  ring

/-- Equal-sample-size specialization of `twoSampleBound2` at $m = n$ and
$z \mapsto z\sqrt{2 / n}$, recovering `alpha2 z`. -/
theorem twoSampleBound2_eq_alpha2 {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    twoSampleBound2 n n (z * Real.sqrt (2 / (n : ℝ))) = alpha2 z := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [twoSampleBound2_def, twoSampleBound2Term_def, alpha2_def,
    equal_sample_exp1 hn z, equal_sample_exp2 hn z, equal_sample_erf_arg hn hz]
  congr 1
  have hratio : (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 / 2 := by
    field_simp [hn']
    ring
  have hpow : (2 : ℝ) ^ (-(n : ℝ) / (n : ℝ)) = 1 / 2 := by
    rw [neg_div, div_self hn', Real.rpow_neg_one, one_div]
  rw [hratio, hpow]
  have hscale := equal_sample_erf_scale hn
  have hterm :
      Real.sqrt (8 * Real.pi) * (z * Real.sqrt (2 / (n : ℝ))) *
          (((n : ℝ) * (n : ℝ)) / (((n : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ))) =
        (1 / 2 : ℝ) * (Real.sqrt (8 * Real.pi) * z) := by
    calc
      Real.sqrt (8 * Real.pi) * (z * Real.sqrt (2 / (n : ℝ))) *
          (((n : ℝ) * (n : ℝ)) / (((n : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ)))
          = (Real.sqrt (2 / (n : ℝ)) *
              (((n : ℝ) * (n : ℝ)) / (((n : ℝ) + (n : ℝ)) ^ (3 / 2 : ℝ)))) *
            (Real.sqrt (8 * Real.pi) * z) := by ring
      _ = (1 / 2 : ℝ) * (Real.sqrt (8 * Real.pi) * z) := by rw [hscale]
  rw [hterm]
  ring

end Papers.arxiv_2409_18087
