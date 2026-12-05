module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Corrugation Profile Functions and Derivative Bounds

This module defines the normalized oscillatory profiles `phi1`, `phi2` and the periodic corrugation
profiles $\Gamma_1, \Gamma_2$ used in the convex integration construction for the $2$-Hessian
equation, together with their smoothness, exact partial and mixed derivatives up to order $3$,
fundamental quadratic identity, and uniform pointwise bounds.

## Main declarations

* `Papers.«arxiv-2403.09356».phi1`, `Papers.«arxiv-2403.09356».phi2`: normalized oscillatory
  profiles $\phi_1(t) = \frac{1}{\pi}\sin(2\pi t)$ and $\phi_2(t) = -\frac{1}{4\pi}\sin(4\pi t)$,
  with unfolding/evaluation lemmas (`phi1_def`, `phi2_def`, `phi1_apply`, `phi2_apply`), smoothness
  (`contDiff_phi1`, `contDiff_phi2`), factorization (`gamma1_eq_mul_phi1`, `gamma2_eq_mul_phi2`),
  and derivative bounds (`abs_iterate_deriv_phi1_le`, `abs_iterate_deriv_phi2_le`,
  `phi1_deriv_bound_of_le_three`, `phi2_deriv_bound_of_le_three`).
* `Papers.«arxiv-2403.09356».gamma1`, `Papers.«arxiv-2403.09356».gamma2`: corrugation profiles
  $\Gamma_1(s, t) = \frac{s}{\pi}\sin(2\pi t)$ and
  $\Gamma_2(s, t) = -\frac{s^2}{4\pi}\sin(4\pi t)$, with unfolding/evaluation lemmas (`gamma1_def`,
  `gamma2_def`, `gamma1_apply`, `gamma2_apply`), zero-amplitude vanishing (`gamma1_zero_left`,
  `gamma2_zero_left`), and smoothness (`contDiff_gamma1`, `contDiff_gamma2`).
* `Papers.«arxiv-2403.09356».hasDerivAt_gamma1_t`, `Papers.«arxiv-2403.09356».hasDerivAt_gamma2_t`,
  `Papers.«arxiv-2403.09356».hasDerivAt_gamma1_s`, `Papers.«arxiv-2403.09356».hasDerivAt_gamma2_s`,
  `Papers.«arxiv-2403.09356».deriv_gamma1_t`, `Papers.«arxiv-2403.09356».deriv_gamma2_t`,
  `Papers.«arxiv-2403.09356».deriv_gamma1_s`, `Papers.«arxiv-2403.09356».deriv_gamma2_s`,
  `Papers.«arxiv-2403.09356».gamma_relation`: exact first partial derivatives and the fundamental
  quadratic relation $\partial_t \Gamma_2(s, t) + \frac{1}{2}(\partial_t \Gamma_1(s, t))^2 = s^2$.
* `Papers.«arxiv-2403.09356».iterate_deriv_zero_gamma1` through
  `Papers.«arxiv-2403.09356».iterate_deriv_three_gamma2`,
  `Papers.«arxiv-2403.09356».deriv_s_iterate_deriv_zero_gamma1`–
  `Papers.«arxiv-2403.09356».deriv_s_iterate_deriv_three_gamma2`,
  `Papers.«arxiv-2403.09356».iterate_deriv_two_s_iterate_deriv_gamma1`,
  `Papers.«arxiv-2403.09356».iterate_deriv_two_s_iterate_deriv_zero_gamma2`–
  `Papers.«arxiv-2403.09356».iterate_deriv_two_s_iterate_deriv_three_gamma2`:
  closed-form $t$-derivatives and mixed $(s, t)$-derivatives up to order $3$ in $t$ and $2$ in $s$.
* `Papers.«arxiv-2403.09356».abs_gamma1_le`, `Papers.«arxiv-2403.09356».abs_gamma2_le`,
  `Papers.«arxiv-2403.09356».abs_iterate_deriv_gamma1_le`,
  `Papers.«arxiv-2403.09356».abs_deriv_s_iterate_deriv_gamma1_le`,
  `Papers.«arxiv-2403.09356».abs_iterate_deriv_gamma2_le`,
  `Papers.«arxiv-2403.09356».abs_deriv_s_iterate_deriv_gamma2_le`,
  `Papers.«arxiv-2403.09356».abs_iterate_deriv_two_s_iterate_deriv_gamma2_le`: uniform bounds up to
  order $3$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`), Section 2.3:

* `\label{relation}` — `Papers.«arxiv-2403.09356».gamma_relation`.
* `\label{bounds}` — `Papers.«arxiv-2403.09356».abs_gamma1_le`,
  `Papers.«arxiv-2403.09356».abs_gamma2_le`,
  `Papers.«arxiv-2403.09356».abs_iterate_deriv_gamma1_le`,
  `Papers.«arxiv-2403.09356».abs_deriv_s_iterate_deriv_gamma1_le`,
  `Papers.«arxiv-2403.09356».abs_iterate_deriv_gamma2_le`,
  `Papers.«arxiv-2403.09356».abs_deriv_s_iterate_deriv_gamma2_le`,
  `Papers.«arxiv-2403.09356».abs_iterate_deriv_two_s_iterate_deriv_gamma2_le`.

-/

open scoped ContDiff

public section

noncomputable section

namespace Papers.arxiv_2403_09356

/-- Normalized first oscillatory profile $\phi_1(t) = \frac{1}{\pi}\sin(2\pi t)$. -/
def phi1 (t : ℝ) : ℝ := (1 / Real.pi) * Real.sin (2 * Real.pi * t)

/-- Normalized second oscillatory profile $\phi_2(t) = -\frac{1}{4\pi}\sin(4\pi t)$. -/
def phi2 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t)

/-- First corrugation function $\Gamma_1(s, t) = \frac{s}{\pi} \sin(2 \pi t)$. -/
def gamma1 (s t : ℝ) : ℝ := (s / Real.pi) * Real.sin (2 * Real.pi * t)

/-- Second corrugation function $\Gamma_2(s, t) = -\frac{s^2}{4 \pi} \sin(4 \pi t)$. -/
def gamma2 (s t : ℝ) : ℝ := -(s ^ 2 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t)

/-- Unfolding identity for `phi1`. -/
theorem phi1_def :
    phi1 = fun t ↦ (1 / Real.pi) * Real.sin (2 * Real.pi * t) := by
  unfold phi1
  rfl

/-- Unfolding identity for `phi2`. -/
theorem phi2_def :
    phi2 = fun t ↦ -(1 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t) := by
  unfold phi2
  rfl

/-- Pointwise evaluation of `phi1`. -/
@[grind =]
theorem phi1_apply (t : ℝ) :
    phi1 t = (1 / Real.pi) * Real.sin (2 * Real.pi * t) := by
  rw [phi1]

/-- Pointwise evaluation of `phi2`. -/
@[grind =]
theorem phi2_apply (t : ℝ) :
    phi2 t = -(1 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t) := by
  rw [phi2]

/-- Unfolding identity for `gamma1`. -/
theorem gamma1_def :
    gamma1 = fun s t ↦ (s / Real.pi) * Real.sin (2 * Real.pi * t) := by
  unfold gamma1
  rfl

/-- Unfolding identity for `gamma2`. -/
theorem gamma2_def :
    gamma2 = fun s t ↦ -(s ^ 2 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t) := by
  unfold gamma2
  rfl

/-- Pointwise evaluation of `gamma1`. -/
@[simp, grind =]
theorem gamma1_apply (s t : ℝ) :
    gamma1 s t = (s / Real.pi) * Real.sin (2 * Real.pi * t) := by
  rw [gamma1]

/-- Pointwise evaluation of `gamma2`. -/
@[simp, grind =]
theorem gamma2_apply (s t : ℝ) :
    gamma2 s t = -(s ^ 2 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t) := by
  rw [gamma2]

/-- The first corrugation function vanishes at zero amplitude. -/
theorem gamma1_zero_left (t : ℝ) : gamma1 0 t = 0 := by
  simp

/-- The second corrugation function vanishes at zero amplitude. -/
theorem gamma2_zero_left (t : ℝ) : gamma2 0 t = 0 := by
  simp

/-- Factorization of `gamma1 s t` in terms of `phi1 t`. -/
theorem gamma1_eq_mul_phi1 (s t : ℝ) : gamma1 s t = s * phi1 t := by
  simp only [gamma1_apply, phi1_apply]
  ring

/-- Factorization of `gamma2 s t` in terms of `phi2 t`. -/
theorem gamma2_eq_mul_phi2 (s t : ℝ) : gamma2 s t = s ^ 2 * phi2 t := by
  simp only [gamma2_apply, phi2_apply]
  ring

/-- Smoothness of the normalized first profile `phi1` at any regularity order `m`. -/
theorem contDiff_phi1 {m : ℕ∞ω} : ContDiff ℝ m phi1 := by
  rw [phi1_def]
  fun_prop

/-- Smoothness of the normalized second profile `phi2` at any regularity order `m`. -/
theorem contDiff_phi2 {m : ℕ∞ω} : ContDiff ℝ m phi2 := by
  rw [phi2_def]
  fun_prop

/-- Smoothness of `Function.uncurry gamma1` on `ℝ × ℝ`. -/
theorem contDiff_gamma1 : ContDiff ℝ ∞ (Function.uncurry gamma1) := by
  have h : Function.uncurry gamma1 =
      fun p : ℝ × ℝ ↦ (p.1 / Real.pi) * Real.sin (2 * Real.pi * p.2) := by
    ext p
    rw [Function.uncurry_apply_pair, gamma1_apply]
  rw [h]
  fun_prop

/-- Smoothness of `Function.uncurry gamma2` on `ℝ × ℝ`. -/
theorem contDiff_gamma2 : ContDiff ℝ ∞ (Function.uncurry gamma2) := by
  have h : Function.uncurry gamma2 =
      fun p : ℝ × ℝ ↦ -(p.1 ^ 2 / (4 * Real.pi)) * Real.sin (4 * Real.pi * p.2) := by
    ext p
    rw [Function.uncurry_apply_pair, gamma2_apply]
  rw [h]
  fun_prop

/-- Exact partial derivative of `gamma1` with respect to `t`. -/
theorem hasDerivAt_gamma1_t (s t : ℝ) :
    HasDerivAt (gamma1 s) (2 * s * Real.cos (2 * Real.pi * t)) t := by
  have hsin : HasDerivAt (fun t' : ℝ ↦ Real.sin (2 * Real.pi * t'))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
  have h : HasDerivAt (gamma1 s)
      ((s / Real.pi) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t := by
    rw [gamma1_def]
    exact hsin.const_mul (s / Real.pi)
  refine h.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Exact partial derivative of `gamma2` with respect to `t`. -/
theorem hasDerivAt_gamma2_t (s t : ℝ) :
    HasDerivAt (gamma2 s) (-(s ^ 2) * Real.cos (4 * Real.pi * t)) t := by
  have hsin : HasDerivAt (fun t' : ℝ ↦ Real.sin (4 * Real.pi * t'))
      (Real.cos (4 * Real.pi * t) * (4 * Real.pi)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi)).sin
  have h : HasDerivAt (gamma2 s)
      (-(s ^ 2 / (4 * Real.pi)) * (Real.cos (4 * Real.pi * t) * (4 * Real.pi))) t := by
    rw [gamma2_def]
    exact hsin.const_mul (-(s ^ 2 / (4 * Real.pi)))
  refine h.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Exact partial derivative of `gamma1` with respect to `s`. -/
theorem hasDerivAt_gamma1_s (s t : ℝ) :
    HasDerivAt (fun s' ↦ gamma1 s' t) ((1 / Real.pi) * Real.sin (2 * Real.pi * t)) s := by
  have hfun : (fun s' ↦ gamma1 s' t) =
      fun s' : ℝ ↦ (s' / Real.pi) * Real.sin (2 * Real.pi * t) := by
    ext s'
    rw [gamma1_apply]
  rw [hfun]
  simpa using ((hasDerivAt_id s).div_const Real.pi).mul_const (Real.sin (2 * Real.pi * t))

/-- Exact partial derivative of `gamma2` with respect to `s`. -/
theorem hasDerivAt_gamma2_s (s t : ℝ) :
    HasDerivAt (fun s' ↦ gamma2 s' t) (-(s / (2 * Real.pi)) * Real.sin (4 * Real.pi * t)) s := by
  have hsq : HasDerivAt (fun s' : ℝ ↦ -(s' ^ 2 / (4 * Real.pi)))
      (-(2 * s / (4 * Real.pi))) s := by
    simpa using ((hasDerivAt_pow 2 s).div_const (4 * Real.pi)).fun_neg
  have h : HasDerivAt (fun s' ↦ gamma2 s' t)
      (-(2 * s / (4 * Real.pi)) * Real.sin (4 * Real.pi * t)) s := by
    have hfun : (fun s' ↦ gamma2 s' t) =
        fun s' : ℝ ↦ -(s' ^ 2 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t) := by
      ext s'
      rw [gamma2_apply]
    rw [hfun]
    exact hsq.mul_const (Real.sin (4 * Real.pi * t))
  refine h.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Closed form for `deriv (gamma1 s) t`. -/
theorem deriv_gamma1_t (s t : ℝ) :
    deriv (gamma1 s) t = 2 * s * Real.cos (2 * Real.pi * t) :=
  (hasDerivAt_gamma1_t s t).deriv

/-- Closed form for `deriv (gamma2 s) t`. -/
theorem deriv_gamma2_t (s t : ℝ) :
    deriv (gamma2 s) t = -(s ^ 2) * Real.cos (4 * Real.pi * t) :=
  (hasDerivAt_gamma2_t s t).deriv

/-- Closed form for `deriv (fun s' ↦ gamma1 s' t) s`. -/
theorem deriv_gamma1_s (s t : ℝ) :
    deriv (fun s' ↦ gamma1 s' t) s = (1 / Real.pi) * Real.sin (2 * Real.pi * t) :=
  (hasDerivAt_gamma1_s s t).deriv

/-- Closed form for `deriv (fun s' ↦ gamma2 s' t) s`. -/
theorem deriv_gamma2_s (s t : ℝ) :
    deriv (fun s' ↦ gamma2 s' t) s = -(s / (2 * Real.pi)) * Real.sin (4 * Real.pi * t) :=
  (hasDerivAt_gamma2_s s t).deriv

/-- Fundamental quadratic relation
$\partial_t \Gamma_2(s, t) + \frac{1}{2}(\partial_t \Gamma_1(s, t))^2 = s^2$. -/
theorem gamma_relation (s t : ℝ) :
    deriv (gamma2 s) t + (1 / 2) * (deriv (gamma1 s) t) ^ 2 = s ^ 2 := by
  rw [deriv_gamma2_t, deriv_gamma1_t]
  have hcos : Real.cos (4 * Real.pi * t) = 2 * Real.cos (2 * Real.pi * t) ^ 2 - 1 := by
    rw [show (4 * Real.pi * t : ℝ) = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]
  rw [hcos]
  ring

private lemma iterate_deriv_phi1 (k : ℕ) (t : ℝ) :
    deriv^[k] phi1 t =
      (1 / Real.pi) * (2 * Real.pi) ^ k * iteratedDeriv k Real.sin (2 * Real.pi * t) := by
  rw [← iteratedDeriv_eq_iterate, phi1_def, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul Real.contDiff_sin]
  ring

private lemma iterate_deriv_phi2 (k : ℕ) (t : ℝ) :
    deriv^[k] phi2 t =
      -(1 / (4 * Real.pi)) * (4 * Real.pi) ^ k * iteratedDeriv k Real.sin (4 * Real.pi * t) := by
  rw [← iteratedDeriv_eq_iterate, phi2_def, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul Real.contDiff_sin]
  ring

private lemma iterate_deriv_gamma1_eq (k : ℕ) (s t : ℝ) :
    deriv^[k] (gamma1 s) t = s * deriv^[k] phi1 t := by
  have h : gamma1 s = fun t' ↦ s * phi1 t' := funext (gamma1_eq_mul_phi1 s)
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, h, iteratedDeriv_const_mul_field]

private lemma iterate_deriv_gamma2_eq (k : ℕ) (s t : ℝ) :
    deriv^[k] (gamma2 s) t = s ^ 2 * deriv^[k] phi2 t := by
  have h : gamma2 s = fun t' ↦ s ^ 2 * phi2 t' := funext (gamma2_eq_mul_phi2 s)
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, h, iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_sin_two (x : ℝ) :
    iteratedDeriv 2 Real.sin x = -Real.sin x := by
  simp [iteratedDeriv_succ']

private lemma iteratedDeriv_sin_three (x : ℝ) :
    iteratedDeriv 3 Real.sin x = -Real.cos x := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 Real.sin = fun y ↦ -Real.sin y from
    funext iteratedDeriv_sin_two]
  simp

/-- Uniform bound on the `k`-th derivative of `phi1`:
`|(deriv^[k] phi1) t| ≤ (1 / π) * (2 * π) ^ k`. -/
theorem abs_iterate_deriv_phi1_le (k : ℕ) (t : ℝ) :
    |deriv^[k] phi1 t| ≤ (1 / Real.pi) * (2 * Real.pi) ^ k := by
  rw [iterate_deriv_phi1, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_sin_le_one k (2 * Real.pi * t))
    (by positivity)

/-- Uniform bound on the `k`-th derivative of `phi2`:
`|(deriv^[k] phi2) t| ≤ (1 / (4 * π)) * (4 * π) ^ k`. -/
theorem abs_iterate_deriv_phi2_le (k : ℕ) (t : ℝ) :
    |deriv^[k] phi2 t| ≤ (1 / (4 * Real.pi)) * (4 * Real.pi) ^ k := by
  rw [iterate_deriv_phi2, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_sin_le_one k (4 * Real.pi * t))
    (by positivity)

/-- Zeroth $t$-derivative of `gamma1`. -/
theorem iterate_deriv_zero_gamma1 (s t : ℝ) :
    deriv^[0] (gamma1 s) t = (s / Real.pi) * Real.sin (2 * Real.pi * t) := by
  rw [Function.iterate_zero_apply, gamma1_apply]

/-- First $t$-derivative of `gamma1`. -/
theorem iterate_deriv_one_gamma1 (s t : ℝ) :
    deriv^[1] (gamma1 s) t = 2 * s * Real.cos (2 * Real.pi * t) := by
  rw [Function.iterate_one, deriv_gamma1_t]

/-- Second $t$-derivative of `gamma1`. -/
theorem iterate_deriv_two_gamma1 (s t : ℝ) :
    deriv^[2] (gamma1 s) t = -(4 * Real.pi * s) * Real.sin (2 * Real.pi * t) := by
  rw [iterate_deriv_gamma1_eq, iterate_deriv_phi1, iteratedDeriv_sin_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Third $t$-derivative of `gamma1`. -/
theorem iterate_deriv_three_gamma1 (s t : ℝ) :
    deriv^[3] (gamma1 s) t = -(8 * Real.pi ^ 2 * s) * Real.cos (2 * Real.pi * t) := by
  rw [iterate_deriv_gamma1_eq, iterate_deriv_phi1, iteratedDeriv_sin_three]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Zeroth $t$-derivative of `gamma2`. -/
theorem iterate_deriv_zero_gamma2 (s t : ℝ) :
    deriv^[0] (gamma2 s) t = -(s ^ 2 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t) := by
  rw [Function.iterate_zero_apply, gamma2_apply]

/-- First $t$-derivative of `gamma2`. -/
theorem iterate_deriv_one_gamma2 (s t : ℝ) :
    deriv^[1] (gamma2 s) t = -(s ^ 2) * Real.cos (4 * Real.pi * t) := by
  rw [Function.iterate_one, deriv_gamma2_t]

/-- Second $t$-derivative of `gamma2`. -/
theorem iterate_deriv_two_gamma2 (s t : ℝ) :
    deriv^[2] (gamma2 s) t = 4 * Real.pi * s ^ 2 * Real.sin (4 * Real.pi * t) := by
  rw [iterate_deriv_gamma2_eq, iterate_deriv_phi2, iteratedDeriv_sin_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Third $t$-derivative of `gamma2`. -/
theorem iterate_deriv_three_gamma2 (s t : ℝ) :
    deriv^[3] (gamma2 s) t = 16 * Real.pi ^ 2 * s ^ 2 * Real.cos (4 * Real.pi * t) := by
  rw [iterate_deriv_gamma2_eq, iterate_deriv_phi2, iteratedDeriv_sin_three]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma deriv_s_iterate_deriv_gamma1_eq (k : ℕ) (s t : ℝ) :
    deriv (fun s' ↦ deriv^[k] (gamma1 s') t) s = deriv^[k] phi1 t := by
  have h : (fun s' ↦ deriv^[k] (gamma1 s') t) = fun s' ↦ s' * deriv^[k] phi1 t :=
    funext fun s' ↦ iterate_deriv_gamma1_eq k s' t
  rw [h]
  exact ((hasDerivAt_id s).mul_const (deriv^[k] phi1 t)).deriv.trans (one_mul _)

private lemma deriv_s_iterate_deriv_gamma2_eq (k : ℕ) (s t : ℝ) :
    deriv (fun s' ↦ deriv^[k] (gamma2 s') t) s = 2 * s * deriv^[k] phi2 t := by
  have h : (fun s' ↦ deriv^[k] (gamma2 s') t) = fun s' ↦ s' ^ 2 * deriv^[k] phi2 t :=
    funext fun s' ↦ iterate_deriv_gamma2_eq k s' t
  rw [h]
  have hd := ((hasDerivAt_pow 2 s).mul_const (deriv^[k] phi2 t)).deriv
  rw [hd]
  norm_num

/-- Mixed derivative $\partial_s \partial_t^0 \Gamma_1(s, t)$. -/
theorem deriv_s_iterate_deriv_zero_gamma1 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[0] (gamma1 s') t) s = (1 / Real.pi) * Real.sin (2 * Real.pi * t) :=
  deriv_gamma1_s s t

/-- Mixed derivative $\partial_s \partial_t^1 \Gamma_1(s, t)$. -/
theorem deriv_s_iterate_deriv_one_gamma1 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[1] (gamma1 s') t) s = 2 * Real.cos (2 * Real.pi * t) := by
  rw [deriv_s_iterate_deriv_gamma1_eq, iterate_deriv_phi1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [pow_one, iteratedDeriv_one, Real.deriv_sin]
  field_simp

/-- Mixed derivative $\partial_s \partial_t^2 \Gamma_1(s, t)$. -/
theorem deriv_s_iterate_deriv_two_gamma1 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[2] (gamma1 s') t) s = -(4 * Real.pi) * Real.sin (2 * Real.pi * t) := by
  rw [deriv_s_iterate_deriv_gamma1_eq, iterate_deriv_phi1, iteratedDeriv_sin_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Mixed derivative $\partial_s \partial_t^3 \Gamma_1(s, t)$. -/
theorem deriv_s_iterate_deriv_three_gamma1 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[3] (gamma1 s') t) s =
      -(8 * Real.pi ^ 2) * Real.cos (2 * Real.pi * t) := by
  rw [deriv_s_iterate_deriv_gamma1_eq, iterate_deriv_phi1, iteratedDeriv_sin_three]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Second $s$-derivative of $\partial_t^k \Gamma_1(s, t)$ vanishes identically for every $k$. -/
theorem iterate_deriv_two_s_iterate_deriv_gamma1 (k : ℕ) (s t : ℝ) :
    deriv^[2] (fun s' ↦ deriv^[k] (gamma1 s') t) s = 0 := by
  have h : (deriv fun s' ↦ deriv^[k] (gamma1 s') t) = fun _ ↦ deriv^[k] phi1 t :=
    funext fun s' ↦ deriv_s_iterate_deriv_gamma1_eq k s' t
  rw [Function.iterate_succ_apply', Function.iterate_one, h, deriv_const']

/-- Mixed derivative $\partial_s \partial_t^0 \Gamma_2(s, t)$. -/
theorem deriv_s_iterate_deriv_zero_gamma2 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[0] (gamma2 s') t) s =
      -(s / (2 * Real.pi)) * Real.sin (4 * Real.pi * t) :=
  deriv_gamma2_s s t

/-- Mixed derivative $\partial_s \partial_t^1 \Gamma_2(s, t)$. -/
theorem deriv_s_iterate_deriv_one_gamma2 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[1] (gamma2 s') t) s = -(2 * s) * Real.cos (4 * Real.pi * t) := by
  rw [deriv_s_iterate_deriv_gamma2_eq, iterate_deriv_phi2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [pow_one, iteratedDeriv_one, Real.deriv_sin]
  field_simp

/-- Mixed derivative $\partial_s \partial_t^2 \Gamma_2(s, t)$. -/
theorem deriv_s_iterate_deriv_two_gamma2 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[2] (gamma2 s') t) s = 8 * Real.pi * s * Real.sin (4 * Real.pi * t) := by
  rw [deriv_s_iterate_deriv_gamma2_eq, iterate_deriv_phi2, iteratedDeriv_sin_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Mixed derivative $\partial_s \partial_t^3 \Gamma_2(s, t)$. -/
theorem deriv_s_iterate_deriv_three_gamma2 (s t : ℝ) :
    deriv (fun s' ↦ deriv^[3] (gamma2 s') t) s =
      32 * Real.pi ^ 2 * s * Real.cos (4 * Real.pi * t) := by
  rw [deriv_s_iterate_deriv_gamma2_eq, iterate_deriv_phi2, iteratedDeriv_sin_three]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma iterate_deriv_two_s_iterate_deriv_gamma2_eq (k : ℕ) (s t : ℝ) :
    deriv^[2] (fun s' ↦ deriv^[k] (gamma2 s') t) s = 2 * deriv^[k] phi2 t := by
  have h : (deriv fun s' ↦ deriv^[k] (gamma2 s') t) =
      fun s' ↦ s' * (2 * deriv^[k] phi2 t) :=
    funext fun s' ↦ by rw [deriv_s_iterate_deriv_gamma2_eq]; ring
  rw [Function.iterate_succ_apply', Function.iterate_one, h]
  exact ((hasDerivAt_id s).mul_const (2 * deriv^[k] phi2 t)).deriv.trans (one_mul _)

/-- Mixed derivative $\partial_s^2 \partial_t^0 \Gamma_2(s, t)$. -/
theorem iterate_deriv_two_s_iterate_deriv_zero_gamma2 (s t : ℝ) :
    deriv^[2] (fun s' ↦ deriv^[0] (gamma2 s') t) s =
      -(1 / (2 * Real.pi)) * Real.sin (4 * Real.pi * t) := by
  rw [iterate_deriv_two_s_iterate_deriv_gamma2_eq, Function.iterate_zero_apply, phi2_apply]
  ring

/-- Mixed derivative $\partial_s^2 \partial_t^1 \Gamma_2(s, t)$. -/
theorem iterate_deriv_two_s_iterate_deriv_one_gamma2 (s t : ℝ) :
    deriv^[2] (fun s' ↦ deriv^[1] (gamma2 s') t) s = -2 * Real.cos (4 * Real.pi * t) := by
  rw [iterate_deriv_two_s_iterate_deriv_gamma2_eq, iterate_deriv_phi2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [pow_one, iteratedDeriv_one, Real.deriv_sin]
  field_simp

/-- Mixed derivative $\partial_s^2 \partial_t^2 \Gamma_2(s, t)$. -/
theorem iterate_deriv_two_s_iterate_deriv_two_gamma2 (s t : ℝ) :
    deriv^[2] (fun s' ↦ deriv^[2] (gamma2 s') t) s = 8 * Real.pi * Real.sin (4 * Real.pi * t) := by
  rw [iterate_deriv_two_s_iterate_deriv_gamma2_eq, iterate_deriv_phi2, iteratedDeriv_sin_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Mixed derivative $\partial_s^2 \partial_t^3 \Gamma_2(s, t)$. -/
theorem iterate_deriv_two_s_iterate_deriv_three_gamma2 (s t : ℝ) :
    deriv^[2] (fun s' ↦ deriv^[3] (gamma2 s') t) s =
      32 * Real.pi ^ 2 * Real.cos (4 * Real.pi * t) := by
  rw [iterate_deriv_two_s_iterate_deriv_gamma2_eq, iterate_deriv_phi2, iteratedDeriv_sin_three]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Pointwise bound $|\Gamma_1(s, t)| \le |s|$. -/
theorem abs_gamma1_le (s t : ℝ) : |gamma1 s t| ≤ |s| := by
  rw [gamma1_eq_mul_phi1, abs_mul]
  have hphi : |phi1 t| ≤ 1 := by
    have h := abs_iterate_deriv_phi1_le 0 t
    rw [Function.iterate_zero_apply, pow_zero, mul_one] at h
    have hpi : (1 / Real.pi : ℝ) ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    exact h.trans hpi
  simpa using mul_le_mul_of_nonneg_left hphi (abs_nonneg s)

/-- Pointwise bound $|\Gamma_2(s, t)| \le s^2$. -/
theorem abs_gamma2_le (s t : ℝ) : |gamma2 s t| ≤ s ^ 2 := by
  rw [gamma2_eq_mul_phi2, abs_mul, abs_sq]
  have hphi : |phi2 t| ≤ 1 := by
    have h := abs_iterate_deriv_phi2_le 0 t
    rw [Function.iterate_zero_apply, pow_zero, mul_one] at h
    have hpi : (1 / (4 * Real.pi) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    exact h.trans hpi
  simpa using mul_le_mul_of_nonneg_left hphi (sq_nonneg s)

/-- Derivative coefficient bound `(1 / π) * (2 * π) ^ k ≤ 8 * π ^ 2` for `k ≤ 3`. -/
theorem phi1_deriv_bound_of_le_three {k : ℕ} (hk : k ≤ 3) :
    (1 / Real.pi) * (2 * Real.pi) ^ k ≤ 8 * Real.pi ^ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := Real.pi_pos
  rcases k with _ | _ | _ | _ | k
  · simp only [pow_zero, mul_one]
    rw [div_le_iff₀ hpi0]
    nlinarith
  · rw [show (1 / Real.pi) * (2 * Real.pi) ^ 1 = 2 by field_simp]
    nlinarith
  · rw [show (1 / Real.pi) * (2 * Real.pi) ^ 2 = 4 * Real.pi by field_simp; ring]
    nlinarith
  · exact (show (1 / Real.pi) * (2 * Real.pi) ^ 3 = 8 * Real.pi ^ 2 by
      field_simp; ring).le
  · exfalso
    omega

/-- Derivative coefficient bound `(1 / (4 * π)) * (4 * π) ^ k ≤ 16 * π ^ 2` for `k ≤ 3`. -/
theorem phi2_deriv_bound_of_le_three {k : ℕ} (hk : k ≤ 3) :
    (1 / (4 * Real.pi)) * (4 * Real.pi) ^ k ≤ 16 * Real.pi ^ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases k with _ | _ | _ | _ | k
  · simp only [pow_zero, mul_one]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [show (1 / (4 * Real.pi)) * (4 * Real.pi) ^ 1 = 1 by field_simp]
    nlinarith
  · rw [show (1 / (4 * Real.pi)) * (4 * Real.pi) ^ 2 = 4 * Real.pi by field_simp]
    nlinarith
  · exact (show (1 / (4 * Real.pi)) * (4 * Real.pi) ^ 3 = 16 * Real.pi ^ 2 by
      field_simp; ring).le
  · exfalso
    omega

/-- Uniform bound $|\partial_t^k \Gamma_1(s, t)| \le 8 \pi^2 |s|$ for $k \le 3$. -/
theorem abs_iterate_deriv_gamma1_le {k : ℕ} (hk : k ≤ 3) (s t : ℝ) :
    |deriv^[k] (gamma1 s) t| ≤ 8 * Real.pi ^ 2 * |s| := by
  rw [iterate_deriv_gamma1_eq, abs_mul]
  have h := (abs_iterate_deriv_phi1_le k t).trans (phi1_deriv_bound_of_le_three hk)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h (abs_nonneg s)

/-- Uniform bound $|\partial_s \partial_t^k \Gamma_1(s, t)| \le 8 \pi^2$ for $k \le 3$. -/
theorem abs_deriv_s_iterate_deriv_gamma1_le {k : ℕ} (hk : k ≤ 3) (s t : ℝ) :
    |deriv (fun s' ↦ deriv^[k] (gamma1 s') t) s| ≤ 8 * Real.pi ^ 2 := by
  rw [deriv_s_iterate_deriv_gamma1_eq]
  exact (abs_iterate_deriv_phi1_le k t).trans (phi1_deriv_bound_of_le_three hk)

/-- Uniform bound $|\partial_t^k \Gamma_2(s, t)| \le 16 \pi^2 s^2$ for $k \le 3$. -/
theorem abs_iterate_deriv_gamma2_le {k : ℕ} (hk : k ≤ 3) (s t : ℝ) :
    |deriv^[k] (gamma2 s) t| ≤ 16 * Real.pi ^ 2 * s ^ 2 := by
  rw [iterate_deriv_gamma2_eq, abs_mul, abs_sq]
  have h := (abs_iterate_deriv_phi2_le k t).trans (phi2_deriv_bound_of_le_three hk)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h (sq_nonneg s)

/-- Uniform bound $|\partial_s \partial_t^k \Gamma_2(s, t)| \le 32 \pi^2 |s|$ for $k \le 3$. -/
theorem abs_deriv_s_iterate_deriv_gamma2_le {k : ℕ} (hk : k ≤ 3) (s t : ℝ) :
    |deriv (fun s' ↦ deriv^[k] (gamma2 s') t) s| ≤ 32 * Real.pi ^ 2 * |s| := by
  rw [deriv_s_iterate_deriv_gamma2_eq, abs_mul, abs_mul, abs_two]
  have h := (abs_iterate_deriv_phi2_le k t).trans (phi2_deriv_bound_of_le_three hk)
  calc 2 * |s| * |deriv^[k] phi2 t|
      ≤ 2 * |s| * (16 * Real.pi ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 32 * Real.pi ^ 2 * |s| := by ring

/-- Uniform bound $|\partial_s^2 \partial_t^k \Gamma_2(s, t)| \le 32 \pi^2$ for $k \le 3$. -/
theorem abs_iterate_deriv_two_s_iterate_deriv_gamma2_le {k : ℕ} (hk : k ≤ 3) (s t : ℝ) :
    |deriv^[2] (fun s' ↦ deriv^[k] (gamma2 s') t) s| ≤ 32 * Real.pi ^ 2 := by
  rw [iterate_deriv_two_s_iterate_deriv_gamma2_eq, abs_mul, abs_two]
  have h := (abs_iterate_deriv_phi2_le k t).trans (phi2_deriv_bound_of_le_three hk)
  linarith

end Papers.arxiv_2403_09356

end

end
