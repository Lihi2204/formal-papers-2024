module

/- Source paper attribution (adapted work):
   Adapted from: Ali Hasan Ali and Zsolt Páles, "Hermite-type interpolation in terms of
   exponential polynomials", arXiv:2412.07925 (v1, 2024-12-10), https://arxiv.org/abs/2412.07925.
   Copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Errata and Repaired Formulas for Hermite-Type Interpolation (`arXiv:2412.07925`)

Counterexamples on canonical Mathlib carriers refuting two literal statement discrepancies in
Ali Hasan Ali and Zsolt Páles, *Hermite-type interpolation in terms of exponential polynomials*
(`arXiv:2412.07925v1`), together with the repaired formulas.

## Main declarations

* `HermiteInterp.not_cor1T_literal`: counterexample disproving the literal displayed formula of
  `\Cor{1T}` (`(f'' - f)(t)` inside both integrands) at `I = Set.univ`, `a₁ = 0`, `a₂ = π / 2`,
  `f = fun _ ↦ 1`, `x = π`.
* `HermiteInterp.cor1T_repaired`: proof of the repaired two-point trigonometric interpolation
  formula with `(f'' + f)(t)` inside both integrands for all `f ∈ C^2(I)` and `a₁, a₂, x ∈ I`.
* `HermiteInterp.exa5T_det_eq`: exact algebraic evaluation of the `3 × 3` trigonometric
  interpolation determinant with `-4` for all real triples `(a₁, a₂, a₃)`.
* `HermiteInterp.not_exa5T_det_literal`: counterexample disproving the literal `+4` sign in the
  determinant identity of `\Exa{5T}` at `I = Set.univ`, `(a₁, a₂, a₃) = (0, π / 3, π)`.

## Source correspondence

* `\Cor{1T}` (`\label{C1T}`, lines 789–797 of `main.tex`, `arXiv:2412.07925v1`): literal integrand
  `(f'' - f)(t)` vs repaired `(f'' + f)(t)`.
* `\Exa{5T}` (`\label{Ex5T}`, lines 601–626 of `main.tex`, `arXiv:2412.07925v1`): literal `+4`
  sign in the determinant identity vs exact `-4` sign.

## Formalization Notes

* Statement discrepancy 1 (`\label{C1T}`, `arXiv:2412.07925v1`): the displayed formula writes
  `(f'' - f)(t)` inside both integrands (carried over from the hyperbolic corollary `\Cor{1H}`)
  instead of `(D_c f)(t) = (f'' + f)(t)` for `c = (1, 0, 1)`. Disproved by
  `HermiteInterp.not_cor1T_literal` and repaired by `HermiteInterp.cor1T_repaired`.
* Statement discrepancy 2 (`\label{Ex5T}`, `arXiv:2412.07925v1`): the displayed determinant
  factorization writes `+4 \sin((a₁ - a₃)/2) \sin((a₂ - a₁)/2) \sin((a₃ - a₂)/2)` (carried over
  from the hyperbolic example `\Exa{5H}`) instead of `-4` times that product (and also prints
  `W_{a₁,a₂,a₃}^{1,1,1}(1,\cosh,\sinh)` on the left-hand side for the trigonometric matrix).
  Disproved by `HermiteInterp.not_exa5T_det_literal` and repaired by `HermiteInterp.exa5T_det_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2412_07925.HermiteInterp

/-- Refutation of the literal displayed two-point trigonometric interpolation formula with
`(f'' - f)(t)` inside both integrands: on `I = Set.univ`, `a₁ = 0`, `a₂ = π / 2`, `f = fun _ ↦ 1`,
and `x = π`, every hypothesis holds while the left-hand side is `1` and the right-hand side is
`(1 + ∫ t in 0..π, sin t) * (-1) + 0 = -3 ≠ 1`. -/
theorem not_cor1T_literal :
    ¬ (∀ (I : Set ℝ), I.Nonempty → IsOpen I → Convex ℝ I →
      ∀ (a₁ a₂ : ℝ), a₁ ∈ I → a₂ ∈ I → Real.sin (a₁ - a₂) ≠ 0 →
      ∀ (f : ℝ → ℂ), ContDiffOn ℝ 2 f I → ∀ x ∈ I,
        f x = (f a₁ + ∫ t in a₁..x, (iteratedDeriv 2 f t - f t) * (Real.sin (a₁ - t) : ℂ)) *
            ((Real.sin (x - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ) +
          (f a₂ + ∫ t in a₂..x, (iteratedDeriv 2 f t - f t) * (Real.sin (a₂ - t) : ℂ)) *
            ((Real.sin (x - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ)) := by
  intro h
  have hsin : Real.sin (0 - Real.pi / 2) ≠ 0 := by
    rw [zero_sub, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have h1 := h Set.univ Set.univ_nonempty isOpen_univ convex_univ 0 (Real.pi / 2)
    (Set.mem_univ _) (Set.mem_univ _) hsin (fun _ ↦ (1 : ℂ)) contDiffOn_const Real.pi
    (Set.mem_univ _)
  have hint :
      (∫ t in (0 : ℝ)..Real.pi,
        (iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℂ)) t - 1) * (Real.sin (0 - t) : ℂ)) = 2 := by
    have hfun :
        (fun t : ℝ ↦
          (iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℂ)) t - 1) * (Real.sin (0 - t) : ℂ)) =
          fun t : ℝ ↦ (Real.sin t : ℂ) := by
      ext t
      rw [iteratedDeriv_const]
      simp [Real.sin_neg]
    rw [hfun, intervalIntegral.integral_ofReal, integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  have hratio1 : Real.sin (Real.pi - Real.pi / 2) / Real.sin (0 - Real.pi / 2) = -1 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, zero_sub, Real.sin_neg,
      Real.sin_pi_div_two]
    norm_num
  have hratio2 : Real.sin (Real.pi - 0) / Real.sin (Real.pi / 2 - 0) = 0 := by
    simp
  rw [hint, hratio1, hratio2] at h1
  norm_num at h1

private lemma integral_add_iteratedDeriv_two_mul_sin {I : Set ℝ} (hIo : IsOpen I)
    (hIc : Convex ℝ I) {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f I) :
    f a + ∫ t in a..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a - t) : ℂ) =
      deriv f x * (Real.sin (a - x) : ℂ) + f x * (Real.cos (a - x) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ deriv f t * (Real.sin (a - t) : ℂ) + f t * (Real.cos (a - t) : ℂ)
  have hsub : Set.uIcc a x ⊆ I := hIc.ordConnected.uIcc_subset ha hx
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have h1_eq : Set.EqOn (iteratedDerivWithin 1 f I) (deriv f) I := fun y hy ↦ by
    rw [iteratedDerivWithin_of_isOpen hIo hy, iteratedDeriv_one]
  have hdf_diff : DifferentiableOn ℝ (deriv f) I :=
    (hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hIo.uniqueDiffOn).congr
      h1_eq.symm
  have hderiv : ∀ t ∈ Set.uIcc a x,
      HasDerivAt g ((iteratedDeriv 2 f t + f t) * (Real.sin (a - t) : ℂ)) t := by
    intro t ht
    have htI : t ∈ I := hsub ht
    have hft : HasDerivAt f (deriv f t) t :=
      (hf_diff.differentiableAt (hIo.mem_nhds htI)).hasDerivAt
    have hdft : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdf_diff.differentiableAt (hIo.mem_nhds htI)).hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ ↦ a - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub a
    have hsin_t : HasDerivAt (fun u : ℝ ↦ (Real.sin (a - u) : ℂ)) (-(Real.cos (a - t) : ℂ)) t := by
      have hreal : HasDerivAt (fun u : ℝ ↦ Real.sin (a - u)) (Real.cos (a - t) * (-1)) t :=
        (Real.hasDerivAt_sin (a - t)).comp t hlin
      simpa using hreal.ofReal_comp
    have hcos_t : HasDerivAt (fun u : ℝ ↦ (Real.cos (a - u) : ℂ)) (Real.sin (a - t) : ℂ) t := by
      have hreal : HasDerivAt (fun u : ℝ ↦ Real.cos (a - u)) (-Real.sin (a - t) * (-1)) t :=
        (Real.hasDerivAt_cos (a - t)).comp t hlin
      simpa using hreal.ofReal_comp
    convert (hdft.mul hsin_t).add (hft.mul hcos_t) using 1
    ring
  have h2_eq : Set.EqOn (iteratedDerivWithin 2 f I) (iteratedDeriv 2 f) I :=
    iteratedDerivWithin_of_isOpen hIo
  have h2_cont : ContinuousOn (iteratedDeriv 2 f) I :=
    (hf.continuousOn_iteratedDerivWithin (m := 2) le_rfl hIo.uniqueDiffOn).congr h2_eq.symm
  have hint_cont : ContinuousOn
      (fun t ↦ (iteratedDeriv 2 f t + f t) * (Real.sin (a - t) : ℂ)) (Set.uIcc a x) := by
    refine ((h2_cont.add hf.continuousOn).mul ?_).mono hsub
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.sub continuous_id))).continuousOn
  have hint :
      ∫ t in a..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a - t) : ℂ) = g x - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable
  have hga : g a = f a := by
    simp [g]
  rw [hint, hga]
  ring

/-- Repaired two-point trigonometric interpolation formula for `C^2` functions on an open real
interval `I`: replacing `(f'' - f)(t)` by `(f'' + f)(t)` inside both integrands makes the
identity hold for all `a₁, a₂, x ∈ I` with `sin (a₁ - a₂) ≠ 0` and all `f ∈ C^2(I)`. -/
theorem cor1T_repaired {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hsin : Real.sin (a₁ - a₂) ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f I) {x : ℝ} (hx : x ∈ I) :
    f x = (f a₁ + ∫ t in a₁..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a₁ - t) : ℂ)) *
        ((Real.sin (x - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ) +
      (f a₂ + ∫ t in a₂..x, (iteratedDeriv 2 f t + f t) * (Real.sin (a₂ - t) : ℂ)) *
        ((Real.sin (x - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ) := by
  rw [integral_add_iteratedDeriv_two_mul_sin hIo hIc ha₁ hx hf,
    integral_add_iteratedDeriv_two_mul_sin hIo hIc ha₂ hx hf]
  have hsin_c : (Real.sin (a₁ - a₂) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hneg : Real.sin (a₂ - a₁) = -Real.sin (a₁ - a₂) := by
    rw [← Real.sin_neg, neg_sub]
  have htrig : Real.cos (a₁ - x) * Real.sin (x - a₂) - Real.cos (a₂ - x) * Real.sin (x - a₁) =
      Real.sin (a₁ - a₂) := by
    rw [← Real.cos_neg (a₁ - x), neg_sub, ← Real.cos_neg (a₂ - x), neg_sub]
    have hsub := Real.sin_sub (x - a₂) (x - a₁)
    rw [show (x - a₂) - (x - a₁) = a₁ - a₂ by ring] at hsub
    linarith
  have hsin1 : Real.sin (a₁ - x) = -Real.sin (x - a₁) := by
    rw [← Real.sin_neg, neg_sub]
  have hsin2 : Real.sin (a₂ - x) = -Real.sin (x - a₂) := by
    rw [← Real.sin_neg, neg_sub]
  rw [hneg, hsin1, hsin2]
  simp only [Complex.ofReal_div, Complex.ofReal_neg]
  have htrig_c : (Real.cos (a₁ - x) : ℂ) * (Real.sin (x - a₂) : ℂ) -
      (Real.cos (a₂ - x) : ℂ) * (Real.sin (x - a₁) : ℂ) = (Real.sin (a₁ - a₂) : ℂ) := by
    exact_mod_cast htrig
  field_simp [hsin_c]
  linear_combination -f x * htrig_c

/-- Exact trigonometric evaluation of the `3 × 3` interpolation determinant for all real triples
`(a₁, a₂, a₃)`: the determinant equals
`-4 * sin ((a₁ - a₃) / 2) * sin ((a₂ - a₁) / 2) * sin ((a₃ - a₂) / 2)`. -/
theorem exa5T_det_eq (a₁ a₂ a₃ : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, _ => 1
      | 1, 0 => Real.cos (a₁ - a₃)
      | 1, 1 => Real.cos (a₂ - a₃)
      | 1, 2 => 1
      | 2, 0 => Real.sin (a₁ - a₃)
      | 2, 1 => Real.sin (a₂ - a₃)
      | 2, 2 => 0) =
      -4 * Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
        Real.sin ((a₃ - a₂) / 2) := by
  rw [Matrix.det_fin_three]
  dsimp only [Matrix.of_apply]
  have hcross : Real.cos (a₁ - a₃) * Real.sin (a₂ - a₃) -
      Real.cos (a₂ - a₃) * Real.sin (a₁ - a₃) = Real.sin (a₂ - a₁) := by
    have h := Real.sin_sub (a₂ - a₃) (a₁ - a₃)
    rw [show (a₂ - a₃) - (a₁ - a₃) = a₂ - a₁ by ring] at h
    linarith
  have hdet_sum :
      1 * Real.cos (a₂ - a₃) * 0 - 1 * 1 * Real.sin (a₂ - a₃) -
          1 * Real.cos (a₁ - a₃) * 0 + 1 * 1 * Real.sin (a₁ - a₃) +
          1 * Real.cos (a₁ - a₃) * Real.sin (a₂ - a₃) -
          1 * Real.cos (a₂ - a₃) * Real.sin (a₁ - a₃) =
        Real.sin (a₃ - a₂) + Real.sin (a₁ - a₃) + Real.sin (a₂ - a₁) := by
    have hneg : -Real.sin (a₂ - a₃) = Real.sin (a₃ - a₂) := by
      rw [← Real.sin_neg, neg_sub]
    linear_combination hcross + hneg
  rw [hdet_sum]
  let u := (a₂ - a₁) / 2
  let v := (a₃ - a₂) / 2
  have ha32 : a₃ - a₂ = 2 * v := by ring
  have ha21 : a₂ - a₁ = 2 * u := by ring
  have ha13 : a₁ - a₃ = -(2 * (u + v)) := by ring
  have ha13_half : (a₁ - a₃) / 2 = -(u + v) := by ring
  have ha21_half : (a₂ - a₁) / 2 = u := rfl
  have ha32_half : (a₃ - a₂) / 2 = v := rfl
  rw [ha13_half, ha21_half, ha32_half, ha32, ha21, ha13]
  rw [Real.sin_neg, Real.sin_neg, Real.sin_two_mul v, Real.sin_two_mul u,
    Real.sin_two_mul (u + v), Real.sin_add u v, Real.cos_add u v]
  have hu : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hv : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  linear_combination
    -(2 * Real.sin u * Real.cos u * hv + 2 * Real.sin v * Real.cos v * hu)

/-- Refutation of the literal `+4` sign in the `3 × 3` trigonometric determinant identity:
on `I = Set.univ` with `a₁ = 0 < a₂ = π / 3 < a₃ = π`, the product
`sin ((a₁ - a₃) / 2) * sin ((a₂ - a₁) / 2) * sin ((a₃ - a₂) / 2) = -√3 / 4 ≠ 0`, whereas
the determinant equals `√3` rather than `4 * (-√3 / 4) = -√3`. -/
theorem not_exa5T_det_literal :
    ¬ (∀ (I : Set ℝ), I.Nonempty → IsOpen I → Convex ℝ I →
      ∀ (a₁ a₂ a₃ : ℝ), a₁ ∈ I → a₂ ∈ I → a₃ ∈ I →
      a₁ < a₂ → a₂ < a₃ →
      Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) * Real.sin ((a₃ - a₂) / 2) ≠ 0 →
      Matrix.det (Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, _ => 1
        | 1, 0 => Real.cos (a₁ - a₃)
        | 1, 1 => Real.cos (a₂ - a₃)
        | 1, 2 => 1
        | 2, 0 => Real.sin (a₁ - a₃)
        | 2, 1 => Real.sin (a₂ - a₃)
        | 2, 2 => 0) =
        4 * Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
          Real.sin ((a₃ - a₂) / 2)) := by
  intro h
  have h12 : (0 : ℝ) < Real.pi / 3 := by positivity
  have h23 : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have hprod :
      Real.sin ((0 - Real.pi) / 2) * Real.sin ((Real.pi / 3 - 0) / 2) *
        Real.sin ((Real.pi - Real.pi / 3) / 2) = -Real.sqrt 3 / 4 := by
    rw [show (0 - Real.pi) / 2 = -(Real.pi / 2) by ring,
      show (Real.pi / 3 - 0) / 2 = Real.pi / 6 by ring,
      show (Real.pi - Real.pi / 3) / 2 = Real.pi / 3 by ring,
      Real.sin_neg, Real.sin_pi_div_two, Real.sin_pi_div_six, Real.sin_pi_div_three]
    ring
  have hne :
      Real.sin ((0 - Real.pi) / 2) * Real.sin ((Real.pi / 3 - 0) / 2) *
        Real.sin ((Real.pi - Real.pi / 3) / 2) ≠ 0 := by
    rw [hprod]
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hdet := h Set.univ Set.univ_nonempty isOpen_univ convex_univ 0 (Real.pi / 3) Real.pi
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) h12 h23 hne
  rw [exa5T_det_eq 0 (Real.pi / 3) Real.pi] at hdet
  have hzero :
      Real.sin ((0 - Real.pi) / 2) * Real.sin ((Real.pi / 3 - 0) / 2) *
        Real.sin ((Real.pi - Real.pi / 3) / 2) = 0 := by
    linarith
  exact hne hzero

end Papers.arxiv_2412_07925.HermiteInterp
