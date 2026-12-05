module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Gonzalo Cao Labora, "An
   approach to Borwein integrals from the point of view of residue theory", arXiv:2407.15856
   (v1), https://arxiv.org/abs/2407.15856v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BorweinIntegral
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.SpecialFunctions.JordanIntegral

/-!
# Complex Sinc Extension, Indented Semicircular Contours, and Higher-Order Pole Residues

This module formalizes Section 1 (complex extension of the cardinal sine function) and
Subsections 2.1–2.3 (indented semicircular contour reduction and higher-order pole residue
calculation) of Daniel Cao Labora and Gonzalo Cao Labora, *"An approach to Borwein integrals from
the point of view of residue theory"* (`arXiv:2407.15856v1`).

## Main declarations

* `Papers.arxiv_2407_15856.complexSinc_eq_exp_div`: exponential quotient formula
  `(exp (I * z) - exp (-I * z)) / (2 * I * z)` away from `0` for `Complex.sinc z`.
* `Papers.arxiv_2407_15856.muUp`, `Papers.arxiv_2407_15856.muDown`: upper and lower
  semicircular arcs `a * exp (I * t)` and `-a * exp (I * t)` on `[0, π]`, with endpoint evaluations,
  derivatives, and semicircle integrals `upperSemicircleIntegral`, `lowerSemicircleIntegral`.
* `Papers.arxiv_2407_15856.indentedUpperContourIntegral`,
  `Papers.arxiv_2407_15856.indentedLowerContourIntegral`: closed indented contour integrals along
  `[-R, -ε] ∪ μ_{↓,ε} ∪ [ε, R]` closed by `μ_{↑,R}` and reversed `μ_{↓,R}` respectively.
* `Papers.arxiv_2407_15856.indentedUpperContourIntegral_eq_residue`,
  `Papers.arxiv_2407_15856.indentedLowerContourIntegral_eq_zero`,
  `Papers.arxiv_2407_15856.indentedContour_split_eq_residue`,
  `Papers.arxiv_2407_15856.tendsto_lowerSemicircleIntegral_nhdsWithin_zero`,
  `Papers.arxiv_2407_15856.tendsto_integral_neg_self_eq_two_pi_I_mul_residue`,
  `Papers.arxiv_2407_15856.integral_eq_two_pi_I_mul_residue`: closed-contour residue evaluation,
  vanishing of the small indentation as `ε → 0⁺`, and contour-residue integral reduction.
* `Papers.arxiv_2407_15856.doubleFactorial_odd_eq_prod` and
  `Papers.arxiv_2407_15856.residue_oddDoubleFactorial_exp_mul_zpow_zero`: product identity for
  `(2 * n - 1)‼` and exact residue of `((2n - 1)‼ / (2i)^n) * exp (λ * i * z) / z^n` at `0`.
* `Papers.arxiv_2407_15856.section2_2_lower_contour_sign_counterexample`: counterexample
  verifying the orientation sign correction on the lower semicircle in Subsection 2.2.

## Source correspondence

* Section 1 (`arXiv:2407.15856v1`, p. 2): complex extension of `sinc` (`Complex.sinc`,
  `complexSinc_eq_exp_div`, `Complex.sinc_ofReal`, `Complex.differentiable_sinc`).
* Subsection 2.2 (`arXiv:2407.15856v1`, pp. 3–4): semicircular arcs `muUp`, `muDown`, indented
  contours `indentedUpperContourIntegral`, `indentedLowerContourIntegral`, residue identities
  `indentedUpperContourIntegral_eq_residue`, `indentedLowerContourIntegral_eq_zero`,
  `indentedContour_split_eq_residue`, indentation limit
  `tendsto_lowerSemicircleIntegral_nhdsWithin_zero`, and `integral_eq_two_pi_I_mul_residue`.
* Subsection 2.3 (`arXiv:2407.15856v1`, p. 4): Eq. (2.1) (`\eqref{eq:Res}`), formalized as
  `residue_oddDoubleFactorial_exp_mul_zpow_zero_eq_iteratedDeriv` and
  `residue_oddDoubleFactorial_exp_mul_zpow_zero`.

## Formalization Notes

* Subsection 2.2 (`arXiv:2407.15856v1`, pp. 3–4, second displayed equation after the definition of
  the closed contour integrals): the lower closed-contour identity prints `\mu_{\uparrow, R}` in
  place of `\mu_{\downarrow, R}`, and in that display as well as the preceding and following
  displays writes `+\int_{\mu_{\downarrow, R}} g_2(z) dz` rather than
  `-\int_{\mu_{\downarrow, R}} g_2(z) dz`. Because `\mu_{\downarrow, a}(t) = -a e^{it}`
  (`t ∈ [0, π]`) runs counterclockwise from `-a` to `a`, closing
  `[-R, -ε] ∪ \mu_{\downarrow, ε} ∪ [ε, R]` (which runs from `-R` to `R`) back to `-R`
  requires reversing `\mu_{\downarrow, R}`, which negates its integral. For finite `0 < ε < R`,
  the unreversed sum is generically nonzero (witnessed by
  `section2_2_lower_contour_sign_counterexample` on `g(z) = Complex.sinc z` at `R = 1/4, ε = 1/8`),
  though the `R → ∞` limit `∫_{-∞}^∞ g(x) dx = 2πi Res(g₁, 0)` is unaffected since
  `∫_{\mu_{\downarrow, R}} g_2(z) dz → 0`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped Interval Nat Real

namespace Papers.arxiv_2407_15856

/-! ### Complex Extension of the Cardinal Sine Function -/

/-- Away from `0`, `Complex.sinc z` admits the exponential quotient representation
`(exp (I * z) - exp (-I * z)) / (2 * I * z)`. -/
theorem complexSinc_eq_exp_div {z : ℂ} (hz : z ≠ 0) :
    Complex.sinc z =
      (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / (2 * Complex.I * z) := by
  rw [Complex.sinc_of_ne_zero hz]
  have h1 : Complex.exp (Complex.I * z) = Complex.cos z + Complex.sin z * Complex.I := by
    rw [mul_comm Complex.I z, Complex.exp_mul_I]
  have h2 : Complex.exp (-Complex.I * z) = Complex.cos z - Complex.sin z * Complex.I := by
    rw [show -Complex.I * z = (-z) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2]
  have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI, hz]
  ring

/-! ### Semicircular Arcs and Indented Closed Contours -/

/-- Upper semicircular arc of radius `a`, `μ_{↑,a}(t) = a * exp (I * t)` for `t ∈ [0, π]`. -/
noncomputable def muUp (a t : ℝ) : ℂ :=
  (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))

/-- Lower semicircular arc of radius `a`, `μ_{↓,a}(t) = -a * exp (I * t)` for `t ∈ [0, π]`. -/
noncomputable def muDown (a t : ℝ) : ℂ :=
  -(a : ℂ) * Complex.exp (Complex.I * (t : ℂ))

/-- Definitional unfolding of `muUp`. -/
theorem muUp_def (a t : ℝ) : muUp a t = (a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := rfl

/-- Definitional unfolding of `muDown`. -/
theorem muDown_def (a t : ℝ) : muDown a t = -(a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := rfl

/-- Initial endpoint of `muUp a` at `t = 0`. -/
@[simp]
theorem muUp_zero (a : ℝ) : muUp a 0 = (a : ℂ) := by
  simp [muUp]

/-- Terminal endpoint of `muUp a` at `t = π`. -/
@[simp]
theorem muUp_pi (a : ℝ) : muUp a Real.pi = -(a : ℂ) := by
  rw [muUp, mul_comm Complex.I _, Complex.exp_pi_mul_I]
  ring

/-- Initial endpoint of `muDown a` at `t = 0`. -/
@[simp]
theorem muDown_zero (a : ℝ) : muDown a 0 = -(a : ℂ) := by
  simp [muDown]

/-- Terminal endpoint of `muDown a` at `t = π`. -/
@[simp]
theorem muDown_pi (a : ℝ) : muDown a Real.pi = (a : ℂ) := by
  rw [muDown, mul_comm Complex.I _, Complex.exp_pi_mul_I]
  ring

/-- `muUp a t` agrees with `circleMap 0 a t`. -/
theorem muUp_eq_circleMap (a t : ℝ) : muUp a t = circleMap 0 a t := by
  simp [muUp, circleMap, mul_comm]

/-- `muDown a t` agrees with `circleMap 0 a (t + π)`. -/
theorem muDown_eq_circleMap (a t : ℝ) : muDown a t = circleMap 0 a (t + Real.pi) := by
  rw [muDown, circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, mul_comm Complex.I _]
  ring

/-- Derivative of `muUp a` with respect to `t`. -/
theorem hasDerivAt_muUp (a t : ℝ) :
    HasDerivAt (muUp a) (Complex.I * (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t := by
  change HasDerivAt (fun s : ℝ ↦ (a : ℂ) * Complex.exp (Complex.I * (s : ℂ)))
    (Complex.I * (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t
  have h : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
  convert h.cexp.const_mul (a : ℂ) using 1
  ring

/-- Derivative of `muDown a` with respect to `t`. -/
theorem hasDerivAt_muDown (a t : ℝ) :
    HasDerivAt (muDown a) (-Complex.I * (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t := by
  change HasDerivAt (fun s : ℝ ↦ -(a : ℂ) * Complex.exp (Complex.I * (s : ℂ)))
    (-Complex.I * (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t
  have h : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
  convert h.cexp.const_mul (-(a : ℂ)) using 1
  ring

/-- Contour integral along the upper semicircular arc `μ_{↑,a}` for `t ∈ [0, π]`. -/
noncomputable def upperSemicircleIntegral (f : ℂ → ℂ) (a : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi, f (muUp a t) * deriv (muUp a) t

/-- Contour integral along the lower semicircular arc `μ_{↓,a}` for `t ∈ [0, π]`. -/
noncomputable def lowerSemicircleIntegral (f : ℂ → ℂ) (a : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi, f (muDown a t) * deriv (muDown a) t

/-- Definitional unfolding of `upperSemicircleIntegral`. -/
theorem upperSemicircleIntegral_def (f : ℂ → ℂ) (a : ℝ) :
    upperSemicircleIntegral f a =
      ∫ t in (0 : ℝ)..Real.pi, f (muUp a t) * deriv (muUp a) t :=
  rfl

/-- Definitional unfolding of `lowerSemicircleIntegral`. -/
theorem lowerSemicircleIntegral_def (f : ℂ → ℂ) (a : ℝ) :
    lowerSemicircleIntegral f a =
      ∫ t in (0 : ℝ)..Real.pi, f (muDown a t) * deriv (muDown a) t :=
  rfl

/-- `upperSemicircleIntegral f a` expressed via `circleMap 0 a` on `[0, π]`. -/
theorem upperSemicircleIntegral_eq_circleMap (f : ℂ → ℂ) (a : ℝ) :
    upperSemicircleIntegral f a =
      ∫ θ in (0 : ℝ)..Real.pi, f (circleMap 0 a θ) * deriv (circleMap 0 a) θ := by
  rw [upperSemicircleIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hfun : muUp a = circleMap 0 a := funext (muUp_eq_circleMap a)
  rw [hfun]

/-- `lowerSemicircleIntegral f a` expressed via `circleMap 0 a` on `[π, 2π]`. -/
theorem lowerSemicircleIntegral_eq_circleMap (f : ℂ → ℂ) (a : ℝ) :
    lowerSemicircleIntegral f a =
      ∫ θ in Real.pi..(2 * Real.pi), f (circleMap 0 a θ) * deriv (circleMap 0 a) θ := by
  rw [lowerSemicircleIntegral]
  have hshift :
      (∫ θ in Real.pi..(2 * Real.pi), f (circleMap 0 a θ) * deriv (circleMap 0 a) θ) =
      ∫ t in (0 : ℝ)..Real.pi,
        f (circleMap 0 a (t + Real.pi)) * deriv (circleMap 0 a) (t + Real.pi) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ f (circleMap 0 a θ) * deriv (circleMap 0 a) θ)
      (a := (0 : ℝ)) (b := Real.pi) Real.pi
    simpa [zero_add, two_mul] using h.symm
  rw [hshift]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd : deriv (circleMap 0 a) (t + Real.pi) = deriv (muDown a) t := by
    rw [deriv_circleMap, (hasDerivAt_muDown a t).deriv, ← muDown_eq_circleMap a t, muDown]
    ring
  rw [muDown_eq_circleMap a t, hd]

/-- Closed upper indented contour integral along
`[-R, -ε] ∪ μ_{↓,ε} ∪ [ε, R] ∪ μ_{↑,R}`. -/
noncomputable def indentedUpperContourIntegral (f : ℂ → ℂ) (R ε : ℝ) : ℂ :=
  (∫ x in (-R)..(-ε), f (x : ℂ)) + lowerSemicircleIntegral f ε +
    (∫ x in ε..R, f (x : ℂ)) + upperSemicircleIntegral f R

/-- Closed lower indented contour integral along
`[-R, -ε] ∪ μ_{↓,ε} ∪ [ε, R]` closed by the reversed lower semicircle `μ_{↓,R}`. -/
noncomputable def indentedLowerContourIntegral (f : ℂ → ℂ) (R ε : ℝ) : ℂ :=
  (∫ x in (-R)..(-ε), f (x : ℂ)) + lowerSemicircleIntegral f ε +
    (∫ x in ε..R, f (x : ℂ)) - lowerSemicircleIntegral f R

/-- Definitional unfolding of `indentedUpperContourIntegral`. -/
theorem indentedUpperContourIntegral_def (f : ℂ → ℂ) (R ε : ℝ) :
    indentedUpperContourIntegral f R ε =
      (∫ x in (-R)..(-ε), f (x : ℂ)) + lowerSemicircleIntegral f ε +
        (∫ x in ε..R, f (x : ℂ)) + upperSemicircleIntegral f R :=
  rfl

/-- Definitional unfolding of `indentedLowerContourIntegral`. -/
theorem indentedLowerContourIntegral_def (f : ℂ → ℂ) (R ε : ℝ) :
    indentedLowerContourIntegral f R ε =
      (∫ x in (-R)..(-ε), f (x : ℂ)) + lowerSemicircleIntegral f ε +
        (∫ x in ε..R, f (x : ℂ)) - lowerSemicircleIntegral f R :=
  rfl

/-- Piecewise-`C¹` parametrization on `[0, 3]` of the indented real diameter
`[-R, -ε] ∪ μ_{↓,ε} ∪ [ε, R]`. -/
noncomputable def indentedDiameterCurve (R ε : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 then ((-R + (R - ε) * t : ℝ) : ℂ)
  else if t ≤ 2 then muDown ε (Real.pi * (t - 1))
  else ((ε + (R - ε) * (t - 2) : ℝ) : ℂ)

/-- Piecewise-`C¹` parametrization on `[0, 4]` of the closed upper indented contour. -/
noncomputable def indentedUpperCurve (R ε : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 3 then indentedDiameterCurve R ε t else muUp R (Real.pi * (t - 3))

/-- Piecewise-`C¹` parametrization on `[0, 4]` of the closed lower indented contour. -/
noncomputable def indentedLowerCurve (R ε : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 3 then indentedDiameterCurve R ε t else muDown R (Real.pi * (4 - t))

@[simp]
theorem indentedUpperCurve_zero (R ε : ℝ) : indentedUpperCurve R ε 0 = (-R : ℂ) := by
  simp [indentedUpperCurve, indentedDiameterCurve]

@[simp]
theorem indentedUpperCurve_four (R ε : ℝ) : indentedUpperCurve R ε 4 = (-R : ℂ) := by
  have h43 : ¬ (4 : ℝ) ≤ 3 := by norm_num
  have h41 : (4 : ℝ) - 3 = 1 := by norm_num
  simp [indentedUpperCurve, h43, h41]

@[simp]
theorem indentedLowerCurve_zero (R ε : ℝ) : indentedLowerCurve R ε 0 = (-R : ℂ) := by
  simp [indentedLowerCurve, indentedDiameterCurve]

@[simp]
theorem indentedLowerCurve_four (R ε : ℝ) : indentedLowerCurve R ε 4 = (-R : ℂ) := by
  have h43 : ¬ (4 : ℝ) ≤ 3 := by norm_num
  simp [indentedLowerCurve, h43]

private lemma contDiff_ofReal_affine (a b : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ((a + b * t : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ a + b * t) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.of_le le_top).comp h1

private lemma contDiff_muDown (a : ℝ) : ContDiff ℝ 1 (muDown a) := by
  have hre : ContDiff ℝ 1 (fun t : ℝ ↦ ((Real.cos t : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp (Real.contDiff_cos.of_le le_top)
  have him : ContDiff ℝ 1 (fun t : ℝ ↦ ((Real.sin t : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp (Real.contDiff_sin.of_le le_top)
  have hfun : muDown a =
      fun t : ℝ ↦ -(a : ℂ) * (((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) := by
    ext t
    rw [muDown, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  rw [hfun]
  exact contDiff_const.mul (hre.add (him.mul contDiff_const))

private lemma contDiff_muUp (a : ℝ) : ContDiff ℝ 1 (muUp a) := by
  have hre : ContDiff ℝ 1 (fun t : ℝ ↦ ((Real.cos t : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp (Real.contDiff_cos.of_le le_top)
  have him : ContDiff ℝ 1 (fun t : ℝ ↦ ((Real.sin t : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp (Real.contDiff_sin.of_le le_top)
  have hfun : muUp a =
      fun t : ℝ ↦ (a : ℂ) * (((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) := by
    ext t
    rw [muUp, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  rw [hfun]
  exact contDiff_const.mul (hre.add (him.mul contDiff_const))

private lemma isPiecewiseC1On_indentedDiameterCurve (R ε : ℝ) :
    TauCeti.IsPiecewiseC1On (indentedDiameterCurve R ε) 0 3 := by
  let γ₁ : ℝ → ℂ := fun t ↦ ((-R + (R - ε) * t : ℝ) : ℂ)
  let γ₂ : ℝ → ℂ := fun t ↦ muDown ε (Real.pi * (t - 1))
  let γ₃ : ℝ → ℂ := fun t ↦ ((ε + (R - ε) * (t - 2) : ℝ) : ℂ)
  have h₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_ofReal_affine (-R) (R - ε)).contDiffOn
  have h₂ : TauCeti.IsPiecewiseC1On γ₂ 1 2 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      ((contDiff_muDown ε).comp
        (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ Real.pi * (t - 1)))).contDiffOn
  have h₃ : TauCeti.IsPiecewiseC1On γ₃ 2 3 := by
    have hcongr : γ₃ = fun t : ℝ ↦ ((ε - 2 * (R - ε) + (R - ε) * t : ℝ) : ℂ) := by
      ext t
      dsimp only [γ₃]
      congr 1
      ring
    rw [hcongr]
    exact TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiff_ofReal_affine (ε - 2 * (R - ε)) (R - ε)).contDiffOn
  have h₁₂ : TauCeti.IsPiecewiseC1On (fun t ↦ if t ≤ 1 then γ₁ t else γ₂ t) 0 2 := by
    refine h₁.if_le h₂ (by norm_num) (by norm_num) ?_
    simp only [γ₁, γ₂, mul_one, sub_self, mul_zero, muDown_zero]
    push_cast
    ring
  have h₁₂₃ :
      TauCeti.IsPiecewiseC1On
        (fun t ↦ if t ≤ 2 then (if t ≤ 1 then γ₁ t else γ₂ t) else γ₃ t) 0 3 := by
    refine h₁₂.if_le h₃ (by norm_num) (by norm_num) ?_
    have h21 : ¬ (2 : ℝ) ≤ 1 := by norm_num
    have hsub : (2 : ℝ) - 1 = 1 := by norm_num
    simp [h21, hsub, γ₂, γ₃]
  refine h₁₂₃.congr fun t _ ↦ ?_
  dsimp only [indentedDiameterCurve, γ₁, γ₂, γ₃]
  by_cases ht1 : t ≤ 1
  · have ht2 : t ≤ 2 := ht1.trans (by norm_num)
    simp [ht1, ht2]
  · simp [ht1]

/-- `indentedUpperCurve R ε` is piecewise `C¹` on `[0, 4]`. -/
theorem isPiecewiseC1On_indentedUpperCurve (R ε : ℝ) :
    TauCeti.IsPiecewiseC1On (indentedUpperCurve R ε) 0 4 := by
  let γ₄ : ℝ → ℂ := fun t ↦ muUp R (Real.pi * (t - 3))
  have h₄ : TauCeti.IsPiecewiseC1On γ₄ 3 4 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      ((contDiff_muUp R).comp
        (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ Real.pi * (t - 3)))).contDiffOn
  refine (isPiecewiseC1On_indentedDiameterCurve R ε).if_le h₄ (by norm_num) (by norm_num) ?_
  have h31 : ¬ (3 : ℝ) ≤ 1 := by norm_num
  have h32 : ¬ (3 : ℝ) ≤ 2 := by norm_num
  simp only [indentedDiameterCurve, h31, h32, ↓reduceIte, sub_self, mul_zero, muUp_zero]
  push_cast
  ring

/-- `indentedLowerCurve R ε` is piecewise `C¹` on `[0, 4]`. -/
theorem isPiecewiseC1On_indentedLowerCurve (R ε : ℝ) :
    TauCeti.IsPiecewiseC1On (indentedLowerCurve R ε) 0 4 := by
  let γ₄ : ℝ → ℂ := fun t ↦ muDown R (Real.pi * (4 - t))
  have h₄ : TauCeti.IsPiecewiseC1On γ₄ 3 4 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      ((contDiff_muDown R).comp
        (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ Real.pi * (4 - t)))).contDiffOn
  refine (isPiecewiseC1On_indentedDiameterCurve R ε).if_le h₄ (by norm_num) (by norm_num) ?_
  have h31 : ¬ (3 : ℝ) ≤ 1 := by norm_num
  have h32 : ¬ (3 : ℝ) ≤ 2 := by norm_num
  have h43 : (4 : ℝ) - 3 = 1 := by norm_num
  simp only [indentedDiameterCurve, h31, h32, ↓reduceIte, h43, mul_one, muDown_pi]
  push_cast
  ring

private lemma integral_piece1_eq (f : ℂ → ℂ) (R ε : ℝ) :
    (∫ t in (0 : ℝ)..1,
      deriv (fun s : ℝ ↦ ((-R + (R - ε) * s : ℝ) : ℂ)) t •
        f (((-R + (R - ε) * t : ℝ) : ℂ))) =
      ∫ x in (-R)..(-ε), f (x : ℂ) := by
  rcases eq_or_ne R ε with rfl | hRε
  · simp
  · have hd : ∀ t : ℝ,
        deriv (fun s : ℝ ↦ ((-R + (R - ε) * s : ℝ) : ℂ)) t = ((R - ε : ℝ) : ℂ) := by
      intro t
      have h : HasDerivAt (fun s : ℝ ↦ -R + (R - ε) * s) (R - ε) t := by
        simpa using ((hasDerivAt_id t).const_mul (R - ε)).const_add (-R)
      exact h.ofReal_comp.deriv
    simp_rw [hd, smul_eq_mul, ← Complex.real_smul]
    rw [intervalIntegral.integral_smul]
    have hsub := intervalIntegral.integral_comp_mul_add
      (fun x : ℝ ↦ f (x : ℂ)) (sub_ne_zero.mpr hRε) (a := (0 : ℝ)) (b := 1) (-R)
    have hring : (R - ε) * 1 + -R = -ε := by ring
    have hring0 : (R - ε) * 0 + -R = -R := by ring
    have hpt : ∀ t : ℝ, (R - ε) * t + -R = -R + (R - ε) * t := fun t ↦ by ring
    rw [hring, hring0] at hsub
    simp_rw [hpt] at hsub
    rw [hsub, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hRε), one_smul]

private lemma integral_piece2_eq (f : ℂ → ℂ) (ε : ℝ) :
    (∫ t in (1 : ℝ)..2,
      deriv (fun s : ℝ ↦ muDown ε (Real.pi * (s - 1))) t •
        f (muDown ε (Real.pi * (t - 1)))) =
      lowerSemicircleIntegral f ε := by
  have hd : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ muDown ε (Real.pi * (s - 1))) t =
        (Real.pi : ℂ) * deriv (muDown ε) (Real.pi * (t - 1)) := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - 1)) Real.pi t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul Real.pi
    have hcomp := (hasDerivAt_muDown ε (Real.pi * (t - 1))).scomp t hlin
    change deriv (muDown ε ∘ fun s : ℝ ↦ Real.pi * (s - 1)) t =
      (Real.pi : ℂ) * deriv (muDown ε) (Real.pi * (t - 1))
    rw [hcomp.deriv, (hasDerivAt_muDown ε (Real.pi * (t - 1))).deriv]
    simp [Complex.real_smul]
  simp_rw [hd, smul_eq_mul]
  have hrearr :
      (∫ t in (1 : ℝ)..2,
        (Real.pi : ℂ) * deriv (muDown ε) (Real.pi * (t - 1)) *
          f (muDown ε (Real.pi * (t - 1)))) =
      (Real.pi : ℂ) * ∫ t in (1 : ℝ)..2,
        f (muDown ε (Real.pi * (t - 1))) * deriv (muDown ε) (Real.pi * (t - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hrearr, lowerSemicircleIntegral]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (fun s : ℝ ↦ f (muDown ε s) * deriv (muDown ε) s) Real.pi_ne_zero (a := (1 : ℝ)) (b := 2)
    Real.pi
  have h1 : Real.pi * 1 - Real.pi = 0 := by ring
  have h2 : Real.pi * 2 - Real.pi = Real.pi := by ring
  have hmul : ∀ t : ℝ, Real.pi * t - Real.pi = Real.pi * (t - 1) := fun t ↦ by ring
  rw [h1, h2] at hsub
  simp_rw [hmul] at hsub
  rw [hsub, ← Complex.real_smul, smul_smul, mul_inv_cancel₀ Real.pi_ne_zero, one_smul]

private lemma integral_piece3_eq (f : ℂ → ℂ) (R ε : ℝ) :
    (∫ t in (2 : ℝ)..3,
      deriv (fun s : ℝ ↦ ((ε + (R - ε) * (s - 2) : ℝ) : ℂ)) t •
        f (((ε + (R - ε) * (t - 2) : ℝ) : ℂ))) =
      ∫ x in ε..R, f (x : ℂ) := by
  rcases eq_or_ne R ε with rfl | hRε
  · simp
  · have hd : ∀ t : ℝ,
        deriv (fun s : ℝ ↦ ((ε + (R - ε) * (s - 2) : ℝ) : ℂ)) t = ((R - ε : ℝ) : ℂ) := by
      intro t
      have h : HasDerivAt (fun s : ℝ ↦ ε + (R - ε) * (s - 2)) (R - ε) t := by
        simpa using (((hasDerivAt_id t).sub_const (2 : ℝ)).const_mul (R - ε)).const_add ε
      exact h.ofReal_comp.deriv
    simp_rw [hd, smul_eq_mul, ← Complex.real_smul]
    rw [intervalIntegral.integral_smul]
    have hsub := intervalIntegral.integral_comp_mul_add
      (fun x : ℝ ↦ f (x : ℂ)) (sub_ne_zero.mpr hRε) (a := (2 : ℝ)) (b := 3) (ε - 2 * (R - ε))
    have h2 : (R - ε) * 2 + (ε - 2 * (R - ε)) = ε := by ring
    have h3 : (R - ε) * 3 + (ε - 2 * (R - ε)) = R := by ring
    have hpt : ∀ t : ℝ, (R - ε) * t + (ε - 2 * (R - ε)) = ε + (R - ε) * (t - 2) :=
      fun t ↦ by ring
    rw [h2, h3] at hsub
    simp_rw [hpt] at hsub
    rw [hsub, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hRε), one_smul]

private lemma integral_piece4_lower_eq (f : ℂ → ℂ) (R : ℝ) :
    (∫ t in (3 : ℝ)..4,
      deriv (fun s : ℝ ↦ muDown R (Real.pi * (4 - s))) t •
        f (muDown R (Real.pi * (4 - t)))) =
      -lowerSemicircleIntegral f R := by
  have hd : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ muDown R (Real.pi * (4 - s))) t =
        -(Real.pi : ℂ) * deriv (muDown R) (Real.pi * (4 - t)) := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (4 - s)) (-Real.pi) t := by
      simpa using ((hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id t)).const_mul Real.pi
    have hcomp := (hasDerivAt_muDown R (Real.pi * (4 - t))).scomp t hlin
    change deriv (muDown R ∘ fun s : ℝ ↦ Real.pi * (4 - s)) t =
      -(Real.pi : ℂ) * deriv (muDown R) (Real.pi * (4 - t))
    rw [hcomp.deriv, (hasDerivAt_muDown R (Real.pi * (4 - t))).deriv]
    simp [Complex.real_smul]
  simp_rw [hd, smul_eq_mul]
  have hrearr :
      (∫ t in (3 : ℝ)..4,
        -(Real.pi : ℂ) * deriv (muDown R) (Real.pi * (4 - t)) *
          f (muDown R (Real.pi * (4 - t)))) =
      -(Real.pi : ℂ) * ∫ t in (3 : ℝ)..4,
        f (muDown R (Real.pi * (4 - t))) * deriv (muDown R) (Real.pi * (4 - t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hrearr, lowerSemicircleIntegral]
  have hsub := intervalIntegral.integral_comp_sub_mul
    (fun s : ℝ ↦ f (muDown R s) * deriv (muDown R) s) Real.pi_ne_zero
    (a := (3 : ℝ)) (b := 4) (4 * Real.pi)
  have h3 : 4 * Real.pi - Real.pi * 3 = Real.pi := by ring
  have h4 : 4 * Real.pi - Real.pi * 4 = 0 := by ring
  have hpt : ∀ t : ℝ, 4 * Real.pi - Real.pi * t = Real.pi * (4 - t) := fun t ↦ by ring
  rw [h3, h4] at hsub
  simp_rw [hpt] at hsub
  rw [hsub, Complex.real_smul]
  push_cast
  rw [← mul_assoc, neg_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    neg_one_mul]

private lemma sub_uIcc_0_4 (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
    uIcc a b ⊆ uIcc (0 : ℝ) 4 := by
  rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
  exact Icc_subset_Icc ha hb

private lemma integral_indentedLowerCurve_eq (f : ℂ → ℂ) (R ε : ℝ)
    (hf : ContinuousOn f (indentedLowerCurve R ε '' Icc 0 4)) :
    (∫ t in (0 : ℝ)..4,
      deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) =
      indentedLowerContourIntegral f R ε := by
  have hpc1 := isPiecewiseC1On_indentedLowerCurve R ε
  have hint_all :
      IntervalIntegrable
        (fun t : ℝ ↦ deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t))
        volume 0 4 := by
    have hcont_f : ContinuousOn (fun t : ℝ ↦ f (indentedLowerCurve R ε t)) (uIcc 0 4) := by
      refine hf.comp hpc1.continuousOn fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      exact mem_image_of_mem _ ht
    have hmul :
        IntervalIntegrable
          (fun t : ℝ ↦ f (indentedLowerCurve R ε t) * deriv (indentedLowerCurve R ε) t)
          volume 0 4 :=
      hpc1.intervalIntegrable_deriv.continuousOn_mul hcont_f
    rw [intervalIntegrable_iff] at hmul ⊢
    exact hmul.congr_fun (fun t _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_uIoc
  have h01 := hint_all.mono_set (sub_uIcc_0_4 0 1 (by norm_num) (by norm_num) (by norm_num))
  have h12 := hint_all.mono_set (sub_uIcc_0_4 1 2 (by norm_num) (by norm_num) (by norm_num))
  have h23 := hint_all.mono_set (sub_uIcc_0_4 2 3 (by norm_num) (by norm_num) (by norm_num))
  have h34 := hint_all.mono_set (sub_uIcc_0_4 3 4 (by norm_num) (by norm_num) (by norm_num))
  have hsplit :
      (∫ t in (0 : ℝ)..4,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) =
      (∫ t in (0 : ℝ)..1,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) +
      (∫ t in (1 : ℝ)..2,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) +
      (∫ t in (2 : ℝ)..3,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) +
      (∫ t in (3 : ℝ)..4,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((h01.trans h12).trans h23) h34,
      ← intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
      ← intervalIntegral.integral_add_adjacent_intervals h01 h12]
  have hae1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := ae_iff.mpr (by simp)
  have hae2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := ae_iff.mpr (by simp)
  have hae3 : ∀ᵐ t : ℝ ∂volume, t ≠ 3 := ae_iff.mpr (by simp)
  have hp1 :
      (∫ t in (0 : ℝ)..1,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) =
      ∫ x in (-R)..(-ε), f (x : ℂ) := by
    rw [← integral_piece1_eq f R ε]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae1] with t ht hmem
    rw [uIoc_of_le (by norm_num)] at hmem
    have ht1 : t < 1 := lt_of_le_of_ne hmem.2 ht
    have hev : indentedLowerCurve R ε =ᶠ[𝓝 t] fun s : ℝ ↦ ((-R + (R - ε) * s : ℝ) : ℂ) := by
      filter_upwards [Iio_mem_nhds ht1] with s hs
      have hs3 : s ≤ 3 := hs.le.trans (by norm_num)
      simp [indentedLowerCurve, indentedDiameterCurve, hs3, hs.le]
    rw [hev.deriv_eq, hev.eq_of_nhds]
  have hp2 :
      (∫ t in (1 : ℝ)..2,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) =
      lowerSemicircleIntegral f ε := by
    rw [← integral_piece2_eq f ε]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae2] with t ht hmem
    rw [uIoc_of_le (by norm_num)] at hmem
    have ht1 : 1 < t := hmem.1
    have ht2 : t < 2 := lt_of_le_of_ne hmem.2 ht
    have hev : indentedLowerCurve R ε =ᶠ[𝓝 t] fun s : ℝ ↦ muDown ε (Real.pi * (s - 1)) := by
      filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
      have hs3 : s ≤ 3 := hs.2.le.trans (by norm_num)
      have hs1 : ¬ s ≤ 1 := not_le.mpr hs.1
      simp [indentedLowerCurve, indentedDiameterCurve, hs3, hs1, hs.2.le]
    rw [hev.deriv_eq, hev.eq_of_nhds]
  have hp3 :
      (∫ t in (2 : ℝ)..3,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) =
      ∫ x in ε..R, f (x : ℂ) := by
    rw [← integral_piece3_eq f R ε]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae3] with t ht hmem
    rw [uIoc_of_le (by norm_num)] at hmem
    have ht2 : 2 < t := hmem.1
    have ht3 : t < 3 := lt_of_le_of_ne hmem.2 ht
    have hev :
        indentedLowerCurve R ε =ᶠ[𝓝 t] fun s : ℝ ↦ ((ε + (R - ε) * (s - 2) : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds ht2 ht3] with s hs
      have hs1 : ¬ s ≤ 1 := not_le.mpr (lt_trans (by norm_num) hs.1)
      have hs2 : ¬ s ≤ 2 := not_le.mpr hs.1
      simp [indentedLowerCurve, indentedDiameterCurve, hs.2.le, hs1, hs2]
    rw [hev.deriv_eq, hev.eq_of_nhds]
  have hp4 :
      (∫ t in (3 : ℝ)..4,
        deriv (indentedLowerCurve R ε) t • f (indentedLowerCurve R ε t)) =
      -lowerSemicircleIntegral f R := by
    rw [← integral_piece4_lower_eq f R]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t hmem
    rw [uIoc_of_le (by norm_num)] at hmem
    have ht3 : 3 < t := hmem.1
    have hev : indentedLowerCurve R ε =ᶠ[𝓝 t] fun s : ℝ ↦ muDown R (Real.pi * (4 - s)) := by
      filter_upwards [Ioi_mem_nhds ht3] with s hs
      simp [indentedLowerCurve, not_le.mpr hs]
    rw [hev.deriv_eq, hev.eq_of_nhds]
  rw [hsplit, hp1, hp2, hp3, hp4, indentedLowerContourIntegral_def, sub_eq_add_neg]

private def lowerSlitPlane : Set ℂ :=
  { z : ℂ | ¬ (z.re = 0 ∧ 0 ≤ z.im) }

private lemma isOpen_lowerSlitPlane : IsOpen lowerSlitPlane := by
  have hclosed : IsClosed { z : ℂ | z.re = 0 ∧ 0 ≤ z.im } :=
    (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  simpa [lowerSlitPlane, Set.compl_ofPred] using hclosed.isOpen_compl

private lemma starConvex_lowerSlitPlane : StarConvex ℝ (-Complex.I) lowerSlitPlane := by
  intro z hz a b ha hb hab
  simp only [lowerSlitPlane, Set.mem_ofPred_eq, not_and, not_le] at hz ⊢
  intro hre
  have hre_eq : a * 0 + b * z.re = 0 := by
    simpa [Complex.add_re, Complex.real_smul, Complex.mul_re] using hre
  rw [mul_zero, zero_add] at hre_eq
  have him_eq : (a • (-Complex.I) + b • z).im = -a + b * z.im := by
    simp [Complex.add_im, Complex.real_smul]
  rw [him_eq]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · have ha1 : a = 1 := by linarith
    subst ha1
    linarith
  · have hzre : z.re = 0 := (mul_eq_zero.mp hre_eq).resolve_left hbpos.ne'
    have hzim : z.im < 0 := hz hzre
    have h1 : b * z.im < 0 := mul_neg_of_pos_of_neg hbpos hzim
    linarith

private lemma indentedLowerCurve_mem_lowerSlitPlane {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {t : ℝ} (ht : t ∈ uIcc 0 4) :
    indentedLowerCurve R ε t ∈ lowerSlitPlane := by
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [lowerSlitPlane, Set.mem_ofPred_eq, not_and, not_le]
  rcases le_or_gt t 1 with ht1 | ht1
  · have ht3 : t ≤ 3 := ht1.trans (by norm_num)
    simp only [indentedLowerCurve, indentedDiameterCurve, ht3, ↓reduceIte, ht1,
      Complex.ofReal_re]
    intro hre
    nlinarith [ht.1]
  · rcases le_or_gt t 2 with ht2 | ht2
    · have ht3 : t ≤ 3 := ht2.trans (by norm_num)
      have hnt1 : ¬ t ≤ 1 := not_le.mpr ht1
      simp only [indentedLowerCurve, indentedDiameterCurve, ht3, ↓reduceIte, hnt1, ht2, muDown,
        mul_comm Complex.I _]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.mul_im]
      have harg0 : 0 ≤ Real.pi * (t - 1) := mul_nonneg Real.pi_pos.le (by linarith)
      have hargpi : Real.pi * (t - 1) ≤ Real.pi :=
        mul_le_of_le_one_right Real.pi_pos.le (by linarith)
      intro hcos
      have hcos' : -ε * Real.cos (Real.pi * (t - 1)) = 0 := by linarith
      have hcos0 : Real.cos (Real.pi * (t - 1)) = 0 :=
        (mul_eq_zero.mp hcos').resolve_left (neg_ne_zero.mpr hε.ne')
      have hsin_sq : Real.sin (Real.pi * (t - 1)) ^ 2 = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (t - 1))]
      have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (t - 1)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg0 hargpi
      have hsin1 : Real.sin (Real.pi * (t - 1)) = 1 := by
        nlinarith
      rw [hsin1]
      linarith
    · rcases le_or_gt t 3 with ht3 | ht3
      · have hnt1 : ¬ t ≤ 1 := not_le.mpr (lt_trans (by norm_num) ht2)
        have hnt2 : ¬ t ≤ 2 := not_le.mpr ht2
        simp only [indentedLowerCurve, indentedDiameterCurve, ht3, ↓reduceIte, hnt1, hnt2,
          Complex.ofReal_re]
        intro hre
        nlinarith
      · have hnt3 : ¬ t ≤ 3 := not_le.mpr ht3
        simp only [indentedLowerCurve, hnt3, ↓reduceIte, muDown, mul_comm Complex.I _]
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.mul_im]
        have harg0 : 0 ≤ Real.pi * (4 - t) := mul_nonneg Real.pi_pos.le (by linarith [ht.2])
        have hargpi : Real.pi * (4 - t) ≤ Real.pi :=
          mul_le_of_le_one_right Real.pi_pos.le (by linarith)
        have hR : 0 < R := hε.trans hεR
        intro hcos
        have hcos' : -R * Real.cos (Real.pi * (4 - t)) = 0 := by linarith
        have hcos0 : Real.cos (Real.pi * (4 - t)) = 0 :=
          (mul_eq_zero.mp hcos').resolve_left (neg_ne_zero.mpr hR.ne')
        have hsin_sq : Real.sin (Real.pi * (4 - t)) ^ 2 = 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (4 - t))]
        have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (4 - t)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi harg0 hargpi
        have hsin1 : Real.sin (Real.pi * (4 - t)) = 1 := by
          nlinarith
        rw [hsin1]
        linarith

private lemma lowerSlitPlane_subset_compl_singleton_zero :
    lowerSlitPlane ⊆ (Set.univ : Set ℂ) \ {0} := by
  intro z hz
  refine ⟨Set.mem_univ z, ?_⟩
  intro hz0
  subst hz0
  simp [lowerSlitPlane] at hz

/-- For `0 < ε < R` and `g₂` holomorphic on `ℂ \ {0}`, the closed lower indented contour
integral `indentedLowerContourIntegral g₂ R ε` vanishes identically. -/
theorem indentedLowerContourIntegral_eq_zero {g₂ : ℂ → ℂ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hg₂ : DifferentiableOn ℂ g₂ (Set.univ \ {0})) :
    indentedLowerContourIntegral g₂ R ε = 0 := by
  have hg₂_slit : DifferentiableOn ℂ g₂ lowerSlitPlane :=
    hg₂.mono lowerSlitPlane_subset_compl_singleton_zero
  have htrace : ∀ t ∈ uIcc (0 : ℝ) 4, indentedLowerCurve R ε t ∈ lowerSlitPlane :=
    fun t ht ↦ indentedLowerCurve_mem_lowerSlitPlane hε hεR ht
  have hcont_im : ContinuousOn g₂ (indentedLowerCurve R ε '' Icc 0 4) := by
    refine hg₂_slit.continuousOn.mono ?_
    rintro z ⟨t, ht, rfl⟩
    exact htrace t (by rwa [uIcc_of_le (by norm_num)])
  rw [← integral_indentedLowerCurve_eq g₂ R ε hcont_im]
  exact TauCeti.Contour.cauchyTheorem_starConvex starConvex_lowerSlitPlane
    isOpen_lowerSlitPlane hg₂_slit (isPiecewiseC1On_indentedLowerCurve R ε) htrace
    (by simp)

/-- Decomposition of `indentedUpperContourIntegral` as `circleIntegral` plus
`indentedLowerContourIntegral` whenever `f` is continuous on the circle of radius `R`. -/
theorem indentedUpperContourIntegral_eq_circleIntegral_add_lower {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (sphere 0 R)) (ε : ℝ) :
    indentedUpperContourIntegral f R ε =
      circleIntegral f 0 R + indentedLowerContourIntegral f R ε := by
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ f (circleMap 0 R θ) * deriv (circleMap 0 R) θ) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
    have hd_cont : Continuous (deriv (circleMap 0 R)) := by
      have hd : deriv (circleMap 0 R) = fun t : ℝ ↦ circleMap 0 R t * Complex.I :=
        funext (deriv_circleMap 0 R)
      rw [hd]
      exact (continuous_circleMap 0 R).mul continuous_const
    exact (hf.comp_continuous (continuous_circleMap 0 R)
      (fun t ↦ by simp [norm_circleMap_zero, abs_of_pos hR])).continuousWithinAt.mul
      hd_cont.continuousWithinAt
  have hsub1 : uIcc (0 : ℝ) Real.pi ⊆ uIcc 0 (2 * Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le (by positivity)]
    exact Icc_subset_Icc le_rfl (by linarith [Real.pi_pos])
  have hsub2 : uIcc Real.pi (2 * Real.pi) ⊆ uIcc 0 (2 * Real.pi) := by
    rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le (by positivity)]
    exact Icc_subset_Icc Real.pi_pos.le le_rfl
  have hcirc : circleIntegral f 0 R =
      upperSemicircleIntegral f R + lowerSemicircleIntegral f R := by
    have hcs : circleIntegral f 0 R =
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap 0 R θ) * deriv (circleMap 0 R) θ := by
      simp [circleIntegral, smul_eq_mul, mul_comm]
    rw [hcs, upperSemicircleIntegral_eq_circleMap, lowerSemicircleIntegral_eq_circleMap]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub1) (hint.mono_set hsub2)).symm
  rw [hcirc, indentedUpperContourIntegral_def, indentedLowerContourIntegral_def]
  ring

/-- For `0 < ε < R` and `g₁` meromorphic at `0` and holomorphic on `ℂ \ {0}`, the closed upper
indented contour integral equals `2 * π * I * residue g₁ 0`. -/
theorem indentedUpperContourIntegral_eq_residue {g₁ : ℂ → ℂ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hg₁0 : MeromorphicAt g₁ 0) (hg₁ : DifferentiableOn ℂ g₁ (Set.univ \ {0})) :
    indentedUpperContourIntegral g₁ R ε =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 := by
  have hR : 0 < R := hε.trans hεR
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {0}) := isOpen_univ.sdiff isClosed_singleton
  have hsphere_sub : sphere (0 : ℂ) R ⊆ (Set.univ : Set ℂ) \ {0} := by
    intro z hz
    refine ⟨mem_univ z, ?_⟩
    rw [mem_sphere_zero_iff_norm] at hz
    intro hz0
    rw [hz0, norm_zero] at hz
    linarith
  have hcont_sphere : ContinuousOn g₁ (sphere 0 R) := hg₁.continuousOn.mono hsphere_sub
  have hg₁_mero : MeromorphicOn g₁ Set.univ := by
    intro z _
    rcases eq_or_ne z 0 with rfl | hz
    · exact hg₁0
    · have hmem : z ∈ (Set.univ : Set ℂ) \ {0} := ⟨mem_univ z, hz⟩
      exact (hg₁.analyticAt (hopen.mem_nhds hmem)).meromorphicAt
  have hcirc : circleIntegral g₁ 0 R =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 := by
    have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
      (c := (0 : ℂ)) hR {0} (fun z _ ↦ hg₁_mero z (mem_univ z)) (by simp [hR])
      (fun z _ hz ↦ by
        by_contra hz0
        have hne : z ≠ 0 := by simpa using hz0
        exact hz.not_ge
          (hg₁.analyticAt (hopen.mem_nhds ⟨mem_univ z, hne⟩)).meromorphicOrderAt_nonneg)
    simpa only [Finset.sum_singleton] using hres
  rw [indentedUpperContourIntegral_eq_circleIntegral_add_lower hR hcont_sphere ε,
    hcirc, indentedLowerContourIntegral_eq_zero hε hεR hg₁, add_zero]

private lemma intervalIntegrable_ofReal_of_differentiableOn_compl_zero {f : ℂ → ℂ} {a b : ℝ}
    (hf : DifferentiableOn ℂ f (Set.univ \ {0})) (h0 : (0 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun x : ℝ ↦ f (x : ℂ)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ h0 (h ▸ hx))
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {0}) := isOpen_univ.sdiff isClosed_singleton
  exact ((hf.differentiableAt (hopen.mem_nhds ⟨mem_univ _, hxne⟩)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

private lemma intervalIntegrable_muDown_of_differentiableOn_compl_zero {f : ℂ → ℂ} {a : ℝ}
    (ha : 0 < a) (hf : DifferentiableOn ℂ f (Set.univ \ {0})) :
    IntervalIntegrable (fun t : ℝ ↦ f (muDown a t) * deriv (muDown a) t) volume 0 Real.pi := by
  refine ContinuousOn.intervalIntegrable fun t _ ↦ ?_
  have hcont_f : Continuous (fun s : ℝ ↦ f (muDown a s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hsne : muDown a s ≠ 0 := by
      simp [muDown, ha.ne', Complex.exp_ne_zero]
    have hopen : IsOpen ((Set.univ : Set ℂ) \ {0}) := isOpen_univ.sdiff isClosed_singleton
    exact (hf.differentiableAt (hopen.mem_nhds ⟨mem_univ _, hsne⟩)).continuousAt.comp
      (contDiff_muDown a).continuous.continuousAt
  have hd_eq : deriv (muDown a) =
      fun s : ℝ ↦ -Complex.I * (a : ℂ) * Complex.exp (Complex.I * (s : ℂ)) :=
    funext fun s ↦ (hasDerivAt_muDown a s).deriv
  have hcont_d : Continuous (deriv (muDown a)) := by
    rw [hd_eq]
    fun_prop
  exact hcont_f.continuousWithinAt.mul hcont_d.continuousWithinAt

/-- Combined split contour-residue identity on `[-R, -ε] ∪ μ_{↓,ε} ∪ [ε, R]` with upper arc
`μ_{↑,R}` for `g₁` and reversed lower arc `μ_{↓,R}` for `g₂`. -/
theorem indentedContour_split_eq_residue {g g₁ g₂ : ℂ → ℂ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hsplit : ∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = g z)
    (hg₁0 : MeromorphicAt g₁ 0) (hg₁ : DifferentiableOn ℂ g₁ (Set.univ \ {0}))
    (hg₂ : DifferentiableOn ℂ g₂ (Set.univ \ {0})) :
    (∫ x in (-R)..(-ε), g (x : ℂ)) + lowerSemicircleIntegral g ε + (∫ x in ε..R, g (x : ℂ)) +
        upperSemicircleIntegral g₁ R - lowerSemicircleIntegral g₂ R =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 := by
  have h0_left : (0 : ℝ) ∉ uIcc (-R) (-ε) := by
    rw [uIcc_of_le (by linarith)]
    rintro ⟨_, h2⟩
    linarith
  have h0_right : (0 : ℝ) ∉ uIcc ε R := by
    rw [uIcc_of_le hεR.le]
    rintro ⟨h1, _⟩
    linarith
  have hseg1 :
      (∫ x in (-R)..(-ε), g₁ (x : ℂ)) + (∫ x in (-R)..(-ε), g₂ (x : ℂ)) =
        ∫ x in (-R)..(-ε), g (x : ℂ) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_ofReal_of_differentiableOn_compl_zero hg₁ h0_left)
      (intervalIntegrable_ofReal_of_differentiableOn_compl_zero hg₂ h0_left)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact hsplit (x : ℂ) (Complex.ofReal_ne_zero.mpr (fun h ↦ h0_left (h ▸ hx)))
  have hseg2 :
      (∫ x in ε..R, g₁ (x : ℂ)) + (∫ x in ε..R, g₂ (x : ℂ)) =
        ∫ x in ε..R, g (x : ℂ) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_ofReal_of_differentiableOn_compl_zero hg₁ h0_right)
      (intervalIntegrable_ofReal_of_differentiableOn_compl_zero hg₂ h0_right)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact hsplit (x : ℂ) (Complex.ofReal_ne_zero.mpr (fun h ↦ h0_right (h ▸ hx)))
  have harc_eps :
      lowerSemicircleIntegral g₁ ε + lowerSemicircleIntegral g₂ ε =
        lowerSemicircleIntegral g ε := by
    simp only [lowerSemicircleIntegral]
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_muDown_of_differentiableOn_compl_zero hε hg₁)
      (intervalIntegrable_muDown_of_differentiableOn_compl_zero hε hg₂)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hne : muDown ε t ≠ 0 := by simp [muDown, hε.ne', Complex.exp_ne_zero]
    rw [← add_mul, hsplit _ hne]
  have hup := indentedUpperContourIntegral_eq_residue hε hεR hg₁0 hg₁
  have hlow := indentedLowerContourIntegral_eq_zero hε hεR hg₂
  rw [indentedUpperContourIntegral_def] at hup
  rw [indentedLowerContourIntegral_def] at hlow
  linear_combination hup + hlow - hseg1 - harc_eps - hseg2

/-- Vanishing of the small indentation integral `∫_{μ_{↓,ε}} g(z) dz → 0` as `ε → 0⁺` whenever
`g` is continuous at `0`. -/
theorem tendsto_lowerSemicircleIntegral_nhdsWithin_zero {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    Tendsto (fun ε : ℝ ↦ lowerSemicircleIntegral g ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hg 1 one_pos
  let M : ℝ := ‖g 0‖ + 1
  have hM : 0 ≤ M := by positivity
  have hIoo : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδpos))
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖lowerSemicircleIntegral g ε‖ ≤ (M * Real.pi) * ε := by
    filter_upwards [hIoo] with ε ⟨hε0, hεδ⟩
    rw [lowerSemicircleIntegral]
    have hpt : ∀ t ∈ Ι (0 : ℝ) Real.pi, ‖g (muDown ε t) * deriv (muDown ε) t‖ ≤ M * ε := by
      intro t _
      have hnorm_mu : ‖muDown ε t‖ = ε := by
        have hex : Complex.I * (t : ℂ) = ((t : ℂ) * Complex.I) := mul_comm _ _
        rw [muDown, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0,
          hex, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hg_le : ‖g (muDown ε t)‖ ≤ M := by
        have hlt : dist (muDown ε t) 0 < δ := by
          simpa [dist_zero_right, hnorm_mu] using hεδ
        have h1 : ‖g (muDown ε t) - g 0‖ < 1 := by
          simpa [dist_eq_norm] using hδ hlt
        have htri : ‖g (muDown ε t)‖ ≤ ‖g 0‖ + ‖g (muDown ε t) - g 0‖ := by
          simpa using norm_le_norm_add_norm_sub' (g (muDown ε t)) (g 0)
        linarith
      have hd_norm : ‖deriv (muDown ε) t‖ = ε := by
        have hex : Complex.I * (t : ℂ) = ((t : ℂ) * Complex.I) := mul_comm _ _
        rw [(hasDerivAt_muDown ε t).deriv, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, hex,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [norm_mul, hd_norm]
      exact mul_le_mul_of_nonneg_right hg_le hε0.le
    calc
      ‖∫ t in (0 : ℝ)..Real.pi, g (muDown ε t) * deriv (muDown ε) t‖
          ≤ (M * ε) * |Real.pi - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = (M * Real.pi) * ε := by
            rw [sub_zero, abs_of_pos Real.pi_pos]
            ring
  have hlim : Tendsto (fun ε : ℝ ↦ (M * Real.pi) * ε) (𝓝[>] (0 : ℝ)) (𝓝 ((M * Real.pi) * 0)) :=
    tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at hlim
  exact squeeze_zero_norm' hbound hlim

/-- Convergence of the excised symmetric real integrals
`∫_{-R}^{-ε} g(x) dx + ∫_{ε}^R g(x) dx → ∫_{-R}^R g(x) dx` as `ε → 0⁺` for any `g` continuous
along `ℝ`. -/
theorem tendsto_excised_real_integral {g : ℂ → ℂ}
    (hg : Continuous (fun x : ℝ ↦ g (x : ℂ))) (R : ℝ) :
    Tendsto (fun ε : ℝ ↦ (∫ x in (-R)..(-ε), g (x : ℂ)) + (∫ x in ε..R, g (x : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ x in (-R)..R, g (x : ℂ))) := by
  let G : ℝ → ℂ := fun t ↦ ∫ x in (0 : ℝ)..t, g (x : ℂ)
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hid : ∀ ε : ℝ,
      (∫ x in (-R)..(-ε), g (x : ℂ)) + (∫ x in ε..R, g (x : ℂ)) =
        (G (-ε) - G (-R)) + (G R - G ε) := by
    intro ε
    have h1 : (∫ x in (-R)..(-ε), g (x : ℂ)) = G (-ε) - G (-R) :=
      (intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable 0 (-ε)) (hg.intervalIntegrable 0 (-R))).symm
    have h2 : (∫ x in ε..R, g (x : ℂ)) = G R - G ε :=
      (intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable 0 R) (hg.intervalIntegrable 0 ε)).symm
    rw [h1, h2]
  have htarget : (∫ x in (-R)..R, g (x : ℂ)) = (G 0 - G (-R)) + (G R - G 0) := by
    have h : (∫ x in (-R)..R, g (x : ℂ)) = G R - G (-R) :=
      (intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable 0 R) (hg.intervalIntegrable 0 (-R))).symm
    rw [h, hG0]
    ring
  simp_rw [hid]
  rw [htarget]
  have hlim_neg : Tendsto (fun ε : ℝ ↦ G (-ε)) (𝓝[>] 0) (𝓝 (G 0)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝 (-0)) :=
      continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc : Tendsto (fun ε : ℝ ↦ G (-ε)) (𝓝[>] (0 : ℝ)) (𝓝 (G (-0))) :=
      hG_cont.continuousAt.tendsto.comp h0
    simpa only [neg_zero] using hc
  have hlim_pos : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
    hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (hlim_neg.sub tendsto_const_nhds).add (tendsto_const_nhds.sub hlim_pos)

/-- For every `R > 0`, taking `ε → 0⁺` in the split indented contour identity yields
`∫_{-R}^R g(x) dx + ∫_{μ_{↑,R}} g₁(z) dz - ∫_{μ_{↓,R}} g₂(z) dz = 2πi Res(g₁, 0)`. -/
theorem integral_neg_self_add_semicircles_eq_residue {g g₁ g₂ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : Differentiable ℂ g) (hsplit : ∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = g z)
    (hg₁0 : MeromorphicAt g₁ 0) (hg₁ : DifferentiableOn ℂ g₁ (Set.univ \ {0}))
    (hg₂ : DifferentiableOn ℂ g₂ (Set.univ \ {0})) :
    (∫ x in (-R)..R, g (x : ℂ)) + upperSemicircleIntegral g₁ R - lowerSemicircleIntegral g₂ R =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 := by
  have hIoo : Set.Ioo (0 : ℝ) R ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hR))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((∫ x in (-R)..(-ε), g (x : ℂ)) + (∫ x in ε..R, g (x : ℂ))) +
          lowerSemicircleIntegral g ε + upperSemicircleIntegral g₁ R -
          lowerSemicircleIntegral g₂ R =
        2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 := by
    filter_upwards [hIoo] with ε ⟨hε0, hεR⟩
    have hs := indentedContour_split_eq_residue hε0 hεR hsplit hg₁0 hg₁ hg₂
    linear_combination hs
  have hlim : Tendsto (fun ε : ℝ ↦
      ((∫ x in (-R)..(-ε), g (x : ℂ)) + (∫ x in ε..R, g (x : ℂ))) +
        lowerSemicircleIntegral g ε + upperSemicircleIntegral g₁ R -
        lowerSemicircleIntegral g₂ R)
      (𝓝[>] 0)
      (𝓝 ((∫ x in (-R)..R, g (x : ℂ)) + 0 + upperSemicircleIntegral g₁ R -
        lowerSemicircleIntegral g₂ R)) :=
    (((tendsto_excised_real_integral (hg.continuous.comp Complex.continuous_ofReal) R).add
      (tendsto_lowerSemicircleIntegral_nhdsWithin_zero (hg.continuous.continuousAt))).add
      tendsto_const_nhds).sub tendsto_const_nhds
  have hconst : Tendsto (fun _ : ℝ ↦
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0) (𝓝[>] 0)
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0)) :=
    tendsto_const_nhds
  have heq := tendsto_nhds_unique (hlim.congr' hev) hconst
  simpa using heq

/-- **Indented contour-residue evaluation (improper integral).** Under indented contour
splitting and semicircular decay hypotheses, `∫_{-R}^R g(x) dx → 2πi Res(g₁, 0)` as `R → ∞`. -/
theorem tendsto_integral_neg_self_eq_two_pi_I_mul_residue (g g₁ g₂ : ℂ → ℂ)
    (hg : Differentiable ℂ g) (hsplit : ∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = g z)
    (hg₁0 : MeromorphicAt g₁ 0) (hg₁ : DifferentiableOn ℂ g₁ (Set.univ \ {0}))
    (hg₂ : DifferentiableOn ℂ g₂ (Set.univ \ {0}))
    (hupper : Tendsto (upperSemicircleIntegral g₁) atTop (𝓝 0))
    (hlower : Tendsto (lowerSemicircleIntegral g₂) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, g (x : ℂ)) atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0)) := by
  have hev : ∀ᶠ R : ℝ in atTop,
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 -
          upperSemicircleIntegral g₁ R + lowerSemicircleIntegral g₂ R =
        ∫ x in (-R)..R, g (x : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := integral_neg_self_add_semicircles_eq_residue hR hg hsplit hg₁0 hg₁ hg₂
    linear_combination -h
  have hlim : Tendsto (fun R : ℝ ↦
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 -
        upperSemicircleIntegral g₁ R + lowerSemicircleIntegral g₂ R)
      atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 - 0 + 0)) :=
    (tendsto_const_nhds.sub hupper).add hlower
  simpa using hlim.congr' hev

/-- **Indented contour-residue evaluation (Lebesgue integral).** Under indented contour
splitting and semicircular decay hypotheses together with real integrability of `g`,
`∫_{-∞}^∞ g(x) dx = 2πi Res(g₁, 0)`. -/
theorem integral_eq_two_pi_I_mul_residue (g g₁ g₂ : ℂ → ℂ)
    (hg : Differentiable ℂ g) (hsplit : ∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = g z)
    (hg₁0 : MeromorphicAt g₁ 0) (hg₁ : DifferentiableOn ℂ g₁ (Set.univ \ {0}))
    (hg₂ : DifferentiableOn ℂ g₂ (Set.univ \ {0}))
    (hupper : Tendsto (upperSemicircleIntegral g₁) atTop (𝓝 0))
    (hlower : Tendsto (lowerSemicircleIntegral g₂) atTop (𝓝 0))
    (hint : Integrable (fun x : ℝ ↦ g (x : ℂ))) :
    (∫ x : ℝ, g (x : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue g₁ 0 :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id)
    (tendsto_integral_neg_self_eq_two_pi_I_mul_residue g g₁ g₂ hg hsplit hg₁0 hg₁ hg₂ hupper hlower)

/-! ### Higher-Order Pole Residue Formula -/

/-- Product representation `Nat.doubleFactorial (2 * n - 1) = ∏ j : Fin n, (2 * (j : ℕ) + 1)`.
-/
theorem doubleFactorial_odd_eq_prod (n : ℕ) :
    Nat.doubleFactorial (2 * n - 1) = ∏ j : Fin n, (2 * (j : ℕ) + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    induction m with
    | zero => decide
    | succ k ih =>
      have h2 : Nat.doubleFactorial (2 * k + 1) = ∏ j : Fin (k + 1), (2 * (j : ℕ) + 1) := by
        simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using ih
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← h2, show 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 by omega,
        Nat.doubleFactorial_add_two]
      ring

/-- Intermediate higher-order pole residue presentation in terms of `iteratedDeriv`:
`Res(((2n - 1)!! / (2i)^n) * exp (λ * i * z) / z^n, 0) =
(1 / (n - 1)!) * ((2n - 1)!! / (2i)^n) * iteratedDeriv (n - 1) (z ↦ exp (λ * i * z)) 0`. -/
theorem residue_oddDoubleFactorial_exp_mul_zpow_zero_eq_iteratedDeriv
    (lam : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦
          ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
            Complex.exp (lam * Complex.I * z) / z ^ n) 0 =
      (Nat.factorial (n - 1) : ℂ)⁻¹ *
        ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
        iteratedDeriv (n - 1) (fun z : ℂ ↦ Complex.exp (lam * Complex.I * z)) 0 := by
  let G : ℂ → ℂ := fun z ↦ Complex.exp ((lam * Complex.I) * z)
  have hG : AnalyticAt ℂ G 0 := by fun_prop
  have hfg :
      (fun z : ℂ ↦
        ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
          Complex.exp (lam * Complex.I * z) / z ^ n) =ᶠ[𝓝[≠] 0]
      fun z : ℂ ↦
        (((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) * G z) /
          (z - 0) ^ ((n - 1) + 1) := by
    refine .of_forall fun z ↦ ?_
    simp only [G, sub_zero, Nat.sub_add_cancel hn]
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt (by fun_prop),
    iteratedDeriv_const_mul _ (by fun_prop)]
  ring

/-- **Higher-order pole residue formula** for `1 ≤ n`:
`Res(((2n - 1)!! / (2i)^n) * exp (λ * i * z) / z^n, 0) =`
`(2i)⁻¹ * ((2n - 1)!! / (n - 1)!) * (λ / 2)^(n - 1)`. -/
theorem residue_oddDoubleFactorial_exp_mul_zpow_zero (lam : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦
          ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
            Complex.exp (lam * Complex.I * z) / z ^ n) 0 =
      (2 * Complex.I)⁻¹ *
        ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (Nat.factorial (n - 1) : ℂ)) *
        (lam / 2) ^ (n - 1) := by
  have hcongr :
      (fun z : ℂ ↦
        ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
          Complex.exp (lam * Complex.I * z) / z ^ n) =
      fun z : ℂ ↦
        ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
          Complex.exp (Complex.I * lam * z) * z ^ (-(n : ℤ)) := by
    ext z
    rw [zpow_neg, zpow_natCast, mul_comm lam Complex.I, div_eq_mul_inv]
  rw [hcongr, Complex.residue_exp_mul_zpow_zero _ lam n hn]
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have h2I_pow : (2 * Complex.I) ^ n = (2 * Complex.I) * (2 * Complex.I) ^ (n - 1) := by
    conv_lhs =>
      arg 2
      rw [hn1]
    exact pow_succ' (2 * Complex.I) (n - 1)
  have hI2 : (Complex.I * lam) ^ (n - 1) / (2 * Complex.I) ^ (n - 1) = (lam / 2) ^ (n - 1) := by
    rw [← div_pow]
    congr 1
    field_simp [Complex.I_ne_zero]
  rw [h2I_pow, ← hI2]
  ring

/-- Scaled variant of `residue_oddDoubleFactorial_exp_mul_zpow_zero` with an additional constant
factor `s : ℂ` (such as `∏ j, σ_j`). -/
theorem residue_oddDoubleFactorial_exp_mul_zpow_zero_mul (lam s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦
          ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
            Complex.exp (lam * Complex.I * z) / z ^ n * s) 0 =
      (2 * Complex.I)⁻¹ *
        ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (Nat.factorial (n - 1) : ℂ)) *
        (lam / 2) ^ (n - 1) * s := by
  have hcongr :
      (fun z : ℂ ↦
        ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
          Complex.exp (lam * Complex.I * z) / z ^ n * s) =
      fun z : ℂ ↦
        s * (((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
          Complex.exp (lam * Complex.I * z) / z ^ n) := by
    ext z
    ring
  rw [hcongr, TauCeti.Contour.residue_const_mul s,
    residue_oddDoubleFactorial_exp_mul_zpow_zero lam n hn]
  ring

/-! ### Source Erratum Witness -/

private lemma erratumSinc2_integrand {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (-Complex.exp (-Complex.I * muDown R t) / (2 * Complex.I * muDown R t)) *
        deriv (muDown R) t =
      -(1 / 2 : ℂ) * Complex.exp (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
  rw [(hasDerivAt_muDown R t).deriv, muDown]
  have hexp : -Complex.I * (-(R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
      Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by ring
  rw [hexp]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp_ne : Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hRne, Complex.I_ne_zero, hexp_ne]

/-- Counterexample witnessing the lower-contour orientation sign erratum on
`indentedLowerContourIntegral`:
for `g(z) = Complex.sinc z` with upper/lower splitting `g₁(z) = exp(iz)/(2iz)` and
`g₂(z) = -exp(-iz)/(2iz)`, `g` is entire, `g₁ + g₂ = g` on `ℂ \ {0}`, `g₁` and `g₂` are
holomorphic on `ℂ \ {0}`, `∫_{μ_{↓,R}} g₂(z) dz → 0` as `R → ∞`, and for `R = 1/4, ε = 1/8`
the reversed lower contour integral vanishes while the unreversed sum with
`+∫_{μ_{↓,R}} g₂(z) dz` has real part at most `-π / 2` (hence is nonzero). -/
theorem section2_2_lower_contour_sign_counterexample :
    ∃ g₁ g₂ : ℂ → ℂ,
      Differentiable ℂ Complex.sinc ∧
      (∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = Complex.sinc z) ∧
      DifferentiableOn ℂ g₁ (Set.univ \ {0}) ∧
      DifferentiableOn ℂ g₂ (Set.univ \ {0}) ∧
      Tendsto (lowerSemicircleIntegral g₂) atTop (𝓝 0) ∧
      indentedLowerContourIntegral g₂ (1 / 4) (1 / 8) = 0 ∧
      ((∫ x in (-(1 / 4 : ℝ))..(-(1 / 8 : ℝ)), g₂ (x : ℂ)) +
        lowerSemicircleIntegral g₂ (1 / 8) +
        (∫ x in (1 / 8 : ℝ)..(1 / 4 : ℝ), g₂ (x : ℂ)) +
        lowerSemicircleIntegral g₂ (1 / 4)).re ≤ -(Real.pi / 2) := by
  let g₁ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z) / (2 * Complex.I * z)
  let g₂ : ℂ → ℂ := fun z ↦ -Complex.exp (-Complex.I * z) / (2 * Complex.I * z)
  have hsplit : ∀ z : ℂ, z ≠ 0 → g₁ z + g₂ z = Complex.sinc z := fun z hz ↦ by
    simp only [g₁, g₂, complexSinc_eq_exp_div hz]
    ring
  have hg1_diff : DifferentiableOn ℂ g₁ (Set.univ \ {0}) := by
    intro z hz
    have hzne : z ≠ 0 := by simpa using hz.2
    exact (DifferentiableAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hzne)).differentiableWithinAt
  have hg2_diff : DifferentiableOn ℂ g₂ (Set.univ \ {0}) := by
    intro z hz
    have hzne : z ≠ 0 := by simpa using hz.2
    exact (DifferentiableAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hzne)).differentiableWithinAt
  have hlower_lim : Tendsto (lowerSemicircleIntegral g₂) atTop (𝓝 0) := by
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖lowerSemicircleIntegral g₂ R‖ ≤ (Real.pi / 2) * R⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [lowerSemicircleIntegral]
      have hcongr :
          (∫ t in (0 : ℝ)..Real.pi, g₂ (muDown R t) * deriv (muDown R) t) =
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ erratumSinc2_integrand hR t
      rw [hcongr, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_ofNat]
      have hpt : ∀ t ∈ Ioc (0 : ℝ) Real.pi,
          ‖Complex.exp (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
            Real.exp (-R * Real.sin t) := by
        intro t _
        have hre : (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re =
            -R * Real.sin t := by
          rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
          simp [Complex.mul_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
        rw [Complex.norm_exp, hre]
      have hint_exp :
          IntervalIntegrable (fun t : ℝ ↦ Real.exp (-R * Real.sin t)) volume 0 Real.pi :=
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-R * Real.sin t)).intervalIntegrable
          0 Real.pi
      have hint_le :
          ‖∫ t in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
          ∫ t in (0 : ℝ)..Real.pi, Real.exp (-R * Real.sin t) :=
        intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le (.of_forall hpt) hint_exp
      have hjordan := (TauCeti.integral_exp_neg_mul_sin_lt R hR).le
      calc
        (2 : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖
            ≤ (2 : ℝ)⁻¹ * (Real.pi / R) := by gcongr; exact hint_le.trans hjordan
        _ = (Real.pi / 2) * R⁻¹ := by ring
    have hlim : Tendsto (fun R : ℝ ↦ (Real.pi / 2) * R⁻¹) atTop (𝓝 ((Real.pi / 2) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hlim
    exact squeeze_zero_norm' hbound hlim
  have hlow0 : indentedLowerContourIntegral g₂ (1 / 4) (1 / 8) = 0 :=
    indentedLowerContourIntegral_eq_zero (by norm_num) (by norm_num) hg2_diff
  have hre_le :
      ((∫ x in (-(1 / 4 : ℝ))..(-(1 / 8 : ℝ)), g₂ (x : ℂ)) +
        lowerSemicircleIntegral g₂ (1 / 8) +
        (∫ x in (1 / 8 : ℝ)..(1 / 4 : ℝ), g₂ (x : ℂ)) +
        lowerSemicircleIntegral g₂ (1 / 4)).re ≤ -(Real.pi / 2) := by
    have hsum_eq :
        (∫ x in (-(1 / 4 : ℝ))..(-(1 / 8 : ℝ)), g₂ (x : ℂ)) +
          lowerSemicircleIntegral g₂ (1 / 8) +
          (∫ x in (1 / 8 : ℝ)..(1 / 4 : ℝ), g₂ (x : ℂ)) +
          lowerSemicircleIntegral g₂ (1 / 4) =
        2 * lowerSemicircleIntegral g₂ (1 / 4) := by
      have hlow' := hlow0
      rw [indentedLowerContourIntegral_def] at hlow'
      linear_combination hlow'
    rw [hsum_eq, show (2 : ℂ) * lowerSemicircleIntegral g₂ (1 / 4) =
        ((2 : ℝ) : ℂ) * lowerSemicircleIntegral g₂ (1 / 4) by norm_num,
      Complex.re_ofReal_mul]
    have hpt : ∀ t ∈ Icc (0 : ℝ) Real.pi,
        (g₂ (muDown (1 / 4) t) * deriv (muDown (1 / 4)) t).re ≤ -(1 / 4 : ℝ) := by
      intro t _
      let w : ℂ := Complex.I * ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      have hw_norm : ‖w‖ = 1 / 4 := by
        have hex : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num), hex, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_le : ‖w‖ ≤ 1 := by rw [hw_norm]; norm_num
      have hexp_sub : ‖Complex.exp w - 1‖ ≤ 1 / 2 := by
        have h := Complex.norm_exp_sub_one_le hw_le
        rw [hw_norm] at h
        linarith
      have hre_exp : (Complex.exp w).re ≥ 1 / 2 := by
        have h1 : (1 - Complex.exp w).re ≤ ‖1 - Complex.exp w‖ := Complex.re_le_norm _
        rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at h1
        linarith
      have hterm : g₂ (muDown (1 / 4) t) * deriv (muDown (1 / 4)) t =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp w := by
        dsimp only [g₂, w]
        rw [erratumSinc2_integrand (by norm_num : (0 : ℝ) < 1 / 4) t]
        push_cast
        rfl
      rw [hterm, Complex.re_ofReal_mul]
      linarith
    have hint_re :
        (lowerSemicircleIntegral g₂ (1 / 4)).re =
          ∫ t in (0 : ℝ)..Real.pi,
            (g₂ (muDown (1 / 4) t) * deriv (muDown (1 / 4)) t).re := by
      rw [lowerSemicircleIntegral]
      exact (Complex.reCLM.intervalIntegral_comp_comm
        (intervalIntegrable_muDown_of_differentiableOn_compl_zero
          (a := (1 / 4 : ℝ)) (by norm_num) hg2_diff)).symm
    have hint_le :
        (∫ t in (0 : ℝ)..Real.pi,
          (g₂ (muDown (1 / 4) t) * deriv (muDown (1 / 4)) t).re) ≤
        ∫ _ in (0 : ℝ)..Real.pi, -(1 / 4 : ℝ) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_
        intervalIntegrable_const hpt
      refine Continuous.intervalIntegrable ?_ 0 Real.pi
      have hcont_f : Continuous (fun s : ℝ ↦ g₂ (muDown (1 / 4) s)) := by
        rw [continuous_iff_continuousAt]
        intro s
        have hsne : muDown (1 / 4) s ≠ 0 := by simp [muDown, Complex.exp_ne_zero]
        have hopen : IsOpen ((Set.univ : Set ℂ) \ {0}) := isOpen_univ.sdiff isClosed_singleton
        exact (hg2_diff.differentiableAt (hopen.mem_nhds ⟨mem_univ _, hsne⟩)).continuousAt.comp
          (contDiff_muDown (1 / 4)).continuous.continuousAt
      have hd : deriv (muDown (1 / 4)) =
          fun s : ℝ ↦ -Complex.I * ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (s : ℂ)) :=
        funext fun s ↦ (hasDerivAt_muDown (1 / 4) s).deriv
      exact Complex.continuous_re.comp (hcont_f.mul (by rw [hd]; fun_prop))
    rw [hint_re]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    linarith
  exact ⟨g₁, g₂, Complex.differentiable_sinc, hsplit, hg1_diff, hg2_diff, hlower_lim, hlow0,
    hre_le⟩

end Papers.arxiv_2407_15856
