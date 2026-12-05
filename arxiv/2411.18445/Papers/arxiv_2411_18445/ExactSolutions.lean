module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan, Rakesh
   Kumar, "Compact finite-difference scheme for some Sobolev type equations with Dirichlet
   boundary conditions", arXiv:2411.18445, https://arxiv.org/abs/2411.18445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_18445.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Exact Solutions, Equal-Width Conservation Laws, and Errata Witnesses (`arXiv:2411.18445`)

This module proves the exact analytical solutions for all linear Sobolev-type, Equal Width (EW),
undular bore, and inhomogeneous Benjamin–Bona–Mahony–Burgers (BBMB) test cases in Section 4 of
Salian, Rathan, and Kumar (`arXiv:2411.18445`), together with Olver's three differential
conservation laws and solitary-wave invariants for the EW equation, and compiling counterexamples
for three source-paper errata, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_18445.sech`, `Papers.arxiv_2411_18445.hasDerivAt_sech`,
  `Papers.arxiv_2411_18445.sech_sq_add_tanh_sq`: hyperbolic secant definition and calculus.
* `Papers.arxiv_2411_18445.example1_exact_solves`,
  `Papers.arxiv_2411_18445.example2D1_exact_solves`,
  `Papers.arxiv_2411_18445.example2_exact_solves`,
  `Papers.arxiv_2411_18445.example2D2_exact_solves`: exact solutions for the 1D and 2D
  linear advection-free and advection-diffusion Sobolev-type equations.
* `Papers.arxiv_2411_18445.ew_conservation_law_1`,
  `Papers.arxiv_2411_18445.ew_conservation_law_2`,
  `Papers.arxiv_2411_18445.ew_conservation_law_3`: Olver's three differential conservation laws
  $\partial_t \eta_j + \partial_x \chi_j = 0$ for smooth solutions of the EW equation.
* `Papers.arxiv_2411_18445.ew_solitaryWave_solves`,
  `Papers.arxiv_2411_18445.ew_solitaryWave_invariants`,
  `Papers.arxiv_2411_18445.ew_solitaryWave_invariants_numerical`: exact $\mathrm{sech}^2$
  solitary-wave solution and closed-form invariants on $\mathbb{R}$.
* `Papers.arxiv_2411_18445.undularBore_invariant_rates` and
  `Papers.arxiv_2411_18445.undularBore_invariant_rates_numerical`: exact invariant growth rates
  $M_j = \chi_j(-\infty) - \chi_j(+\infty)$ for the undular bore test case.
* `Papers.arxiv_2411_18445.bbmb_sech_solves`: exact $\mathrm{sech}(x - t)$ solution of the
  inhomogeneous BBMB equation.
* `Papers.arxiv_2411_18445.erratum_boundaryB1_last_row_discrepancy`,
  `Papers.arxiv_2411_18445.erratum_oneSidedFirst_order_discrepancy`,
  `Papers.arxiv_2411_18445.erratum_boundaryA2_scaling_discrepancy`: compiling witnesses for
  the boundary matrix entry, one-sided stencil truncation order, and $1/h$ vs $1/h^2$ errata.

## Source correspondence

* `LRRmain.tex:599-601`: 1D advection-free exact solution.
* `LRRmain.tex:707-710`: 2D advection-free exact solution.
* `LRRmain.tex:754-757`: 1D advection-diffusion exact solution.
* `LRRmain.tex:831-837`: 2D advection-diffusion exact solution.
* `LRRmain.tex:866-903`:
  Olver's EW conservation laws, solitary wave solution, and closed-form invariants.
* `LRRmain.tex:1114-1131`: undular bore invariant growth rates.
* `LRRmain.tex:1170-1182`: inhomogeneous BBMB exact solution.
* `LRRmain.tex:362, 395, 410`: errata witnesses for boundary stencil and matrix entries.

## Formalization Notes

* `LRRmain.tex:395`: entry $(M-1, M-2)$ of $\mathbf{B}_1$ is printed as $-1/36$ instead of $-1$.
* `LRRmain.tex:362`: the six-point one-sided stencil at $x_3$ has leading truncation error
  $12 h^5$ on $u(x) = x^6$ ($\mathcal{O}(h^5)$, not $\mathcal{O}(h^6)$).
* `LRRmain.tex:410`: the second-derivative boundary matrix equation prints $1/h$ instead of $1/h^2$.
-/

public section

open MeasureTheory
open scoped ContDiff Matrix

namespace Papers.arxiv_2411_18445

/-! ### Hyperbolic Secant and Tangent Calculus Helpers -/

/-- Hyperbolic secant function $\mathrm{sech}(x) = (\cosh x)^{-1}$. -/
noncomputable def sech (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹

@[simp]
theorem sech_apply (x : ℝ) : sech x = (Real.cosh x)⁻¹ := by
  simp only [sech]

theorem sech_def : sech = fun x ↦ (Real.cosh x)⁻¹ := by
  ext x
  simp only [sech]

/-- Pythagorean identity $\mathrm{sech}^2(x) + \tanh^2(x) = 1$. -/
theorem sech_sq_add_tanh_sq (x : ℝ) : sech x ^ 2 + Real.tanh x ^ 2 = 1 := by
  rw [sech_apply]
  have h := Real.one_sub_tanh_sq x
  rw [one_div, ← inv_pow] at h
  linarith

/-- Pointwise derivative identity $\frac{d}{dx}\mathrm{sech}(x) = -\tanh(x)\,\mathrm{sech}(x)$. -/
theorem hasDerivAt_sech (x : ℝ) : HasDerivAt sech (-Real.tanh x * sech x) x := by
  simpa only [sech_def, sech_apply] using Real.hasDerivAt_inv_cosh x

/-- Derivative of `sech`: $\mathrm{deriv}\ \mathrm{sech}\ x = -\tanh(x)\,\mathrm{sech}(x)$. -/
@[simp]
theorem deriv_sech (x : ℝ) : deriv sech x = -Real.tanh x * sech x :=
  (hasDerivAt_sech x).deriv

/-- Derivative of `Real.tanh`: $\mathrm{deriv}\ \tanh\ x = \mathrm{sech}^2(x)$. -/
theorem deriv_tanh_eq_sech_sq (x : ℝ) : deriv Real.tanh x = sech x ^ 2 := by
  rw [Real.deriv_tanh, sech_apply, one_div, inv_pow]

/-- Exact second-derivative identity for $\mathrm{sech}(x)$:
$(\mathrm{sech})''(x) = (\tanh^2 x - \mathrm{sech}^2 x)\,\mathrm{sech}(x)$. -/
private lemma hasDerivAt_deriv_sech (x : ℝ) :
    HasDerivAt (deriv sech) ((Real.tanh x ^ 2 - sech x ^ 2) * sech x) x := by
  have hfun : deriv sech = fun y ↦ -Real.tanh y * sech y := funext deriv_sech
  rw [hfun]
  have ht := (Real.hasDerivAt_tanh x).fun_neg
  have hs := hasDerivAt_sech x
  refine (ht.fun_mul hs).congr_deriv ?_
  rw [sech_apply, one_div]
  ring

private lemma hasDerivAt_sech_sq (x : ℝ) :
    HasDerivAt (fun y ↦ sech y ^ 2) (-2 * Real.tanh x * sech x ^ 2) x :=
  ((hasDerivAt_sech x).fun_pow 2).congr_deriv (by ring)

private lemma hasDerivAt_sech_sq_deriv (x : ℝ) :
    HasDerivAt (fun y ↦ -2 * Real.tanh y * sech y ^ 2)
      ((4 * Real.tanh x ^ 2 - 2 * sech x ^ 2) * sech x ^ 2) x := by
  have ht := (Real.hasDerivAt_tanh x).const_mul (-2 : ℝ)
  have hs := hasDerivAt_sech_sq x
  refine (ht.fun_mul hs).congr_deriv ?_
  rw [sech_apply, one_div]
  ring

/-! ### Exact Analytical Solutions for Linear Sobolev-Type Benchmarks -/

private lemma hasDerivAt_sin_sub_div (c d t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c - s / d)) (-(1 / d) * Real.cos (c - t / d)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c - s / d) (-(1 / d)) t :=
    ((hasDerivAt_id t).div_const d).const_sub c |>.congr_deriv (by ring)
  simpa only [Function.comp_def] using (Real.hasDerivAt_sin (c - t / d)).comp t hlin |>.congr_deriv
    (by ring)

private lemma hasDerivAt_exp_neg_div (a d t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-a * s / d)) (-(a / d) * Real.exp (-a * t / d)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -a * s / d) (-(a / d)) t :=
    (((hasDerivAt_id t).const_mul (-a)).div_const d).congr_deriv (by ring)
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_exp (-a * t / d)).comp t hlin |>.congr_deriv (by ring)

private lemma hasDerivAt_sin_sub (s x : ℝ) :
    HasDerivAt (fun z ↦ Real.sin (z - s)) (Real.cos (x - s)) x := by
  simpa only [Function.comp_def, id_eq] using
    ((Real.hasDerivAt_sin (x - s)).comp x ((hasDerivAt_id x).sub_const s)).congr_deriv (by ring)

private lemma hasDerivAt_cos_sub (s x : ℝ) :
    HasDerivAt (fun z ↦ Real.cos (z - s)) (-Real.sin (x - s)) x := by
  simpa only [Function.comp_def, id_eq] using
    ((Real.hasDerivAt_cos (x - s)).comp x ((hasDerivAt_id x).sub_const s)).congr_deriv (by ring)

/-- Exact analytical solution for Example 1 (`LRRmain.tex:599-601`, ):
$u(x, t) = e^{-t/2} \sin x$ satisfies $u_t = u_{xx} + u_{xxt}$ and $u(x, 0) = \sin x$. -/
theorem example1_exact_solves (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-t / 2) * Real.sin x
    let u_t : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u x s) t
    let u_x : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u y t) x
    let u_xx : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u_x y t) x
    let u_xxt : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u_xx x s) t
    linearSobolevResidual 0 1 1 u_t u_x u_xx u_xxt x t = 0 ∧ u x 0 = Real.sin x := by
  intro u u_t u_x u_xx u_xxt
  have hexp (s : ℝ) : HasDerivAt (fun r ↦ Real.exp (-r / 2)) (-(1 / 2) * Real.exp (-s / 2)) s := by
    simpa only [neg_one_mul, one_mul] using hasDerivAt_exp_neg_div 1 2 s
  have hut : u_t x t = -(1 / 2 : ℝ) * Real.exp (-t / 2) * Real.sin x :=
    ((hexp t).mul_const (Real.sin x)).deriv
  have hux : ∀ y s, u_x y s = Real.exp (-s / 2) * Real.cos y := fun y s ↦
    ((Real.hasDerivAt_sin y).const_mul (Real.exp (-s / 2))).deriv
  have huxx : ∀ y s, u_xx y s = -Real.exp (-s / 2) * Real.sin y := fun y s ↦ by
    have hfun : (fun z ↦ u_x z s) = fun z ↦ Real.exp (-s / 2) * Real.cos z :=
      funext fun z ↦ hux z s
    dsimp only [u_xx]
    rw [hfun]
    have hd := ((Real.hasDerivAt_cos y).const_mul (Real.exp (-s / 2))).deriv
    linarith
  have huxxt : u_xxt x t = (1 / 2 : ℝ) * Real.exp (-t / 2) * Real.sin x := by
    have hfun : (fun s ↦ u_xx x s) = fun s ↦ -Real.exp (-s / 2) * Real.sin x :=
      funext fun s ↦ huxx x s
    dsimp only [u_xxt]
    rw [hfun]
    exact (((hexp t).fun_neg.mul_const (Real.sin x)).congr_deriv (by ring)).deriv
  rw [linearSobolevResidual_def, hut, huxx x t, huxxt]
  refine ⟨by ring, ?_⟩
  simp [u]

/-- Exact analytical solution for 2D Example 1 (`LRRmain.tex:707-710`, ):
$u(x, y, t) = e^{-2t/3} \sin x \sin y$ satisfies $u_t = u_{xx} + u_{yy} + u_{xxt} + u_{yyt}$
and $u(x, y, 0) = \sin x \sin y$. -/
theorem example2D1_exact_solves (x y t : ℝ) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ Real.exp (-2 * t / 3) * Real.sin x * Real.sin y
    let u_t : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun s ↦ u x y s) t
    let u_x : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun ξ ↦ u ξ y t) x
    let u_y : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun η ↦ u x η t) y
    let u_xx : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun ξ ↦ u_x ξ y t) x
    let u_yy : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun η ↦ u_y x η t) y
    let u_xxt : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun s ↦ u_xx x y s) t
    let u_yyt : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun s ↦ u_yy x y s) t
    linearSobolev2DResidual 0 0 1 1 1 1 u_t u_x u_y u_xx u_yy u_xxt u_yyt x y t = 0 ∧
      u x y 0 = Real.sin x * Real.sin y := by
  intro u u_t u_x u_y u_xx u_yy u_xxt u_yyt
  have hut : u_t x y t = -(2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin x * Real.sin y :=
    (((hasDerivAt_exp_neg_div 2 3 t).mul_const (Real.sin x)).mul_const (Real.sin y)).deriv
  have hux : ∀ ξ η s, u_x ξ η s = Real.exp (-2 * s / 3) * Real.cos ξ * Real.sin η :=
    fun ξ η s ↦ (((Real.hasDerivAt_sin ξ).const_mul (Real.exp (-2 * s / 3))).mul_const _).deriv
  have huy : ∀ ξ η s, u_y ξ η s = Real.exp (-2 * s / 3) * Real.sin ξ * Real.cos η :=
    fun ξ η s ↦ ((Real.hasDerivAt_sin η).const_mul (Real.exp (-2 * s / 3) * Real.sin ξ)).deriv
  have huxx : ∀ ξ η s, u_xx ξ η s = -Real.exp (-2 * s / 3) * Real.sin ξ * Real.sin η :=
    fun ξ η s ↦ by
      have hfun : (fun z ↦ u_x z η s) = fun z ↦ Real.exp (-2 * s / 3) * Real.cos z * Real.sin η :=
        funext fun z ↦ hux z η s
      dsimp only [u_xx]
      rw [hfun]
      exact ((((Real.hasDerivAt_cos ξ).const_mul _).mul_const _).congr_deriv (by ring)).deriv
  have huyy : ∀ ξ η s, u_yy ξ η s = -Real.exp (-2 * s / 3) * Real.sin ξ * Real.sin η :=
    fun ξ η s ↦ by
      have hfun : (fun z ↦ u_y ξ z s) = fun z ↦ Real.exp (-2 * s / 3) * Real.sin ξ * Real.cos z :=
        funext fun z ↦ huy ξ z s
      dsimp only [u_yy]
      rw [hfun]
      exact (((Real.hasDerivAt_cos η).const_mul _).congr_deriv (by ring)).deriv
  have hdt : deriv (fun s ↦ -Real.exp (-2 * s / 3) * Real.sin x * Real.sin y) t =
      (2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin x * Real.sin y :=
    ((((hasDerivAt_exp_neg_div 2 3 t).fun_neg.mul_const _).mul_const _).congr_deriv
      (by ring)).deriv
  have huxxt : u_xxt x y t = (2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin x * Real.sin y := by
    have hfun : (fun s ↦ u_xx x y s) = fun s ↦ -Real.exp (-2 * s / 3) * Real.sin x * Real.sin y :=
      funext fun s ↦ huxx x y s
    dsimp only [u_xxt]
    rw [hfun, hdt]
  have huyyt : u_yyt x y t = (2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin x * Real.sin y := by
    have hfun : (fun s ↦ u_yy x y s) = fun s ↦ -Real.exp (-2 * s / 3) * Real.sin x * Real.sin y :=
      funext fun s ↦ huyy x y s
    dsimp only [u_yyt]
    rw [hfun, hdt]
  rw [linearSobolev2DResidual_def, hut, huxx x y t, huyy x y t, huxxt, huyyt]
  refine ⟨by ring, ?_⟩
  simp [u]

/-- Exact analytical solution for Example 2 (`LRRmain.tex:754-757`, ):
$u(x, t) = e^{-t/2} \sin(x - t/2)$ satisfies $u_t + u_x = u_{xx} + u_{xxt}$ and
$u(x, 0) = \sin x$. -/
theorem example2_exact_solves (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-t / 2) * Real.sin (x - t / 2)
    let u_t : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u x s) t
    let u_x : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u y t) x
    let u_xx : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u_x y t) x
    let u_xxt : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u_xx x s) t
    linearSobolevResidual 1 1 1 u_t u_x u_xx u_xxt x t = 0 ∧ u x 0 = Real.sin x := by
  intro u u_t u_x u_xx u_xxt
  have hexp (s : ℝ) : HasDerivAt (fun r ↦ Real.exp (-r / 2)) (-(1 / 2) * Real.exp (-s / 2)) s := by
    simpa only [neg_one_mul, one_mul] using hasDerivAt_exp_neg_div 1 2 s
  have hut : u_t x t =
      -(1 / 2 : ℝ) * Real.exp (-t / 2) * (Real.sin (x - t / 2) + Real.cos (x - t / 2)) :=
    (((hexp t).fun_mul (hasDerivAt_sin_sub_div x 2 t)).congr_deriv (by ring)).deriv
  have hux : ∀ y s, u_x y s = Real.exp (-s / 2) * Real.cos (y - s / 2) := fun y s ↦
    ((hasDerivAt_sin_sub (s / 2) y).const_mul (Real.exp (-s / 2))).deriv
  have huxx : ∀ y s, u_xx y s = -Real.exp (-s / 2) * Real.sin (y - s / 2) := fun y s ↦ by
    have hfun : (fun z ↦ u_x z s) = fun z ↦ Real.exp (-s / 2) * Real.cos (z - s / 2) :=
      funext fun z ↦ hux z s
    dsimp only [u_xx]
    rw [hfun]
    exact (((hasDerivAt_cos_sub (s / 2) y).const_mul (Real.exp (-s / 2))).congr_deriv
      (by ring)).deriv
  have huxxt : u_xxt x t =
      (1 / 2 : ℝ) * Real.exp (-t / 2) * (Real.sin (x - t / 2) + Real.cos (x - t / 2)) := by
    have hfun : (fun s ↦ u_xx x s) = fun s ↦ -Real.exp (-s / 2) * Real.sin (x - s / 2) :=
      funext fun s ↦ huxx x s
    dsimp only [u_xxt]
    rw [hfun]
    exact (((hexp t).fun_neg.fun_mul (hasDerivAt_sin_sub_div x 2 t)).congr_deriv (by ring)).deriv
  rw [linearSobolevResidual_def, hut, hux x t, huxx x t, huxxt]
  refine ⟨by ring, ?_⟩
  simp [u]

/-- Exact analytical solution for 2D Example 2 (`LRRmain.tex:831-837`, ):
$u(x, y, t) = e^{-2t/3} \sin(x - t/3) \sin(y - t/3)$ satisfies
$u_t + u_x + u_y = u_{xx} + u_{yy} + u_{xxt} + u_{yyt}$ and $u(x, y, 0) = \sin x \sin y$. -/
theorem example2D2_exact_solves (x y t : ℝ) :
    let u : ℝ → ℝ → ℝ → ℝ :=
      fun x y t ↦ Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.sin (y - t / 3)
    let u_t : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun s ↦ u x y s) t
    let u_x : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun ξ ↦ u ξ y t) x
    let u_y : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun η ↦ u x η t) y
    let u_xx : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun ξ ↦ u_x ξ y t) x
    let u_yy : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun η ↦ u_y x η t) y
    let u_xxt : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun s ↦ u_xx x y s) t
    let u_yyt : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ deriv (fun s ↦ u_yy x y s) t
    linearSobolev2DResidual 1 1 1 1 1 1 u_t u_x u_y u_xx u_yy u_xxt u_yyt x y t = 0 ∧
      u x y 0 = Real.sin x * Real.sin y := by
  intro u u_t u_x u_y u_xx u_yy u_xxt u_yyt
  have hut : u_t x y t =
      -(2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.sin (y - t / 3) -
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.cos (x - t / 3) * Real.sin (y - t / 3) -
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.cos (y - t / 3) :=
    (((((hasDerivAt_exp_neg_div 2 3 t).fun_mul (hasDerivAt_sin_sub_div x 3 t)).fun_mul
      (hasDerivAt_sin_sub_div y 3 t))).congr_deriv (by ring)).deriv
  have hux : ∀ ξ η s,
      u_x ξ η s = Real.exp (-2 * s / 3) * Real.cos (ξ - s / 3) * Real.sin (η - s / 3) :=
    fun ξ η s ↦ (((hasDerivAt_sin_sub (s / 3) ξ).const_mul _).mul_const _).deriv
  have huy : ∀ ξ η s,
      u_y ξ η s = Real.exp (-2 * s / 3) * Real.sin (ξ - s / 3) * Real.cos (η - s / 3) :=
    fun ξ η s ↦ ((hasDerivAt_sin_sub (s / 3) η).const_mul _).deriv
  have huxx : ∀ ξ η s,
      u_xx ξ η s = -Real.exp (-2 * s / 3) * Real.sin (ξ - s / 3) * Real.sin (η - s / 3) :=
    fun ξ η s ↦ by
      have hfun : (fun z ↦ u_x z η s) =
          fun z ↦ Real.exp (-2 * s / 3) * Real.cos (z - s / 3) * Real.sin (η - s / 3) :=
        funext fun z ↦ hux z η s
      dsimp only [u_xx]
      rw [hfun]
      exact ((((hasDerivAt_cos_sub (s / 3) ξ).const_mul _).mul_const _).congr_deriv (by ring)).deriv
  have huyy : ∀ ξ η s,
      u_yy ξ η s = -Real.exp (-2 * s / 3) * Real.sin (ξ - s / 3) * Real.sin (η - s / 3) :=
    fun ξ η s ↦ by
      have hfun : (fun z ↦ u_y ξ z s) =
          fun z ↦ Real.exp (-2 * s / 3) * Real.sin (ξ - s / 3) * Real.cos (z - s / 3) :=
        funext fun z ↦ huy ξ z s
      dsimp only [u_yy]
      rw [hfun]
      exact (((hasDerivAt_cos_sub (s / 3) η).const_mul _).congr_deriv (by ring)).deriv
  have hdt : deriv (fun s ↦ -Real.exp (-2 * s / 3) * Real.sin (x - s / 3) *
        Real.sin (y - s / 3)) t =
      (2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.sin (y - t / 3) +
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.cos (x - t / 3) * Real.sin (y - t / 3) +
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.cos (y - t / 3) :=
    (((((hasDerivAt_exp_neg_div 2 3 t).fun_neg.fun_mul (hasDerivAt_sin_sub_div x 3 t)).fun_mul
      (hasDerivAt_sin_sub_div y 3 t))).congr_deriv (by ring)).deriv
  have huxxt : u_xxt x y t =
      (2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.sin (y - t / 3) +
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.cos (x - t / 3) * Real.sin (y - t / 3) +
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.cos (y - t / 3) := by
    have hfun : (fun s ↦ u_xx x y s) =
        fun s ↦ -Real.exp (-2 * s / 3) * Real.sin (x - s / 3) * Real.sin (y - s / 3) :=
      funext fun s ↦ huxx x y s
    dsimp only [u_xxt]
    rw [hfun, hdt]
  have huyyt : u_yyt x y t =
      (2 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.sin (y - t / 3) +
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.cos (x - t / 3) * Real.sin (y - t / 3) +
      (1 / 3 : ℝ) * Real.exp (-2 * t / 3) * Real.sin (x - t / 3) * Real.cos (y - t / 3) := by
    have hfun : (fun s ↦ u_yy x y s) =
        fun s ↦ -Real.exp (-2 * s / 3) * Real.sin (x - s / 3) * Real.sin (y - s / 3) :=
      funext fun s ↦ huyy x y s
    dsimp only [u_yyt]
    rw [hfun, hdt]
  rw [linearSobolev2DResidual_def, hut, hux x y t, huy x y t, huxx x y t, huyy x y t, huxxt, huyyt]
  refine ⟨by ring, ?_⟩
  simp [u]

/-! ### Equal Width (EW) Conservation Laws and Solitary-Wave Solutions -/

private lemma hasDerivAt_timeSlice {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (x t : ℝ) : HasDerivAt (fun s ↦ u x s) (deriv (fun s ↦ u x s) t) t :=
  ((hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t).hasDerivAt

private lemma hasDerivAt_spaceSlice {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (x t : ℝ) : HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) x) x :=
  ((hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x).hasDerivAt

private lemma contDiffAt_ux_pair {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (p : ℝ × ℝ) : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u z q.2) q.1) p := by
  have h0 : ContDiff ℝ ((2 : ℕ∞ω) + 1) (fun q : ℝ × (ℝ × ℝ) ↦ u (q.1 + q.2.1) q.2.2) :=
    hu.comp ((contDiff_fst.add (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hd : ContDiffAt ℝ 2
      (fun q : ℝ × ℝ ↦ deriv (fun s ↦ u (s + q.1) q.2) 0) p :=
    TauCeti.contDiffAt_deriv_slice_left (n := (2 : ℕ∞ω)) (a := (0 : ℝ)) (b := p) h0.contDiffAt
  refine hd.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  have hadd : HasDerivAt (fun s : ℝ ↦ s + q.1) 1 0 := (hasDerivAt_id 0).add_const q.1
  have hdiff : HasDerivAt (fun z ↦ u z q.2) (deriv (fun z ↦ u z q.2) (0 + q.1)) (0 + q.1) :=
    hasDerivAt_spaceSlice hu (0 + q.1) q.2
  have hcomp := (hdiff.comp 0 hadd).deriv
  dsimp only
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, zero_add, mul_one]

private lemma hasDerivAt_ux_time {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (x t : ℝ) : HasDerivAt (fun s ↦ deriv (fun z ↦ u z s) x)
      (deriv (fun s ↦ deriv (fun z ↦ u z s) x) t) t := by
  have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.2 q.1) (t, x) :=
    (hu.of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst) |>.contDiffAt
  exact h2.differentiableAt_deriv_snd.hasDerivAt

private lemma hasDerivAt_ut_space {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (x t : ℝ) : HasDerivAt (fun y ↦ deriv (fun s ↦ u y s) t)
      (deriv (fun y ↦ deriv (fun s ↦ u y s) t) x) x := by
  have h2 : ContDiffAt ℝ 2 (Function.uncurry u) (x, t) :=
    (hu.of_le (by norm_num)).contDiffAt
  exact h2.differentiableAt_deriv_snd.hasDerivAt

private lemma hasDerivAt_uxt_space {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (x t : ℝ) : HasDerivAt (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ u z s) y) t)
      (deriv (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ u z s) y) t) x) x :=
  (contDiffAt_ux_pair hu (x, t)).differentiableAt_deriv_snd.hasDerivAt

private lemma ew_mixed_comm {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (x t : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ u y s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ u y s) t) x ∧
    deriv (fun s ↦ deriv (fun y ↦ deriv (fun z ↦ u z s) y) x) t =
      deriv (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ u z s) y) t) x := by
  have hu2 : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry u) (x, t) := by
    have hle : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 3 := by simp; norm_num
    exact (hu.of_le hle).contDiffAt
  have hcomm1 : deriv (fun s ↦ deriv (fun y ↦ u y s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ u y s) t) x := by
    simpa [Function.uncurry] using (deriv_deriv_comm (g := Function.uncurry u) hu2).symm
  have h1 : ContDiffAt ℝ (minSmoothness ℝ 2)
      (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u z q.2) q.1) (x, t) := by
    simpa using contDiffAt_ux_pair hu (x, t)
  have hcomm2 : deriv (fun s ↦ deriv (fun y ↦ deriv (fun z ↦ u z s) y) x) t =
      deriv (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ u z s) y) t) x := by
    simpa using (deriv_deriv_comm (g := fun q : ℝ × ℝ ↦ deriv (fun z ↦ u z q.2) q.1) h1).symm
  exact ⟨hcomm1, hcomm2⟩

/-- Olver's first conservation law (`LRRmain.tex:867-870`, ) for the Equal
Width equation $u_t + u u_x = \delta u_{xxt}$:
$\partial_t \eta_1 + \partial_x \chi_1 = 0$ with $\eta_1 = u$ and
$\chi_1 = \frac{1}{2} u^2 - \delta u_{xt}$. -/
theorem ew_conservation_law_1 (δ : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (x t : ℝ)
    (hsol : equalWidthResidual δ u
      (fun y s ↦ deriv (fun r ↦ u y r) s)
      (fun y s ↦ deriv (fun z ↦ u z s) y)
      (fun y s ↦ deriv (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ u w r) z) y) s) x t = 0) :
    let η₁ : ℝ → ℝ → ℝ := fun y s ↦ u y s
    let χ₁ : ℝ → ℝ → ℝ := fun y s ↦
      (1 / 2 : ℝ) * u y s ^ 2 - δ * deriv (fun r ↦ deriv (fun z ↦ u z r) y) s
    deriv (fun s ↦ η₁ x s) t + deriv (fun y ↦ χ₁ y t) x = 0 := by
  intro η₁ χ₁
  have ⟨_, hcomm2⟩ := ew_mixed_comm hu x t
  have hu_x := hasDerivAt_spaceSlice hu x t
  have huxt := hasDerivAt_uxt_space hu x t
  have hchi : HasDerivAt (fun y ↦ χ₁ y t)
      ((u x t) * deriv (fun y ↦ u y t) x -
        δ * deriv (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ u z s) y) t) x) x := by
    have hsq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * u y t ^ 2)
        ((u x t) * deriv (fun y ↦ u y t) x) x :=
      ((hu_x.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact hsq.fun_sub (huxt.const_mul δ)
  rw [equalWidthResidual_def] at hsol
  dsimp only [η₁]
  rw [hchi.deriv, ← hcomm2]
  linarith

/-- Olver's second conservation law (`LRRmain.tex:867-870`, ) for the Equal
Width equation $u_t + u u_x = \delta u_{xxt}$:
$\partial_t \eta_2 + \partial_x \chi_2 = 0$ with $\eta_2 = u^2 + \delta u_x^2$ and
$\chi_2 = \frac{2}{3} u^3 - 2\delta u u_{xt}$. -/
theorem ew_conservation_law_2 (δ : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (x t : ℝ)
    (hsol : equalWidthResidual δ u
      (fun y s ↦ deriv (fun r ↦ u y r) s)
      (fun y s ↦ deriv (fun z ↦ u z s) y)
      (fun y s ↦ deriv (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ u w r) z) y) s) x t = 0) :
    let η₂ : ℝ → ℝ → ℝ := fun y s ↦ u y s ^ 2 + δ * deriv (fun z ↦ u z s) y ^ 2
    let χ₂ : ℝ → ℝ → ℝ := fun y s ↦
      (2 / 3 : ℝ) * u y s ^ 3 - 2 * δ * u y s * deriv (fun r ↦ deriv (fun z ↦ u z r) y) s
    deriv (fun s ↦ η₂ x s) t + deriv (fun y ↦ χ₂ y t) x = 0 := by
  intro η₂ χ₂
  have ⟨hcomm1, hcomm2⟩ := ew_mixed_comm hu x t
  have hu_t := hasDerivAt_timeSlice hu x t
  have hu_x := hasDerivAt_spaceSlice hu x t
  have hux_t := hasDerivAt_ux_time hu x t
  have huxt := hasDerivAt_uxt_space hu x t
  have hη : HasDerivAt (fun s ↦ η₂ x s)
      (2 * u x t * deriv (fun s ↦ u x s) t +
        2 * δ * deriv (fun z ↦ u z t) x * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t) t :=
    ((hu_t.fun_pow 2).fun_add ((hux_t.fun_pow 2).const_mul δ)).congr_deriv (by ring)
  have hχ : HasDerivAt (fun y ↦ χ₂ y t)
      (2 * u x t ^ 2 * deriv (fun y ↦ u y t) x -
        2 * δ * deriv (fun y ↦ u y t) x * deriv (fun r ↦ deriv (fun z ↦ u z r) x) t -
        2 * δ * u x t * deriv (fun y ↦ deriv (fun r ↦ deriv (fun z ↦ u z r) y) t) x) x := by
    have h1 : HasDerivAt (fun y ↦ (2 / 3 : ℝ) * u y t ^ 3)
        (2 * u x t ^ 2 * deriv (fun y ↦ u y t) x) x :=
      ((hu_x.fun_pow 3).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ (2 * δ * u y t) * deriv (fun r ↦ deriv (fun z ↦ u z r) y) t)
        ((2 * δ * deriv (fun y ↦ u y t) x) * deriv (fun r ↦ deriv (fun z ↦ u z r) x) t +
          (2 * δ * u x t) * deriv (fun y ↦ deriv (fun r ↦ deriv (fun z ↦ u z r) y) t) x) x :=
      (hu_x.const_mul (2 * δ)).fun_mul huxt
    exact (h1.fun_sub h2).congr_deriv (by ring)
  rw [equalWidthResidual_def] at hsol
  rw [hη.deriv, hχ.deriv, hcomm1, ← hcomm2]
  linear_combination 2 * u x t * hsol

/-- Olver's third conservation law (`LRRmain.tex:867-870`, ) for the Equal
Width equation $u_t + u u_x = \delta u_{xxt}$:
$\partial_t \eta_3 + \partial_x \chi_3 = 0$ with $\eta_3 = u^3$ and
$\chi_3 = \frac{3}{4} u^4 - 3\delta u^2 u_{xt} + 3\delta^2 u_{xt}^2 - 3\delta u_t^2$. -/
theorem ew_conservation_law_3 (δ : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (x t : ℝ)
    (hsol : equalWidthResidual δ u
      (fun y s ↦ deriv (fun r ↦ u y r) s)
      (fun y s ↦ deriv (fun z ↦ u z s) y)
      (fun y s ↦ deriv (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ u w r) z) y) s) x t = 0) :
    let η₃ : ℝ → ℝ → ℝ := fun y s ↦ u y s ^ 3
    let u_t : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun r ↦ u y r) s
    let u_xt : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun r ↦ deriv (fun z ↦ u z r) y) s
    let χ₃ : ℝ → ℝ → ℝ := fun y s ↦
      (3 / 4 : ℝ) * u y s ^ 4 - 3 * δ * u y s ^ 2 * u_xt y s +
        3 * δ ^ 2 * u_xt y s ^ 2 - 3 * δ * u_t y s ^ 2
    deriv (fun s ↦ η₃ x s) t + deriv (fun y ↦ χ₃ y t) x = 0 := by
  intro η₃ u_t u_xt χ₃
  have ⟨hcomm1, hcomm2⟩ := ew_mixed_comm hu x t
  have hu_t := hasDerivAt_timeSlice hu x t
  have hu_x := hasDerivAt_spaceSlice hu x t
  have hut_x := hasDerivAt_ut_space hu x t
  have huxt := hasDerivAt_uxt_space hu x t
  have hη : HasDerivAt (fun s ↦ η₃ x s) (3 * u x t ^ 2 * u_t x t) t :=
    (hu_t.fun_pow 3).congr_deriv (by ring)
  have hχ : HasDerivAt (fun y ↦ χ₃ y t)
      (3 * u x t ^ 3 * deriv (fun y ↦ u y t) x -
        6 * δ * u x t * deriv (fun y ↦ u y t) x * u_xt x t -
        3 * δ * u x t ^ 2 * deriv (fun y ↦ u_xt y t) x +
        6 * δ ^ 2 * u_xt x t * deriv (fun y ↦ u_xt y t) x -
        6 * δ * u_t x t * deriv (fun y ↦ u_t y t) x) x := by
    have h1 : HasDerivAt (fun y ↦ (3 / 4 : ℝ) * u y t ^ 4)
        (3 * u x t ^ 3 * deriv (fun y ↦ u y t) x) x :=
      ((hu_x.fun_pow 4).const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ 3 * δ * u y t ^ 2 * u_xt y t)
        (6 * δ * u x t * deriv (fun y ↦ u y t) x * u_xt x t +
          3 * δ * u x t ^ 2 * deriv (fun y ↦ u_xt y t) x) x :=
      (((hu_x.fun_pow 2).const_mul (3 * δ)).fun_mul huxt).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y ↦ 3 * δ ^ 2 * u_xt y t ^ 2)
        (6 * δ ^ 2 * u_xt x t * deriv (fun y ↦ u_xt y t) x) x :=
      ((huxt.fun_pow 2).const_mul (3 * δ ^ 2)).congr_deriv (by ring)
    have h4 : HasDerivAt (fun y ↦ 3 * δ * u_t y t ^ 2)
        (6 * δ * u_t x t * deriv (fun y ↦ u_t y t) x) x :=
      ((hut_x.fun_pow 2).const_mul (3 * δ)).congr_deriv (by ring)
    exact (((h1.fun_sub h2).fun_add h3).fun_sub h4).congr_deriv (by ring)
  rw [equalWidthResidual_def] at hsol
  rw [hη.deriv, hχ.deriv]
  have h1 : deriv (fun y ↦ u_t y t) x = u_xt x t := by
    dsimp only [u_t, u_xt]
    exact hcomm1.symm
  have h2 : deriv (fun y ↦ u_xt y t) x =
      deriv (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ u w r) z) x) t := by
    dsimp only [u_xt]
    exact hcomm2.symm
  rw [h1, h2]
  linear_combination (3 * u x t ^ 2 - 6 * δ * u_xt x t) * hsol

/-- Exact solitary-wave solution for the Equal Width equation (`LRRmain.tex:885`,
): $u(x, t) = 3 c\,\mathrm{sech}^2(k(x - x_0 - c t))$ solves
$u_t + u u_x = \delta u_{xxt}$ whenever $4 \delta k^2 = 1$. -/
theorem ew_solitaryWave_solves {δ c k x₀ : ℝ} (hk : 4 * δ * k ^ 2 = 1) (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ 3 * c * sech (k * (x - x₀ - c * t)) ^ 2
    let u_t : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u x s) t
    let u_x : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u y t) x
    let u_xx : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u_x y t) x
    let u_xxt : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u_xx x s) t
    equalWidthResidual δ u u_t u_x u_xxt x t = 0 := by
  intro u u_t u_x u_xx u_xxt
  set θ : ℝ → ℝ → ℝ := fun y s ↦ k * (y - x₀ - c * s)
  have hθ_t (y s : ℝ) : HasDerivAt (fun r ↦ θ y r) (-c * k) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ y - x₀ - c * r) (-c) s :=
      (((hasDerivAt_id s).const_mul c).const_sub (y - x₀)).congr_deriv (by ring)
    exact (hlin.const_mul k).congr_deriv (by ring)
  have hθ_x (y s : ℝ) : HasDerivAt (fun z ↦ θ z s) k y := by
    have hlin : HasDerivAt (fun z : ℝ ↦ z - x₀ - c * s) 1 y :=
      ((hasDerivAt_id y).sub_const x₀).sub_const (c * s)
    exact (hlin.const_mul k).congr_deriv (by ring)
  have hut : u_t x t = 6 * c ^ 2 * k * Real.tanh (θ x t) * sech (θ x t) ^ 2 := by
    dsimp only [u_t, u]
    have hs : HasDerivAt (fun s ↦ 3 * c * sech (θ x s) ^ 2)
        (3 * c * (-2 * Real.tanh (θ x t) * sech (θ x t) ^ 2 * (-c * k))) t := by
      simpa only [Function.comp_def] using
        ((hasDerivAt_sech_sq (θ x t)).comp t (hθ_t x t)).const_mul (3 * c)
    rw [hs.deriv]
    ring
  have hux : ∀ y s, u_x y s = -6 * c * k * Real.tanh (θ y s) * sech (θ y s) ^ 2 := fun y s ↦ by
    dsimp only [u_x, u]
    have hs : HasDerivAt (fun z ↦ 3 * c * sech (θ z s) ^ 2)
        (3 * c * (-2 * Real.tanh (θ y s) * sech (θ y s) ^ 2 * k)) y := by
      simpa only [Function.comp_def] using
        ((hasDerivAt_sech_sq (θ y s)).comp y (hθ_x y s)).const_mul (3 * c)
    rw [hs.deriv]
    ring
  have huxx : ∀ y s, u_xx y s =
      3 * c * k ^ 2 * (4 * Real.tanh (θ y s) ^ 2 - 2 * sech (θ y s) ^ 2) *
        sech (θ y s) ^ 2 := fun y s ↦ by
    have hfun : (fun z ↦ u_x z s) =
        fun z ↦ (3 * c * k) * (-2 * Real.tanh (θ z s) * sech (θ z s) ^ 2) := by
      ext z
      rw [hux z s]
      ring
    dsimp only [u_xx]
    rw [hfun]
    have hd : HasDerivAt (fun z ↦ (3 * c * k) * (-2 * Real.tanh (θ z s) * sech (θ z s) ^ 2))
        ((3 * c * k) * ((4 * Real.tanh (θ y s) ^ 2 - 2 * sech (θ y s) ^ 2) *
          sech (θ y s) ^ 2 * k)) y := by
      simpa only [Function.comp_def] using
        ((hasDerivAt_sech_sq_deriv (θ y s)).comp y (hθ_x y s)).const_mul (3 * c * k)
    rw [hd.deriv]
    ring
  have huxxt : u_xxt x t =
      24 * c ^ 2 * k ^ 3 * Real.tanh (θ x t) * sech (θ x t) ^ 2 -
      72 * c ^ 2 * k ^ 3 * Real.tanh (θ x t) * sech (θ x t) ^ 4 := by
    have hpoly : (fun s ↦ u_xx x s) = fun s ↦
        12 * c * k ^ 2 * sech (θ x s) ^ 2 - 18 * c * k ^ 2 * sech (θ x s) ^ 4 := by
      ext s
      rw [huxx x s]
      have hpy := sech_sq_add_tanh_sq (θ x s)
      linear_combination 12 * c * k ^ 2 * sech (θ x s) ^ 2 * hpy
    dsimp only [u_xxt]
    rw [hpoly]
    have hd2 : HasDerivAt (fun s ↦ sech (θ x s) ^ 2)
        ((-2 * Real.tanh (θ x t) * sech (θ x t) ^ 2) * (-c * k)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_sech_sq (θ x t)).comp t (hθ_t x t)
    have hd4 : HasDerivAt (fun s ↦ sech (θ x s) ^ 4)
        ((4 * sech (θ x t) ^ 3 * (-Real.tanh (θ x t) * sech (θ x t))) * (-c * k)) t := by
      simpa only [Function.comp_def, Nat.cast_ofNat] using
        ((hasDerivAt_sech (θ x t)).fun_pow 4).comp t (hθ_t x t)
    have htot := (hd2.const_mul (12 * c * k ^ 2)).fun_sub (hd4.const_mul (18 * c * k ^ 2))
    rw [htot.deriv]
    ring
  rw [equalWidthResidual_def, hut, hux x t, huxxt]
  dsimp only [u]
  linear_combination -6 * c ^ 2 * k * Real.tanh (θ x t) * sech (θ x t) ^ 2 *
    (1 - 3 * sech (θ x t) ^ 2) * hk

private lemma integrable_sech_pow {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun z : ℝ ↦ sech z ^ n) := by
  refine (TauCeti.integrable_one_div_cosh_sq).mono'
    (((Real.continuous_cosh.inv₀ fun _ ↦ (Real.cosh_pos _).ne').pow n).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  have h0 : 0 ≤ sech z := inv_nonneg.mpr (Real.cosh_pos z).le
  have h1 : sech z ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh z)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n), one_div, ← inv_pow, ← sech_apply]
  exact pow_le_pow_of_le_one h0 h1 hn

private lemma integral_sech_sq : (∫ z : ℝ, sech z ^ 2) = 2 := by
  simpa only [sech_apply, one_div, inv_pow] using TauCeti.integral_one_div_cosh_sq

private lemma integral_sech_pow_four : (∫ z : ℝ, sech z ^ 4) = 4 / 3 := by
  let P : ℝ → ℝ := fun u ↦ u - u ^ 3 / 3
  have hP : Continuous P := by fun_prop
  have hderiv : ∀ z : ℝ, HasDerivAt (fun y ↦ P (Real.tanh y)) (sech z ^ 4) z := fun z ↦ by
    have ht := Real.hasDerivAt_tanh z
    refine (ht.fun_sub ((ht.fun_pow 3).div_const 3)).congr_deriv ?_
    have hpy := sech_sq_add_tanh_sq z
    rw [sech_apply] at hpy ⊢
    linear_combination -((Real.cosh z)⁻¹ ^ 2) * hpy
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (integrable_sech_pow (by norm_num))
    ((hP.tendsto (-1)).comp Real.tendsto_tanh_atBot)
    ((hP.tendsto 1).comp Real.tendsto_tanh_atTop)]
  dsimp only [P]
  norm_num

private lemma integral_sech_pow_six : (∫ z : ℝ, sech z ^ 6) = 16 / 15 := by
  let P : ℝ → ℝ := fun u ↦ u - (2 / 3 : ℝ) * u ^ 3 + (1 / 5 : ℝ) * u ^ 5
  have hP : Continuous P := by fun_prop
  have hderiv : ∀ z : ℝ, HasDerivAt (fun y ↦ P (Real.tanh y)) (sech z ^ 6) z := fun z ↦ by
    have ht := Real.hasDerivAt_tanh z
    refine ((ht.fun_sub ((ht.fun_pow 3).const_mul (2 / 3 : ℝ))).fun_add
      ((ht.fun_pow 5).const_mul (1 / 5 : ℝ))).congr_deriv ?_
    have hpy := sech_sq_add_tanh_sq z
    rw [sech_apply] at hpy ⊢
    linear_combination
      -((Real.cosh z)⁻¹ ^ 4 + (Real.cosh z)⁻¹ ^ 2 * (1 - Real.tanh z ^ 2)) * hpy
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (integrable_sech_pow (by norm_num))
    ((hP.tendsto (-1)).comp Real.tendsto_tanh_atBot)
    ((hP.tendsto 1).comp Real.tendsto_tanh_atTop)]
  dsimp only [P]
  norm_num

private lemma integrable_and_integral_affine_sech {g : ℝ → ℝ} (hg : Integrable g)
    {k : ℝ} (hk : 0 < k) (c : ℝ) :
    Integrable (fun x ↦ g (k * (x - c))) ∧
      (∫ x : ℝ, g (k * (x - c))) = k⁻¹ * ∫ z : ℝ, g z := by
  refine ⟨(hg.comp_mul_left' hk.ne').comp_sub_right c, ?_⟩
  calc
    (∫ x : ℝ, g (k * (x - c))) = ∫ y : ℝ, g (k * y) :=
      MeasureTheory.integral_sub_right_eq_self (fun y ↦ g (k * y)) c
    _ = k⁻¹ * ∫ z : ℝ, g z := by
      rw [MeasureTheory.Measure.integral_comp_mul_left g k,
        abs_of_pos (inv_pos.mpr hk), smul_eq_mul]

/-- Closed-form analytical invariants for the EW solitary wave (`LRRmain.tex:901`):
for $u(x) = 3 c\,\mathrm{sech}^2(k(x - x_0))$ with $k > 0$,
$\mathfrak{I}_1 = \frac{6c}{k}$, $\mathfrak{I}_2 = \frac{12c^2}{k} + \frac{48 k c^2 \delta}{5}$,
and $\mathfrak{I}_3 = \frac{144 c^3}{5 k}$. -/
theorem ew_solitaryWave_invariants {c k : ℝ} (hk : 0 < k) (δ x₀ : ℝ) :
    let u : ℝ → ℝ := fun x ↦ 3 * c * sech (k * (x - x₀)) ^ 2
    (∫ x : ℝ, u x) = 6 * c / k ∧
    (∫ x : ℝ, u x ^ 2 + δ * deriv u x ^ 2) = 12 * c ^ 2 / k + 48 * k * c ^ 2 * δ / 5 ∧
    (∫ x : ℝ, u x ^ 3) = 144 * c ^ 3 / (5 * k) := by
  intro u
  have hk0 : k ≠ 0 := hk.ne'
  obtain ⟨hint2, hval2⟩ := integrable_and_integral_affine_sech (integrable_sech_pow le_rfl) hk x₀
  obtain ⟨hint4, hval4⟩ :=
    integrable_and_integral_affine_sech (integrable_sech_pow (n := 4) (by norm_num)) hk x₀
  obtain ⟨hint6, hval6⟩ :=
    integrable_and_integral_affine_sech (integrable_sech_pow (n := 6) (by norm_num)) hk x₀
  have hI1 : (∫ x : ℝ, u x) = 6 * c / k := by
    dsimp only [u]
    rw [MeasureTheory.integral_const_mul, hval2, integral_sech_sq]
    field_simp [hk0]
    ring
  have hdu : ∀ x : ℝ, deriv u x =
      -6 * c * k * Real.tanh (k * (x - x₀)) * sech (k * (x - x₀)) ^ 2 := fun x ↦ by
    have hθ : HasDerivAt (fun y : ℝ ↦ k * (y - x₀)) k x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).const_mul k
    have hd : HasDerivAt u
        (3 * c * (-2 * Real.tanh (k * (x - x₀)) * sech (k * (x - x₀)) ^ 2 * k)) x := by
      simpa only [u, Function.comp_def] using
        ((hasDerivAt_sech_sq (k * (x - x₀))).comp x hθ).const_mul (3 * c)
    rw [hd.deriv]
    ring
  have hI2 : (∫ x : ℝ, u x ^ 2 + δ * deriv u x ^ 2) =
      12 * c ^ 2 / k + 48 * k * c ^ 2 * δ / 5 := by
    have hrew : ∀ x : ℝ, u x ^ 2 + δ * deriv u x ^ 2 =
        (9 * c ^ 2 + 36 * c ^ 2 * k ^ 2 * δ) * sech (k * (x - x₀)) ^ 4 -
          (36 * c ^ 2 * k ^ 2 * δ) * sech (k * (x - x₀)) ^ 6 := fun x ↦ by
      rw [hdu x]
      dsimp only [u]
      have hpy := sech_sq_add_tanh_sq (k * (x - x₀))
      linear_combination 36 * δ * c ^ 2 * k ^ 2 * sech (k * (x - x₀)) ^ 4 * hpy
    simp_rw [hrew]
    rw [MeasureTheory.integral_sub (hint4.const_mul _) (hint6.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hval4, hval6, integral_sech_pow_four, integral_sech_pow_six]
    field_simp [hk0]
    ring
  have hI3 : (∫ x : ℝ, u x ^ 3) = 144 * c ^ 3 / (5 * k) := by
    have hrew : ∀ x : ℝ, u x ^ 3 = 27 * c ^ 3 * sech (k * (x - x₀)) ^ 6 := fun x ↦ by
      dsimp only [u]
      ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, hval6, integral_sech_pow_six]
    field_simp [hk0]
    ring
  exact ⟨hI1, hI2, hI3⟩

/-- Numerical instantiation of the EW solitary-wave invariants (`LRRmain.tex:903`): for $c = 0.03$,
$\delta = 1$, $k = 1/2$, the exact values are $\mathfrak{I}_1 = 0.36$,
$\mathfrak{I}_2 = 0.02592$, and $\mathfrak{I}_3 = 1.5552 \times 10^{-3}$. -/
theorem ew_solitaryWave_invariants_numerical (x₀ : ℝ) :
    let u : ℝ → ℝ := fun x ↦ 3 * (0.03 : ℝ) * sech ((1 / 2 : ℝ) * (x - x₀)) ^ 2
    (∫ x : ℝ, u x) = 0.36 ∧
    (∫ x : ℝ, u x ^ 2 + (1 : ℝ) * deriv u x ^ 2) = 0.02592 ∧
    (∫ x : ℝ, u x ^ 3) = 0.0015552 := by
  intro u
  have h := ew_solitaryWave_invariants (c := (0.03 : ℝ)) (k := (1 / 2 : ℝ)) (by norm_num) 1 x₀
  rcases h with ⟨h1, h2, h3⟩
  dsimp only [u]
  rw [h1, h2, h3]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact invariant growth rates for the undular bore test case (`LRRmain.tex:1126-1131`,
): if $u(x, t) \to u_0$ as $x \to -\infty$ and $u(x, t) \to 0$ as
$x \to +\infty$, while $u_t(x, t) \to 0$ and $u_{xt}(x, t) \to 0$ as $x \to \pm\infty$, then
the flux differences $M_j = \chi_j(-\infty) - \chi_j(+\infty)$ satisfy
$M_1 = \frac{1}{2} u_0^2$, $M_2 = \frac{2}{3} u_0^3$, and $M_3 = \frac{3}{4} u_0^4$. -/
theorem undularBore_invariant_rates (δ u₀ : ℝ) (u u_t u_xt : ℝ → ℝ)
    (hu_bot : Filter.Tendsto u Filter.atBot (nhds u₀))
    (hu_top : Filter.Tendsto u Filter.atTop (nhds 0))
    (hut_bot : Filter.Tendsto u_t Filter.atBot (nhds 0))
    (hut_top : Filter.Tendsto u_t Filter.atTop (nhds 0))
    (huxt_bot : Filter.Tendsto u_xt Filter.atBot (nhds 0))
    (huxt_top : Filter.Tendsto u_xt Filter.atTop (nhds 0)) :
    let χ₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * u x ^ 2 - δ * u_xt x
    let χ₂ : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * u x ^ 3 - 2 * δ * u x * u_xt x
    let χ₃ : ℝ → ℝ := fun x ↦
      (3 / 4 : ℝ) * u x ^ 4 - 3 * δ * u x ^ 2 * u_xt x +
        3 * δ ^ 2 * u_xt x ^ 2 - 3 * δ * u_t x ^ 2
    Filter.Tendsto (fun x ↦ χ₁ (-x) - χ₁ x) Filter.atTop (nhds ((1 / 2 : ℝ) * u₀ ^ 2)) ∧
    Filter.Tendsto (fun x ↦ χ₂ (-x) - χ₂ x) Filter.atTop (nhds ((2 / 3 : ℝ) * u₀ ^ 3)) ∧
    Filter.Tendsto (fun x ↦ χ₃ (-x) - χ₃ x) Filter.atTop (nhds ((3 / 4 : ℝ) * u₀ ^ 4)) := by
  intro χ₁ χ₂ χ₃
  have hneg : Filter.Tendsto (fun x : ℝ ↦ -x) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot
  have hu_m : Filter.Tendsto (fun x ↦ u (-x)) Filter.atTop (nhds u₀) := hu_bot.comp hneg
  have hut_m : Filter.Tendsto (fun x ↦ u_t (-x)) Filter.atTop (nhds 0) := hut_bot.comp hneg
  have huxt_m : Filter.Tendsto (fun x ↦ u_xt (-x)) Filter.atTop (nhds 0) := huxt_bot.comp hneg
  have h1m : Filter.Tendsto (fun x ↦ χ₁ (-x)) Filter.atTop (nhds ((1 / 2 : ℝ) * u₀ ^ 2)) := by
    simpa [χ₁] using ((hu_m.pow 2).const_mul (1 / 2 : ℝ)).sub (huxt_m.const_mul δ)
  have h1p : Filter.Tendsto χ₁ Filter.atTop (nhds 0) := by
    simpa [χ₁] using ((hu_top.pow 2).const_mul (1 / 2 : ℝ)).sub (huxt_top.const_mul δ)
  have h2m : Filter.Tendsto (fun x ↦ χ₂ (-x)) Filter.atTop (nhds ((2 / 3 : ℝ) * u₀ ^ 3)) := by
    simpa [χ₂] using ((hu_m.pow 3).const_mul (2 / 3 : ℝ)).sub
      ((hu_m.const_mul (2 * δ)).mul huxt_m)
  have h2p : Filter.Tendsto χ₂ Filter.atTop (nhds 0) := by
    simpa [χ₂] using ((hu_top.pow 3).const_mul (2 / 3 : ℝ)).sub
      ((hu_top.const_mul (2 * δ)).mul huxt_top)
  have h3m : Filter.Tendsto (fun x ↦ χ₃ (-x)) Filter.atTop (nhds ((3 / 4 : ℝ) * u₀ ^ 4)) := by
    simpa [χ₃] using
      ((((hu_m.pow 4).const_mul (3 / 4 : ℝ)).sub
        (((hu_m.pow 2).const_mul (3 * δ)).mul huxt_m)).add
        ((huxt_m.pow 2).const_mul (3 * δ ^ 2))).sub
        ((hut_m.pow 2).const_mul (3 * δ))
  have h3p : Filter.Tendsto χ₃ Filter.atTop (nhds 0) := by
    simpa [χ₃] using
      ((((hu_top.pow 4).const_mul (3 / 4 : ℝ)).sub
        (((hu_top.pow 2).const_mul (3 * δ)).mul huxt_top)).add
        ((huxt_top.pow 2).const_mul (3 * δ ^ 2))).sub
        ((hut_top.pow 2).const_mul (3 * δ))
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1m.sub h1p
  · simpa using h2m.sub h2p
  · simpa using h3m.sub h3p

/-- Numerical specialization of the undular bore invariant rates at $u_0 = 0.1$
(`LRRmain.tex:1127-1129`): $M_1 = 5 \times 10^{-3}$, $M_2 = \frac{1}{1500}$, and
$M_3 = 7.5 \times 10^{-5}$. -/
theorem undularBore_invariant_rates_numerical :
    (1 / 2 : ℝ) * (0.1 : ℝ) ^ 2 = 5e-3 ∧
    (2 / 3 : ℝ) * (0.1 : ℝ) ^ 3 = 1 / 1500 ∧
    (3 / 4 : ℝ) * (0.1 : ℝ) ^ 4 = 7.5e-5 := by
  norm_num

/-! ### Inhomogeneous BBMB Exact Solitary-Wave Solution -/

/-- Exact analytical solution for the inhomogeneous BBMB equation (`LRRmain.tex:1170-1182`,
): $u(x, t) = \mathrm{sech}(x - t)$ satisfies
$u_t + (1 + u) u_x - u_{xx} - u_{xxt} = g(x, t)$ with
$g(x, t) = (1 - 6\tanh^3(x - t) - 2\tanh^2(x - t) - (\mathrm{sech}(x - t) - 5)\tanh(x - t))\,
\mathrm{sech}(x - t)$. -/
theorem bbmb_sech_solves (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ sech (x - t)
    let g : ℝ → ℝ → ℝ := fun x t ↦
      (1 - 6 * Real.tanh (x - t) ^ 3 - 2 * Real.tanh (x - t) ^ 2 -
        (sech (x - t) - 5) * Real.tanh (x - t)) * sech (x - t)
    let u_t : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u x s) t
    let u_x : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u y t) x
    let u_xx : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u_x y t) x
    let u_xxt : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u_xx x s) t
    bbmbResidual 1 1 g u u_t u_x u_xx u_xxt x t = 0 ∧ u x 0 = sech x := by
  intro u g u_t u_x u_xx u_xxt
  have hθ_t (y s : ℝ) : HasDerivAt (fun r ↦ y - r) (-1) s :=
    (hasDerivAt_id s).const_sub y
  have hθ_x (y s : ℝ) : HasDerivAt (fun z ↦ z - s) 1 y :=
    (hasDerivAt_id y).sub_const s
  have hut : u_t x t = Real.tanh (x - t) * sech (x - t) := by
    dsimp only [u_t, u]
    have hd : HasDerivAt (fun s ↦ sech (x - s)) (-Real.tanh (x - t) * sech (x - t) * -1) t := by
      simpa only [Function.comp_def] using (hasDerivAt_sech (x - t)).comp t (hθ_t x t)
    rw [hd.deriv]
    ring
  have hux : ∀ y s, u_x y s = -Real.tanh (y - s) * sech (y - s) := fun y s ↦ by
    dsimp only [u_x, u]
    have hd : HasDerivAt (fun z ↦ sech (z - s))
        (-Real.tanh (y - s) * sech (y - s) * 1) y := by
      simpa only [Function.comp_def] using (hasDerivAt_sech (y - s)).comp y (hθ_x y s)
    rw [hd.deriv]
    ring
  have huxx : ∀ y s, u_xx y s =
      (Real.tanh (y - s) ^ 2 - sech (y - s) ^ 2) * sech (y - s) := fun y s ↦ by
    have hfun : (fun z ↦ u_x z s) = fun z ↦ deriv sech (z - s) := by
      ext z
      rw [hux z s, deriv_sech]
    dsimp only [u_xx]
    rw [hfun]
    have hd : HasDerivAt (fun z ↦ deriv sech (z - s))
        ((Real.tanh (y - s) ^ 2 - sech (y - s) ^ 2) * sech (y - s) * 1) y := by
      simpa only [Function.comp_def] using (hasDerivAt_deriv_sech (y - s)).comp y (hθ_x y s)
    rw [hd.deriv]
    ring
  have huxxt : u_xxt x t =
      (6 * Real.tanh (x - t) ^ 3 - 5 * Real.tanh (x - t)) * sech (x - t) := by
    have hfun : (fun s ↦ u_xx x s) = fun s ↦
        (2 * Real.tanh (x - s) ^ 2 - 1) * sech (x - s) := by
      ext s
      rw [huxx x s]
      have hpy := sech_sq_add_tanh_sq (x - s)
      linear_combination -sech (x - s) * hpy
    dsimp only [u_xxt]
    rw [hfun]
    have hT : HasDerivAt (fun s ↦ 2 * Real.tanh (x - s) ^ 2 - 1)
        (-4 * Real.tanh (x - t) * sech (x - t) ^ 2) t := by
      have ht : HasDerivAt (fun s ↦ Real.tanh (x - s)) (-sech (x - t) ^ 2) t := by
        have h1 : HasDerivAt (fun s ↦ Real.tanh (x - s)) (1 / Real.cosh (x - t) ^ 2 * -1) t := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_tanh (x - t)).comp t (hθ_t x t)
        refine h1.congr_deriv ?_
        rw [sech_apply, one_div, inv_pow]
        ring
      exact (((ht.fun_pow 2).const_mul 2).sub_const 1).congr_deriv (by ring)
    have hS : HasDerivAt (fun s ↦ sech (x - s)) (Real.tanh (x - t) * sech (x - t)) t := by
      simpa only [Function.comp_def, mul_neg_one, neg_neg, neg_mul] using
        (hasDerivAt_sech (x - t)).comp t (hθ_t x t)
    rw [(hT.fun_mul hS).deriv]
    have hpy := sech_sq_add_tanh_sq (x - t)
    linear_combination -4 * Real.tanh (x - t) * sech (x - t) * hpy
  rw [bbmbResidual_def, hut, hux x t, huxx x t, huxxt]
  dsimp only [u, g]
  have hpy := sech_sq_add_tanh_sq (x - t)
  refine ⟨?_, by simp⟩
  linear_combination sech (x - t) * hpy

/-! ### Compiling Counterexamples for Source Discrepancies -/

/-- Counterexample witnessing the printed typo in `LRRmain.tex:395`: at $M = 2$ ($N = 6$), entry
$(M - 1, M - 2)$ of $\mathbf{B}_1$ is printed as $-1/36$ in `compact6BoundaryB1Printed` whereas
the consistent one-sided stencil at $x_{N-2}$ (`LRRmain.tex:366`) gives $-1$ in
`compact6BoundaryB1`. -/
theorem erratum_boundaryB1_last_row_discrepancy :
    compact6BoundaryB1Printed 2 ⟨1, by decide⟩ ⟨0, by decide⟩ = -(1 / 36 : ℝ) ∧
    compact6BoundaryB1 2 ⟨1, by decide⟩ ⟨0, by decide⟩ = -1 ∧
    compact6BoundaryB1Printed 2 ⟨1, by decide⟩ ⟨0, by decide⟩ ≠
      compact6BoundaryB1 2 ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  simp only [compact6BoundaryB1Printed_apply, compact6BoundaryB1_apply, compact6B1_apply]
  norm_num

/-- Counterexample witnessing the truncation-order overstatement in `LRRmain.tex:362`: for
$u(x) = x^6$ at $x = 0$ and any $h > 0$, the six-point one-sided stencil
`compact6FirstLeftBoundary u 0 h` has error $12 h^5 \ne 0$, showing $\Theta(h^5)$ accuracy
rather than $\mathcal{O}(h^6)$. -/
theorem erratum_oneSidedFirst_order_discrepancy {h : ℝ} (hh : h ≠ 0) :
    let u : ℝ → ℝ := fun x ↦ x ^ 6
    compact6FirstLeftBoundary u 0 h - deriv u 0 = 12 * h ^ 5 ∧
    compact6FirstLeftBoundary u 0 h - deriv u 0 ≠ 0 := by
  intro u
  have hderiv : deriv u 0 = 0 := by
    simp [u, (hasDerivAt_pow 6 (0 : ℝ)).deriv]
  have hdiff : compact6FirstLeftBoundary u 0 h - deriv u 0 = 12 * h ^ 5 := by
    rw [compact6FirstLeftBoundary_def, hderiv]
    dsimp only [u]
    field_simp [hh]
    ring
  exact ⟨hdiff, by rw [hdiff]; exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hh)⟩

/-- Counterexample witnessing the missing factor of $1/h$ in `LRRmain.tex:410`: for $u(x) = x^2$
at $M = 3$ ($N = 7$) and $h = 1/2$, the printed $1/h$ prefactor gives
$\frac{1}{h}(\mathbf{B}_2 \mathbf{u} + \mathbf{C}_2)_0 = 1 \ne 2 = u''(1/2)$, whereas the
consistent $1/h^2$ scaling yields $2$. -/
theorem erratum_boundaryA2_scaling_discrepancy :
    let u : ℝ → ℝ := fun x ↦ x ^ 2
    let h : ℝ := 1 / 2
    let uv : Fin 3 → ℝ := ![u (1 / 2), u 1, u (3 / 2)]
    let c2 : Fin 3 → ℝ := compact6BoundaryC2 3 (u (-(1 / 2))) (u 0) (u 2) (u (5 / 2))
    (1 / h) * (compact6BoundaryB2 3 *ᵥ uv + c2) ⟨0, by decide⟩ = 1 ∧
    (1 / h ^ 2) * (compact6BoundaryB2 3 *ᵥ uv + c2) ⟨0, by decide⟩ = 2 ∧
    iteratedDeriv 2 u (1 / 2) = 2 ∧
    (1 / h) * (compact6BoundaryB2 3 *ᵥ uv + c2) ⟨0, by decide⟩ ≠ iteratedDeriv 2 u (1/2) := by
  intro u h uv c2
  have hu'' : iteratedDeriv 2 u (1 / 2) = 2 := by
    have h1 : deriv u = fun x ↦ 2 * x := by
      ext x
      simp [u]
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 2
    exact hd.deriv
  have hmul : (compact6BoundaryB2 3 *ᵥ uv + c2) ⟨0, by decide⟩ = 1 / 2 := by
    have hmv : (compact6BoundaryB2 3 *ᵥ uv) ⟨0, by decide⟩ =
        compact6BoundaryB2 3 0 0 * uv 0 + compact6BoundaryB2 3 0 1 * uv 1 +
          compact6BoundaryB2 3 0 2 * uv 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hc2 : c2 ⟨0, by decide⟩ = -(1 / 12 : ℝ) * u (-(1 / 2)) + (4 / 3 : ℝ) * u 0 := by
      simp [c2]
    rw [Pi.add_apply, hmv, hc2]
    simp [compact6BoundaryB2_apply, uv, u]
    norm_num
  have h1 : (1 / h) * (compact6BoundaryB2 3 *ᵥ uv + c2) ⟨0, by decide⟩ = 1 := by
    rw [hmul]; dsimp only [h]; norm_num
  have h2 : (1 / h ^ 2) * (compact6BoundaryB2 3 *ᵥ uv + c2) ⟨0, by decide⟩ = 2 := by
    rw [hmul]; dsimp only [h]; norm_num
  refine ⟨h1, h2, hu'', ?_⟩
  rw [h1, hu'']
  norm_num

end Papers.arxiv_2411_18445
