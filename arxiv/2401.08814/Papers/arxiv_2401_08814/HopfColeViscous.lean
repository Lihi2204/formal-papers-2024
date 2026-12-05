module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Viscous Hopf–Cole Formulas, Heat Kernel Convolution, and Viscous Burgers / Burgers–HJ Solutions

This module formalizes Section 5.4 (`\subsection{Inviscid Burgers-HJ with Viscous base states}`)
of Kouskiya and Acharya, *Inviscid Burgers as a degenerate elliptic problem*
(`arXiv:2401.08814v1`), under standard Lean axioms.

## Main declarations

* `viscousHeatTheta`, `viscousHeatTheta_eq_heatKernel_convolution`, `viscousHeatTheta_pos`:
  the Gaussian-smoothed heat potential $\theta(x, t) = (K_{\nu t} \star e^{-Y_0/(2\nu)})(x)$,
  its identification with `TauCeti.heatKernel` convolution on $\mathbb{R}$, and its strict
  positivity for $\nu > 0, t > 0$ under measurable linear-lower-bounded initial data $Y_0$.
* `hopfColePotential`, `hopfColeVelocity`, `hopfColeVelocityPrinted`:
  the viscous Hopf–Cole potential $Y(x, t) = -2\nu \log \theta(x, t)$ and velocity $u(x, t)$,
  together with the printed velocity formula carrying $Y_0(x)$ instead of $Y_0(y)$.
* `viscousInitialPotential`, `hasDerivAt_viscousInitialPotential`:
  antiderivative initialization $Y_0(x) = \int_0^x u_0(y)\,dy$ with $Y_0(0) = 0$ and
  $\partial_x Y_0 = u_0$.
* `hopfColeVelocityPrinted_integrable_and_denom_pos`, `hopfColeVelocityPrinted_eq_zero`,
  `hopfColeVelocity_step_ne_zero`, `hopfColeVelocity_refutes_printed_witness`:
  integrability and strict denominator positivity of the printed velocity formula on
  $\nu > 0, t > 0$, its vanishing on that physical domain due to odd symmetry in $(x - y)$,
  contrasted with an explicit step-potential witness where `hopfColeVelocity` is nonzero.
* `viscousHeatTheta_heat_eq`, `hopfColeVelocity_eq_coleHopfTransform`,
  `partialX_hopfColePotential_eq_hopfColeVelocity`,
  `isClassicalViscousBurgersOn_hopfColeVelocity`,
  `isClassicalViscousBurgersHJOn_hopfColePotential`:
  differentiation under the integral sign showing that $\theta$ solves the 1D heat equation
  $\partial_t \theta = \nu \partial_{xx} \theta$, $u = -2\nu \partial_x \theta / \theta =
  \partial_x Y$ solves the classical viscous Burgers equation on $\mathbb{R} \times (0, \infty)$,
  and $Y$ solves the classical viscous Burgers–Hamilton–Jacobi equation
  $\partial_t Y + \frac{1}{2}(\partial_x Y)^2 = \nu \partial_{xx} Y$ on
  $\mathbb{R} \times (0, \infty)$.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2401.08814v1`, lines 1252–1298).
- `\eqref{eq:vis_Y}`: `viscousHeatTheta`, `viscousHeatTheta_eq_heatKernel_convolution`,
  `hopfColePotential`.
- `\eqref{eq:vis_u}`: `hopfColeVelocity`, `hopfColeVelocityPrinted`,
  `hopfColeVelocityPrinted_integrable_and_denom_pos`, `hopfColeVelocityPrinted_eq_zero`,
  `hopfColeVelocity_refutes_printed_witness`.
- Line 1267 ($Y_0(x) = \int_0^x u_0(y)\,dy$): `viscousInitialPotential`,
  `viscousInitialPotential_zero`, `hasDerivAt_viscousInitialPotential`.
- `\eqref{eq:viscous_Burgers}` and `\eqref{eq:HJ_original}`:
  `isClassicalViscousBurgersOn_hopfColeVelocity`,
  `isClassicalViscousBurgersHJOn_hopfColePotential`.

## Formalization notes

* **Erratum 2** (`\eqref{eq:vis_u}`, `main.tex` line 1261): the
  printed viscous Hopf–Cole velocity formula evaluates the initial potential at the target point
  $x$ (`Y_0(x)`) rather than the integration variable $y$ (`Y_0(y)`) in both numerator and
  denominator. On the physical domain $\nu > 0, t > 0$ (`hν : 0 < ν`, `ht : 0 < t`), both the
  numerator and denominator integrands are Lebesgue-integrable and the denominator integral equals
  $\exp(-Y_0(x)/(2\nu)) \sqrt{4\pi\nu t} > 0$
  (`hopfColeVelocityPrinted_integrable_and_denom_pos`). Because $e^{-Y_0(x)/(2\nu)}$ factors out
  of both convergent integrals and $z \mapsto \frac{z}{t} e^{-z^2/(4\nu t)}$ is odd on
  $\mathbb{R}$, the printed expression `hopfColeVelocityPrinted` vanishes identically for all
  $\nu > 0, t > 0, Y_0, x$ (`hopfColeVelocityPrinted_eq_zero`), whereas the corrected formula
  `hopfColeVelocity` with $Y_0(y)$ is non-trivial (`hopfColeVelocity_refutes_printed_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology Convolution Interval

/-! ### Viscous heat potential, Hopf–Cole potential, and velocity formulas -/

section Definitions

/-- The Gaussian-smoothed heat potential
$\theta(x, t) = \frac{1}{2\sqrt{\pi \nu t}} \int_{-\infty}^{\infty}
\exp\!\left(-\frac{Y_0(y)}{2\nu} - \frac{(x - y)^2}{4\nu t}\right) dy$
underlying the viscous Hopf–Cole transformation for viscosity $\nu > 0$ and time $t > 0$. -/
def viscousHeatTheta (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * ν * t))) *
    ∫ y, Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))

/-- Definitional expansion of `viscousHeatTheta`. -/
theorem viscousHeatTheta_def (ν : ℝ) (Y0 : ℝ → ℝ) :
    viscousHeatTheta ν Y0 = fun x t ↦
      (1 / (2 * Real.sqrt (Real.pi * ν * t))) *
        ∫ y, Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)) := (rfl)

/-- Pointwise evaluation of `viscousHeatTheta`. -/
@[grind =]
theorem viscousHeatTheta_apply (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) :
    viscousHeatTheta ν Y0 x t =
      (1 / (2 * Real.sqrt (Real.pi * ν * t))) *
        ∫ y, Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)) := (rfl)

/-- **Heat-kernel convolution identity**: for $\nu > 0$ and $t > 0$, `viscousHeatTheta ν Y0 x t`
equals the spatial convolution
`(TauCeti.heatKernel (ν * t) ⋆ fun y ↦ Real.exp (-Y0 y / (2 * ν))) x`
with the one-dimensional `TauCeti.heatKernel` at diffusion time $\nu t$. -/
theorem viscousHeatTheta_eq_heatKernel_convolution {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (Y0 : ℝ → ℝ) (x : ℝ) :
    viscousHeatTheta ν Y0 x t =
      (TauCeti.heatKernel (ν * t) ⋆ fun y ↦ Real.exp (-Y0 y / (2 * ν))) x := by
  rw [viscousHeatTheta_apply, convolution_lsmul_swap, ← integral_const_mul]
  congr 1
  funext y
  rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    smul_eq_mul, neg_div, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (4 * Real.pi * (ν * t)) = 2 * Real.sqrt (Real.pi * ν * t) := by
    rw [show 4 * Real.pi * (ν * t) = 2 ^ 2 * (Real.pi * ν * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt, mul_assoc _ (Real.exp _), ← Real.exp_add]
  have hexp : -(x - y) ^ 2 / (4 * (ν * t)) + -(Y0 y / (2 * ν)) =
      -(Y0 y / (2 * ν)) - (x - y) ^ 2 / (4 * ν * t) := by ring
  rw [hexp]
  ring

/-- For zero initial potential $Y_0 \equiv 0$, $\nu > 0$, and $t > 0$, `viscousHeatTheta` equals
$1$ everywhere on $\mathbb{R}$. -/
theorem viscousHeatTheta_zero {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    viscousHeatTheta ν (fun _ ↦ 0) x t = 1 := by
  rw [viscousHeatTheta_eq_heatKernel_convolution hν ht]
  have h1 : (fun y : ℝ ↦ Real.exp (-0 / (2 * ν))) = fun _ ↦ 1 := funext fun _ ↦ by simp
  rw [h1, convolution_lsmul_swap]
  simp only [smul_eq_mul, mul_one]
  rw [integral_sub_left_eq_self (TauCeti.heatKernel (ν * t)) volume x]
  exact TauCeti.integral_heatKernel (mul_pos hν ht)

/-- The viscous Hopf–Cole potential
$Y(x, t) = -2\nu \log\!\left[\frac{1}{2\sqrt{\pi\nu t}} \int_{-\infty}^{\infty}
\exp\!\left(-\frac{Y_0(y)}{2\nu} - \frac{(x - y)^2}{4\nu t}\right) dy\right]$
for viscosity $\nu > 0$ and time $t > 0$. -/
def hopfColePotential (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * ν * Real.log (viscousHeatTheta ν Y0 x t)

/-- Definitional expansion of `hopfColePotential`. -/
theorem hopfColePotential_def (ν : ℝ) (Y0 : ℝ → ℝ) :
    hopfColePotential ν Y0 = fun x t ↦ -2 * ν * Real.log (viscousHeatTheta ν Y0 x t) := (rfl)

/-- Pointwise evaluation of `hopfColePotential`. -/
@[grind =]
theorem hopfColePotential_apply (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) :
    hopfColePotential ν Y0 x t = -2 * ν * Real.log (viscousHeatTheta ν Y0 x t) := (rfl)

/-- For zero initial potential $Y_0 \equiv 0$, $\nu > 0$, and $t > 0$, `hopfColePotential`
vanishes identically. -/
theorem hopfColePotential_zero {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    hopfColePotential ν (fun _ ↦ 0) x t = 0 := by
  rw [hopfColePotential_apply, viscousHeatTheta_zero hν ht x, Real.log_one, mul_zero]

/-- The corrected viscous Hopf–Cole velocity formula
$u(x, t) = \frac{\int_{-\infty}^{\infty} \frac{x - y}{t}
\exp\!\left(-\frac{(x - y)^2}{4\nu t} - \frac{Y_0(y)}{2\nu}\right) dy}
{\int_{-\infty}^{\infty} \exp\!\left(-\frac{(x - y)^2}{4\nu t} - \frac{Y_0(y)}{2\nu}\right) dy}$
with $Y_0$ evaluated at the integration variable $y$. -/
def hopfColeVelocity (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))) /
    ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))

/-- Definitional expansion of `hopfColeVelocity`. -/
theorem hopfColeVelocity_def (ν : ℝ) (Y0 : ℝ → ℝ) :
    hopfColeVelocity ν Y0 = fun x t ↦
      (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))) /
        ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν)) := (rfl)

/-- Pointwise evaluation of `hopfColeVelocity`. -/
@[grind =]
theorem hopfColeVelocity_apply (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) :
    hopfColeVelocity ν Y0 x t =
      (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))) /
        ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν)) := (rfl)

/-- The printed viscous Hopf–Cole velocity formula in the source paper, which evaluates
$Y_0(x)$ at the fixed target point $x$ rather than the integration variable $y$ in both numerator
and denominator. -/
def hopfColeVelocityPrinted (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) /
    ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))

/-- Definitional expansion of `hopfColeVelocityPrinted`. -/
theorem hopfColeVelocityPrinted_def (ν : ℝ) (Y0 : ℝ → ℝ) :
    hopfColeVelocityPrinted ν Y0 = fun x t ↦
      (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) /
        ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν)) := (rfl)

/-- Pointwise evaluation of `hopfColeVelocityPrinted`. -/
@[grind =]
theorem hopfColeVelocityPrinted_apply (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) :
    hopfColeVelocityPrinted ν Y0 x t =
      (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) /
        ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν)) := (rfl)

end Definitions

/-! ### Initial potential from initial velocity -/

section InitialPotential

/-- Antiderivative initialization $Y_0(x) = \int_0^x u_0(y) \, dy$ normalized by $Y_0(0) = 0$
for generating viscous Burgers–HJ initial potentials from an initial velocity profile $u_0$. -/
def viscousInitialPotential (u0 : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, u0 y

/-- Definitional expansion of `viscousInitialPotential`. -/
theorem viscousInitialPotential_def (u0 : ℝ → ℝ) :
    viscousInitialPotential u0 = fun x ↦ ∫ y in (0 : ℝ)..x, u0 y := (rfl)

/-- Pointwise evaluation of `viscousInitialPotential`. -/
@[grind =]
theorem viscousInitialPotential_apply (u0 : ℝ → ℝ) (x : ℝ) :
    viscousInitialPotential u0 x = ∫ y in (0 : ℝ)..x, u0 y := (rfl)

/-- Normalization $Y_0(0) = 0$ of `viscousInitialPotential`. -/
theorem viscousInitialPotential_zero (u0 : ℝ → ℝ) :
    viscousInitialPotential u0 0 = 0 :=
  intervalIntegral.integral_same

/-- Fundamental theorem of calculus for `viscousInitialPotential`: if $u_0$ is continuous on
$\mathbb{R}$, then $Y_0(x) = \int_0^x u_0(y)\,dy$ has derivative $u_0(x)$ at every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_viscousInitialPotential {u0 : ℝ → ℝ} (hu0 : Continuous u0) (x : ℝ) :
    HasDerivAt (viscousInitialPotential u0) (u0 x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hu0.intervalIntegrable 0 x) (hu0.stronglyMeasurableAtFilter _ _) hu0.continuousAt

/-- If $u_0$ is continuous and globally bounded ($|u_0(y)| \le B$), then
`viscousInitialPotential u0` is measurable and satisfies the linear lower bound
$-(0 + B |y|) \le Y_0(y)$ required by the global viscous Hopf–Cole theorems. -/
theorem viscousInitialPotential_linear_lower_bound {u0 : ℝ → ℝ} (hu0 : Continuous u0)
    {B : ℝ} (hB : ∀ y, |u0 y| ≤ B) :
    AEStronglyMeasurable (viscousInitialPotential u0) volume ∧
      ∀ y, -(0 + B * |y|) ≤ viscousInitialPotential u0 y := by
  refine ⟨(intervalIntegral.continuous_primitive
    (fun a b ↦ hu0.intervalIntegrable a b) 0).aestronglyMeasurable, ?_⟩
  intro y
  have habs : |∫ z in (0 : ℝ)..y, u0 z| ≤ B * |y - 0| := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
      (C := B) (f := u0) fun z _ ↦ by
        rw [Real.norm_eq_abs]
        exact hB z
    rwa [Real.norm_eq_abs] at hnorm
  rw [sub_zero] at habs
  rw [viscousInitialPotential_apply, zero_add]
  linarith [neg_abs_le (∫ z in (0 : ℝ)..y, u0 z)]

end InitialPotential

/-! ### Erratum 2 refutation: vanishing of the printed velocity formula on $\nu > 0, t > 0$ -/

section Erratum2

/-- **Integrability and strict denominator positivity for the printed velocity formula**: for
$\nu > 0$, $t > 0$, any initial potential $Y_0 : \mathbb{R} \to \mathbb{R}$, and any
$x \in \mathbb{R}$, both the numerator and denominator integrands in `hopfColeVelocityPrinted`
are Bochner-integrable on $\mathbb{R}$, and the denominator integral equals
$\exp(-Y_0(x)/(2\nu)) \sqrt{4\pi\nu t} > 0$. -/
theorem hopfColeVelocityPrinted_integrable_and_denom_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (Y0 : ℝ → ℝ) (x : ℝ) :
    Integrable
        (fun y ↦ ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν)))
        volume ∧
      Integrable (fun y ↦ Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) volume ∧
      0 < ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν)) ∧
      (∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) =
        Real.exp (-Y0 x / (2 * ν)) * Real.sqrt (4 * Real.pi * ν * t) := by
  let b : ℝ := (4 * ν * t)⁻¹
  have hb : 0 < b := by positivity
  let c : ℝ := Real.exp (-Y0 x / (2 * ν))
  have hnum_eq :
      (fun y ↦ ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) =
        fun y ↦ (c / t) * ((x - y) * Real.exp (-b * (x - y) ^ 2)) := by
    funext y
    have hexp : -(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν) =
        -Y0 x / (2 * ν) + -b * (x - y) ^ 2 := by
      dsimp [b]
      ring
    rw [hexp, Real.exp_add]
    dsimp [c]
    ring
  have hden_eq :
      (fun y ↦ Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) =
        fun y ↦ c * Real.exp (-b * (x - y) ^ 2) := by
    funext y
    have hexp : -(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν) =
        -Y0 x / (2 * ν) + -b * (x - y) ^ 2 := by
      dsimp [b]
      ring
    rw [hexp, Real.exp_add]
  have hnum_int :
      Integrable
        (fun y ↦ ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν)))
        volume := by
    rw [hnum_eq]
    exact ((integrable_mul_exp_neg_mul_sq hb).comp_sub_left x).const_mul (c / t)
  have hden_int :
      Integrable (fun y ↦ Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) volume := by
    rw [hden_eq]
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_left x).const_mul c
  have hden_val :
      (∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) =
        c * Real.sqrt (4 * Real.pi * ν * t) := by
    rw [hden_eq, integral_const_mul,
      integral_sub_left_eq_self (fun z ↦ Real.exp (-b * z ^ 2)) volume x,
      integral_gaussian b]
    have hdiv : Real.pi / b = 4 * Real.pi * ν * t := by
      dsimp [b]
      field_simp [hν.ne', ht.ne']
    rw [hdiv]
  have hden_pos : 0 < ∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν)) := by
    rw [hden_val]
    dsimp [c]
    positivity
  exact ⟨hnum_int, hden_int, hden_pos, hden_val⟩

/-- **Vanishing of the printed velocity formula on the physical domain**: for all $\nu > 0$,
$t > 0$, $Y_0 : \mathbb{R} \to \mathbb{R}$, and $x \in \mathbb{R}$,
`hopfColeVelocityPrinted ν Y0 x t = 0`. By `hopfColeVelocityPrinted_integrable_and_denom_pos`,
both numerator and denominator integrals converge genuinely and the denominator is strictly
positive, while changing variables $z = x - y$ reduces the numerator to the Bochner integral of
the odd integrable function $z \mapsto \frac{z}{t} \exp(-z^2/(4\nu t) - Y_0(x)/(2\nu))$ on
$\mathbb{R}$, which vanishes. -/
theorem hopfColeVelocityPrinted_eq_zero {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (Y0 : ℝ → ℝ) (x : ℝ) :
    hopfColeVelocityPrinted ν Y0 x t = 0 := by
  obtain ⟨hnum_int, _, hden_pos, _⟩ :=
    hopfColeVelocityPrinted_integrable_and_denom_pos hν ht Y0 x
  rw [hopfColeVelocityPrinted_apply, div_eq_iff hden_pos.ne', zero_mul]
  let g : ℝ → ℝ := fun z ↦ (z / t) * Real.exp (-z ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))
  have hg_int : Integrable g volume := by
    simpa only [g, sub_sub_cancel] using hnum_int.comp_sub_left x
  have hshift :
      (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 x / (2 * ν))) =
        ∫ z, g z :=
    integral_sub_left_eq_self g volume x
  rw [hshift]
  have hodd : ∀ z : ℝ, g z + g (-z) = 0 := fun z ↦ by
    simp only [g, neg_div, neg_sq]
    ring
  have hsum : (∫ z, g z) + ∫ z, g (-z) = 0 := by
    rw [← integral_add hg_int hg_int.comp_neg]
    simp_rw [hodd]
    exact integral_zero ℝ ℝ
  rw [integral_neg_eq_self g volume] at hsum
  linarith

/-- **Positive witness for the corrected Hopf–Cole velocity**: for the Heaviside step initial
potential $Y_0(y) = \mathbf{1}_{y > 0}$ and any $\nu > 0, t > 0$, the corrected velocity at
$x = 0$ is strictly positive (`0 < hopfColeVelocity ν Y0 0 t`), hence nonzero. -/
theorem hopfColeVelocity_step_ne_zero {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    let Y0 : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 1
    0 < hopfColeVelocity ν Y0 0 t ∧ hopfColeVelocity ν Y0 0 t ≠ 0 := by
  intro Y0
  let a : ℝ := (4 * ν * t)⁻¹
  have ha : 0 < a := by positivity
  let f : ℝ → ℝ := fun y ↦ (-y / t) * Real.exp (-y ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))
  let g : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))
  have hY0_meas : Measurable Y0 :=
    measurable_const.ite measurableSet_Iic measurable_const
  have hf_meas : AEStronglyMeasurable f volume :=
    ((measurable_id.neg.div_const t).mul
      (((measurable_id.pow_const 2).neg.div_const (4 * ν * t)).sub
        (hY0_meas.div_const (2 * ν))).exp).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (((measurable_id.pow_const 2).neg.div_const (4 * ν * t)).sub
      (hY0_meas.div_const (2 * ν))).exp.aestronglyMeasurable
  have hY0_nonneg : ∀ y, 0 ≤ Y0 y := fun y ↦ by
    dsimp [Y0]
    split_ifs <;> norm_num
  have hg_le : ∀ y, g y ≤ Real.exp (-a * y ^ 2) := fun y ↦ by
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ Y0 y / (2 * ν) := div_nonneg (hY0_nonneg y) (by positivity)
    have h2 : -y ^ 2 / (4 * ν * t) = -a * y ^ 2 := by simp only [a]; ring
    linarith
  have hf_int : Integrable f volume := by
    refine ((integrable_mul_exp_neg_mul_sq ha).norm.div_const t).mono' hf_meas ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    dsimp [f, g]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos ht,
      abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |y| / t * Real.exp (-y ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))
        ≤ |y| / t * Real.exp (-a * y ^ 2) :=
          mul_le_mul_of_nonneg_left (hg_le y) (div_nonneg (abs_nonneg y) ht.le)
      _ = |y| * Real.exp (-a * y ^ 2) / t := by ring
  have hg_int : Integrable g volume := by
    refine (integrable_exp_neg_mul_sq ha).mono' hg_meas ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hg_le y
  have hden_pos : 0 < ∫ y, g y := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (Real.exp_pos _).le) hg_int]
    have hsupp : Function.support g = Set.univ := by
      ext y
      simp [g]
    rw [hsupp, Real.volume_univ]
    exact ENNReal.zero_lt_top
  let h : ℝ → ℝ := fun y ↦ f y + f (-y)
  have hh_int : Integrable h volume := hf_int.add (hf_int.comp_neg)
  have hc_pos : 0 < 1 - Real.exp (-1 / (2 * ν)) := by
    have hexp_lt : Real.exp (-1 / (2 * ν)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    linarith
  have hh_nonneg : ∀ y, 0 ≤ h y := by
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hy_le : y ≤ 0 := hy.le
      have hny_gt : ¬ (-y ≤ 0) := by linarith
      have hval : h y = (-y / t) * Real.exp (-y ^ 2 / (4 * ν * t)) *
          (1 - Real.exp (-1 / (2 * ν))) := by
        simp only [h, f, Y0, ite_eq_left_iff.mpr (fun h' ↦ (h' hy_le).elim),
          ite_eq_right_iff.mpr (fun h' ↦ (hny_gt h').elim), neg_neg, neg_sq, zero_div,
          neg_zero, sub_eq_add_neg, Real.exp_add]
        rw [Real.exp_zero, mul_one]
        ring_nf
      rw [hval]
      have hyt : 0 < -y / t := div_pos (neg_pos.mpr hy) ht
      exact mul_nonneg (mul_nonneg hyt.le (Real.exp_pos _).le) hc_pos.le
    · simp [h, f]
    · have hy_gt : ¬ (y ≤ 0) := by linarith
      have hny_le : -y ≤ 0 := by linarith
      have hval : h y = (y / t) * Real.exp (-y ^ 2 / (4 * ν * t)) *
          (1 - Real.exp (-1 / (2 * ν))) := by
        simp only [h, f, Y0, ite_eq_right_iff.mpr (fun h' ↦ (hy_gt h').elim),
          ite_eq_left_iff.mpr (fun h' ↦ (h' hny_le).elim), neg_neg, neg_sq, zero_div,
          neg_zero, sub_eq_add_neg, Real.exp_add]
        rw [Real.exp_zero, mul_one]
        ring_nf
      rw [hval]
      have hyt : 0 < y / t := div_pos hy ht
      exact mul_nonneg (mul_nonneg hyt.le (Real.exp_pos _).le) hc_pos.le
  have hh_pos_Ioi : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < h y := by
    intro y hy
    have hy_gt : ¬ (y ≤ 0) := not_le.mpr hy
    have hny_le : -y ≤ 0 := by linarith
    have hval : h y = (y / t) * Real.exp (-y ^ 2 / (4 * ν * t)) *
        (1 - Real.exp (-1 / (2 * ν))) := by
      simp only [h, f, Y0, ite_eq_right_iff.mpr (fun h' ↦ (hy_gt h').elim),
        ite_eq_left_iff.mpr (fun h' ↦ (h' hny_le).elim), neg_neg, neg_sq, zero_div,
        neg_zero, sub_eq_add_neg, Real.exp_add]
      rw [Real.exp_zero, mul_one]
      ring_nf
    rw [hval]
    exact mul_pos (mul_pos (div_pos hy ht) (Real.exp_pos _)) hc_pos
  have hh_int_pos : 0 < ∫ y, h y := by
    rw [integral_pos_iff_support_of_nonneg hh_nonneg hh_int]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support h := fun y hy ↦
      Function.mem_support.mpr (hh_pos_Ioi y hy).ne'
    calc (0 : ENNReal) < ⊤ := ENNReal.zero_lt_top
      _ = volume (Set.Ioi (0 : ℝ)) := Real.volume_Ioi.symm
      _ ≤ volume (Function.support h) := measure_mono hsub
  have hsum_eq : (∫ y, h y) = 2 * ∫ y, f y := by
    have hadd : (∫ y, h y) = (∫ y, f y) + ∫ y, f (-y) := integral_add hf_int hf_int.comp_neg
    rw [hadd, integral_neg_eq_self f volume]
    ring
  have hf_pos : 0 < ∫ y, f y := by
    have hpos2 : 0 < 2 * ∫ y, f y := hsum_eq ▸ hh_int_pos
    by_contra! hle
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos zero_le_two hle) hpos2
  have hvel : hopfColeVelocity ν Y0 0 t = (∫ y, f y) / ∫ y, g y := by
    rw [hopfColeVelocity_apply]
    simp only [f, g, zero_sub]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [sub_eq_add_neg, add_comm, neg_sq]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [sub_eq_add_neg, add_comm, neg_sq]
  have hpos : 0 < hopfColeVelocity ν Y0 0 t := by
    rw [hvel]
    exact div_pos hf_pos hden_pos
  exact ⟨hpos, hpos.ne'⟩

/-- **Erratum 2 refutation**: for the step initial potential $Y_0(y) = \mathbf{1}_{y > 0}$ at
$\nu = 1, x = 0, t = 1$, the printed formula evaluates to `0` whereas the corrected formula
`hopfColeVelocity` is strictly positive (`≠ 0`). -/
theorem hopfColeVelocity_refutes_printed_witness :
    let Y0 : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 1
    hopfColeVelocityPrinted 1 Y0 0 1 = 0 ∧
      0 < hopfColeVelocity 1 Y0 0 1 ∧
      hopfColeVelocity 1 Y0 0 1 ≠ 0 := by
  intro Y0
  obtain ⟨hpos, hne⟩ := hopfColeVelocity_step_ne_zero zero_lt_one zero_lt_one
  exact ⟨hopfColeVelocityPrinted_eq_zero zero_lt_one zero_lt_one Y0 0, hpos, hne⟩

end Erratum2

/-! ### Gaussian domination, integrability, and positivity of `viscousHeatTheta` -/

section GaussianDomination

/-- Unnormalized Gaussian-weighted spatial moment
$J_n(x, t) = \int_{-\infty}^{\infty} (x - y)^n
\exp\!\left(-\frac{Y_0(y)}{2\nu} - \frac{(x - y)^2}{4\nu t}\right) dy$. -/
private def heatMoment (ν : ℝ) (Y0 : ℝ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  ∫ y, (x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))

/-- Pointwise polynomial-times-exponential Gaussian absorption bound: for $0 < c$, $0 \le M$,
$B \in \mathbb{R}$, and $n \in \mathbb{N}$, there exists $C > 0$ such that
$(M + |y|)^n \exp(B |y| - c y^2) \le C \exp(-(c / 2) y^2)$ for all $y \in \mathbb{R}$. -/
private lemma exists_poly_exp_le_gaussian {c M B : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      (M + |y|) ^ n * Real.exp (B * |y| - c * y ^ 2) ≤ C * Real.exp (-(c / 2) * y ^ 2) := by
  have hc4 : 0 < c / 4 := by linarith
  have hc8 : 0 < c / 8 := by linarith
  let C1 : ℝ := Real.exp (B ^ 2 / c)
  have hC1_pos : 0 < C1 := Real.exp_pos _
  have hC1 : ∀ y : ℝ, B * |y| - (c / 4) * y ^ 2 ≤ B ^ 2 / c := by
    intro y
    have hsq : 0 ≤ (Real.sqrt (c / 4) * |y| - B / (2 * Real.sqrt (c / 4))) ^ 2 := sq_nonneg _
    have hsc : Real.sqrt (c / 4) ^ 2 = c / 4 := Real.sq_sqrt hc4.le
    have hne : Real.sqrt (c / 4) ≠ 0 := (Real.sqrt_pos.mpr hc4).ne'
    have hid : (Real.sqrt (c / 4) * |y| - B / (2 * Real.sqrt (c / 4))) ^ 2 =
        (c / 4) * y ^ 2 - B * |y| + B ^ 2 / c := by
      calc (Real.sqrt (c / 4) * |y| - B / (2 * Real.sqrt (c / 4))) ^ 2
          = Real.sqrt (c / 4) ^ 2 * |y| ^ 2 - B * |y| + B ^ 2 / (4 * Real.sqrt (c / 4) ^ 2) := by
              field_simp [hne]; ring
        _ = (c / 4) * y ^ 2 - B * |y| + B ^ 2 / c := by rw [hsc, sq_abs]; ring
    linarith
  let K : ℝ := (8 / c) ^ n * (n.factorial : ℝ) * Real.exp ((c / 8) * (1 + 2 * M ^ 2))
  have hK_pos : 0 < K := by positivity
  have hpoly : ∀ y : ℝ, (M + |y|) ^ n * Real.exp (-(c / 4) * y ^ 2) ≤ K := by
    intro y
    have hq_nonneg : 0 ≤ 1 + 2 * M ^ 2 + 2 * y ^ 2 := by positivity
    have hr_le : M + |y| ≤ 1 + 2 * M ^ 2 + 2 * y ^ 2 := by
      have h1 : 0 ≤ (M + |y| - 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (M - |y|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs y]
    let u : ℝ := (c / 8) * (1 + 2 * M ^ 2 + 2 * y ^ 2)
    have hu_nonneg : 0 ≤ u := by positivity
    have hpow_u : u ^ n ≤ (n.factorial : ℝ) * Real.exp u := by
      have hdiv := Real.pow_div_factorial_le_exp u hu_nonneg n
      rw [div_le_iff₀ (by positivity)] at hdiv
      linarith [mul_comm (Real.exp u) (n.factorial : ℝ)]
    have hpow_q : (1 + 2 * M ^ 2 + 2 * y ^ 2) ^ n ≤
        (8 / c) ^ n * (n.factorial : ℝ) * Real.exp u := by
      have hq_eq : 1 + 2 * M ^ 2 + 2 * y ^ 2 = (8 / c) * u := by
        dsimp [u]
        field_simp [hc.ne']
      rw [hq_eq, mul_pow]
      calc (8 / c) ^ n * u ^ n
          ≤ (8 / c) ^ n * ((n.factorial : ℝ) * Real.exp u) :=
              mul_le_mul_of_nonneg_left hpow_u (by positivity)
        _ = (8 / c) ^ n * (n.factorial : ℝ) * Real.exp u := by ring
    have hexp_u : Real.exp u =
        Real.exp ((c / 8) * (1 + 2 * M ^ 2)) * Real.exp ((c / 4) * y ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [u]
      ring
    calc (M + |y|) ^ n * Real.exp (-(c / 4) * y ^ 2)
        ≤ (1 + 2 * M ^ 2 + 2 * y ^ 2) ^ n * Real.exp (-(c / 4) * y ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr_le n)
              (Real.exp_pos _).le
      _ ≤ ((8 / c) ^ n * (n.factorial : ℝ) * Real.exp u) * Real.exp (-(c / 4) * y ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_q (Real.exp_pos _).le
      _ = K * (Real.exp ((c / 4) * y ^ 2) * Real.exp (-(c / 4) * y ^ 2)) := by
            rw [hexp_u]
            dsimp [K]
            ring
      _ = K := by
            rw [← Real.exp_add]
            have hzero : (c / 4) * y ^ 2 + -(c / 4) * y ^ 2 = 0 := by ring
            rw [hzero, Real.exp_zero, mul_one]
  refine ⟨C1 * K, mul_pos hC1_pos hK_pos, fun y ↦ ?_⟩
  have hexp_split : Real.exp (B * |y| - c * y ^ 2) =
      Real.exp (B * |y| - (c / 4) * y ^ 2) *
        (Real.exp (-(c / 4) * y ^ 2) * Real.exp (-(c / 2) * y ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (M + |y|) ^ n * Real.exp (B * |y| - c * y ^ 2)
      = Real.exp (B * |y| - (c / 4) * y ^ 2) *
          ((M + |y|) ^ n * Real.exp (-(c / 4) * y ^ 2)) * Real.exp (-(c / 2) * y ^ 2) := by
          rw [hexp_split]
          ring
    _ ≤ C1 * K * Real.exp (-(c / 2) * y ^ 2) := by
          have h1 : Real.exp (B * |y| - (c / 4) * y ^ 2) ≤ C1 := Real.exp_le_exp.mpr (hC1 y)
          have h2 : (M + |y|) ^ n * Real.exp (-(c / 4) * y ^ 2) ≤ K := hpoly y
          have h12 : Real.exp (B * |y| - (c / 4) * y ^ 2) *
              ((M + |y|) ^ n * Real.exp (-(c / 4) * y ^ 2)) ≤ C1 * K :=
            mul_le_mul h1 h2 (by positivity) hC1_pos.le
          exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le

/-- Local uniform Gaussian domination for `heatMoment` integrands on compact space-time
rectangles $[x_0 - 1, x_0 + 1] \times [t_0 / 2, t_0 + 1]$ ($t_0 > 0$). -/
private lemma exists_heatMoment_uniform_bound {ν : ℝ} (hν : 0 < ν) {Y0 : ℝ → ℝ}
    {A B : ℝ} (hY0 : ∀ y, -(A + B * |y|) ≤ Y0 y) (n : ℕ) (x₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧
      ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1), ∀ t ∈ Set.Icc (t₀ / 2) (t₀ + 1), ∀ y : ℝ,
        |x - y| ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)) ≤
          C * Real.exp (-α * y ^ 2) := by
  let M : ℝ := |x₀| + 1
  have hM : 0 ≤ M := by positivity
  let c : ℝ := 1 / (8 * ν * (t₀ + 1))
  have hc : 0 < c := by positivity
  let B₀ : ℝ := max B 0 / (2 * ν)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_poly_exp_le_gaussian (B := B₀) hc hM n
  let A₀ : ℝ := max A 0 / (2 * ν)
  let C : ℝ := Real.exp (A₀ + M ^ 2 / (4 * ν * (t₀ + 1))) * C₀
  refine ⟨C, c / 2, by positivity, by linarith, ?_⟩
  intro x hx t ht y
  have ht_pos : 0 < t := by linarith [ht.1]
  have hx_abs : |x| ≤ M := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, neg_abs_le x₀, le_abs_self x₀]
  have hxy_le : |x - y| ≤ M + |y| :=
    (abs_sub x y).trans (add_le_add_left hx_abs |y|)
  have hsq_ge : (1 / 2 : ℝ) * y ^ 2 - M ^ 2 ≤ (x - y) ^ 2 := by
    have hx_sq : x ^ 2 ≤ M ^ 2 := by
      have : |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      rwa [sq_abs] at this
    have hquad : 0 ≤ (x - (1 / 2 : ℝ) * y) ^ 2 := sq_nonneg _
    nlinarith
  have hexp_bound :
      -Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t) ≤
        A₀ + M ^ 2 / (4 * ν * (t₀ + 1)) + (B₀ * |y| - c * y ^ 2) := by
    have hY_neg : -Y0 y ≤ max A 0 + max B 0 * |y| := by
      have h1 := hY0 y
      have h2 : A ≤ max A 0 := le_max_left A 0
      have h3 : B * |y| ≤ max B 0 * |y| :=
        mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg y)
      linarith
    have hY_div : -Y0 y / (2 * ν) ≤ A₀ + B₀ * |y| := by
      dsimp [A₀, B₀]
      rw [div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right hY_neg (by positivity)
    have hden1 : 4 * ν * t ≤ 4 * ν * (t₀ + 1) := by nlinarith [ht.2]
    have hnum_nonneg : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    have hdiv_ge : (x - y) ^ 2 / (4 * ν * (t₀ + 1)) ≤ (x - y) ^ 2 / (4 * ν * t) :=
      div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden1
    have hquad_div : ((1 / 2 : ℝ) * y ^ 2 - M ^ 2) / (4 * ν * (t₀ + 1)) ≤
        (x - y) ^ 2 / (4 * ν * (t₀ + 1)) :=
      div_le_div_of_nonneg_right hsq_ge (by positivity)
    have hc_eq : ((1 / 2 : ℝ) * y ^ 2) / (4 * ν * (t₀ + 1)) = c * y ^ 2 := by
      dsimp [c]
      field_simp [hν.ne', ht₀.ne']
      ring
    have hsub_eq : ((1 / 2 : ℝ) * y ^ 2 - M ^ 2) / (4 * ν * (t₀ + 1)) =
        c * y ^ 2 - M ^ 2 / (4 * ν * (t₀ + 1)) := by
      rw [sub_div, hc_eq]
    linarith
  calc |x - y| ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))
      ≤ (M + |y|) ^ n * Real.exp (A₀ + M ^ 2 / (4 * ν * (t₀ + 1)) + (B₀ * |y| - c * y ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxy_le n)
            (Real.exp_le_exp.mpr hexp_bound) (Real.exp_pos _).le (by positivity)
    _ = Real.exp (A₀ + M ^ 2 / (4 * ν * (t₀ + 1))) *
          ((M + |y|) ^ n * Real.exp (B₀ * |y| - c * y ^ 2)) := by
          rw [Real.exp_add]
          ring
    _ ≤ Real.exp (A₀ + M ^ 2 / (4 * ν * (t₀ + 1))) * (C₀ * Real.exp (-(c / 2) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hC₀ y) (Real.exp_pos _).le
    _ = C * Real.exp (-(c / 2) * y ^ 2) := by
          dsimp [C]
          ring

/-- Strong measurability of the `heatMoment` integrand for measurable $Y_0$. -/
private lemma aestronglyMeasurable_heatMomentIntegrand {ν t : ℝ} {Y0 : ℝ → ℝ}
    (hY0 : AEStronglyMeasurable Y0 volume) (n : ℕ) (x : ℝ) :
    AEStronglyMeasurable
      (fun y ↦ (x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) volume := by
  have hm1 : AEStronglyMeasurable (fun y : ℝ ↦ (x - y) ^ n) volume :=
    ((continuous_const.sub continuous_id).pow n).aestronglyMeasurable
  have hm_y0 : AEStronglyMeasurable (fun y : ℝ ↦ -Y0 y / (2 * ν)) volume :=
    (continuous_id.mul continuous_const).comp_aestronglyMeasurable hY0.neg
  have hm2 : AEStronglyMeasurable
      (fun y : ℝ ↦ Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) volume :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (hm_y0.sub
        (((continuous_const.sub continuous_id).pow 2).div_const (4 * ν * t)).aestronglyMeasurable)
  exact hm1.mul hm2

/-- Bochner integrability of the `heatMoment` integrand on $\mathbb{R}$ for $\nu > 0$, $t > 0$,
and measurable linear-lower-bounded $Y_0$. -/
private lemma integrable_heatMomentIntegrand {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (n : ℕ) (x : ℝ) :
    Integrable
      (fun y ↦ (x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) volume := by
  obtain ⟨C, α, _, hα, hbound⟩ := exists_heatMoment_uniform_bound hν hY0_lb n x ht
  refine ((integrable_exp_neg_mul_sq hα).const_mul C).mono'
    (aestronglyMeasurable_heatMomentIntegrand hY0_meas n x) ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact hbound x ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩ y

/-- Strict positivity of the zeroth moment $J_0(x, t) > 0$ for $\nu > 0$ and $t > 0$. -/
private lemma heatMoment_zero_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    0 < heatMoment ν Y0 0 x t := by
  have hint := integrable_heatMomentIntegrand hν ht hY0_meas hY0_lb 0 x
  simp only [pow_zero, one_mul] at hint
  have hrew : heatMoment ν Y0 0 x t =
      ∫ y, Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)) := by
    simp [heatMoment]
  rw [hrew, integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support
      (fun y ↦ Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) = Set.univ := by
    ext y
    simp
  rw [hsupp, Real.volume_univ]
  exact ENNReal.zero_lt_top

end GaussianDomination

/-! ### Integrability and strict positivity of `viscousHeatTheta` -/

section PositivityAndIntegrability

/-- Bochner integrability of the Gaussian-weighted initial potential integrand
$y \mapsto \exp(-Y_0(y)/(2\nu) - (x - y)^2/(4\nu t))$ on $\mathbb{R}$ for $\nu > 0$, $t > 0$,
and measurable linear-lower-bounded $Y_0$. -/
theorem integrable_viscousHeatIntegrand {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    Integrable (fun y ↦ Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) volume := by
  simpa only [pow_zero, one_mul] using
    integrable_heatMomentIntegrand hν ht hY0_meas hY0_lb 0 x

/-- **Strict positivity of `viscousHeatTheta`**: for $\nu > 0$, $t > 0$, and measurable
linear-lower-bounded $Y_0$, `0 < viscousHeatTheta ν Y0 x t` everywhere on $\mathbb{R}$. -/
theorem viscousHeatTheta_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    0 < viscousHeatTheta ν Y0 x t := by
  rw [viscousHeatTheta_apply]
  have hpref : 0 < 1 / (2 * Real.sqrt (Real.pi * ν * t)) := by positivity
  have hint_pos : 0 < ∫ y, Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)) := by
    simpa [heatMoment] using heatMoment_zero_pos hν ht hY0_meas hY0_lb x
  exact mul_pos hpref hint_pos

/-- Non-vanishing of `viscousHeatTheta` for $\nu > 0$ and $t > 0$. -/
theorem viscousHeatTheta_ne_zero {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    viscousHeatTheta ν Y0 x t ≠ 0 :=
  (viscousHeatTheta_pos hν ht hY0_meas hY0_lb x).ne'

end PositivityAndIntegrability

/-! ### Parametric differentiation of Gaussian-weighted moments -/

section MomentDerivatives

/-- Pointwise spatial derivative of the `n = 0` Gaussian-weighted integrand. -/
private lemma hasDerivAt_heatMomentIntegrand_zero_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (Y0 : ℝ → ℝ) (x y : ℝ) :
    HasDerivAt (fun z ↦ (z - y) ^ 0 * Real.exp (-Y0 y / (2 * ν) - (z - y) ^ 2 / (4 * ν * t)))
      (-(1 / (2 * ν * t)) *
        ((x - y) ^ 1 * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))) x := by
  have hsub : HasDerivAt (fun z : ℝ ↦ z - y) 1 x := (hasDerivAt_id' x).sub_const y
  have hpow2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * (x - y)) (x - y) := by
    simpa using hasDerivAt_pow 2 (x - y)
  have hsq_comp : HasDerivAt ((fun w : ℝ ↦ w ^ 2) ∘ fun z : ℝ ↦ z - y) (2 * (x - y)) x :=
    (hpow2.comp x hsub).congr_deriv (mul_one _)
  have hsq : HasDerivAt (fun z : ℝ ↦ (z - y) ^ 2) (2 * (x - y)) x := hsq_comp
  have hexp_arg : HasDerivAt (fun z : ℝ ↦ -Y0 y / (2 * ν) - (z - y) ^ 2 / (4 * ν * t))
      (-(2 * (x - y) / (4 * ν * t))) x :=
    (hsq.div_const (4 * ν * t)).const_sub (-Y0 y / (2 * ν))
  have hexp := hexp_arg.exp
  have hrew : (fun z : ℝ ↦ (z - y) ^ 0 * Real.exp (-Y0 y / (2 * ν) - (z - y) ^ 2 / (4 * ν * t))) =
      fun z ↦ Real.exp (-Y0 y / (2 * ν) - (z - y) ^ 2 / (4 * ν * t)) := by
    funext z
    simp
  rw [hrew]
  refine hexp.congr_deriv ?_
  have hne : 4 * ν * t ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Pointwise spatial derivative of the `(n + 1)`-st Gaussian-weighted integrand. -/
private lemma hasDerivAt_heatMomentIntegrand_succ_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (Y0 : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt
      (fun z ↦ (z - y) ^ (n + 1) * Real.exp (-Y0 y / (2 * ν) - (z - y) ^ 2 / (4 * ν * t)))
      (((n + 1 : ℕ) : ℝ) *
          ((x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) -
        (1 / (2 * ν * t)) *
          ((x - y) ^ (n + 2) * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))) x := by
  have hsub : HasDerivAt (fun z : ℝ ↦ z - y) 1 x := (hasDerivAt_id' x).sub_const y
  have hpowN :
      HasDerivAt (fun w : ℝ ↦ w ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (x - y) ^ n) (x - y) := by
    simpa using hasDerivAt_pow (n + 1) (x - y)
  have hpow_comp :
      HasDerivAt ((fun w : ℝ ↦ w ^ (n + 1)) ∘ fun z : ℝ ↦ z - y)
        (((n + 1 : ℕ) : ℝ) * (x - y) ^ n) x :=
    (hpowN.comp x hsub).congr_deriv (mul_one _)
  have hpow : HasDerivAt (fun z : ℝ ↦ (z - y) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (x - y) ^ n) x :=
    hpow_comp
  have hpow2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * (x - y)) (x - y) := by
    simpa using hasDerivAt_pow 2 (x - y)
  have hsq_comp : HasDerivAt ((fun w : ℝ ↦ w ^ 2) ∘ fun z : ℝ ↦ z - y) (2 * (x - y)) x :=
    (hpow2.comp x hsub).congr_deriv (mul_one _)
  have hsq : HasDerivAt (fun z : ℝ ↦ (z - y) ^ 2) (2 * (x - y)) x := hsq_comp
  have hexp_arg : HasDerivAt (fun z : ℝ ↦ -Y0 y / (2 * ν) - (z - y) ^ 2 / (4 * ν * t))
      (-(2 * (x - y) / (4 * ν * t))) x :=
    (hsq.div_const (4 * ν * t)).const_sub (-Y0 y / (2 * ν))
  refine (hpow.mul hexp_arg.exp).congr_deriv ?_
  have hne : 4 * ν * t ≠ 0 := by positivity
  have hpow2' : (x - y) ^ (n + 2) = (x - y) ^ (n + 1) * (x - y) := by ring
  rw [hpow2']
  field_simp [hne]
  ring

/-- Spatial derivative of the zeroth moment $J_0$:
$\partial_x J_0(x, t) = -\frac{1}{2\nu t} J_1(x, t)$. -/
private lemma hasDerivAt_heatMoment_zero_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ heatMoment ν Y0 0 x t)
      (-(1 / (2 * ν * t)) * heatMoment ν Y0 1 x₀ t) x₀ := by
  obtain ⟨C, α, _, hα, hbound⟩ := exists_heatMoment_uniform_bound hν hY0_lb 1 x₀ ht
  let s : Set ℝ := Set.Icc (x₀ - 1) (x₀ + 1)
  have hs : s ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun y ↦ (1 / (2 * ν * t)) * (C * Real.exp (-α * y ^ 2))) hs
    (Filter.Eventually.of_forall fun x ↦ aestronglyMeasurable_heatMomentIntegrand hY0_meas 0 x)
    (integrable_heatMomentIntegrand hν ht hY0_meas hY0_lb 0 x₀)
    ((aestronglyMeasurable_heatMomentIntegrand hY0_meas 1 x₀).const_mul (-(1 / (2 * ν * t))))
    (Filter.Eventually.of_forall fun y x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * ν * t)),
        abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (hbound x hx t ⟨by linarith, by linarith⟩ y) (by positivity))
    (((integrable_exp_neg_mul_sq hα).const_mul C).const_mul (1 / (2 * ν * t)))
    (Filter.Eventually.of_forall fun y x _ ↦
      hasDerivAt_heatMomentIntegrand_zero_space hν ht Y0 x y)).2
  have hint_eq :
      (∫ y, -(1 / (2 * ν * t)) *
        ((x₀ - y) ^ 1 * Real.exp (-Y0 y / (2 * ν) - (x₀ - y) ^ 2 / (4 * ν * t)))) =
        -(1 / (2 * ν * t)) * heatMoment ν Y0 1 x₀ t :=
    integral_const_mul _ _
  rwa [hint_eq] at hres

/-- Spatial derivative of the `(n + 1)`-st moment $J_{n+1}$:
$\partial_x J_{n+1}(x, t) = (n + 1) J_n(x, t) - \frac{1}{2\nu t} J_{n+2}(x, t)$. -/
private lemma hasDerivAt_heatMoment_succ_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (n : ℕ) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ heatMoment ν Y0 (n + 1) x t)
      (((n + 1 : ℕ) : ℝ) * heatMoment ν Y0 n x₀ t -
        (1 / (2 * ν * t)) * heatMoment ν Y0 (n + 2) x₀ t) x₀ := by
  obtain ⟨C1, α1, _, hα1, hbound1⟩ := exists_heatMoment_uniform_bound hν hY0_lb n x₀ ht
  obtain ⟨C2, α2, _, hα2, hbound2⟩ := exists_heatMoment_uniform_bound hν hY0_lb (n + 2) x₀ ht
  let s : Set ℝ := Set.Icc (x₀ - 1) (x₀ + 1)
  have hs : s ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  let bnd : ℝ → ℝ := fun y ↦
    ((n + 1 : ℕ) : ℝ) * (C1 * Real.exp (-α1 * y ^ 2)) +
      (1 / (2 * ν * t)) * (C2 * Real.exp (-α2 * y ^ 2))
  have hbnd_int : Integrable bnd volume :=
    (((integrable_exp_neg_mul_sq hα1).const_mul C1).const_mul _).add
      (((integrable_exp_neg_mul_sq hα2).const_mul C2).const_mul _)
  let F' : ℝ → ℝ → ℝ := fun x y ↦
    ((n + 1 : ℕ) : ℝ) * ((x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) -
      (1 / (2 * ν * t)) *
        ((x - y) ^ (n + 2) * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    ((aestronglyMeasurable_heatMomentIntegrand hY0_meas n x₀).const_mul _).sub
      ((aestronglyMeasurable_heatMomentIntegrand hY0_meas (n + 2) x₀).const_mul _)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bnd) hs
    (Filter.Eventually.of_forall fun x ↦
      aestronglyMeasurable_heatMomentIntegrand hY0_meas (n + 1) x)
    (integrable_heatMomentIntegrand hν ht hY0_meas hY0_lb (n + 1) x₀)
    hF'_meas
    (Filter.Eventually.of_forall fun y x hx ↦ by
      dsimp [F', bnd]
      calc ‖((n + 1 : ℕ) : ℝ) *
              ((x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) -
            (1 / (2 * ν * t)) *
              ((x - y) ^ (n + 2) * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))‖
          ≤ ‖((n + 1 : ℕ) : ℝ) *
              ((x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))‖ +
            ‖(1 / (2 * ν * t)) *
              ((x - y) ^ (n + 2) * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))‖ :=
            norm_sub_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) * (C1 * Real.exp (-α1 * y ^ 2)) +
              (1 / (2 * ν * t)) * (C2 * Real.exp (-α2 * y ^ 2)) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)),
              abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
              Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * ν * t)),
              abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hbound1 x hx t ⟨by linarith, by linarith⟩ y)
                (by positivity))
              (mul_le_mul_of_nonneg_left (hbound2 x hx t ⟨by linarith, by linarith⟩ y)
                (by positivity)))
    hbnd_int
    (Filter.Eventually.of_forall fun y x _ ↦
      hasDerivAt_heatMomentIntegrand_succ_space hν ht Y0 n x y)).2
  have hint_eq : (∫ y, F' x₀ y) =
      ((n + 1 : ℕ) : ℝ) * heatMoment ν Y0 n x₀ t -
        (1 / (2 * ν * t)) * heatMoment ν Y0 (n + 2) x₀ t := by
    have hi1 := (integrable_heatMomentIntegrand hν ht hY0_meas hY0_lb n x₀).const_mul
      ((n + 1 : ℕ) : ℝ)
    have hi2 := (integrable_heatMomentIntegrand hν ht hY0_meas hY0_lb (n + 2) x₀).const_mul
      (1 / (2 * ν * t))
    dsimp [F', heatMoment]
    rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
  rwa [hint_eq] at hres

/-- Pointwise temporal derivative of the `n`-th Gaussian-weighted integrand for $t > 0$. -/
private lemma hasDerivAt_heatMomentIntegrand_time {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (Y0 : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt
      (fun s ↦ (x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * s)))
      ((1 / (4 * ν * t ^ 2)) *
        ((x - y) ^ (n + 2) * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))) t := by
  have hfun : (fun s : ℝ ↦ -Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * s)) =
      fun s ↦ -Y0 y / (2 * ν) - ((x - y) ^ 2 / (4 * ν)) * s⁻¹ := by
    funext s
    ring
  have harg : HasDerivAt (fun s : ℝ ↦ -Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * s))
      ((x - y) ^ 2 / (4 * ν * t ^ 2)) t := by
    rw [hfun]
    refine (((hasDerivAt_inv ht.ne').const_mul ((x - y) ^ 2 / (4 * ν))).const_sub
      (-Y0 y / (2 * ν))).congr_deriv ?_
    field_simp [hν.ne', ht.ne']
  refine (harg.exp.const_mul ((x - y) ^ n)).congr_deriv ?_
  have hpow : (x - y) ^ (n + 2) = (x - y) ^ n * (x - y) ^ 2 := by ring
  rw [hpow]
  field_simp [hν.ne', ht.ne']

/-- Temporal derivative of the `n`-th moment $J_n$ at $t_0 > 0$:
$\partial_t J_n(x, t_0) = \frac{1}{4\nu t_0^2} J_{n+2}(x, t_0)$. -/
private lemma hasDerivAt_heatMoment_time {ν : ℝ} (hν : 0 < ν)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (n : ℕ) (x : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun s ↦ heatMoment ν Y0 n x s)
      ((1 / (4 * ν * t₀ ^ 2)) * heatMoment ν Y0 (n + 2) x t₀) t₀ := by
  obtain ⟨C, α, _, hα, hbound⟩ := exists_heatMoment_uniform_bound hν hY0_lb (n + 2) x ht₀
  let s : Set ℝ := Set.Icc (t₀ / 2) (t₀ + 1)
  have hs : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  let M_t : ℝ := 1 / (4 * ν * (t₀ / 2) ^ 2)
  have hM_t : 0 < M_t := by positivity
  let F : ℝ → ℝ → ℝ := fun t y ↦
    (x - y) ^ n * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))
  let F' : ℝ → ℝ → ℝ := fun t y ↦
    (1 / (4 * ν * t ^ 2)) *
      ((x - y) ^ (n + 2) * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)))
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume :=
    (aestronglyMeasurable_heatMomentIntegrand hY0_meas (n + 2) x).const_mul (1 / (4 * ν * t₀ ^ 2))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun y ↦ M_t * (C * Real.exp (-α * y ^ 2))) hs
    (Filter.Eventually.of_forall fun t ↦ aestronglyMeasurable_heatMomentIntegrand hY0_meas n x)
    (integrable_heatMomentIntegrand hν ht₀ hY0_meas hY0_lb n x)
    hF'_meas
    (Filter.Eventually.of_forall fun y t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      dsimp [F']
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * ν * t ^ 2)),
        abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hcoeff : 1 / (4 * ν * t ^ 2) ≤ M_t := by
        dsimp [M_t]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have hsq_le : (t₀ / 2) ^ 2 ≤ t ^ 2 := by
          nlinarith [ht.1]
        exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
      exact mul_le_mul hcoeff (hbound x ⟨by linarith, by linarith⟩ t ht y)
        (by positivity) hM_t.le)
    (((integrable_exp_neg_mul_sq hα).const_mul C).const_mul M_t)
    (Filter.Eventually.of_forall fun y t ht ↦ by
      dsimp [F, F']
      exact hasDerivAt_heatMomentIntegrand_time (t := t) hν (by linarith [ht.1]) Y0 n x y)).2
  have hint_eq : (∫ y, F' t₀ y) =
      (1 / (4 * ν * t₀ ^ 2)) * heatMoment ν Y0 (n + 2) x t₀ := by
    dsimp [F', heatMoment]
    exact integral_const_mul _ _
  change HasDerivAt (fun t ↦ ∫ y, F t y) _ t₀
  rw [hint_eq] at hres
  exact hres

end MomentDerivatives

/-! ### Spatial and temporal derivatives of `viscousHeatTheta` and the 1D heat equation -/

section HeatEquation

/-- Normalization prefactor $c_\nu(t) = \frac{1}{2\sqrt{\pi\nu t}}$ of `viscousHeatTheta`. -/
private def heatNormFactor (ν t : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (Real.pi * ν * t))

/-- Temporal derivative of `heatNormFactor ν` at $t > 0$:
$\frac{d}{dt}\left(\frac{1}{2\sqrt{\pi\nu t}}\right) =
-\frac{1}{2t} \frac{1}{2\sqrt{\pi\nu t}}$. -/
private lemma hasDerivAt_heatNormFactor {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun s ↦ heatNormFactor ν s) (-(1 / (2 * t)) * heatNormFactor ν t) t := by
  have hpi : 0 < Real.pi * ν * t := by positivity
  have harg : HasDerivAt (fun s : ℝ ↦ Real.pi * ν * s) (Real.pi * ν) t := by
    simpa using (hasDerivAt_id' t).const_mul (Real.pi * ν)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (Real.pi * ν * s))
      (Real.pi * ν / (2 * Real.sqrt (Real.pi * ν * t))) t :=
    harg.sqrt hpi.ne'
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt (Real.pi * ν * s))
      (2 * (Real.pi * ν / (2 * Real.sqrt (Real.pi * ν * t)))) t :=
    hsqrt.const_mul 2
  have hden_ne : 2 * Real.sqrt (Real.pi * ν * t) ≠ 0 := by positivity
  have hinv := hden.inv hden_ne
  have hrew : (fun s : ℝ ↦ heatNormFactor ν s) = fun s ↦ (2 * Real.sqrt (Real.pi * ν * s))⁻¹ := by
    funext s
    simp [heatNormFactor]
  rw [hrew]
  refine hinv.congr_deriv ?_
  have hsq : Real.sqrt (Real.pi * ν * t) ^ 2 = Real.pi * ν * t := Real.sq_sqrt hpi.le
  dsimp [heatNormFactor]
  field_simp [hden_ne, Real.pi_ne_zero, hν.ne', ht.ne']
  nlinarith

/-- Express `viscousHeatTheta` in terms of `heatNormFactor` and `heatMoment 0`. -/
private lemma viscousHeatTheta_eq_normFactor_mul_moment (ν : ℝ) (Y0 : ℝ → ℝ) (x t : ℝ) :
    viscousHeatTheta ν Y0 x t = heatNormFactor ν t * heatMoment ν Y0 0 x t := by
  simp [viscousHeatTheta, heatNormFactor, heatMoment]

/-- First spatial derivative of `viscousHeatTheta` in moment form for $\nu > 0$ and $t > 0$. -/
private lemma hasDerivAt_viscousHeatTheta_space_moment {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    HasDerivAt (fun y ↦ viscousHeatTheta ν Y0 y t)
      (heatNormFactor ν t * (-(1 / (2 * ν * t)) * heatMoment ν Y0 1 x t)) x := by
  have hfun : (fun y ↦ viscousHeatTheta ν Y0 y t) =
      fun y ↦ heatNormFactor ν t * heatMoment ν Y0 0 y t :=
    funext fun y ↦ viscousHeatTheta_eq_normFactor_mul_moment ν Y0 y t
  rw [hfun]
  exact (hasDerivAt_heatMoment_zero_space hν ht hY0_meas hY0_lb x).const_mul (heatNormFactor ν t)

/-- Second spatial derivative of `viscousHeatTheta` in moment form for $\nu > 0$ and $t > 0$. -/
private lemma hasDerivAt_deriv_viscousHeatTheta_space_moment {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    HasDerivAt (deriv (fun y ↦ viscousHeatTheta ν Y0 y t))
      (heatNormFactor ν t *
        (-(1 / (2 * ν * t)) * heatMoment ν Y0 0 x t +
          (1 / (4 * ν ^ 2 * t ^ 2)) * heatMoment ν Y0 2 x t)) x := by
  have hd : deriv (fun y ↦ viscousHeatTheta ν Y0 y t) =
      fun y ↦ (heatNormFactor ν t * -(1 / (2 * ν * t))) * heatMoment ν Y0 1 y t := by
    funext y
    rw [(hasDerivAt_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb y).deriv]
    ring
  rw [hd]
  refine ((hasDerivAt_heatMoment_succ_space hν ht hY0_meas hY0_lb 0 x).const_mul
    (heatNormFactor ν t * -(1 / (2 * ν * t)))).congr_deriv ?_
  simp only [zero_add]
  field_simp [hν.ne', ht.ne']
  ring

/-- Third spatial derivative of `viscousHeatTheta` in moment form for $\nu > 0$ and $t > 0$. -/
private lemma hasDerivAt_deriv_deriv_viscousHeatTheta_space_moment {ν t : ℝ} (hν : 0 < ν)
    (ht : 0 < t) {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    HasDerivAt (deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t)))
      (heatNormFactor ν t *
        ((3 / (4 * ν ^ 2 * t ^ 2)) * heatMoment ν Y0 1 x t -
          (1 / (8 * ν ^ 3 * t ^ 3)) * heatMoment ν Y0 3 x t)) x := by
  have hdd : deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t)) =
      fun y ↦ (heatNormFactor ν t * -(1 / (2 * ν * t))) * heatMoment ν Y0 0 y t +
        (heatNormFactor ν t * (1 / (4 * ν ^ 2 * t ^ 2))) * heatMoment ν Y0 2 y t := by
    funext y
    rw [(hasDerivAt_deriv_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb y).deriv]
    ring
  rw [hdd]
  have hd0 := (hasDerivAt_heatMoment_zero_space hν ht hY0_meas hY0_lb x).const_mul
    (heatNormFactor ν t * -(1 / (2 * ν * t)))
  have hd2 := (hasDerivAt_heatMoment_succ_space hν ht hY0_meas hY0_lb 1 x).const_mul
    (heatNormFactor ν t * (1 / (4 * ν ^ 2 * t ^ 2)))
  refine (hd0.add hd2).congr_deriv ?_
  field_simp [hν.ne', ht.ne']
  ring

/-- First spatial differentiability of `viscousHeatTheta` for $\nu > 0$ and $t > 0$. -/
theorem differentiableAt_viscousHeatTheta_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ viscousHeatTheta ν Y0 y t) x :=
  (hasDerivAt_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb x).differentiableAt

/-- Second spatial differentiability of `viscousHeatTheta` for $\nu > 0$ and $t > 0$. -/
theorem differentiableAt_deriv_viscousHeatTheta_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    DifferentiableAt ℝ (deriv (fun y ↦ viscousHeatTheta ν Y0 y t)) x :=
  (hasDerivAt_deriv_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb x).differentiableAt

/-- Third spatial differentiability of `viscousHeatTheta` for $\nu > 0$ and $t > 0$. -/
theorem differentiableAt_deriv_deriv_viscousHeatTheta_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    DifferentiableAt ℝ (deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t))) x :=
  (hasDerivAt_deriv_deriv_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb x).differentiableAt

/-- Temporal derivative of `viscousHeatTheta` at $t > 0$, shown equal to
$\nu \partial_{xx} \theta(x, t)$. -/
theorem hasDerivAt_viscousHeatTheta_time {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    HasDerivAt (fun s ↦ viscousHeatTheta ν Y0 x s)
      (ν * deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t)) x) t := by
  have hfun : (fun s ↦ viscousHeatTheta ν Y0 x s) =
      fun s ↦ heatNormFactor ν s * heatMoment ν Y0 0 x s :=
    funext fun s ↦ viscousHeatTheta_eq_normFactor_mul_moment ν Y0 x s
  rw [hfun]
  have hprod := (hasDerivAt_heatNormFactor hν ht).mul
    (hasDerivAt_heatMoment_time hν hY0_meas hY0_lb 0 x ht)
  refine hprod.congr_deriv ?_
  rw [(hasDerivAt_deriv_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb x).deriv]
  simp only [zero_add]
  field_simp [hν.ne', ht.ne']

/-- **One-dimensional heat equation for `viscousHeatTheta`**: for $\nu > 0$ and $t > 0$,
$\partial_t \theta(x, t) = \nu \partial_{xx} \theta(x, t)$ everywhere on $\mathbb{R}$. -/
theorem viscousHeatTheta_heat_eq {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    partialT (fun p ↦ viscousHeatTheta ν Y0 p.1 p.2) x t =
      ν * deriv (fun y ↦ partialX (fun p ↦ viscousHeatTheta ν Y0 p.1 p.2) y t) x := by
  rw [partialT_apply, (hasDerivAt_viscousHeatTheta_time hν ht hY0_meas hY0_lb x).deriv]
  simp only [partialX_apply]

/-- Temporal derivative of $\partial_x \theta(x, \cdot)$ at $t > 0$, shown equal to
$\nu \partial_{xxx} \theta(x, t)$. -/
private lemma hasDerivAt_partialX_viscousHeatTheta_time {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ viscousHeatTheta ν Y0 y s) x)
      (ν * deriv (deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t))) x) t := by
  have hev : (fun s ↦ deriv (fun y ↦ viscousHeatTheta ν Y0 y s) x) =ᶠ[𝓝 t]
      fun s ↦ (heatNormFactor ν s * -(1 / (2 * ν * s))) * heatMoment ν Y0 1 x s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_viscousHeatTheta_space_moment hν hs hY0_meas hY0_lb x).deriv]
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / (2 * ν * s))) (1 / (2 * ν * t ^ 2)) t := by
    have hrew : (fun s : ℝ ↦ -(1 / (2 * ν * s))) = fun s ↦ -(1 / (2 * ν)) * s⁻¹ := by
      funext s
      ring
    rw [hrew]
    refine ((hasDerivAt_inv ht.ne').const_mul (-(1 / (2 * ν)))).congr_deriv ?_
    field_simp [hν.ne', ht.ne']
  have hpref := (hasDerivAt_heatNormFactor hν ht).mul h1
  have hprod := hpref.mul (hasDerivAt_heatMoment_time hν hY0_meas hY0_lb 1 x ht)
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hasDerivAt_deriv_deriv_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb x).deriv]
  simp only [Nat.reduceAdd, Pi.mul_apply]
  field_simp [hν.ne', ht.ne']
  ring

end HeatEquation

/-! ### Cole–Hopf bridge and classical viscous Burgers / Burgers–HJ solutions -/

section BurgersAndHJ

/-- **Cole–Hopf transformation identity**: for $\nu > 0$ and $t > 0$, the viscous Hopf–Cole
velocity `hopfColeVelocity ν Y0 x t` coincides with
`TauCeti.PDE.coleHopfTransform ν (flipXT (fun p ↦ viscousHeatTheta ν Y0 p.1 p.2)) x t`. -/
theorem hopfColeVelocity_eq_coleHopfTransform {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    hopfColeVelocity ν Y0 x t =
      TauCeti.PDE.coleHopfTransform ν (flipXT (fun p ↦ viscousHeatTheta ν Y0 p.1 p.2)) x t := by
  rw [TauCeti.PDE.coleHopfTransform_apply]
  simp only [flipXT_apply]
  rw [(hasDerivAt_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb x).deriv,
    viscousHeatTheta_eq_normFactor_mul_moment]
  have hnf_ne : heatNormFactor ν t ≠ 0 := by
    dsimp [heatNormFactor]
    positivity
  have hj0_ne : heatMoment ν Y0 0 x t ≠ 0 :=
    (heatMoment_zero_pos hν ht hY0_meas hY0_lb x).ne'
  have hvel : hopfColeVelocity ν Y0 x t =
      (1 / t) * heatMoment ν Y0 1 x t / heatMoment ν Y0 0 x t := by
    rw [hopfColeVelocity_apply]
    have hnum :
        (∫ y, ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))) =
          (1 / t) * heatMoment ν Y0 1 x t := by
      have hfun :
          (fun y ↦ ((x - y) / t) * Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))) =
            fun y ↦ (1 / t) *
              ((x - y) ^ 1 * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t))) := by
        funext y
        rw [pow_one]
        have hexp : -(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν) =
            -Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t) := by ring
        rw [hexp]
        ring
      rw [hfun, integral_const_mul]
      rfl
    have hden :
        (∫ y, Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))) =
          heatMoment ν Y0 0 x t := by
      have hfun :
          (fun y ↦ Real.exp (-(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν))) =
            fun y ↦ (x - y) ^ 0 * Real.exp (-Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t)) := by
        funext y
        rw [pow_zero, one_mul]
        have hexp : -(x - y) ^ 2 / (4 * ν * t) - Y0 y / (2 * ν) =
            -Y0 y / (2 * ν) - (x - y) ^ 2 / (4 * ν * t) := by ring
        rw [hexp]
      rw [hfun]
      rfl
    rw [hnum, hden]
  rw [hvel]
  field_simp [hnf_ne, hj0_ne, hν.ne', ht.ne']

/-- Spatial derivative of `hopfColePotential`: $\partial_x Y(x, t) = u(x, t)$ for
$\nu > 0$ and $t > 0$. -/
theorem hasDerivAt_hopfColePotential_space {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    HasDerivAt (fun y ↦ hopfColePotential ν Y0 y t) (hopfColeVelocity ν Y0 x t) x := by
  have hθ_ne := viscousHeatTheta_ne_zero hν ht hY0_meas hY0_lb x
  have hθ_x := hasDerivAt_viscousHeatTheta_space_moment hν ht hY0_meas hY0_lb x
  have hlog := (hθ_x.log hθ_ne).const_mul (-2 * ν)
  have hfun : (fun y ↦ hopfColePotential ν Y0 y t) =
      fun y ↦ -2 * ν * Real.log (viscousHeatTheta ν Y0 y t) := (rfl)
  rw [hfun, hopfColeVelocity_eq_coleHopfTransform hν ht hY0_meas hY0_lb x,
    TauCeti.PDE.coleHopfTransform_apply]
  simp only [flipXT_apply]
  rw [hθ_x.deriv]
  refine hlog.congr_deriv ?_
  ring

/-- Pointwise identity $\partial_x Y(x, t) = u(x, t)$ for $\nu > 0$ and $t > 0$. -/
theorem partialX_hopfColePotential_eq_hopfColeVelocity {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    partialX (fun p ↦ hopfColePotential ν Y0 p.1 p.2) x t = hopfColeVelocity ν Y0 x t := by
  rw [partialX_apply, (hasDerivAt_hopfColePotential_space hν ht hY0_meas hY0_lb x).deriv]

/-- Congruence of `TauCeti.PDE.IsClassicalViscousBurgersOn` for fields agreeing on an open
space-time domain $\Omega \times I$. -/
private lemma isClassicalViscousBurgersOn_congr {ν : ℝ} {u v : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : TauCeti.PDE.IsClassicalViscousBurgersOn ν u Ω I)
    (huv : ∀ x ∈ Ω, ∀ t ∈ I, u x t = v x t) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν v Ω I := by
  rw [TauCeti.PDE.isClassicalViscousBurgersOn_iff] at hu ⊢
  refine ⟨hu.1, fun x hx t ht ↦ ?_⟩
  obtain ⟨hx_d, hxx_d, ht_d, hres⟩ := hu.2 x hx t ht
  have hslice_x : (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ v y t :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy ↦ huv y hy t ht
  have hderiv_x : deriv (fun y ↦ u y t) =ᶠ[𝓝 x] deriv (fun y ↦ v y t) :=
    hslice_x.deriv
  have hslice_t : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ v x s :=
    Filter.mem_of_superset (hI.mem_nhds ht) fun s hs ↦ huv x hx s hs
  refine ⟨hx_d.congr_of_eventuallyEq hslice_x.symm,
    hxx_d.congr_of_eventuallyEq hderiv_x.symm,
    ht_d.congr_of_eventuallyEq hslice_t.symm, ?_⟩
  rw [TauCeti.PDE.viscousBurgersResidual_apply] at hres ⊢
  rw [← hslice_t.deriv_eq, ← hderiv_x.deriv_eq, ← hslice_x.deriv_eq, ← huv x hx t ht]
  exact hres

/-- **Classical viscous Burgers theorem for `hopfColeVelocity` on
$\mathbb{R} \times (0, \infty)$**:
for $\nu > 0$ and measurable linear-lower-bounded initial potential $Y_0$, the viscous Hopf–Cole
velocity `hopfColeVelocity ν Y0` is a classical solution of the one-dimensional viscous Burgers
equation $\partial_t u + u \partial_x u = \nu \partial_{xx} u$ on
$\mathbb{R} \times (0, \infty)$. -/
theorem isClassicalViscousBurgersOn_hopfColeVelocity {ν : ℝ} (hν : 0 < ν)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν
      (flipXT (fun p ↦ hopfColeVelocity ν Y0 p.1 p.2)) Set.univ (Set.Ioi 0) := by
  let θf : ℝ → ℝ → ℝ := flipXT (fun p ↦ viscousHeatTheta ν Y0 p.1 p.2)
  have hθf_eq : ∀ y s, θf y s = viscousHeatTheta ν Y0 y s := fun y s ↦ flipXT_apply _ y s
  have hch : TauCeti.PDE.IsClassicalViscousBurgersOn ν
      (TauCeti.PDE.coleHopfTransform ν θf) Set.univ (Set.Ioi 0) := by
    refine TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform hν isOpen_univ
      (fun x _ t ht ↦ by
        rw [hθf_eq]
        exact viscousHeatTheta_ne_zero hν ht hY0_meas hY0_lb x)
      (fun x _ t ht ↦ by
        simp only [hθf_eq]
        exact differentiableAt_viscousHeatTheta_space hν ht hY0_meas hY0_lb x)
      (fun x _ t ht ↦ by
        simp only [hθf_eq]
        exact differentiableAt_deriv_viscousHeatTheta_space hν ht hY0_meas hY0_lb x)
      (fun x _ t ht ↦ by
        simp only [hθf_eq]
        exact differentiableAt_deriv_deriv_viscousHeatTheta_space hν ht hY0_meas hY0_lb x)
      (fun x _ t ht ↦ by
        simp only [hθf_eq]
        exact (hasDerivAt_viscousHeatTheta_time hν ht hY0_meas hY0_lb x).differentiableAt)
      (fun x _ t ht ↦ by
        simp only [hθf_eq]
        have hd := hasDerivAt_partialX_viscousHeatTheta_time hν ht hY0_meas hY0_lb x
        exact hd.differentiableAt)
      (fun x _ t ht ↦ by
        simp only [hθf_eq]
        exact (hasDerivAt_viscousHeatTheta_time hν ht hY0_meas hY0_lb x).deriv)
      (fun x _ t ht ↦ ?_)
    have hxt : deriv (fun s ↦ deriv (fun y ↦ θf y s) x) t =
        ν * deriv (deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t))) x := by
      simp only [hθf_eq]
      exact (hasDerivAt_partialX_viscousHeatTheta_time hν ht hY0_meas hY0_lb x).deriv
    have htx_eq : (fun y ↦ deriv (fun s ↦ θf y s) t) =
        fun y ↦ ν * deriv (deriv (fun z ↦ viscousHeatTheta ν Y0 z t)) y := by
      funext y
      simp only [hθf_eq]
      exact (hasDerivAt_viscousHeatTheta_time hν ht hY0_meas hY0_lb y).deriv
    have htx : deriv (fun y ↦ deriv (fun s ↦ θf y s) t) x =
        ν * deriv (deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t))) x := by
      rw [htx_eq]
      exact deriv_const_mul ν
        (differentiableAt_deriv_deriv_viscousHeatTheta_space hν ht hY0_meas hY0_lb x)
    rw [hxt, htx]
  refine isClassicalViscousBurgersOn_congr isOpen_univ isOpen_Ioi hch fun x _ t ht ↦ ?_
  rw [flipXT_apply, hopfColeVelocity_eq_coleHopfTransform hν ht hY0_meas hY0_lb x]

/-- **Classical viscous Burgers theorem on open space-time rectangles**: for $\nu > 0$ and
measurable linear-lower-bounded $Y_0$, `hopfColeVelocity ν Y0` is a classical viscous Burgers
solution on `(xl, xr) × (0, T)`. -/
theorem isClassicalViscousBurgersOn_hopfColeVelocity_rect {ν xl xr T : ℝ} (hν : 0 < ν)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν
      (flipXT (fun p ↦ hopfColeVelocity ν Y0 p.1 p.2)) (Set.Ioo xl xr) (Set.Ioo 0 T) :=
  (isClassicalViscousBurgersOn_hopfColeVelocity hν hY0_meas hY0_lb).mono
    (subset_univ _) Set.Ioo_subset_Ioi_self

/-- Pointwise residual $\partial_t Y(x, t) + \frac{1}{2}(\partial_x Y(x, t))^2 -
\nu \partial_{xx} Y(x, t)$ of the one-dimensional viscous Burgers–Hamilton–Jacobi equation. -/
def viscousBurgersHJResidual (ν : ℝ) (Y : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT Y x t + (partialX Y x t) ^ 2 / 2 - ν * deriv (fun y ↦ partialX Y y t) x

/-- Definitional expansion of `viscousBurgersHJResidual`. -/
theorem viscousBurgersHJResidual_def (ν : ℝ) (Y : ℝ × ℝ → ℝ) :
    viscousBurgersHJResidual ν Y = fun x t ↦
      partialT Y x t + (partialX Y x t) ^ 2 / 2 - ν * deriv (fun y ↦ partialX Y y t) x := (rfl)

/-- Pointwise evaluation of `viscousBurgersHJResidual`. -/
@[grind =]
theorem viscousBurgersHJResidual_apply (ν : ℝ) (Y : ℝ × ℝ → ℝ) (x t : ℝ) :
    viscousBurgersHJResidual ν Y x t =
      partialT Y x t + (partialX Y x t) ^ 2 / 2 - ν * deriv (fun y ↦ partialX Y y t) x := (rfl)

/-- A space-time field $Y : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is a classical solution
of the one-dimensional viscous Burgers–Hamilton–Jacobi equation
$\partial_t Y + \frac{1}{2}(\partial_x Y)^2 = \nu \partial_{xx} Y$ on $\Omega \times I$ if
$\nu > 0$, the slices $y \mapsto Y(y, t)$, $y \mapsto \partial_x Y(y, t)$, and
$s \mapsto Y(x, s)$ are differentiable at every $(x, t) \in \Omega \times I$, and
`viscousBurgersHJResidual ν Y x t = 0` throughout $\Omega \times I$. -/
def IsClassicalViscousBurgersHJOn (ν : ℝ) (Y : ℝ × ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  0 < ν ∧
    ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun y ↦ Y (y, t)) x ∧
        DifferentiableAt ℝ (fun y ↦ partialX Y y t) x ∧
        DifferentiableAt ℝ (fun s ↦ Y (x, s)) t ∧
        viscousBurgersHJResidual ν Y x t = 0

/-- Characterization of `IsClassicalViscousBurgersHJOn`. -/
theorem isClassicalViscousBurgersHJOn_iff {ν : ℝ} {Y : ℝ × ℝ → ℝ} {Ω I : Set ℝ} :
    IsClassicalViscousBurgersHJOn ν Y Ω I ↔
      0 < ν ∧
        ∀ x ∈ Ω, ∀ t ∈ I,
          DifferentiableAt ℝ (fun y ↦ Y (y, t)) x ∧
            DifferentiableAt ℝ (fun y ↦ partialX Y y t) x ∧
            DifferentiableAt ℝ (fun s ↦ Y (x, s)) t ∧
            viscousBurgersHJResidual ν Y x t = 0 := (Iff.rfl)

/-- Temporal derivative of `hopfColePotential` at $t > 0$. -/
theorem hasDerivAt_hopfColePotential_time {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) (x : ℝ) :
    HasDerivAt (fun s ↦ hopfColePotential ν Y0 x s)
      (-2 * ν * ((ν * deriv (deriv (fun y ↦ viscousHeatTheta ν Y0 y t)) x) /
        viscousHeatTheta ν Y0 x t)) t := by
  have hθ_ne := viscousHeatTheta_ne_zero hν ht hY0_meas hY0_lb x
  have hθ_t := hasDerivAt_viscousHeatTheta_time hν ht hY0_meas hY0_lb x
  exact (hθ_t.log hθ_ne).const_mul (-2 * ν)

/-- **Classical viscous Burgers–HJ theorem for `hopfColePotential` on
$\mathbb{R} \times (0, \infty)$**: for $\nu > 0$ and measurable linear-lower-bounded $Y_0$,
`hopfColePotential ν Y0` satisfies
$\partial_t Y + \frac{1}{2}(\partial_x Y)^2 = \nu \partial_{xx} Y$ classically throughout
$\mathbb{R} \times (0, \infty)$. -/
theorem isClassicalViscousBurgersHJOn_hopfColePotential {ν : ℝ} (hν : 0 < ν)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) :
    IsClassicalViscousBurgersHJOn ν
      (fun p ↦ hopfColePotential ν Y0 p.1 p.2) Set.univ (Set.Ioi 0) := by
  refine ⟨hν, fun x _ t ht ↦ ?_⟩
  let θf : ℝ → ℝ → ℝ := flipXT (fun p ↦ viscousHeatTheta ν Y0 p.1 p.2)
  have hθf_eq : ∀ y s, θf y s = viscousHeatTheta ν Y0 y s := fun y s ↦ flipXT_apply _ y s
  have hpx_eq : (fun y ↦ partialX (fun p ↦ hopfColePotential ν Y0 p.1 p.2) y t) =
      fun y ↦ TauCeti.PDE.coleHopfTransform ν θf y t := by
    funext y
    rw [partialX_hopfColePotential_eq_hopfColeVelocity hν ht hY0_meas hY0_lb y,
      hopfColeVelocity_eq_coleHopfTransform hν ht hY0_meas hY0_lb y]
  have hθ_ne : θf x t ≠ 0 := by
    rw [hθf_eq]
    exact viscousHeatTheta_ne_zero hν ht hY0_meas hY0_lb x
  have hθ_x : DifferentiableAt ℝ (fun y ↦ θf y t) x := by
    simp only [hθf_eq]
    exact differentiableAt_viscousHeatTheta_space hν ht hY0_meas hY0_lb x
  have hθ_xx : DifferentiableAt ℝ (deriv (fun y ↦ θf y t)) x := by
    simp only [hθf_eq]
    exact differentiableAt_deriv_viscousHeatTheta_space hν ht hY0_meas hY0_lb x
  have hch_x := TauCeti.PDE.hasDerivAt_coleHopfTransform_space (ν := ν) (φ := θf) hθ_ne hθ_x hθ_xx
  have hd_x : DifferentiableAt ℝ (fun y ↦ hopfColePotential ν Y0 y t) x :=
    (hasDerivAt_hopfColePotential_space hν ht hY0_meas hY0_lb x).differentiableAt
  have hd_xx : DifferentiableAt ℝ
      (fun y ↦ partialX (fun p ↦ hopfColePotential ν Y0 p.1 p.2) y t) x := by
    rw [hpx_eq]
    exact hch_x.differentiableAt
  have hd_t : DifferentiableAt ℝ (fun s ↦ hopfColePotential ν Y0 x s) t :=
    (hasDerivAt_hopfColePotential_time hν ht hY0_meas hY0_lb x).differentiableAt
  refine ⟨hd_x, hd_xx, hd_t, ?_⟩
  rw [viscousBurgersHJResidual_apply, partialT_apply,
    (hasDerivAt_hopfColePotential_time hν ht hY0_meas hY0_lb x).deriv,
    partialX_hopfColePotential_eq_hopfColeVelocity hν ht hY0_meas hY0_lb x,
    hopfColeVelocity_eq_coleHopfTransform hν ht hY0_meas hY0_lb x,
    TauCeti.PDE.coleHopfTransform_apply, hpx_eq, hch_x.deriv]
  simp only [hθf_eq, flipXT_apply]
  field_simp [viscousHeatTheta_ne_zero hν ht hY0_meas hY0_lb x]
  ring

/-- **Classical viscous Burgers–HJ theorem on open space-time rectangles**: for $\nu > 0$ and
measurable linear-lower-bounded $Y_0$, `hopfColePotential ν Y0` is a classical viscous
Burgers–HJ solution on `(xl, xr) × (0, T)`. -/
theorem isClassicalViscousBurgersHJOn_hopfColePotential_rect {ν xl xr T : ℝ} (hν : 0 < ν)
    {Y0 : ℝ → ℝ} (hY0_meas : AEStronglyMeasurable Y0 volume)
    {A B : ℝ} (hY0_lb : ∀ y, -(A + B * |y|) ≤ Y0 y) :
    IsClassicalViscousBurgersHJOn ν
      (fun p ↦ hopfColePotential ν Y0 p.1 p.2) (Set.Ioo xl xr) (Set.Ioo 0 T) := by
  obtain ⟨hν', hsol⟩ := isClassicalViscousBurgersHJOn_hopfColePotential hν hY0_meas hY0_lb
  exact ⟨hν', fun x _ t ht ↦ hsol x trivial t ht.1⟩

/-- **End-to-end viscous Hopf–Cole construction from initial velocity $u_0$**: given continuous
globally bounded initial velocity $u_0$ ($|u_0(y)| \le B$) and viscosity $\nu > 0$, setting
$Y_0(x) = \int_0^x u_0(y)\,dy$ satisfies $Y_0(0) = 0$ and $Y_0'(x) = u_0(x)$, and yields a
classical viscous Burgers solution $u$ and classical viscous Burgers–HJ solution $Y$ on
$\mathbb{R} \times (0, \infty)$ with $\partial_x Y = u$. -/
theorem hopfCole_from_continuous_bounded_u0 {ν B : ℝ} (hν : 0 < ν) {u0 : ℝ → ℝ}
    (hu0 : Continuous u0) (hB : ∀ y, |u0 y| ≤ B) :
    let Y0 : ℝ → ℝ := viscousInitialPotential u0
    Y0 0 = 0 ∧
      (∀ x, HasDerivAt Y0 (u0 x) x) ∧
      TauCeti.PDE.IsClassicalViscousBurgersOn ν
        (flipXT (fun p ↦ hopfColeVelocity ν Y0 p.1 p.2)) Set.univ (Set.Ioi 0) ∧
      IsClassicalViscousBurgersHJOn ν
        (fun p ↦ hopfColePotential ν Y0 p.1 p.2) Set.univ (Set.Ioi 0) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
        partialX (fun p ↦ hopfColePotential ν Y0 p.1 p.2) x t = hopfColeVelocity ν Y0 x t) := by
  intro Y0
  obtain ⟨hY0_meas, hY0_lb⟩ := viscousInitialPotential_linear_lower_bound hu0 hB
  exact ⟨viscousInitialPotential_zero u0,
    fun x ↦ hasDerivAt_viscousInitialPotential hu0 x,
    isClassicalViscousBurgersOn_hopfColeVelocity hν hY0_meas hY0_lb,
    isClassicalViscousBurgersHJOn_hopfColePotential hν hY0_meas hY0_lb,
    fun x t ht ↦ partialX_hopfColePotential_eq_hopfColeVelocity hν ht hY0_meas hY0_lb x⟩

end BurgersAndHJ

end Papers.arxiv_2401_08814
