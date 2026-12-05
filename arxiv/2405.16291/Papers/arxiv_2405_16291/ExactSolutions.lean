module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2405_16291.BoundaryConditions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exact Analytical Wavepacket Solutions and Error Functionals

This module formalizes the exact analytical wavepacket families used to test transparent boundary
conditions for the two-dimensional free Schrödinger equation $i \partial_t u + \Delta u = 0$ on
a rectangular computational domain $\Omega_i$. All results are proved under standard Lean axioms.

## Main declarations

* **Schrödinger differential operators and symmetry principles**:
  `schrodingerOp1D`, `galileanPhase1D`, `galileanPhase2D`, `galileanBoost1D`,
  `schrodingerOp1D_galileanBoost1D`, `schrodingerOp2D_boostedProduct`,
  `schrodingerOp2D_superposition` (proving exact solutions of `schrodingerOp2D` from
  `Papers/arxiv_2405_16291/BoundaryConditions.lean`).
* **Chirped-Gaussian wavepackets**:
  `chirpedDenom`, `chirpedGaussian1D`, `chirpedGaussian2D`, `chirpedGaussianSuperposition`,
  `schrodingerOp1D_chirpedGaussian1D`, `schrodingerOp2D_chirpedGaussian2D`,
  `schrodingerOp2D_chirpedGaussianSuperposition`.
* **Hermite-Gaussian wavepackets**:
  `hgWidth`, `hgMu`, `hgTheta`, `hgNormFactor`, `hermiteGaussian1D`, `hermiteGaussian2D`,
  `hermiteGaussianSuperposition`, `hgMu_inv_eq_polar`, `schrodingerOp1D_hermiteGaussian1D`,
  `schrodingerOp2D_hermiteGaussian2D`, `schrodingerOp2D_hermiteGaussianSuperposition`.
  Benchmark parameter tables (`IIA`/`IIB`), relative domain energy `E_{Ωᵢ}(t)`, and `L²(Ωᵢ)`
  error metrics are formalized in `Papers/arxiv_2405_16291/BenchmarkMetrics.lean`.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 1, Equation `(1)`:
  free Schrödinger differential operator `schrodingerOp2D`.
* `fse2d_sq_lb_v1.tex`, Section 6.1.1, Equations `(92)`–`(94)`:
  Chirped-Gaussian wavepackets `chirpedGaussian1D`, `chirpedGaussian2D`, and
  `chirpedGaussianSuperposition`.
* `fse2d_sq_lb_v1.tex`, Section 6.1.2, Equations `(96)`–`(100)`:
  Hermite-Gaussian wavepackets `hermiteGaussian1D`, `hermiteGaussian2D`, and
  `hermiteGaussianSuperposition`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_16291

open Complex MeasureTheory Polynomial
open scoped ENNReal NNReal

/-! ### 1. Free Schrödinger Operators, Galilean Boosts, and Separation of Variables -/

/-- One-dimensional free Schrödinger residual `(i ∂_t + ∂_x²) f` evaluated at `(x, t)`. -/
def schrodingerOp1D (f : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun τ ↦ f x τ) t + deriv (fun y ↦ deriv (fun z ↦ f z t) y) x

/-- Explicit unfolding of `schrodingerOp1D`. -/
theorem schrodingerOp1D_def (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    schrodingerOp1D f x t =
      Complex.I * deriv (fun τ ↦ f x τ) t + deriv (fun y ↦ deriv (fun z ↦ f z t) y) x := rfl

/-- Evaluation rule for `schrodingerOp1D`. -/
@[simp, grind =]
theorem schrodingerOp1D_apply (f : ℝ → ℝ → ℂ) (x t : ℝ) :
    schrodingerOp1D f x t =
      Complex.I * deriv (fun τ ↦ f x τ) t + deriv (fun y ↦ deriv (fun z ↦ f z t) y) x := rfl

/-- One-dimensional Galilean plane-wave phase factor `exp(i c x / 2 - i c² t / 4)`. -/
def galileanPhase1D (c x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (1 / 2 : ℂ) * (c : ℂ) * (x : ℂ) -
    Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2 * (t : ℂ))

/-- Explicit unfolding of `galileanPhase1D`. -/
theorem galileanPhase1D_def (c x t : ℝ) :
    galileanPhase1D c x t =
      Complex.exp (Complex.I * (1 / 2 : ℂ) * (c : ℂ) * (x : ℂ) -
        Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2 * (t : ℂ)) := rfl

/-- Evaluation at `t = 0` of `galileanPhase1D`. -/
@[simp, grind =]
theorem galileanPhase1D_zero (c x : ℝ) :
    galileanPhase1D c x 0 = Complex.exp (Complex.I * (1 / 2 : ℂ) * (c : ℂ) * (x : ℂ)) := by
  simp [galileanPhase1D]

/-- Nonvanishing of `galileanPhase1D`. -/
theorem galileanPhase1D_ne_zero (c x t : ℝ) : galileanPhase1D c x t ≠ 0 :=
  Complex.exp_ne_zero _

/-- Two-dimensional Galilean plane-wave phase factor
`exp(+i (1/2) (c · x) - i (1/4) (c · c) t)`. -/
def galileanPhase2D (c x : ℝ × ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (1 / 2 : ℂ) * ((c.1 * x.1 + c.2 * x.2 : ℝ) : ℂ) -
    Complex.I * (1 / 4 : ℂ) * ((c.1 * c.1 + c.2 * c.2 : ℝ) : ℂ) * (t : ℂ))

/-- Explicit unfolding of `galileanPhase2D`. -/
theorem galileanPhase2D_def (c x : ℝ × ℝ) (t : ℝ) :
    galileanPhase2D c x t =
      Complex.exp (Complex.I * (1 / 2 : ℂ) * ((c.1 * x.1 + c.2 * x.2 : ℝ) : ℂ) -
        Complex.I * (1 / 4 : ℂ) * ((c.1 * c.1 + c.2 * c.2 : ℝ) : ℂ) * (t : ℂ)) := rfl

/-- Evaluation at `t = 0` of `galileanPhase2D`. -/
@[simp, grind =]
theorem galileanPhase2D_zero (c x : ℝ × ℝ) :
    galileanPhase2D c x 0 =
      Complex.exp (Complex.I * (1 / 2 : ℂ) * ((c.1 * x.1 + c.2 * x.2 : ℝ) : ℂ)) := by
  simp [galileanPhase2D]

/-- Nonvanishing of `galileanPhase2D`. -/
theorem galileanPhase2D_ne_zero (c x : ℝ × ℝ) (t : ℝ) : galileanPhase2D c x t ≠ 0 :=
  Complex.exp_ne_zero _

/-- The two-dimensional Galilean phase factors into the product of the one-dimensional phases. -/
theorem galileanPhase2D_eq_mul (c x : ℝ × ℝ) (t : ℝ) :
    galileanPhase2D c x t = galileanPhase1D c.1 x.1 t * galileanPhase1D c.2 x.2 t := by
  rw [galileanPhase2D, galileanPhase1D, galileanPhase1D, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- One-dimensional Galilean boost of a profile `f` with drift velocity `c`:
`g(x, t) = f(x - c t, t) exp(i c x / 2 - i c² t / 4)`. -/
def galileanBoost1D (f : ℝ → ℝ → ℂ) (c x t : ℝ) : ℂ :=
  f (x - c * t) t * galileanPhase1D c x t

/-- Explicit unfolding of `galileanBoost1D`. -/
theorem galileanBoost1D_def (f : ℝ → ℝ → ℂ) (c x t : ℝ) :
    galileanBoost1D f c x t = f (x - c * t) t * galileanPhase1D c x t := rfl

/-- Evaluation rule for `galileanBoost1D`. -/
@[simp, grind =]
theorem galileanBoost1D_apply (f : ℝ → ℝ → ℂ) (c x t : ℝ) :
    galileanBoost1D f c x t = f (x - c * t) t * galileanPhase1D c x t := rfl

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal

private lemma hasDerivAt_galileanPhase1D_x (c x t : ℝ) :
    HasDerivAt (fun y ↦ galileanPhase1D c y t)
      ((Complex.I * (1 / 2 : ℂ) * (c : ℂ)) * galileanPhase1D c x t) x := by
  unfold galileanPhase1D
  have hlin : HasDerivAt (fun y : ℝ ↦
      Complex.I * (1 / 2 : ℂ) * (c : ℂ) * (y : ℂ) -
        Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2 * (t : ℂ))
      (Complex.I * (1 / 2 : ℂ) * (c : ℂ)) x := by
    simpa [mul_one] using
      (((hasDerivAt_ofReal x).const_mul (Complex.I * (1 / 2 : ℂ) * (c : ℂ))).sub_const
        (Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2 * (t : ℂ)))
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_galileanPhase1D_t (c x t : ℝ) :
    HasDerivAt (fun τ ↦ galileanPhase1D c x τ)
      ((-Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2) * galileanPhase1D c x t) t := by
  unfold galileanPhase1D
  have hlin : HasDerivAt (fun τ : ℝ ↦
      Complex.I * (1 / 2 : ℂ) * (c : ℂ) * (x : ℂ) -
        Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2 * (τ : ℂ))
      (-Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2) t := by
    refine ((hasDerivAt_const t _).sub
      ((hasDerivAt_ofReal t).const_mul (Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2))).congr_deriv ?_
    ring
  simpa [mul_comm] using hlin.cexp

/-- Covariance of the one-dimensional free Schrödinger operator under a Galilean boost: if `f` is
jointly Fréchet-differentiable at `(x - c t, t)` and twice differentiable in space at `(x - c t, t)`
Then `(i ∂_t + ∂_x²) (galileanBoost1D f c) (x, t)` equals `schrodingerOp1D f (x - c t) t` multiplied
by `galileanPhase1D c x t`. -/
theorem schrodingerOp1D_galileanBoost1D {f : ℝ → ℝ → ℂ} (c x t : ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x - c * t, t))
    (hfx : ∀ y, DifferentiableAt ℝ (fun z ↦ f z t) y)
    (hfxx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f z t) y) (x - c * t)) :
    schrodingerOp1D (galileanBoost1D f c) x t =
      schrodingerOp1D f (x - c * t) t * galileanPhase1D c x t := by
  set x₀ := x - c * t
  set L := fderiv ℝ (Function.uncurry f) (x₀, t)
  have hF : HasFDerivAt (Function.uncurry f) L (x₀, t) := hf.hasFDerivAt
  have hfx₀ : HasDerivAt (fun z ↦ f z t) (L (1, 0)) x₀ := by
    simpa [Function.comp_def, Function.uncurry] using
      (HasFDerivAt.comp x₀ hF (hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ t)).hasDerivAt
  have hft₀ : HasDerivAt (fun τ ↦ f x₀ τ) (L (0, 1)) t := by
    simpa [Function.comp_def, Function.uncurry] using
      (HasFDerivAt.comp t hF (hasFDerivAt_prodMk_right (𝕜 := ℝ) x₀ t)).hasDerivAt
  have hshift_t : HasDerivAt (fun τ ↦ f (x - c * τ) τ) (-(c : ℂ) * L (1, 0) + L (0, 1)) t := by
    have hγ₁ : HasDerivAt (fun τ : ℝ ↦ x - c * τ) (-c) t := by
      simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)
    have hγ : HasFDerivAt (fun τ : ℝ ↦ (x - c * τ, τ))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-c)).prod (ContinuousLinearMap.id ℝ ℝ))
        t := hγ₁.hasFDerivAt.prodMk (hasFDerivAt_id t)
    have hcomp := (HasFDerivAt.comp (f := fun τ : ℝ ↦ (x - c * τ, τ)) t hF hγ).hasDerivAt
    refine (show HasDerivAt (fun τ ↦ f (x - c * τ) τ) _ t from hcomp).congr_deriv ?_
    have hvec : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-c)) 1, (1 : ℝ)) =
        (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    rw [hvec, L.map_add, L.map_smul, Complex.real_smul]; push_cast; ring
  have hgt : HasDerivAt (fun τ ↦ galileanBoost1D f c x τ)
      ((-(c : ℂ) * L (1, 0) + L (0, 1)) * galileanPhase1D c x t +
        f x₀ t * ((-Complex.I * (1 / 4 : ℂ) * (c : ℂ) ^ 2) * galileanPhase1D c x t)) t :=
    hshift_t.fun_mul (hasDerivAt_galileanPhase1D_t c x t)
  have hgx_all : ∀ y, HasDerivAt (fun z ↦ galileanBoost1D f c z t)
      ((deriv (fun z ↦ f z t) (y - c * t) +
        (Complex.I * (1 / 2 : ℂ) * (c : ℂ)) * f (y - c * t) t) * galileanPhase1D c y t) y := by
    intro y
    have hsub : HasDerivAt (fun z : ℝ ↦ z - c * t) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (c * t)
    have hf_sub : HasDerivAt (fun z ↦ f (z - c * t) t) (deriv (fun z ↦ f z t) (y - c * t)) y := by
      simpa only [Function.comp_def, one_smul] using
        HasDerivAt.scomp y (hfx (y - c * t)).hasDerivAt hsub
    refine (hf_sub.fun_mul (hasDerivAt_galileanPhase1D_x c y t)).congr_deriv ?_; ring
  have hderiv_gx : (fun y ↦ deriv (fun z ↦ galileanBoost1D f c z t) y) = fun y ↦
      (deriv (fun z ↦ f z t) (y - c * t) +
        (Complex.I * (1 / 2 : ℂ) * (c : ℂ)) * f (y - c * t) t) * galileanPhase1D c y t := by
    ext y; exact (hgx_all y).deriv
  have hgxx : HasDerivAt (fun y ↦ deriv (fun z ↦ galileanBoost1D f c z t) y)
      (((deriv (fun y ↦ deriv (fun z ↦ f z t) y) x₀ +
          (Complex.I * (1 / 2 : ℂ) * (c : ℂ)) * L (1, 0)) * galileanPhase1D c x t) +
        (L (1, 0) + (Complex.I * (1 / 2 : ℂ) * (c : ℂ)) * f x₀ t) *
          ((Complex.I * (1 / 2 : ℂ) * (c : ℂ)) * galileanPhase1D c x t)) x := by
    rw [hderiv_gx]
    have hsub : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    have hfxx_sub : HasDerivAt (fun y ↦ deriv (fun z ↦ f z t) (y - c * t))
        (deriv (fun y ↦ deriv (fun z ↦ f z t) y) x₀) x := by
      simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp x hfxx.hasDerivAt hsub
    have hfx_sub : HasDerivAt (fun y ↦ f (y - c * t) t) (L (1, 0)) x := by
      simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp x hfx₀ hsub
    exact ((hfxx_sub.fun_add (hfx_sub.const_mul _)).fun_mul
      (hasDerivAt_galileanPhase1D_x c x t)).congr_deriv (by rw [hfx₀.deriv])
  rw [schrodingerOp1D, schrodingerOp1D, hgt.deriv, hgxx.deriv, hft₀.deriv]; ring

/-- Separation-of-variables and Galilean-boost theorem in two spatial dimensions: for two 1D
profiles `f₁, f₂`, the 2D boosted product
`u(x, t) = f₁(x₁ - c₁ t, t) f₂(x₂ - c₂ t, t) galileanPhase2D c x t`
satisfies `(i ∂_t + Δ) u = (g₂ (i ∂_t + ∂_{x₁}²) g₁ + g₁ (i ∂_t + ∂_{x₂}²) g₂)`, and hence solves
the 2D free Schrödinger equation whenever `f₁` and `f₂` solve the 1D free Schrödinger equation. -/
theorem schrodingerOp2D_boostedProduct {f₁ f₂ : ℝ → ℝ → ℂ} (c x : ℝ × ℝ) (t : ℝ)
    (hf₁ : DifferentiableAt ℝ (Function.uncurry f₁) (x.1 - c.1 * t, t))
    (hf₁x : ∀ y, DifferentiableAt ℝ (fun z ↦ f₁ z t) y)
    (hf₁xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f₁ z t) y) (x.1 - c.1 * t))
    (hf₂ : DifferentiableAt ℝ (Function.uncurry f₂) (x.2 - c.2 * t, t))
    (hf₂x : ∀ y, DifferentiableAt ℝ (fun z ↦ f₂ z t) y)
    (hf₂xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f₂ z t) y) (x.2 - c.2 * t)) :
    schrodingerOp2D
        (fun y τ ↦ f₁ (y.1 - c.1 * τ) τ * f₂ (y.2 - c.2 * τ) τ * galileanPhase2D c y τ) x t =
      (schrodingerOp1D f₁ (x.1 - c.1 * t) t * f₂ (x.2 - c.2 * t) t +
        f₁ (x.1 - c.1 * t) t * schrodingerOp1D f₂ (x.2 - c.2 * t) t) *
        galileanPhase2D c x t := by
  let g₁ := galileanBoost1D f₁ c.1
  let g₂ := galileanBoost1D f₂ c.2
  have hfact : ∀ y τ,
      f₁ (y.1 - c.1 * τ) τ * f₂ (y.2 - c.2 * τ) τ * galileanPhase2D c y τ =
        g₁ y.1 τ * g₂ y.2 τ := by
    intro y τ; rw [galileanPhase2D_eq_mul]; simp only [g₁, g₂, galileanBoost1D]; ring
  have hg₁_t : DifferentiableAt ℝ (fun τ ↦ g₁ x.1 τ) t := by
    have hγ₁ : DifferentiableAt ℝ (fun τ : ℝ ↦ x.1 - c.1 * τ) t :=
      (differentiableAt_const x.1).fun_sub (differentiableAt_fun_id.const_mul c.1)
    have hsub := DifferentiableAt.fun_comp' (f := fun τ : ℝ ↦ (x.1 - c.1 * τ, τ))
      (g := Function.uncurry f₁) (x := t) hf₁ (hγ₁.prodMk differentiableAt_fun_id)
    exact hsub.fun_mul (hasDerivAt_galileanPhase1D_t c.1 x.1 t).differentiableAt
  have hg₂_t : DifferentiableAt ℝ (fun τ ↦ g₂ x.2 τ) t := by
    have hγ₂ : DifferentiableAt ℝ (fun τ : ℝ ↦ x.2 - c.2 * τ) t :=
      (differentiableAt_const x.2).fun_sub (differentiableAt_fun_id.const_mul c.2)
    have hsub := DifferentiableAt.fun_comp' (f := fun τ : ℝ ↦ (x.2 - c.2 * τ, τ))
      (g := Function.uncurry f₂) (x := t) hf₂ (hγ₂.prodMk differentiableAt_fun_id)
    exact hsub.fun_mul (hasDerivAt_galileanPhase1D_t c.2 x.2 t).differentiableAt
  have hdt := deriv_fun_mul hg₁_t hg₂_t
  have hdx₁ : deriv (fun y₁ ↦ deriv (fun z₁ ↦ g₁ z₁ t * g₂ x.2 t) y₁) x.1 =
      deriv (fun y₁ ↦ deriv (fun z₁ ↦ g₁ z₁ t) y₁) x.1 * g₂ x.2 t := by
    have hi : (fun y₁ ↦ deriv (fun z₁ ↦ g₁ z₁ t * g₂ x.2 t) y₁) =
        fun y₁ ↦ deriv (fun z₁ ↦ g₁ z₁ t) y₁ * g₂ x.2 t := by
      ext y₁; exact deriv_mul_const_field (g₂ x.2 t)
    rw [hi, deriv_mul_const_field]
  have hdx₂ : deriv (fun y₂ ↦ deriv (fun z₂ ↦ g₁ x.1 t * g₂ z₂ t) y₂) x.2 =
      g₁ x.1 t * deriv (fun y₂ ↦ deriv (fun z₂ ↦ g₂ z₂ t) y₂) x.2 := by
    have hi : (fun y₂ ↦ deriv (fun z₂ ↦ g₁ x.1 t * g₂ z₂ t) y₂) =
        fun y₂ ↦ g₁ x.1 t * deriv (fun z₂ ↦ g₂ z₂ t) y₂ := by
      ext y₂; exact deriv_const_mul_field (g₁ x.1 t)
    rw [hi, deriv_const_mul_field]
  have h1 := schrodingerOp1D_galileanBoost1D c.1 x.1 t hf₁ hf₁x hf₁xx
  have h2 := schrodingerOp1D_galileanBoost1D c.2 x.2 t hf₂ hf₂x hf₂xx
  have hu_eq : (fun y τ ↦ f₁ (y.1 - c.1 * τ) τ * f₂ (y.2 - c.2 * τ) τ * galileanPhase2D c y τ) =
      fun y τ ↦ g₁ y.1 τ * g₂ y.2 τ := by ext y τ; exact hfact y τ
  rw [hu_eq, schrodingerOp2D_def, hdt, hdx₁, hdx₂]
  have hcomb :
      Complex.I * (deriv (fun τ ↦ g₁ x.1 τ) t * g₂ x.2 t + g₁ x.1 t * deriv (fun τ ↦ g₂ x.2 τ) t) +
        (deriv (fun y₁ ↦ deriv (fun z₁ ↦ g₁ z₁ t) y₁) x.1 * g₂ x.2 t +
          g₁ x.1 t * deriv (fun y₂ ↦ deriv (fun z₂ ↦ g₂ z₂ t) y₂) x.2) =
      schrodingerOp1D g₁ x.1 t * g₂ x.2 t + g₁ x.1 t * schrodingerOp1D g₂ x.2 t := by
    simp only [schrodingerOp1D]; ring
  rw [hcomb]; simp only [g₁, g₂] at h1 h2 ⊢
  rw [h1, h2, galileanPhase2D_eq_mul]; simp only [galileanBoost1D]; ring

/-- Linearity of the 2D free Schrödinger operator over scaled finite superpositions: if every mode
`u j` solves `(i ∂_t + Δ) (u j) = 0` at `(x, t)` and is differentiable in `t` and twice
differentiable in `x₁` and `x₂`, then `A₀ ∑_{j=1}^n u_j` also solves `(i ∂_t + Δ) u = 0` at
`(x, t)`. -/
theorem schrodingerOp2D_superposition {n : ℕ} (A₀ : ℂ) (u : Fin n → (ℝ × ℝ) → ℝ → ℂ)
    (x : ℝ × ℝ) (t : ℝ)
    (hut : ∀ j, DifferentiableAt ℝ (fun τ ↦ u j x τ) t)
    (hux₁ : ∀ j y₁, DifferentiableAt ℝ (fun z₁ ↦ u j (z₁, x.2) t) y₁)
    (hux₁x₁ : ∀ j, DifferentiableAt ℝ (fun y₁ ↦ deriv (fun z₁ ↦ u j (z₁, x.2) t) y₁) x.1)
    (hux₂ : ∀ j y₂, DifferentiableAt ℝ (fun z₂ ↦ u j (x.1, z₂) t) y₂)
    (hux₂x₂ : ∀ j, DifferentiableAt ℝ (fun y₂ ↦ deriv (fun z₂ ↦ u j (x.1, z₂) t) y₂) x.2)
    (hsol : ∀ j, schrodingerOp2D (u j) x t = 0) :
    schrodingerOp2D (fun y τ ↦ A₀ * ∑ j : Fin n, u j y τ) x t = 0 := by
  have hdt : deriv (fun τ ↦ A₀ * ∑ j : Fin n, u j x τ) t =
      A₀ * ∑ j : Fin n, deriv (fun τ ↦ u j x τ) t := by
    rw [deriv_const_mul_field, deriv_fun_sum (fun j _ ↦ hut j)]
  have hdx₁_1 : (fun y₁ ↦ deriv (fun z₁ ↦ A₀ * ∑ j : Fin n, u j (z₁, x.2) t) y₁) =
      fun y₁ ↦ A₀ * ∑ j : Fin n, deriv (fun z₁ ↦ u j (z₁, x.2) t) y₁ := by
    ext y₁; rw [deriv_const_mul_field, deriv_fun_sum (fun j _ ↦ hux₁ j y₁)]
  have hdx₁ : deriv (fun y₁ ↦ deriv (fun z₁ ↦ A₀ * ∑ j : Fin n, u j (z₁, x.2) t) y₁) x.1 =
      A₀ * ∑ j : Fin n, deriv (fun y₁ ↦ deriv (fun z₁ ↦ u j (z₁, x.2) t) y₁) x.1 := by
    rw [hdx₁_1, deriv_const_mul_field, deriv_fun_sum (fun j _ ↦ hux₁x₁ j)]
  have hdx₂_1 : (fun y₂ ↦ deriv (fun z₂ ↦ A₀ * ∑ j : Fin n, u j (x.1, z₂) t) y₂) =
      fun y₂ ↦ A₀ * ∑ j : Fin n, deriv (fun z₂ ↦ u j (x.1, z₂) t) y₂ := by
    ext y₂; rw [deriv_const_mul_field, deriv_fun_sum (fun j _ ↦ hux₂ j y₂)]
  have hdx₂ : deriv (fun y₂ ↦ deriv (fun z₂ ↦ A₀ * ∑ j : Fin n, u j (x.1, z₂) t) y₂) x.2 =
      A₀ * ∑ j : Fin n, deriv (fun y₂ ↦ deriv (fun z₂ ↦ u j (x.1, z₂) t) y₂) x.2 := by
    rw [hdx₂_1, deriv_const_mul_field, deriv_fun_sum (fun j _ ↦ hux₂x₂ j)]
  rw [schrodingerOp2D_def, hdt, hdx₁, hdx₂]
  have hsum :
      Complex.I * (A₀ * ∑ j : Fin n, deriv (fun τ ↦ u j x τ) t) +
        (A₀ * ∑ j : Fin n, deriv (fun y₁ ↦ deriv (fun z₁ ↦ u j (z₁, x.2) t) y₁) x.1 +
          A₀ * ∑ j : Fin n, deriv (fun y₂ ↦ deriv (fun z₂ ↦ u j (x.1, z₂) t) y₂) x.2) =
      A₀ * ∑ j : Fin n, schrodingerOp2D (u j) x t := by
    simp only [schrodingerOp2D_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ext j; ring
  rw [hsum, Finset.sum_eq_zero fun j _ ↦ hsol j, mul_zero]

/-! ### 2. 1D and 2D Chirped-Gaussian Wavepackets and Benchmark Profiles -/

/-- Complex dispersion denominator `1 + 4 i (a + i b) t` of the one-dimensional chirped-Gaussian
wavepacket. -/
def chirpedDenom (a b t : ℝ) : ℂ :=
  1 + 4 * Complex.I * ((a : ℂ) + Complex.I * (b : ℂ)) * (t : ℂ)

/-- Explicit unfolding of `chirpedDenom`. -/
theorem chirpedDenom_def (a b t : ℝ) :
    chirpedDenom a b t = 1 + 4 * Complex.I * ((a : ℂ) + Complex.I * (b : ℂ)) * (t : ℂ) := rfl

/-- Evaluation of `chirpedDenom` at `t = 0`. -/
@[simp, grind =]
theorem chirpedDenom_zero (a b : ℝ) : chirpedDenom a b 0 = 1 := by
  simp [chirpedDenom]

/-- Real and imaginary part decomposition `chirpedDenom a b t = (1 - 4 b t) + i (4 a t)`. -/
theorem chirpedDenom_eq_re_add_im (a b t : ℝ) :
    chirpedDenom a b t = ((1 - 4 * b * t : ℝ) : ℂ) + Complex.I * ((4 * a * t : ℝ) : ℂ) := by
  rw [chirpedDenom]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Real part of `chirpedDenom a b t`. -/
@[simp, grind =]
theorem chirpedDenom_re (a b t : ℝ) : (chirpedDenom a b t).re = 1 - 4 * b * t := by
  rw [chirpedDenom_eq_re_add_im]
  simp

/-- Imaginary part of `chirpedDenom a b t`. -/
@[simp, grind =]
theorem chirpedDenom_im (a b t : ℝ) : (chirpedDenom a b t).im = 4 * a * t := by
  rw [chirpedDenom_eq_re_add_im]
  simp

/-- For every `a > 0` and every `t ∈ ℝ`, `chirpedDenom a b t` lies in `Complex.slitPlane`:
at `t = 0` its real part is `1 > 0`, while for `t ≠ 0` its imaginary part `4 a t` is nonzero. -/
theorem chirpedDenom_mem_slitPlane {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    chirpedDenom a b t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, chirpedDenom_re, chirpedDenom_im]
  rcases eq_or_ne t 0 with rfl | ht
  · left; norm_num
  · right; exact mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') ht

/-- Nonvanishing of `chirpedDenom a b t` for `a > 0` and all `t ∈ ℝ`. -/
theorem chirpedDenom_ne_zero {a : ℝ} (ha : 0 < a) (b t : ℝ) : chirpedDenom a b t ≠ 0 :=
  Complex.slitPlane_ne_zero (chirpedDenom_mem_slitPlane ha b t)

/-- One-dimensional chirped-Gaussian wavepacket
`𝒢(x, t; a, b) = (1 + 4 i (a + i b) t)^{-1/2} exp(-(a + i b) x² / (1 + 4 i (a + i b) t))`. -/
def chirpedGaussian1D (a b x t : ℝ) : ℂ :=
  ((chirpedDenom a b t) ^ ((1 / 2 : ℝ) : ℂ))⁻¹ *
    Complex.exp (-(((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) * (x : ℂ) ^ 2)

/-- Explicit unfolding of `chirpedGaussian1D`. -/
theorem chirpedGaussian1D_def (a b x t : ℝ) :
    chirpedGaussian1D a b x t =
      ((chirpedDenom a b t) ^ ((1 / 2 : ℝ) : ℂ))⁻¹ *
        Complex.exp (-(((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) * (x : ℂ) ^ 2) := rfl

/-- Initial profile of `chirpedGaussian1D` at `t = 0`: `𝒢(x, 0; a, b) = exp(-(a + i b) x²)`. -/
@[simp, grind =]
theorem chirpedGaussian1D_zero (a b x : ℝ) :
    chirpedGaussian1D a b x 0 =
      Complex.exp (-((a : ℂ) + Complex.I * (b : ℂ)) * (x : ℂ) ^ 2) := by
  simp [chirpedGaussian1D]

/-- Nonvanishing of `chirpedGaussian1D` for `a > 0`. -/
theorem chirpedGaussian1D_ne_zero {a : ℝ} (ha : 0 < a) (b x t : ℝ) :
    chirpedGaussian1D a b x t ≠ 0 := by
  rw [chirpedGaussian1D]
  refine mul_ne_zero (inv_ne_zero ?_) (Complex.exp_ne_zero _)
  rw [Complex.cpow_ne_zero_iff]
  exact Or.inl (chirpedDenom_ne_zero ha b t)

private lemma hasDerivAt_chirpedDenom (a b t : ℝ) :
    HasDerivAt (fun τ ↦ chirpedDenom a b τ)
      (4 * Complex.I * ((a : ℂ) + Complex.I * (b : ℂ))) t := by
  unfold chirpedDenom
  have hmul := (hasDerivAt_ofReal t).const_mul (4 * Complex.I * ((a : ℂ) + Complex.I * (b : ℂ)))
  simpa [mul_one] using hmul.const_add (1 : ℂ)

private lemma hasDerivAt_chirpedGaussian1D_x (a b x t : ℝ) :
    HasDerivAt (fun z ↦ chirpedGaussian1D a b z t)
      ((-2 * (((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) * (x : ℂ)) *
        chirpedGaussian1D a b x t) x := by
  unfold chirpedGaussian1D
  set α : ℂ := ((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t
  set pref : ℂ := ((chirpedDenom a b t) ^ ((1 / 2 : ℝ) : ℂ))⁻¹
  have hsq : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    simpa using (hasDerivAt_ofReal x).fun_pow 2
  have hexp : HasDerivAt (fun z : ℝ ↦ Complex.exp (-α * (z : ℂ) ^ 2))
      (Complex.exp (-α * (x : ℂ) ^ 2) * (-α * (2 * (x : ℂ)))) x :=
    (hsq.const_mul (-α)).cexp
  refine (hexp.const_mul pref).congr_deriv ?_
  ring

private lemma differentiableAt_chirpedGaussian1D_uncurry {a : ℝ} (ha : 0 < a) (b x t : ℝ) :
    DifferentiableAt ℝ (Function.uncurry (chirpedGaussian1D a b)) (x, t) := by
  have hx : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (x, t) :=
    Complex.ofRealCLM.differentiableAt.comp (x, t) differentiableAt_fst
  have ht : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (x, t) :=
    Complex.ofRealCLM.differentiableAt.comp (x, t) differentiableAt_snd
  set α₀ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hD_holo : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + 4 * Complex.I * α₀ * z) (t : ℂ) := by
    fun_prop
  have hpref_holo : DifferentiableAt ℂ
      (fun z : ℂ ↦ ((1 + 4 * Complex.I * α₀ * z) ^ ((1 / 2 : ℝ) : ℂ))⁻¹) (t : ℂ) :=
    (hD_holo.cpow_const (chirpedDenom_mem_slitPlane ha b t)).inv
      (by rw [Complex.cpow_ne_zero_iff]; exact Or.inl (chirpedDenom_ne_zero ha b t))
  have hpref := DifferentiableAt.fun_comp' (f := fun p : ℝ × ℝ ↦ (p.2 : ℂ))
    (g := fun z : ℂ ↦ ((1 + 4 * Complex.I * α₀ * z) ^ ((1 / 2 : ℝ) : ℂ))⁻¹)
    (x := (x, t)) hpref_holo.real_of_complex ht
  have hquot1 : DifferentiableAt ℝ (fun τ : ℝ ↦ -α₀ / chirpedDenom a b τ) t :=
    (differentiableAt_const (-α₀)).fun_div
      (hasDerivAt_chirpedDenom a b t).differentiableAt (chirpedDenom_ne_zero ha b t)
  have hquot := DifferentiableAt.fun_comp' (f := Prod.snd)
    (g := fun τ : ℝ ↦ -α₀ / chirpedDenom a b τ) (x := (x, t)) hquot1 differentiableAt_snd
  have hexp_arg : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ -(α₀ / chirpedDenom a b p.2) * (p.1 : ℂ) ^ 2) (x, t) :=
    (hquot.fun_mul (hx.fun_pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [neg_div])
  exact hpref.fun_mul (DifferentiableAt.fun_comp' (g := Complex.exp) (x := (x, t))
    Complex.differentiableAt_exp hexp_arg)

/-- **1D Chirped-Gaussian Exact Solution Theorem.**
For every width parameter `a > 0`, chirp `b ∈ ℝ`, position `x ∈ ℝ`, and time `t ∈ ℝ` (in
particular for all `t ≥ 0`), `chirpedGaussian1D a b` solves the one-dimensional free Schrödinger
equation `i ∂_t 𝒢 + ∂_x² 𝒢 = 0`. -/
theorem schrodingerOp1D_chirpedGaussian1D {a : ℝ} (ha : 0 < a) (b x t : ℝ) :
    schrodingerOp1D (chirpedGaussian1D a b) x t = 0 := by
  set α₀ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  set D : ℂ := chirpedDenom a b t
  have hD_slit : D ∈ Complex.slitPlane := chirpedDenom_mem_slitPlane ha b t
  have hD_ne : D ≠ 0 := chirpedDenom_ne_zero ha b t
  have hD_holo :
      HasDerivAt (fun z : ℂ ↦ 1 + 4 * Complex.I * α₀ * z) (4 * Complex.I * α₀) (t : ℂ) := by
    simpa [mul_one] using
      ((hasDerivAt_id (t : ℂ)).const_mul (4 * Complex.I * α₀)).const_add (1 : ℂ)
  have hcpow_holo : HasDerivAt
      (fun z : ℂ ↦ (1 + 4 * Complex.I * α₀ * z) ^ (-((1 / 2 : ℝ) : ℂ)))
      ((-((1 / 2 : ℝ) : ℂ)) * D ^ (-((1 / 2 : ℝ) : ℂ) - 1) * (4 * Complex.I * α₀)) (t : ℂ) :=
    hD_holo.cpow_const hD_slit
  have hpref_eq : ∀ τ : ℝ, ((chirpedDenom a b τ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹ =
      (1 + 4 * Complex.I * α₀ * (τ : ℂ)) ^ (-((1 / 2 : ℝ) : ℂ)) := fun τ ↦ by
    rw [Complex.cpow_neg]; rfl
  have hcpow_sub : D ^ (-((1 / 2 : ℝ) : ℂ) - 1) = (D ^ ((1 / 2 : ℝ) : ℂ))⁻¹ / D := by
    rw [Complex.cpow_sub _ _ hD_ne, Complex.cpow_one, Complex.cpow_neg]
  have hpref_t : HasDerivAt (fun τ : ℝ ↦ ((chirpedDenom a b τ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹)
      ((-2 * Complex.I * (α₀ / D)) * (D ^ ((1 / 2 : ℝ) : ℂ))⁻¹) t := by
    have hc' : HasDerivAt (fun τ : ℝ ↦ ((chirpedDenom a b τ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹)
        ((-((1 / 2 : ℝ) : ℂ)) * D ^ (-((1 / 2 : ℝ) : ℂ) - 1) * (4 * Complex.I * α₀)) t := by
      simpa only [← hpref_eq] using hcpow_holo.comp_ofReal
    refine hc'.congr_deriv ?_; rw [hcpow_sub]; push_cast; ring
  have hquot_t : HasDerivAt (fun τ : ℝ ↦ -(α₀ / chirpedDenom a b τ) * (x : ℂ) ^ 2)
      (4 * Complex.I * (α₀ / D) ^ 2 * (x : ℂ) ^ 2) t := by
    have hdiv := (hasDerivAt_const t α₀).fun_div (hasDerivAt_chirpedDenom a b t) hD_ne
    refine ((hdiv.neg).mul_const ((x : ℂ) ^ 2)).congr_deriv ?_
    simp only [α₀, D]; field_simp [hD_ne]; ring
  have hG_t : HasDerivAt (fun τ ↦ chirpedGaussian1D a b x τ)
      ((-2 * Complex.I * (α₀ / D) + 4 * Complex.I * (α₀ / D) ^ 2 * (x : ℂ) ^ 2) *
        chirpedGaussian1D a b x t) t := by
    refine (hpref_t.fun_mul hquot_t.cexp).congr_deriv ?_
    simp only [chirpedGaussian1D, α₀, D]; ring
  have hderiv_x : (fun y : ℝ ↦ deriv (fun z ↦ chirpedGaussian1D a b z t) y) =
      fun y : ℝ ↦ (-2 * (α₀ / D) * (y : ℂ)) * chirpedGaussian1D a b y t := by
    ext y; exact (hasDerivAt_chirpedGaussian1D_x a b y t).deriv
  have hG_xx : HasDerivAt (fun y : ℝ ↦ deriv (fun z ↦ chirpedGaussian1D a b z t) y)
      ((-2 * (α₀ / D) + 4 * (α₀ / D) ^ 2 * (x : ℂ) ^ 2) * chirpedGaussian1D a b x t) x := by
    rw [hderiv_x]
    have hlin : HasDerivAt (fun y : ℝ ↦ -2 * (α₀ / D) * (y : ℂ)) (-2 * (α₀ / D)) x := by
      simpa [mul_one] using (hasDerivAt_ofReal x).const_mul (-2 * (α₀ / D))
    refine (hlin.fun_mul (hasDerivAt_chirpedGaussian1D_x a b x t)).congr_deriv ?_
    simp only [α₀, D]; ring
  rw [schrodingerOp1D, hG_t.deriv, hG_xx.deriv]; ring_nf; rw [Complex.I_sq]; ring

/-- Two-dimensional chirped-Gaussian wavepacket
`G(x, t; a, b, c) = 𝒢(x₁ - c₁ t, t; a₁, b₁) 𝒢(x₂ - c₂ t, t; a₂, b₂) exp(i c·x/2 - i |c|² t/4)`. -/
def chirpedGaussian2D (a b c x : ℝ × ℝ) (t : ℝ) : ℂ :=
  chirpedGaussian1D a.1 b.1 (x.1 - c.1 * t) t *
    chirpedGaussian1D a.2 b.2 (x.2 - c.2 * t) t *
    galileanPhase2D c x t

/-- Explicit unfolding of `chirpedGaussian2D`. -/
theorem chirpedGaussian2D_def (a b c x : ℝ × ℝ) (t : ℝ) :
    chirpedGaussian2D a b c x t =
      chirpedGaussian1D a.1 b.1 (x.1 - c.1 * t) t *
        chirpedGaussian1D a.2 b.2 (x.2 - c.2 * t) t *
        galileanPhase2D c x t := rfl

/-- Initial profile of `chirpedGaussian2D` at `t = 0`. -/
@[simp, grind =]
theorem chirpedGaussian2D_zero (a b c x : ℝ × ℝ) :
    chirpedGaussian2D a b c x 0 =
      chirpedGaussian1D a.1 b.1 x.1 0 * chirpedGaussian1D a.2 b.2 x.2 0 *
        galileanPhase2D c x 0 := by simp [chirpedGaussian2D]

/-- Nonvanishing of `chirpedGaussian2D` when `a.1 > 0` and `a.2 > 0`. -/
theorem chirpedGaussian2D_ne_zero {a : ℝ × ℝ} (ha₁ : 0 < a.1) (ha₂ : 0 < a.2)
    (b c x : ℝ × ℝ) (t : ℝ) :
    chirpedGaussian2D a b c x t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (chirpedGaussian1D_ne_zero ha₁ b.1 _ t)
    (chirpedGaussian1D_ne_zero ha₂ b.2 _ t)) (galileanPhase2D_ne_zero c x t)

private lemma differentiableAt_chirpedGaussian1D_deriv_x (a b x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ chirpedGaussian1D a b z t) y) x := by
  have hderiv_x : (fun y : ℝ ↦ deriv (fun z ↦ chirpedGaussian1D a b z t) y) =
      fun y : ℝ ↦ (-2 * (((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) * (y : ℂ)) *
        chirpedGaussian1D a b y t := by
    ext y; exact (hasDerivAt_chirpedGaussian1D_x a b y t).deriv
  rw [hderiv_x]
  exact ((hasDerivAt_ofReal x).differentiableAt.const_mul _).fun_mul
    (hasDerivAt_chirpedGaussian1D_x a b x t).differentiableAt

/-- **2D Chirped-Gaussian Exact Solution Theorem.**
Whenever `a.1 > 0` and `a.2 > 0`, `chirpedGaussian2D a b c` solves the two-dimensional free
Schrödinger equation `i ∂_t G + (∂_{x₁}² + ∂_{x₂}²) G = 0` for all `(x, t) ∈ ℝ² × ℝ` (and in
particular on `ℝ² × ℝ_+`). -/
theorem schrodingerOp2D_chirpedGaussian2D {a : ℝ × ℝ} (ha₁ : 0 < a.1) (ha₂ : 0 < a.2)
    (b c x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (chirpedGaussian2D a b c) x t = 0 := by
  have hboost := schrodingerOp2D_boostedProduct
    (f₁ := chirpedGaussian1D a.1 b.1) (f₂ := chirpedGaussian1D a.2 b.2) c x t
    (differentiableAt_chirpedGaussian1D_uncurry ha₁ b.1 _ t)
    (fun y ↦ (hasDerivAt_chirpedGaussian1D_x a.1 b.1 y t).differentiableAt)
    (differentiableAt_chirpedGaussian1D_deriv_x a.1 b.1 _ t)
    (differentiableAt_chirpedGaussian1D_uncurry ha₂ b.2 _ t)
    (fun y ↦ (hasDerivAt_chirpedGaussian1D_x a.2 b.2 y t).differentiableAt)
    (differentiableAt_chirpedGaussian1D_deriv_x a.2 b.2 _ t)
  change schrodingerOp2D
      (fun y τ ↦ chirpedGaussian1D a.1 b.1 (y.1 - c.1 * τ) τ *
        chirpedGaussian1D a.2 b.2 (y.2 - c.2 * τ) τ * galileanPhase2D c y τ) x t = 0
  rw [hboost, schrodingerOp1D_chirpedGaussian1D ha₁, schrodingerOp1D_chirpedGaussian1D ha₂]; ring

/-- Polar velocity vector `c_j = c₀ (cos θ_j, sin θ_j)` used in multi-wavepacket superpositions. -/
def polarVelocity (c₀ θ : ℝ) : ℝ × ℝ := (c₀ * Real.cos θ, c₀ * Real.sin θ)

/-- Explicit unfolding of `polarVelocity`. -/
theorem polarVelocity_def (c₀ θ : ℝ) :
    polarVelocity c₀ θ = (c₀ * Real.cos θ, c₀ * Real.sin θ) := rfl

/-- Squared Euclidean speed `c₁² + c₂² = c₀²` of `polarVelocity c₀ θ`. -/
@[simp, grind =]
theorem polarVelocity_normSq (c₀ θ : ℝ) :
    (polarVelocity c₀ θ).1 ^ 2 + (polarVelocity c₀ θ).2 ^ 2 = c₀ ^ 2 := by
  simp only [polarVelocity]; linear_combination (c₀ ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Multi-component 2D chirped-Gaussian superposition
`G(x, t; c₀, A₀; (a_j), (b_j), θ) = A₀ ∑_{j=1}^n G(x, t; a_j, b_j, c_j)` with
`c_j = c₀ (cos θ_j, sin θ_j)`. -/
def chirpedGaussianSuperposition {n : ℕ} (c₀ A₀ : ℝ)
    (a b : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  (A₀ : ℂ) * ∑ j : Fin n, chirpedGaussian2D (a j) (b j) (polarVelocity c₀ (θ j)) x t

/-- Explicit unfolding of `chirpedGaussianSuperposition`. -/
theorem chirpedGaussianSuperposition_def {n : ℕ} (c₀ A₀ : ℝ)
    (a b : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (x : ℝ × ℝ) (t : ℝ) :
    chirpedGaussianSuperposition c₀ A₀ a b θ x t =
      (A₀ : ℂ) * ∑ j : Fin n, chirpedGaussian2D (a j) (b j) (polarVelocity c₀ (θ j)) x t := rfl

private lemma differentiableAt_galileanBoost1D_x {f : ℝ → ℝ → ℂ} (c y t : ℝ)
    (hfx : ∀ z, DifferentiableAt ℝ (fun w ↦ f w t) z) :
    DifferentiableAt ℝ (fun z ↦ galileanBoost1D f c z t) y := by
  have hf_sub := DifferentiableAt.fun_comp' (f := fun z : ℝ ↦ z - c * t)
    (g := fun w ↦ f w t) (x := y) (hfx (y - c * t)) (differentiableAt_fun_id.sub_const (c * t))
  exact hf_sub.fun_mul (hasDerivAt_galileanPhase1D_x c y t).differentiableAt

private lemma differentiableAt_galileanBoost1D_deriv_x {f : ℝ → ℝ → ℂ} (c x t : ℝ)
    (hfx : ∀ z, DifferentiableAt ℝ (fun w ↦ f w t) z)
    (hfxx : DifferentiableAt ℝ (fun y ↦ deriv (fun w ↦ f w t) y) (x - c * t)) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ galileanBoost1D f c z t) y) x := by
  have hderiv_eq : (fun y ↦ deriv (fun z ↦ galileanBoost1D f c z t) y) = fun y ↦
      (deriv (fun z ↦ f z t) (y - c * t) +
        (Complex.I * (1 / 2 : ℂ) * (c : ℂ)) * f (y - c * t) t) * galileanPhase1D c y t := by
    ext y
    have hsub : HasDerivAt (fun z : ℝ ↦ z - c * t) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (c * t)
    have hf_sub : HasDerivAt (fun z ↦ f (z - c * t) t) (deriv (fun z ↦ f z t) (y - c * t)) y := by
      simpa only [Function.comp_def, one_smul] using
        HasDerivAt.scomp y (hfx (y - c * t)).hasDerivAt hsub
    exact ((hf_sub.fun_mul (hasDerivAt_galileanPhase1D_x c y t)).congr_deriv (by ring)).deriv
  rw [hderiv_eq]
  have hsub : DifferentiableAt ℝ (fun y : ℝ ↦ y - c * t) x :=
    differentiableAt_fun_id.sub_const (c * t)
  have hd1 := DifferentiableAt.fun_comp' (f := fun y : ℝ ↦ y - c * t)
    (g := fun y ↦ deriv (fun z ↦ f z t) y) (x := x) hfxx hsub
  have hd2 := DifferentiableAt.fun_comp' (f := fun y : ℝ ↦ y - c * t)
    (g := fun z ↦ f z t) (x := x) (hfx (x - c * t)) hsub
  exact (hd1.fun_add (hd2.const_mul (Complex.I * (1 / 2 : ℂ) * (c : ℂ)))).fun_mul
    (hasDerivAt_galileanPhase1D_x c x t).differentiableAt

private lemma schrodingerOp2D_boostedProductSuperposition {n : ℕ} (A₀ : ℂ)
    (f₁ f₂ : Fin n → ℝ → ℝ → ℂ) (c : Fin n → ℝ × ℝ) (x : ℝ × ℝ) (t : ℝ)
    (hf₁ : ∀ j, DifferentiableAt ℝ (Function.uncurry (f₁ j)) (x.1 - (c j).1 * t, t))
    (hf₁x : ∀ j y, DifferentiableAt ℝ (fun z ↦ f₁ j z t) y)
    (hf₁xx : ∀ j, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f₁ j z t) y) (x.1 - (c j).1 * t))
    (hf₂ : ∀ j, DifferentiableAt ℝ (Function.uncurry (f₂ j)) (x.2 - (c j).2 * t, t))
    (hf₂x : ∀ j y, DifferentiableAt ℝ (fun z ↦ f₂ j z t) y)
    (hf₂xx : ∀ j, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f₂ j z t) y) (x.2 - (c j).2 * t))
    (hsol₁ : ∀ j, schrodingerOp1D (f₁ j) (x.1 - (c j).1 * t) t = 0)
    (hsol₂ : ∀ j, schrodingerOp1D (f₂ j) (x.2 - (c j).2 * t) t = 0) :
    schrodingerOp2D (fun y τ ↦ A₀ * ∑ j : Fin n,
      f₁ j (y.1 - (c j).1 * τ) τ * f₂ j (y.2 - (c j).2 * τ) τ * galileanPhase2D (c j) y τ) x t =
        0 := by
  let u : Fin n → (ℝ × ℝ) → ℝ → ℂ := fun j y τ ↦
    f₁ j (y.1 - (c j).1 * τ) τ * f₂ j (y.2 - (c j).2 * τ) τ * galileanPhase2D (c j) y τ
  have hfact : ∀ j y τ, u j y τ =
      galileanBoost1D (f₁ j) (c j).1 y.1 τ * galileanBoost1D (f₂ j) (c j).2 y.2 τ := by
    intro j y τ; simp only [u, galileanPhase2D_eq_mul, galileanBoost1D]; ring
  refine schrodingerOp2D_superposition A₀ u x t (fun j ↦ ?_) (fun j y₁ ↦ ?_) (fun j ↦ ?_)
    (fun j y₂ ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
  · have hs₁ := DifferentiableAt.fun_comp' (f := fun τ : ℝ ↦ (x.1 - (c j).1 * τ, τ))
      (g := Function.uncurry (f₁ j)) (x := t) (hf₁ j)
      (((differentiableAt_const x.1).fun_sub (differentiableAt_fun_id.const_mul (c j).1)).prodMk
        differentiableAt_fun_id)
    have hs₂ := DifferentiableAt.fun_comp' (f := fun τ : ℝ ↦ (x.2 - (c j).2 * τ, τ))
      (g := Function.uncurry (f₂ j)) (x := t) (hf₂ j)
      (((differentiableAt_const x.2).fun_sub (differentiableAt_fun_id.const_mul (c j).2)).prodMk
        differentiableAt_fun_id)
    have hph : DifferentiableAt ℝ (fun τ ↦ galileanPhase2D (c j) x τ) t := by
      have heq : (fun τ ↦ galileanPhase2D (c j) x τ) =
          fun τ ↦ galileanPhase1D (c j).1 x.1 τ * galileanPhase1D (c j).2 x.2 τ := by
        ext τ; exact galileanPhase2D_eq_mul (c j) x τ
      rw [heq]
      exact (hasDerivAt_galileanPhase1D_t (c j).1 x.1 t).differentiableAt.fun_mul
        (hasDerivAt_galileanPhase1D_t (c j).2 x.2 t).differentiableAt
    exact (hs₁.fun_mul hs₂).fun_mul hph
  · have heq : (fun z₁ ↦ u j (z₁, x.2) t) = fun z₁ ↦
        galileanBoost1D (f₁ j) (c j).1 z₁ t * galileanBoost1D (f₂ j) (c j).2 x.2 t := by
      ext z₁; exact hfact j (z₁, x.2) t
    rw [heq]; exact (differentiableAt_galileanBoost1D_x (c j).1 y₁ t (hf₁x j)).mul_const _
  · have heq : (fun y₁ ↦ deriv (fun z₁ ↦ u j (z₁, x.2) t) y₁) = fun y₁ ↦
        deriv (fun z₁ ↦ galileanBoost1D (f₁ j) (c j).1 z₁ t) y₁ *
          galileanBoost1D (f₂ j) (c j).2 x.2 t := by
      ext y₁
      have hi : (fun z₁ ↦ u j (z₁, x.2) t) = fun z₁ ↦
          galileanBoost1D (f₁ j) (c j).1 z₁ t * galileanBoost1D (f₂ j) (c j).2 x.2 t := by
        ext z₁; exact hfact j (z₁, x.2) t
      rw [hi, deriv_mul_const_field]
    rw [heq]
    exact (differentiableAt_galileanBoost1D_deriv_x (c j).1 x.1 t (hf₁x j) (hf₁xx j)).mul_const _
  · have heq : (fun z₂ ↦ u j (x.1, z₂) t) = fun z₂ ↦
        galileanBoost1D (f₁ j) (c j).1 x.1 t * galileanBoost1D (f₂ j) (c j).2 z₂ t := by
      ext z₂; exact hfact j (x.1, z₂) t
    rw [heq]; exact (differentiableAt_galileanBoost1D_x (c j).2 y₂ t (hf₂x j)).const_mul _
  · have heq : (fun y₂ ↦ deriv (fun z₂ ↦ u j (x.1, z₂) t) y₂) = fun y₂ ↦
        galileanBoost1D (f₁ j) (c j).1 x.1 t *
          deriv (fun z₂ ↦ galileanBoost1D (f₂ j) (c j).2 z₂ t) y₂ := by
      ext y₂
      have hi : (fun z₂ ↦ u j (x.1, z₂) t) = fun z₂ ↦
          galileanBoost1D (f₁ j) (c j).1 x.1 t * galileanBoost1D (f₂ j) (c j).2 z₂ t := by
        ext z₂; exact hfact j (x.1, z₂) t
      rw [hi, deriv_const_mul_field]
    rw [heq]
    exact (differentiableAt_galileanBoost1D_deriv_x (c j).2 x.2 t (hf₂x j) (hf₂xx j)).const_mul _
  · have hb := schrodingerOp2D_boostedProduct (f₁ := f₁ j) (f₂ := f₂ j) (c j) x t
      (hf₁ j) (hf₁x j) (hf₁xx j) (hf₂ j) (hf₂x j) (hf₂xx j)
    change schrodingerOp2D
      (fun y τ ↦ f₁ j (y.1 - (c j).1 * τ) τ * f₂ j (y.2 - (c j).2 * τ) τ *
        galileanPhase2D (c j) y τ) x t = 0
    rw [hb, hsol₁ j, hsol₂ j]; ring

/-- **2D Chirped-Gaussian Superposition Exact Solution Theorem.**
For any `n : ℕ`, speed `c₀ ∈ ℝ`, amplitude `A₀ ∈ ℝ`, angles `θ : Fin n → ℝ`, chirps
`b : Fin n → ℝ × ℝ`, and positive width pairs `a : Fin n → ℝ × ℝ` satisfying
`0 < (a j).1 ∧ 0 < (a j).2` for all `j`, `chirpedGaussianSuperposition c₀ A₀ a b θ` solves
the two-dimensional free Schrödinger equation `i ∂_t G + Δ G = 0` on `ℝ² × ℝ`. -/
theorem schrodingerOp2D_chirpedGaussianSuperposition {n : ℕ} (c₀ A₀ : ℝ)
    (a b : Fin n → ℝ × ℝ) (θ : Fin n → ℝ)
    (ha : ∀ j, 0 < (a j).1 ∧ 0 < (a j).2) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (chirpedGaussianSuperposition c₀ A₀ a b θ) x t = 0 :=
  schrodingerOp2D_boostedProductSuperposition (A₀ : ℂ)
    (fun j ↦ chirpedGaussian1D (a j).1 (b j).1) (fun j ↦ chirpedGaussian1D (a j).2 (b j).2)
    (fun j ↦ polarVelocity c₀ (θ j)) x t
    (fun j ↦ differentiableAt_chirpedGaussian1D_uncurry (ha j).1 (b j).1 _ t)
    (fun j y ↦ (hasDerivAt_chirpedGaussian1D_x (a j).1 (b j).1 y t).differentiableAt)
    (fun j ↦ differentiableAt_chirpedGaussian1D_deriv_x (a j).1 (b j).1 _ t)
    (fun j ↦ differentiableAt_chirpedGaussian1D_uncurry (ha j).2 (b j).2 _ t)
    (fun j y ↦ (hasDerivAt_chirpedGaussian1D_x (a j).2 (b j).2 y t).differentiableAt)
    (fun j ↦ differentiableAt_chirpedGaussian1D_deriv_x (a j).2 (b j).2 _ t)
    (fun j ↦ schrodingerOp1D_chirpedGaussian1D (ha j).1 (b j).1 _ t)
    (fun j ↦ schrodingerOp1D_chirpedGaussian1D (ha j).2 (b j).2 _ t)

/-! ### 3. 1D and 2D Hermite-Gaussian Wavepackets -/

namespace Polynomial

/-- Physicists' Hermite polynomials `H_n ∈ ℤ[X]`, defined by `H_0 = 1` and
`H_{n+1} = 2 X H_n - H_n'`. -/
def physicistsHermite : ℕ → _root_.Polynomial ℤ
  | 0 => 1
  | n + 1 =>
    2 * _root_.Polynomial.X * physicistsHermite n -
      _root_.Polynomial.derivative (physicistsHermite n)

theorem aeval_physicistsHermite_zero {R : Type*} [CommRing R] (x : R) :
    _root_.Polynomial.aeval x (physicistsHermite 0) = 1 := by
  simp [physicistsHermite]

theorem aeval_physicistsHermite_one {R : Type*} [CommRing R] (x : R) :
    _root_.Polynomial.aeval x (physicistsHermite 1) = 2 * x := by
  simp [physicistsHermite, map_ofNat]

theorem derivative_physicistsHermite_succ (n : ℕ) :
    _root_.Polynomial.derivative (physicistsHermite (n + 1)) =
      (2 * ((n : ℤ) + 1)) • physicistsHermite n := by
  induction n with
  | zero =>
    simp [physicistsHermite, _root_.Polynomial.derivative_mul]
  | succ n ih =>
    rw [physicistsHermite, _root_.Polynomial.derivative_sub, _root_.Polynomial.derivative_mul, ih,
      _root_.Polynomial.derivative_smul]
    simp only [_root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_ofNat, zero_mul,
      _root_.Polynomial.derivative_X, mul_one, zero_add, zsmul_eq_mul, physicistsHermite]
    push_cast
    ring

theorem aeval_physicistsHermite_succ {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    _root_.Polynomial.aeval x (physicistsHermite (n + 1)) =
      2 * x * _root_.Polynomial.aeval x (physicistsHermite n) -
        2 * (n : R) * _root_.Polynomial.aeval x (physicistsHermite (n - 1)) := by
  cases n with
  | zero =>
    simp [physicistsHermite, map_ofNat]
  | succ k =>
    rw [physicistsHermite, map_sub, map_mul, map_mul, map_ofNat, _root_.Polynomial.aeval_X,
      derivative_physicistsHermite_succ, map_zsmul, zsmul_eq_mul]
    simp only [Nat.add_sub_cancel, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one]

theorem aeval_physicistsHermite_ode {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    _root_.Polynomial.aeval x (_root_.Polynomial.derivative^[2] (physicistsHermite m)) -
      2 * x * _root_.Polynomial.aeval x (_root_.Polynomial.derivative (physicistsHermite m)) +
      2 * (m : R) * _root_.Polynomial.aeval x (physicistsHermite m) = 0 := by
  cases m with
  | zero =>
    simp [physicistsHermite]
  | succ k =>
    rw [Function.iterate_succ_apply', Function.iterate_one, derivative_physicistsHermite_succ,
      _root_.Polynomial.derivative_smul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      physicistsHermite, map_sub, map_mul, map_mul, map_ofNat, _root_.Polynomial.aeval_X]
    push_cast
    ring

end Polynomial

/-- Dimensionless dispersion width `w(t) = √(1 + (4 a t)²)` of the 1D Hermite-Gaussian profile. -/
def hgWidth (a t : ℝ) : ℝ := Real.sqrt (1 + (4 * a * t) ^ 2)

/-- Explicit unfolding of `hgWidth`. -/
theorem hgWidth_def (a t : ℝ) : hgWidth a t = Real.sqrt (1 + (4 * a * t) ^ 2) := rfl

/-- Evaluation of `hgWidth` at `t = 0`. -/
@[simp, grind =]
theorem hgWidth_zero (a : ℝ) : hgWidth a 0 = 1 := by simp [hgWidth]

/-- Strict positivity `0 < hgWidth a t`. -/
theorem hgWidth_pos (a t : ℝ) : 0 < hgWidth a t := Real.sqrt_pos.mpr (by positivity)

/-- Square of `hgWidth`: `(hgWidth a t)² = 1 + (4 a t)²`. -/
@[simp, grind =]
theorem sq_hgWidth (a t : ℝ) : hgWidth a t ^ 2 = 1 + (4 * a * t) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Complex Gaussian curvature parameter `μ(t) = (1 / a + i 4 t)⁻¹` of the 1D Hermite-Gaussian
profile. -/
def hgMu (a t : ℝ) : ℂ := ((1 / (a : ℂ)) + Complex.I * 4 * (t : ℂ))⁻¹

/-- Explicit unfolding of `hgMu`. -/
theorem hgMu_def (a t : ℝ) : hgMu a t = ((1 / (a : ℂ)) + Complex.I * 4 * (t : ℂ))⁻¹ := rfl

/-- Evaluation of `hgMu` at `t = 0`: `hgMu a 0 = a`. -/
@[simp, grind =]
theorem hgMu_zero (a : ℝ) : hgMu a 0 = (a : ℂ) := by simp [hgMu]

/-- Gouy phase `θ(t) = arctan(4 a t)` of the 1D Hermite-Gaussian profile. -/
def hgTheta (a t : ℝ) : ℝ := Real.arctan (4 * a * t)

/-- Explicit unfolding of `hgTheta`. -/
theorem hgTheta_def (a t : ℝ) : hgTheta a t = Real.arctan (4 * a * t) := rfl

/-- Evaluation of `hgTheta` at `t = 0`. -/
@[simp, grind =]
theorem hgTheta_zero (a : ℝ) : hgTheta a 0 = 0 := by simp [hgTheta]

/-- Polar identity `1 / a + i 4 t = (w(t) / a) exp(i θ(t))` for `a > 0`. -/
theorem hgMu_inv_eq_polar {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (1 / (a : ℂ)) + Complex.I * 4 * (t : ℂ) =
      ((hgWidth a t / a : ℝ) : ℂ) * Complex.exp (Complex.I * (hgTheta a t : ℂ)) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hw_ne : (hgWidth a t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgWidth_pos a t).ne'
  rw [show Complex.I * (hgTheta a t : ℂ) = (hgTheta a t : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hgTheta,
    Real.cos_arctan, Real.sin_arctan, ← hgWidth]
  push_cast
  field_simp [ha_ne, hw_ne]

/-- Algebraic ratio `hgMu a t / a = (1 + i 4 a t)⁻¹` for `a ≠ 0`. -/
theorem hgMu_div_eq {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    hgMu a t / (a : ℂ) = (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ))⁻¹ := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h1 : (1 / (a : ℂ)) + Complex.I * 4 * (t : ℂ) =
      (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ)) / (a : ℂ) := by field_simp [ha_ne]
  rw [hgMu, h1, inv_div, div_div_cancel_left₀ ha_ne]

/-- Normalization factor `γ_m = √(2^m m! √π (2a)^{-1/2})` of the `m`-th 1D Hermite-Gaussian
mode. -/
def hgNormFactor (m : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.sqrt Real.pi * (2 * a) ^ (-(1 / 2 : ℝ)))

/-- Explicit unfolding of `hgNormFactor`. -/
theorem hgNormFactor_def (m : ℕ) (a : ℝ) :
    hgNormFactor m a =
      Real.sqrt ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.sqrt Real.pi *
        (2 * a) ^ (-(1 / 2 : ℝ))) := rfl

/-- Exact square identity `γ_m² = 2^m (m!) √π (2a)^{-1/2}` for `a ≥ 0`. -/
theorem sq_hgNormFactor (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    hgNormFactor m a ^ 2 =
      (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.sqrt Real.pi * (2 * a) ^ (-(1 / 2 : ℝ)) :=
  Real.sq_sqrt (by positivity)

/-- Strict positivity `0 < hgNormFactor m a` for `a > 0`. -/
theorem hgNormFactor_pos (m : ℕ) {a : ℝ} (ha : 0 < a) : 0 < hgNormFactor m a := by
  rw [hgNormFactor, Real.sqrt_pos]
  have hm : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have ha2 : 0 < (2 * a) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  positivity

/-- One-dimensional normalized Hermite-Gaussian wavepacket of mode `m ∈ ℕ`:
`𝒢_m(x, t; a) = γ_m⁻¹ H_m(√(2a) x / w(t)) √(μ(t)/a) exp(-μ(t) x² - i m θ(t))`. -/
def hermiteGaussian1D (m : ℕ) (a x t : ℝ) : ℂ :=
  ((hgNormFactor m a : ℂ))⁻¹ *
    ((Polynomial.aeval (Real.sqrt (2 * a) * x / hgWidth a t)
      (Polynomial.physicistsHermite m) : ℝ) : ℂ) *
    ((hgMu a t / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) *
    Complex.exp (-hgMu a t * (x : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ))

/-- Explicit unfolding of `hermiteGaussian1D`. -/
theorem hermiteGaussian1D_def (m : ℕ) (a x t : ℝ) :
    hermiteGaussian1D m a x t =
      ((hgNormFactor m a : ℂ))⁻¹ *
        ((Polynomial.aeval (Real.sqrt (2 * a) * x / hgWidth a t)
          (Polynomial.physicistsHermite m) : ℝ) : ℂ) *
        ((hgMu a t / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) *
        Complex.exp (-hgMu a t * (x : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ)) := rfl

/-- Initial profile of `hermiteGaussian1D` at `t = 0` for `a > 0`:
`𝒢_m(x, 0; a) = γ_m⁻¹ H_m(√(2a) x) exp(-a x²)`. -/
theorem hermiteGaussian1D_zero (m : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    hermiteGaussian1D m a x 0 =
      ((hgNormFactor m a : ℂ))⁻¹ *
        ((Polynomial.aeval (Real.sqrt (2 * a) * x) (Polynomial.physicistsHermite m) : ℝ) : ℂ) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp [hermiteGaussian1D, div_self ha_ne]

/-- Physicists' Hermite three-term recurrence and derivative identities used in evaluating
`hermiteGaussian1D`: `H_0(x) = 1`, `H_1(x) = 2x`, `H_{n+1}(x) = 2x H_n(x) - 2n H_{n-1}(x)`, and
`H'_{n+1}(x) = 2(n + 1) H_n(x)`. -/
theorem physicistsHermite_recurrence_and_deriv (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.physicistsHermite 0) = 1 ∧
      Polynomial.aeval x (Polynomial.physicistsHermite 1) = 2 * x ∧
      Polynomial.aeval x (Polynomial.physicistsHermite (n + 1)) =
        2 * x * Polynomial.aeval x (Polynomial.physicistsHermite n) -
          2 * (n : ℝ) * Polynomial.aeval x (Polynomial.physicistsHermite (n - 1)) ∧
      Polynomial.aeval x (Polynomial.derivative (Polynomial.physicistsHermite (n + 1))) =
        2 * ((n : ℝ) + 1) * Polynomial.aeval x (Polynomial.physicistsHermite n) := by
  refine ⟨Polynomial.aeval_physicistsHermite_zero x,
    Polynomial.aeval_physicistsHermite_one x,
    Polynomial.aeval_physicistsHermite_succ n x, ?_⟩
  rw [Polynomial.derivative_physicistsHermite_succ, map_zsmul, zsmul_eq_mul]
  push_cast; rfl

private lemma hgRatio_mem_slitPlane {a : ℝ} (ha : 0 < a) (t : ℝ) :
    hgMu a t / (a : ℂ) ∈ Complex.slitPlane := by
  rw [hgMu_div_eq ha.ne', Complex.mem_slitPlane_iff]
  left
  have hre : ((1 + Complex.I * 4 * (a : ℂ) * (t : ℂ))⁻¹).re =
      1 / Complex.normSq (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ)) := by
    rw [Complex.inv_re]
    have h1 : (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ)).re = 1 := by
      rw [show 1 + Complex.I * 4 * (a : ℂ) * (t : ℂ) =
        (1 : ℂ) + ((4 * a * t : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
    rw [h1]
  rw [hre]
  refine div_pos zero_lt_one (Complex.normSq_pos.mpr ?_)
  intro h0
  have h1 := congrArg Complex.re h0
  rw [show 1 + Complex.I * 4 * (a : ℂ) * (t : ℂ) =
    (1 : ℂ) + ((4 * a * t : ℝ) : ℂ) * Complex.I by push_cast; ring] at h1
  simp at h1

private lemma hasDerivAt_hgWidth (a t : ℝ) :
    HasDerivAt (fun τ ↦ hgWidth a τ) (16 * a ^ 2 * t / hgWidth a t) t := by
  unfold hgWidth
  have hlin : HasDerivAt (fun τ : ℝ ↦ 4 * a * τ) (4 * a) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (4 * a)
  have hsq : HasDerivAt (fun τ : ℝ ↦ 1 + (4 * a * τ) ^ 2) (32 * a ^ 2 * t) t := by
    refine ((hlin.fun_pow 2).const_add 1).congr_deriv ?_; ring
  have hpos : (1 + (4 * a * t) ^ 2 : ℝ) ≠ 0 := by positivity
  refine (HasDerivAt.sqrt hsq hpos).congr_deriv ?_
  change (32 * a ^ 2 * t) / (2 * hgWidth a t) = 16 * a ^ 2 * t / hgWidth a t
  ring

private lemma hasDerivAt_hgTheta (a t : ℝ) :
    HasDerivAt (fun τ ↦ hgTheta a τ) (4 * a / hgWidth a t ^ 2) t := by
  unfold hgTheta
  have hlin : HasDerivAt (fun τ : ℝ ↦ 4 * a * τ) (4 * a) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (4 * a)
  have harc := (Real.hasDerivAt_arctan (4 * a * t)).comp t hlin
  refine (show HasDerivAt (fun τ ↦ Real.arctan (4 * a * τ)) _ t from harc).congr_deriv ?_
  rw [sq_hgWidth]; ring

private lemma hasDerivAt_hgMu {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun τ ↦ hgMu a τ) (-4 * Complex.I * hgMu a t ^ 2) t := by
  have hne : (1 / (a : ℂ)) + Complex.I * 4 * (t : ℂ) ≠ 0 := by
    rw [hgMu_inv_eq_polar ha]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (hgWidth_pos a t) ha).ne')
      (Complex.exp_ne_zero _)
  have hlin : HasDerivAt (fun τ : ℝ ↦ (1 / (a : ℂ)) + Complex.I * 4 * (τ : ℂ))
      (4 * Complex.I) t := by
    have hm := (hasDerivAt_ofReal t).const_mul (Complex.I * 4)
    refine (hm.const_add (1 / (a : ℂ))).congr_deriv ?_; ring
  have hinv := hlin.fun_inv hne
  refine (show HasDerivAt (fun τ ↦ hgMu a τ) _ t from hinv).congr_deriv ?_
  change -((4 : ℂ) * Complex.I) / ((1 / (a : ℂ)) + Complex.I * 4 * (t : ℂ)) ^ 2 =
    -4 * Complex.I * hgMu a t ^ 2
  rw [hgMu]
  field_simp [hne]

private lemma hasDerivAt_hermiteGaussian1D_x (m : ℕ) (a x t : ℝ) :
    HasDerivAt (fun z ↦ hermiteGaussian1D m a z t)
      (((hgNormFactor m a : ℂ))⁻¹ *
        ((hgMu a t / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) *
        (((Real.sqrt (2 * a) / hgWidth a t : ℝ) : ℂ) *
          ((Polynomial.aeval (Real.sqrt (2 * a) * x / hgWidth a t)
            (Polynomial.derivative (Polynomial.physicistsHermite m)) : ℝ) : ℂ) -
          2 * hgMu a t * (x : ℂ) *
            ((Polynomial.aeval (Real.sqrt (2 * a) * x / hgWidth a t)
              (Polynomial.physicistsHermite m) : ℝ) : ℂ)) *
        Complex.exp (-hgMu a t * (x : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ))) x := by
  set c_pref : ℂ := ((hgNormFactor m a : ℂ))⁻¹ * ((hgMu a t / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ))
  set k : ℝ := Real.sqrt (2 * a) / hgWidth a t
  set ξ : ℝ := Real.sqrt (2 * a) * x / hgWidth a t
  set P := Polynomial.physicistsHermite m
  have hξ : HasDerivAt (fun z : ℝ ↦ Real.sqrt (2 * a) * z / hgWidth a t) k x := by
    have hm : HasDerivAt (fun z : ℝ ↦ Real.sqrt (2 * a) * z) (Real.sqrt (2 * a)) x := by
      simpa [mul_one] using (hasDerivAt_id x).const_mul (Real.sqrt (2 * a))
    simpa [k, div_eq_mul_inv] using hm.mul_const (hgWidth a t)⁻¹
  have hP_real :
      HasDerivAt (fun z : ℝ ↦ (Polynomial.aeval (Real.sqrt (2 * a) * z / hgWidth a t) P : ℝ))
        ((Polynomial.aeval ξ (Polynomial.derivative P) : ℝ) * k) x := by
    have hc := (Polynomial.hasDerivAt_aeval (q := P) ξ).comp x hξ
    exact hc
  have hP : HasDerivAt
      (fun z : ℝ ↦ ((Polynomial.aeval (Real.sqrt (2 * a) * z / hgWidth a t) P : ℝ) : ℂ))
      (((k : ℂ)) * ((Polynomial.aeval ξ (Polynomial.derivative P) : ℝ) : ℂ)) x := by
    refine hP_real.ofReal_comp.congr_deriv ?_; push_cast; ring
  have hsq : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    simpa using (hasDerivAt_ofReal x).fun_pow 2
  have hexp_arg : HasDerivAt
      (fun z : ℝ ↦ -hgMu a t * (z : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ))
      (-2 * hgMu a t * (x : ℂ)) x := by
    refine ((hsq.const_mul (-hgMu a t)).sub_const
      (Complex.I * (m : ℂ) * (hgTheta a t : ℂ))).congr_deriv ?_; ring
  have hexp := hexp_arg.cexp
  have hprod := (hP.const_mul c_pref).fun_mul hexp
  have hfun_eq : (fun z ↦ hermiteGaussian1D m a z t) =
      fun z ↦ (c_pref * ((Polynomial.aeval (Real.sqrt (2 * a) * z / hgWidth a t) P : ℝ) : ℂ)) *
        Complex.exp (-hgMu a t * (z : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ)) := by
    ext z; simp only [hermiteGaussian1D, c_pref, P]; ring
  rw [hfun_eq]
  refine hprod.congr_deriv ?_
  simp only [c_pref, k, ξ, P]; push_cast; ring

private lemma differentiableAt_hermiteGaussian1D_uncurry (m : ℕ) {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    DifferentiableAt ℝ (Function.uncurry (hermiteGaussian1D m a)) (x, t) := by
  have hx_r : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (x, t) := differentiableAt_fst
  have ht_r : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (x, t) := differentiableAt_snd
  have hx_c : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (x, t) :=
    Complex.ofRealCLM.differentiableAt.comp (x, t) hx_r
  have ht_c : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (x, t) :=
    Complex.ofRealCLM.differentiableAt.comp (x, t) ht_r
  have hw_inv1 : DifferentiableAt ℝ (fun τ : ℝ ↦ (hgWidth a τ)⁻¹) t :=
    (hasDerivAt_hgWidth a t).differentiableAt.inv (hgWidth_pos a t).ne'
  have hw_inv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (hgWidth a p.2)⁻¹) (x, t) :=
    DifferentiableAt.fun_comp' (f := Prod.snd) (g := fun τ : ℝ ↦ (hgWidth a τ)⁻¹)
      (x := (x, t)) hw_inv1 ht_r
  have hξ : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ Real.sqrt (2 * a) * p.1 / hgWidth a p.2) (x, t) := by
    have hm := (hx_r.const_mul (Real.sqrt (2 * a))).fun_mul hw_inv
    refine hm.congr_of_eventuallyEq ?_
    filter_upwards with p; rw [div_eq_mul_inv]
  have hP_r : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ (Polynomial.aeval (Real.sqrt (2 * a) * p.1 / hgWidth a p.2)
        (Polynomial.physicistsHermite m) : ℝ)) (x, t) :=
    DifferentiableAt.fun_comp'
      (g := fun u : ℝ ↦ Polynomial.aeval u (Polynomial.physicistsHermite m))
      (x := (x, t)) (Polynomial.differentiableAt_aeval (q := Polynomial.physicistsHermite m)) hξ
  have hP : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ ((Polynomial.aeval (Real.sqrt (2 * a) * p.1 / hgWidth a p.2)
        (Polynomial.physicistsHermite m) : ℝ) : ℂ)) (x, t) :=
    Complex.ofRealCLM.differentiableAt.comp (x, t) hP_r
  have hmu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ hgMu a p.2) (x, t) :=
    DifferentiableAt.fun_comp' (f := Prod.snd) (g := hgMu a) (x := (x, t))
      (hasDerivAt_hgMu ha t).differentiableAt ht_r
  have hratio_holo : DifferentiableAt ℂ
      (fun z : ℂ ↦ ((1 + Complex.I * 4 * (a : ℂ) * z)⁻¹) ^ ((1 / 2 : ℝ) : ℂ)) (t : ℂ) := by
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + Complex.I * 4 * (a : ℂ) * z) (t : ℂ) :=
      (differentiableAt_const (1 : ℂ)).fun_add
        (differentiableAt_fun_id.const_mul (Complex.I * 4 * (a : ℂ)))
    have hne : (1 : ℂ) + Complex.I * 4 * (a : ℂ) * (t : ℂ) ≠ 0 := by
      intro h0; have h1 := congrArg Complex.re h0
      rw [show (1 : ℂ) + Complex.I * 4 * (a : ℂ) * (t : ℂ) =
        (1 : ℂ) + ((4 * a * t : ℝ) : ℂ) * Complex.I by push_cast; ring] at h1; simp at h1
    have hslit : ((1 : ℂ) + Complex.I * 4 * (a : ℂ) * (t : ℂ))⁻¹ ∈ Complex.slitPlane := by
      rw [← hgMu_div_eq ha.ne']; exact hgRatio_mem_slitPlane ha t
    exact (hlin.inv hne).cpow_const hslit
  have hcpow : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ (hgMu a p.2 / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) (x, t) := by
    have hc := DifferentiableAt.fun_comp' (f := fun p : ℝ × ℝ ↦ (p.2 : ℂ))
      (g := fun z : ℂ ↦ ((1 + Complex.I * 4 * (a : ℂ) * z)⁻¹) ^ ((1 / 2 : ℝ) : ℂ))
      (x := (x, t)) hratio_holo.real_of_complex ht_c
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards with p; rw [hgMu_div_eq ha.ne']
  have htheta : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (hgTheta a p.2 : ℂ)) (x, t) := by
    have hth_r := DifferentiableAt.fun_comp' (f := Prod.snd) (g := hgTheta a) (x := (x, t))
      (hasDerivAt_hgTheta a t).differentiableAt ht_r
    exact Complex.ofRealCLM.differentiableAt.comp (x, t) hth_r
  have hexp_arg : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ -hgMu a p.2 * (p.1 : ℂ) ^ 2 -
        Complex.I * (m : ℂ) * (hgTheta a p.2 : ℂ)) (x, t) :=
    ((hmu.fun_neg).fun_mul (hx_c.fun_pow 2)).fun_sub (htheta.const_mul (Complex.I * (m : ℂ)))
  have hexp : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ Complex.exp (-hgMu a p.2 * (p.1 : ℂ) ^ 2 -
        Complex.I * (m : ℂ) * (hgTheta a p.2 : ℂ))) (x, t) :=
    DifferentiableAt.fun_comp' (g := Complex.exp) (x := (x, t))
      Complex.differentiableAt_exp hexp_arg
  exact (((hP.const_mul ((hgNormFactor m a : ℂ))⁻¹).fun_mul hcpow).fun_mul hexp)

/-- **1D Hermite-Gaussian Exact Solution Theorem.**
For every mode index `m ∈ ℕ`, width parameter `a > 0`, position `x ∈ ℝ`, and time `t ∈ ℝ` (in
particular for all `t ≥ 0`), `hermiteGaussian1D m a` solves the one-dimensional free Schrödinger
equation `i ∂_t 𝒢_m + ∂_x² 𝒢_m = 0`. -/
theorem schrodingerOp1D_hermiteGaussian1D (m : ℕ) {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    schrodingerOp1D (hermiteGaussian1D m a) x t = 0 := by
  set γinv : ℂ := ((hgNormFactor m a : ℂ))⁻¹
  set w : ℝ := hgWidth a t
  have hw_ne_r : w ≠ 0 := (hgWidth_pos a t).ne'
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne_r
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  set μ : ℂ := hgMu a t
  set s : ℂ := (μ / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)
  set ξ : ℝ := Real.sqrt (2 * a) * x / w
  set P := Polynomial.physicistsHermite m
  set H : ℂ := ((Polynomial.aeval ξ P : ℝ) : ℂ)
  set H' : ℂ := ((Polynomial.aeval ξ (Polynomial.derivative P) : ℝ) : ℂ)
  set H'' : ℂ := ((Polynomial.aeval ξ (Polynomial.derivative^[2] P) : ℝ) : ℂ)
  set E : ℂ := Complex.exp (-μ * (x : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ))
  have hD_ne : (1 : ℂ) + Complex.I * 4 * (a : ℂ) * (t : ℂ) ≠ 0 := by
    intro h0; have h1 := congrArg Complex.re h0
    rw [show (1 : ℂ) + Complex.I * 4 * (a : ℂ) * (t : ℂ) =
      (1 : ℂ) + ((4 * a * t : ℝ) : ℂ) * Complex.I by push_cast; ring] at h1; simp at h1
  have hμ_form : μ = (a : ℂ) * ((1 - Complex.I * 4 * (a : ℂ) * (t : ℂ)) / (w : ℂ) ^ 2) := by
    have h1 : μ = (a : ℂ) * (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ))⁻¹ := by
      rw [← hgMu_div_eq ha.ne']; exact (mul_div_cancel₀ _ ha_ne).symm
    have hprod : (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ)) *
        (1 - Complex.I * 4 * (a : ℂ) * (t : ℂ)) = (w : ℂ) ^ 2 := by
      have hsq : (w : ℂ) ^ 2 = ((1 + (4 * a * t) ^ 2 : ℝ) : ℂ) := by
        norm_cast; exact sq_hgWidth a t
      rw [hsq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hDc_ne : (1 : ℂ) - Complex.I * 4 * (a : ℂ) * (t : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod; exact (pow_ne_zero 2 hw_ne) hprod.symm
    rw [h1]; congr 1
    rw [inv_eq_iff_eq_inv, inv_div]
    symm
    rw [div_eq_iff hDc_ne]
    exact hprod.symm
  have hode : H'' = 2 * (ξ : ℂ) * H' - 2 * (m : ℂ) * H := by
    have hc : ((Polynomial.aeval ξ (Polynomial.derivative^[2] P) -
        2 * ξ * Polynomial.aeval ξ (Polynomial.derivative P) +
        2 * (m : ℝ) * Polynomial.aeval ξ P : ℝ) : ℂ) = 0 := by
      rw [Polynomial.aeval_physicistsHermite_ode m ξ, Complex.ofReal_zero]
    push_cast at hc; linear_combination hc
  have hξ_t : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (2 * a) * x / hgWidth a τ)
      (-(Real.sqrt (2 * a) * x * (16 * a ^ 2 * t)) / w ^ 3) t := by
    have hdiv := (hasDerivAt_const t (Real.sqrt (2 * a) * x)).fun_div
      (hasDerivAt_hgWidth a t) hw_ne_r
    refine hdiv.congr_deriv ?_
    change (0 * w - Real.sqrt (2 * a) * x * (16 * a ^ 2 * t / w)) / w ^ 2 =
      -(Real.sqrt (2 * a) * x * (16 * a ^ 2 * t)) / w ^ 3
    field_simp [hw_ne_r]; ring
  have hH_t : HasDerivAt
      (fun τ : ℝ ↦ ((Polynomial.aeval (Real.sqrt (2 * a) * x / hgWidth a τ) P : ℝ) : ℂ))
      (((-(Real.sqrt (2 * a) * x * (16 * a ^ 2 * t)) / w ^ 3 : ℝ) : ℂ) * H') t := by
    refine ((Polynomial.hasDerivAt_aeval (q := P) ξ).comp t hξ_t).ofReal_comp.congr_deriv ?_
    simp only [H']; push_cast; ring
  have hs_t : HasDerivAt (fun τ : ℝ ↦ (hgMu a τ / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ))
      ((-2 * Complex.I * μ) * s) t := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 + Complex.I * 4 * (a : ℂ) * z)
        (Complex.I * 4 * (a : ℂ)) (t : ℂ) := by
      simpa [mul_one] using
        ((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * 4 * (a : ℂ))).const_add (1 : ℂ)
    have hinv_holo := hlin.fun_inv hD_ne
    have hslit : ((1 : ℂ) + Complex.I * 4 * (a : ℂ) * (t : ℂ))⁻¹ ∈ Complex.slitPlane := by
      rw [← hgMu_div_eq ha.ne']; exact hgRatio_mem_slitPlane ha t
    have hc := (hinv_holo.cpow_const (c := ((1 / 2 : ℝ) : ℂ)) hslit).comp_ofReal
    have hfun_eq : (fun τ : ℝ ↦ (hgMu a τ / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) =
        fun τ : ℝ ↦ ((1 + Complex.I * 4 * (a : ℂ) * (τ : ℂ))⁻¹) ^ ((1 / 2 : ℝ) : ℂ) := by
      ext τ; rw [hgMu_div_eq ha.ne']
    rw [hfun_eq]
    refine hc.congr_deriv ?_
    set r : ℂ := ((1 : ℂ) + Complex.I * 4 * (a : ℂ) * (t : ℂ))⁻¹
    have hr_ne : r ≠ 0 := inv_ne_zero hD_ne
    have hr_eq : μ / (a : ℂ) = r := hgMu_div_eq ha.ne' t
    change ((1 / 2 : ℝ) : ℂ) * r ^ (((1 / 2 : ℝ) : ℂ) - 1) *
      (-(Complex.I * 4 * (a : ℂ)) / (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ)) ^ 2) =
      (-2 * Complex.I * μ) * s
    have hsub : r ^ (((1 / 2 : ℝ) : ℂ) - 1) = s / r := by
      rw [Complex.cpow_sub _ _ hr_ne, Complex.cpow_one, ← hr_eq]
    have hderiv_r : -(Complex.I * 4 * (a : ℂ)) / (1 + Complex.I * 4 * (a : ℂ) * (t : ℂ)) ^ 2 =
        -(Complex.I * 4 * (a : ℂ)) * r ^ 2 := by simp only [r, div_eq_mul_inv, inv_pow]
    rw [hsub, hderiv_r, ← hr_eq]
    push_cast; field_simp [ha_ne]; ring
  have hE_t : HasDerivAt
      (fun τ : ℝ ↦ Complex.exp (-hgMu a τ * (x : ℂ) ^ 2 -
        Complex.I * (m : ℂ) * (hgTheta a τ : ℂ)))
      ((4 * Complex.I * μ ^ 2 * (x : ℂ) ^ 2 -
        Complex.I * (m : ℂ) * ((4 * a / w ^ 2 : ℝ) : ℂ)) * E) t := by
    have h1 := ((hasDerivAt_hgMu ha t).fun_neg).mul_const ((x : ℂ) ^ 2)
    have h2 := ((hasDerivAt_hgTheta a t).ofReal_comp).const_mul (Complex.I * (m : ℂ))
    refine ((h1.fun_sub h2).cexp).congr_deriv ?_
    change Complex.exp (-hgMu a t * (x : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ)) *
        (-(-4 * Complex.I * hgMu a t ^ 2) * (x : ℂ) ^ 2 -
          Complex.I * (m : ℂ) * ((4 * a / hgWidth a t ^ 2 : ℝ) : ℂ)) =
      (4 * Complex.I * μ ^ 2 * (x : ℂ) ^ 2 -
        Complex.I * (m : ℂ) * ((4 * a / w ^ 2 : ℝ) : ℂ)) * E
    simp only [E, μ, w]; ring
  have hG_t : HasDerivAt (fun τ ↦ hermiteGaussian1D m a x τ)
      (γinv * s * E *
        (((-(Real.sqrt (2 * a) * x * (16 * a ^ 2 * t)) / w ^ 3 : ℝ) : ℂ) * H' +
          (-2 * Complex.I * μ + 4 * Complex.I * μ ^ 2 * (x : ℂ) ^ 2 -
            Complex.I * (m : ℂ) * ((4 * a / w ^ 2 : ℝ) : ℂ)) * H)) t := by
    have hp2 := ((hH_t.const_mul γinv).fun_mul hs_t).fun_mul hE_t
    have hfun_eq : (fun τ ↦ hermiteGaussian1D m a x τ) =
        fun τ ↦ ((γinv *
          ((Polynomial.aeval (Real.sqrt (2 * a) * x / hgWidth a τ) P : ℝ) : ℂ)) *
          ((hgMu a τ / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ))) *
          Complex.exp (-hgMu a τ * (x : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a τ : ℂ)) := by
      ext τ; simp only [hermiteGaussian1D, γinv, P]
    rw [hfun_eq]
    refine hp2.congr_deriv ?_
    simp only [H, s, E]; ring
  have hderiv_x : (fun y : ℝ ↦ deriv (fun z ↦ hermiteGaussian1D m a z t) y) =
      fun y : ℝ ↦ γinv * s *
        (((Real.sqrt (2 * a) / w : ℝ) : ℂ) *
          ((Polynomial.aeval (Real.sqrt (2 * a) * y / w) (Polynomial.derivative P) : ℝ) : ℂ) -
          2 * μ * (y : ℂ) * ((Polynomial.aeval (Real.sqrt (2 * a) * y / w) P : ℝ) : ℂ)) *
        Complex.exp (-μ * (y : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ)) := by
    ext y; exact (hasDerivAt_hermiteGaussian1D_x m a y t).deriv
  have hG_xx : HasDerivAt (fun y : ℝ ↦ deriv (fun z ↦ hermiteGaussian1D m a z t) y)
      (γinv * s * E *
        ((((Real.sqrt (2 * a) / w : ℝ) : ℂ) ^ 2 * H'' -
          4 * μ * (x : ℂ) * ((Real.sqrt (2 * a) / w : ℝ) : ℂ) * H' +
          (4 * μ ^ 2 * (x : ℂ) ^ 2 - 2 * μ) * H))) x := by
    rw [hderiv_x]
    have hξ_x : HasDerivAt (fun y : ℝ ↦ Real.sqrt (2 * a) * y / w) (Real.sqrt (2 * a) / w) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ Real.sqrt (2 * a) * y) (Real.sqrt (2 * a)) x := by
        simpa [mul_one] using (hasDerivAt_id x).const_mul (Real.sqrt (2 * a))
      simpa [div_eq_mul_inv] using hm.mul_const w⁻¹
    have hH'_x : HasDerivAt
        (fun y : ℝ ↦ ((Polynomial.aeval (Real.sqrt (2 * a) * y / w)
          (Polynomial.derivative P) : ℝ) : ℂ))
        (((Real.sqrt (2 * a) / w : ℝ) : ℂ) * H'') x := by
      have hiter : Polynomial.derivative (Polynomial.derivative P) = Polynomial.derivative^[2] P :=
        rfl
      refine ((Polynomial.hasDerivAt_aeval (q := Polynomial.derivative P) ξ).comp x
        hξ_x).ofReal_comp.congr_deriv ?_
      rw [hiter]; simp only [H'']; push_cast; ring
    have hH_x : HasDerivAt
        (fun y : ℝ ↦ ((Polynomial.aeval (Real.sqrt (2 * a) * y / w) P : ℝ) : ℂ))
        (((Real.sqrt (2 * a) / w : ℝ) : ℂ) * H') x := by
      refine ((Polynomial.hasDerivAt_aeval (q := P) ξ).comp x hξ_x).ofReal_comp.congr_deriv ?_
      simp only [H']; push_cast; ring
    have hterm1 := hH'_x.const_mul ((Real.sqrt (2 * a) / w : ℝ) : ℂ)
    have hlin_x : HasDerivAt (fun y : ℝ ↦ 2 * μ * (y : ℂ)) (2 * μ) x := by
      simpa [mul_one] using (hasDerivAt_ofReal x).const_mul (2 * μ)
    have hbracket := (hterm1.fun_sub (hlin_x.fun_mul hH_x)).const_mul (γinv * s)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa using (hasDerivAt_ofReal x).fun_pow 2
    have hexp_x := (((hsq.const_mul (-μ)).sub_const
      (Complex.I * (m : ℂ) * (hgTheta a t : ℂ))).cexp)
    have hprod := hbracket.fun_mul hexp_x
    have hfun_eq :
        (fun y : ℝ ↦ γinv * s *
          (((Real.sqrt (2 * a) / w : ℝ) : ℂ) *
            ((Polynomial.aeval (Real.sqrt (2 * a) * y / w) (Polynomial.derivative P) : ℝ) : ℂ) -
            2 * μ * (y : ℂ) * ((Polynomial.aeval (Real.sqrt (2 * a) * y / w) P : ℝ) : ℂ)) *
          Complex.exp (-μ * (y : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ))) =
        fun y : ℝ ↦ ((γinv * s) *
          (((Real.sqrt (2 * a) / w : ℝ) : ℂ) *
            ((Polynomial.aeval (Real.sqrt (2 * a) * y / w) (Polynomial.derivative P) : ℝ) : ℂ) -
            (2 * μ * (y : ℂ)) * ((Polynomial.aeval (Real.sqrt (2 * a) * y / w) P : ℝ) : ℂ))) *
          Complex.exp (-μ * (y : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ)) := by
      ext y; ring
    rw [hfun_eq]
    refine hprod.congr_deriv ?_
    simp only [H, E]; ring
  rw [schrodingerOp1D, hG_t.deriv, hG_xx.deriv, hode]
  have hξ_c : (ξ : ℂ) = ((Real.sqrt (2 * a) : ℂ)) * (x : ℂ) / (w : ℂ) := by
    simp only [ξ]; push_cast; rfl
  set κ : ℂ := (Real.sqrt (2 * a) : ℂ)
  have hκ_sq : κ ^ 2 = 2 * (a : ℂ) := by
    simp only [κ]; norm_cast; exact Real.sq_sqrt (by positivity)
  have hκ_cube : κ ^ 3 = 2 * (a : ℂ) * κ := by linear_combination κ * hκ_sq
  have hw_sq : (w : ℂ) ^ 2 = 1 + 16 * (a : ℂ) ^ 2 * (t : ℂ) ^ 2 := by
    have hsq : (w : ℂ) ^ 2 = ((1 + (4 * a * t) ^ 2 : ℝ) : ℂ) := by norm_cast; exact sq_hgWidth a t
    rw [hsq]; push_cast; ring
  rw [hξ_c, hμ_form]
  push_cast
  change Complex.I * (γinv * s * E *
      (-(κ * (x : ℂ) * (16 * (a : ℂ) ^ 2 * (t : ℂ))) / (w : ℂ) ^ 3 * H' +
        (-2 * Complex.I * ((a : ℂ) * ((1 - Complex.I * 4 * (a : ℂ) * (t : ℂ)) / (w : ℂ) ^ 2)) +
          4 * Complex.I * ((a : ℂ) * ((1 - Complex.I * 4 * (a : ℂ) * (t : ℂ)) / (w : ℂ) ^ 2)) ^ 2 *
            (x : ℂ) ^ 2 -
          Complex.I * (m : ℂ) * (4 * (a : ℂ) / (w : ℂ) ^ 2)) * H)) +
    γinv * s * E *
      ((κ / (w : ℂ)) ^ 2 * (2 * (κ * (x : ℂ) / (w : ℂ)) * H' - 2 * (m : ℂ) * H) -
        4 * ((a : ℂ) * ((1 - Complex.I * 4 * (a : ℂ) * (t : ℂ)) / (w : ℂ) ^ 2)) * (x : ℂ) *
          (κ / (w : ℂ)) * H' +
        (4 * ((a : ℂ) * ((1 - Complex.I * 4 * (a : ℂ) * (t : ℂ)) / (w : ℂ) ^ 2)) ^ 2 *
          (x : ℂ) ^ 2 -
          2 * ((a : ℂ) * ((1 - Complex.I * 4 * (a : ℂ) * (t : ℂ)) / (w : ℂ) ^ 2))) * H) = 0
  field_simp [hw_ne]
  ring_nf
  rw [hκ_cube, hκ_sq, hw_sq]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Two-dimensional Hermite-Gaussian wavepacket
`G(x, t; m, a, c) = 𝒢_{m₁}(x₁ - c₁ t, t; a₁) 𝒢_{m₂}(x₂ - c₂ t, t; a₂) galileanPhase2D c x t`. -/
def hermiteGaussian2D (m : ℕ × ℕ) (a c x : ℝ × ℝ) (t : ℝ) : ℂ :=
  hermiteGaussian1D m.1 a.1 (x.1 - c.1 * t) t *
    hermiteGaussian1D m.2 a.2 (x.2 - c.2 * t) t *
    galileanPhase2D c x t

/-- Explicit unfolding of `hermiteGaussian2D`. -/
theorem hermiteGaussian2D_def (m : ℕ × ℕ) (a c x : ℝ × ℝ) (t : ℝ) :
    hermiteGaussian2D m a c x t =
      hermiteGaussian1D m.1 a.1 (x.1 - c.1 * t) t *
        hermiteGaussian1D m.2 a.2 (x.2 - c.2 * t) t *
        galileanPhase2D c x t := rfl

/-- Initial profile of `hermiteGaussian2D` at `t = 0`. -/
@[simp, grind =]
theorem hermiteGaussian2D_zero (m : ℕ × ℕ) (a c x : ℝ × ℝ) :
    hermiteGaussian2D m a c x 0 =
      hermiteGaussian1D m.1 a.1 x.1 0 * hermiteGaussian1D m.2 a.2 x.2 0 *
        galileanPhase2D c x 0 := by
  simp [hermiteGaussian2D]

private lemma differentiableAt_hermiteGaussian1D_deriv_x (m : ℕ) (a x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ hermiteGaussian1D m a z t) y) x := by
  have hderiv_x : (fun y : ℝ ↦ deriv (fun z ↦ hermiteGaussian1D m a z t) y) =
      fun y : ℝ ↦ ((hgNormFactor m a : ℂ))⁻¹ *
        ((hgMu a t / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)) *
        (((Real.sqrt (2 * a) / hgWidth a t : ℝ) : ℂ) *
          ((Polynomial.aeval (Real.sqrt (2 * a) * y / hgWidth a t)
            (Polynomial.derivative (Polynomial.physicistsHermite m)) : ℝ) : ℂ) -
          2 * hgMu a t * (y : ℂ) *
            ((Polynomial.aeval (Real.sqrt (2 * a) * y / hgWidth a t)
              (Polynomial.physicistsHermite m) : ℝ) : ℂ)) *
        Complex.exp (-hgMu a t * (y : ℂ) ^ 2 - Complex.I * (m : ℂ) * (hgTheta a t : ℂ)) := by
    ext y; exact (hasDerivAt_hermiteGaussian1D_x m a y t).deriv
  rw [hderiv_x]
  have hξ : DifferentiableAt ℝ (fun y : ℝ ↦ Real.sqrt (2 * a) * y / hgWidth a t) x :=
    (differentiableAt_fun_id.const_mul (Real.sqrt (2 * a))).mul_const (hgWidth a t)⁻¹
  have hP1 : DifferentiableAt ℝ
      (fun y : ℝ ↦ ((Polynomial.aeval (Real.sqrt (2 * a) * y / hgWidth a t)
        (Polynomial.derivative (Polynomial.physicistsHermite m)) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (DifferentiableAt.fun_comp' (g := fun u : ℝ ↦
        Polynomial.aeval u (Polynomial.derivative (Polynomial.physicistsHermite m))) (x := x)
        (Polynomial.differentiableAt_aeval
          (q := Polynomial.derivative (Polynomial.physicistsHermite m))) hξ)
  have hP0 : DifferentiableAt ℝ
      (fun y : ℝ ↦ ((Polynomial.aeval (Real.sqrt (2 * a) * y / hgWidth a t)
        (Polynomial.physicistsHermite m)) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (DifferentiableAt.fun_comp' (g := fun u : ℝ ↦
        Polynomial.aeval u (Polynomial.physicistsHermite m)) (x := x)
        (Polynomial.differentiableAt_aeval (q := Polynomial.physicistsHermite m)) hξ)
  have hy_c := (hasDerivAt_ofReal x).differentiableAt
  have hbr : DifferentiableAt ℝ
      (fun y : ℝ ↦ ((Real.sqrt (2 * a) / hgWidth a t : ℝ) : ℂ) *
          ((Polynomial.aeval (Real.sqrt (2 * a) * y / hgWidth a t)
            (Polynomial.derivative (Polynomial.physicistsHermite m)) : ℝ) : ℂ) -
        2 * hgMu a t * (y : ℂ) *
          ((Polynomial.aeval (Real.sqrt (2 * a) * y / hgWidth a t)
            (Polynomial.physicistsHermite m) : ℝ) : ℂ)) x :=
    (hP1.const_mul _).fun_sub ((hy_c.const_mul (2 * hgMu a t)).fun_mul hP0)
  have hexp_arg := ((hy_c.fun_pow 2).const_mul (-hgMu a t)).sub_const
    (Complex.I * (m : ℂ) * (hgTheta a t : ℂ))
  have hexp := DifferentiableAt.fun_comp' (g := Complex.exp) (x := x)
    Complex.differentiableAt_exp hexp_arg
  exact (hbr.const_mul (((hgNormFactor m a : ℂ))⁻¹ *
    ((hgMu a t / (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)))).fun_mul hexp

/-- **2D Hermite-Gaussian Exact Solution Theorem.**
Whenever `a.1 > 0` and `a.2 > 0`, `hermiteGaussian2D m a c` solves the two-dimensional free
Schrödinger equation `i ∂_t G + (∂_{x₁}² + ∂_{x₂}²) G = 0` for all `(x, t) ∈ ℝ² × ℝ` (and in
particular on `ℝ² × ℝ_+`). -/
theorem schrodingerOp2D_hermiteGaussian2D (m : ℕ × ℕ) {a : ℝ × ℝ}
    (ha₁ : 0 < a.1) (ha₂ : 0 < a.2) (c x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (hermiteGaussian2D m a c) x t = 0 := by
  have hboost := schrodingerOp2D_boostedProduct
    (f₁ := hermiteGaussian1D m.1 a.1) (f₂ := hermiteGaussian1D m.2 a.2) c x t
    (differentiableAt_hermiteGaussian1D_uncurry m.1 ha₁ _ t)
    (fun y ↦ (hasDerivAt_hermiteGaussian1D_x m.1 a.1 y t).differentiableAt)
    (differentiableAt_hermiteGaussian1D_deriv_x m.1 a.1 _ t)
    (differentiableAt_hermiteGaussian1D_uncurry m.2 ha₂ _ t)
    (fun y ↦ (hasDerivAt_hermiteGaussian1D_x m.2 a.2 y t).differentiableAt)
    (differentiableAt_hermiteGaussian1D_deriv_x m.2 a.2 _ t)
  change schrodingerOp2D
      (fun y τ ↦ hermiteGaussian1D m.1 a.1 (y.1 - c.1 * τ) τ *
        hermiteGaussian1D m.2 a.2 (y.2 - c.2 * τ) τ * galileanPhase2D c y τ) x t = 0
  rw [hboost, schrodingerOp1D_hermiteGaussian1D m.1 ha₁,
    schrodingerOp1D_hermiteGaussian1D m.2 ha₂]
  ring

/-- Multi-component 2D Hermite-Gaussian superposition
`G(x, t; c₀, A₀; (m_j), (a_j), θ) = A₀ ∑_{j=1}^n G(x, t; m_j, a_j, c_j)` with
`c_j = c₀ (cos θ_j, sin θ_j)`. -/
def hermiteGaussianSuperposition {n : ℕ} (c₀ A₀ : ℝ)
    (m : Fin n → ℕ × ℕ) (a : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  (A₀ : ℂ) * ∑ j : Fin n, hermiteGaussian2D (m j) (a j) (polarVelocity c₀ (θ j)) x t

/-- Explicit unfolding of `hermiteGaussianSuperposition`. -/
theorem hermiteGaussianSuperposition_def {n : ℕ} (c₀ A₀ : ℝ)
    (m : Fin n → ℕ × ℕ) (a : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (x : ℝ × ℝ) (t : ℝ) :
    hermiteGaussianSuperposition c₀ A₀ m a θ x t =
      (A₀ : ℂ) * ∑ j : Fin n, hermiteGaussian2D (m j) (a j) (polarVelocity c₀ (θ j)) x t := rfl

/-- **2D Hermite-Gaussian Superposition Exact Solution Theorem.**
For any `n : ℕ`, speed `c₀ ∈ ℝ`, amplitude `A₀ ∈ ℝ`, mode orders `m : Fin n → ℕ × ℕ`, angles
`θ : Fin n → ℝ`, and positive width pairs `a : Fin n → ℝ × ℝ` satisfying
`0 < (a j).1 ∧ 0 < (a j).2` for all `j`, `hermiteGaussianSuperposition c₀ A₀ m a θ` solves the
two-dimensional free Schrödinger equation `i ∂_t G + Δ G = 0` on `ℝ² × ℝ`. -/
theorem schrodingerOp2D_hermiteGaussianSuperposition {n : ℕ} (c₀ A₀ : ℝ)
    (m : Fin n → ℕ × ℕ) (a : Fin n → ℝ × ℝ) (θ : Fin n → ℝ)
    (ha : ∀ j, 0 < (a j).1 ∧ 0 < (a j).2) (x : ℝ × ℝ) (t : ℝ) :
    schrodingerOp2D (hermiteGaussianSuperposition c₀ A₀ m a θ) x t = 0 :=
  schrodingerOp2D_boostedProductSuperposition (A₀ : ℂ)
    (fun j ↦ hermiteGaussian1D (m j).1 (a j).1) (fun j ↦ hermiteGaussian1D (m j).2 (a j).2)
    (fun j ↦ polarVelocity c₀ (θ j)) x t
    (fun j ↦ differentiableAt_hermiteGaussian1D_uncurry (m j).1 (ha j).1 _ t)
    (fun j y ↦ (hasDerivAt_hermiteGaussian1D_x (m j).1 (a j).1 y t).differentiableAt)
    (fun j ↦ differentiableAt_hermiteGaussian1D_deriv_x (m j).1 (a j).1 _ t)
    (fun j ↦ differentiableAt_hermiteGaussian1D_uncurry (m j).2 (ha j).2 _ t)
    (fun j y ↦ (hasDerivAt_hermiteGaussian1D_x (m j).2 (a j).2 y t).differentiableAt)
    (fun j ↦ differentiableAt_hermiteGaussian1D_deriv_x (m j).2 (a j).2 _ t)
    (fun j ↦ schrodingerOp1D_hermiteGaussian1D (m j).1 (ha j).1 _ t)
    (fun j ↦ schrodingerOp1D_hermiteGaussian1D (m j).2 (ha j).2 _ t)

end Papers.arxiv_2405_16291
