module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aymard, "Oscillating Turing
   patterns, chaos and strange attractors in a reaction-diffusion system augmented with self-
   and cross-diffusion terms", arXiv:2412.17076, https://arxiv.org/abs/2412.17076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reaction-Diffusion Model with Self- and Cross-Diffusion

This module formalizes the two-species reaction-diffusion PDE system augmented with nonlinear
self- and cross-diffusion terms on a one-dimensional periodic domain $\Omega = [-L_x, L_x]$,
together with its four diffusion parameter regimes, its reduction to the classical BVAM system,
and its energy balance law.

## Main declarations

- `ModelParams`: domain half-length $L_x > 0$, reaction parameters $(\eta, a, b, C, H)$, and
  diffusion parameters $(d_1, d_2, d_{11}, d_{22}, d_{12})$.
- `table1Base`, `paramsLinearDiffusion`, `paramsSelfDiffusionU1`, `paramsSelfDiffusionU2`,
  `paramsCrossDiffusion`: the four diffusion regimes studied in the source table.
- `chemPot1`, `chemPot2`, `reaction1`, `reaction2`: nonlinear chemical potentials and reaction
  terms.
- `energyDensity`, `energyFunctional`, `energyFunctional_nonneg`: free energy density and total
  energy functional $E(u_1, u_2)$.
- `IsPeriodicClassicalSolution`, `hasDerivAt_energyFunctional`,
  `deriv_energyFunctional_nonpos_of_eta_zero`: periodic classical PDE solutions and the energy
  balance law.

## Source correspondence

- `spectral.tex` (`arXiv:2412.17076`, Section 2.1, equations
  `\label{model}`, `\label{dE}`, `\label{E}`, `\label{R}`, `\label{mu}`; Section 3, Table
  `\label{parameters}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_17076

open MeasureTheory Set Metric

/-- Parameters of the two-species reaction-diffusion model with self- and cross-diffusion on the
periodic spatial domain $\Omega = [-L_x, L_x]$. -/
@[ext]
structure ModelParams where
  /-- Half-length $L_x > 0$ of the spatial interval $\Omega = [-L_x, L_x]$. -/
  Lx : ℝ
  /-- Positivity of the spatial half-length $L_x$. -/
  hLx : 0 < Lx
  /-- Overall reaction rate parameter $\eta$. -/
  η : ℝ
  /-- Linear cross-reaction coefficient $a$ in $R_1$. -/
  a : ℝ
  /-- Linear self-reaction coefficient $b$ in $R_2$. -/
  b : ℝ
  /-- Quadratic interaction control parameter $C$. -/
  C : ℝ
  /-- Linear cross-reaction coefficient $H$ in $R_2$. -/
  H : ℝ
  /-- Linear diffusion coefficient $d_1$ of the first species $u_1$. -/
  d1 : ℝ
  /-- Linear diffusion coefficient $d_2$ of the second species $u_2$. -/
  d2 : ℝ
  /-- Cubic self-diffusion coefficient $d_{11}$ of the first species $u_1$. -/
  d11 : ℝ
  /-- Cubic self-diffusion coefficient $d_{22}$ of the second species $u_2$. -/
  d22 : ℝ
  /-- Cross-diffusion coefficient $d_{12}$ coupling $u_1$ and $u_2$. -/
  d12 : ℝ

/-- Base parameter configuration from Table 1 ($L_x = 5$, $H = 3$, $\eta = 1$, $a = -1$,
$b = -3/2$, $d_1 = 0.08$, $d_2 = 1$) parameterized by control parameter $C$ and nonlinear
diffusion coefficients $(d_{11}, d_{22}, d_{12})$. -/
noncomputable def table1Base (C d11 d22 d12 : ℝ) : ModelParams where
  Lx := 5
  hLx := by norm_num
  η := 1
  a := -1
  b := -3 / 2
  C := C
  H := 3
  d1 := 8 / 100
  d2 := 1
  d11 := d11
  d22 := d22
  d12 := d12

/-- Linear diffusion regime (classical BVAM benchmark): $d_{11} = d_{22} = d_{12} = 0$. -/
noncomputable def paramsLinearDiffusion (C : ℝ) : ModelParams :=
  table1Base C 0 0 0

/-- Self-diffusion regime on the activator species $u_1$: $d_{11} = 0.07$,
$d_{22} = d_{12} = 0$. -/
noncomputable def paramsSelfDiffusionU1 (C : ℝ) : ModelParams :=
  table1Base C (7 / 100) 0 0

/-- Self-diffusion regime on the inhibitor species $u_2$: $d_{22} = 0.05$,
$d_{11} = d_{12} = 0$. -/
noncomputable def paramsSelfDiffusionU2 (C : ℝ) : ModelParams :=
  table1Base C 0 (5 / 100) 0

/-- Cross-diffusion regime: $d_{12} = 0.02$, $d_{11} = d_{22} = 0$. -/
noncomputable def paramsCrossDiffusion (C : ℝ) : ModelParams :=
  table1Base C 0 0 (2 / 100)

/-- Predicate asserting that the nonlinear self- and cross-diffusion coefficients vanish
($d_{11} = d_{22} = d_{12} = 0$), reducing the system to the classical linear-diffusion BVAM
model. -/
def IsLinearDiffusion (p : ModelParams) : Prop :=
  p.d11 = 0 ∧ p.d22 = 0 ∧ p.d12 = 0

/-- Predicate asserting that all linear, self-, and cross-diffusion coefficients are
non-negative. -/
def HasNonnegDiffusion (p : ModelParams) : Prop :=
  0 ≤ p.d1 ∧ 0 ≤ p.d2 ∧ 0 ≤ p.d11 ∧ 0 ≤ p.d22 ∧ 0 ≤ p.d12

/-- The linear diffusion regime satisfies `IsLinearDiffusion`. -/
theorem isLinearDiffusion_paramsLinearDiffusion (C : ℝ) :
    IsLinearDiffusion (paramsLinearDiffusion C) :=
  ⟨rfl, rfl, rfl⟩

/-- All four Table 1 regimes satisfy `HasNonnegDiffusion`. -/
theorem hasNonnegDiffusion_table1Base {C d11 d22 d12 : ℝ}
    (hd11 : 0 ≤ d11) (hd22 : 0 ≤ d22) (hd12 : 0 ≤ d12) :
    HasNonnegDiffusion (table1Base C d11 d22 d12) := by
  refine ⟨by norm_num [table1Base], by norm_num [table1Base], hd11, hd22, hd12⟩

/-- Chemical potential $\mu_1(u_1, u_2) = d_1 u_1 + d_{11} u_1^3 + d_{12} u_2^2 u_1$ of the
first species. -/
def chemPot1 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.d1 * u1 + p.d11 * u1 ^ 3 + p.d12 * u2 ^ 2 * u1

/-- Chemical potential $\mu_2(u_1, u_2) = d_2 u_2 + d_{22} u_2^3 + d_{12} u_1^2 u_2$ of the
second species. -/
def chemPot2 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.d2 * u2 + p.d22 * u2 ^ 3 + p.d12 * u1 ^ 2 * u2

/-- Reaction term $R_1(u_1, u_2) = \eta (u_1 + a u_2 - C u_1 u_2 - u_1 u_2^2)$ for the first
species. -/
def reaction1 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.η * (u1 + p.a * u2 - p.C * u1 * u2 - u1 * u2 ^ 2)

/-- Reaction term $R_2(u_1, u_2) = \eta (b u_2 + H u_1 + C u_1 u_2 + u_1 u_2^2)$ for the second
species. -/
def reaction2 (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.η * (p.b * u2 + p.H * u1 + p.C * u1 * u2 + u1 * u2 ^ 2)

@[simp]
lemma chemPot1_zero (p : ModelParams) : chemPot1 p 0 0 = 0 := by
  simp [chemPot1]

@[simp]
lemma chemPot2_zero (p : ModelParams) : chemPot2 p 0 0 = 0 := by
  simp [chemPot2]

@[simp]
lemma reaction1_zero (p : ModelParams) : reaction1 p 0 0 = 0 := by
  simp [reaction1]

@[simp]
lemma reaction2_zero (p : ModelParams) : reaction2 p 0 0 = 0 := by
  simp [reaction2]

/-- Under linear diffusion ($d_{11} = d_{22} = d_{12} = 0$), $\mu_1(u_1, u_2) = d_1 u_1$. -/
theorem chemPot1_of_isLinearDiffusion {p : ModelParams} (hp : IsLinearDiffusion p)
    (u1 u2 : ℝ) :
    chemPot1 p u1 u2 = p.d1 * u1 := by
  rcases hp with ⟨h11, _, h12⟩
  simp [chemPot1, h11, h12]

/-- Under linear diffusion ($d_{11} = d_{22} = d_{12} = 0$), $\mu_2(u_1, u_2) = d_2 u_2$. -/
theorem chemPot2_of_isLinearDiffusion {p : ModelParams} (hp : IsLinearDiffusion p)
    (u1 u2 : ℝ) :
    chemPot2 p u1 u2 = p.d2 * u2 := by
  rcases hp with ⟨_, h22, h12⟩
  simp [chemPot2, h22, h12]

/-- Exact cancellation of the quadratic ($C u_1 u_2$) and cubic ($u_1 u_2^2$) terms in the
sum of the two reaction terms $R_1 + R_2$. -/
theorem reaction1_add_reaction2 (p : ModelParams) (u1 u2 : ℝ) :
    reaction1 p u1 u2 + reaction2 p u1 u2 =
      p.η * ((1 + p.H) * u1 + (p.a + p.b) * u2) := by
  simp only [reaction1, reaction2]
  ring

/-- Local free energy density
$\psi(u_1, u_2) = d_1 \frac{u_1^2}{2} + d_2 \frac{u_2^2}{2} + d_{11} \frac{u_1^4}{4}
+ d_{22} \frac{u_2^4}{4} + d_{12} \frac{u_1^2 u_2^2}{2}$. -/
noncomputable def energyDensity (p : ModelParams) (u1 u2 : ℝ) : ℝ :=
  p.d1 * (u1 ^ 2 / 2) + p.d2 * (u2 ^ 2 / 2) +
    p.d11 * (u1 ^ 4 / 4) + p.d22 * (u2 ^ 4 / 4) +
    p.d12 * (u1 ^ 2 * u2 ^ 2 / 2)

@[simp]
lemma energyDensity_zero (p : ModelParams) : energyDensity p 0 0 = 0 := by
  simp [energyDensity]

/-- Non-negativity of the free energy density when all diffusion parameters are non-negative. -/
theorem energyDensity_nonneg {p : ModelParams} (hp : HasNonnegDiffusion p) (u1 u2 : ℝ) :
    0 ≤ energyDensity p u1 u2 := by
  rcases hp with ⟨hd1, hd2, hd11, hd22, hd12⟩
  unfold energyDensity
  positivity

/-- Partial derivative of `energyDensity` with respect to $u_1$ equals `chemPot1`. -/
theorem hasDerivAt_energyDensity_fst (p : ModelParams) (u1 u2 : ℝ) :
    HasDerivAt (fun x ↦ energyDensity p x u2) (chemPot1 p u1 u2) u1 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u1) u1 := by
    simpa using (hasDerivAt_pow 2 u1)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * u1 ^ 3) u1 := by
    simpa using (hasDerivAt_pow 4 u1)
  have hcomb : HasDerivAt (fun x : ℝ ↦
      p.d1 * (x ^ 2 / 2) + p.d2 * (u2 ^ 2 / 2) +
      p.d11 * (x ^ 4 / 4) + p.d22 * (u2 ^ 4 / 4) +
      p.d12 * (x ^ 2 * u2 ^ 2 / 2))
      (p.d1 * (2 * u1 / 2) + 0 + p.d11 * (4 * u1 ^ 3 / 4) + 0 +
        p.d12 * (2 * u1 * u2 ^ 2 / 2)) u1 := by
    refine (((((h1.div_const 2).const_mul p.d1).add (hasDerivAt_const u1 _)).add
      ((h2.div_const 4).const_mul p.d11)).add (hasDerivAt_const u1 _)).add
      (((h1.mul_const (u2 ^ 2)).div_const 2).const_mul p.d12)
  have heq : p.d1 * (2 * u1 / 2) + 0 + p.d11 * (4 * u1 ^ 3 / 4) + 0 +
      p.d12 * (2 * u1 * u2 ^ 2 / 2) = chemPot1 p u1 u2 := by
    unfold chemPot1
    ring
  rwa [heq] at hcomb

/-- Partial derivative of `energyDensity` with respect to $u_2$ equals `chemPot2`. -/
theorem hasDerivAt_energyDensity_snd (p : ModelParams) (u1 u2 : ℝ) :
    HasDerivAt (fun y ↦ energyDensity p u1 y) (chemPot2 p u1 u2) u2 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * u2) u2 := by
    simpa using (hasDerivAt_pow 2 u2)
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * u2 ^ 3) u2 := by
    simpa using (hasDerivAt_pow 4 u2)
  have hcomb : HasDerivAt (fun y : ℝ ↦
      p.d1 * (u1 ^ 2 / 2) + p.d2 * (y ^ 2 / 2) +
      p.d11 * (u1 ^ 4 / 4) + p.d22 * (y ^ 4 / 4) +
      p.d12 * (u1 ^ 2 * y ^ 2 / 2))
      (0 + p.d2 * (2 * u2 / 2) + 0 + p.d22 * (4 * u2 ^ 3 / 4) +
        p.d12 * (u1 ^ 2 * (2 * u2) / 2)) u2 := by
    refine (((((hasDerivAt_const u2 _).add ((h1.div_const 2).const_mul p.d2)).add
      (hasDerivAt_const u2 _)).add ((h2.div_const 4).const_mul p.d22)).add
      (((h1.const_mul (u1 ^ 2)).div_const 2).const_mul p.d12))
  have heq : 0 + p.d2 * (2 * u2 / 2) + 0 + p.d22 * (4 * u2 ^ 3 / 4) +
      p.d12 * (u1 ^ 2 * (2 * u2) / 2) = chemPot2 p u1 u2 := by
    unfold chemPot2
    ring
  rwa [heq] at hcomb

/-- Chain rule for the time derivative of the local free energy density along differentiable
curves $t \mapsto (u_1(t), u_2(t))$. -/
theorem hasDerivAt_energyDensity_comp (p : ModelParams) {u1 u2 : ℝ → ℝ} {du1 du2 t : ℝ}
    (hu1 : HasDerivAt u1 du1 t) (hu2 : HasDerivAt u2 du2 t) :
    HasDerivAt (fun s ↦ energyDensity p (u1 s) (u2 s))
      (chemPot1 p (u1 t) (u2 t) * du1 + chemPot2 p (u1 t) (u2 t) * du2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ u1 s ^ 2) (2 * u1 t ^ 1 * du1) t :=
    (hasDerivAt_pow 2 (u1 t)).comp t hu1
  have h2 : HasDerivAt (fun s : ℝ ↦ u2 s ^ 2) (2 * u2 t ^ 1 * du2) t :=
    (hasDerivAt_pow 2 (u2 t)).comp t hu2
  have h3 : HasDerivAt (fun s : ℝ ↦ u1 s ^ 4) (4 * u1 t ^ 3 * du1) t :=
    (hasDerivAt_pow 4 (u1 t)).comp t hu1
  have h4 : HasDerivAt (fun s : ℝ ↦ u2 s ^ 4) (4 * u2 t ^ 3 * du2) t :=
    (hasDerivAt_pow 4 (u2 t)).comp t hu2
  have hprod : HasDerivAt (fun s : ℝ ↦ u1 s ^ 2 * u2 s ^ 2)
      (2 * u1 t ^ 1 * du1 * u2 t ^ 2 + u1 t ^ 2 * (2 * u2 t ^ 1 * du2)) t :=
    h1.mul h2
  have hcomb :=
    (((((h1.div_const 2).const_mul p.d1).add ((h2.div_const 2).const_mul p.d2)).add
      ((h3.div_const 4).const_mul p.d11)).add ((h4.div_const 4).const_mul p.d22)).add
      ((hprod.div_const 2).const_mul p.d12)
  have heq : p.d1 * (2 * u1 t ^ 1 * du1 / 2) + p.d2 * (2 * u2 t ^ 1 * du2 / 2) +
      p.d11 * (4 * u1 t ^ 3 * du1 / 4) + p.d22 * (4 * u2 t ^ 3 * du2 / 4) +
      p.d12 * ((2 * u1 t ^ 1 * du1 * u2 t ^ 2 + u1 t ^ 2 * (2 * u2 t ^ 1 * du2)) / 2) =
      chemPot1 p (u1 t) (u2 t) * du1 + chemPot2 p (u1 t) (u2 t) * du2 := by
    unfold chemPot1 chemPot2
    ring
  rwa [heq] at hcomb

/-- Total free energy functional $E(u_1, u_2) = \int_{-L_x}^{L_x} \psi(u_1(x), u_2(x))\,dx$
on the spatial domain $\Omega = [-L_x, L_x]$. -/
noncomputable def energyFunctional (p : ModelParams) (u1 u2 : ℝ → ℝ) : ℝ :=
  ∫ x in (-p.Lx)..p.Lx, energyDensity p (u1 x) (u2 x)

/-- Non-negativity of the total free energy $E(u_1, u_2)$ when all diffusion coefficients
are non-negative. -/
theorem energyFunctional_nonneg {p : ModelParams} (hp : HasNonnegDiffusion p)
    (u1 u2 : ℝ → ℝ) :
    0 ≤ energyFunctional p u1 u2 := by
  unfold energyFunctional
  refine intervalIntegral.integral_nonneg (by linarith [p.hLx]) ?_
  intro x _
  exact energyDensity_nonneg hp (u1 x) (u2 x)

/-- Periodic integration by parts identity $\int_{-L_x}^{L_x} f(x) f''(x)\,dx
= -\int_{-L_x}^{L_x} (f'(x))^2\,dx$ for a $2 L_x$-periodic $C^2$ function $f$. -/
theorem intervalIntegral_mul_secondDeriv_eq_neg_sq {Lx : ℝ} {f : ℝ → ℝ}
    (hper0 : f Lx = f (-Lx)) (hper1 : deriv f Lx = deriv f (-Lx))
    (hf1 : ∀ x ∈ uIcc (-Lx) Lx, HasDerivAt f (deriv f x) x)
    (hf2 : ∀ x ∈ uIcc (-Lx) Lx, HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hc1 : ContinuousOn (deriv f) (uIcc (-Lx) Lx))
    (hc2 : ContinuousOn (deriv (deriv f)) (uIcc (-Lx) Lx)) :
    ∫ x in (-Lx)..Lx, f x * deriv (deriv f) x =
      - ∫ x in (-Lx)..Lx, (deriv f x) ^ 2 := by
  have hint1 : IntervalIntegrable (deriv f) volume (-Lx) Lx :=
    hc1.intervalIntegrable
  have hint2 : IntervalIntegrable (deriv (deriv f)) volume (-Lx) Lx :=
    hc2.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf1 hf2 hint1 hint2
  have hbnd : f Lx * deriv f Lx - f (-Lx) * deriv f (-Lx) = 0 := by
    rw [hper0, hper1, sub_self]
  rw [hibp, hbnd, zero_sub]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Classical $2 L_x$-periodic solution structure on an open time interval around $t_0$ for
the reaction-diffusion system $\partial_t u_i = \partial_{xx} \mu_i(u_1, u_2) + R_i(u_1, u_2)$. -/
structure IsPeriodicClassicalSolution (p : ModelParams) (u1 u2 : ℝ → ℝ → ℝ) (t0 : ℝ) where
  /-- Time radius $\delta > 0$ around $t_0$ on which the classical solution exists. -/
  δ : ℝ
  /-- Positivity of $\delta$. -/
  hδ : 0 < δ
  /-- Spatial $2 L_x$-periodicity of $u_1$. -/
  per1 : ∀ t x, u1 t (x + 2 * p.Lx) = u1 t x
  /-- Spatial $2 L_x$-periodicity of $u_2$. -/
  per2 : ∀ t x, u2 t (x + 2 * p.Lx) = u2 t x
  /-- Joint continuity of $u_1$ in $(t, x)$. -/
  cont_u1 : Continuous (Function.uncurry u1)
  /-- Joint continuity of $u_2$ in $(t, x)$. -/
  cont_u2 : Continuous (Function.uncurry u2)
  /-- Time differentiability of $u_1$ on $(t_0 - \delta, t_0 + \delta) \times [-L_x, L_x]$. -/
  hasDerivAt_t1 : ∀ t ∈ ball t0 δ, ∀ x ∈ Icc (-p.Lx) p.Lx,
    HasDerivAt (fun s ↦ u1 s x) (deriv (fun s ↦ u1 s x) t) t
  /-- Time differentiability of $u_2$ on $(t_0 - \delta, t_0 + \delta) \times [-L_x, L_x]$. -/
  hasDerivAt_t2 : ∀ t ∈ ball t0 δ, ∀ x ∈ Icc (-p.Lx) p.Lx,
    HasDerivAt (fun s ↦ u2 s x) (deriv (fun s ↦ u2 s x) t) t
  /-- Joint continuity of $\partial_t u_1$. -/
  cont_dt1 : Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ u1 s q.2) q.1)
  /-- Joint continuity of $\partial_t u_2$. -/
  cont_dt2 : Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ u2 s q.2) q.1)
  /-- First spatial differentiability of $\mu_1$ at $t_0$. -/
  hasDerivAt_x_mu1 : ∀ x ∈ uIcc (-p.Lx) p.Lx,
    HasDerivAt (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y))
      (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y)) x) x
  /-- Second spatial differentiability of $\mu_1$ at $t_0$. -/
  hasDerivAt_xx_mu1 : ∀ x ∈ uIcc (-p.Lx) p.Lx,
    HasDerivAt (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y)))
      (deriv (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y))) x) x
  /-- First spatial differentiability of $\mu_2$ at $t_0$. -/
  hasDerivAt_x_mu2 : ∀ x ∈ uIcc (-p.Lx) p.Lx,
    HasDerivAt (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y))
      (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y)) x) x
  /-- Second spatial differentiability of $\mu_2$ at $t_0$. -/
  hasDerivAt_xx_mu2 : ∀ x ∈ uIcc (-p.Lx) p.Lx,
    HasDerivAt (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y)))
      (deriv (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y))) x) x
  /-- Continuity of $\partial_x \mu_1$ at $t_0$. -/
  cont_dx_mu1 : ContinuousOn (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y))) (uIcc (-p.Lx) p.Lx)
  /-- Continuity of $\partial_{xx} \mu_1$ at $t_0$. -/
  cont_dxx_mu1 :
    ContinuousOn (deriv (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y)))) (uIcc (-p.Lx) p.Lx)
  /-- Continuity of $\partial_x \mu_2$ at $t_0$. -/
  cont_dx_mu2 : ContinuousOn (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y))) (uIcc (-p.Lx) p.Lx)
  /-- Continuity of $\partial_{xx} \mu_2$ at $t_0$. -/
  cont_dxx_mu2 :
    ContinuousOn (deriv (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y)))) (uIcc (-p.Lx) p.Lx)
  /-- First PDE equation $\partial_t u_1 = \partial_{xx} \mu_1 + R_1$ at $t_0$. -/
  pde1 : ∀ x ∈ Icc (-p.Lx) p.Lx,
    deriv (fun s ↦ u1 s x) t0 =
      deriv (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y))) x +
        reaction1 p (u1 t0 x) (u2 t0 x)
  /-- Second PDE equation $\partial_t u_2 = \partial_{xx} \mu_2 + R_2$ at $t_0$. -/
  pde2 : ∀ x ∈ Icc (-p.Lx) p.Lx,
    deriv (fun s ↦ u2 s x) t0 =
      deriv (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y))) x +
        reaction2 p (u1 t0 x) (u2 t0 x)

private lemma periodic_deriv_endpoints {Lx : ℝ} {g : ℝ → ℝ}
    (hper : ∀ x, g (x + 2 * Lx) = g x) :
    g Lx = g (-Lx) ∧ deriv g Lx = deriv g (-Lx) := by
  have hshift : (fun y ↦ g (y + 2 * Lx)) = g := funext hper
  have h0 : g Lx = g (-Lx) := by
    have := hper (-Lx)
    have harg : -Lx + 2 * Lx = Lx := by ring
    rwa [harg] at this
  have hd : deriv g Lx = deriv g (-Lx) := by
    have hcomp : deriv (fun y ↦ g (y + 2 * Lx)) (-Lx) = deriv g (-Lx + 2 * Lx) :=
      deriv_comp_add_const g (2 * Lx) (-Lx)
    rw [hshift] at hcomp
    have harg : -Lx + 2 * Lx = Lx := by ring
    rw [harg] at hcomp
    exact hcomp.symm
  exact ⟨h0, hd⟩

private lemma hasDerivAt_energyFunctional_integral {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hsol : IsPeriodicClassicalSolution p u1 u2 t0) :
    HasDerivAt (fun t ↦ energyFunctional p (u1 t) (u2 t))
      (∫ x in (-p.Lx)..p.Lx,
        (chemPot1 p (u1 t0 x) (u2 t0 x) * deriv (fun s ↦ u1 s x) t0 +
         chemPot2 p (u1 t0 x) (u2 t0 x) * deriv (fun s ↦ u2 s x) t0)) t0 := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ energyDensity p (u1 t x) (u2 t x)
  let F' : ℝ → ℝ → ℝ := fun t x ↦
    chemPot1 p (u1 t x) (u2 t x) * deriv (fun s ↦ u1 s x) t +
    chemPot2 p (u1 t x) (u2 t x) * deriv (fun s ↦ u2 s x) t
  have hu1_cont : Continuous (fun q : ℝ × ℝ ↦ u1 q.1 q.2) := hsol.cont_u1
  have hu2_cont : Continuous (fun q : ℝ × ℝ ↦ u2 q.1 q.2) := hsol.cont_u2
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous (fun q : ℝ × ℝ ↦
      p.d1 * (u1 q.1 q.2 ^ 2 / 2) + p.d2 * (u2 q.1 q.2 ^ 2 / 2) +
      p.d11 * (u1 q.1 q.2 ^ 4 / 4) + p.d22 * (u2 q.1 q.2 ^ 4 / 4) +
      p.d12 * (u1 q.1 q.2 ^ 2 * u2 q.1 q.2 ^ 2 / 2))
    fun_prop
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hdt1 := hsol.cont_dt1
    have hdt2 := hsol.cont_dt2
    change Continuous (fun q : ℝ × ℝ ↦
      (p.d1 * u1 q.1 q.2 + p.d11 * u1 q.1 q.2 ^ 3 + p.d12 * u2 q.1 q.2 ^ 2 * u1 q.1 q.2) *
        deriv (fun s ↦ u1 s q.2) q.1 +
      (p.d2 * u2 q.1 q.2 + p.d22 * u2 q.1 q.2 ^ 3 + p.d12 * u1 q.1 q.2 ^ 2 * u2 q.1 q.2) *
        deriv (fun s ↦ u2 s q.2) q.1)
    fun_prop
  let r : ℝ := hsol.δ / 2
  have hr : 0 < r := half_pos hsol.hδ
  let K : Set (ℝ × ℝ) := closedBall t0 r ×ˢ Icc (-p.Lx) p.Lx
  have hK_compact : IsCompact K := (isCompact_closedBall t0 r).prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(t0, 0), mem_closedBall_self hr.le, by linarith [p.hLx], by linarith [p.hLx]⟩
  obtain ⟨⟨tm, xm⟩, _, hmax⟩ :=
    hK_compact.exists_isMaxOn hK_ne (continuous_norm.comp hF'_cont).continuousOn
  let B : ℝ := ‖F' tm xm‖
  let μ : Measure ℝ := volume.restrict (Ioc (-p.Lx) p.Lx)
  have hF_t0 : Continuous (F t0) :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  have hF'_t0 : Continuous (F' t0) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id)
  have hmeas : ∀ᶠ t in nhds t0, AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id) : Continuous (F t)).aestronglyMeasurable
  have hint_t0 : Integrable (F t0) μ :=
    hF_t0.integrableOn_Ioc
  have hF'_meas : AEStronglyMeasurable (F' t0) μ :=
    hF'_t0.aestronglyMeasurable
  have hdom : ∀ᵐ x ∂μ, ∀ t ∈ ball t0 r, ‖F' t x‖ ≤ B := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx t ht ↦ ?_
    exact hmax (⟨ball_subset_closedBall ht, hx.1.le, hx.2⟩ : (t, x) ∈ K)
  have hbound_int : Integrable (fun _ : ℝ ↦ B) μ := integrableOn_const (by simp)
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ ball t0 r, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx t ht ↦ ?_
    have ht_δ : t ∈ ball t0 hsol.δ := ball_subset_ball (by dsimp [r]; linarith [hsol.hδ]) ht
    have hx_icc : x ∈ Icc (-p.Lx) p.Lx := ⟨hx.1.le, hx.2⟩
    exact hasDerivAt_energyDensity_comp p
      (hsol.hasDerivAt_t1 t ht_δ x hx_icc) (hsol.hasDerivAt_t2 t ht_δ x hx_icc)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t0 hr)
    hmeas hint_t0 hF'_meas hdom hbound_int hdiff
  have hle : -p.Lx ≤ p.Lx := by linarith [p.hLx]
  have hEq_fn : (fun t ↦ ∫ x, F t x ∂μ) = (fun t ↦ energyFunctional p (u1 t) (u2 t)) := by
    ext t
    unfold energyFunctional F μ
    rw [intervalIntegral.integral_of_le hle]
  rw [hEq_fn, ← intervalIntegral.integral_of_le hle] at hparam
  exact hparam.2

private lemma integral_chemPot_mul_dt_eq {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hsol : IsPeriodicClassicalSolution p u1 u2 t0) :
    (∫ x in (-p.Lx)..p.Lx,
      (chemPot1 p (u1 t0 x) (u2 t0 x) * deriv (fun s ↦ u1 s x) t0 +
       chemPot2 p (u1 t0 x) (u2 t0 x) * deriv (fun s ↦ u2 s x) t0)) =
      - (∫ x in (-p.Lx)..p.Lx,
            (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y)) x) ^ 2) -
       (∫ x in (-p.Lx)..p.Lx,
            (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y)) x) ^ 2) +
       ∫ x in (-p.Lx)..p.Lx,
         (reaction1 p (u1 t0 x) (u2 t0 x) * chemPot1 p (u1 t0 x) (u2 t0 x) +
          reaction2 p (u1 t0 x) (u2 t0 x) * chemPot2 p (u1 t0 x) (u2 t0 x)) := by
  have hle : -p.Lx ≤ p.Lx := by linarith [p.hLx]
  let μ1 : ℝ → ℝ := fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y)
  let μ2 : ℝ → ℝ := fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y)
  have hper_μ1 : ∀ x, μ1 (x + 2 * p.Lx) = μ1 x := fun x ↦ by
    simp [μ1, hsol.per1 t0 x, hsol.per2 t0 x]
  have hper_μ2 : ∀ x, μ2 (x + 2 * p.Lx) = μ2 x := fun x ↦ by
    simp [μ2, hsol.per1 t0 x, hsol.per2 t0 x]
  obtain ⟨hμ1_0, hμ1_1⟩ := periodic_deriv_endpoints hper_μ1
  obtain ⟨hμ2_0, hμ2_1⟩ := periodic_deriv_endpoints hper_μ2
  have hibp1 := intervalIntegral_mul_secondDeriv_eq_neg_sq hμ1_0 hμ1_1
    hsol.hasDerivAt_x_mu1 hsol.hasDerivAt_xx_mu1 hsol.cont_dx_mu1 hsol.cont_dxx_mu1
  have hibp2 := intervalIntegral_mul_secondDeriv_eq_neg_sq hμ2_0 hμ2_1
    hsol.hasDerivAt_x_mu2 hsol.hasDerivAt_xx_mu2 hsol.cont_dx_mu2 hsol.cont_dxx_mu2
  have hpt : EqOn
      (fun x ↦ μ1 x * deriv (fun s ↦ u1 s x) t0 + μ2 x * deriv (fun s ↦ u2 s x) t0)
      (fun x ↦ μ1 x * deriv (deriv μ1) x + μ2 x * deriv (deriv μ2) x +
        (reaction1 p (u1 t0 x) (u2 t0 x) * μ1 x +
         reaction2 p (u1 t0 x) (u2 t0 x) * μ2 x)) (uIcc (-p.Lx) p.Lx) := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    dsimp only [μ1, μ2]
    rw [hsol.pde1 x hx, hsol.pde2 x hx]
    ring
  rw [intervalIntegral.integral_congr hpt]
  have hc1 : Continuous (u1 t0) := hsol.cont_u1.comp (continuous_const.prodMk continuous_id)
  have hc2 : Continuous (u2 t0) := hsol.cont_u2.comp (continuous_const.prodMk continuous_id)
  have hi1 : IntervalIntegrable (fun x ↦ μ1 x * deriv (deriv μ1) x) volume (-p.Lx) p.Lx := by
    have hμ1_cont : ContinuousOn μ1 (uIcc (-p.Lx) p.Lx) := by
      unfold μ1 chemPot1
      fun_prop
    exact (hμ1_cont.mul hsol.cont_dxx_mu1).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x ↦ μ2 x * deriv (deriv μ2) x) volume (-p.Lx) p.Lx := by
    have hμ2_cont : ContinuousOn μ2 (uIcc (-p.Lx) p.Lx) := by
      unfold μ2 chemPot2
      fun_prop
    exact (hμ2_cont.mul hsol.cont_dxx_mu2).intervalIntegrable
  have hi3 : IntervalIntegrable (fun x ↦
      reaction1 p (u1 t0 x) (u2 t0 x) * μ1 x +
      reaction2 p (u1 t0 x) (u2 t0 x) * μ2 x) volume (-p.Lx) p.Lx := by
    have hcont : Continuous (fun x ↦
        reaction1 p (u1 t0 x) (u2 t0 x) * μ1 x +
        reaction2 p (u1 t0 x) (u2 t0 x) * μ2 x) := by
      unfold μ1 μ2 chemPot1 chemPot2 reaction1 reaction2
      fun_prop
    exact hcont.intervalIntegrable (-p.Lx) p.Lx
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, hibp1, hibp2]
  dsimp only [μ1, μ2]
  ring

/-- Energy balance law (`\label{dE}`): along any periodic classical solution $(u_1, u_2)$ of
the reaction-diffusion system (`\label{model}`),
$\frac{d}{dt} E(t) = -\sum_{i=1}^2 \|\partial_x \mu_i\|_{L^2(\Omega)}^2
+ \sum_{i=1}^2 \langle R_i, \mu_i \rangle_{L^2(\Omega)}$. -/
theorem hasDerivAt_energyFunctional {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hsol : IsPeriodicClassicalSolution p u1 u2 t0) :
    HasDerivAt (fun t ↦ energyFunctional p (u1 t) (u2 t))
      (- (∫ x in (-p.Lx)..p.Lx,
            (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y)) x) ^ 2) -
       (∫ x in (-p.Lx)..p.Lx,
            (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y)) x) ^ 2) +
       ∫ x in (-p.Lx)..p.Lx,
         (reaction1 p (u1 t0 x) (u2 t0 x) * chemPot1 p (u1 t0 x) (u2 t0 x) +
          reaction2 p (u1 t0 x) (u2 t0 x) * chemPot2 p (u1 t0 x) (u2 t0 x))) t0 := by
  have h1 := hasDerivAt_energyFunctional_integral hsol
  rw [integral_chemPot_mul_dt_eq hsol] at h1
  exact h1

/-- In the pure self- and cross-diffusion case ($\eta = 0$), the time derivative of the total
energy functional is non-positive ($\frac{d}{dt} E(t) \le 0$). -/
theorem deriv_energyFunctional_nonpos_of_eta_zero {p : ModelParams} (hη : p.η = 0)
    {u1 u2 : ℝ → ℝ → ℝ} {t0 : ℝ} (hsol : IsPeriodicClassicalSolution p u1 u2 t0) :
    deriv (fun t ↦ energyFunctional p (u1 t) (u2 t)) t0 ≤ 0 := by
  rw [(hasDerivAt_energyFunctional hsol).deriv]
  have hle : -p.Lx ≤ p.Lx := by linarith [p.hLx]
  have hreac : ∫ x in (-p.Lx)..p.Lx,
      (reaction1 p (u1 t0 x) (u2 t0 x) * chemPot1 p (u1 t0 x) (u2 t0 x) +
       reaction2 p (u1 t0 x) (u2 t0 x) * chemPot2 p (u1 t0 x) (u2 t0 x)) = 0 := by
    simp [reaction1, reaction2, hη]
  have hsq1 : 0 ≤ ∫ x in (-p.Lx)..p.Lx,
      (deriv (fun y ↦ chemPot1 p (u1 t0 y) (u2 t0 y)) x) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun x _ ↦ sq_nonneg _
  have hsq2 : 0 ≤ ∫ x in (-p.Lx)..p.Lx,
      (deriv (fun y ↦ chemPot2 p (u1 t0 y) (u2 t0 y)) x) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun x _ ↦ sq_nonneg _
  linarith

/-- Non-vacuity witness: the trivial spatially homogeneous state $(u_1, u_2) \equiv (0, 0)$ is a
periodic classical solution of (`\label{model}`) for every parameter configuration. -/
noncomputable def isPeriodicClassicalSolution_zero (p : ModelParams) (t0 : ℝ) :
    IsPeriodicClassicalSolution p (fun _ _ ↦ 0) (fun _ _ ↦ 0) t0 where
  δ := 1
  hδ := zero_lt_one
  per1 _ _ := rfl
  per2 _ _ := rfl
  cont_u1 := continuous_const
  cont_u2 := continuous_const
  hasDerivAt_t1 t _ _ _ := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
  hasDerivAt_t2 t _ _ _ := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
  cont_dt1 := by simp only [deriv_const']; exact continuous_const
  cont_dt2 := by simp only [deriv_const']; exact continuous_const
  hasDerivAt_x_mu1 x _ := by
    have h0 : (fun _ : ℝ ↦ chemPot1 p 0 0) = fun _ : ℝ ↦ (0 : ℝ) := by ext; simp
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp)
  hasDerivAt_xx_mu1 x _ := by
    have h0 : deriv (fun _ : ℝ ↦ chemPot1 p 0 0) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext; simp [chemPot1]
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp)
  hasDerivAt_x_mu2 x _ := by
    have h0 : (fun _ : ℝ ↦ chemPot2 p 0 0) = fun _ : ℝ ↦ (0 : ℝ) := by ext; simp
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp)
  hasDerivAt_xx_mu2 x _ := by
    have h0 : deriv (fun _ : ℝ ↦ chemPot2 p 0 0) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext; simp [chemPot2]
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp)
  cont_dx_mu1 := by
    have h0 : deriv (fun _ : ℝ ↦ chemPot1 p 0 0) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext; simp [chemPot1]
    rw [h0]
    exact continuousOn_const
  cont_dxx_mu1 := by
    have h0 : deriv (deriv (fun _ : ℝ ↦ chemPot1 p 0 0)) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext; simp [chemPot1]
    rw [h0]
    exact continuousOn_const
  cont_dx_mu2 := by
    have h0 : deriv (fun _ : ℝ ↦ chemPot2 p 0 0) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext; simp [chemPot2]
    rw [h0]
    exact continuousOn_const
  cont_dxx_mu2 := by
    have h0 : deriv (deriv (fun _ : ℝ ↦ chemPot2 p 0 0)) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext; simp [chemPot2]
    rw [h0]
    exact continuousOn_const
  pde1 x _ := by simp [chemPot1, reaction1]
  pde2 x _ := by simp [chemPot2, reaction2]

end Papers.arxiv_2412_17076
