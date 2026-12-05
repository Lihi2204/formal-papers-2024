module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Kogan, "The exact travelling wave
   solutions of a KPP equation", arXiv:2410.12873 (v1), https://arxiv.org/abs/2410.12873, DOI:
   https://doi.org/10.3390/sym1010000. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SemilinearHeat.WeakMild
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Generalized Duffing–Van der Pol and Burgers–Huxley Equations

Formalizes Appendices A and B of Eugene Kogan, "The exact travelling wave solutions of a KPP
equation" (`arXiv:2410.12873v1`):

1. **Appendix A (`\label{kudr}`, `\ref{xxx}`–`\ref{xx}`)**:
   - First-order phase-plane reduction (`\ref{px}`, `\ref{yyy}`) of the generalized
     Duffing–Van der Pol equation `X_{tt} + (a - b F_X) X_t = F(X)` (`\ref{xxx}`), showing that
     `p(X) = b F(X)` (`\ref{zzz}`) solves `p p_X + (a - b F_X) p = F(X)` under `a b = 1`
     (`\ref{ab}`), and that any trajectory solving `X_t = b F(X)` satisfies `\ref{xxx}`.
   - Implicit quadrature formula `\ref{i}` (`∫_{X(t₁)}^{X(t₂)} dX / (b F(X)) = t₂ - t₁`) along
     non-equilibrium segments.
   - Kudryashov's specialization (`\ref{xx}`) `X_{tt} + (α + β X^2) X_t = g X - X^3` under the
     fine-tuned friction relation `α = 3 / β - β g / 3`, proving that the exact closed-form
     trajectory `kudryashovSol β g t = √g / √(1 - exp(-2 β g t / 3))` satisfies both the
     first-order ODE `X' = (β / 3)(g X - X^3)` and the second-order ODE `\ref{xx}` for `t > 0`.

2. **Appendix B (`\label{bh}`, `\ref{866c}`–`\ref{8}`)**:
   - Exact traveling-wave parameters `bhSlope`, `bhWaveSpeed`, phase profile `bhPhase`, and wave
     profile `bhWave` for the generalized Burgers–Huxley PDE
     `u_t - λ u^n u_x - u_{xx} = u (1 - u^n) (u^n + a)` (`\ref{866c}`).
   - Verification of the Abel equation of the second kind `\ref{ppc}` on `(0, ∞)`, smoothness,
     strict monotonicity, `(0, 1)` range bounds, boundary limits at `±∞`, first- and second-order
     traveling-wave ODEs, and the full Burgers–Huxley PDE `\ref{866c}` for
     `TauCeti.PDE.travelingWaveSol (bhWave lam n) (bhWaveSpeed lam n a)`.
   - Specialization at `a = 0` to the generalized Huxley PDE
     `u_t - λ u^n u_x - u_{xx} = u^{n+1} (1 - u^n)` (`\ref{8}`).

## Main declarations

* `Papers.arxiv_2410_12873.duffingFirstOrder_of_mul_eq_one`: first-order phase-plane identity
  (`\ref{yyy}`, `\ref{zzz}`, `\ref{ab}`).
* `Papers.arxiv_2410_12873.duffingSecondOrder_of_hasDerivAt`: second-order generalized
  Duffing–Van der Pol ODE (`\ref{xxx}`).
* `Papers.arxiv_2410_12873.duffing_quadrature`: quadrature relation (`\ref{i}`).
* `Papers.arxiv_2410_12873.kudryashovSol`,
  `Papers.arxiv_2410_12873.deriv_kudryashovSol`,
  `Papers.arxiv_2410_12873.kudryashovSol_second_order_ode`: Kudryashov's closed-form solution
  and ODE verifications (`\ref{xx}`).
* `Papers.arxiv_2410_12873.bhSlope`, `Papers.arxiv_2410_12873.bhWaveSpeed`,
  `Papers.arxiv_2410_12873.bhPhase`, `Papers.arxiv_2410_12873.bhWave`: Burgers–Huxley
  traveling-wave carriers (`\ref{kkkc}`, `\ref{kkk}`, `\ref{pmx}`, `\ref{mm}`).
* `Papers.arxiv_2410_12873.bhPhase_abel_ode`,
  `Papers.arxiv_2410_12873.bhWave_second_order_ode`,
  `Papers.arxiv_2410_12873.bhWave_burgersHuxley_pde`,
  `Papers.arxiv_2410_12873.bhWave_huxley_pde`: Abel ODE, traveling-wave ODE, generalized
  Burgers–Huxley PDE (`\ref{866c}`), and generalized Huxley PDE (`\ref{8}`).

## Source correspondence

* Appendix A (`\label{kudr}`, `\ref{xxx}`–`\ref{xx}`, lines 414–485):
  `duffingFirstOrder_of_mul_eq_one`, `duffingSecondOrder_of_hasDerivAt`, `duffing_quadrature`,
  `kudryashovSol`, `deriv_kudryashovSol`, `kudryashovSol_second_order_ode`,
  `tendsto_kudryashovSol_atTop`.
* Appendix B (`\label{bh}`, `\ref{866c}`–`\ref{8}`, lines 490–524):
  `bhSlope`, `bhWaveSpeed`, `bhPhase`, `bhPhase_zero`, `bhPhase_one`, `bhWave`, `bhSlope_pos`,
  `bhSlope_quad`, `bhPhase_abel_ode`, `contDiff_bhWave`, `bhWave_mem_Ioo`, `strictAnti_bhWave`,
  `tendsto_bhWave_atBot`, `tendsto_bhWave_atTop`, `deriv_bhWave`, `bhWave_second_order_ode`,
  `bhWave_burgersHuxley_pde`, `bhWave_huxley_pde`.
-/

open Filter MeasureTheory Real Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2410_12873

public section

noncomputable section

/-! ### Appendix A: Generalized Duffing–Van der Pol equation -/

/-- First-order reduction (`\ref{px}`, `\ref{yyy}`, `\ref{zzz}`, `\ref{ab}`): if `p = b • F` and
`a * b = 1`, then `p(X) p'(X) + (a - b F'(X)) p(X) = F(X)` at every point where `F` is
differentiable. -/
theorem duffingFirstOrder_of_mul_eq_one {F p : ℝ → ℝ} {a b X : ℝ}
    (hp : p = fun s ↦ b * F s) (hab : a * b = 1) (hF : DifferentiableAt ℝ F X) :
    p X * deriv p X + (a - b * deriv F X) * p X = F X := by
  subst hp
  have hp' : HasDerivAt (fun s ↦ b * F s) (b * deriv F X) X := hF.hasDerivAt.const_mul b
  rw [hp'.deriv]
  calc
    b * F X * (b * deriv F X) + (a - b * deriv F X) * (b * F X)
      = (a * b) * F X := by ring
    _ = F X := by rw [hab, one_mul]

/-- Second-order generalized Duffing–Van der Pol trajectory (`\ref{xxx}`): if `a * b = 1` and
`X'(t) = b F(X(t))` everywhere with `F` differentiable along `X`, then `X` satisfies
`X''(t) + (a - b F'(X(t))) X'(t) = F(X(t))` for all `t`. -/
theorem duffingSecondOrder_of_hasDerivAt {F X : ℝ → ℝ} {a b : ℝ} (hab : a * b = 1)
    (hF : ∀ t, DifferentiableAt ℝ F (X t))
    (hX : ∀ t, HasDerivAt X (b * F (X t)) t) (t : ℝ) :
    deriv (deriv X) t + (a - b * deriv F (X t)) * deriv X t = F (X t) := by
  have hderivX : deriv X = fun s ↦ b * F (X s) := funext fun s ↦ (hX s).deriv
  have hd2 : HasDerivAt (deriv X) (b * (deriv F (X t) * (b * F (X t)))) t := by
    rw [hderivX]
    exact (((hF t).hasDerivAt.comp t (hX t)).const_mul b)
  rw [hd2.deriv, (hX t).deriv]
  calc
    b * (deriv F (X t) * (b * F (X t))) + (a - b * deriv F (X t)) * (b * F (X t))
      = (a * b) * F (X t) := by ring
    _ = F (X t) := by rw [hab, one_mul]

/-- Quadrature formula (`\ref{i}`) for a trajectory satisfying `X'(t) = b F(X(t)) ≠ 0` on
`[[t₁, t₂]]`: integrating `(b F(X))⁻¹` from `X(t₁)` to `X(t₂)` recovers the elapsed time
`t₂ - t₁`. -/
theorem duffing_quadrature {F X : ℝ → ℝ} {b t₁ t₂ : ℝ}
    (hX : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt X (b * F (X t)) t ∧ b * F (X t) ≠ 0)
    (hcont : ContinuousOn (fun s ↦ (b * F s)⁻¹) (X '' Set.uIcc t₁ t₂)) :
    ∫ s in X t₁..X t₂, (b * F s)⁻¹ = t₂ - t₁ := by
  have hX_cont : ContinuousOn X (Set.uIcc t₁ t₂) := fun t ht ↦
    (hX t ht).1.continuousAt.continuousWithinAt
  have hderiv_cont : ContinuousOn (fun t ↦ b * F (X t)) (Set.uIcc t₁ t₂) := by
    have hinv_comp : ContinuousOn (fun t ↦ (b * F (X t))⁻¹) (Set.uIcc t₁ t₂) :=
      hcont.comp hX_cont (Set.mapsTo_image X (Set.uIcc t₁ t₂))
    have h_inv_inv : ContinuousOn (fun t ↦ ((b * F (X t))⁻¹)⁻¹) (Set.uIcc t₁ t₂) :=
      hinv_comp.inv₀ fun t ht ↦ inv_ne_zero (hX t ht).2
    exact h_inv_inv.congr fun t _ ↦ (inv_inv (b * F (X t))).symm
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun t ht ↦ (hX t ht).1) hderiv_cont hcont]
  have hcongr : Set.EqOn (fun t ↦ ((fun s ↦ (b * F s)⁻¹) ∘ X) t * (b * F (X t)))
      (fun _ ↦ (1 : ℝ)) (Set.uIcc t₁ t₂) := fun t ht ↦ inv_mul_cancel₀ (hX t ht).2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]

/-- Kudryashov's exact trajectory (`\ref{xx}`, line 484) for the Duffing–Van der Pol equation
`X_{tt} + (α + β X^2) X_t = g X - X^3` at `α = 3 / β - β g / 3`. -/
def kudryashovSol (β g t : ℝ) : ℝ :=
  Real.sqrt g / Real.sqrt (1 - Real.exp (-2 * β * g * t / 3))

/-- Unapplied definitional equality for `kudryashovSol`. -/
theorem kudryashovSol_def (β g : ℝ) :
    kudryashovSol β g = fun t ↦ Real.sqrt g / Real.sqrt (1 - Real.exp (-2 * β * g * t / 3)) := by
  rfl

/-- Pointwise evaluation of `kudryashovSol`. -/
@[simp, grind =]
theorem kudryashovSol_apply (β g t : ℝ) :
    kudryashovSol β g t = Real.sqrt g / Real.sqrt (1 - Real.exp (-2 * β * g * t / 3)) := by
  rfl

private lemma kudryashov_denom_pos {β g t : ℝ} (hβ : 0 < β) (hg : 0 < g) (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * β * g * t / 3) := by
  have hneg : -2 * β * g * t / 3 < 0 := by
    have hpos : 0 < 2 * β * g * t / 3 := by positivity
    linarith
  linarith [Real.exp_lt_one_iff.mpr hneg]

private lemma hasDerivAt_kudryashovSol {β g t : ℝ} (hβ : 0 < β) (hg : 0 < g) (ht : 0 < t) :
    HasDerivAt (kudryashovSol β g)
      ((β / 3) * (g * kudryashovSol β g t - kudryashovSol β g t ^ 3)) t := by
  set E := Real.exp (-2 * β * g * t / 3)
  set D := 1 - E
  have hD : 0 < D := kudryashov_denom_pos hβ hg ht
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hlin : HasDerivAt (fun s ↦ -2 * β * g * s / 3) (-2 * β * g / 3) t := by
    have h1 := ((hasDerivAt_id t).const_mul (-2 * β * g)).div_const (3 : ℝ)
    exact h1.congr_deriv (by ring)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * β * g * s / 3)) (E * (-2 * β * g / 3)) t :=
    hlin.exp
  have hsub : HasDerivAt (fun s ↦ 1 - Real.exp (-2 * β * g * s / 3))
      (0 - E * (-2 * β * g / 3)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 - Real.exp (-2 * β * g * s / 3)))
      ((0 - E * (-2 * β * g / 3)) / (2 * Real.sqrt D)) t :=
    hsub.sqrt hD.ne'
  have hinv : HasDerivAt (fun s ↦ (Real.sqrt (1 - Real.exp (-2 * β * g * s / 3)))⁻¹)
      (-((0 - E * (-2 * β * g / 3)) / (2 * Real.sqrt D)) / (Real.sqrt D) ^ 2) t :=
    hsqrt.inv hsD.ne'
  have hquot : HasDerivAt (kudryashovSol β g)
      (Real.sqrt g *
        (-((0 - E * (-2 * β * g / 3)) / (2 * Real.sqrt D)) / (Real.sqrt D) ^ 2)) t := by
    rw [kudryashovSol_def]
    simpa only [div_eq_mul_inv] using hinv.const_mul (Real.sqrt g)
  refine hquot.congr_deriv ?_
  rw [kudryashovSol_apply]
  change Real.sqrt g * (-((0 - E * (-2 * β * g / 3)) / (2 * Real.sqrt D)) / (Real.sqrt D) ^ 2) =
    (β / 3) * (g * (Real.sqrt g / Real.sqrt D) - (Real.sqrt g / Real.sqrt D) ^ 3)
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hsqg : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  have hED : E = 1 - D := by simp [D]
  have hsD_ne : Real.sqrt D ≠ 0 := hsD.ne'
  field_simp [hsD_ne]
  rw [hsqD, hsqg, hED]
  ring

/-- First-order ODE satisfied by Kudryashov's solution for `t > 0`:
`X'(t) = (β / 3) (g X(t) - X(t)^3)`. -/
theorem deriv_kudryashovSol {β g t : ℝ} (hβ : 0 < β) (hg : 0 < g) (ht : 0 < t) :
    deriv (kudryashovSol β g) t =
      (β / 3) * (g * kudryashovSol β g t - kudryashovSol β g t ^ 3) :=
  (hasDerivAt_kudryashovSol hβ hg ht).deriv

/-- Second-order Duffing–Van der Pol ODE (`\ref{xx}`, lines 468–485): for `β > 0`, `g > 0`, and
`α = 3 / β - β * g / 3`, `kudryashovSol β g` satisfies
`X''(t) + (α + β X(t)^2) X'(t) = g X(t) - X(t)^3` for all `t > 0`. -/
theorem kudryashovSol_second_order_ode {α β g t : ℝ} (hβ : 0 < β) (hg : 0 < g)
    (hα : α = 3 / β - β * g / 3) (ht : 0 < t) :
    deriv (deriv (kudryashovSol β g)) t +
        (α + β * kudryashovSol β g t ^ 2) * deriv (kudryashovSol β g) t =
      g * kudryashovSol β g t - kudryashovSol β g t ^ 3 := by
  set X := kudryashovSol β g
  have hdX : HasDerivAt X ((β / 3) * (g * X t - X t ^ 3)) t :=
    hasDerivAt_kudryashovSol hβ hg ht
  have hev : deriv X =ᶠ[𝓝 t] fun s ↦ (β / 3) * (g * X s - X s ^ 3) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using deriv_kudryashovSol hβ hg hs
  have hpoly : HasDerivAt (fun u : ℝ ↦ g * u - u ^ 3) (g - 3 * X t ^ 2) (X t) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ g * u) (g * 1) (X t) :=
      (hasDerivAt_id (X t)).const_mul g
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 3) ((3 : ℕ) * X t ^ (3 - 1) * 1) (X t) :=
      HasDerivAt.pow (hasDerivAt_id (X t)) 3
    exact (h1.sub h2).congr_deriv (by norm_num)
  have hd2_rhs : HasDerivAt (fun s ↦ (β / 3) * (g * X s - X s ^ 3))
      ((β / 3) * ((g - 3 * X t ^ 2) * ((β / 3) * (g * X t - X t ^ 3)))) t :=
    (hpoly.comp t hdX).const_mul (β / 3)
  have hd2 : deriv (deriv X) t =
      (β / 3) * ((g - 3 * X t ^ 2) * ((β / 3) * (g * X t - X t ^ 3))) := by
    rw [hev.deriv_eq, hd2_rhs.deriv]
  rw [hd2, hdX.deriv, hα]
  have hβ_ne : β ≠ 0 := hβ.ne'
  field_simp [hβ_ne]
  ring

/-- Infinite-future limit (`t → +∞`) of Kudryashov's trajectory (`\ref{xx}`, lines 463 & 484):
`kudryashovSol β g t → √g`, the positive potential minimum of `F(X) = g X - X^3`. -/
theorem tendsto_kudryashovSol_atTop {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    Tendsto (kudryashovSol β g) atTop (𝓝 (Real.sqrt g)) := by
  rw [kudryashovSol_def]
  have hc : -2 * β * g / 3 < 0 := by
    have hpos : 0 < 2 * β * g / 3 := by positivity
    linarith
  have hlin : Tendsto (fun t : ℝ ↦ -2 * β * g * t / 3) atTop atBot := by
    have h1 := Filter.tendsto_id.const_mul_atTop_of_neg hc
    refine h1.congr fun t ↦ ?_
    change -2 * β * g / 3 * t = -2 * β * g * t / 3
    ring
  have hexp : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * β * g * t / 3)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hlin)
  rw [sub_zero] at hexp
  have hsqrt :
      Tendsto (fun t : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * β * g * t / 3))) atTop (𝓝 1) := by
    have hcomp := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hexp
    rwa [Real.sqrt_one] at hcomp
  have hdiv := (tendsto_const_nhds (x := Real.sqrt g)).div hsqrt one_ne_zero
  rwa [div_one] at hdiv

/-! ### Appendix B: Generalized Burgers–Huxley and Huxley equations -/

/-- Positive root `P` (`\ref{kkkc}`, line 516) of `(n + 1) P^2 + λ P = 1` governing the phase
profile of the generalized Burgers–Huxley traveling wave. -/
def bhSlope (lam n : ℝ) : ℝ :=
  (Real.sqrt (lam ^ 2 + 4 * (n + 1)) - lam) / (2 * (n + 1))

/-- Unapplied definitional equality for `bhSlope`. -/
theorem bhSlope_def (lam n : ℝ) :
    bhSlope lam n = (Real.sqrt (lam ^ 2 + 4 * (n + 1)) - lam) / (2 * (n + 1)) := by
  rfl

/-- Wave speed `c = P + a / P` (`\ref{kkk}`, line 230 & 512) of the generalized Burgers–Huxley
traveling wave. -/
def bhWaveSpeed (lam n a : ℝ) : ℝ :=
  bhSlope lam n + a / bhSlope lam n

/-- Unapplied definitional equality for `bhWaveSpeed`. -/
theorem bhWaveSpeed_def (lam n a : ℝ) :
    bhWaveSpeed lam n a = bhSlope lam n + a / bhSlope lam n := by
  rfl

/-- Phase-plane profile `p(u) = P u (u^n - 1)` (`\ref{pmx}`, line 220 & 511) for the generalized
Burgers–Huxley Abel equation. -/
def bhPhase (lam n u : ℝ) : ℝ :=
  bhSlope lam n * u * (u ^ n - 1)

/-- Unapplied definitional equality for `bhPhase`. -/
theorem bhPhase_def (lam n : ℝ) :
    bhPhase lam n = fun u ↦ bhSlope lam n * u * (u ^ n - 1) := by
  rfl

/-- Pointwise evaluation of `bhPhase`. -/
@[simp, grind =]
theorem bhPhase_apply (lam n u : ℝ) :
    bhPhase lam n u = bhSlope lam n * u * (u ^ n - 1) := by
  rfl

/-- Right equilibrium boundary condition `p(0) = 0` (`\ref{bmp}`) for `bhPhase`. -/
theorem bhPhase_zero (lam n : ℝ) : bhPhase lam n 0 = 0 := by
  rw [bhPhase_apply]
  ring

/-- Left equilibrium boundary condition `p(1) = 0` (`\ref{bmp}`) for `bhPhase`. -/
theorem bhPhase_one (lam n : ℝ) : bhPhase lam n 1 = 0 := by
  rw [bhPhase_apply, Real.one_rpow]
  ring

/-- Exact traveling-wave profile `u(ξ) = (exp(n P ξ) + 1)^{-1/n}` (`\ref{mm}`, line 235 & 512) for
the generalized Burgers–Huxley equation. -/
def bhWave (lam n ξ : ℝ) : ℝ :=
  (Real.exp (n * bhSlope lam n * ξ) + 1) ^ (-(1 / n))

/-- Unapplied definitional equality for `bhWave`. -/
theorem bhWave_def (lam n : ℝ) :
    bhWave lam n = fun ξ ↦ (Real.exp (n * bhSlope lam n * ξ) + 1) ^ (-(1 / n)) := by
  rfl

/-- Pointwise evaluation of `bhWave`. -/
@[simp, grind =]
theorem bhWave_apply (lam n ξ : ℝ) :
    bhWave lam n ξ = (Real.exp (n * bhSlope lam n * ξ) + 1) ^ (-(1 / n)) := by
  rfl

/-- Strict positivity of `bhSlope lam n` for `n > 0`. -/
theorem bhSlope_pos (lam : ℝ) {n : ℝ} (hn : 0 < n) : 0 < bhSlope lam n := by
  rw [bhSlope_def]
  have hdisc : lam ^ 2 < lam ^ 2 + 4 * (n + 1) := by linarith
  have hlt : lam < Real.sqrt (lam ^ 2 + 4 * (n + 1)) := by
    calc
      lam ≤ |lam| := le_abs_self lam
      _ = Real.sqrt (lam ^ 2) := (Real.sqrt_sq_eq_abs lam).symm
      _ < Real.sqrt (lam ^ 2 + 4 * (n + 1)) := Real.sqrt_lt_sqrt (sq_nonneg lam) hdisc
  exact div_pos (sub_pos.mpr hlt) (by positivity)

/-- Quadratic characteristic relation `(n + 1) P^2 + λ P = 1` satisfied by `bhSlope lam n` for
`n > 0`. -/
theorem bhSlope_quad (lam : ℝ) {n : ℝ} (hn : 0 < n) :
    (n + 1) * bhSlope lam n ^ 2 + lam * bhSlope lam n = 1 := by
  rw [bhSlope_def]
  set S := Real.sqrt (lam ^ 2 + 4 * (n + 1))
  have hS_nonneg : 0 ≤ lam ^ 2 + 4 * (n + 1) := by nlinarith [sq_nonneg lam]
  have hS_sq : S ^ 2 = lam ^ 2 + 4 * (n + 1) := Real.sq_sqrt hS_nonneg
  have hn1 : n + 1 ≠ 0 := by linarith
  have h2n1 : 2 * (n + 1) ≠ 0 := by linarith
  field_simp [hn1, h2n1]
  nlinarith [hS_sq]

private lemma hasDerivAt_bhPhase (lam n : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (bhPhase lam n) (bhSlope lam n * ((n + 1) * u ^ n - 1)) u := by
  have heq : ∀ᶠ x in 𝓝 u, bhPhase lam n x = bhSlope lam n * (x ^ (n + 1) - x) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [bhPhase_apply, Real.rpow_add hx, Real.rpow_one]
    ring
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) ((n + 1) * u ^ n) u := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := n + 1) (Or.inl hu.ne')
  have hdiff : HasDerivAt (fun x : ℝ ↦ bhSlope lam n * (x ^ (n + 1) - x))
      (bhSlope lam n * ((n + 1) * u ^ n - 1)) u :=
    (hrpow.sub (hasDerivAt_id u)).const_mul (bhSlope lam n)
  exact hdiff.congr_of_eventuallyEq heq

/-- Abel equation of the second kind (`\ref{ppc}`, line 509): for `n > 0` and `u > 0`,
`p(u) = bhPhase lam n u` solves `p p_u + λ u^n p + c p = u (u^n - 1) (u^n + a)` with
`c = bhWaveSpeed lam n a`. -/
theorem bhPhase_abel_ode (lam : ℝ) {n u : ℝ} (a : ℝ) (hn : 0 < n) (hu : 0 < u) :
    bhPhase lam n u * deriv (bhPhase lam n) u +
        lam * u ^ n * bhPhase lam n u +
        bhWaveSpeed lam n a * bhPhase lam n u =
      u * (u ^ n - 1) * (u ^ n + a) := by
  rw [(hasDerivAt_bhPhase lam n hu).deriv, bhPhase_apply, bhWaveSpeed_def]
  set P := bhSlope lam n
  have hP_ne : P ≠ 0 := (bhSlope_pos lam hn).ne'
  have hquad : (n + 1) * P ^ 2 + lam * P = 1 := bhSlope_quad lam hn
  have hPc : P * (P + a / P) = P ^ 2 + a := by field_simp [hP_ne]
  calc
    P * u * (u ^ n - 1) * (P * ((n + 1) * u ^ n - 1)) +
        lam * u ^ n * (P * u * (u ^ n - 1)) +
        (P + a / P) * (P * u * (u ^ n - 1))
      = u * (u ^ n - 1) * (((n + 1) * P ^ 2 + lam * P) * u ^ n + (P * (P + a / P) - P ^ 2)) := by
          ring
    _ = u * (u ^ n - 1) * (u ^ n + a) := by rw [hquad, hPc]; ring

/-- Smoothness (`C^∞`) of the Burgers–Huxley traveling-wave profile `bhWave lam n`. -/
theorem contDiff_bhWave (lam n : ℝ) : ContDiff ℝ ∞ (bhWave lam n) := by
  rw [bhWave_def]
  have hinner : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Real.exp (n * bhSlope lam n * ξ) + 1) :=
    (((contDiff_const.mul contDiff_id).exp).add contDiff_const)
  exact hinner.rpow contDiff_const fun ξ ↦ by positivity

/-- Every point of `bhWave lam n` lies strictly inside `(0, 1)` for `n > 0`. -/
theorem bhWave_mem_Ioo (lam : ℝ) {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    bhWave lam n ξ ∈ Set.Ioo 0 1 := by
  rw [bhWave_apply]
  set B := Real.exp (n * bhSlope lam n * ξ) + 1
  have hB1 : 1 < B := by
    have hexp : 0 < Real.exp (n * bhSlope lam n * ξ) := Real.exp_pos _
    linarith
  have hB0 : 0 < B := by linarith
  have hexp_neg : -(1 / n) < 0 := neg_neg_of_pos (one_div_pos.mpr hn)
  refine ⟨Real.rpow_pos_of_pos hB0 _, ?_⟩
  calc
    B ^ (-(1 / n)) < 1 ^ (-(1 / n)) := Real.rpow_lt_rpow_of_neg zero_lt_one hB1 hexp_neg
    _ = 1 := Real.one_rpow _

/-- Strict monotonicity (`StrictAnti`) of `bhWave lam n` for `n > 0`. -/
theorem strictAnti_bhWave (lam : ℝ) {n : ℝ} (hn : 0 < n) : StrictAnti (bhWave lam n) := by
  intro ξ₁ ξ₂ hlt
  rw [bhWave_apply, bhWave_apply]
  have hnP : 0 < n * bhSlope lam n := mul_pos hn (bhSlope_pos lam hn)
  have hexp_lt : Real.exp (n * bhSlope lam n * ξ₁) + 1 < Real.exp (n * bhSlope lam n * ξ₂) + 1 :=
    add_lt_add_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hnP)) 1
  have hpos₁ : 0 < Real.exp (n * bhSlope lam n * ξ₁) + 1 := by positivity
  have hexp_neg : -(1 / n) < 0 := neg_neg_of_pos (one_div_pos.mpr hn)
  exact Real.rpow_lt_rpow_of_neg hpos₁ hexp_lt hexp_neg

/-- Left boundary limit `lim_{ξ → -∞} bhWave lam n ξ = 1` for `n > 0`. -/
theorem tendsto_bhWave_atBot (lam : ℝ) {n : ℝ} (hn : 0 < n) :
    Tendsto (bhWave lam n) atBot (𝓝 1) := by
  rw [bhWave_def]
  have hnP : 0 < n * bhSlope lam n := mul_pos hn (bhSlope_pos lam hn)
  have hlin : Tendsto (fun ξ : ℝ ↦ n * bhSlope lam n * ξ) atBot atBot :=
    Filter.tendsto_id.const_mul_atBot hnP
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (n * bhSlope lam n * ξ) + 1) atBot (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp hlin).add tendsto_const_nhds
  rw [zero_add] at hexp
  have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ (-(1 / n))) 1 :=
    Real.continuousAt_rpow_const 1 (-(1 / n)) (Or.inl one_ne_zero)
  have hcomp := hrpow.tendsto.comp hexp
  rwa [Real.one_rpow] at hcomp

/-- Right boundary limit `lim_{ξ → +∞} bhWave lam n ξ = 0` for `n > 0`. -/
theorem tendsto_bhWave_atTop (lam : ℝ) {n : ℝ} (hn : 0 < n) :
    Tendsto (bhWave lam n) atTop (𝓝 0) := by
  rw [bhWave_def]
  have hnP : 0 < n * bhSlope lam n := mul_pos hn (bhSlope_pos lam hn)
  have hlin : Tendsto (fun ξ : ℝ ↦ n * bhSlope lam n * ξ) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop hnP
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (n * bhSlope lam n * ξ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hbase : Tendsto (fun ξ : ℝ ↦ Real.exp (n * bhSlope lam n * ξ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add hexp tendsto_const_nhds
  exact (tendsto_rpow_neg_atTop (one_div_pos.mpr hn)).comp hbase

private lemma hasDerivAt_bhWave (lam : ℝ) {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    HasDerivAt (bhWave lam n) (bhPhase lam n (bhWave lam n ξ)) ξ := by
  set P := bhSlope lam n
  set E := Real.exp (n * P * ξ)
  set B := E + 1
  have hB : 0 < B := by positivity
  have hn_ne : n ≠ 0 := hn.ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ n * P * s) (n * P) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (n * P)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (n * P * s) + 1) (E * (n * P)) ξ :=
    hlin.exp.add_const (1 : ℝ)
  have hrpow : HasDerivAt (bhWave lam n)
      (E * (n * P) * (-(1 / n)) * B ^ (-(1 / n) - 1)) ξ := by
    rw [bhWave_def]
    exact hexp.rpow_const (Or.inl hB.ne')
  refine hrpow.congr_deriv ?_
  rw [bhPhase_apply, bhWave_apply]
  change E * (n * P) * (-(1 / n)) * B ^ (-(1 / n) - 1) =
    P * B ^ (-(1 / n)) * ((B ^ (-(1 / n))) ^ n - 1)
  have hpow_n : (B ^ (-(1 / n))) ^ n = B ^ (-1 : ℝ) := by
    rw [← Real.rpow_mul hB.le]
    congr 1
    field_simp [hn_ne]
  have hpow_sub : B ^ (-(1 / n) - 1) = B ^ (-(1 / n)) * B ^ (-1 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hB]
  rw [hpow_n, hpow_sub, Real.rpow_neg_one]
  have hB_ne : B ≠ 0 := hB.ne'
  have hEB : B - 1 = E := by simp [B]
  field_simp [hn_ne, hB_ne]
  linarith [hEB]

/-- First-order autonomous ODE satisfied by `bhWave lam n` for `n > 0`:
`u'(ξ) = bhPhase lam n (u(ξ))`. -/
theorem deriv_bhWave (lam : ℝ) {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    deriv (bhWave lam n) ξ = bhPhase lam n (bhWave lam n ξ) :=
  (hasDerivAt_bhWave lam hn ξ).deriv

/-- Second-order traveling-wave ODE for `bhWave lam n` (`n > 0`):
`u''(ξ) + (λ u(ξ)^n + c) u'(ξ) = u(ξ) (u(ξ)^n - 1) (u(ξ)^n + a)`. -/
theorem bhWave_second_order_ode (lam : ℝ) {n : ℝ} (a : ℝ) (hn : 0 < n) (ξ : ℝ) :
    deriv (deriv (bhWave lam n)) ξ +
        (lam * (bhWave lam n ξ) ^ n + bhWaveSpeed lam n a) * deriv (bhWave lam n) ξ =
      bhWave lam n ξ * ((bhWave lam n ξ) ^ n - 1) * ((bhWave lam n ξ) ^ n + a) := by
  have hu_pos : 0 < bhWave lam n ξ := (bhWave_mem_Ioo lam hn ξ).1
  have hd1_eq : deriv (bhWave lam n) = fun s ↦ bhPhase lam n (bhWave lam n s) :=
    funext fun s ↦ deriv_bhWave lam hn s
  have hd_phase : HasDerivAt (bhPhase lam n)
      (deriv (bhPhase lam n) (bhWave lam n ξ)) (bhWave lam n ξ) :=
    (hasDerivAt_bhPhase lam n hu_pos).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv (bhWave lam n))
      (deriv (bhPhase lam n) (bhWave lam n ξ) * bhPhase lam n (bhWave lam n ξ)) ξ := by
    rw [hd1_eq]
    exact hd_phase.comp ξ (hasDerivAt_bhWave lam hn ξ)
  rw [hd2.deriv, deriv_bhWave lam hn ξ]
  calc
    deriv (bhPhase lam n) (bhWave lam n ξ) * bhPhase lam n (bhWave lam n ξ) +
        (lam * bhWave lam n ξ ^ n + bhWaveSpeed lam n a) * bhPhase lam n (bhWave lam n ξ)
      = bhPhase lam n (bhWave lam n ξ) * deriv (bhPhase lam n) (bhWave lam n ξ) +
          lam * bhWave lam n ξ ^ n * bhPhase lam n (bhWave lam n ξ) +
          bhWaveSpeed lam n a * bhPhase lam n (bhWave lam n ξ) := by ring
    _ = bhWave lam n ξ * (bhWave lam n ξ ^ n - 1) * (bhWave lam n ξ ^ n + a) :=
          bhPhase_abel_ode lam a hn hu_pos

/-- Exact traveling-wave solution of the generalized Burgers–Huxley PDE (`\ref{866c}`, line 497):
for `n > 0` and any `a ∈ ℝ` (in particular `a ≥ 0`),
`U(t, x) = TauCeti.PDE.travelingWaveSol (bhWave lam n) (bhWaveSpeed lam n a) t x`
satisfies `U_t - λ U^n U_x - U_{xx} = U (1 - U^n) (U^n + a)` for all `t, x ∈ ℝ`. -/
theorem bhWave_burgersHuxley_pde (lam : ℝ) {n : ℝ} (a : ℝ) (hn : 0 < n) (t x : ℝ) :
    let U := TauCeti.PDE.travelingWaveSol (bhWave lam n) (bhWaveSpeed lam n a)
    deriv (fun s ↦ U s x) t - lam * (U t x) ^ n * deriv (U t) x - deriv (deriv (U t)) x =
      U t x * (1 - (U t x) ^ n) * ((U t x) ^ n + a) := by
  intro U
  set c := bhWaveSpeed lam n a
  set Θ := bhWave lam n
  set ξ := x - c * t
  have hΘ_diff : Differentiable ℝ Θ := (contDiff_bhWave lam n).differentiable (by simp)
  have hdt : HasDerivAt (fun s ↦ Θ (x - c * s)) (-c * deriv Θ ξ) t := by
    have hlin : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have hcomp := (hΘ_diff.differentiableAt (x := ξ)).hasDerivAt.comp t hlin
    exact hcomp.congr_deriv (by ring)
  have hU_time : (fun s ↦ U s x) = fun s ↦ Θ (x - c * s) :=
    funext fun s ↦ TauCeti.PDE.travelingWaveSol_apply Θ c s x
  have hU_space : U t = fun y ↦ Θ (y - c * t) :=
    funext fun y ↦ TauCeti.PDE.travelingWaveSol_apply Θ c t y
  have hdx_fun : deriv (U t) = fun y ↦ deriv Θ (y - c * t) := by
    rw [hU_space]
    exact funext fun y ↦ deriv_comp_sub_const Θ (c * t) y
  have hdx : deriv (U t) x = deriv Θ ξ := by rw [hdx_fun]
  have hdxx : deriv (deriv (U t)) x = deriv (deriv Θ) ξ := by
    rw [hdx_fun]
    exact deriv_comp_sub_const (deriv Θ) (c * t) x
  have hU_val : U t x = Θ ξ := TauCeti.PDE.travelingWaveSol_apply Θ c t x
  rw [hU_time, hdt.deriv, hdx, hdxx, hU_val]
  have hode := bhWave_second_order_ode lam a hn ξ
  linarith

/-- Specialization at `a = 0` to the generalized Huxley PDE (`\ref{8}`, line 522): for `n > 0`,
`U(t, x) = TauCeti.PDE.travelingWaveSol (bhWave lam n) (bhSlope lam n) t x` satisfies
`U_t - λ U^n U_x - U_{xx} = U^{n+1} (1 - U^n)` for all `t, x ∈ ℝ`. -/
theorem bhWave_huxley_pde (lam : ℝ) {n : ℝ} (hn : 0 < n) (t x : ℝ) :
    let U := TauCeti.PDE.travelingWaveSol (bhWave lam n) (bhSlope lam n)
    deriv (fun s ↦ U s x) t - lam * (U t x) ^ n * deriv (U t) x - deriv (deriv (U t)) x =
      (U t x) ^ (n + 1) * (1 - (U t x) ^ n) := by
  intro U
  have hspeed : bhWaveSpeed lam n 0 = bhSlope lam n := by
    rw [bhWaveSpeed_def, zero_div, add_zero]
  have hpde := bhWave_burgersHuxley_pde lam 0 hn t x
  dsimp only at hpde
  rw [hspeed] at hpde
  change deriv (fun s ↦ U s x) t - lam * (U t x) ^ n * deriv (U t) x - deriv (deriv (U t)) x =
    U t x * (1 - (U t x) ^ n) * ((U t x) ^ n + 0) at hpde
  rw [hpde, add_zero]
  have hU_pos : 0 < U t x := by
    change 0 < TauCeti.PDE.travelingWaveSol (bhWave lam n) (bhSlope lam n) t x
    rw [TauCeti.PDE.travelingWaveSol_apply]
    exact (bhWave_mem_Ioo lam hn (x - bhSlope lam n * t)).1
  rw [Real.rpow_add hU_pos, Real.rpow_one]
  ring

end

end

end Papers.arxiv_2410_12873
