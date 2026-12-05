module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Zubelli, Kuldeep Singh, Vinicius
   Albani, Ioannis Kourakis, "Travelling wave solutions of an equation of Harry Dym type arising
   in the Black-Scholes framework", arXiv:2412.19020, https://arxiv.org/abs/2412.19020. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Finance.BlackScholes.Extension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Probability.Finance.BlackScholes.Greeks

/-!
# Black–Scholes PDE and Log-Price Operator Transformation

This module formalizes Section 1 of Zubelli, Singh, Albani, and Kourakis,
*Travelling wave solutions of an equation of Harry Dym type arising in the Black-Scholes
framework* (`arXiv:2412.19020v2`), together with the log-moneyness coordinate identity used in
Section 5 and an explicit non-vacuity instantiation via the closed-form Black–Scholes call price.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2412.19020».bsSpatialOp`: the local-volatility Black–Scholes spatial operator
  `(1 / 2) * (σ t S) ^ 2 * S ^ 2 * P_SS(S, t)` (`bsSpatialOp_def`, `bsSpatialOp_apply`).
* `Papers.«arxiv-2412.19020».IsBlackScholesSolAt` and
  `Papers.«arxiv-2412.19020».IsBlackScholesSol`: classical pointwise and terminal-value
  solutions of the local-volatility Black–Scholes PDE (`isBlackScholesSolAt_def`,
  `isBlackScholesSolAt_iff`, `isBlackScholesSol_def`, `isBlackScholesSol_iff`).
* `Papers.«arxiv-2412.19020».logPriceOp`: the log-price differential operator
  `(1 / 2) * (v x t) ^ 2 * (ψ_xx(x, t) - ψ_x(x, t))` (`logPriceOp_def`, `logPriceOp_apply`).
* `Papers.«arxiv-2412.19020».bsSpatialOp_logPrice_eq` and
  `Papers.«arxiv-2412.19020».bsSpatialOp_logPrice_eq_of_contDiffAt`: exact spatial transformation
  from `bsSpatialOp` at `S = S₀ * Real.exp x` to `logPriceOp` at `x`.
* `Papers.«arxiv-2412.19020».IsReducedLogPriceSolAt` and
  `Papers.«arxiv-2412.19020».isBlackScholesSolAt_iff_isReducedLogPriceSolAt`: full discounted
  forward-log-price equivalence `ψ_t + logPriceOp v ψ = 0` for `C²` option prices.
* `Papers.«arxiv-2412.19020».isBlackScholesSolAt_callPrice`,
  `Papers.«arxiv-2412.19020».isBlackScholesSol_callValue`, and
  `Papers.«arxiv-2412.19020».isReducedLogPriceSolAt_callPrice`: non-vacuity instantiations using
  `TauCeti.BlackScholes.callPrice` and `TauCeti.BlackScholes.callValue`.
* `Papers.«arxiv-2412.19020».logMoneyness_iff`: equivalence `x = Real.log (F / K) ↔ F = K * exp x`
  for `F > 0`, `K > 0`.

## Source correspondence

All references below are to `ZSAK2024_v2_arxiv.tex`:

* Section 1 (`BS0`, `BS1`, lines 88–108): `bsSpatialOp`, `IsBlackScholesSolAt`,
  `IsBlackScholesSol`.
* Section 1 (`BS2`, lines 113–122): `logPriceOp`, `bsSpatialOp_logPrice_eq`,
  `IsReducedLogPriceSolAt`, `isBlackScholesSolAt_iff_isReducedLogPriceSolAt`.
* Section 5 (line 307): `logMoneyness_iff`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2412_19020

/-! ### Black–Scholes and log-price differential operators -/

/-- The spatial second-order Black–Scholes diffusion operator
`L[P](S, t) = (1 / 2) * (σ t S) ^ 2 * S ^ 2 * ∂²P/∂S²(S, t)` for local volatility `σ(t, S)`
and option price `P(S, t)`. -/
def bsSpatialOp (σ P : ℝ → ℝ → ℝ) (S t : ℝ) : ℝ :=
  (1 / 2) * (σ t S) ^ 2 * S ^ 2 * deriv (fun s ↦ deriv (fun y ↦ P y t) s) S

/-- Definitional unfolding lemma for `bsSpatialOp`. -/
theorem bsSpatialOp_def (σ P : ℝ → ℝ → ℝ) (S t : ℝ) :
    bsSpatialOp σ P S t =
      (1 / 2) * (σ t S) ^ 2 * S ^ 2 * deriv (fun s ↦ deriv (fun y ↦ P y t) s) S :=
  (rfl)

/-- Pointwise evaluation formula for `bsSpatialOp`. -/
@[simp, grind =]
theorem bsSpatialOp_apply (σ P : ℝ → ℝ → ℝ) (S t : ℝ) :
    bsSpatialOp σ P S t =
      (1 / 2) * (σ t S) ^ 2 * S ^ 2 * deriv (fun s ↦ deriv (fun y ↦ P y t) s) S :=
  (rfl)

/-- Pointwise classical solution predicate for the local-volatility Black–Scholes equation
`∂P/∂t + bsSpatialOp σ P S t + r * (S * ∂P/∂S - P) = 0` at `(S, t)`. -/
def IsBlackScholesSolAt (σ : ℝ → ℝ → ℝ) (r : ℝ) (P : ℝ → ℝ → ℝ) (S t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ P S τ) t ∧
    DifferentiableAt ℝ (fun y ↦ P y t) S ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ P z t) y) S ∧
    deriv (fun τ ↦ P S τ) t + bsSpatialOp σ P S t +
      r * (S * deriv (fun y ↦ P y t) S - P S t) = 0

/-- Definitional unfolding lemma for `IsBlackScholesSolAt`. -/
theorem isBlackScholesSolAt_def (σ : ℝ → ℝ → ℝ) (r : ℝ) (P : ℝ → ℝ → ℝ) (S t : ℝ) :
    IsBlackScholesSolAt σ r P S t ↔
      DifferentiableAt ℝ (fun τ ↦ P S τ) t ∧
        DifferentiableAt ℝ (fun y ↦ P y t) S ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ P z t) y) S ∧
        deriv (fun τ ↦ P S τ) t + bsSpatialOp σ P S t +
          r * (S * deriv (fun y ↦ P y t) S - P S t) = 0 :=
  Iff.rfl

/-- Pointwise characterization of `IsBlackScholesSolAt`. -/
@[simp, grind =]
theorem isBlackScholesSolAt_iff (σ : ℝ → ℝ → ℝ) (r : ℝ) (P : ℝ → ℝ → ℝ) (S t : ℝ) :
    IsBlackScholesSolAt σ r P S t ↔
      DifferentiableAt ℝ (fun τ ↦ P S τ) t ∧
        DifferentiableAt ℝ (fun y ↦ P y t) S ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ P z t) y) S ∧
        deriv (fun τ ↦ P S τ) t + bsSpatialOp σ P S t +
          r * (S * deriv (fun y ↦ P y t) S - P S t) = 0 :=
  Iff.rfl

/-- Classical terminal-value solution predicate for the local-volatility Black–Scholes equation
on `(0, ∞) × (-∞, T_E)` with terminal payoff `P(S, T_E) = h S` for `S > 0`. -/
def IsBlackScholesSol (σ : ℝ → ℝ → ℝ) (r T_E : ℝ) (h : ℝ → ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  (∀ S > 0, ∀ t < T_E, IsBlackScholesSolAt σ r P S t) ∧ (∀ S > 0, P S T_E = h S)

/-- Definitional unfolding lemma for `IsBlackScholesSol`. -/
theorem isBlackScholesSol_def (σ : ℝ → ℝ → ℝ) (r T_E : ℝ) (h : ℝ → ℝ) (P : ℝ → ℝ → ℝ) :
    IsBlackScholesSol σ r T_E h P ↔
      (∀ S > 0, ∀ t < T_E, IsBlackScholesSolAt σ r P S t) ∧ (∀ S > 0, P S T_E = h S) :=
  Iff.rfl

/-- Characterization of `IsBlackScholesSol`. -/
@[simp, grind =]
theorem isBlackScholesSol_iff (σ : ℝ → ℝ → ℝ) (r T_E : ℝ) (h : ℝ → ℝ) (P : ℝ → ℝ → ℝ) :
    IsBlackScholesSol σ r T_E h P ↔
      (∀ S > 0, ∀ t < T_E, IsBlackScholesSolAt σ r P S t) ∧ (∀ S > 0, P S T_E = h S) :=
  Iff.rfl

/-- The transformed log-price differential operator
`L[ψ](x, t) = (1 / 2) * (v x t) ^ 2 * (∂²ψ/∂x²(x, t) - ∂ψ/∂x(x, t))`. -/
def logPriceOp (v ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2) * (v x t) ^ 2 *
    (deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x - deriv (fun y ↦ ψ y t) x)

/-- Definitional unfolding lemma for `logPriceOp`. -/
theorem logPriceOp_def (v ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    logPriceOp v ψ x t =
      (1 / 2) * (v x t) ^ 2 *
        (deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x - deriv (fun y ↦ ψ y t) x) :=
  (rfl)

/-- Pointwise evaluation formula for `logPriceOp`. -/
@[simp, grind =]
theorem logPriceOp_apply (v ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    logPriceOp v ψ x t =
      (1 / 2) * (v x t) ^ 2 *
        (deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x - deriv (fun y ↦ ψ y t) x) :=
  (rfl)

/-- Scaling `ψ` by a constant scales `logPriceOp` by the same constant. -/
theorem logPriceOp_const_mul (c : ℝ) (v ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    logPriceOp v (fun y τ ↦ c * ψ y τ) x t = c * logPriceOp v ψ x t := by
  simp only [logPriceOp_apply, deriv_const_mul_field]
  ring

/-! ### Log-price operator transformation -/

/-- Under the log-price substitution `S = S₀ * exp x` (`S₀ > 0`), `ψ(x', t) = P(S₀ * exp x', t)`,
and `v(x, t) = σ(t, S₀ * exp x)`, the Black–Scholes spatial operator equals the log-price
operator: `bsSpatialOp σ P (S₀ * exp x) t = logPriceOp v ψ x t`. -/
theorem bsSpatialOp_logPrice_eq {S₀ x t : ℝ} {σ P v ψ : ℝ → ℝ → ℝ}
    (hS₀ : 0 < S₀)
    (hP : ∀ᶠ s in 𝓝 (S₀ * Real.exp x), DifferentiableAt ℝ (fun y ↦ P y t) s)
    (hP' : DifferentiableAt ℝ (deriv fun y ↦ P y t) (S₀ * Real.exp x))
    (hψ : ∀ᶠ x' in 𝓝 x, ψ x' t = P (S₀ * Real.exp x') t)
    (hv : v x t = σ t (S₀ * Real.exp x)) :
    bsSpatialOp σ P (S₀ * Real.exp x) t = logPriceOp v ψ x t := by
  let f : ℝ → ℝ := fun y ↦ P y t
  let y₀ : ℝ := Real.log S₀ + x
  have hy₀ : Real.exp y₀ = S₀ * Real.exp x := by
    rw [Real.exp_add, Real.exp_log hS₀]
  have hf : ∀ᶠ s in 𝓝 (Real.exp y₀), DifferentiableAt ℝ f s := hy₀ ▸ hP
  have hf' : DifferentiableAt ℝ (deriv f) (Real.exp y₀) := hy₀ ▸ hP'
  have hψ_eq : (fun x' ↦ ψ x' t) =ᶠ[𝓝 x] fun x' ↦ P (S₀ * Real.exp x') t := hψ
  have hcomp : (fun x' ↦ P (S₀ * Real.exp x') t) = fun x' ↦ f (Real.exp (Real.log S₀ + x')) := by
    ext x'
    simp only [f, Real.exp_add, Real.exp_log hS₀]
  have hderiv1 : deriv (fun y ↦ ψ y t) x = Real.exp y₀ * deriv f (Real.exp y₀) := by
    rw [hψ_eq.deriv_eq, hcomp]
    have hexp : HasDerivAt (fun x' ↦ Real.exp (Real.log S₀ + x')) (Real.exp y₀ * 1) x :=
      ((hasDerivAt_id' x).const_add (Real.log S₀)).exp
    have hdx := hf.self_of_nhds.hasDerivAt.comp x hexp
    change deriv (f ∘ fun x' ↦ Real.exp (Real.log S₀ + x')) x = _
    rw [hdx.deriv]
    ring
  have hderiv2 : deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x =
      Real.exp y₀ * deriv f (Real.exp y₀) + Real.exp y₀ ^ 2 * deriv (deriv f) (Real.exp y₀) := by
    rw [hψ_eq.deriv.deriv_eq, hcomp]
    have hshift : deriv (fun z ↦ f (Real.exp (Real.log S₀ + z))) =
        fun z ↦ deriv (fun u ↦ f (Real.exp u)) (Real.log S₀ + z) := by
      ext z
      exact deriv_comp_const_add (fun u ↦ f (Real.exp u)) (Real.log S₀) z
    rw [hshift, deriv_comp_const_add (deriv fun u ↦ f (Real.exp u)) (Real.log S₀) x]
    have hcomp_deriv :
        deriv (fun u ↦ f (Real.exp u)) =ᶠ[𝓝 y₀] fun u ↦ Real.exp u * deriv f (Real.exp u) := by
      filter_upwards [Real.continuous_exp.continuousAt.tendsto.eventually hf] with u hu
      rw [show (fun z ↦ f (Real.exp z)) = f ∘ Real.exp from rfl]
      rw [(hu.hasDerivAt.comp u (Real.hasDerivAt_exp u)).deriv]
      ring
    rw [hcomp_deriv.deriv_eq]
    have hexp : HasDerivAt Real.exp (Real.exp y₀) y₀ := Real.hasDerivAt_exp y₀
    have hdf : HasDerivAt (fun u ↦ deriv f (Real.exp u))
        (deriv (deriv f) (Real.exp y₀) * Real.exp y₀) y₀ :=
      hf'.hasDerivAt.comp y₀ hexp
    rw [(hexp.fun_mul hdf).deriv]
    ring
  simp only [bsSpatialOp_apply, logPriceOp_apply, hv]
  rw [hderiv1, hderiv2, hy₀]
  ring

/-- `C²` specialization of `bsSpatialOp_logPrice_eq`. -/
theorem bsSpatialOp_logPrice_eq_of_contDiffAt {S₀ x t : ℝ} {σ P v ψ : ℝ → ℝ → ℝ}
    (hS₀ : 0 < S₀)
    (hP : ContDiffAt ℝ 2 (fun s ↦ P s t) (S₀ * Real.exp x))
    (hψ : ∀ᶠ x' in 𝓝 x, ψ x' t = P (S₀ * Real.exp x') t)
    (hv : v x t = σ t (S₀ * Real.exp x)) :
    bsSpatialOp σ P (S₀ * Real.exp x) t = logPriceOp v ψ x t :=
  bsSpatialOp_logPrice_eq hS₀ (hP.eventually_differentiableAt one_le_two)
    hP.differentiableAt_deriv_two hψ hv

/-! ### Full discounted forward-log-price PDE reduction -/

/-- Pointwise classical solution predicate for the reduced log-price equation
`∂ψ/∂t + logPriceOp v ψ x t = 0` at `(x, t)`. -/
def IsReducedLogPriceSolAt (v ψ : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ ψ x τ) t ∧
    DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
    deriv (fun τ ↦ ψ x τ) t + logPriceOp v ψ x t = 0

/-- Definitional unfolding lemma for `IsReducedLogPriceSolAt`. -/
theorem isReducedLogPriceSolAt_def (v ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsReducedLogPriceSolAt v ψ x t ↔
      DifferentiableAt ℝ (fun τ ↦ ψ x τ) t ∧
        DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
        deriv (fun τ ↦ ψ x τ) t + logPriceOp v ψ x t = 0 :=
  Iff.rfl

/-- Pointwise characterization of `IsReducedLogPriceSolAt`. -/
@[simp, grind =]
theorem isReducedLogPriceSolAt_iff (v ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsReducedLogPriceSolAt v ψ x t ↔
      DifferentiableAt ℝ (fun τ ↦ ψ x τ) t ∧
        DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
        deriv (fun τ ↦ ψ x τ) t + logPriceOp v ψ x t = 0 :=
  Iff.rfl

/-- Under the discounted forward-log-price transformation `S = S₀ * exp (x - r * (T_E - t))`,
`ψ y τ = exp (r * (T_E - τ)) * P (S₀ * exp (y - r * (T_E - τ))) τ`, and `v x t = σ t S`,
a jointly `C²` option price `P` solves the local-volatility Black–Scholes equation at `(S, t)`
if and only if `ψ` solves the reduced log-price equation at `(x, t)`. -/
theorem isBlackScholesSolAt_iff_isReducedLogPriceSolAt {S₀ r T_E x t : ℝ}
    {σ P v ψ : ℝ → ℝ → ℝ} (hS₀ : 0 < S₀)
    (hP : ContDiffAt ℝ 2 (Function.uncurry P) (S₀ * Real.exp (x - r * (T_E - t)), t))
    (hψ : ∀ y τ, ψ y τ = Real.exp (r * (T_E - τ)) * P (S₀ * Real.exp (y - r * (T_E - τ))) τ)
    (hv : v x t = σ t (S₀ * Real.exp (x - r * (T_E - t)))) :
    IsBlackScholesSolAt σ r P (S₀ * Real.exp (x - r * (T_E - t))) t ↔
      IsReducedLogPriceSolAt v ψ x t := by
  let S : ℝ := S₀ * Real.exp (x - r * (T_E - t))
  let S₀' : ℝ := S₀ * Real.exp (-r * (T_E - t))
  have hS₀' : 0 < S₀' := mul_pos hS₀ (Real.exp_pos _)
  have hS_eq : S₀' * Real.exp x = S := by
    simp only [S₀', S, mul_assoc, ← Real.exp_add]
    ring_nf
  have hP_spot : ContDiffAt ℝ 2 (fun y ↦ P y t) S := by
    change ContDiffAt ℝ 2 (fun y ↦ Function.uncurry P (y, t)) S
    exact hP.comp S (contDiffAt_id.prodMk contDiffAt_const)
  have hP_time : ContDiffAt ℝ 2 (fun τ ↦ P S τ) t := by
    change ContDiffAt ℝ 2 (fun τ ↦ Function.uncurry P (S, τ)) t
    exact hP.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hψ_spot_cd : ContDiffAt ℝ 2 (fun y ↦ ψ y t) x := by
    have hfun : (fun y ↦ ψ y t) =
        fun y ↦ Real.exp (r * (T_E - t)) *
          Function.uncurry P (S₀ * Real.exp (y - r * (T_E - t)), t) := by
      ext y
      exact hψ y t
    rw [hfun]
    have hcoord : ContDiffAt ℝ 2 (fun y ↦ (S₀ * Real.exp (y - r * (T_E - t)), t)) x :=
      (contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).exp)).prodMk contDiffAt_const
    have hcomp : ContDiffAt ℝ 2
        (Function.uncurry P ∘ fun y ↦ (S₀ * Real.exp (y - r * (T_E - t)), t)) x :=
      hP.comp x hcoord
    exact contDiffAt_const.mul hcomp
  have hψ_time_cd : ContDiffAt ℝ 2 (fun τ ↦ ψ x τ) t := by
    have hfun : (fun τ ↦ ψ x τ) =
        fun τ ↦ Real.exp (r * (T_E - τ)) *
          Function.uncurry P (S₀ * Real.exp (x - r * (T_E - τ)), τ) := by
      ext τ
      exact hψ x τ
    rw [hfun]
    have hexp : ContDiffAt ℝ 2 (fun τ ↦ Real.exp (r * (T_E - τ))) t :=
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).exp
    let γ : ℝ → ℝ × ℝ := fun τ ↦ (S₀ * Real.exp (x - r * (T_E - τ)), τ)
    have hcoord : ContDiffAt ℝ 2 γ t :=
      (contDiffAt_const.mul
        ((contDiffAt_const.sub (contDiffAt_const.mul
          (contDiffAt_const.sub contDiffAt_id))).exp)).prodMk contDiffAt_id
    have hPγ : ContDiffAt ℝ 2 (Function.uncurry P) (γ t) := hP
    have hcomp : ContDiffAt ℝ 2 (Function.uncurry P ∘ γ) t := hPγ.comp t hcoord
    exact hexp.mul hcomp
  have hL : HasFDerivAt (Function.uncurry P) (fderiv ℝ (Function.uncurry P) (S, t)) (S, t) :=
    (hP.differentiableAt (by norm_num)).hasFDerivAt
  have hP_dtime : deriv (fun τ ↦ P S τ) t = fderiv ℝ (Function.uncurry P) (S, t) (0, 1) := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (S, τ)) (0, 1) t :=
      (hasDerivAt_const t S).prodMk (hasDerivAt_id' t)
    exact (hL.comp_hasDerivAt t h1).deriv
  have hP_dspot : deriv (fun y ↦ P y t) S = fderiv ℝ (Function.uncurry P) (S, t) (1, 0) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) S :=
      (hasDerivAt_id' S).prodMk (hasDerivAt_const S t)
    exact (hL.comp_hasDerivAt S h1).deriv
  have hψ_dtime : deriv (fun τ ↦ ψ x τ) t =
      Real.exp (r * (T_E - t)) *
        (deriv (fun τ ↦ P S τ) t + r * (S * deriv (fun y ↦ P y t) S - P S t)) := by
    have hfun : (fun τ ↦ ψ x τ) =
        fun τ ↦ Real.exp (r * (T_E - τ)) *
          Function.uncurry P (S₀ * Real.exp (x - r * (T_E - τ)), τ) := by
      ext τ
      exact hψ x τ
    have hfac1 : HasDerivAt (fun τ ↦ Real.exp (r * (T_E - τ)))
        (Real.exp (r * (T_E - t)) * (r * (-1))) t := by
      have hex : HasDerivAt (fun τ ↦ r * (T_E - τ)) (r * (-1)) t := by
        simpa using ((hasDerivAt_const t T_E).sub (hasDerivAt_id t)).const_mul r
      exact hex.exp
    have harg : HasDerivAt (fun τ ↦ S₀ * Real.exp (x - r * (T_E - τ))) (S * (r * 1)) t := by
      have ha : HasDerivAt (fun τ ↦ x - r * (T_E - τ)) (r * 1) t := by
        have hsub : HasDerivAt (fun τ ↦ r * (T_E - τ)) (r * (-1)) t := by
          simpa using ((hasDerivAt_const t T_E).sub (hasDerivAt_id t)).const_mul r
        have h := (hasDerivAt_const t x).sub hsub
        convert h using 1
        ring
      have hb := ha.exp.const_mul S₀
      convert hb using 1
      simp only [S]
      ring
    let γ : ℝ → ℝ × ℝ := fun τ ↦ (S₀ * Real.exp (x - r * (T_E - τ)), τ)
    have hγ : HasDerivAt γ (S * (r * 1), 1) t := harg.prodMk (hasDerivAt_id' t)
    have hLγ : HasFDerivAt (Function.uncurry P) (fderiv ℝ (Function.uncurry P) (S, t)) (γ t) := hL
    have hfac2 : HasDerivAt (fun τ ↦ Function.uncurry P (γ τ))
        (fderiv ℝ (Function.uncurry P) (S, t) (S * (r * 1), 1)) t :=
      hLγ.comp_hasDerivAt t hγ
    have hprod := hfac1.fun_mul hfac2
    have heq_f : fderiv ℝ (Function.uncurry P) (S, t) (S * (r * 1), 1) =
        r * S * deriv (fun y ↦ P y t) S + deriv (fun τ ↦ P S τ) t := by
      have hvec : (S * (r * 1), (1 : ℝ)) = (r * S) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [mul_comm]
      rw [hvec, map_add, map_smul, smul_eq_mul, hP_dspot, hP_dtime]
    rw [hfun, hprod.deriv]
    simp only [γ, Function.uncurry_apply_pair]
    rw [heq_f]
    ring
  have hspatial : logPriceOp v ψ x t = Real.exp (r * (T_E - t)) * bsSpatialOp σ P S t := by
    let ψ₀ : ℝ → ℝ → ℝ := fun y τ ↦ P (S₀' * Real.exp y) τ
    have hψ_at_t : ∀ y, ψ y t = Real.exp (r * (T_E - t)) * ψ₀ y t := by
      intro y
      simp only [ψ₀, hψ y t, S₀', mul_assoc, ← Real.exp_add]
      ring_nf
    have hψ_fun : (fun y ↦ ψ y t) = fun y ↦ Real.exp (r * (T_E - t)) * ψ₀ y t :=
      funext hψ_at_t
    have hlog : logPriceOp v ψ x t = Real.exp (r * (T_E - t)) * logPriceOp v ψ₀ x t := by
      simp only [logPriceOp_apply, hψ_fun, deriv_const_mul_field]
      ring
    have hP_spot' : ContDiffAt ℝ 2 (fun y ↦ P y t) (S₀' * Real.exp x) := by
      rw [hS_eq]
      exact hP_spot
    have hv' : v x t = σ t (S₀' * Real.exp x) := by
      rw [hS_eq]
      exact hv
    rw [hlog, ← bsSpatialOp_logPrice_eq_of_contDiffAt hS₀' hP_spot'
      (Eventually.of_forall fun _ ↦ rfl) hv', hS_eq]
  change IsBlackScholesSolAt σ r P S t ↔ IsReducedLogPriceSolAt v ψ x t
  rw [isBlackScholesSolAt_iff, isReducedLogPriceSolAt_iff]
  have hP_d1 : DifferentiableAt ℝ (fun τ ↦ P S τ) t := hP_time.differentiableAt (by norm_num)
  have hP_d2 : DifferentiableAt ℝ (fun y ↦ P y t) S := hP_spot.differentiableAt (by norm_num)
  have hP_d3 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ P z t) y) S :=
    hP_spot.differentiableAt_deriv_two
  have hψ_d1 : DifferentiableAt ℝ (fun τ ↦ ψ x τ) t := hψ_time_cd.differentiableAt (by norm_num)
  have hψ_d2 : DifferentiableAt ℝ (fun y ↦ ψ y t) x := hψ_spot_cd.differentiableAt (by norm_num)
  have hψ_d3 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x :=
    hψ_spot_cd.differentiableAt_deriv_two
  have hexp_ne : Real.exp (r * (T_E - t)) ≠ 0 := (Real.exp_pos _).ne'
  rw [hψ_dtime, hspatial]
  have heq : Real.exp (r * (T_E - t)) *
        (deriv (fun τ ↦ P S τ) t + r * (S * deriv (fun y ↦ P y t) S - P S t)) +
      Real.exp (r * (T_E - t)) * bsSpatialOp σ P S t =
      Real.exp (r * (T_E - t)) *
        (deriv (fun τ ↦ P S τ) t + bsSpatialOp σ P S t +
          r * (S * deriv (fun y ↦ P y t) S - P S t)) := by
    ring
  rw [heq, mul_eq_zero]
  simp [hP_d1, hP_d2, hP_d3, hψ_d1, hψ_d2, hψ_d3, hexp_ne]

/-! ### Black–Scholes call instantiation and log-moneyness coordinate -/

/-- The calendar-time closed-form Black–Scholes call price satisfies `IsBlackScholesSolAt` for
constant volatility `σ₀ ≠ 0`, strike `K > 0`, spot `S > 0`, and calendar time `t < T_E`. -/
theorem isBlackScholesSolAt_callPrice {K σ₀ r T_E S t : ℝ}
    (hK : 0 < K) (hσ : σ₀ ≠ 0) (hS : 0 < S) (ht : t < T_E) :
    IsBlackScholesSolAt (fun _ _ ↦ σ₀) r
      (fun s τ ↦ TauCeti.BlackScholes.callPrice s r σ₀ K (T_E - τ)) S t := by
  have hτ : 0 < T_E - t := sub_pos.2 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((TauCeti.BlackScholes.hasDerivAt_callPrice_maturity
      (r := r) hS hK hσ hτ).comp_const_sub T_E t).differentiableAt
  · exact (TauCeti.BlackScholes.hasDerivAt_callPrice_spot
      (r := r) hS hK hσ hτ).differentiableAt
  · exact (TauCeti.BlackScholes.hasDerivAt_deriv_callPrice_spot
      (r := r) hS hK hσ hτ).differentiableAt
  · have hpde := TauCeti.BlackScholes.callPrice_pde (r := r) (σ := σ₀) hS hK ht
    simp only [bsSpatialOp_apply]
    linarith

/-- The extended Black–Scholes call value satisfies `IsBlackScholesSol` on `(0, ∞) × (-∞, T_E]`
with European call terminal payoff `fun S ↦ max (S - K) 0`. -/
theorem isBlackScholesSol_callValue {K σ₀ r T_E : ℝ} (hK : 0 < K) (hσ : σ₀ ≠ 0) :
    IsBlackScholesSol (fun _ _ ↦ σ₀) r T_E (fun S ↦ max (S - K) 0)
      (fun S t ↦ TauCeti.BlackScholes.callValue S r σ₀ K (T_E - t)) := by
  refine ⟨fun S hS t ht ↦ ?_, fun S _ ↦ ?_⟩
  · have hτ : 0 < T_E - t := sub_pos.2 ht
    have hspot : (fun y ↦ TauCeti.BlackScholes.callValue y r σ₀ K (T_E - t)) =ᶠ[𝓝 S]
        fun y ↦ TauCeti.BlackScholes.callPrice y r σ₀ K (T_E - t) := by
      filter_upwards [Ioi_mem_nhds hS] with y hy
      exact TauCeti.BlackScholes.callValue_of_pos hy hτ
    have htime : (fun τ ↦ TauCeti.BlackScholes.callValue S r σ₀ K (T_E - τ)) =ᶠ[𝓝 t]
        fun τ ↦ TauCeti.BlackScholes.callPrice S r σ₀ K (T_E - τ) := by
      filter_upwards [Iio_mem_nhds ht] with τ hτ'
      exact TauCeti.BlackScholes.callValue_of_pos hS (sub_pos.2 hτ')
    have hbase := isBlackScholesSolAt_callPrice (r := r) hK hσ hS ht
    rw [isBlackScholesSolAt_iff] at hbase ⊢
    refine ⟨htime.differentiableAt_iff.2 hbase.1, hspot.differentiableAt_iff.2 hbase.2.1,
      hspot.deriv.differentiableAt_iff.2 hbase.2.2.1, ?_⟩
    have hpde :
        deriv (fun u ↦ TauCeti.BlackScholes.callValue S r σ₀ K (T_E - u)) t +
          σ₀ ^ 2 * S ^ 2 / 2 *
            deriv (deriv fun x ↦ TauCeti.BlackScholes.callValue x r σ₀ K (T_E - t)) S +
          r * (S * deriv (fun x ↦ TauCeti.BlackScholes.callValue x r σ₀ K (T_E - t)) S -
            TauCeti.BlackScholes.callValue S r σ₀ K (T_E - t)) = 0 :=
      TauCeti.BlackScholes.callValue_pde hS hK ht
    simp only [bsSpatialOp_apply]
    linarith
  · dsimp only
    rw [sub_self, TauCeti.BlackScholes.callValue_maturity_zero, posPart_def]

/-- Non-vacuity witness for `IsReducedLogPriceSolAt`: the discounted forward-log-price transform
of `TauCeti.BlackScholes.callPrice` satisfies the reduced log-price equation for `S₀ > 0`,
`K > 0`, `σ₀ ≠ 0`, and `t < T_E`. -/
theorem isReducedLogPriceSolAt_callPrice {S₀ K σ₀ r T_E x t : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : σ₀ ≠ 0) (ht : t < T_E) :
    IsReducedLogPriceSolAt (fun _ _ ↦ σ₀)
      (fun y τ ↦ Real.exp (r * (T_E - τ)) *
        TauCeti.BlackScholes.callPrice (S₀ * Real.exp (y - r * (T_E - τ))) r σ₀ K (T_E - τ))
      x t := by
  let S : ℝ := S₀ * Real.exp (x - r * (T_E - t))
  have hS : 0 < S := mul_pos hS₀ (Real.exp_pos _)
  have hcd : ContDiffAt ℝ 2
      (Function.uncurry fun s τ ↦ TauCeti.BlackScholes.callPrice s r σ₀ K (T_E - τ)) (S, t) :=
    contDiffAt_fst.callPrice (contDiffAt_const.sub contDiffAt_snd) hS.ne'
      (sub_pos.2 ht) (n := 2)
  exact (isBlackScholesSolAt_iff_isReducedLogPriceSolAt hS₀ hcd (fun _ _ ↦ rfl) rfl).1
    (isBlackScholesSolAt_callPrice hK hσ hS ht)

/-- Log-moneyness coordinate change for forward contracts: for forward price `F > 0` and strike
`K > 0`, `x = Real.log (F / K) ↔ F = K * Real.exp x`. -/
theorem logMoneyness_iff {F K x : ℝ} (hF : 0 < F) (hK : 0 < K) :
    x = Real.log (F / K) ↔ F = K * Real.exp x := by
  constructor
  · rintro rfl
    rw [Real.exp_log (div_pos hF hK), mul_div_cancel₀ _ hK.ne']
  · rintro rfl
    rw [mul_div_cancel_left₀ _ hK.ne', Real.log_exp]

end Papers.arxiv_2412_19020
