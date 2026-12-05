module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Ruth E.
   Baker, "Travelling waves in a minimal go-or-grow model of cell invasion", arXiv:2404.11251,
   https://arxiv.org/abs/2404.11251. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11251.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Travelling Wave ODE System, Planar Wave Equivalence, Speed Integral, and Steady States

This module formalizes in Lean with standard axioms the nonlinear travelling wave ODE system for
the minimal go-or-grow model, its equivalence with planar wave solutions of the PDE system on
`ℝ^d × [0, ∞)`, the exact integral wave-speed identity, the steady-state classification on
`[0, 1]^2`, and a concrete non-constant connecting-front witness.

For a unit propagation direction `r` (`‖r‖ = 1`) and wave speed `c`, the travelling wave ansatz
`ρ₁(x, t) = U₁(⟪r, x⟫_ℝ - c t)`, `ρ₂(x, t) = U₂(⟪r, x⟫_ℝ - c t)` reduces the PDE system
`IsGoOrGrowSol` to the travelling wave ODE system `IsGoOrGrowTW` in `z = ⟪r, x⟫_ℝ - c t`:

`U₁'' + c U₁' - U₁ Γ₁(U) + U₂ Γ₂(U) = 0`,
`c U₂' + U₂ (1 - U) + U₁ Γ₁(U) - U₂ Γ₂(U) = 0`,

where `U = U₁ + U₂`. Summing these equations cancels the switching terms and, after integration
over `[a, b]` and passing `a → -∞`, `b → +∞` (using Lagrange's mean value theorem to deduce
`U₁'(±∞) = 0` automatically from finite end-state limits and integrability of `U₂ (1 - U)`),
yields the exact wave-speed identity `c * (u_bot - u_top) = ∫ z, U₂ z * (1 - U z)` and in
particular `c = ∫ z, U₂ z * (1 - U z)` for connecting fronts from `1` to `0`.

## Main declarations

* `Papers.arxiv_2404_11251.IsGoOrGrowTW`, `Papers.arxiv_2404_11251.IsGoOrGrowFront`,
  `Papers.arxiv_2404_11251.IsGoOrGrowConnectingFront`: travelling wave ODE, invading front, and
  connecting front predicates.
* `Papers.arxiv_2404_11251.planarWave`: planar travelling wave ansatz
  `(t, x) ↦ U (⟪r, x⟫_ℝ - c * t)`.
* `Papers.arxiv_2404_11251.laplacian_planarWave_unit`: `Δ (planarWave U r c t) x = U''(z)` for
  `‖r‖ = 1`.
* `Papers.arxiv_2404_11251.isGoOrGrowSol_planarWave_iff`: bidirectional equivalence between PDE
  planar wave solutions and `IsGoOrGrowTW`.
* `Papers.arxiv_2404_11251.IsGoOrGrowTW.intervalIntegral_speed_eq`,
  `Papers.arxiv_2404_11251.IsGoOrGrowTW.speed_mul_sub_eq_integral`,
  `Papers.arxiv_2404_11251.IsGoOrGrowConnectingFront.speed_eq_integral`: exact integral
  identities for the travelling wave speed.
* `Papers.arxiv_2404_11251.IsGoOrGrowSteadyState`,
  `Papers.arxiv_2404_11251.isGoOrGrowSteadyState_trichotomy`,
  `Papers.arxiv_2404_11251.isGoOrGrowSteadyState_iff_of_pos`: steady-state classification in
  `[0, 1]^2` and explicit equilibria for the benchmark switching pairs.
* `Papers.arxiv_2404_11251.isGoOrGrowConnectingFront_logistic`: explicit non-constant logistic
  connecting front when `Γ₂ = constSwitching 0`.

## Source correspondence

Formalizes Section 3 (introductory reduction to travelling wave coordinates, steady-state
classification, and benchmark steady states in Figure 1) and the integral speed formula from the
caption of Figure 2 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_11251

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Laplacian Topology

/-! ### Travelling wave ODE system and boundary conditions -/

section TravellingWaveODE

/-- A pair `(U₁, U₂)` solves the minimal go-or-grow travelling wave ODE system with switching
rates `Γ₁, Γ₂ : ℝ → ℝ` and wave speed `c : ℝ` if `U₁` is `C²`, `U₂` is `C¹`, both profiles are
nonnegative everywhere on `ℝ`, and the coupled equations
`U₁'' + c U₁' - U₁ Γ₁(U₁ + U₂) + U₂ Γ₂(U₁ + U₂) = 0` and
`c U₂' + U₂ (1 - (U₁ + U₂)) + U₁ Γ₁(U₁ + U₂) - U₂ Γ₂(U₁ + U₂) = 0` hold pointwise. -/
def IsGoOrGrowTW (Γ₁ Γ₂ : ℝ → ℝ) (c : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 1 U₂ ∧
    (∀ z, 0 ≤ U₁ z ∧ 0 ≤ U₂ z) ∧
    (∀ z, deriv (deriv U₁) z + c * deriv U₁ z - U₁ z * Γ₁ (U₁ z + U₂ z) +
      U₂ z * Γ₂ (U₁ z + U₂ z) = 0) ∧
    (∀ z, c * deriv U₂ z + U₂ z * (1 - (U₁ z + U₂ z)) + U₁ z * Γ₁ (U₁ z + U₂ z) -
      U₂ z * Γ₂ (U₁ z + U₂ z) = 0)

theorem isGoOrGrowTW_def (Γ₁ Γ₂ : ℝ → ℝ) (c : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ =
      (ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 1 U₂ ∧
        (∀ z, 0 ≤ U₁ z ∧ 0 ≤ U₂ z) ∧
        (∀ z, deriv (deriv U₁) z + c * deriv U₁ z - U₁ z * Γ₁ (U₁ z + U₂ z) +
          U₂ z * Γ₂ (U₁ z + U₂ z) = 0) ∧
        (∀ z, c * deriv U₂ z + U₂ z * (1 - (U₁ z + U₂ z)) + U₁ z * Γ₁ (U₁ z + U₂ z) -
          U₂ z * Γ₂ (U₁ z + U₂ z) = 0)) :=
  rfl

@[simp, grind =]
theorem isGoOrGrowTW_iff (Γ₁ Γ₂ : ℝ → ℝ) (c : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ ↔
      ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 1 U₂ ∧
        (∀ z, 0 ≤ U₁ z ∧ 0 ≤ U₂ z) ∧
        (∀ z, deriv (deriv U₁) z + c * deriv U₁ z - U₁ z * Γ₁ (U₁ z + U₂ z) +
          U₂ z * Γ₂ (U₁ z + U₂ z) = 0) ∧
        (∀ z, c * deriv U₂ z + U₂ z * (1 - (U₁ z + U₂ z)) + U₁ z * Γ₁ (U₁ z + U₂ z) -
          U₂ z * Γ₂ (U₁ z + U₂ z) = 0) :=
  Iff.rfl

section TWAPI

variable {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}

theorem IsGoOrGrowTW.contDiff_one (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) : ContDiff ℝ 2 U₁ :=
  h.1

theorem IsGoOrGrowTW.contDiff_two (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) : ContDiff ℝ 1 U₂ :=
  h.2.1

theorem IsGoOrGrowTW.continuous_one (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) : Continuous U₁ :=
  h.contDiff_one.continuous

theorem IsGoOrGrowTW.continuous_two (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) : Continuous U₂ :=
  h.contDiff_two.continuous

theorem IsGoOrGrowTW.differentiable_one (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) :
    Differentiable ℝ U₁ :=
  h.contDiff_one.differentiable (by norm_num)

theorem IsGoOrGrowTW.differentiable_deriv_one (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) :
    Differentiable ℝ (deriv U₁) :=
  h.contDiff_one.deriv'.differentiable one_ne_zero

theorem IsGoOrGrowTW.differentiable_two (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) :
    Differentiable ℝ U₂ :=
  h.contDiff_two.differentiable one_ne_zero

theorem IsGoOrGrowTW.nonneg_one (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) : 0 ≤ U₁ z :=
  (h.2.2.1 z).1

theorem IsGoOrGrowTW.nonneg_two (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) : 0 ≤ U₂ z :=
  (h.2.2.1 z).2

theorem IsGoOrGrowTW.total_nonneg (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) :
    0 ≤ U₁ z + U₂ z :=
  add_nonneg (h.nonneg_one z) (h.nonneg_two z)

theorem IsGoOrGrowTW.ode_one (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) :
    deriv (deriv U₁) z + c * deriv U₁ z - U₁ z * Γ₁ (U₁ z + U₂ z) +
      U₂ z * Γ₂ (U₁ z + U₂ z) = 0 :=
  h.2.2.2.1 z

theorem IsGoOrGrowTW.ode_two (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) :
    c * deriv U₂ z + U₂ z * (1 - (U₁ z + U₂ z)) + U₁ z * Γ₁ (U₁ z + U₂ z) -
      U₂ z * Γ₂ (U₁ z + U₂ z) = 0 :=
  h.2.2.2.2 z

/-- Total-density travelling wave ODE obtained by summing the two component equations, cancelling
the phenotypic switching terms. -/
theorem IsGoOrGrowTW.ode_sum (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z : ℝ) :
    c * deriv (fun w ↦ U₁ w + U₂ w) z + deriv (deriv U₁) z +
      U₂ z * (1 - (U₁ z + U₂ z)) = 0 := by
  have hd : HasDerivAt (fun w ↦ U₁ w + U₂ w) (deriv U₁ z + deriv U₂ z) z :=
    (h.differentiable_one z).hasDerivAt.add (h.differentiable_two z).hasDerivAt
  rw [hd.deriv]
  linarith [h.ode_one z, h.ode_two z]

/-- Spatial translation invariance of travelling wave solutions in the wave coordinate `z`. -/
theorem IsGoOrGrowTW.shift (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (z₀ : ℝ) :
    IsGoOrGrowTW Γ₁ Γ₂ c (fun z ↦ U₁ (z + z₀)) (fun z ↦ U₂ (z + z₀)) := by
  have hd₁ : deriv (fun w ↦ U₁ (w + z₀)) = fun w ↦ deriv U₁ (w + z₀) :=
    funext fun w ↦ deriv_comp_add_const U₁ z₀ w
  refine ⟨h.contDiff_one.comp (contDiff_id.add contDiff_const),
    h.contDiff_two.comp (contDiff_id.add contDiff_const),
    fun z ↦ ⟨h.nonneg_one (z + z₀), h.nonneg_two (z + z₀)⟩, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hd₁, deriv_comp_add_const (deriv U₁) z₀ z]
    exact h.ode_one (z + z₀)
  · rw [deriv_comp_add_const U₂ z₀ z]
    exact h.ode_two (z + z₀)

/-- Reversing the wave coordinate `z ↦ -z` reflects a travelling wave with speed `c` to one
with speed `-c`. -/
theorem IsGoOrGrowTW.neg_arg (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) :
    IsGoOrGrowTW Γ₁ Γ₂ (-c) (fun z ↦ U₁ (-z)) (fun z ↦ U₂ (-z)) := by
  have hd₁ : deriv (fun w ↦ U₁ (-w)) = fun w ↦ -deriv U₁ (-w) := by
    funext w
    have hcomp := (h.differentiable_one (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
    have hfun : (fun w ↦ U₁ (-w)) = U₁ ∘ Neg.neg := rfl
    rw [hfun, hcomp.deriv]
    ring
  have hdd₁ : ∀ z, deriv (deriv (fun w ↦ U₁ (-w))) z = deriv (deriv U₁) (-z) := by
    intro z
    rw [hd₁]
    have hcomp := ((h.differentiable_deriv_one (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).neg
    have hfun : (fun w ↦ -deriv U₁ (-w)) = -(deriv U₁ ∘ Neg.neg) := rfl
    rw [hfun, hcomp.deriv]
    ring
  have hd₂ : ∀ z, deriv (fun w ↦ U₂ (-w)) z = -deriv U₂ (-z) := by
    intro z
    have hcomp := (h.differentiable_two (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have hfun : (fun w ↦ U₂ (-w)) = U₂ ∘ Neg.neg := rfl
    rw [hfun, hcomp.deriv]
    ring
  refine ⟨h.contDiff_one.comp contDiff_neg, h.contDiff_two.comp contDiff_neg,
    fun z ↦ ⟨h.nonneg_one (-z), h.nonneg_two (-z)⟩, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hdd₁ z, hd₁]
    simpa [neg_mul, mul_neg] using h.ode_one (-z)
  · rw [hd₂ z]
    simpa [neg_mul, mul_neg] using h.ode_two (-z)

end TWAPI

/-- An invading travelling wave front: a travelling wave solution satisfying the far-field leading
boundary conditions `U₁(z) → 0` and `U₂(z) → 0` as `z → +∞`. -/
def IsGoOrGrowFront (Γ₁ Γ₂ : ℝ → ℝ) (c : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0)

theorem isGoOrGrowFront_def (Γ₁ Γ₂ : ℝ → ℝ) (c : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂ =
      (IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isGoOrGrowFront_iff (Γ₁ Γ₂ : ℝ → ℝ) (c : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂ ↔
      IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ ∧ Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0) :=
  Iff.rfl

section FrontAPI

variable {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}

theorem IsGoOrGrowFront.toIsGoOrGrowTW (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) :
    IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ :=
  h.1

theorem IsGoOrGrowFront.tendsto_one_atTop (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) :
    Tendsto U₁ atTop (𝓝 0) :=
  h.2.1

theorem IsGoOrGrowFront.tendsto_two_atTop (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) :
    Tendsto U₂ atTop (𝓝 0) :=
  h.2.2

theorem IsGoOrGrowFront.tendsto_total_atTop (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) :
    Tendsto (fun z ↦ U₁ z + U₂ z) atTop (𝓝 0) := by
  simpa using h.tendsto_one_atTop.add h.tendsto_two_atTop

theorem IsGoOrGrowFront.shift (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂) (z₀ : ℝ) :
    IsGoOrGrowFront Γ₁ Γ₂ c (fun z ↦ U₁ (z + z₀)) (fun z ↦ U₂ (z + z₀)) :=
  ⟨h.toIsGoOrGrowTW.shift z₀,
    h.tendsto_one_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds),
    h.tendsto_two_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩

end FrontAPI

/-- A steady state `(u₁, u₂) ∈ [0, 1]^2` of the minimal go-or-grow travelling wave ODE system:
`u₁ Γ₁(u₁ + u₂) = u₂ Γ₂(u₁ + u₂)` and `u₂ (1 - (u₁ + u₂)) = 0`. -/
def IsGoOrGrowSteadyState (Γ₁ Γ₂ : ℝ → ℝ) (u₁ u₂ : ℝ) : Prop :=
  u₁ ∈ Icc 0 1 ∧ u₂ ∈ Icc 0 1 ∧
    u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) ∧ u₂ * (1 - (u₁ + u₂)) = 0

theorem isGoOrGrowSteadyState_def (Γ₁ Γ₂ : ℝ → ℝ) (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ =
      (u₁ ∈ Icc 0 1 ∧ u₂ ∈ Icc 0 1 ∧
        u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) ∧ u₂ * (1 - (u₁ + u₂)) = 0) :=
  rfl

@[simp, grind =]
theorem isGoOrGrowSteadyState_iff (Γ₁ Γ₂ : ℝ → ℝ) (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
      u₁ ∈ Icc 0 1 ∧ u₂ ∈ Icc 0 1 ∧
        u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) ∧ u₂ * (1 - (u₁ + u₂)) = 0 :=
  Iff.rfl

section SteadyStateAPI

variable {Γ₁ Γ₂ : ℝ → ℝ} {u₁ u₂ : ℝ}

theorem IsGoOrGrowSteadyState.mem_Icc_one (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) :
    u₁ ∈ Icc 0 1 :=
  h.1

theorem IsGoOrGrowSteadyState.mem_Icc_two (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) :
    u₂ ∈ Icc 0 1 :=
  h.2.1

theorem IsGoOrGrowSteadyState.nonneg_one (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) : 0 ≤ u₁ :=
  h.1.1

theorem IsGoOrGrowSteadyState.le_one_one (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) : u₁ ≤ 1 :=
  h.1.2

theorem IsGoOrGrowSteadyState.nonneg_two (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) : 0 ≤ u₂ :=
  h.2.1.1

theorem IsGoOrGrowSteadyState.le_one_two (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) : u₂ ≤ 1 :=
  h.2.1.2

theorem IsGoOrGrowSteadyState.balance (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) :
    u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) :=
  h.2.2.1

theorem IsGoOrGrowSteadyState.logistic (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) :
    u₂ * (1 - (u₁ + u₂)) = 0 :=
  h.2.2.2

end SteadyStateAPI

/-- A connecting travelling wave front: an invading front converging as `z → -∞` to a steady state
`(u₁Neg, u₂Neg) ∈ [0, 1]^2`. -/
def IsGoOrGrowConnectingFront (Γ₁ Γ₂ : ℝ → ℝ) (c u₁Neg u₂Neg : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂ ∧
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁Neg u₂Neg ∧
    Tendsto U₁ atBot (𝓝 u₁Neg) ∧ Tendsto U₂ atBot (𝓝 u₂Neg)

theorem isGoOrGrowConnectingFront_def (Γ₁ Γ₂ : ℝ → ℝ) (c u₁Neg u₂Neg : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂ =
      (IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂ ∧
        IsGoOrGrowSteadyState Γ₁ Γ₂ u₁Neg u₂Neg ∧
        Tendsto U₁ atBot (𝓝 u₁Neg) ∧ Tendsto U₂ atBot (𝓝 u₂Neg)) :=
  rfl

@[simp, grind =]
theorem isGoOrGrowConnectingFront_iff (Γ₁ Γ₂ : ℝ → ℝ) (c u₁Neg u₂Neg : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂ ↔
      IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂ ∧
        IsGoOrGrowSteadyState Γ₁ Γ₂ u₁Neg u₂Neg ∧
        Tendsto U₁ atBot (𝓝 u₁Neg) ∧ Tendsto U₂ atBot (𝓝 u₂Neg) :=
  Iff.rfl

section ConnectingFrontAPI

variable {Γ₁ Γ₂ : ℝ → ℝ} {c u₁Neg u₂Neg : ℝ} {U₁ U₂ : ℝ → ℝ}

theorem IsGoOrGrowConnectingFront.toIsGoOrGrowFront
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) :
    IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂ :=
  h.1

theorem IsGoOrGrowConnectingFront.toIsGoOrGrowTW
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) :
    IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ :=
  h.1.toIsGoOrGrowTW

theorem IsGoOrGrowConnectingFront.steadyState_atBot
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁Neg u₂Neg :=
  h.2.1

theorem IsGoOrGrowConnectingFront.tendsto_one_atBot
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) :
    Tendsto U₁ atBot (𝓝 u₁Neg) :=
  h.2.2.1

theorem IsGoOrGrowConnectingFront.tendsto_two_atBot
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) :
    Tendsto U₂ atBot (𝓝 u₂Neg) :=
  h.2.2.2

theorem IsGoOrGrowConnectingFront.tendsto_total_atBot
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) :
    Tendsto (fun z ↦ U₁ z + U₂ z) atBot (𝓝 (u₁Neg + u₂Neg)) :=
  h.tendsto_one_atBot.add h.tendsto_two_atBot

theorem IsGoOrGrowConnectingFront.shift
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) (z₀ : ℝ) :
    IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg
      (fun z ↦ U₁ (z + z₀)) (fun z ↦ U₂ (z + z₀)) :=
  ⟨h.toIsGoOrGrowFront.shift z₀, h.steadyState_atBot,
    h.tendsto_one_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    h.tendsto_two_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)⟩

end ConnectingFrontAPI

end TravellingWaveODE

/-! ### Planar waves and equivalence with the PDE system -/

section PlanarWaveEquivalence

/-- Planar travelling wave profile `(t, x) ↦ U (⟪r, x⟫_ℝ - c * t)` propagating in direction
`r ∈ ℝ^d` with wave speed `c`. -/
def planarWave {d : ℕ} (U : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  U (⟪r, x⟫_ℝ - c * t)

theorem planarWave_def {d : ℕ} (U : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    planarWave U r c = fun t x ↦ U (⟪r, x⟫_ℝ - c * t) :=
  rfl

@[simp, grind =]
theorem planarWave_apply {d : ℕ} (U : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    planarWave U r c t x = U (⟪r, x⟫_ℝ - c * t) :=
  rfl

/-- Total density of two planar travelling waves is the planar wave of the sum profile. -/
theorem totalDensity_planarWave {d : ℕ} (U₁ U₂ : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin d))
    (c t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    totalDensity (planarWave U₁ r c) (planarWave U₂ r c) t x =
      planarWave (fun z ↦ U₁ z + U₂ z) r c t x :=
  rfl

private lemma planarCoord_contDiff {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪r, x⟫_ℝ - c * t) := by
  let L := toDual ℝ (EuclideanSpace ℝ (Fin d)) r
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪r, x⟫_ℝ - c * t) = fun x ↦ L x - c * t := by
    funext x
    simp [L, toDual_apply_apply]
  rw [hfun]
  exact L.contDiff.sub contDiff_const

private lemma planarCoord_hasFDerivAt {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪r, y⟫_ℝ - c * t)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) r) x := by
  let L := toDual ℝ (EuclideanSpace ℝ (Fin d)) r
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪r, y⟫_ℝ - c * t) = fun y ↦ L y - c * t := by
    funext y
    simp [L, toDual_apply_apply]
  rw [hfun]
  exact L.hasFDerivAt.sub_const (c * t)

private lemma planarCoord_gradient {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪r, y⟫_ℝ - c * t) x = r :=
  (hasGradientAt_iff_hasFDerivAt.mpr (planarCoord_hasFDerivAt r c t x)).gradient

private lemma planarCoord_laplacian {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪r, y⟫_ℝ - c * t) x = 0 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪r, y⟫_ℝ - c * t
  have hfd : fderiv ℝ q = fun _ ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) r :=
    funext fun y ↦ (planarCoord_hasFDerivAt r c t y).fderiv
  have hzero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦
      toDual ℝ (EuclideanSpace ℝ (Fin d)) r) x = 0 := by
    simp [fderiv_const_apply]
  rw [TauCeti.laplacian_eq_traceL, hfd, hzero, map_zero]

/-- Spatial Laplacian of a planar wave profile: `Δ (planarWave U r c t) x = ‖r‖^2 U''(⟪r, x⟫ - ct)`.
-/
theorem laplacian_planarWave {d : ℕ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U)
    (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (planarWave U r c t) x = ‖r‖ ^ 2 * deriv (deriv U) (⟪r, x⟫_ℝ - c * t) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪r, y⟫_ℝ - c * t
  have hcomp : planarWave U r c t = U ∘ q := rfl
  rw [hcomp, hU.contDiffAt.laplacian_comp (planarCoord_contDiff r c t).contDiffAt,
    planarCoord_gradient, planarCoord_laplacian]
  ring

/-- For a unit propagation direction `‖r‖ = 1`, the spatial Laplacian of a planar wave simplifies
to the second derivative in the wave coordinate: `Δ (planarWave U r c t) x = U''(⟪r, x⟫ - ct)`.
-/
theorem laplacian_planarWave_unit {d : ℕ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U)
    {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1) (c t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (planarWave U r c t) x = deriv (deriv U) (⟪r, x⟫_ℝ - c * t) := by
  rw [laplacian_planarWave hU r c t x, hr, one_pow, one_mul]

private lemma deriv_planarWave_time {U : ℝ → ℝ} {d : ℕ} (hU : Differentiable ℝ U)
    (r : EuclideanSpace ℝ (Fin d)) (c t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ planarWave U r c s x) t = -c * deriv U (⟪r, x⟫_ℝ - c * t) := by
  have hlin : HasDerivAt (fun s ↦ ⟪r, x⟫_ℝ - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub ⟪r, x⟫_ℝ
  have hcomp : HasDerivAt (fun s ↦ U (⟪r, x⟫_ℝ - c * s))
      (deriv U (⟪r, x⟫_ℝ - c * t) * (-c)) t := by
    have hc := (hU (⟪r, x⟫_ℝ - c * t)).hasDerivAt.comp t hlin
    have hfun : (fun s ↦ U (⟪r, x⟫_ℝ - c * s)) = U ∘ (fun s ↦ ⟪r, x⟫_ℝ - c * s) := rfl
    rw [hfun]
    exact hc
  simpa [planarWave_apply, mul_comm] using hcomp.deriv

/-- Every travelling wave solution `(U₁, U₂)` to `IsGoOrGrowTW` generates a planar wave classical
solution `(planarWave U₁ r c, planarWave U₂ r c)` to the PDE system `IsGoOrGrowSol` for any unit
direction `‖r‖ = 1`. -/
theorem isGoOrGrowSol_planarWave_of_isGoOrGrowTW {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1)
    (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) :
    IsGoOrGrowSol Γ₁ Γ₂ (planarWave U₁ r c) (planarWave U₂ r c) := by
  rw [isGoOrGrowSol_iff]
  refine ⟨fun t _ ↦ h.contDiff_one.comp (planarCoord_contDiff r c t), ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ x
    exact ((h.differentiable_one (⟪r, x⟫_ℝ - c * t)).hasDerivAt.comp t
      ((hasDerivAt_const t ⟪r, x⟫_ℝ).sub ((hasDerivAt_id t).const_mul c))).differentiableAt
  · intro t _ x
    exact ((h.differentiable_two (⟪r, x⟫_ℝ - c * t)).hasDerivAt.comp t
      ((hasDerivAt_const t ⟪r, x⟫_ℝ).sub ((hasDerivAt_id t).const_mul c))).differentiableAt
  · intro t _ x
    exact ⟨h.nonneg_one _, h.nonneg_two _⟩
  · intro t _ x
    rw [deriv_planarWave_time h.differentiable_one, laplacian_planarWave_unit h.contDiff_one hr]
    simp only [planarWave_apply]
    linarith [h.ode_one (⟪r, x⟫_ℝ - c * t)]
  · intro t _ x
    rw [deriv_planarWave_time h.differentiable_two]
    simp only [planarWave_apply]
    linarith [h.ode_two (⟪r, x⟫_ℝ - c * t)]

private lemma inner_smul_unit {d : ℕ} {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1) (z : ℝ) :
    ⟪r, z • r⟫_ℝ = z := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hr, one_pow, mul_one]

/-- A planar wave solution to the PDE system along a unit direction automatically has a `C²`
first profile `U₁`. -/
theorem contDiff_one_of_isGoOrGrowSol_planarWave {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1)
    (h : IsGoOrGrowSol Γ₁ Γ₂ (planarWave U₁ r c) (planarWave U₂ r c)) :
    ContDiff ℝ 2 U₁ := by
  have hfun : U₁ = (planarWave U₁ r c 0) ∘ (fun z : ℝ ↦ z • r) := by
    funext z
    simp [planarWave_apply, inner_smul_unit hr z]
  rw [hfun]
  exact (h.contDiff_one le_rfl).comp (contDiff_id.smul contDiff_const)

/-- Conversely, if `(planarWave U₁ r c, planarWave U₂ r c)` solves the PDE system for a unit
direction `‖r‖ = 1` and `U₂` is `C¹`, then `(U₁, U₂)` solves the travelling wave ODE system
`IsGoOrGrowTW`. -/
theorem isGoOrGrowTW_of_isGoOrGrowSol_planarWave {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1) (hU₂ : ContDiff ℝ 1 U₂)
    (h : IsGoOrGrowSol Γ₁ Γ₂ (planarWave U₁ r c) (planarWave U₂ r c)) :
    IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ := by
  have hU₁ : ContDiff ℝ 2 U₁ := contDiff_one_of_isGoOrGrowSol_planarWave hr h
  have hU₁_diff : Differentiable ℝ U₁ := hU₁.differentiable (by norm_num)
  have hU₂_diff : Differentiable ℝ U₂ := hU₂.differentiable one_ne_zero
  refine ⟨hU₁, hU₂, ?_, ?_, ?_⟩
  · intro z
    have hnn₁ := h.nonneg_one le_rfl (z • r)
    have hnn₂ := h.nonneg_two le_rfl (z • r)
    simp only [planarWave_apply, inner_smul_unit hr z, mul_zero, sub_zero] at hnn₁ hnn₂
    exact ⟨hnn₁, hnn₂⟩
  · intro z
    have hpde := h.pde_one le_rfl (z • r)
    rw [deriv_planarWave_time hU₁_diff, laplacian_planarWave_unit hU₁ hr] at hpde
    simp only [planarWave_apply, inner_smul_unit hr z, mul_zero, sub_zero] at hpde
    linarith
  · intro z
    have hpde := h.pde_two le_rfl (z • r)
    rw [deriv_planarWave_time hU₂_diff] at hpde
    simp only [planarWave_apply, inner_smul_unit hr z, mul_zero, sub_zero] at hpde
    linarith

/-- Bidirectional equivalence between planar wave PDE solutions along a unit direction `‖r‖ = 1`
(with `C¹` second profile `U₂`) and solutions to the travelling wave ODE system `IsGoOrGrowTW`. -/
theorem isGoOrGrowSol_planarWave_iff {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ}
    {U₁ U₂ : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1) (hU₂ : ContDiff ℝ 1 U₂) :
    IsGoOrGrowSol Γ₁ Γ₂ (planarWave U₁ r c) (planarWave U₂ r c) ↔
      IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ :=
  ⟨isGoOrGrowTW_of_isGoOrGrowSol_planarWave hr hU₂, isGoOrGrowSol_planarWave_of_isGoOrGrowTW hr⟩

/-- When the wave speed is nonzero (`c ≠ 0`) and the switching rates are continuous on `[0, ∞)`,
a planar wave PDE solution automatically yields `C¹` regularity of `U₂` and hence solves
`IsGoOrGrowTW` without an a priori `ContDiff ℝ 1 U₂` assumption. -/
theorem isGoOrGrowTW_of_isGoOrGrowSol_planarWave_of_speed_ne_zero {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hΓ₁ : ContinuousOn Γ₁ (Ici 0)) (hΓ₂ : ContinuousOn Γ₂ (Ici 0))
    {U₁ U₂ : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1)
    (h : IsGoOrGrowSol Γ₁ Γ₂ (planarWave U₁ r c) (planarWave U₂ r c)) :
    IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂ := by
  have hU₁ : ContDiff ℝ 2 U₁ := contDiff_one_of_isGoOrGrowSol_planarWave hr h
  have hU₂_diff : Differentiable ℝ U₂ := by
    intro z
    have hs : DifferentiableAt ℝ (fun s ↦ U₂ (z - c * s)) 0 := by
      simpa [planarWave_apply, inner_smul_unit hr z] using
        h.differentiableAt_two le_rfl (z • r)
    have hψ : DifferentiableAt ℝ (fun y : ℝ ↦ (z - y) / c) z :=
      ((differentiableAt_const z).sub differentiableAt_id).div_const c
    have hcomp : U₂ = (fun s ↦ U₂ (z - c * s)) ∘ (fun y : ℝ ↦ (z - y) / c) := by
      funext y
      dsimp
      rw [mul_div_cancel₀ _ hc, sub_sub_cancel]
    rw [hcomp]
    have h0 : (z - z) / c = 0 := by simp
    have hs' : DifferentiableAt ℝ (fun s ↦ U₂ (z - c * s)) ((z - z) / c) := by
      rw [h0]
      exact hs
    exact hs'.comp z hψ
  have hderiv_eq : deriv U₂ = fun z ↦
      -(U₂ z * (1 - (U₁ z + U₂ z)) + U₁ z * Γ₁ (U₁ z + U₂ z) -
        U₂ z * Γ₂ (U₁ z + U₂ z)) / c := by
    funext z
    have hpde := h.pde_two le_rfl (z • r)
    rw [deriv_planarWave_time hU₂_diff] at hpde
    simp only [planarWave_apply, inner_smul_unit hr z, mul_zero, sub_zero] at hpde
    field_simp [hc]
    linarith
  have htot_nonneg : ∀ z, U₁ z + U₂ z ∈ Ici 0 := fun z ↦ by
    have hnn₁ := h.nonneg_one le_rfl (z • r)
    have hnn₂ := h.nonneg_two le_rfl (z • r)
    simp only [planarWave_apply, inner_smul_unit hr z, mul_zero, sub_zero] at hnn₁ hnn₂
    exact add_nonneg hnn₁ hnn₂
  have htot_cont : Continuous (fun z ↦ U₁ z + U₂ z) :=
    hU₁.continuous.add hU₂_diff.continuous
  have hderiv_cont : Continuous (deriv U₂) := by
    rw [hderiv_eq]
    have h1 := hΓ₁.comp_continuous htot_cont htot_nonneg
    have h2 := hΓ₂.comp_continuous htot_cont htot_nonneg
    exact ((hU₂_diff.continuous.mul (continuous_const.sub htot_cont)).add
      (hU₁.continuous.mul h1) |>.sub (hU₂_diff.continuous.mul h2)).neg.div_const c
  exact isGoOrGrowTW_of_isGoOrGrowSol_planarWave hr
    (contDiff_one_iff_deriv.mpr ⟨hU₂_diff, hderiv_cont⟩) h

end PlanarWaveEquivalence

/-! ### Exact integral wave-speed identity -/

section IntegralSpeed

variable {Γ₁ Γ₂ : ℝ → ℝ} {c : ℝ} {U₁ U₂ : ℝ → ℝ}

/-- Finite-interval integral identity for any travelling wave solution: integrating the sum of the
two ODEs over `[a, b]` yields
`c ((U₁ b + U₂ b) - (U₁ a + U₂ a)) + (U₁' b - U₁' a) + ∫ z in a..b, U₂ z (1 - U z) = 0`. -/
theorem IsGoOrGrowTW.intervalIntegral_speed_eq (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (a b : ℝ) :
    c * ((U₁ b + U₂ b) - (U₁ a + U₂ a)) + (deriv U₁ b - deriv U₁ a) +
      ∫ z in a..b, U₂ z * (1 - (U₁ z + U₂ z)) = 0 := by
  let F : ℝ → ℝ := fun z ↦ c * (U₁ z + U₂ z) + deriv U₁ z
  let g : ℝ → ℝ := fun z ↦ U₂ z * (1 - (U₁ z + U₂ z))
  have hg_cont : Continuous g :=
    h.continuous_two.mul (continuous_const.sub (h.continuous_one.add h.continuous_two))
  have hint : IntervalIntegrable (fun z ↦ -g z) volume a b :=
    hg_cont.neg.intervalIntegrable a b
  have hderiv : ∀ z ∈ uIcc a b, HasDerivAt F (-g z) z := by
    intro z _
    have hsum : HasDerivAt (fun w ↦ U₁ w + U₂ w) (deriv (fun w ↦ U₁ w + U₂ w) z) z :=
      ((h.differentiable_one z).add (h.differentiable_two z)).hasDerivAt
    have hd1 : HasDerivAt (deriv U₁) (deriv (deriv U₁) z) z :=
      (h.differentiable_deriv_one z).hasDerivAt
    have hF := (hsum.const_mul c).add hd1
    have heq : c * deriv (fun w ↦ U₁ w + U₂ w) z + deriv (deriv U₁) z = -g z := by
      linarith [h.ode_sum z]
    rwa [heq] at hF
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hftc
  have heqF : F b - F a =
      c * ((U₁ b + U₂ b) - (U₁ a + U₂ a)) + (deriv U₁ b - deriv U₁ a) := by
    simp only [F]
    ring
  linarith

private lemma tendsto_deriv_atTop_zero_of_exists_limit {U : ℝ → ℝ} {uTop L : ℝ}
    (hU_diff : Differentiable ℝ U) (hU : Tendsto U atTop (𝓝 uTop))
    (hd : Tendsto (deriv U) atTop (𝓝 L)) : L = 0 := by
  have hstep : ∀ n : ℕ, ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
      deriv U ξ = U ((n : ℝ) + 1) - U (n : ℝ) := by
    intro n
    have hlt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one _
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope U hlt
      hU_diff.continuous.continuousOn (fun x _ ↦ (hU_diff x).differentiableWithinAt)
    refine ⟨ξ, hξ, ?_⟩
    simpa [add_sub_cancel_left] using hslope
  choose ξ hξ_mem hξ_eq using hstep
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
  have hd_ξ : Tendsto (fun n ↦ deriv U (ξ n)) atTop (𝓝 L) := hd.comp hξ_top
  have hdiff_lim : Tendsto (fun n : ℕ ↦ U ((n : ℝ) + 1) - U (n : ℝ)) atTop (𝓝 (uTop - uTop)) :=
    (hU.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (hU.comp tendsto_natCast_atTop_atTop)
  rw [sub_self] at hdiff_lim
  have hdiff_lim' : Tendsto (fun n ↦ deriv U (ξ n)) atTop (𝓝 0) := by
    simpa [hξ_eq] using hdiff_lim
  exact tendsto_nhds_unique hd_ξ hdiff_lim'

private lemma tendsto_deriv_atBot_zero_of_exists_limit {U : ℝ → ℝ} {uBot L : ℝ}
    (hU_diff : Differentiable ℝ U) (hU : Tendsto U atBot (𝓝 uBot))
    (hd : Tendsto (deriv U) atBot (𝓝 L)) : L = 0 := by
  have hstep : ∀ n : ℕ, ∃ η ∈ Ioo (-(n : ℝ) - 1) (-(n : ℝ)),
      deriv U η = U (-(n : ℝ)) - U (-(n : ℝ) - 1) := by
    intro n
    have hlt : -(n : ℝ) - 1 < -(n : ℝ) := by linarith
    obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope U hlt
      hU_diff.continuous.continuousOn (fun x _ ↦ (hU_diff x).differentiableWithinAt)
    refine ⟨η, hη, ?_⟩
    have hden : -(n : ℝ) - (-(n : ℝ) - 1) = 1 := by ring
    rwa [hden, div_one] at hslope
  choose η hη_mem hη_eq using hstep
  have hneg_bot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hη_bot : Tendsto η atTop atBot :=
    tendsto_atBot_mono (fun n ↦ (hη_mem n).2.le) hneg_bot
  have hd_η : Tendsto (fun n ↦ deriv U (η n)) atTop (𝓝 L) := hd.comp hη_bot
  have hneg1_bot : Tendsto (fun n : ℕ ↦ -(n : ℝ) - 1) atTop atBot := by
    simpa [sub_eq_add_neg] using hneg_bot.atBot_add tendsto_const_nhds
  have hdiff_lim : Tendsto (fun n : ℕ ↦ U (-(n : ℝ)) - U (-(n : ℝ) - 1))
      atTop (𝓝 (uBot - uBot)) :=
    (hU.comp hneg_bot).sub (hU.comp hneg1_bot)
  rw [sub_self] at hdiff_lim
  have hdiff_lim' : Tendsto (fun n ↦ deriv U (η n)) atTop (𝓝 0) := by
    simpa [hη_eq] using hdiff_lim
  exact tendsto_nhds_unique hd_η hdiff_lim'

/-- If `U₁` and `U₁ + U₂` have finite limits as `z → +∞` and `U₂ (1 - (U₁ + U₂))` is integrable
on `(0, ∞)`, then `deriv U₁ z → 0` as `z → +∞`. -/
theorem IsGoOrGrowTW.tendsto_deriv_one_atTop_zero (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂)
    {u₁Top uTop : ℝ} (hU₁ : Tendsto U₁ atTop (𝓝 u₁Top))
    (hU : Tendsto (fun z ↦ U₁ z + U₂ z) atTop (𝓝 uTop))
    (hint : IntegrableOn (fun z ↦ U₂ z * (1 - (U₁ z + U₂ z))) (Ioi 0)) :
    Tendsto (deriv U₁) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun z ↦ U₂ z * (1 - (U₁ z + U₂ z))
  let L : ℝ := deriv U₁ 0 - c * (uTop - (U₁ 0 + U₂ 0)) - ∫ z in Ioi 0, g z
  have h_eq : ∀ b, deriv U₁ b =
      deriv U₁ 0 - c * ((U₁ b + U₂ b) - (U₁ 0 + U₂ 0)) - ∫ z in (0 : ℝ)..b, g z := by
    intro b
    linarith [h.intervalIntegral_speed_eq 0 b]
  have hint_tend : Tendsto (fun b ↦ ∫ z in (0 : ℝ)..b, g z) atTop (𝓝 (∫ z in Ioi 0, g z)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hc_tend : Tendsto (fun b ↦ c * ((U₁ b + U₂ b) - (U₁ 0 + U₂ 0)))
      atTop (𝓝 (c * (uTop - (U₁ 0 + U₂ 0)))) :=
    (tendsto_const_nhds.mul (hU.sub tendsto_const_nhds))
  have hd_tend : Tendsto (deriv U₁) atTop (𝓝 L) :=
    ((tendsto_const_nhds.sub hc_tend).sub hint_tend).congr fun b ↦ (h_eq b).symm
  have hL0 : L = 0 :=
    tendsto_deriv_atTop_zero_of_exists_limit h.differentiable_one hU₁ hd_tend
  rwa [hL0] at hd_tend

/-- If `U₁` and `U₁ + U₂` have finite limits as `z → -∞` and `U₂ (1 - (U₁ + U₂))` is integrable
on `(-∞, 0]`, then `deriv U₁ z → 0` as `z → -∞`. -/
theorem IsGoOrGrowTW.tendsto_deriv_one_atBot_zero (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂)
    {u₁Bot uBot : ℝ} (hU₁ : Tendsto U₁ atBot (𝓝 u₁Bot))
    (hU : Tendsto (fun z ↦ U₁ z + U₂ z) atBot (𝓝 uBot))
    (hint : IntegrableOn (fun z ↦ U₂ z * (1 - (U₁ z + U₂ z))) (Iic 0)) :
    Tendsto (deriv U₁) atBot (𝓝 0) := by
  let g : ℝ → ℝ := fun z ↦ U₂ z * (1 - (U₁ z + U₂ z))
  let L : ℝ := deriv U₁ 0 + c * ((U₁ 0 + U₂ 0) - uBot) + ∫ z in Iic 0, g z
  have h_eq : ∀ a, deriv U₁ a =
      deriv U₁ 0 + c * ((U₁ 0 + U₂ 0) - (U₁ a + U₂ a)) + ∫ z in a..(0 : ℝ), g z := by
    intro a
    linarith [h.intervalIntegral_speed_eq a 0]
  have hint_tend : Tendsto (fun a ↦ ∫ z in a..(0 : ℝ), g z) atBot (𝓝 (∫ z in Iic 0, g z)) :=
    intervalIntegral_tendsto_integral_Iic 0 hint tendsto_id
  have hc_tend : Tendsto (fun a ↦ c * ((U₁ 0 + U₂ 0) - (U₁ a + U₂ a)))
      atBot (𝓝 (c * ((U₁ 0 + U₂ 0) - uBot))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hU))
  have hd_tend : Tendsto (deriv U₁) atBot (𝓝 L) :=
    ((tendsto_const_nhds.add hc_tend).add hint_tend).congr fun a ↦ (h_eq a).symm
  have hL0 : L = 0 :=
    tendsto_deriv_atBot_zero_of_exists_limit h.differentiable_one hU₁ hd_tend
  rwa [hL0] at hd_tend

/-- General exact integral wave-speed identity: for any travelling wave solution whose components
converge at `±∞` and for which `U₂ (1 - (U₁ + U₂))` is integrable on `ℝ`,
`c * (uBot - uTop) = ∫ z, U₂ z * (1 - (U₁ z + U₂ z))`. -/
theorem IsGoOrGrowTW.speed_mul_sub_eq_integral (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂)
    {u₁Top uTop u₁Bot uBot : ℝ} (hU₁_top : Tendsto U₁ atTop (𝓝 u₁Top))
    (hU_top : Tendsto (fun z ↦ U₁ z + U₂ z) atTop (𝓝 uTop))
    (hU₁_bot : Tendsto U₁ atBot (𝓝 u₁Bot))
    (hU_bot : Tendsto (fun z ↦ U₁ z + U₂ z) atBot (𝓝 uBot))
    (hint : Integrable (fun z ↦ U₂ z * (1 - (U₁ z + U₂ z)))) :
    c * (uBot - uTop) = ∫ z : ℝ, U₂ z * (1 - (U₁ z + U₂ z)) := by
  let g : ℝ → ℝ := fun z ↦ U₂ z * (1 - (U₁ z + U₂ z))
  have hd_top : Tendsto (deriv U₁) atTop (𝓝 0) :=
    h.tendsto_deriv_one_atTop_zero hU₁_top hU_top hint.integrableOn
  have hd_bot : Tendsto (deriv U₁) atBot (𝓝 0) :=
    h.tendsto_deriv_one_atBot_zero hU₁_bot hU_bot hint.integrableOn
  have hbot_id : Tendsto (fun x : ℝ ↦ -x) atTop atBot := tendsto_neg_atTop_atBot
  have hint_lim : Tendsto (fun b : ℝ ↦ ∫ z in (-b)..b, g z) atTop (𝓝 (∫ z : ℝ, g z)) :=
    intervalIntegral_tendsto_integral hint hbot_id tendsto_id
  have hlhs_eq : ∀ b : ℝ, ∫ z in (-b)..b, g z =
      c * ((U₁ (-b) + U₂ (-b)) - (U₁ b + U₂ b)) + (deriv U₁ (-b) - deriv U₁ b) := by
    intro b
    linarith [h.intervalIntegral_speed_eq (-b) b]
  have hlhs_lim : Tendsto (fun b : ℝ ↦ ∫ z in (-b)..b, g z)
      atTop (𝓝 (c * (uBot - uTop) + (0 - 0))) := by
    have hlim := ((tendsto_const_nhds (x := c)).mul
      ((hU_bot.comp hbot_id).sub hU_top)).add ((hd_bot.comp hbot_id).sub hd_top)
    exact hlim.congr fun b ↦ (hlhs_eq b).symm
  have heq := tendsto_nhds_unique hlhs_lim hint_lim
  linarith

/-- Exact integral wave-speed identity for an invading front whose total density converges to `1`
at `-∞` and `0` at `+∞`: `c = ∫ z, U₂ z * (1 - (U₁ z + U₂ z))`. -/
theorem IsGoOrGrowFront.speed_eq_integral (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂)
    {u₁Bot : ℝ} (hU₁_bot : Tendsto U₁ atBot (𝓝 u₁Bot))
    (hU_bot : Tendsto (fun z ↦ U₁ z + U₂ z) atBot (𝓝 1))
    (hint : Integrable (fun z ↦ U₂ z * (1 - (U₁ z + U₂ z)))) :
    c = ∫ z : ℝ, U₂ z * (1 - (U₁ z + U₂ z)) := by
  have heq := h.toIsGoOrGrowTW.speed_mul_sub_eq_integral
    h.tendsto_one_atTop h.tendsto_total_atTop hU₁_bot hU_bot hint
  simpa using heq

/-- Exact integral wave-speed identity for a connecting front between `(u₁Neg, u₂Neg)` with
`u₁Neg + u₂Neg = 1` and `(0, 0)`: `c = ∫ z, U₂ z * (1 - (U₁ z + U₂ z))`. -/
theorem IsGoOrGrowConnectingFront.speed_eq_integral {u₁Neg u₂Neg : ℝ}
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) (htot : u₁Neg + u₂Neg = 1)
    (hint : Integrable (fun z ↦ U₂ z * (1 - (U₁ z + U₂ z)))) :
    c = ∫ z : ℝ, U₂ z * (1 - (U₁ z + U₂ z)) := by
  apply h.toIsGoOrGrowFront.speed_eq_integral h.tendsto_one_atBot _ hint
  simpa [htot] using h.tendsto_total_atBot

/-- Nonnegativity of the wave speed `c ≥ 0` for a connecting front with total density bounded by
`1` and `u₁Neg + u₂Neg = 1`. -/
theorem IsGoOrGrowConnectingFront.speed_nonneg {u₁Neg u₂Neg : ℝ}
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) (htot : u₁Neg + u₂Neg = 1)
    (hbound : ∀ z, U₁ z + U₂ z ≤ 1)
    (hint : Integrable (fun z ↦ U₂ z * (1 - (U₁ z + U₂ z)))) : 0 ≤ c := by
  rw [h.speed_eq_integral htot hint]
  exact integral_nonneg fun z ↦
    mul_nonneg (h.toIsGoOrGrowTW.nonneg_two z) (sub_nonneg.mpr (hbound z))

/-- Strict positivity of the wave speed `c > 0` for a connecting front with `U₁ + U₂ ≤ 1`,
`u₁Neg + u₂Neg = 1`, and at least one point where `U₂ > 0` and `U₁ + U₂ < 1`. -/
theorem IsGoOrGrowConnectingFront.speed_pos {u₁Neg u₂Neg : ℝ}
    (h : IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂) (htot : u₁Neg + u₂Neg = 1)
    (hbound : ∀ z, U₁ z + U₂ z ≤ 1)
    (hpos : ∃ z₀, 0 < U₂ z₀ ∧ U₁ z₀ + U₂ z₀ < 1)
    (hint : Integrable (fun z ↦ U₂ z * (1 - (U₁ z + U₂ z)))) : 0 < c := by
  rw [h.speed_eq_integral htot hint]
  obtain ⟨z₀, hz₂, hztot⟩ := hpos
  let g : ℝ → ℝ := fun z ↦ U₂ z * (1 - (U₁ z + U₂ z))
  have hg_cont : Continuous g := h.toIsGoOrGrowTW.continuous_two.mul
    (continuous_const.sub (h.toIsGoOrGrowTW.continuous_one.add h.toIsGoOrGrowTW.continuous_two))
  have hg_nn : 0 ≤ g := fun z ↦
    mul_nonneg (h.toIsGoOrGrowTW.nonneg_two z) (sub_nonneg.mpr (hbound z))
  have hg_nz : g z₀ ≠ 0 := ne_of_gt (mul_pos hz₂ (sub_pos.mpr hztot))
  exact integral_pos_of_integrable_nonneg_ne_zero hg_cont hint hg_nn hg_nz

end IntegralSpeed

/-! ### Steady-state classification and constant travelling waves -/

section SteadyStateClassification

/-- Characterization of constant travelling wave solutions `(u₁, u₂)` for any wave speed `c`. -/
theorem isGoOrGrowTW_const_iff (Γ₁ Γ₂ : ℝ → ℝ) (c u₁ u₂ : ℝ) :
    IsGoOrGrowTW Γ₁ Γ₂ c (fun _ ↦ u₁) (fun _ ↦ u₂) ↔
      0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) ∧
        u₂ * (1 - (u₁ + u₂)) = 0 := by
  rw [isGoOrGrowTW_iff]
  constructor
  · rintro ⟨_, _, hnn, h₁, h₂⟩
    have h0 := hnn 0
    have he₁ := h₁ 0
    have he₂ := h₂ 0
    simp only [deriv_const'] at he₁ he₂
    exact ⟨h0.1, h0.2, by linarith, by linarith⟩
  · rintro ⟨hu₁, hu₂, hbal, hlog⟩
    refine ⟨contDiff_const, contDiff_const, fun _ ↦ ⟨hu₁, hu₂⟩, ?_, ?_⟩
    · intro z
      simp only [deriv_const']
      linarith
    · intro z
      simp only [deriv_const']
      linarith

/-- Every steady state in `[0, 1]^2` gives a constant solution to `IsGoOrGrowTW` for every wave
speed `c`. -/
theorem isGoOrGrowTW_const_of_isGoOrGrowSteadyState {Γ₁ Γ₂ : ℝ → ℝ} {u₁ u₂ : ℝ} (c : ℝ)
    (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) :
    IsGoOrGrowTW Γ₁ Γ₂ c (fun _ ↦ u₁) (fun _ ↦ u₂) :=
  (isGoOrGrowTW_const_iff Γ₁ Γ₂ c u₁ u₂).mpr ⟨h.nonneg_one, h.nonneg_two, h.balance, h.logistic⟩

/-- A constant travelling wave solution `(u₁, u₂)` with `u₁ ≤ 1` and `u₂ ≤ 1` defines a steady
state in `[0, 1]^2`. -/
theorem isGoOrGrowSteadyState_of_isGoOrGrowTW_const {Γ₁ Γ₂ : ℝ → ℝ} {c u₁ u₂ : ℝ}
    (hu₁ : u₁ ≤ 1) (hu₂ : u₂ ≤ 1) (h : IsGoOrGrowTW Γ₁ Γ₂ c (fun _ ↦ u₁) (fun _ ↦ u₂)) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ := by
  obtain ⟨hnn₁, hnn₂, hbal, hlog⟩ := (isGoOrGrowTW_const_iff Γ₁ Γ₂ c u₁ u₂).mp h
  exact ⟨⟨hnn₁, hu₁⟩, ⟨hnn₂, hu₂⟩, hbal, hlog⟩

/-- For `(u₁, u₂)` bounded above by `1`, constant travelling wave solutions coincide with steady
states in `[0, 1]^2`. -/
theorem isGoOrGrowTW_const_iff_steadyState {Γ₁ Γ₂ : ℝ → ℝ} (c : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ≤ 1) (hu₂ : u₂ ≤ 1) :
    IsGoOrGrowTW Γ₁ Γ₂ c (fun _ ↦ u₁) (fun _ ↦ u₂) ↔ IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ :=
  ⟨isGoOrGrowSteadyState_of_isGoOrGrowTW_const hu₁ hu₂,
    isGoOrGrowTW_const_of_isGoOrGrowSteadyState c⟩

/-- If `U₁ → u₁` and `U₂ → u₂` as `z → -∞` for a travelling wave solution and `Γ₁, Γ₂` are
continuous at `u₁ + u₂`, then `(u₁, u₂)` satisfies the nonnegative steady-state equations. -/
theorem steadyState_eqns_of_tendsto_atBot {Γ₁ Γ₂ : ℝ → ℝ} {c u₁ u₂ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (hU₁ : Tendsto U₁ atBot (𝓝 u₁))
    (hU₂ : Tendsto U₂ atBot (𝓝 u₂)) (hΓ₁ : ContinuousAt Γ₁ (u₁ + u₂))
    (hΓ₂ : ContinuousAt Γ₂ (u₁ + u₂)) :
    0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) ∧ u₂ * (1 - (u₁ + u₂)) = 0 := by
  have hu₁ : 0 ≤ u₁ := ge_of_tendsto hU₁ (Eventually.of_forall h.nonneg_one)
  have hu₂ : 0 ≤ u₂ := ge_of_tendsto hU₂ (Eventually.of_forall h.nonneg_two)
  have hU_tot : Tendsto (fun z ↦ U₁ z + U₂ z) atBot (𝓝 (u₁ + u₂)) := hU₁.add hU₂
  have hΓ₁_lim : Tendsto (fun z ↦ Γ₁ (U₁ z + U₂ z)) atBot (𝓝 (Γ₁ (u₁ + u₂))) :=
    hΓ₁.tendsto.comp hU_tot
  have hΓ₂_lim : Tendsto (fun z ↦ Γ₂ (U₁ z + U₂ z)) atBot (𝓝 (Γ₂ (u₁ + u₂))) :=
    hΓ₂.tendsto.comp hU_tot
  let L₁ : ℝ := u₁ * Γ₁ (u₁ + u₂) - u₂ * Γ₂ (u₁ + u₂)
  let L₂ : ℝ := -u₂ * (1 - (u₁ + u₂)) - (u₁ * Γ₁ (u₁ + u₂) - u₂ * Γ₂ (u₁ + u₂))
  have hbal_eq : L₁ = 0 := by
    let F : ℝ → ℝ := fun z ↦ deriv U₁ z + c * U₁ z
    have hF_deriv : ∀ z, HasDerivAt F (deriv (deriv U₁) z + c * deriv U₁ z) z := fun z ↦
      (h.differentiable_deriv_one z).hasDerivAt.add
        ((h.differentiable_one z).hasDerivAt.const_mul c)
    have hF'_eq : ∀ z, deriv F z = U₁ z * Γ₁ (U₁ z + U₂ z) - U₂ z * Γ₂ (U₁ z + U₂ z) := by
      intro z
      rw [(hF_deriv z).deriv]
      linarith [h.ode_one z]
    have hF'_lim : Tendsto (deriv F) atBot (𝓝 L₁) :=
      ((hU₁.mul hΓ₁_lim).sub (hU₂.mul hΓ₂_lim)).congr fun z ↦ (hF'_eq z).symm
    have hF_diff_lim : Tendsto (fun z ↦ F (z + 1) - F z) atBot (𝓝 L₁) := by
      have hmvt : ∀ z : ℝ, ∃ ξ ∈ Ioo z (z + 1), deriv F ξ = F (z + 1) - F z := by
        intro z
        have hlt : z < z + 1 := lt_add_one z
        have hFd : Differentiable ℝ F := fun w ↦ (hF_deriv w).differentiableAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope F hlt hFd.continuous.continuousOn
          (fun w _ ↦ (hFd w).differentiableWithinAt)
        refine ⟨ξ, hξ, ?_⟩
        simpa [add_sub_cancel_left] using hslope
      choose ξ hξ_mem hξ_eq using hmvt
      have hξ_bot : Tendsto ξ atBot atBot :=
        tendsto_atBot_mono (fun z ↦ (hξ_mem z).2.le)
          (tendsto_id.atBot_add tendsto_const_nhds)
      have hξ_lim : Tendsto (fun z ↦ deriv F (ξ z)) atBot (𝓝 L₁) := hF'_lim.comp hξ_bot
      exact hξ_lim.congr fun z ↦ hξ_eq z
    let G : ℝ → ℝ := fun z ↦ U₁ (z + 1) - U₁ z
    have hG_diff : Differentiable ℝ G := fun z ↦
      ((h.differentiable_one (z + 1)).comp z
        (differentiableAt_id.add (differentiableAt_const 1))).sub (h.differentiable_one z)
    have hG_lim : Tendsto G atBot (𝓝 0) := by
      have hG0 : Tendsto G atBot (𝓝 (u₁ - u₁)) :=
        (hU₁.comp (tendsto_id.atBot_add tendsto_const_nhds)).sub hU₁
      simpa using hG0
    have hG'_eq : ∀ z, deriv G z = (F (z + 1) - F z) - c * G z := by
      intro z
      have h1 : HasDerivAt (fun w ↦ U₁ (w + 1)) (deriv U₁ (z + 1)) z := by
        have hcomp := (h.differentiable_one (z + 1)).hasDerivAt.comp z
          ((hasDerivAt_id' z).add_const 1)
        have hfun : (fun w ↦ U₁ (w + 1)) = U₁ ∘ (fun w ↦ w + 1) := rfl
        rw [hfun]
        convert hcomp using 1
        rw [mul_one]
      have hG_at : HasDerivAt G (deriv U₁ (z + 1) - deriv U₁ z) z :=
        h1.sub (h.differentiable_one z).hasDerivAt
      rw [hG_at.deriv]
      simp only [F, G]
      ring
    have hG'_lim : Tendsto (deriv G) atBot (𝓝 L₁) := by
      have hlim : Tendsto (fun z ↦ (F (z + 1) - F z) - c * G z) atBot (𝓝 (L₁ - c * 0)) :=
        hF_diff_lim.sub (tendsto_const_nhds.mul hG_lim)
      rw [mul_zero, sub_zero] at hlim
      exact hlim.congr fun z ↦ (hG'_eq z).symm
    exact tendsto_deriv_atBot_zero_of_exists_limit hG_diff hG_lim hG'_lim
  have hlog_eq : L₂ = 0 := by
    have hrhs_eq : ∀ z, c * deriv U₂ z = -U₂ z * (1 - (U₁ z + U₂ z)) -
        (U₁ z * Γ₁ (U₁ z + U₂ z) - U₂ z * Γ₂ (U₁ z + U₂ z)) := by
      intro z
      linarith [h.ode_two z]
    have hrhs_lim : Tendsto (fun z ↦ c * deriv U₂ z) atBot (𝓝 L₂) := by
      simp_rw [hrhs_eq]
      exact (hU₂.neg.mul (tendsto_const_nhds.sub hU_tot)).sub
        ((hU₁.mul hΓ₁_lim).sub (hU₂.mul hΓ₂_lim))
    by_cases hc : c = 0
    · have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atBot (𝓝 L₂) := by simpa [hc] using hrhs_lim
      exact tendsto_nhds_unique h0 (tendsto_const_nhds (x := (0 : ℝ)))
    · have hd₂_lim : Tendsto (deriv U₂) atBot (𝓝 (L₂ / c)) := by
        have hmul := (tendsto_const_nhds (x := c⁻¹)).mul hrhs_lim
        have hcongr : (fun z ↦ c⁻¹ * (c * deriv U₂ z)) = deriv U₂ := by
          funext z
          rw [inv_mul_cancel_left₀ hc]
        rw [hcongr, inv_mul_eq_div] at hmul
        exact hmul
      have hzero := tendsto_deriv_atBot_zero_of_exists_limit h.differentiable_two hU₂ hd₂_lim
      exact (div_eq_zero_iff.mp hzero).resolve_right hc
  exact ⟨hu₁, hu₂, by linarith [hbal_eq], by linarith [hbal_eq, hlog_eq]⟩

/-- Any travelling wave converging as `z → -∞` to `(u₁, u₂)` with `u₁ ≤ 1`, `u₂ ≤ 1` and
switching rates continuous at `u₁ + u₂` has `(u₁, u₂) ∈ [0, 1]^2` as a steady state. -/
theorem isGoOrGrowSteadyState_of_tendsto_atBot {Γ₁ Γ₂ : ℝ → ℝ} {c u₁ u₂ : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂) (hU₁ : Tendsto U₁ atBot (𝓝 u₁))
    (hU₂ : Tendsto U₂ atBot (𝓝 u₂)) (hu₁ : u₁ ≤ 1) (hu₂ : u₂ ≤ 1)
    (hΓ₁ : ContinuousAt Γ₁ (u₁ + u₂)) (hΓ₂ : ContinuousAt Γ₂ (u₁ + u₂)) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ := by
  obtain ⟨hnn₁, hnn₂, hbal, hlog⟩ := steadyState_eqns_of_tendsto_atBot h hU₁ hU₂ hΓ₁ hΓ₂
  exact ⟨⟨hnn₁, hu₁⟩, ⟨hnn₂, hu₂⟩, hbal, hlog⟩

/-- When `Γ₁ > 0` on `(0, ∞)` and `Γ₁, Γ₂` are continuous, the steady-state limit at `z → -∞`
automatically lies in `[0, 1]^2`. -/
theorem isGoOrGrowSteadyState_of_tendsto_atBot_of_pos {Γ₁ Γ₂ : ℝ → ℝ} {c u₁ u₂ : ℝ}
    {U₁ U₂ : ℝ → ℝ} (hpos : ∀ u > 0, 0 < Γ₁ u) (h : IsGoOrGrowTW Γ₁ Γ₂ c U₁ U₂)
    (hU₁ : Tendsto U₁ atBot (𝓝 u₁)) (hU₂ : Tendsto U₂ atBot (𝓝 u₂))
    (hΓ₁ : ContinuousAt Γ₁ (u₁ + u₂)) (hΓ₂ : ContinuousAt Γ₂ (u₁ + u₂)) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ := by
  obtain ⟨hnn₁, hnn₂, hbal, hlog⟩ := steadyState_eqns_of_tendsto_atBot h hU₁ hU₂ hΓ₁ hΓ₂
  by_cases hu₂ : u₂ = 0
  · subst hu₂
    have hu₁0 : u₁ = 0 := by
      by_contra hne
      have hgt : 0 < u₁ := lt_of_le_of_ne hnn₁ (Ne.symm hne)
      have hmul : 0 < u₁ * Γ₁ (u₁ + 0) := by simpa using mul_pos hgt (hpos u₁ hgt)
      linarith [hbal]
    subst hu₁0
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hbal, hlog⟩
  · have htot : u₁ + u₂ = 1 := by
      have h0 : 1 - (u₁ + u₂) = 0 := (mul_eq_zero.mp hlog).resolve_left hu₂
      linarith
    exact ⟨⟨hnn₁, by linarith⟩, ⟨hnn₂, by linarith⟩, hbal, hlog⟩

/-- An invading front converging as `z → -∞` to `(u₁Neg, u₂Neg)` with `u₁Neg ≤ 1`, `u₂Neg ≤ 1`,
and switching rates continuous at `u₁Neg + u₂Neg` is automatically a connecting front. -/
theorem isGoOrGrowConnectingFront_of_tendsto_atBot {Γ₁ Γ₂ : ℝ → ℝ} {c u₁Neg u₂Neg : ℝ}
    {U₁ U₂ : ℝ → ℝ} (h : IsGoOrGrowFront Γ₁ Γ₂ c U₁ U₂)
    (hU₁ : Tendsto U₁ atBot (𝓝 u₁Neg)) (hU₂ : Tendsto U₂ atBot (𝓝 u₂Neg))
    (hu₁ : u₁Neg ≤ 1) (hu₂ : u₂Neg ≤ 1)
    (hΓ₁ : ContinuousAt Γ₁ (u₁Neg + u₂Neg)) (hΓ₂ : ContinuousAt Γ₂ (u₁Neg + u₂Neg)) :
    IsGoOrGrowConnectingFront Γ₁ Γ₂ c u₁Neg u₂Neg U₁ U₂ :=
  ⟨h, isGoOrGrowSteadyState_of_tendsto_atBot h.toIsGoOrGrowTW hU₁ hU₂ hu₁ hu₂ hΓ₁ hΓ₂,
    hU₁, hU₂⟩

/-- The origin `(0, 0)` is always a steady state of the travelling wave ODE system. -/
theorem isGoOrGrowSteadyState_zero (Γ₁ Γ₂ : ℝ → ℝ) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ 0 0 :=
  ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩

/-- Boundary steady states `(u*, 0) ∈ [0, 1]^2`: occurs when `u* = 0` or `Γ₁(u*) = 0`. -/
theorem isGoOrGrowSteadyState_boundary_iff (Γ₁ Γ₂ : ℝ → ℝ) (uStar : ℝ) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ uStar 0 ↔ uStar ∈ Icc 0 1 ∧ (uStar = 0 ∨ Γ₁ uStar = 0) := by
  rw [isGoOrGrowSteadyState_iff]
  constructor
  · rintro ⟨hu, _, hbal, _⟩
    refine ⟨hu, ?_⟩
    simpa [mul_eq_zero] using hbal
  · rintro ⟨hu, h0 | hΓ⟩
    · subst h0
      exact isGoOrGrowSteadyState_zero Γ₁ Γ₂
    · exact ⟨hu, ⟨le_rfl, zero_le_one⟩, by simp [hΓ], by simp⟩

/-- Any `u* ∈ [0, 1]` with `Γ₁ u* = 0` yields the steady state `(u*, 0)`. -/
theorem isGoOrGrowSteadyState_boundary {Γ₁ Γ₂ : ℝ → ℝ} {uStar : ℝ}
    (hu : uStar ∈ Icc 0 1) (hΓ : Γ₁ uStar = 0) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ uStar 0 :=
  (isGoOrGrowSteadyState_boundary_iff Γ₁ Γ₂ uStar).mpr ⟨hu, Or.inr hΓ⟩

/-- Whenever `Γ₁ 1 ≥ 0`, `Γ₂ 1 ≥ 0`, and `Γ₁ 1 + Γ₂ 1 > 0`, the coexistence state
`(Γ₂ 1 / (Γ₁ 1 + Γ₂ 1), Γ₁ 1 / (Γ₁ 1 + Γ₂ 1))` is a steady state in `[0, 1]^2`. -/
theorem isGoOrGrowSteadyState_coexistence {Γ₁ Γ₂ : ℝ → ℝ}
    (h₁ : 0 ≤ Γ₁ 1) (h₂ : 0 ≤ Γ₂ 1) (hsum : 0 < Γ₁ 1 + Γ₂ 1) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ (Γ₂ 1 / (Γ₁ 1 + Γ₂ 1)) (Γ₁ 1 / (Γ₁ 1 + Γ₂ 1)) := by
  have hne : Γ₁ 1 + Γ₂ 1 ≠ 0 := ne_of_gt hsum
  have htot : Γ₂ 1 / (Γ₁ 1 + Γ₂ 1) + Γ₁ 1 / (Γ₁ 1 + Γ₂ 1) = 1 := by
    field_simp [hne]
    ring
  refine ⟨⟨div_nonneg h₂ hsum.le, (div_le_one hsum).mpr (le_add_of_nonneg_left h₁)⟩,
    ⟨div_nonneg h₁ hsum.le, (div_le_one hsum).mpr (le_add_of_nonneg_right h₂)⟩, ?_, ?_⟩
  · rw [htot]
    ring
  · rw [htot]
    simp

/-- General trichotomy for steady states `(u₁, u₂) ∈ [0, 1]^2`: either `(0, 0)`, a boundary steady
state `(u₁, 0)` with `u₁ ∈ (0, 1]` and `Γ₁ u₁ = 0`, or an interior/unit-density state with
`u₂ > 0`, `u₁ + u₂ = 1`, and `u₁ Γ₁ 1 = u₂ Γ₂ 1`. -/
theorem isGoOrGrowSteadyState_trichotomy {Γ₁ Γ₂ : ℝ → ℝ} {u₁ u₂ : ℝ}
    (h : IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂) :
    (u₁ = 0 ∧ u₂ = 0) ∨
      (u₂ = 0 ∧ u₁ ∈ Ioc 0 1 ∧ Γ₁ u₁ = 0) ∨
      (0 < u₂ ∧ u₁ + u₂ = 1 ∧ u₁ * Γ₁ 1 = u₂ * Γ₂ 1) := by
  by_cases hu₂ : u₂ = 0
  · subst hu₂
    by_cases hu₁ : u₁ = 0
    · exact Or.inl ⟨hu₁, rfl⟩
    · refine Or.inr (Or.inl ⟨rfl, ⟨lt_of_le_of_ne h.nonneg_one (Ne.symm hu₁), h.le_one_one⟩, ?_⟩)
      have hbal := h.balance
      simp only [add_zero, zero_mul] at hbal
      exact (mul_eq_zero.mp hbal).resolve_left hu₁
  · have hpos₂ : 0 < u₂ := lt_of_le_of_ne h.nonneg_two (Ne.symm hu₂)
    have htot : u₁ + u₂ = 1 := by
      have h0 : 1 - (u₁ + u₂) = 0 := (mul_eq_zero.mp h.logistic).resolve_left hu₂
      linarith
    have hbal := h.balance
    rw [htot] at hbal
    exact Or.inr (Or.inr ⟨hpos₂, htot, hbal⟩)

/-- Exact classification of steady states in `[0, 1]^2` when `Γ₁ > 0` on `(0, ∞)` and `Γ₂ 1 ≥ 0`:
the steady states are precisely `(0, 0)` and
`(Γ₂ 1 / (Γ₁ 1 + Γ₂ 1), Γ₁ 1 / (Γ₁ 1 + Γ₂ 1))`. -/
theorem isGoOrGrowSteadyState_iff_of_pos {Γ₁ Γ₂ : ℝ → ℝ} (h₁ : ∀ u > 0, 0 < Γ₁ u)
    (h₂ : 0 ≤ Γ₂ 1) (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState Γ₁ Γ₂ u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨
        (u₁ = Γ₂ 1 / (Γ₁ 1 + Γ₂ 1) ∧ u₂ = Γ₁ 1 / (Γ₁ 1 + Γ₂ 1)) := by
  have hΓ₁_one : 0 < Γ₁ 1 := h₁ 1 zero_lt_one
  have hsum : 0 < Γ₁ 1 + Γ₂ 1 := add_pos_of_pos_of_nonneg hΓ₁_one h₂
  have hne : Γ₁ 1 + Γ₂ 1 ≠ 0 := ne_of_gt hsum
  constructor
  · intro h
    rcases isGoOrGrowSteadyState_trichotomy h with
      ⟨rfl, rfl⟩ | ⟨_, hu₁_mem, hΓ₁_zero⟩ | ⟨_, htot, hbal⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim ((h₁ u₁ hu₁_mem.1).ne' hΓ₁_zero)
    · right
      have hu₂ : u₂ = 1 - u₁ := by linarith
      have hmul₁ : u₁ * (Γ₁ 1 + Γ₂ 1) = Γ₂ 1 := by
        calc
          u₁ * (Γ₁ 1 + Γ₂ 1) = u₁ * Γ₁ 1 + u₁ * Γ₂ 1 := by ring
          _ = u₂ * Γ₂ 1 + u₁ * Γ₂ 1 := by rw [hbal]
          _ = (u₁ + u₂) * Γ₂ 1 := by ring
          _ = Γ₂ 1 := by rw [htot, one_mul]
      have hmul₂ : u₂ * (Γ₁ 1 + Γ₂ 1) = Γ₁ 1 := by
        calc
          u₂ * (Γ₁ 1 + Γ₂ 1) = u₂ * Γ₁ 1 + u₂ * Γ₂ 1 := by ring
          _ = u₂ * Γ₁ 1 + u₁ * Γ₁ 1 := by rw [← hbal]
          _ = (u₁ + u₂) * Γ₁ 1 := by ring
          _ = Γ₁ 1 := by rw [htot, one_mul]
      exact ⟨(eq_div_iff hne).mpr hmul₁, (eq_div_iff hne).mpr hmul₂⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isGoOrGrowSteadyState_zero Γ₁ Γ₂
    · exact isGoOrGrowSteadyState_coexistence hΓ₁_one.le h₂ hsum

end SteadyStateClassification

/-! ### Explicit steady states for the benchmark switching pairs -/

section BenchmarkSteadyStates

/-- Steady states in `[0, 1]^2` for constant switching rates `γ₁ > 0`, `γ₂ ≥ 0`: precisely `(0, 0)`
and `(γ₂ / (γ₁ + γ₂), γ₁ / (γ₁ + γ₂))`. -/
theorem isGoOrGrowSteadyState_const_iff {γ₁ γ₂ : ℝ} (h₁ : 0 < γ₁) (h₂ : 0 ≤ γ₂) (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (constSwitching γ₁) (constSwitching γ₂) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = γ₂ / (γ₁ + γ₂) ∧ u₂ = γ₁ / (γ₁ + γ₂)) :=
  isGoOrGrowSteadyState_iff_of_pos (fun _ _ ↦ h₁) h₂ u₁ u₂

/-- Benchmark steady states for `Γ₁(ρ) = 0.5`, `Γ₂(ρ) = 1`: precisely `(0, 0)` and
`(2 / 3, 1 / 3)`. -/
theorem isGoOrGrowSteadyState_const_half_one_iff (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (constSwitching (1 / 2)) (constSwitching 1) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 2 / 3 ∧ u₂ = 1 / 3) := by
  rw [isGoOrGrowSteadyState_const_iff (by norm_num) (by norm_num)]
  norm_num

/-- Steady states in `[0, 1]^2` for constant `Γ₁ = γ₁ > 0` and linear `Γ₂(ρ) = β ρ` (`β ≥ 0`):
precisely `(0, 0)` and `(β / (γ₁ + β), γ₁ / (γ₁ + β))`. -/
theorem isGoOrGrowSteadyState_const_linear_iff {γ₁ β : ℝ} (h₁ : 0 < γ₁) (hβ : 0 ≤ β)
    (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (constSwitching γ₁) (linearSwitching β) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = β / (γ₁ + β) ∧ u₂ = γ₁ / (γ₁ + β)) := by
  have hpos : ∀ u > 0, 0 < constSwitching γ₁ u := fun _ _ ↦ h₁
  have h2 : 0 ≤ linearSwitching β 1 := by simp [hβ]
  rw [isGoOrGrowSteadyState_iff_of_pos hpos h2]
  simp [constSwitching_apply, linearSwitching_apply]

/-- Benchmark steady states for `Γ₁(ρ) = 0.5`, `Γ₂(ρ) = 1.5 ρ`: precisely `(0, 0)` and
`(3 / 4, 1 / 4)`. -/
theorem isGoOrGrowSteadyState_const_half_linear_iff (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (constSwitching (1 / 2)) (linearSwitching (3 / 2)) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 3 / 4 ∧ u₂ = 1 / 4) := by
  rw [isGoOrGrowSteadyState_const_linear_iff (by norm_num) (by norm_num)]
  norm_num

/-- Steady states in `[0, 1]^2` for `Γ₁(ρ) = γ₁ (1 - ρ)` (`γ₁ > 0`) and `Γ₂(ρ) = β ρ` (`β > 0`):
precisely `(0, 0)` and the boundary steady state `(1, 0)`. -/
theorem isGoOrGrowSteadyState_oneSub_linear_iff {γ₁ β : ℝ} (h₁ : 0 < γ₁) (hβ : 0 < β)
    (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (oneSubSwitching γ₁) (linearSwitching β) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 1 ∧ u₂ = 0) := by
  constructor
  · intro h
    rcases isGoOrGrowSteadyState_trichotomy h with
      ⟨rfl, rfl⟩ | ⟨rfl, hu₁_mem, hΓ₁⟩ | ⟨hu₂_pos, _, hbal⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      simp only [oneSubSwitching_apply] at hΓ₁
      have h1 : 1 - u₁ = 0 := (mul_eq_zero.mp hΓ₁).resolve_left h₁.ne'
      exact ⟨by linarith, rfl⟩
    · simp only [oneSubSwitching_apply, linearSwitching_apply, sub_self, mul_zero,
        mul_one] at hbal
      exact False.elim (hβ.ne' (mul_eq_zero.mp hbal.symm |>.resolve_left hu₂_pos.ne'))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isGoOrGrowSteadyState_zero _ _
    · exact isGoOrGrowSteadyState_boundary ⟨zero_le_one, le_rfl⟩ (oneSubSwitching_one γ₁)

/-- Benchmark steady states for `Γ₁(ρ) = 0.5 (1 - ρ)`, `Γ₂(ρ) = 1.5 ρ`: precisely `(0, 0)` and
`(1, 0)`. -/
theorem isGoOrGrowSteadyState_oneSub_half_linear_iff (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (oneSubSwitching (1 / 2)) (linearSwitching (3 / 2)) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 1 ∧ u₂ = 0) :=
  isGoOrGrowSteadyState_oneSub_linear_iff (by norm_num) (by norm_num) u₁ u₂

/-- Steady states in `[0, 1]^2` for the Hill-type switching pair `(hillDecSwitching γ₁ k,
hillIncSwitching β k)` with `γ₁ > 0`, `β ≥ 0`, `k ≠ 0`: precisely `(0, 0)` and
`(β / (γ₁ k^2 + β), γ₁ k^2 / (γ₁ k^2 + β))`. -/
theorem isGoOrGrowSteadyState_hill_iff {γ₁ β k : ℝ} (h₁ : 0 < γ₁) (hβ : 0 ≤ β) (hk : k ≠ 0)
    (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (hillDecSwitching γ₁ k) (hillIncSwitching β k) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨
        (u₁ = β / (γ₁ * k ^ 2 + β) ∧ u₂ = γ₁ * k ^ 2 / (γ₁ * k ^ 2 + β)) := by
  have hpos : ∀ u > 0, 0 < hillDecSwitching γ₁ k u := fun u _ ↦ hillDecSwitching_pos h₁ hk u
  rw [isGoOrGrowSteadyState_iff_of_pos hpos (hillIncSwitching_nonneg hβ k 1)]
  have hden : k ^ 2 + 1 ≠ 0 := by positivity
  have hdec : hillDecSwitching γ₁ k 1 = γ₁ * k ^ 2 / (k ^ 2 + 1) := by
    rw [hillDecSwitching_eq_div hk]
    ring
  have hinc : hillIncSwitching β k 1 = β / (k ^ 2 + 1) := by
    rw [hillIncSwitching_apply]
    ring
  rw [hdec, hinc]
  have heq₁ : (β / (k ^ 2 + 1)) / (γ₁ * k ^ 2 / (k ^ 2 + 1) + β / (k ^ 2 + 1)) =
      β / (γ₁ * k ^ 2 + β) := by
    field_simp [hden]
  have heq₂ : (γ₁ * k ^ 2 / (k ^ 2 + 1)) / (γ₁ * k ^ 2 / (k ^ 2 + 1) + β / (k ^ 2 + 1)) =
      γ₁ * k ^ 2 / (γ₁ * k ^ 2 + β) := by
    field_simp [hden]
  rw [heq₁, heq₂]

/-- Benchmark steady states for the Hill-type pair `Γ₁(ρ) = 0.5 (1 - ρ^2 / (0.5^2 + ρ^2))`,
`Γ₂(ρ) = 1.5 ρ^2 / (0.5^2 + ρ^2)`: precisely `(0, 0)` and `(12 / 13, 1 / 13)`. -/
theorem isGoOrGrowSteadyState_hill_benchmark_iff (u₁ u₂ : ℝ) :
    IsGoOrGrowSteadyState (hillDecSwitching (1 / 2) (1 / 2))
        (hillIncSwitching (3 / 2) (1 / 2)) u₁ u₂ ↔
      (u₁ = 0 ∧ u₂ = 0) ∨ (u₁ = 12 / 13 ∧ u₂ = 1 / 13) := by
  rw [isGoOrGrowSteadyState_hill_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end BenchmarkSteadyStates

/-! ### Explicit non-constant connecting-front witness -/

section Witness

/-- Explicit non-constant connecting travelling wave front `(0, z ↦ (1 + exp (z / c))⁻¹)` for
any `c > 0` and any switching rate `Γ₁` paired with `Γ₂ = constSwitching 0`, connecting `(0, 1)`
at `-∞` to `(0, 0)` at `+∞`. -/
theorem isGoOrGrowConnectingFront_logistic (Γ₁ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    IsGoOrGrowConnectingFront Γ₁ (constSwitching 0) c 0 1
      (fun _ ↦ 0) (fun z ↦ (1 + Real.exp (z / c))⁻¹) := by
  let U₂ : ℝ → ℝ := fun z ↦ (1 + Real.exp (z / c))⁻¹
  have hden_pos : ∀ z, 0 < 1 + Real.exp (z / c) := fun z ↦ by positivity
  have hden_ne : ∀ z, 1 + Real.exp (z / c) ≠ 0 := fun z ↦ (hden_pos z).ne'
  have hU₂_cd : ContDiff ℝ 1 U₂ :=
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.div_const c))).inv hden_ne
  have hU₂_hasDeriv : ∀ z, HasDerivAt U₂ (-(U₂ z * (1 - U₂ z)) / c) z := by
    intro z
    have hexp : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp (w / c)) (Real.exp (z / c) * (1 / c)) z := by
      simpa using ((Real.hasDerivAt_exp (z / c)).comp z
        ((hasDerivAt_id z).div_const c)).const_add 1
    have hinv := hexp.inv (hden_ne z)
    convert hinv using 1
    simp only [U₂]
    field_simp [hden_ne z, hc.ne']
    ring
  have hTW : IsGoOrGrowTW Γ₁ (constSwitching 0) c (fun _ ↦ 0) U₂ := by
    refine ⟨contDiff_const, hU₂_cd, fun z ↦ ⟨le_rfl, by positivity⟩, ?_, ?_⟩
    · intro z
      simp [constSwitching_apply]
    · intro z
      rw [(hU₂_hasDeriv z).deriv, constSwitching_apply]
      field_simp [hc.ne']
      ring
  have hdiv_top : Tendsto (fun z : ℝ ↦ z / c) atTop atTop :=
    tendsto_id.atTop_div_const hc
  have hdiv_bot : Tendsto (fun z : ℝ ↦ z / c) atBot atBot :=
    tendsto_id.atBot_div_const hc
  have hexp_top : Tendsto (fun z : ℝ ↦ 1 + Real.exp (z / c)) atTop atTop := by
    simpa [add_comm] using
      (Real.tendsto_exp_atTop.comp hdiv_top).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hU₂_top : Tendsto U₂ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hexp_top
  have hexp_bot : Tendsto (fun z : ℝ ↦ 1 + Real.exp (z / c)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot).comp hdiv_bot)
  have hU₂_bot : Tendsto U₂ atBot (𝓝 1) := by
    simpa using hexp_bot.inv₀ one_ne_zero
  have hss : IsGoOrGrowSteadyState Γ₁ (constSwitching 0) 0 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by simp [constSwitching_apply], by simp⟩
  exact ⟨⟨hTW, tendsto_const_nhds, hU₂_top⟩, hss, tendsto_const_nhds, hU₂_bot⟩

/-- The logistic connecting front yields both a genuine planar wave PDE solution and direct
verification of the wave-speed integral identity `c = ∫ z, U₂ z * (1 - U₂ z)`. -/
theorem isGoOrGrowConnectingFront_logistic_integral (Γ₁ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z ↦ (1 + Real.exp (z / c))⁻¹ * (1 - (1 + Real.exp (z / c))⁻¹)) ∧
      c = ∫ z : ℝ, (1 + Real.exp (z / c))⁻¹ * (1 - (1 + Real.exp (z / c))⁻¹) := by
  let U₂ : ℝ → ℝ := fun z ↦ (1 + Real.exp (z / c))⁻¹
  let f : ℝ → ℝ := fun z ↦ -c * U₂ z
  let g : ℝ → ℝ := fun z ↦ U₂ z * (1 - U₂ z)
  have hcf := isGoOrGrowConnectingFront_logistic Γ₁ hc
  have hf_deriv : ∀ z, HasDerivAt f (g z) z := by
    intro z
    have hden : 1 + Real.exp (z / c) ≠ 0 := by positivity
    have hexp : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp (w / c)) (Real.exp (z / c) * (1 / c)) z := by
      simpa using ((Real.hasDerivAt_exp (z / c)).comp z
        ((hasDerivAt_id z).div_const c)).const_add 1
    have hinv := (hexp.inv hden).const_mul (-c)
    convert hinv using 1
    simp only [g, U₂]
    field_simp [hden, hc.ne']
    ring
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by
    have hle : U₂ z ≤ 1 := by
      have hge1 : 1 ≤ 1 + Real.exp (z / c) := le_add_of_nonneg_right (Real.exp_pos _).le
      exact inv_le_one_of_one_le₀ hge1
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  have hf_top : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (tendsto_const_nhds (x := -c)).mul hcf.toIsGoOrGrowFront.tendsto_two_atTop
  have hf_bot : Tendsto f atBot (𝓝 (-c)) := by
    simpa [f] using (tendsto_const_nhds (x := -c)).mul hcf.tendsto_two_atBot
  have hint_Ioi : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦ hf_deriv z) (fun z _ ↦ hg_nn z) hf_top
  have hint_Iic : IntegrableOn g (Iic 0) := by
    let fNeg : ℝ → ℝ := fun z ↦ f (-z)
    let gNeg : ℝ → ℝ := fun z ↦ -g (-z)
    have hfNeg_deriv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt fNeg (gNeg z) z := by
      intro z _
      have hcomp := (hf_deriv (-z)).comp z (hasDerivAt_neg z)
      have hf_eq : fNeg = f ∘ Neg.neg := rfl
      rw [hf_eq]
      convert hcomp using 1
      simp [gNeg]
    have hfNeg_top : Tendsto fNeg atTop (𝓝 (-c)) :=
      hf_bot.comp tendsto_neg_atTop_atBot
    have hint_neg : IntegrableOn gNeg (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonpos' hfNeg_deriv (fun z _ ↦ neg_nonpos.mpr (hg_nn (-z)))
        hfNeg_top
    have hint_pre := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_neg
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by
      ext x
      simp
    rw [hpre] at hint_pre
    have heq : IntegrableOn g (Iio 0) := by
      simpa [gNeg, Function.comp_def] using hint_pre.neg
    exact heq.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_Ioi
  refine ⟨hint, ?_⟩
  simpa [U₂] using hcf.speed_eq_integral (by norm_num) (by simpa [U₂] using hint)

/-- The planar wave induced by the logistic connecting front solves the go-or-grow PDE system on
`ℝ^d × [0, ∞)` for any unit direction `‖r‖ = 1` and speed `c > 0`. -/
theorem isGoOrGrowConnectingFront_logistic_planarWave {d : ℕ} (Γ₁ : ℝ → ℝ) {c : ℝ}
    (hc : 0 < c) {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1) :
    IsGoOrGrowSol Γ₁ (constSwitching 0) (planarWave (fun _ ↦ 0) r c)
      (planarWave (fun z ↦ (1 + Real.exp (z / c))⁻¹) r c) :=
  isGoOrGrowSol_planarWave_of_isGoOrGrowTW hr
    (isGoOrGrowConnectingFront_logistic Γ₁ hc).toIsGoOrGrowTW

end Witness

end Papers.arxiv_2404_11251
