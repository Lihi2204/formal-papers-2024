/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Ivanov, Sergiy Shelyag, "Explicit
   Periodic Solutions in a Delay Differential Equation", arXiv:2402.08197,
   https://arxiv.org/abs/2402.08197. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DelayDifferential.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_08197.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delay Differential Equation Solutions, Step Method, and Periodicity Infrastructure

Formalizes forward Cauchy solutions (`IsForwardDDESol`, `IsC1ForwardDDESol`), global periodic
solutions (`IsPeriodicDDESol`, `IsC1PeriodicDDESol`), slow oscillation (`IsSlowlyOscillating`),
asymptotic stability (`IsAsymptoticallyStablePeriodicSol`), the step-method existence and
uniqueness theory (`stepSol`, `eqOn_of_isForwardDDESol`, `isForwardDDESol_stepSol_a₀`,
`isC1ForwardDDESol_stepSol`), odd symmetry, trivial zero solutions, and periodic extensions.

## Main declarations

* Solution predicates: `Papers.arxiv_2402_08197.IsForwardDDESol`,
  `Papers.arxiv_2402_08197.IsC1ForwardDDESol`,
  `Papers.arxiv_2402_08197.IsPeriodicDDESol`,
  `Papers.arxiv_2402_08197.IsC1PeriodicDDESol`,
  `Papers.arxiv_2402_08197.IsSlowlyOscillating`,
  `Papers.arxiv_2402_08197.IsAsymptoticallyStablePeriodicSol`.
* Step-method existence and uniqueness: `Papers.arxiv_2402_08197.stepSol`,
  `Papers.arxiv_2402_08197.stepSol_eq_integral`,
  `Papers.arxiv_2402_08197.eqOn_of_isForwardDDESol`,
  `Papers.arxiv_2402_08197.isC1ForwardDDESol_stepSol`,
  `Papers.arxiv_2402_08197.isForwardDDESol_stepSol_a₀`.
* Symmetry, zero solution, and periodic extension:
  `Papers.arxiv_2402_08197.isPeriodicDDESol_zero`,
  `Papers.arxiv_2402_08197.IsPeriodicDDESol.neg`,
  `Papers.arxiv_2402_08197.periodicExtend`,
  `Papers.arxiv_2402_08197.isPeriodicDDESol_periodicExtend`,
  `Papers.arxiv_2402_08197.isC1PeriodicDDESol_periodicExtend`,
  `Papers.arxiv_2402_08197.isForwardDDESol_shift_period`.

## Source correspondence

* `main.tex` (`arXiv:2402.08197`):
  * Section `\label{Intro}` (lines 96--98): trivial zero solution `isPeriodicDDESol_zero`.
  * Section `\label{Prelim}` (lines 120--139): equation `\label{DDE}`, step-method existence,
    uniqueness, and piecewise-affine regularity (`IsForwardDDESol`, `stepSol`,
    `eqOn_of_isForwardDDESol`, `isForwardDDESol_stepSol_a₀`).
  * Subsection `\label{ExplicitPS}` (lines 162--165, 191--207): slow oscillation
    `IsSlowlyOscillating`, asymptotic stability `IsAsymptoticallyStablePeriodicSol`, odd symmetry.
  * Subsection `\label{Smooth}` (lines 247--258): `C¹` smoothed solutions `IsC1ForwardDDESol`,
    `IsC1PeriodicDDESol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08197

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Solution Predicates, Zero Solutions, and Odd Symmetry -/

section SolutionPredicates

/-- A function `x : ℝ → ℝ` is a forward solution of `x'(t) = a(t) f(x(t - 1))` with initial
history `φ` on `[-1, 0]` if `x` agrees with `φ` on `[-1, 0]`, is continuous on `[-1, ∞)`, and
has derivative `a(t) f(x(t - 1))` everywhere on `(0, ∞)` outside a countable set. -/
def IsForwardDDESol (a f φ x : ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc (-1 : ℝ) 0, x s = φ s) ∧
  ContinuousOn x (Ici (-1)) ∧
  ∃ S : Set ℝ, S.Countable ∧
    ∀ t ∈ Ioi (0 : ℝ) \ S, HasDerivAt x (a t * f (x (t - 1))) t

/-- Definitional unfolding of `IsForwardDDESol`. -/
theorem isForwardDDESol_def (a f φ x : ℝ → ℝ) :
    IsForwardDDESol a f φ x =
      ((∀ s ∈ Icc (-1 : ℝ) 0, x s = φ s) ∧
      ContinuousOn x (Ici (-1)) ∧
      ∃ S : Set ℝ, S.Countable ∧
        ∀ t ∈ Ioi (0 : ℝ) \ S, HasDerivAt x (a t * f (x (t - 1))) t) := by
  unfold IsForwardDDESol; rfl

/-- Equivalence characterization of `IsForwardDDESol`. -/
theorem isForwardDDESol_iff (a f φ x : ℝ → ℝ) :
    IsForwardDDESol a f φ x ↔
      (∀ s ∈ Icc (-1 : ℝ) 0, x s = φ s) ∧
      ContinuousOn x (Ici (-1)) ∧
      ∃ S : Set ℝ, S.Countable ∧
        ∀ t ∈ Ioi (0 : ℝ) \ S, HasDerivAt x (a t * f (x (t - 1))) t := by
  rw [isForwardDDESol_def]

/-- A function `x : ℝ → ℝ` is a continuously differentiable forward solution of
`x'(t) = a(t) f(x(t - 1))` with initial history `φ` on `[-1, 0]` if `x` agrees with `φ` on
`[-1, 0]`, is continuous on `[-1, ∞)`, is `C¹` on `(0, ∞)`, and satisfies
`x'(t) = a(t) f(x(t - 1))` at every `t > 0`. -/
def IsC1ForwardDDESol (a f φ x : ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc (-1 : ℝ) 0, x s = φ s) ∧
  ContinuousOn x (Ici (-1)) ∧
  (∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (a t * f (x (t - 1))) t) ∧
  ContDiffOn ℝ 1 x (Ioi 0)

/-- Definitional unfolding of `IsC1ForwardDDESol`. -/
theorem isC1ForwardDDESol_def (a f φ x : ℝ → ℝ) :
    IsC1ForwardDDESol a f φ x =
      ((∀ s ∈ Icc (-1 : ℝ) 0, x s = φ s) ∧
      ContinuousOn x (Ici (-1)) ∧
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (a t * f (x (t - 1))) t) ∧
      ContDiffOn ℝ 1 x (Ioi 0)) := by
  unfold IsC1ForwardDDESol; rfl

/-- Equivalence characterization of `IsC1ForwardDDESol`. -/
theorem isC1ForwardDDESol_iff (a f φ x : ℝ → ℝ) :
    IsC1ForwardDDESol a f φ x ↔
      (∀ s ∈ Icc (-1 : ℝ) 0, x s = φ s) ∧
      ContinuousOn x (Ici (-1)) ∧
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt x (a t * f (x (t - 1))) t) ∧
      ContDiffOn ℝ 1 x (Ioi 0) := by
  rw [isC1ForwardDDESol_def]

/-- Every `C¹` forward DDE solution is a forward DDE solution. -/
theorem IsC1ForwardDDESol.isForwardDDESol {a f φ x : ℝ → ℝ} (hx : IsC1ForwardDDESol a f φ x) :
    IsForwardDDESol a f φ x := by
  rw [isC1ForwardDDESol_iff] at hx
  refine (isForwardDDESol_iff _ _ _ _).mpr ⟨hx.1, hx.2.1, ∅, countable_empty, ?_⟩
  intro t ht
  exact hx.2.2.1 t ht.1

/-- A global `T`-periodic solution `x : ℝ → ℝ` of `x'(t) = a(t) f(x(t - 1))` with `T > 0`,
continuous on `ℝ`, and differentiable off a countable set. -/
def IsPeriodicDDESol (a f : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < T ∧
  Function.Periodic x T ∧
  Continuous x ∧
  ∃ S : Set ℝ, S.Countable ∧
    ∀ t ∉ S, HasDerivAt x (a t * f (x (t - 1))) t

/-- Definitional unfolding of `IsPeriodicDDESol`. -/
theorem isPeriodicDDESol_def (a f : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) :
    IsPeriodicDDESol a f T x =
      (0 < T ∧
      Function.Periodic x T ∧
      Continuous x ∧
      ∃ S : Set ℝ, S.Countable ∧
        ∀ t ∉ S, HasDerivAt x (a t * f (x (t - 1))) t) := by
  unfold IsPeriodicDDESol; rfl

/-- Equivalence characterization of `IsPeriodicDDESol`. -/
theorem isPeriodicDDESol_iff (a f : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) :
    IsPeriodicDDESol a f T x ↔
      0 < T ∧
      Function.Periodic x T ∧
      Continuous x ∧
      ∃ S : Set ℝ, S.Countable ∧
        ∀ t ∉ S, HasDerivAt x (a t * f (x (t - 1))) t := by
  rw [isPeriodicDDESol_def]

/-- A global `C¹` `T`-periodic solution `x : ℝ → ℝ` of `x'(t) = a(t) f(x(t - 1))` with `T > 0`
satisfying `HasDerivAt x (a t * f (x (t - 1))) t` at every `t ∈ ℝ`. -/
def IsC1PeriodicDDESol (a f : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < T ∧
  Function.Periodic x T ∧
  ContDiff ℝ 1 x ∧
  ∀ t : ℝ, HasDerivAt x (a t * f (x (t - 1))) t

/-- Definitional unfolding of `IsC1PeriodicDDESol`. -/
theorem isC1PeriodicDDESol_def (a f : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) :
    IsC1PeriodicDDESol a f T x =
      (0 < T ∧
      Function.Periodic x T ∧
      ContDiff ℝ 1 x ∧
      ∀ t : ℝ, HasDerivAt x (a t * f (x (t - 1))) t) := by
  unfold IsC1PeriodicDDESol; rfl

/-- Equivalence characterization of `IsC1PeriodicDDESol`. -/
theorem isC1PeriodicDDESol_iff (a f : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) :
    IsC1PeriodicDDESol a f T x ↔
      0 < T ∧
      Function.Periodic x T ∧
      ContDiff ℝ 1 x ∧
      ∀ t : ℝ, HasDerivAt x (a t * f (x (t - 1))) t := by
  rw [isC1PeriodicDDESol_def]

/-- Every `C¹` periodic DDE solution is a periodic DDE solution. -/
theorem IsC1PeriodicDDESol.isPeriodicDDESol {a f : ℝ → ℝ} {T : ℝ} {x : ℝ → ℝ}
    (hx : IsC1PeriodicDDESol a f T x) : IsPeriodicDDESol a f T x := by
  rw [isC1PeriodicDDESol_iff] at hx
  refine (isPeriodicDDESol_iff _ _ _ _).mpr
    ⟨hx.1, hx.2.1, hx.2.2.1.continuous, ∅, countable_empty, fun t _ ↦ hx.2.2.2 t⟩

/-- A global `IsPeriodicDDESol` restricts to a forward DDE solution with initial history `x` on
`[-1, 0]`. -/
theorem IsPeriodicDDESol.isForwardDDESol {a f : ℝ → ℝ} {T : ℝ} {x : ℝ → ℝ}
    (hx : IsPeriodicDDESol a f T x) : IsForwardDDESol a f x x := by
  rw [isPeriodicDDESol_iff] at hx
  obtain ⟨S, hS, hd⟩ := hx.2.2.2
  exact (isForwardDDESol_iff _ _ _ _).mpr
    ⟨fun _ _ ↦ rfl, hx.2.2.1.continuousOn, S, hS, fun t ht ↦ hd t ht.2⟩

/-- A function `x : ℝ → ℝ` is slowly oscillating (for unit delay `1`) if it is oscillatory, takes
both positive and negative values arbitrarily far forward, and any two distinct zeros are
separated by a distance strictly greater than `1`. -/
def IsSlowlyOscillating (x : ℝ → ℝ) : Prop :=
  ODE.IsOscillatory x ∧
  (∀ M : ℝ, ∃ t ≥ M, 0 < x t) ∧
  (∀ M : ℝ, ∃ t ≥ M, x t < 0) ∧
  ∀ z₁ z₂ : ℝ, x z₁ = 0 → x z₂ = 0 → z₁ < z₂ → 1 < z₂ - z₁

/-- Definitional unfolding of `IsSlowlyOscillating`. -/
theorem isSlowlyOscillating_def (x : ℝ → ℝ) :
    IsSlowlyOscillating x =
      (ODE.IsOscillatory x ∧
      (∀ M : ℝ, ∃ t ≥ M, 0 < x t) ∧
      (∀ M : ℝ, ∃ t ≥ M, x t < 0) ∧
      ∀ z₁ z₂ : ℝ, x z₁ = 0 → x z₂ = 0 → z₁ < z₂ → 1 < z₂ - z₁) := by
  unfold IsSlowlyOscillating; rfl

/-- Equivalence characterization of `IsSlowlyOscillating`. -/
theorem isSlowlyOscillating_iff (x : ℝ → ℝ) :
    IsSlowlyOscillating x ↔
      ODE.IsOscillatory x ∧
      (∀ M : ℝ, ∃ t ≥ M, 0 < x t) ∧
      (∀ M : ℝ, ∃ t ≥ M, x t < 0) ∧
      ∀ z₁ z₂ : ℝ, x z₁ = 0 → x z₂ = 0 → z₁ < z₂ → 1 < z₂ - z₁ := by
  rw [isSlowlyOscillating_def]

/-- A periodic solution `xStar` is asymptotically stable (in the uniform norm on `C([-1, 0], ℝ)`)
if it is both Lyapunov stable and locally attractive for all forward solutions `IsForwardDDESol`
with initial histories `φ` close to `xStar` on `[-1, 0]`. -/
def IsAsymptoticallyStablePeriodicSol (a f : ℝ → ℝ) (xStar : ℝ → ℝ) : Prop :=
  (∀ ε > 0, ∃ η > 0, ∀ φ x : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) →
    (∀ s ∈ Icc (-1 : ℝ) 0, |φ s - xStar s| < η) →
    IsForwardDDESol a f φ x → ∀ t ≥ 0, |x t - xStar t| < ε) ∧
  (∃ η₀ > 0, ∀ φ x : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) →
    (∀ s ∈ Icc (-1 : ℝ) 0, |φ s - xStar s| < η₀) →
    IsForwardDDESol a f φ x → Tendsto (fun t ↦ x t - xStar t) atTop (𝓝 0))

/-- Definitional unfolding of `IsAsymptoticallyStablePeriodicSol`. -/
theorem isAsymptoticallyStablePeriodicSol_def (a f : ℝ → ℝ) (xStar : ℝ → ℝ) :
    IsAsymptoticallyStablePeriodicSol a f xStar =
      ((∀ ε > 0, ∃ η > 0, ∀ φ x : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) →
        (∀ s ∈ Icc (-1 : ℝ) 0, |φ s - xStar s| < η) →
        IsForwardDDESol a f φ x → ∀ t ≥ 0, |x t - xStar t| < ε) ∧
      (∃ η₀ > 0, ∀ φ x : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) →
        (∀ s ∈ Icc (-1 : ℝ) 0, |φ s - xStar s| < η₀) →
        IsForwardDDESol a f φ x → Tendsto (fun t ↦ x t - xStar t) atTop (𝓝 0))) := by
  unfold IsAsymptoticallyStablePeriodicSol; rfl

/-- Equivalence characterization of `IsAsymptoticallyStablePeriodicSol`. -/
theorem isAsymptoticallyStablePeriodicSol_iff (a f : ℝ → ℝ) (xStar : ℝ → ℝ) :
    IsAsymptoticallyStablePeriodicSol a f xStar ↔
      (∀ ε > 0, ∃ η > 0, ∀ φ x : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) →
        (∀ s ∈ Icc (-1 : ℝ) 0, |φ s - xStar s| < η) →
        IsForwardDDESol a f φ x → ∀ t ≥ 0, |x t - xStar t| < ε) ∧
      (∃ η₀ > 0, ∀ φ x : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) →
        (∀ s ∈ Icc (-1 : ℝ) 0, |φ s - xStar s| < η₀) →
        IsForwardDDESol a f φ x → Tendsto (fun t ↦ x t - xStar t) atTop (𝓝 0)) := by
  rw [isAsymptoticallyStablePeriodicSol_def]

/-- Under `f 0 = 0`, the identically zero function is a forward DDE solution. -/
theorem isForwardDDESol_zero {a f : ℝ → ℝ} (hf0 : f 0 = 0) :
    IsForwardDDESol a f 0 0 := by
  refine (isForwardDDESol_iff _ _ _ _).mpr
    ⟨fun _ _ ↦ rfl, continuousOn_const, ∅, countable_empty, ?_⟩
  intro t _
  simp [hf0]

/-- Under `f 0 = 0`, the identically zero function is a `C¹` forward DDE solution. -/
theorem isC1ForwardDDESol_zero {a f : ℝ → ℝ} (hf0 : f 0 = 0) :
    IsC1ForwardDDESol a f 0 0 := by
  refine (isC1ForwardDDESol_iff _ _ _ _).mpr
    ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_, contDiffOn_const⟩
  simp [hf0]

/-- Under `f 0 = 0`, the identically zero function is a `T`-periodic DDE solution for `T > 0`. -/
theorem isPeriodicDDESol_zero {a f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf0 : f 0 = 0) :
    IsPeriodicDDESol a f T 0 := by
  refine (isPeriodicDDESol_iff _ _ _ _).mpr
    ⟨hT, fun _ ↦ rfl, continuous_const, ∅, countable_empty, fun t _ ↦ ?_⟩
  simp [hf0]

/-- Under `f 0 = 0`, the identically zero function is a `C¹` `T`-periodic DDE solution for
`T > 0`. -/
theorem isC1PeriodicDDESol_zero {a f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf0 : f 0 = 0) :
    IsC1PeriodicDDESol a f T 0 := by
  refine (isC1PeriodicDDESol_iff _ _ _ _).mpr
    ⟨hT, fun _ ↦ rfl, contDiff_const, fun t ↦ ?_⟩
  simp [hf0]

/-- Negation symmetry for `IsForwardDDESol` when `f` is odd. -/
theorem IsForwardDDESol.neg {a f φ x : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y)
    (hx : IsForwardDDESol a f φ x) : IsForwardDDESol a f (-φ) (-x) := by
  rw [isForwardDDESol_iff] at hx ⊢
  obtain ⟨hφ, hc, S, hS, hd⟩ := hx
  refine ⟨fun s hs ↦ by simp [hφ s hs], hc.neg, S, hS, fun t ht ↦ ?_⟩
  simpa [hf (x (t - 1)), mul_neg] using (hd t ht).neg

/-- Negation symmetry for `IsC1ForwardDDESol` when `f` is odd. -/
theorem IsC1ForwardDDESol.neg {a f φ x : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y)
    (hx : IsC1ForwardDDESol a f φ x) : IsC1ForwardDDESol a f (-φ) (-x) := by
  rw [isC1ForwardDDESol_iff] at hx ⊢
  obtain ⟨hφ, hc, hd, hcd⟩ := hx
  refine ⟨fun s hs ↦ by simp [hφ s hs], hc.neg, fun t ht ↦ ?_, ContDiffOn.neg hcd⟩
  simpa [hf (x (t - 1)), mul_neg] using (hd t ht).neg

/-- Negation symmetry for `IsPeriodicDDESol` when `f` is odd. -/
theorem IsPeriodicDDESol.neg {a f : ℝ → ℝ} {T : ℝ} {x : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y)
    (hx : IsPeriodicDDESol a f T x) : IsPeriodicDDESol a f T (-x) := by
  rw [isPeriodicDDESol_iff] at hx ⊢
  obtain ⟨hT, hper, hc, S, hS, hd⟩ := hx
  refine ⟨hT, fun t ↦ by simp [hper t], hc.neg, S, hS, fun t ht ↦ ?_⟩
  simpa [hf (x (t - 1)), mul_neg] using (hd t ht).neg

/-- Negation symmetry for `IsC1PeriodicDDESol` when `f` is odd. -/
theorem IsC1PeriodicDDESol.neg {a f : ℝ → ℝ} {T : ℝ} {x : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y)
    (hx : IsC1PeriodicDDESol a f T x) : IsC1PeriodicDDESol a f T (-x) := by
  rw [isC1PeriodicDDESol_iff] at hx ⊢
  obtain ⟨hT, hper, hcd, hd⟩ := hx
  refine ⟨hT, fun t ↦ by simp [hper t], ContDiff.neg hcd, fun t ↦ ?_⟩
  simpa [hf (x (t - 1)), mul_neg] using (hd t).neg

/-- Negation preserves `IsSlowlyOscillating`. -/
theorem IsSlowlyOscillating.neg {x : ℝ → ℝ} (hx : IsSlowlyOscillating x) :
    IsSlowlyOscillating (-x) := by
  rw [isSlowlyOscillating_iff] at hx ⊢
  obtain ⟨hosc, hpos, hneg, hsep⟩ := hx
  refine ⟨hosc.neg, ?_, ?_, ?_⟩
  · intro M; obtain ⟨t, htM, hxt⟩ := hneg M; exact ⟨t, htM, by simp [hxt]⟩
  · intro M; obtain ⟨t, htM, hxt⟩ := hpos M; exact ⟨t, htM, by simp [hxt]⟩
  · intro z₁ z₂ hz₁ hz₂ hlt
    exact hsep z₁ z₂ (by simpa using hz₁) (by simpa using hz₂) hlt

/-- Negation preserves `IsAsymptoticallyStablePeriodicSol` when `f` is odd. -/
theorem IsAsymptoticallyStablePeriodicSol.neg {a f : ℝ → ℝ} {xStar : ℝ → ℝ}
    (hf : ∀ y, f (-y) = -f y) (hx : IsAsymptoticallyStablePeriodicSol a f xStar) :
    IsAsymptoticallyStablePeriodicSol a f (-xStar) := by
  rw [isAsymptoticallyStablePeriodicSol_iff] at hx ⊢
  obtain ⟨hstab, hattr⟩ := hx
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨η, hη, hbound⟩ := hstab ε hε
    refine ⟨η, hη, fun φ x hφc hφb hsol t ht ↦ ?_⟩
    have hsol' : IsForwardDDESol a f (-φ) (-x) := hsol.neg hf
    have hφb' : ∀ s ∈ Icc (-1 : ℝ) 0, |-φ s - xStar s| < η := fun s hs ↦ by
      rw [show -φ s - xStar s = -(φ s - (-xStar) s) from by simp; ring, abs_neg]
      exact hφb s hs
    have hres := hbound (-φ) (-x) hφc.neg hφb' hsol' t ht
    rw [show x t - (-xStar) t = -(-x t - xStar t) from by simp; ring, abs_neg]
    exact hres
  · obtain ⟨η₀, hη₀, hlim⟩ := hattr
    refine ⟨η₀, hη₀, fun φ x hφc hφb hsol ↦ ?_⟩
    have hsol' : IsForwardDDESol a f (-φ) (-x) := hsol.neg hf
    have hφb' : ∀ s ∈ Icc (-1 : ℝ) 0, |-φ s - xStar s| < η₀ := fun s hs ↦ by
      rw [show -φ s - xStar s = -(φ s - (-xStar) s) from by simp; ring, abs_neg]
      exact hφb s hs
    have hlim' := hlim (-φ) (-x) hφc.neg hφb' hsol'
    have hlim_neg := hlim'.neg
    rw [neg_zero] at hlim_neg
    exact hlim_neg.congr fun t ↦ by simp; ring

end SolutionPredicates

/-! ### 2. Integral Formulation, Uniqueness, and Step-Method Existence -/

section StepMethod

private lemma intervalIntegrable_mul_comp {a f x : ℝ → ℝ} {Ca Cf u v : ℝ}
    (ha_meas : Measurable a) (hf_meas : Measurable f)
    (ha_bdd : ∀ t, |a t| ≤ Ca) (hf_bdd : ∀ y, |f y| ≤ Cf)
    (huv : u ≤ v) (hx : ContinuousOn x (Icc (u - 1) (v - 1))) :
    IntervalIntegrable (fun s ↦ a s * f (x (s - 1))) volume u v := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr ?_
  have hcomp_cont : ContinuousOn (fun s ↦ x (s - 1)) (Icc u v) :=
    hx.comp (continuous_sub_right 1).continuousOn fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmeas_x : AEMeasurable (fun s ↦ x (s - 1)) (volume.restrict (Icc u v)) :=
    hcomp_cont.aemeasurable measurableSet_Icc
  have hmeas_fx : AEMeasurable (fun s ↦ f (x (s - 1))) (volume.restrict (Icc u v)) :=
    hf_meas.comp_aemeasurable hmeas_x
  have haes : AEStronglyMeasurable (fun s ↦ a s * f (x (s - 1))) (volume.restrict (Icc u v)) :=
    (ha_meas.aemeasurable.mul hmeas_fx).aestronglyMeasurable
  refine IntegrableOn.of_bound ?_ haes (max Ca 0 * max Cf 0) ?_
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  · refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((ha_bdd s).trans (le_max_left Ca 0))
      ((hf_bdd _).trans (le_max_left Cf 0)) (abs_nonneg _) (le_max_right Ca 0)

/-- Any `IsForwardDDESol` satisfies the Volterra integral equation on `[0, ∞)` when `a` and `f`
are measurable and bounded. -/
theorem IsForwardDDESol.eq_integral {a f φ x : ℝ → ℝ} {Ca Cf : ℝ}
    (ha_meas : Measurable a) (hf_meas : Measurable f)
    (ha_bdd : ∀ t, |a t| ≤ Ca) (hf_bdd : ∀ y, |f y| ≤ Cf)
    (hx : IsForwardDDESol a f φ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = φ 0 + ∫ s in (0 : ℝ)..t, a s * f (x (s - 1)) := by
  rw [isForwardDDESol_iff] at hx
  obtain ⟨hφ, hcont, S, hS, hd⟩ := hx
  have hac : ODE.IsLocallyACOnIci x 0 := by
    refine ODE.isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable
      (hcont.mono (Ici_subset_Ici.mpr (by norm_num))) hS hd ?_
    intro u v hu huv
    exact intervalIntegrable_mul_comp ha_meas hf_meas ha_bdd hf_bdd huv
      (hcont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1, hu]))
  have hftc : ∫ s in (0 : ℝ)..t, deriv x s = x t - x 0 := hac.integral_deriv_eq_sub le_rfl ht
  have hint : ∫ s in (0 : ℝ)..t, deriv x s = ∫ s in (0 : ℝ)..t, a s * f (x (s - 1)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hS0 : volume S = 0 := hS.measure_zero volume
    have hpt0 : volume ({0} : Set ℝ) = 0 := measure_singleton 0
    have hSae : ∀ᵐ s ∂volume, s ∉ S ∧ s ≠ 0 := by
      rw [ae_iff]
      have hsub : {s : ℝ | ¬(s ∉ S ∧ s ≠ 0)} ⊆ S ∪ {0} := fun s hs ↦ by
        simp only [mem_ofPred_eq, not_and, not_not] at hs
        by_cases hsS : s ∈ S
        · exact Or.inl hsS
        · exact Or.inr (hs hsS)
      exact measure_mono_null hsub (measure_union_null hS0 hpt0)
    filter_upwards [hSae] with s ⟨hsS, hs0⟩ hsu
    rw [uIoc_of_le ht] at hsu
    have hs_pos : 0 < s := lt_of_le_of_ne hsu.1.le (Ne.symm hs0)
    exact (hd s ⟨hs_pos, hsS⟩).deriv
  have hx0 : x 0 = φ 0 := hφ 0 ⟨by norm_num, le_rfl⟩
  linarith [hftc, hint, hx0]

/-- Uniqueness for the integral equation of `x'(t) = a(t) f(x(t - 1))` by induction on unit
intervals (the step method). -/
theorem eqOn_of_integral {a f x y : ℝ → ℝ}
    (hinit : ∀ s ∈ Icc (-1 : ℝ) 0, x s = y s)
    (hx : ∀ t ≥ 0, x t = x 0 + ∫ s in (0 : ℝ)..t, a s * f (x (s - 1)))
    (hy : ∀ t ≥ 0, y t = y 0 + ∫ s in (0 : ℝ)..t, a s * f (y (s - 1))) :
    ∀ t ≥ -1, x t = y t := by
  have hnat : ∀ n : ℕ, ∀ t ∈ Icc (-1 : ℝ) n, x t = y t := by
    intro n
    induction n with
    | zero => simpa using hinit
    | succ n ih =>
      intro t ht
      rcases le_or_gt t n with hle | hlt
      · exact ih t ⟨ht.1, hle⟩
      · have ht0 : 0 ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        rw [hx t ht0, hy t ht0, hinit 0 ⟨by norm_num, le_rfl⟩]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht0] at hs
        have ht2 : t ≤ (n : ℝ) + 1 := by exact_mod_cast ht.2
        have hs1 : s - 1 ∈ Icc (-1 : ℝ) n := ⟨by linarith [hs.1], by linarith [hs.2, ht2]⟩
        rw [ih (s - 1) hs1]
  intro t ht
  rcases le_or_gt t 0 with ht0 | ht0
  · exact hinit t ⟨ht, ht0⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    exact hnat n t ⟨ht, hn⟩

/-- Uniqueness on a compact horizon `[-1, T]` for functions satisfying the integral equation on
`[0, T]` with matching history on `[-1, 0]`. -/
theorem eqOn_Icc_of_integral {a f x y : ℝ → ℝ} {T : ℝ}
    (hinit : ∀ s ∈ Icc (-1 : ℝ) 0, x s = y s)
    (hx : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, a s * f (x (s - 1)))
    (hy : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, a s * f (y (s - 1))) :
    ∀ t ∈ Icc (-1) T, x t = y t := by
  have hnat : ∀ n : ℕ, ∀ t ∈ Icc (-1 : ℝ) (min T n), x t = y t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      exact hinit t ⟨ht.1, ht.2.trans (min_le_right _ _) |>.trans (by norm_num)⟩
    | succ n ih =>
      intro t ht
      rcases le_or_gt t n with hle | hlt
      · exact ih t ⟨ht.1, le_min (ht.2.trans (min_le_left _ _)) hle⟩
      · have ht0 : 0 ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have htT : t ≤ T := ht.2.trans (min_le_left _ _)
        rw [hx t ⟨ht0, htT⟩, hy t ⟨ht0, htT⟩, hinit 0 ⟨by norm_num, le_rfl⟩]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht0] at hs
        have hsn : s - 1 ≤ n := by
          have : s ≤ ((n + 1 : ℕ) : ℝ) := hs.2.trans (ht.2.trans (min_le_right _ _))
          push_cast at this
          linarith
        have hsT : s - 1 ≤ T := by linarith [hs.2, htT]
        rw [ih (s - 1) ⟨by linarith [hs.1], le_min hsT hsn⟩]
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact hnat n t ⟨ht.1, le_min ht.2 hn⟩

/-- Any two forward solutions `IsForwardDDESol` with the same initial history `φ` agree on
`[-1, ∞)` when `a` and `f` are measurable and bounded. -/
theorem eqOn_of_isForwardDDESol {a f φ x y : ℝ → ℝ} {Ca Cf : ℝ}
    (ha_meas : Measurable a) (hf_meas : Measurable f)
    (ha_bdd : ∀ t, |a t| ≤ Ca) (hf_bdd : ∀ y, |f y| ≤ Cf)
    (hx : IsForwardDDESol a f φ x) (hy : IsForwardDDESol a f φ y) :
    ∀ t ≥ -1, x t = y t := by
  have hx' := (isForwardDDESol_iff _ _ _ _).mp hx
  have hy' := (isForwardDDESol_iff _ _ _ _).mp hy
  refine eqOn_of_integral (a := a) (f := f)
    (fun s hs ↦ by rw [hx'.1 s hs, hy'.1 s hs]) ?_ ?_
  · intro t ht
    rw [hx.eq_integral ha_meas hf_meas ha_bdd hf_bdd ht, hx'.1 0 ⟨by norm_num, le_rfl⟩]
  · intro t ht
    rw [hy.eq_integral ha_meas hf_meas ha_bdd hf_bdd ht, hy'.1 0 ⟨by norm_num, le_rfl⟩]

/-- Auxiliary recursion defining the step-method solution up to time `n : ℕ`. -/
noncomputable def stepSolAux (a f φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => φ t
  | n + 1, t =>
      let prev := stepSolAux a f φ n
      if t ≤ (n : ℝ) then prev t
      else prev (n : ℝ) + ∫ s in (n : ℝ)..t, a s * f (prev (s - 1))

private lemma stepSolAux_add_one_of_le (a f φ : ℝ → ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ (n : ℝ)) :
    stepSolAux a f φ (n + 1) t = stepSolAux a f φ n t := by
  simp [stepSolAux, ht]

private lemma stepSolAux_eq_of_le (a f φ : ℝ → ℝ) {m n : ℕ} (hmn : m ≤ n) {t : ℝ}
    (ht : t ≤ (m : ℝ)) : stepSolAux a f φ n t = stepSolAux a f φ m t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hle : t ≤ ((m + k : ℕ) : ℝ) := ht.trans (by exact_mod_cast Nat.le_add_right m k)
    rw [← Nat.add_assoc, stepSolAux_add_one_of_le a f φ (m + k) hle, ih (Nat.le_add_right m k)]

/-- The step-method forward solution `stepSol a f φ` defined by consecutive integration over unit
intervals `[n, n + 1]`. -/
noncomputable def stepSol (a f φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  stepSolAux a f φ (Nat.ceil (max t 0)) t

/-- Definitional unfolding of `stepSol`. -/
theorem stepSol_def (a f φ : ℝ → ℝ) :
    stepSol a f φ = fun t ↦ stepSolAux a f φ (Nat.ceil (max t 0)) t := by
  unfold stepSol; rfl

/-- Pointwise evaluation of `stepSol`. -/
theorem stepSol_apply (a f φ : ℝ → ℝ) (t : ℝ) :
    stepSol a f φ t = stepSolAux a f φ (Nat.ceil (max t 0)) t := by
  unfold stepSol; rfl

private lemma stepSol_eq_stepSolAux_of_le (a f φ : ℝ → ℝ) {n : ℕ} {t : ℝ} (ht : t ≤ (n : ℝ)) :
    stepSol a f φ t = stepSolAux a f φ n t := by
  rw [stepSol_apply]
  have hceil : Nat.ceil (max t 0) ≤ n := Nat.ceil_le.mpr (max_le ht (Nat.cast_nonneg n))
  exact (stepSolAux_eq_of_le a f φ hceil (le_trans (le_max_left t 0) (Nat.le_ceil _))).symm

/-- On `(-∞, 0]`, `stepSol a f φ` agrees with `φ`. -/
theorem stepSol_of_le_zero (a f φ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    stepSol a f φ t = φ t := by
  have h0 := stepSol_eq_stepSolAux_of_le a f φ (n := 0) (by simpa using ht)
  simpa [stepSolAux] using h0

/-- For `t ∈ [n, n + 1]`, `stepSol` equals `stepSol n + ∫ s in n..t, a s * f (stepSol (s - 1))`.
-/
theorem stepSol_eq_step_integral (a f φ : ℝ → ℝ) {n : ℕ} {t : ℝ}
    (h1 : (n : ℝ) ≤ t) (h2 : t ≤ ((n + 1 : ℕ) : ℝ)) :
    stepSol a f φ t =
      stepSol a f φ n + ∫ s in (n : ℝ)..t, a s * f (stepSol a f φ (s - 1)) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp
  · rw [stepSol_eq_stepSolAux_of_le a f φ h2, stepSol_eq_stepSolAux_of_le a f φ (n := n) le_rfl]
    simp only [stepSolAux]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h1] at hs
    have hs1 : s - 1 ≤ (n : ℝ) := by
      have hs2 : s ≤ ((n + 1 : ℕ) : ℝ) := hs.2.trans h2
      push_cast at hs2
      linarith
    rw [stepSol_eq_stepSolAux_of_le a f φ hs1]

private lemma stepSol_cont_and_integral_aux {a f φ : ℝ → ℝ} {Ca Cf : ℝ}
    (ha_meas : Measurable a) (hf_meas : Measurable f)
    (ha_bdd : ∀ t, |a t| ≤ Ca) (hf_bdd : ∀ y, |f y| ≤ Cf)
    (hφ : ContinuousOn φ (Icc (-1) 0)) (n : ℕ) :
    ContinuousOn (stepSol a f φ) (Icc (-1) n) ∧
      ∀ t ∈ Icc (0 : ℝ) n,
        stepSol a f φ t = φ 0 + ∫ s in (0 : ℝ)..t, a s * f (stepSol a f φ (s - 1)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero]
      exact hφ.congr fun t ht ↦ stepSol_of_le_zero a f φ ht.2
    · intro t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0
      simp [stepSol_of_le_zero a f φ le_rfl]
  | succ n ih =>
    have hstep_int : IntervalIntegrable (fun s ↦ a s * f (stepSol a f φ (s - 1))) volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine intervalIntegrable_mul_comp ha_meas hf_meas ha_bdd hf_bdd (by push_cast; linarith) ?_
      exact ih.1.mono fun s hs ↦ ⟨by linarith [hs.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)],
        by push_cast at hs; linarith [hs.2]⟩
    have hcont_step : ContinuousOn (stepSol a f φ) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      have hc : ContinuousOn (fun t ↦ stepSol a f φ n +
          ∫ s in (n : ℝ)..t, a s * f (stepSol a f φ (s - 1))) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        refine continuousOn_const.add ?_
        have hprim := intervalIntegral.continuousOn_primitive_interval' hstep_int
          (left_mem_uIcc (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)))
        simpa [uIcc_of_le (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
          using hprim
      exact hc.congr fun t ht ↦ stepSol_eq_step_integral a f φ ht.1 ht.2
    have hcont_big : ContinuousOn (stepSol a f φ) (Icc (-1) ((n + 1 : ℕ) : ℝ)) := by
      rw [← Icc_union_Icc_eq_Icc (a := (-1 : ℝ)) (b := (n : ℝ)) (c := ((n + 1 : ℕ) : ℝ))
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by push_cast; linarith)]
      exact ih.1.union_of_isClosed hcont_step isClosed_Icc isClosed_Icc
    refine ⟨hcont_big, fun t ht ↦ ?_⟩
    rcases le_or_gt t (n : ℝ) with hle | hlt
    · exact ih.2 t ⟨ht.1, hle⟩
    · rw [stepSol_eq_step_integral a f φ hlt.le ht.2,
        ih.2 n ⟨Nat.cast_nonneg n, le_rfl⟩, add_assoc]
      congr 1
      have h0n_int : IntervalIntegrable (fun s ↦ a s * f (stepSol a f φ (s - 1))) volume
          (0 : ℝ) (n : ℝ) :=
        intervalIntegrable_mul_comp ha_meas hf_meas ha_bdd hf_bdd (Nat.cast_nonneg n)
          (ih.1.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hnt_int : IntervalIntegrable (fun s ↦ a s * f (stepSol a f φ (s - 1))) volume
          (n : ℝ) t :=
        hstep_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by
            rw [uIcc_of_le (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
            exact ⟨hlt.le, ht.2⟩))
      exact intervalIntegral.integral_add_adjacent_intervals h0n_int hnt_int

/-- `stepSol a f φ` is continuous on `[-1, ∞)` when `a, f` are measurable and bounded and `φ` is
continuous on `[-1, 0]`. -/
theorem continuousOn_stepSol {a f φ : ℝ → ℝ} {Ca Cf : ℝ}
    (ha_meas : Measurable a) (hf_meas : Measurable f)
    (ha_bdd : ∀ t, |a t| ≤ Ca) (hf_bdd : ∀ y, |f y| ≤ Cf)
    (hφ : ContinuousOn φ (Icc (-1) 0)) : ContinuousOn (stepSol a f φ) (Ici (-1)) := by
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (max t 0)
  have ht_lt : t < (n : ℝ) := lt_of_le_of_lt (le_max_left t 0) hn
  have hc := (stepSol_cont_and_integral_aux ha_meas hf_meas ha_bdd hf_bdd hφ n).1
  have hmem : Icc (-1 : ℝ) n ∈ 𝓝[Ici (-1)] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (n : ℝ), isOpen_Iio, ht_lt, fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1.le⟩⟩
  exact (hc t ⟨ht, ht_lt.le⟩).mono_left (nhdsWithin_le_iff.mpr hmem)

/-- `stepSol a f φ` satisfies the Volterra integral equation for all `t ≥ 0`. -/
theorem stepSol_eq_integral {a f φ : ℝ → ℝ} {Ca Cf : ℝ}
    (ha_meas : Measurable a) (hf_meas : Measurable f)
    (ha_bdd : ∀ t, |a t| ≤ Ca) (hf_bdd : ∀ y, |f y| ≤ Cf)
    (hφ : ContinuousOn φ (Icc (-1) 0)) {t : ℝ} (ht : 0 ≤ t) :
    stepSol a f φ t = φ 0 + ∫ s in (0 : ℝ)..t, a s * f (stepSol a f φ (s - 1)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (stepSol_cont_and_integral_aux ha_meas hf_meas ha_bdd hf_bdd hφ n).2 t ⟨ht, hn⟩

/-- When `a` and `f` are continuous on `ℝ` and `φ` is continuous on `[-1, 0]`, `stepSol a f φ`
is the unique `C¹` forward solution `IsC1ForwardDDESol a f φ`. -/
theorem isC1ForwardDDESol_stepSol {a f φ : ℝ → ℝ} {Ca Cf : ℝ}
    (ha_cont : Continuous a) (hf_cont : Continuous f)
    (ha_bdd : ∀ t, |a t| ≤ Ca) (hf_bdd : ∀ y, |f y| ≤ Cf)
    (hφ : ContinuousOn φ (Icc (-1) 0)) : IsC1ForwardDDESol a f φ (stepSol a f φ) := by
  have ha_meas := ha_cont.measurable
  have hf_meas := hf_cont.measurable
  have hcont := continuousOn_stepSol ha_meas hf_meas ha_bdd hf_bdd hφ
  have hrhs_cont : ContinuousOn (fun s ↦ a s * f (stepSol a f φ (s - 1))) (Ioi 0) := by
    refine ha_cont.continuousOn.mul (hf_cont.comp_continuousOn ?_)
    exact hcont.comp (continuous_sub_right 1).continuousOn fun s hs ↦
      mem_Ici.mpr (by linarith [mem_Ioi.mp hs])
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (stepSol a f φ) (a t * f (stepSol a f φ (t - 1))) t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    let g := fun s ↦ a s * f (stepSol a f φ (s - 1))
    have hmem : Ioo (0 : ℝ) n ∈ 𝓝 t := Ioo_mem_nhds ht hn
    have hg_cont_at : ContinuousAt g t :=
      hrhs_cont.continuousAt (Ioi_mem_nhds ht)
    have hint_g : IntervalIntegrable g volume 0 t :=
      intervalIntegrable_mul_comp ha_meas hf_meas ha_bdd hf_bdd ht.le
        (hcont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1]))
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) :=
      hrhs_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht
    have hderiv_int : HasDerivAt (fun u ↦ φ 0 + ∫ s in (0 : ℝ)..u, g s) (g t) t :=
      (intervalIntegral.integral_hasDerivAt_right hint_g hsm hg_cont_at).const_add (φ 0)
    refine hderiv_int.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with u hu
    exact stepSol_eq_integral ha_meas hf_meas ha_bdd hf_bdd hφ hu.1.le
  refine (isC1ForwardDDESol_iff _ _ _ _).mpr
    ⟨fun s hs ↦ stepSol_of_le_zero a f φ hs.2, hcont, hd, ?_⟩
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  refine hrhs_cont.congr fun t ht ↦ ?_
  exact (hd t ht).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt ht)

private lemma hasFiniteZeros_and_deriv_stepSol_a₀ {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    (hφ_pos : ∀ s ∈ Icc (-1 : ℝ) 0, 0 < φ s) :
    ∀ n : ℕ, (Icc (-1 : ℝ) n ∩ stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ ⁻¹' {0}).Finite ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ t ∈ Ioo (0 : ℝ) n \ S,
        HasDerivAt (stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ)
          (a₀ a₁ a₂ p₁ p₂ t * f₀ (stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ (t - 1))) t := by
  let a := a₀ a₁ a₂ p₁ p₂
  let x := stepSol a f₀ φ
  let T := p₁ + p₂
  have hT : 0 < T := by dsimp [T]; linarith
  have hcont : ContinuousOn x (Ici (-1)) :=
    continuousOn_stepSol (measurable_a₀ a₁ a₂ p₁ p₂) measurable_f₀ (abs_a₀_le a₁ a₂ p₁ p₂)
      abs_f₀_le_one hφ
  have hint : ∀ t ≥ 0, x t = φ 0 + ∫ s in (0 : ℝ)..t, a s * f₀ (x (s - 1)) := fun t ht ↦
    stepSol_eq_integral (measurable_a₀ a₁ a₂ p₁ p₂) measurable_f₀ (abs_a₀_le a₁ a₂ p₁ p₂)
      abs_f₀_le_one hφ ht
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ∅, finite_empty, fun t ht ↦ ?_⟩
    · have hemp : Icc (-1 : ℝ) (0 : ℕ) ∩ x ⁻¹' {0} = ∅ := by
        ext t
        simp only [Nat.cast_zero, mem_inter_iff, mem_Icc, mem_preimage, mem_singleton_iff,
          mem_empty_iff_false, iff_false, not_and]
        intro htI
        dsimp [x]
        rw [stepSol_of_le_zero a f₀ φ htI.2]
        exact (hφ_pos t htI).ne'
      rw [hemp]
      exact finite_empty
    · have h0 : (0 : ℝ) < t ∧ t < (0 : ℝ) := by simpa using ht.1
      linarith [h0.1, h0.2]
  | succ n ih =>
    obtain ⟨hZ_prev, S_prev, hS_prev, hd_prev⟩ := ih
    let Z_lag : Set ℝ := (· + 1) '' (Icc (-1 : ℝ) n ∩ x ⁻¹' {0})
    have hZ_lag : Z_lag.Finite := hZ_prev.image (· + 1)
    let K1 : Set ℤ := Icc ⌊(n : ℝ) / T⌋ ⌈((n + 1 : ℕ) : ℝ) / T⌉
    let A1 : Set ℝ := (fun k : ℤ ↦ (k : ℝ) * T) '' K1
    have hA1 : A1.Finite := (Set.finite_Icc _ _).image _
    let K2 : Set ℤ := Icc ⌊((n : ℝ) - p₁) / T⌋ ⌈(((n + 1 : ℕ) : ℝ) - p₁) / T⌉
    let A2 : Set ℝ := (fun k : ℤ ↦ (k : ℝ) * T + p₁) '' K2
    have hA2 : A2.Finite := (Set.finite_Icc _ _).image _
    let E_set : Set ℝ := insert (n : ℝ) (insert ((n + 1 : ℕ) : ℝ) (Z_lag ∪ A1 ∪ A2))
    have hE_fin : E_set.Finite :=
      ((hZ_lag.union hA1).union hA2).insert _ |>.insert _
    let F : Finset ℝ := hE_fin.toFinset
    have hn_mem : (n : ℝ) ∈ F := hE_fin.mem_toFinset.mpr (mem_insert _ _)
    have hn1_mem : ((n + 1 : ℕ) : ℝ) ∈ F :=
      hE_fin.mem_toFinset.mpr (mem_insert_of_mem _ (mem_insert _ _))
    have h_interval_const : ∀ u v : ℝ, (n : ℝ) ≤ u → u < v → v ≤ ((n + 1 : ℕ) : ℝ) →
        (Ioo u v ∩ E_set = ∅) →
        ∃ c : ℝ, c ≠ 0 ∧ (∀ s ∈ Ioo u v, a s * f₀ (x (s - 1)) = c) ∧
          (∀ w ∈ Ioo u v, HasDerivAt x (a w * f₀ (x (w - 1))) w) ∧
          (Ioo u v ∩ x ⁻¹' {0}).Subsingleton := by
      intro u v hu huv hv hdisj
      have h_no_A1 : ∀ s ∈ Ioo u v, ∀ k : ℤ, s ≠ (k : ℝ) * T := by
        intro s hs k hsk
        have hk_mem : k ∈ K1 := by
          have hs_lo : (n : ℝ) < (k : ℝ) * T := by linarith [hu, hs.1]
          have hs_hi : (k : ℝ) * T < ((n + 1 : ℕ) : ℝ) := by linarith [hv, hs.2]
          exact ⟨Int.floor_le_iff.mpr (by rw [div_lt_iff₀ hT]; linarith),
            Int.le_ceil_iff.mpr (by rw [lt_div_iff₀ hT]; linarith)⟩
        have hsE : s ∈ E_set :=
          mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inl (Or.inr ⟨k, hk_mem, hsk.symm⟩)))
        exact (eq_empty_iff_forall_notMem.mp hdisj s) ⟨hs, hsE⟩
      have h_no_A2 : ∀ s ∈ Ioo u v, ∀ k : ℤ, s ≠ (k : ℝ) * T + p₁ := by
        intro s hs k hsk
        have hk_mem : k ∈ K2 := by
          have hs_lo : (n : ℝ) < (k : ℝ) * T + p₁ := by linarith [hu, hs.1]
          have hs_hi : (k : ℝ) * T + p₁ < ((n + 1 : ℕ) : ℝ) := by linarith [hv, hs.2]
          exact ⟨Int.floor_le_iff.mpr (by rw [div_lt_iff₀ hT]; linarith),
            Int.le_ceil_iff.mpr (by rw [lt_div_iff₀ hT]; linarith)⟩
        have hsE : s ∈ E_set :=
          mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inr ⟨k, hk_mem, hsk.symm⟩))
        exact (eq_empty_iff_forall_notMem.mp hdisj s) ⟨hs, hsE⟩
      have h_no_zero : ∀ s ∈ Ioo u v, x (s - 1) ≠ 0 := by
        intro s hs hx0
        have hs_sub : s - 1 ∈ Icc (-1 : ℝ) n := by
          have h1 : (n : ℝ) < s := hu.trans_lt hs.1
          have h2 : s < ((n + 1 : ℕ) : ℝ) := hs.2.trans_le hv
          push_cast at h2
          exact ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith⟩
        have hsE : s ∈ E_set := mem_insert_of_mem _ (mem_insert_of_mem _
          (Or.inl (Or.inl ⟨s - 1, ⟨hs_sub, hx0⟩, by ring⟩)))
        exact (eq_empty_iff_forall_notMem.mp hdisj s) ⟨hs, hsE⟩
      let m := (u + v) / 2
      have hm_mem : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      let k₀ : ℤ := ⌊m / T⌋
      have hfloor_const : ∀ s ∈ Ioo u v, ⌊s / T⌋ = k₀ := by
        intro s hs
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ⌊s / T⌋ + 1 ≤ k₀ := hlt
          have h1 : s / T < (⌊s / T⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          have h2 : ((⌊s / T⌋ + 1 : ℤ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hle
          have h3 : (k₀ : ℝ) ≤ m / T := Int.floor_le _
          push_cast at h2
          have hsm : s < (k₀ : ℝ) * T ∧ (k₀ : ℝ) * T ≤ m :=
            ⟨(div_lt_iff₀ hT).mp (by linarith), (le_div_iff₀ hT).mp h3⟩
          exact h_no_A1 ((k₀ : ℝ) * T) ⟨hs.1.trans hsm.1, hsm.2.trans_lt hm_mem.2⟩ k₀ rfl
        · have hle : k₀ + 1 ≤ ⌊s / T⌋ := hgt
          have h1 : m / T < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
          have h2 : ((k₀ + 1 : ℤ) : ℝ) ≤ (⌊s / T⌋ : ℝ) := by exact_mod_cast hle
          have h3 : (⌊s / T⌋ : ℝ) ≤ s / T := Int.floor_le _
          push_cast at h2
          have hms : m < (k₀ + 1 : ℝ) * T ∧ (k₀ + 1 : ℝ) * T ≤ s :=
            ⟨(div_lt_iff₀ hT).mp h1, (le_div_iff₀ hT).mp (by linarith)⟩
          have hk1 : m < ((k₀ + 1 : ℤ) : ℝ) * T := by push_cast; exact hms.1
          have hk2 : ((k₀ + 1 : ℤ) : ℝ) * T ≤ s := by push_cast; exact hms.2
          exact h_no_A1 (((k₀ + 1 : ℤ) : ℝ) * T)
            ⟨hm_mem.1.trans hk1, hk2.trans_lt hs.2⟩ (k₀ + 1) rfl
      have h_a_const : ∃ ca : ℝ, (ca = a₁ ∨ ca = a₂) ∧ ∀ s ∈ Ioo u v, a s = ca := by
        have hlt_or_gt : ∀ s ∈ Ioo u v, s - T * (k₀ : ℝ) ≠ p₁ := fun s hs heq ↦
          h_no_A2 s hs k₀ (by linarith)
        have hcont_rem : ContinuousOn (fun s ↦ s - T * (k₀ : ℝ)) (Ioo u v) :=
          (continuous_id.sub continuous_const).continuousOn
        rcases lt_or_gt_of_ne (hlt_or_gt m hm_mem) with hm_lt | hm_gt
        · refine ⟨a₁, Or.inl rfl, fun s hs ↦ ?_⟩
          have hs_lt : s - T * (k₀ : ℝ) < p₁ := by
            by_contra hs_ge
            have hge : p₁ ≤ s - T * (k₀ : ℝ) := not_lt.mp hs_ge
            obtain ⟨z, hz, hz_eq⟩ := isPreconnected_Ioo.intermediate_value
              hm_mem hs hcont_rem ⟨hm_lt.le, hge⟩
            exact hlt_or_gt z hz hz_eq
          have hfls := hfloor_const s hs
          dsimp [a]; rw [a₀_apply, show p₁ + p₂ = T from rfl, hfls]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hs_lt h
        · refine ⟨a₂, Or.inr rfl, fun s hs ↦ ?_⟩
          have hs_gt : p₁ < s - T * (k₀ : ℝ) := by
            by_contra hs_le
            have hle : s - T * (k₀ : ℝ) ≤ p₁ := not_lt.mp hs_le
            obtain ⟨z, hz, hz_eq⟩ := isPreconnected_Ioo.intermediate_value
              hs hm_mem hcont_rem ⟨hle, hm_gt.le⟩
            exact hlt_or_gt z hz hz_eq
          have hfls := hfloor_const s hs
          dsimp [a]; rw [a₀_apply, show p₁ + p₂ = T from rfl, hfls]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hs_gt.not_gt
      have h_f_const : ∃ cf : ℝ, (cf = -1 ∨ cf = 1) ∧ ∀ s ∈ Ioo u v, f₀ (x (s - 1)) = cf := by
        have hcont_lag : ContinuousOn (fun s ↦ x (s - 1)) (Ioo u v) := by
          refine hcont.comp (continuous_sub_right 1).continuousOn fun s hs ↦ ?_
          have h1 : (n : ℝ) < s := hu.trans_lt hs.1
          exact mem_Ici.mpr (by linarith [h1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        rcases lt_or_gt_of_ne (h_no_zero m hm_mem) with hm_neg | hm_pos
        · refine ⟨1, Or.inr rfl, fun s hs ↦ ?_⟩
          have hs_neg : x (s - 1) < 0 := by
            by_contra hs_ge
            have hge := not_lt.mp hs_ge
            obtain ⟨z, hz, hz_eq⟩ := isPreconnected_Ioo.intermediate_value
              hm_mem hs hcont_lag ⟨hm_neg.le, hge⟩
            exact h_no_zero z hz hz_eq
          exact f₀_of_neg hs_neg
        · refine ⟨-1, Or.inl rfl, fun s hs ↦ ?_⟩
          have hs_pos : 0 < x (s - 1) := by
            by_contra hs_le
            have hle := not_lt.mp hs_le
            obtain ⟨z, hz, hz_eq⟩ := isPreconnected_Ioo.intermediate_value
              hs hm_mem hcont_lag ⟨hle, hm_pos.le⟩
            exact h_no_zero z hz hz_eq
          exact f₀_of_pos hs_pos
      obtain ⟨ca, hca, h_a_eq⟩ := h_a_const
      obtain ⟨cf, hcf, h_f_eq⟩ := h_f_const
      have hc_ne : ca * cf ≠ 0 := by
        rcases hca with rfl | rfl <;> rcases hcf with rfl | rfl <;> linarith
      have hrhs_eq : ∀ s ∈ Ioo u v, a s * f₀ (x (s - 1)) = ca * cf := fun s hs ↦ by
        rw [h_a_eq s hs, h_f_eq s hs]
      have hx_aff : ∀ r ∈ Ioo u v, x r = x m + ca * cf * (r - m) := by
        intro r hr
        have hr0 : 0 ≤ r := (Nat.cast_nonneg n).trans (hu.trans hr.1.le)
        have hm0 : 0 ≤ m := (Nat.cast_nonneg n).trans (hu.trans hm_mem.1.le)
        have hv0 : 0 ≤ v := (Nat.cast_nonneg n).trans (hu.trans huv.le)
        have h0v : IntervalIntegrable (fun s ↦ a s * f₀ (x (s - 1))) volume 0 v :=
          intervalIntegrable_mul_comp (measurable_a₀ a₁ a₂ p₁ p₂) measurable_f₀
            (abs_a₀_le a₁ a₂ p₁ p₂) abs_f₀_le_one hv0
            (hcont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1]))
        have h0m : IntervalIntegrable (fun s ↦ a s * f₀ (x (s - 1))) volume 0 m :=
          h0v.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hv0]; exact ⟨hm0, hm_mem.2.le⟩))
        have hmr : IntervalIntegrable (fun s ↦ a s * f₀ (x (s - 1))) volume m r :=
          h0v.mono_set (uIcc_subset_uIcc
            (by rw [uIcc_of_le hv0]; exact ⟨hm0, hm_mem.2.le⟩)
            (by rw [uIcc_of_le hv0]; exact ⟨hr0, hr.2.le⟩))
        have hadd := intervalIntegral.integral_add_adjacent_intervals h0m hmr
        have hint_mr : ∫ s in m..r, a s * f₀ (x (s - 1)) = (r - m) * (ca * cf) := by
          have hcongr : ∫ s in m..r, a s * f₀ (x (s - 1)) = ∫ _ in m..r, ca * cf := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            have hs_uv : s ∈ Ioo u v :=
              ⟨lt_of_lt_of_le (lt_min hm_mem.1 hr.1) (by simpa [uIcc] using hs.1),
               lt_of_le_of_lt (by simpa [uIcc] using hs.2) (max_lt hm_mem.2 hr.2)⟩
            exact hrhs_eq s hs_uv
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
        rw [hint r hr0, hint m hm0, ← hadd, hint_mr]
        ring
      refine ⟨ca * cf, hc_ne, hrhs_eq, fun w hw ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
      · have haff_w : HasDerivAt (fun r ↦ x m + ca * cf * (r - m)) (ca * cf) w := by
          simpa using (((hasDerivAt_id w).sub_const m).const_mul (ca * cf)).const_add (x m)
        have hd_w : HasDerivAt x (ca * cf) w :=
          haff_w.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hw.1 hw.2)
            fun r hr ↦ hx_aff r hr)
        rwa [hrhs_eq w hw]
      · have h1 := hx_aff r₁ hr₁.1
        have h2 := hx_aff r₂ hr₂.1
        rw [show x r₁ = 0 from hr₁.2] at h1
        rw [show x r₂ = 0 from hr₂.2] at h2
        have hmul : ca * cf * (r₁ - r₂) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | hsub
        · exact absurd h0 hc_ne
        · linarith
    let P : Finset (ℝ × ℝ) :=
      (F ×ˢ F).filter fun p ↦
        (n : ℝ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ ((n + 1 : ℕ) : ℝ) ∧ ∀ z ∈ F, ¬(p.1 < z ∧ z < p.2)
    have hcover : ∀ t ∈ Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ) \ E_set,
        ∃ p ∈ P, t ∈ Ioo p.1 p.2 ∧ Ioo p.1 p.2 ∩ E_set = ∅ := by
      intro t ⟨ht_Ioo, ht_E⟩
      let Flt := F.filter (· < t)
      let Fgt := F.filter (t < ·)
      have hFlt_ne : Flt.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨hn_mem, ht_Ioo.1⟩⟩
      have hFgt_ne : Fgt.Nonempty :=
        ⟨((n + 1 : ℕ) : ℝ), Finset.mem_filter.mpr ⟨hn1_mem, ht_Ioo.2⟩⟩
      let u := Flt.max' hFlt_ne
      let v := Fgt.min' hFgt_ne
      have hu_mem : u ∈ Flt := Flt.max'_mem hFlt_ne
      have hv_mem : v ∈ Fgt := Fgt.min'_mem hFgt_ne
      have huF : u ∈ F := (Finset.mem_filter.mp hu_mem).1
      have hvF : v ∈ F := (Finset.mem_filter.mp hv_mem).1
      have hut : u < t := (Finset.mem_filter.mp hu_mem).2
      have htv : t < v := (Finset.mem_filter.mp hv_mem).2
      have hnu : (n : ℝ) ≤ u := Finset.le_max' Flt _ (Finset.mem_filter.mpr ⟨hn_mem, ht_Ioo.1⟩)
      have hvn1 : v ≤ ((n + 1 : ℕ) : ℝ) :=
        Finset.min'_le Fgt _ (Finset.mem_filter.mpr ⟨hn1_mem, ht_Ioo.2⟩)
      have hno_mid : ∀ z ∈ F, ¬(u < z ∧ z < v) := by
        intro z hzF ⟨huz, hzv⟩
        rcases lt_trichotomy z t with hzt | rfl | htz
        · exact absurd (Finset.le_max' Flt z (Finset.mem_filter.mpr ⟨hzF, hzt⟩)) huz.not_ge
        · exact ht_E (hE_fin.mem_toFinset.mp hzF)
        · exact absurd (Finset.min'_le Fgt z (Finset.mem_filter.mpr ⟨hzF, htz⟩)) hzv.not_ge
      refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huF, hvF⟩, hnu,
        hut.trans htv, hvn1, hno_mid⟩, ⟨hut, htv⟩, ?_⟩
      ext z
      simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro hz hzE
      exact hno_mid z (hE_fin.mem_toFinset.mpr hzE) hz
    have hZ_next : (Icc (-1 : ℝ) ((n + 1 : ℕ) : ℝ) ∩ x ⁻¹' {0}).Finite := by
      have hsub : Icc (-1 : ℝ) ((n + 1 : ℕ) : ℝ) ∩ x ⁻¹' {0} ⊆
          (Icc (-1 : ℝ) n ∩ x ⁻¹' {0}) ∪ E_set ∪
            ⋃ p ∈ (P : Set (ℝ × ℝ)), (Ioo p.1 p.2 ∩ x ⁻¹' {0}) := by
        intro t ⟨htI, hxt⟩
        rcases le_or_gt t (n : ℝ) with hle | hlt
        · exact Or.inl (Or.inl ⟨⟨htI.1, hle⟩, hxt⟩)
        · rcases eq_or_lt_of_le htI.2 with rfl | hlt2
          · exact Or.inl (Or.inr (mem_insert_of_mem _ (mem_insert _ _)))
          · by_cases htE : t ∈ E_set
            · exact Or.inl (Or.inr htE)
            · obtain ⟨p, hpP, htp, _⟩ := hcover t ⟨⟨hlt, hlt2⟩, htE⟩
              exact Or.inr (mem_biUnion (Finset.mem_coe.mpr hpP) ⟨htp, hxt⟩)
      refine Set.Finite.subset ?_ hsub
      refine (hZ_prev.union hE_fin).union (P.finite_toSet.biUnion fun p hpP ↦ ?_)
      have hp_filt := Finset.mem_filter.mp (Finset.mem_coe.mp hpP)
      have hdisj : Ioo p.1 p.2 ∩ E_set = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro hz hzE
        exact hp_filt.2.2.2.2 z (hE_fin.mem_toFinset.mpr hzE) hz
      obtain ⟨_, _, _, _, hsub_z⟩ :=
        h_interval_const p.1 p.2 hp_filt.2.1 hp_filt.2.2.1 hp_filt.2.2.2.1 hdisj
      exact hsub_z.finite
    refine ⟨hZ_next, S_prev ∪ E_set, hS_prev.union hE_fin, fun t ht ↦ ?_⟩
    have ht_notS : t ∉ S_prev := fun h ↦ ht.2 (Or.inl h)
    have ht_notE : t ∉ E_set := fun h ↦ ht.2 (Or.inr h)
    rcases lt_trichotomy t (n : ℝ) with hlt | rfl | hgt
    · exact hd_prev t ⟨⟨ht.1.1, hlt⟩, ht_notS⟩
    · exact absurd (mem_insert _ _) ht_notE
    · obtain ⟨p, hpP, htp, hdisj⟩ := hcover t ⟨⟨hgt, ht.1.2⟩, ht_notE⟩
      have hp_filt := Finset.mem_filter.mp hpP
      obtain ⟨_, _, _, hd, _⟩ :=
        h_interval_const p.1 p.2 hp_filt.2.1 hp_filt.2.2.1 hp_filt.2.2.2.1 hdisj
      exact hd t htp

/-- For `a₀` with `a₁, a₂, p₁, p₂ > 0` and any continuous initial function `φ > 0` on `[-1, 0]`,
`stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ` is the unique forward solution `IsForwardDDESol`. -/
theorem isForwardDDESol_stepSol_a₀ {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    (hφ_pos : ∀ s ∈ Icc (-1 : ℝ) 0, 0 < φ s) :
    IsForwardDDESol (a₀ a₁ a₂ p₁ p₂) f₀ φ (stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ) := by
  have hall := hasFiniteZeros_and_deriv_stepSol_a₀ ha₁ ha₂ hp₁ hp₂ hφ hφ_pos
  choose S_fun hS_fun hd_fun using fun n : ℕ ↦ (hall n).2
  refine (isForwardDDESol_iff _ _ _ _).mpr ⟨fun s hs ↦ stepSol_of_le_zero _ _ _ hs.2,
    continuousOn_stepSol (measurable_a₀ a₁ a₂ p₁ p₂) measurable_f₀ (abs_a₀_le a₁ a₂ p₁ p₂)
      abs_f₀_le_one hφ, ⋃ n : ℕ, S_fun n, countable_iUnion fun n ↦ (hS_fun n).countable, ?_⟩
  intro t ⟨ht0, htS⟩
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact hd_fun n t ⟨⟨ht0, hn⟩, fun hmem ↦ htS (mem_iUnion.mpr ⟨n, hmem⟩)⟩

end StepMethod

/-! ### 3. Periodic Extension and Period-Shift Lemmas -/

section PeriodicExtension

/-- The `T`-periodic extension of a function `g : ℝ → ℝ` from `[0, T)`. -/
noncomputable def periodicExtend (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g (t - T * (⌊t / T⌋ : ℝ))

/-- Definitional unfolding of `periodicExtend`. -/
theorem periodicExtend_def (T : ℝ) (g : ℝ → ℝ) :
    periodicExtend T g = fun t ↦ g (t - T * (⌊t / T⌋ : ℝ)) := by
  unfold periodicExtend; rfl

/-- Pointwise evaluation of `periodicExtend`. -/
theorem periodicExtend_apply (T : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    periodicExtend T g t = g (t - T * (⌊t / T⌋ : ℝ)) := by
  unfold periodicExtend; rfl

/-- `periodicExtend T g` is `T`-periodic whenever `T ≠ 0`. -/
theorem periodic_periodicExtend {T : ℝ} (hT : T ≠ 0) (g : ℝ → ℝ) :
    Function.Periodic (periodicExtend T g) T := fun t ↦ by
  rw [periodicExtend_apply, periodicExtend_apply]
  have hdiv : (t + T) / T = t / T + (1 : ℤ) := by push_cast; field_simp
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring_nf

/-- On `[0, T)` with `0 < T`, `periodicExtend T g` agrees with `g`. -/
theorem periodicExtend_eq_of_mem_Ico {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ico 0 T) (g : ℝ → ℝ) :
    periodicExtend T g t = g t := by
  have hfl : ⌊t / T⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simp [div_nonneg ht.1 hT.le], by simp [(div_lt_one hT).mpr ht.2]⟩
  rw [periodicExtend_apply, hfl]
  simp

/-- On `[0, T]` with `0 < T` and `g T = g 0`, `periodicExtend T g` agrees with `g`. -/
theorem periodicExtend_eq_of_mem_Icc {T t : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : g T = g 0)
    (ht : t ∈ Icc 0 T) : periodicExtend T g t = g t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hper := periodic_periodicExtend hT.ne' g 0
    rw [zero_add] at hper
    rw [hper, periodicExtend_eq_of_mem_Ico hT ⟨le_rfl, hT⟩, hg]
  · exact periodicExtend_eq_of_mem_Ico hT ⟨ht.1, hlt⟩ g

/-- `periodicExtend T g` is continuous on `ℝ` when `0 < T`, `ContinuousOn g (Icc 0 T)`, and
`g T = g 0`. -/
theorem continuous_periodicExtend {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc 0 T)) (hg : g T = g 0) :
    Continuous (periodicExtend T g) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let k : ℤ := ⌊t / T⌋
  have h1 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le _)
  have h2 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  rcases eq_or_lt_of_le h1 with hk_eq | hk_lt
  · have hleft : ContinuousOn (periodicExtend T g) (Icc ((k - 1 : ℝ) * T) (k * T)) := by
      have hc : ContinuousOn (fun s ↦ g (s - (k - 1 : ℝ) * T))
          (Icc ((k - 1 : ℝ) * T) (k * T)) :=
        hcont.comp (continuous_sub_right _).continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine hc.congr fun s hs ↦ ?_
      have hs0 : s - (k - 1 : ℝ) * T ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hper := (periodic_periodicExtend hT.ne' g).int_mul (k - 1) (s - (k - 1 : ℝ) * T)
      rw [periodicExtend_eq_of_mem_Icc hT hg hs0] at hper
      have hs_eq : s - (k - 1 : ℝ) * T + ((k - 1 : ℤ) : ℝ) * T = s := by push_cast; ring
      rw [hs_eq] at hper
      exact hper
    have hright : ContinuousOn (periodicExtend T g) (Icc (k * T) ((k + 1 : ℝ) * T)) := by
      have hc : ContinuousOn (fun s ↦ g (s - (k : ℝ) * T))
          (Icc ((k : ℝ) * T) ((k + 1 : ℝ) * T)) :=
        hcont.comp (continuous_sub_right _).continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine hc.congr fun s hs ↦ ?_
      have hs0 : s - (k : ℝ) * T ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hper := (periodic_periodicExtend hT.ne' g).int_mul k (s - (k : ℝ) * T)
      rw [periodicExtend_eq_of_mem_Icc hT hg hs0] at hper
      rw [sub_add_cancel] at hper
      exact hper
    have hunion : ContinuousOn (periodicExtend T g) (Icc ((k - 1 : ℝ) * T) ((k + 1 : ℝ) * T)) := by
      rw [← Icc_union_Icc_eq_Icc (a := (k - 1 : ℝ) * T) (b := (k : ℝ) * T)
        (c := (k + 1 : ℝ) * T) (by linarith) (by linarith)]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    exact hunion.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · have hright : ContinuousOn (periodicExtend T g) (Icc (k * T) ((k + 1 : ℝ) * T)) := by
      have hc : ContinuousOn (fun s ↦ g (s - (k : ℝ) * T))
          (Icc ((k : ℝ) * T) ((k + 1 : ℝ) * T)) :=
        hcont.comp (continuous_sub_right _).continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine hc.congr fun s hs ↦ ?_
      have hs0 : s - (k : ℝ) * T ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hper := (periodic_periodicExtend hT.ne' g).int_mul k (s - (k : ℝ) * T)
      rw [periodicExtend_eq_of_mem_Icc hT hg hs0] at hper
      rw [sub_add_cancel] at hper
      exact hper
    exact hright.continuousAt (Icc_mem_nhds hk_lt h2)

/-- Lifting a one-period solution `g` on `[0, T]` satisfying `g T = g 0` and `HasDerivAt` off a
countable set `S₀ ⊆ (0, T)` to a global `IsPeriodicDDESol` on `ℝ`. -/
theorem isPeriodicDDESol_periodicExtend {a f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (ha_per : Function.Periodic a T) (hcont : ContinuousOn g (Icc 0 T)) (hg : g T = g 0)
    {S₀ : Set ℝ} (hS₀ : S₀.Countable)
    (hd : ∀ t ∈ Ioo 0 T \ S₀, HasDerivAt g (a t * f (periodicExtend T g (t - 1))) t) :
    IsPeriodicDDESol a f T (periodicExtend T g) := by
  let x := periodicExtend T g
  have hper_x := periodic_periodicExtend hT.ne' g
  have hcont_x := continuous_periodicExtend hT hcont hg
  let S : Set ℝ := ⋃ k : ℤ, (fun u ↦ u + (k : ℝ) * T) '' (insert 0 S₀)
  have hS : S.Countable := countable_iUnion fun k ↦ (hS₀.insert 0).image _
  refine (isPeriodicDDESol_iff _ _ _ _).mpr ⟨hT, hper_x, hcont_x, S, hS, fun t htS ↦ ?_⟩
  let k : ℤ := ⌊t / T⌋
  let u : ℝ := t - (k : ℝ) * T
  have hu_ge : 0 ≤ u := by
    have h := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    dsimp [u]; linarith
  have hu_lt : u < T := by
    have h := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    dsimp [u]; linarith
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne hu_ge ?_
    intro h0
    apply htS
    refine mem_iUnion.mpr ⟨k, 0, mem_insert 0 S₀, ?_⟩
    dsimp [u] at h0; linarith
  have hu_notS₀ : u ∉ S₀ := by
    intro huS
    apply htS
    refine mem_iUnion.mpr ⟨k, u, mem_insert_of_mem 0 huS, ?_⟩
    dsimp [u]; ring
  have hdu := hd u ⟨⟨hu_pos, hu_lt⟩, hu_notS₀⟩
  have hcomp : HasDerivAt (fun r ↦ g (r - (k : ℝ) * T)) (a u * f (x (u - 1))) t := by
    have hs : HasDerivAt (fun r ↦ r - (k : ℝ) * T) 1 t := (hasDerivAt_id t).sub_const _
    have hc := hdu.comp t hs
    change HasDerivAt (fun r ↦ g (r - (k : ℝ) * T)) (a u * f (x (u - 1)) * 1) t at hc
    simpa [mul_one] using hc
  have hev : (fun r ↦ g (r - (k : ℝ) * T)) =ᶠ[𝓝 t] x := by
    have h1 : (k : ℝ) * T < t := by dsimp [u] at hu_pos; linarith
    have h2 : t < (k : ℝ) * T + T := by dsimp [u] at hu_lt; linarith
    refine Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun r hr ↦ ?_
    have hr0 : r - (k : ℝ) * T ∈ Ico 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hper := hper_x.int_mul k (r - (k : ℝ) * T)
    rw [periodicExtend_eq_of_mem_Ico hT hr0 g] at hper
    change x (r - (k : ℝ) * T + (k : ℝ) * T) = g (r - (k : ℝ) * T) at hper
    rw [sub_add_cancel] at hper
    exact hper.symm
  have ha_eq : a u = a t := by
    have := ha_per.int_mul k u
    rw [show u + (k : ℝ) * T = t from by dsimp [u]; ring] at this
    exact this.symm
  have hx_eq : x (u - 1) = x (t - 1) := by
    have := hper_x.int_mul k (u - 1)
    rw [show u - 1 + (k : ℝ) * T = t - 1 from by dsimp [u]; ring] at this
    exact this.symm
  rw [ha_eq, hx_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Lifting a continuous `T`-periodic function satisfying the integral equation on `[0, T]` to a
global `C¹` `T`-periodic solution `IsC1PeriodicDDESol` when `a` and `f` are continuous. -/
theorem isC1PeriodicDDESol_periodicExtend {a f x : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (ha_cont : Continuous a) (hf_cont : Continuous f) (ha_per : Function.Periodic a T)
    (hper : Function.Periodic x T) (hcont : Continuous x)
    (hint : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, a s * f (x (s - 1))) :
    IsC1PeriodicDDESol a f T x := by
  let g := fun s ↦ a s * f (x (s - 1))
  have hg_cont : Continuous g := ha_cont.mul (hf_cont.comp (hcont.comp (continuous_sub_right 1)))
  have hg_per : Function.Periodic g T := fun s ↦ by
    dsimp [g]
    rw [ha_per s, show s + T - 1 = (s - 1) + T from by ring, hper (s - 1)]
  have hT_int : ∫ s in (0 : ℝ)..T, g s = 0 := by
    have h0 := hint T ⟨hT.le, le_rfl⟩
    have hper0 : x T = x 0 := by simpa using hper 0
    linarith
  have hk_int : ∀ k : ℤ, ∫ s in (0 : ℝ)..((k : ℝ) * T), g s = 0 := by
    have hnat : ∀ n : ℕ, ∫ s in (0 : ℝ)..((n : ℝ) * T), g s = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : ∫ s in ((n : ℝ) * T)..(((n + 1 : ℕ) : ℝ) * T), g s = 0 := by
          have hsub : ∫ s in (0 : ℝ)..T, g (s + (n : ℝ) * T) =
              ∫ s in ((n : ℝ) * T)..(((n + 1 : ℕ) : ℝ) * T), g s := by
            have h := intervalIntegral.integral_comp_add_right g ((n : ℝ) * T) (a := 0) (b := T)
            rw [zero_add, add_comm T] at h
            simpa [add_mul, one_mul] using h
          rw [← hsub]
          have hcongr : ∫ s in (0 : ℝ)..T, g (s + (n : ℝ) * T) = ∫ s in (0 : ℝ)..T, g s :=
            intervalIntegral.integral_congr fun s _ ↦ hg_per.int_mul n s
          rw [hcongr, hT_int]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) 0 ((n : ℝ) * T))
          (hg_cont.intervalIntegrable (μ := volume) ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))
        rw [← hadd, ih, hstep, zero_add]
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hnat n
    · have hsub : ∫ s in (-(n : ℝ) * T)..(0 : ℝ), g s =
          ∫ s in (0 : ℝ)..((n : ℝ) * T), g s := by
        have h := intervalIntegral.integral_comp_add_right g ((n : ℝ) * T)
          (a := -(n : ℝ) * T) (b := 0)
        rw [show -(n : ℝ) * T + (n : ℝ) * T = 0 from by ring, zero_add] at h
        have hcongr : ∫ s in (-(n : ℝ) * T)..(0 : ℝ), g (s + (n : ℝ) * T) =
            ∫ s in (-(n : ℝ) * T)..(0 : ℝ), g s :=
          intervalIntegral.integral_congr fun s _ ↦ hg_per.int_mul n s
        rw [← hcongr, h]
      have hneg : ∫ s in (0 : ℝ)..(((-(n : ℕ) : ℤ) : ℝ) * T), g s =
          - ∫ s in (-(n : ℝ) * T)..(0 : ℝ), g s := by
        rw [show (((-(n : ℕ) : ℤ) : ℝ) * T) = -(n : ℝ) * T from by push_cast; ring,
          intervalIntegral.integral_symm]
      rw [hneg, hsub, hnat n, neg_zero]
  have hall_int : ∀ t : ℝ, x t = x 0 + ∫ s in (0 : ℝ)..t, g s := by
    intro t
    let k : ℤ := ⌊t / T⌋
    let u : ℝ := t - (k : ℝ) * T
    have hu : u ∈ Icc 0 T := ⟨by
      have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); dsimp [u]; linarith,
      by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); dsimp [u]; linarith⟩
    have hper_t : x t = x u := by
      have := hper.int_mul k u
      rw [show u + (k : ℝ) * T = t from by dsimp [u]; ring] at this
      exact this
    have hshift : ∫ s in ((k : ℝ) * T)..t, g s = ∫ s in (0 : ℝ)..u, g s := by
      have := intervalIntegral.integral_comp_add_right g ((k : ℝ) * T) (a := 0) (b := u)
      simp only [zero_add] at this
      have htu : u + (k : ℝ) * T = t := by dsimp [u]; ring
      rw [htu] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun s _ ↦ hg_per.int_mul k s
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 ((k : ℝ) * T))
      (hg_cont.intervalIntegrable (μ := volume) ((k : ℝ) * T) t)
    rw [hper_t, hint u hu, ← hadd, hk_int k, zero_add, hshift]
  have hderiv : ∀ t : ℝ, HasDerivAt x (g t) t := by
    intro t
    have hI := (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x 0)
    refine hI.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ hall_int r)
  refine (isC1PeriodicDDESol_iff _ _ _ _).mpr ⟨hT, hper, ?_, hderiv⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  exact hg_cont.congr fun t ↦ (hderiv t).deriv.symm

/-- Shifting a forward solution `x` by one period `T` of `a` gives a forward solution with
shifted initial history `fun s ↦ x (s + T)`. -/
theorem isForwardDDESol_shift_period {a f φ x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha_per : Function.Periodic a T) (hx : IsForwardDDESol a f φ x) :
    IsForwardDDESol a f (fun s ↦ x (s + T)) (fun t ↦ x (t + T)) := by
  rw [isForwardDDESol_iff] at hx ⊢
  obtain ⟨_, hcont, S, hS, hd⟩ := hx
  refine ⟨fun _ _ ↦ rfl, ?_, (fun u ↦ u - T) '' S, hS.image _, fun t ht ↦ ?_⟩
  · exact hcont.comp (continuous_id.add continuous_const).continuousOn fun s hs ↦
      mem_Ici.mpr (by have hs' : -1 ≤ s := hs; linarith)
  · have ht0 : 0 < t := ht.1
    have ht_pos : 0 < t + T := by linarith
    have ht_notS : t + T ∉ S := fun h ↦ ht.2 ⟨t + T, h, by ring⟩
    have hdt := hd (t + T) ⟨ht_pos, ht_notS⟩
    have hcomp := hdt.comp t ((hasDerivAt_id t).add_const T)
    change HasDerivAt (fun r ↦ x (r + T)) (a (t + T) * f (x (t + T - 1)) * 1) t at hcomp
    rw [mul_one, ha_per t, show (t + T) - 1 = (t - 1) + T from by ring] at hcomp
    exact hcomp

/-- Shifting a forward solution `x` by `k * T` (for `k : ℕ`) gives a forward solution with
shifted initial history `fun s ↦ x (s + k * T)`. -/
theorem isForwardDDESol_shift_nat_mul_period {a f φ x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha_per : Function.Periodic a T) (hx : IsForwardDDESol a f φ x) (k : ℕ) :
    IsForwardDDESol a f (fun s ↦ x (s + (k : ℝ) * T)) (fun t ↦ x (t + (k : ℝ) * T)) := by
  induction k generalizing φ x with
  | zero =>
    rw [isForwardDDESol_iff] at hx ⊢
    refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using hx.2.1
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using hx.2.2
  | succ k ih =>
    have hstep := isForwardDDESol_shift_period hT ha_per (ih hx)
    refine (isForwardDDESol_iff _ _ _ _).mpr ?_
    have hstep' := (isForwardDDESol_iff _ _ _ _).mp hstep
    refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
    · refine hstep'.2.1.congr fun t _ ↦ ?_
      push_cast; ring_nf
    · obtain ⟨S, hS, hd⟩ := hstep'.2.2
      refine ⟨S, hS, fun t ht ↦ ?_⟩
      have hdt := hd t ht
      have heq : (fun r ↦ x (r + T + (k : ℝ) * T)) = fun r ↦ x (r + ((k + 1 : ℕ) : ℝ) * T) := by
        ext r; push_cast; ring_nf
      rw [heq] at hdt
      rw [show t - 1 + T + (k : ℝ) * T = t - 1 + ((k + 1 : ℕ) : ℝ) * T from by push_cast; ring]
        at hdt
      exact hdt

end PeriodicExtension

end Papers.arxiv_2402_08197

