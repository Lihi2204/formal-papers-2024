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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Minimal Go-or-Grow Reaction-Diffusion Model

This module formalizes in Lean with standard axioms the minimal go-or-grow two-population
reaction-diffusion PDE system on `ℝ^d × [0, ∞)`, its total cell density equation, the standard
monotonicity assumptions on phenotypic switching rates, the benchmark switching-function families,
and spatially uniform steady-state and logistic solution witnesses.

Given phenotypic switching rates `Γ₁, Γ₂ : ℝ → ℝ` depending on total cell density
`ρ = ρ₁ + ρ₂`, the classical two-population system for nonnegative densities
`ρ₁, ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` on `ℝ^d × [0, ∞)` reads

`∂ₜ ρ₁ = Δ ρ₁ - ρ₁ Γ₁(ρ) + ρ₂ Γ₂(ρ)`,
`∂ₜ ρ₂ = ρ₂ (1 - ρ) + ρ₁ Γ₁(ρ) - ρ₂ Γ₂(ρ)`.

Summing the two equations cancels the phenotypic switching terms and yields the total density
evolution equation `∂ₜ ρ = Δ ρ₁ + ρ₂ (1 - ρ)`.

## Main declarations

* `Papers.arxiv_2404_11251.totalDensity`: total cell density `ρ₁ + ρ₂`.
* `Papers.arxiv_2404_11251.IsGoOrGrowSol`: classical PDE solution predicate on `ℝ^d × [0, ∞)`.
* `Papers.arxiv_2404_11251.IsGoOrGrowSol.totalDensity_pde`: evolution equation for the total
  cell density `∂ₜ (ρ₁ + ρ₂) = Δ ρ₁ + ρ₂ (1 - (ρ₁ + ρ₂))`.
* `Papers.arxiv_2404_11251.IsGoOrGrowSol.translate_space`,
  `Papers.arxiv_2404_11251.IsGoOrGrowSol.shift_time`,
  `Papers.arxiv_2404_11251.IsGoOrGrowSol.comp_linearIsometryEquiv`: spatial Euclidean and
  forward-time shift invariances of the PDE system.
* `Papers.arxiv_2404_11251.IsMonotoneSwitching`: nonnegativity and monotonicity assumptions
  (`Γ₁` non-increasing, `Γ₂` non-decreasing on `[0, ∞)`).
* `Papers.arxiv_2404_11251.constSwitching`, `Papers.arxiv_2404_11251.linearSwitching`,
  `Papers.arxiv_2404_11251.oneSubSwitching`, `Papers.arxiv_2404_11251.hillDecSwitching`,
  `Papers.arxiv_2404_11251.hillIncSwitching`: the constant, linear, bounded-range linear
  decreasing, and Hill-type switching-rate families, with smoothness, monotonicity, derivative, and
  sign properties.
* `Papers.arxiv_2404_11251.isGoOrGrowSol_const_iff`,
  `Papers.arxiv_2404_11251.isGoOrGrowSol_steady_of_pos`,
  `Papers.arxiv_2404_11251.isGoOrGrowSol_steady_boundary`,
  `Papers.arxiv_2404_11251.isGoOrGrowSol_logistic_inv_one_add_exp`: uniform steady-state and
  time-dependent logistic solution witnesses.

## Source correspondence

Formalizes Section 2 (the go-or-grow PDE system, the total-density evolution equation, typical
monotonicity assumptions on switching functions) and the explicit switching-function choices from
Figures 1 and 2 of `main.tex`, along with the uniform steady states
from Section 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_11251

open InnerProductSpace Set
open scoped Laplacian

/-! ### Total density and PDE solution predicate -/

section PDEModel

/-- Total cell density `ρ = ρ₁ + ρ₂` for two phenotype density functions on `ℝ^d × ℝ`. -/
def totalDensity {d : ℕ} (ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ₁ t x + ρ₂ t x

theorem totalDensity_def {d : ℕ} (ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    totalDensity ρ₁ ρ₂ = fun t x ↦ ρ₁ t x + ρ₂ t x :=
  rfl

@[simp, grind =]
theorem totalDensity_apply {d : ℕ} (ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    totalDensity ρ₁ ρ₂ t x = ρ₁ t x + ρ₂ t x :=
  rfl

theorem totalDensity_nonneg {d : ℕ} {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (h₁ : 0 ≤ ρ₁ t x) (h₂ : 0 ≤ ρ₂ t x) :
    0 ≤ totalDensity ρ₁ ρ₂ t x :=
  add_nonneg h₁ h₂

/-- A pair `(ρ₁, ρ₂)` is a classical solution to the minimal go-or-grow reaction-diffusion system
with switching rates `Γ₁, Γ₂ : ℝ → ℝ` on `ℝ^d × [0, ∞)` if for every `t ≥ 0`, `ρ₁ t` is `C²` in
space, `ρ₁ (·, x)` and `ρ₂ (·, x)` are differentiable in time at `t`, both densities are
nonnegative, and `∂ₜ ρ₁ = Δ ρ₁ - ρ₁ Γ₁(ρ₁ + ρ₂) + ρ₂ Γ₂(ρ₁ + ρ₂)` and
`∂ₜ ρ₂ = ρ₂ (1 - (ρ₁ + ρ₂)) + ρ₁ Γ₁(ρ₁ + ρ₂) - ρ₂ Γ₂(ρ₁ + ρ₂)` hold pointwise. -/
def IsGoOrGrowSol {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ)
    (ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ≥ 0, ContDiff ℝ 2 (ρ₁ t)) ∧
    (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ₁ s x) t) ∧
    (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ₂ s x) t) ∧
    (∀ t ≥ 0, ∀ x, 0 ≤ ρ₁ t x ∧ 0 ≤ ρ₂ t x) ∧
    (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ₁ s x) t =
      Δ (ρ₁ t) x - ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) + ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x)) ∧
    (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ₂ s x) t =
      ρ₂ t x * (1 - (ρ₁ t x + ρ₂ t x)) + ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) -
        ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x))

theorem isGoOrGrowSol_def {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ)
    (ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂ =
      ((∀ t ≥ 0, ContDiff ℝ 2 (ρ₁ t)) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ₁ s x) t) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ₂ s x) t) ∧
        (∀ t ≥ 0, ∀ x, 0 ≤ ρ₁ t x ∧ 0 ≤ ρ₂ t x) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ₁ s x) t =
          Δ (ρ₁ t) x - ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) + ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x)) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ₂ s x) t =
          ρ₂ t x * (1 - (ρ₁ t x + ρ₂ t x)) + ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) -
            ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x))) :=
  rfl

@[simp, grind =]
theorem isGoOrGrowSol_iff {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ)
    (ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂ ↔
      (∀ t ≥ 0, ContDiff ℝ 2 (ρ₁ t)) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ₁ s x) t) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ₂ s x) t) ∧
        (∀ t ≥ 0, ∀ x, 0 ≤ ρ₁ t x ∧ 0 ≤ ρ₂ t x) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ₁ s x) t =
          Δ (ρ₁ t) x - ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) + ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x)) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ₂ s x) t =
          ρ₂ t x * (1 - (ρ₁ t x + ρ₂ t x)) + ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) -
            ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x)) :=
  Iff.rfl

section SolAPI

variable {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

theorem IsGoOrGrowSol.contDiff_one (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 2 (ρ₁ t) :=
  h.1 t ht

theorem IsGoOrGrowSol.continuous_one (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (ρ₁ t) :=
  (h.contDiff_one ht).continuous

theorem IsGoOrGrowSol.differentiableAt_one (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : DifferentiableAt ℝ (fun s ↦ ρ₁ s x) t :=
  h.2.1 t ht x

theorem IsGoOrGrowSol.differentiableAt_two (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : DifferentiableAt ℝ (fun s ↦ ρ₂ s x) t :=
  h.2.2.1 t ht x

theorem IsGoOrGrowSol.nonneg_one (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ρ₁ t x :=
  (h.2.2.2.1 t ht x).1

theorem IsGoOrGrowSol.nonneg_two (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ρ₂ t x :=
  (h.2.2.2.1 t ht x).2

theorem IsGoOrGrowSol.totalDensity_nonneg (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ totalDensity ρ₁ ρ₂ t x :=
  add_nonneg (h.nonneg_one ht x) (h.nonneg_two ht x)

theorem IsGoOrGrowSol.pde_one (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ ρ₁ s x) t =
      Δ (ρ₁ t) x - ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) + ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x) :=
  h.2.2.2.2.1 t ht x

theorem IsGoOrGrowSol.pde_two (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ ρ₂ s x) t =
      ρ₂ t x * (1 - (ρ₁ t x + ρ₂ t x)) + ρ₁ t x * Γ₁ (ρ₁ t x + ρ₂ t x) -
        ρ₂ t x * Γ₂ (ρ₁ t x + ρ₂ t x) :=
  h.2.2.2.2.2 t ht x

/-- Pointwise sum cancellation: adding the time derivatives of `ρ₁` and `ρ₂` cancels the
phenotypic switching terms. -/
theorem IsGoOrGrowSol.deriv_one_add_deriv_two (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ ρ₁ s x) t + deriv (fun s ↦ ρ₂ s x) t =
      Δ (ρ₁ t) x + ρ₂ t x * (1 - totalDensity ρ₁ ρ₂ t x) := by
  rw [h.pde_one ht x, h.pde_two ht x, totalDensity_apply]
  ring

theorem IsGoOrGrowSol.differentiableAt_totalDensity (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun s ↦ totalDensity ρ₁ ρ₂ s x) t :=
  (h.differentiableAt_one ht x).add (h.differentiableAt_two ht x)

/-- Total density evolution equation: summing the two go-or-grow equations cancels the switching
terms and yields `∂ₜ (ρ₁ + ρ₂) = Δ ρ₁ + ρ₂ (1 - (ρ₁ + ρ₂))`. -/
theorem IsGoOrGrowSol.totalDensity_pde (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ ρ₁ s x + ρ₂ s x) t = Δ (ρ₁ t) x + ρ₂ t x * (1 - (ρ₁ t x + ρ₂ t x)) := by
  have hd : HasDerivAt (fun s ↦ ρ₁ s x + ρ₂ s x)
      (deriv (fun s ↦ ρ₁ s x) t + deriv (fun s ↦ ρ₂ s x) t) t :=
    (h.differentiableAt_one ht x).hasDerivAt.add (h.differentiableAt_two ht x).hasDerivAt
  rw [hd.deriv]
  simpa [totalDensity_apply] using h.deriv_one_add_deriv_two ht x

/-- Total density evolution equation stated directly in terms of `totalDensity`. -/
theorem IsGoOrGrowSol.deriv_totalDensity (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ totalDensity ρ₁ ρ₂ s x) t =
      Δ (ρ₁ t) x + ρ₂ t x * (1 - totalDensity ρ₁ ρ₂ t x) := by
  simpa [totalDensity_apply] using h.totalDensity_pde ht x

/-- Spatial translation invariance of solutions to the go-or-grow system. -/
theorem IsGoOrGrowSol.translate_space (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsGoOrGrowSol Γ₁ Γ₂ (fun t x ↦ ρ₁ t (x + a)) (fun t x ↦ ρ₂ t (x + a)) := by
  refine ⟨fun t ht ↦ (h.contDiff_one ht).comp (contDiff_id.add contDiff_const),
    fun t ht x ↦ h.differentiableAt_one ht (x + a),
    fun t ht x ↦ h.differentiableAt_two ht (x + a),
    fun t ht x ↦ ⟨h.nonneg_one ht (x + a), h.nonneg_two ht (x + a)⟩,
    fun t ht x ↦ ?_, fun t ht x ↦ h.pde_two ht (x + a)⟩
  rw [TauCeti.laplacian_comp_add_right (ρ₁ t) a]
  exact h.pde_one ht (x + a)

/-- Forward time-shift invariance of solutions to the go-or-grow system. -/
theorem IsGoOrGrowSol.shift_time (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsGoOrGrowSol Γ₁ Γ₂ (fun t x ↦ ρ₁ (t + τ) x) (fun t x ↦ ρ₂ (t + τ) x) := by
  have hsub : ∀ t ≥ 0, 0 ≤ t + τ := fun t ht ↦ add_nonneg ht hτ
  refine ⟨fun t ht ↦ h.contDiff_one (hsub t ht),
    fun t ht x ↦ ?_, fun t ht x ↦ ?_,
    fun t ht x ↦ ⟨h.nonneg_one (hsub t ht) x, h.nonneg_two (hsub t ht) x⟩,
    fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · exact (h.differentiableAt_one (hsub t ht) x).comp t
      (differentiableAt_id.add (differentiableAt_const τ))
  · exact (h.differentiableAt_two (hsub t ht) x).comp t
      (differentiableAt_id.add (differentiableAt_const τ))
  · rw [deriv_comp_add_const (fun s ↦ ρ₁ s x) τ t]
    exact h.pde_one (hsub t ht) x
  · rw [deriv_comp_add_const (fun s ↦ ρ₂ s x) τ t]
    exact h.pde_two (hsub t ht) x

/-- Orthogonal spatial symmetry of solutions to the go-or-grow system under linear isometry
equivalences of `ℝ^d`. -/
theorem IsGoOrGrowSol.comp_linearIsometryEquiv (h : IsGoOrGrowSol Γ₁ Γ₂ ρ₁ ρ₂)
    (l : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsGoOrGrowSol Γ₁ Γ₂ (fun t x ↦ ρ₁ t (l x)) (fun t x ↦ ρ₂ t (l x)) := by
  refine ⟨fun t ht ↦ (h.contDiff_one ht).comp l.toContinuousLinearEquiv.contDiff,
    fun t ht x ↦ h.differentiableAt_one ht (l x),
    fun t ht x ↦ h.differentiableAt_two ht (l x),
    fun t ht x ↦ ⟨h.nonneg_one ht (l x), h.nonneg_two ht (l x)⟩,
    fun t ht x ↦ ?_, fun t ht x ↦ h.pde_two ht (l x)⟩
  have hlap : Δ (fun y ↦ ρ₁ t (l y)) x = Δ (ρ₁ t) (l x) :=
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l (ρ₁ t)) x
  rw [hlap]
  exact h.pde_one ht (l x)

end SolAPI

end PDEModel

/-! ### Typical switching assumptions and explicit switching families -/

section SwitchingFunctions

/-- Standard phenotypic switching assumptions on `[0, ∞)`: both switching rates `Γ₁` and `Γ₂`
are nonnegative on `[0, ∞)`, `Γ₁` is non-increasing on `[0, ∞)`, and `Γ₂` is non-decreasing on
`[0, ∞)`. -/
def IsMonotoneSwitching (Γ₁ Γ₂ : ℝ → ℝ) : Prop :=
  (∀ ρ ≥ 0, 0 ≤ Γ₁ ρ ∧ 0 ≤ Γ₂ ρ) ∧ AntitoneOn Γ₁ (Ici 0) ∧ MonotoneOn Γ₂ (Ici 0)

theorem isMonotoneSwitching_def (Γ₁ Γ₂ : ℝ → ℝ) :
    IsMonotoneSwitching Γ₁ Γ₂ =
      ((∀ ρ ≥ 0, 0 ≤ Γ₁ ρ ∧ 0 ≤ Γ₂ ρ) ∧ AntitoneOn Γ₁ (Ici 0) ∧ MonotoneOn Γ₂ (Ici 0)) :=
  rfl

@[simp, grind =]
theorem isMonotoneSwitching_iff (Γ₁ Γ₂ : ℝ → ℝ) :
    IsMonotoneSwitching Γ₁ Γ₂ ↔
      (∀ ρ ≥ 0, 0 ≤ Γ₁ ρ ∧ 0 ≤ Γ₂ ρ) ∧ AntitoneOn Γ₁ (Ici 0) ∧ MonotoneOn Γ₂ (Ici 0) :=
  Iff.rfl

section MonotoneSwitchingAPI

variable {Γ₁ Γ₂ : ℝ → ℝ}

theorem IsMonotoneSwitching.nonneg_one (h : IsMonotoneSwitching Γ₁ Γ₂) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ Γ₁ ρ :=
  (h.1 ρ hρ).1

theorem IsMonotoneSwitching.nonneg_two (h : IsMonotoneSwitching Γ₁ Γ₂) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ Γ₂ ρ :=
  (h.1 ρ hρ).2

theorem IsMonotoneSwitching.antitoneOn_one (h : IsMonotoneSwitching Γ₁ Γ₂) :
    AntitoneOn Γ₁ (Ici 0) :=
  h.2.1

theorem IsMonotoneSwitching.monotoneOn_two (h : IsMonotoneSwitching Γ₁ Γ₂) :
    MonotoneOn Γ₂ (Ici 0) :=
  h.2.2

end MonotoneSwitchingAPI

/-- Constant phenotypic switching function `ρ ↦ γ`. -/
def constSwitching (γ : ℝ) : ℝ → ℝ := fun _ ↦ γ

theorem constSwitching_def (γ : ℝ) : constSwitching γ = fun _ ↦ γ :=
  rfl

@[simp, grind =]
theorem constSwitching_apply (γ ρ : ℝ) : constSwitching γ ρ = γ :=
  rfl

theorem constSwitching_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (ρ : ℝ) : 0 ≤ constSwitching γ ρ :=
  hγ

theorem antitone_constSwitching (γ : ℝ) : Antitone (constSwitching γ) :=
  fun _ _ _ ↦ le_rfl

theorem monotone_constSwitching (γ : ℝ) : Monotone (constSwitching γ) :=
  fun _ _ _ ↦ le_rfl

theorem antitoneOn_constSwitching (γ : ℝ) (s : Set ℝ) : AntitoneOn (constSwitching γ) s :=
  (antitone_constSwitching γ).antitoneOn s

theorem monotoneOn_constSwitching (γ : ℝ) (s : Set ℝ) : MonotoneOn (constSwitching γ) s :=
  (monotone_constSwitching γ).monotoneOn s

theorem hasDerivAt_constSwitching (γ ρ : ℝ) : HasDerivAt (constSwitching γ) 0 ρ :=
  hasDerivAt_const ρ γ

@[simp]
theorem deriv_constSwitching (γ ρ : ℝ) : deriv (constSwitching γ) ρ = 0 :=
  (hasDerivAt_constSwitching γ ρ).deriv

theorem contDiff_constSwitching {n : WithTop ℕ∞} (γ : ℝ) : ContDiff ℝ n (constSwitching γ) :=
  contDiff_const

/-- Linear density-dependent switching function `ρ ↦ β * ρ`. -/
def linearSwitching (β : ℝ) : ℝ → ℝ := fun ρ ↦ β * ρ

theorem linearSwitching_def (β : ℝ) : linearSwitching β = fun ρ ↦ β * ρ :=
  rfl

@[simp, grind =]
theorem linearSwitching_apply (β ρ : ℝ) : linearSwitching β ρ = β * ρ :=
  rfl

theorem linearSwitching_zero (β : ℝ) : linearSwitching β 0 = 0 := by
  simp [linearSwitching_apply]

theorem linearSwitching_nonneg {β : ℝ} (hβ : 0 ≤ β) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ linearSwitching β ρ :=
  mul_nonneg hβ hρ

theorem monotone_linearSwitching {β : ℝ} (hβ : 0 ≤ β) : Monotone (linearSwitching β) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left h hβ

theorem monotoneOn_linearSwitching {β : ℝ} (hβ : 0 ≤ β) (s : Set ℝ) :
    MonotoneOn (linearSwitching β) s :=
  (monotone_linearSwitching hβ).monotoneOn s

theorem hasDerivAt_linearSwitching (β ρ : ℝ) : HasDerivAt (linearSwitching β) β ρ := by
  simpa [linearSwitching_def] using (hasDerivAt_id ρ).const_mul β

@[simp]
theorem deriv_linearSwitching (β ρ : ℝ) : deriv (linearSwitching β) ρ = β :=
  (hasDerivAt_linearSwitching β ρ).deriv

theorem contDiff_linearSwitching {n : WithTop ℕ∞} (β : ℝ) : ContDiff ℝ n (linearSwitching β) :=
  contDiff_const.mul contDiff_id

/-- Linearly decreasing switching function `ρ ↦ γ * (1 - ρ)`, nonnegative on `[0, 1]` for `γ ≥ 0`.
-/
def oneSubSwitching (γ : ℝ) : ℝ → ℝ := fun ρ ↦ γ * (1 - ρ)

theorem oneSubSwitching_def (γ : ℝ) : oneSubSwitching γ = fun ρ ↦ γ * (1 - ρ) :=
  rfl

@[simp, grind =]
theorem oneSubSwitching_apply (γ ρ : ℝ) : oneSubSwitching γ ρ = γ * (1 - ρ) :=
  rfl

theorem oneSubSwitching_zero (γ : ℝ) : oneSubSwitching γ 0 = γ := by
  simp [oneSubSwitching_apply]

theorem oneSubSwitching_one (γ : ℝ) : oneSubSwitching γ 1 = 0 := by
  simp [oneSubSwitching_apply]

theorem oneSubSwitching_nonneg_of_mem_Icc {γ : ℝ} (hγ : 0 ≤ γ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    0 ≤ oneSubSwitching γ ρ :=
  mul_nonneg hγ (sub_nonneg.mpr hρ.2)

theorem antitone_oneSubSwitching {γ : ℝ} (hγ : 0 ≤ γ) : Antitone (oneSubSwitching γ) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hγ

theorem antitoneOn_oneSubSwitching {γ : ℝ} (hγ : 0 ≤ γ) (s : Set ℝ) :
    AntitoneOn (oneSubSwitching γ) s :=
  (antitone_oneSubSwitching hγ).antitoneOn s

theorem hasDerivAt_oneSubSwitching (γ ρ : ℝ) : HasDerivAt (oneSubSwitching γ) (-γ) ρ := by
  have h : HasDerivAt (fun x : ℝ ↦ γ * (1 - x)) (γ * (0 - 1)) ρ :=
    ((hasDerivAt_const ρ 1).sub (hasDerivAt_id ρ)).const_mul γ
  simpa [oneSubSwitching_def] using h

@[simp]
theorem deriv_oneSubSwitching (γ ρ : ℝ) : deriv (oneSubSwitching γ) ρ = -γ :=
  (hasDerivAt_oneSubSwitching γ ρ).deriv

theorem contDiff_oneSubSwitching {n : WithTop ℕ∞} (γ : ℝ) : ContDiff ℝ n (oneSubSwitching γ) :=
  contDiff_const.mul (contDiff_const.sub contDiff_id)

/-- For `γ > 0`, `oneSubSwitching γ` becomes negative for `ρ > 1` and therefore does not satisfy
nonnegativity on all of `[0, ∞)`. -/
theorem not_isMonotoneSwitching_oneSub {γ : ℝ} (hγ : 0 < γ) (Γ₂ : ℝ → ℝ) :
    ¬ IsMonotoneSwitching (oneSubSwitching γ) Γ₂ := by
  intro h
  have hneg : 0 ≤ oneSubSwitching γ 2 := h.nonneg_one (by norm_num)
  simp [oneSubSwitching_apply] at hneg
  linarith

private lemma hill_denom_pos {k : ℝ} (hk : k ≠ 0) (ρ : ℝ) : 0 < k ^ 2 + ρ ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hk) (sq_nonneg ρ)

private lemma hillRatio_le_hillRatio {k ρ₁ ρ₂ : ℝ} (hk : k ≠ 0) (h₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) :
    ρ₁ ^ 2 / (k ^ 2 + ρ₁ ^ 2) ≤ ρ₂ ^ 2 / (k ^ 2 + ρ₂ ^ 2) := by
  have hd₁ : 0 < k ^ 2 + ρ₁ ^ 2 := hill_denom_pos hk ρ₁
  have hd₂ : 0 < k ^ 2 + ρ₂ ^ 2 := hill_denom_pos hk ρ₂
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hρ₂ : 0 ≤ ρ₂ := h₁.trans hle
  have hdiff : 0 ≤ k ^ 2 * (ρ₂ - ρ₁) * (ρ₂ + ρ₁) := by
    have hsub : 0 ≤ ρ₂ - ρ₁ := sub_nonneg.mpr hle
    have hadd : 0 ≤ ρ₂ + ρ₁ := add_nonneg hρ₂ h₁
    positivity
  linarith

/-- Hill-type decreasing switching function `ρ ↦ γ * (1 - ρ ^ 2 / (k ^ 2 + ρ ^ 2))`. -/
def hillDecSwitching (γ k : ℝ) : ℝ → ℝ := fun ρ ↦ γ * (1 - ρ ^ 2 / (k ^ 2 + ρ ^ 2))

theorem hillDecSwitching_def (γ k : ℝ) :
    hillDecSwitching γ k = fun ρ ↦ γ * (1 - ρ ^ 2 / (k ^ 2 + ρ ^ 2)) :=
  rfl

@[simp, grind =]
theorem hillDecSwitching_apply (γ k ρ : ℝ) :
    hillDecSwitching γ k ρ = γ * (1 - ρ ^ 2 / (k ^ 2 + ρ ^ 2)) :=
  rfl

theorem hillDecSwitching_zero (γ k : ℝ) : hillDecSwitching γ k 0 = γ := by
  simp [hillDecSwitching_apply]

theorem hillDecSwitching_eq_div {k : ℝ} (hk : k ≠ 0) (γ ρ : ℝ) :
    hillDecSwitching γ k ρ = γ * (k ^ 2 / (k ^ 2 + ρ ^ 2)) := by
  have hden : k ^ 2 + ρ ^ 2 ≠ 0 := ne_of_gt (hill_denom_pos hk ρ)
  rw [hillDecSwitching_apply]
  field_simp [hden]
  ring

theorem hillDecSwitching_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (k ρ : ℝ) :
    0 ≤ hillDecSwitching γ k ρ := by
  have hle : ρ ^ 2 / (k ^ 2 + ρ ^ 2) ≤ 1 := by
    by_cases h0 : k ^ 2 + ρ ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < k ^ 2 + ρ ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg k) (sq_nonneg ρ)) (Ne.symm h0)
      exact (div_le_one hpos).mpr (le_add_of_nonneg_left (sq_nonneg k))
  exact mul_nonneg hγ (sub_nonneg.mpr hle)

theorem hillDecSwitching_pos {γ k : ℝ} (hγ : 0 < γ) (hk : k ≠ 0) (ρ : ℝ) :
    0 < hillDecSwitching γ k ρ := by
  rw [hillDecSwitching_eq_div hk]
  have hk2 : 0 < k ^ 2 := sq_pos_iff.mpr hk
  have hd : 0 < k ^ 2 + ρ ^ 2 := hill_denom_pos hk ρ
  positivity

theorem antitoneOn_hillDecSwitching {γ k : ℝ} (hγ : 0 ≤ γ) (hk : k ≠ 0) :
    AntitoneOn (hillDecSwitching γ k) (Ici 0) := by
  intro ρ₁ h₁ ρ₂ _ hle
  rw [hillDecSwitching_apply, hillDecSwitching_apply]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (hillRatio_le_hillRatio hk h₁ hle) 1) hγ

theorem hasDerivAt_hillDecSwitching {k : ℝ} (hk : k ≠ 0) (γ ρ : ℝ) :
    HasDerivAt (hillDecSwitching γ k) (-γ * (2 * ρ * k ^ 2 / (k ^ 2 + ρ ^ 2) ^ 2)) ρ := by
  have hden : k ^ 2 + ρ ^ 2 ≠ 0 := ne_of_gt (hill_denom_pos hk ρ)
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ)
  have hdenom : HasDerivAt (fun x : ℝ ↦ k ^ 2 + x ^ 2) (2 * ρ) ρ :=
    hnum.const_add (k ^ 2)
  have hdiv : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / (k ^ 2 + x ^ 2))
      (0 - (2 * ρ * (k ^ 2 + ρ ^ 2) - ρ ^ 2 * (2 * ρ)) / (k ^ 2 + ρ ^ 2) ^ 2) ρ :=
    (hasDerivAt_const ρ 1).sub (hnum.div hdenom hden)
  have hmul : HasDerivAt (hillDecSwitching γ k)
      (γ * (0 - (2 * ρ * (k ^ 2 + ρ ^ 2) - ρ ^ 2 * (2 * ρ)) / (k ^ 2 + ρ ^ 2) ^ 2)) ρ := by
    simpa [hillDecSwitching_def] using hdiv.const_mul γ
  convert hmul using 1
  ring

theorem deriv_hillDecSwitching {k : ℝ} (hk : k ≠ 0) (γ ρ : ℝ) :
    deriv (hillDecSwitching γ k) ρ = -γ * (2 * ρ * k ^ 2 / (k ^ 2 + ρ ^ 2) ^ 2) :=
  (hasDerivAt_hillDecSwitching hk γ ρ).deriv

@[simp]
theorem deriv_hillDecSwitching_zero {k : ℝ} (hk : k ≠ 0) (γ : ℝ) :
    deriv (hillDecSwitching γ k) 0 = 0 := by
  simp [deriv_hillDecSwitching hk]

theorem contDiff_hillDecSwitching {n : WithTop ℕ∞} {k : ℝ} (hk : k ≠ 0) (γ : ℝ) :
    ContDiff ℝ n (hillDecSwitching γ k) := by
  have hd : ContDiff ℝ n (fun ρ : ℝ ↦ k ^ 2 + ρ ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hdiv : ContDiff ℝ n (fun ρ : ℝ ↦ ρ ^ 2 / (k ^ 2 + ρ ^ 2)) :=
    (contDiff_id.pow 2).div hd fun ρ ↦ ne_of_gt (hill_denom_pos hk ρ)
  exact contDiff_const.mul (contDiff_const.sub hdiv)

/-- Hill-type increasing switching function `ρ ↦ β * (ρ ^ 2 / (k ^ 2 + ρ ^ 2))`. -/
def hillIncSwitching (β k : ℝ) : ℝ → ℝ := fun ρ ↦ β * (ρ ^ 2 / (k ^ 2 + ρ ^ 2))

theorem hillIncSwitching_def (β k : ℝ) :
    hillIncSwitching β k = fun ρ ↦ β * (ρ ^ 2 / (k ^ 2 + ρ ^ 2)) :=
  rfl

@[simp, grind =]
theorem hillIncSwitching_apply (β k ρ : ℝ) :
    hillIncSwitching β k ρ = β * (ρ ^ 2 / (k ^ 2 + ρ ^ 2)) :=
  rfl

theorem hillIncSwitching_zero (β k : ℝ) : hillIncSwitching β k 0 = 0 := by
  simp [hillIncSwitching_apply]

theorem hillIncSwitching_nonneg {β : ℝ} (hβ : 0 ≤ β) (k ρ : ℝ) :
    0 ≤ hillIncSwitching β k ρ := by
  rw [hillIncSwitching_apply]
  positivity

theorem monotoneOn_hillIncSwitching {β k : ℝ} (hβ : 0 ≤ β) (hk : k ≠ 0) :
    MonotoneOn (hillIncSwitching β k) (Ici 0) := by
  intro ρ₁ h₁ ρ₂ _ hle
  rw [hillIncSwitching_apply, hillIncSwitching_apply]
  exact mul_le_mul_of_nonneg_left (hillRatio_le_hillRatio hk h₁ hle) hβ

theorem hasDerivAt_hillIncSwitching {k : ℝ} (hk : k ≠ 0) (β ρ : ℝ) :
    HasDerivAt (hillIncSwitching β k) (β * (2 * ρ * k ^ 2 / (k ^ 2 + ρ ^ 2) ^ 2)) ρ := by
  have hden : k ^ 2 + ρ ^ 2 ≠ 0 := ne_of_gt (hill_denom_pos hk ρ)
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ)
  have hdenom : HasDerivAt (fun x : ℝ ↦ k ^ 2 + x ^ 2) (2 * ρ) ρ :=
    hnum.const_add (k ^ 2)
  have hmul : HasDerivAt (hillIncSwitching β k)
      (β * ((2 * ρ * (k ^ 2 + ρ ^ 2) - ρ ^ 2 * (2 * ρ)) / (k ^ 2 + ρ ^ 2) ^ 2)) ρ := by
    simpa [hillIncSwitching_def] using (hnum.div hdenom hden).const_mul β
  convert hmul using 1
  ring

theorem deriv_hillIncSwitching {k : ℝ} (hk : k ≠ 0) (β ρ : ℝ) :
    deriv (hillIncSwitching β k) ρ = β * (2 * ρ * k ^ 2 / (k ^ 2 + ρ ^ 2) ^ 2) :=
  (hasDerivAt_hillIncSwitching hk β ρ).deriv

@[simp]
theorem deriv_hillIncSwitching_zero {k : ℝ} (hk : k ≠ 0) (β : ℝ) :
    deriv (hillIncSwitching β k) 0 = 0 := by
  simp [deriv_hillIncSwitching hk]

theorem contDiff_hillIncSwitching {n : WithTop ℕ∞} {k : ℝ} (hk : k ≠ 0) (β : ℝ) :
    ContDiff ℝ n (hillIncSwitching β k) := by
  have hd : ContDiff ℝ n (fun ρ : ℝ ↦ k ^ 2 + ρ ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hdiv : ContDiff ℝ n (fun ρ : ℝ ↦ ρ ^ 2 / (k ^ 2 + ρ ^ 2)) :=
    (contDiff_id.pow 2).div hd fun ρ ↦ ne_of_gt (hill_denom_pos hk ρ)
  exact contDiff_const.mul hdiv

/-- Constant switching rates satisfy `IsMonotoneSwitching` whenever both constants are
nonnegative. -/
theorem isMonotoneSwitching_const {γ₁ γ₂ : ℝ} (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) :
    IsMonotoneSwitching (constSwitching γ₁) (constSwitching γ₂) :=
  ⟨fun _ _ ↦ ⟨h₁, h₂⟩, antitoneOn_constSwitching γ₁ (Ici 0),
    monotoneOn_constSwitching γ₂ (Ici 0)⟩

/-- Constant `Γ₁` paired with linear `Γ₂` satisfies `IsMonotoneSwitching` whenever `γ₁ ≥ 0` and
`β ≥ 0`. -/
theorem isMonotoneSwitching_const_linear {γ₁ β : ℝ} (h₁ : 0 ≤ γ₁) (hβ : 0 ≤ β) :
    IsMonotoneSwitching (constSwitching γ₁) (linearSwitching β) :=
  ⟨fun _ hρ ↦ ⟨h₁, linearSwitching_nonneg hβ hρ⟩,
    antitoneOn_constSwitching γ₁ (Ici 0), monotoneOn_linearSwitching hβ (Ici 0)⟩

/-- The Hill-type pair `(hillDecSwitching γ₁ k, hillIncSwitching β k)` satisfies
`IsMonotoneSwitching` whenever `γ₁ ≥ 0`, `β ≥ 0`, and `k ≠ 0`. -/
theorem isMonotoneSwitching_hill {γ₁ β k : ℝ} (h₁ : 0 ≤ γ₁) (hβ : 0 ≤ β) (hk : k ≠ 0) :
    IsMonotoneSwitching (hillDecSwitching γ₁ k) (hillIncSwitching β k) :=
  ⟨fun ρ _ ↦ ⟨hillDecSwitching_nonneg h₁ k ρ, hillIncSwitching_nonneg hβ k ρ⟩,
    antitoneOn_hillDecSwitching h₁ hk, monotoneOn_hillIncSwitching hβ hk⟩

/-- On `[0, 1]`, `oneSubSwitching γ₁` and `linearSwitching β` are both nonnegative and have the
expected monotonicity (`AntitoneOn` and `MonotoneOn`) when `γ₁ ≥ 0` and `β ≥ 0`. -/
theorem oneSub_linear_switching_on_Icc {γ₁ β : ℝ} (h₁ : 0 ≤ γ₁) (hβ : 0 ≤ β) :
    (∀ ρ ∈ Icc 0 1, 0 ≤ oneSubSwitching γ₁ ρ ∧ 0 ≤ linearSwitching β ρ) ∧
      AntitoneOn (oneSubSwitching γ₁) (Icc 0 1) ∧
      MonotoneOn (linearSwitching β) (Icc 0 1) :=
  ⟨fun _ hρ ↦ ⟨oneSubSwitching_nonneg_of_mem_Icc h₁ hρ, linearSwitching_nonneg hβ hρ.1⟩,
    antitoneOn_oneSubSwitching h₁ (Icc 0 1), monotoneOn_linearSwitching hβ (Icc 0 1)⟩

end SwitchingFunctions

/-! ### Uniform steady states and benchmark PDE solution witnesses -/

section Witnesses

/-- Characterization of spatially and temporally constant solutions `(u₁, u₂)` to the go-or-grow
system: nonnegativity plus the steady-state balance `u₁ Γ₁(u₁ + u₂) = u₂ Γ₂(u₁ + u₂)` and
`u₂ (1 - (u₁ + u₂)) = 0`. -/
theorem isGoOrGrowSol_const_iff {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ) (u₁ u₂ : ℝ) :
    IsGoOrGrowSol Γ₁ Γ₂ (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ u₁)
        (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ u₂) ↔
      0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) ∧
        u₂ * (1 - (u₁ + u₂)) = 0 := by
  rw [isGoOrGrowSol_iff]
  constructor
  · rintro ⟨_, _, _, hnonneg, hpde₁, hpde₂⟩
    have h0 := hnonneg 0 le_rfl 0
    have he₁ := hpde₁ 0 le_rfl 0
    have he₂ := hpde₂ 0 le_rfl 0
    simp only [deriv_const', laplacian_const, Pi.zero_apply] at he₁ he₂
    have hbal : u₁ * Γ₁ (u₁ + u₂) = u₂ * Γ₂ (u₁ + u₂) := by linarith
    have hlog : u₂ * (1 - (u₁ + u₂)) = 0 := by linarith
    exact ⟨h0.1, h0.2, hbal, hlog⟩
  · rintro ⟨hu₁, hu₂, hbal, hlog⟩
    refine ⟨fun _ _ ↦ contDiff_const, fun _ _ _ ↦ differentiableAt_const u₁,
      fun _ _ _ ↦ differentiableAt_const u₂, fun _ _ _ ↦ ⟨hu₁, hu₂⟩, ?_, ?_⟩
    · intro t _ x
      simp only [deriv_const', laplacian_const, Pi.zero_apply]
      linarith
    · intro t _ x
      simp only [deriv_const']
      linarith

/-- The zero state `(0, 0)` is always a classical solution to the go-or-grow system. -/
theorem isGoOrGrowSol_zero {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ) :
    IsGoOrGrowSol Γ₁ Γ₂ (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0) :=
  (isGoOrGrowSol_const_iff Γ₁ Γ₂ 0 0).mpr ⟨le_rfl, le_rfl, by simp, by simp⟩

/-- When `Γ₁ 1 ≥ 0`, `Γ₂ 1 ≥ 0`, and `Γ₁ 1 + Γ₂ 1 > 0`, the coexistence equilibrium
`(Γ₂ 1 / (Γ₁ 1 + Γ₂ 1), Γ₁ 1 / (Γ₁ 1 + Γ₂ 1))` is a classical solution to the go-or-grow
system with unit total density. -/
theorem isGoOrGrowSol_steady_of_pos {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ}
    (h₁ : 0 ≤ Γ₁ 1) (h₂ : 0 ≤ Γ₂ 1) (hsum : 0 < Γ₁ 1 + Γ₂ 1) :
    IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ Γ₂ 1 / (Γ₁ 1 + Γ₂ 1))
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ Γ₁ 1 / (Γ₁ 1 + Γ₂ 1)) := by
  rw [isGoOrGrowSol_const_iff]
  have hne : Γ₁ 1 + Γ₂ 1 ≠ 0 := ne_of_gt hsum
  have htot : Γ₂ 1 / (Γ₁ 1 + Γ₂ 1) + Γ₁ 1 / (Γ₁ 1 + Γ₂ 1) = 1 := by
    field_simp [hne]
    ring
  refine ⟨div_nonneg h₂ hsum.le, div_nonneg h₁ hsum.le, ?_, ?_⟩
  · rw [htot]
    ring
  · rw [htot]
    simp

/-- Constant-rate coexistence equilibrium `(γ₂ / (γ₁ + γ₂), γ₁ / (γ₁ + γ₂))` for constant
switching rates `γ₁, γ₂ ≥ 0` with `γ₁ + γ₂ > 0`. -/
theorem isGoOrGrowSol_steady_const {d : ℕ} {γ₁ γ₂ : ℝ}
    (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (hsum : 0 < γ₁ + γ₂) :
    IsGoOrGrowSol (constSwitching γ₁) (constSwitching γ₂)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ γ₂ / (γ₁ + γ₂))
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ γ₁ / (γ₁ + γ₂)) :=
  isGoOrGrowSol_steady_of_pos h₁ h₂ hsum

/-- Boundary steady state `(u*, 0)` whenever `u* ≥ 0` satisfies `Γ₁ u* = 0` (for example `u* = 1`
under `oneSubSwitching`). -/
theorem isGoOrGrowSol_steady_boundary {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {uStar : ℝ}
    (hu : 0 ≤ uStar) (hΓ : Γ₁ uStar = 0) :
    IsGoOrGrowSol Γ₁ Γ₂
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ uStar)
      (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0) := by
  rw [isGoOrGrowSol_const_iff]
  refine ⟨hu, le_rfl, ?_, by simp⟩
  simp [hΓ]

/-- Time-dependent spatially homogeneous logistic solution `ρ₁ = 0`,
`ρ₂(t, x) = (1 + exp (-t))⁻¹` whenever `Γ₂` vanishes on `[0, ∞)` (such as `constSwitching 0`). -/
theorem isGoOrGrowSol_logistic_inv_one_add_exp {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ}
    (hΓ₂ : ∀ ρ ≥ 0, Γ₂ ρ = 0) :
    IsGoOrGrowSol Γ₁ Γ₂ (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ 0)
      (fun t (_ : EuclideanSpace ℝ (Fin d)) ↦ (1 + Real.exp (-t))⁻¹) := by
  rw [isGoOrGrowSol_iff]
  refine ⟨fun _ _ ↦ contDiff_const, fun _ _ _ ↦ differentiableAt_const 0, fun t _ _ ↦ ?_,
    fun t _ _ ↦ ⟨le_rfl, ?_⟩, fun t _ _ ↦ ?_, fun t _ _ ↦ ?_⟩
  · have hpos : 1 + Real.exp (-t) ≠ 0 := by positivity
    exact ((differentiableAt_const 1).add
      (Real.differentiableAt_exp.comp t differentiableAt_id.neg)).inv hpos
  · positivity
  · have hnn : 0 ≤ (1 + Real.exp (-t))⁻¹ := by positivity
    simp [hΓ₂ _ hnn]
  · have hpos : 1 + Real.exp (-t) ≠ 0 := by positivity
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_add 1
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-s))⁻¹)
        (-(-(Real.exp (-t))) / (1 + Real.exp (-t)) ^ 2) t := hexp.inv hpos
    have hnn : 0 ≤ (1 + Real.exp (-t))⁻¹ := by positivity
    rw [hd.deriv, zero_add, hΓ₂ _ hnn]
    field_simp [hpos]
    ring

end Witnesses

end Papers.arxiv_2404_11251
