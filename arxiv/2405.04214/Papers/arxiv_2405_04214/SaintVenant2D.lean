module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Igor Kliakhandler, Alexander
   Kurganov, "On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic
   Systems of Conservation Laws", arXiv:2405.04214 (v1), https://arxiv.org/abs/2405.04214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04214.ConvectionDiffusion
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Two-Dimensional Saint-Venant Shallow-Water Systems, Linearization, and Benchmarks

This module formalizes under standard Lean axioms the 2-D Saint-Venant (shallow-water)
conservation law, its lake-at-rest perturbation and Fréchet Jacobian linearization, strict
hyperbolicity across all unit directions, nonlinear viscous Saint-Venant PDE, spatial
periodicity, and radial numerical benchmark initial data from Chu, Kliakhandler, and Kurganov
(`arXiv:2405.04214v1`).

## Main declarations

* `Papers.«arxiv-2405.04214».saintVenantFluxF`, `Papers.«arxiv-2405.04214».saintVenantFluxG`,
  `Papers.«arxiv-2405.04214».lakeAtRest`:
  nonlinear shallow-water flux vectors and lake-at-rest equilibrium state.
* `Papers.«arxiv-2405.04214».IsSolutionSaintVenant2D`,
  `Papers.«arxiv-2405.04214».IsSolutionPerturbedSaintVenant2D`,
  `Papers.«arxiv-2405.04214».saintVenantMatrixA`, `Papers.«arxiv-2405.04214».saintVenantMatrixB`,
  `Papers.«arxiv-2405.04214».IsSolutionLinearizedSaintVenant2D`:
  nonlinear, perturbed, and linearized Saint-Venant solution predicates and Jacobian matrices.
* `Papers.«arxiv-2405.04214».hasFDerivAt_saintVenantFluxF_lakeAtRest`,
  `Papers.«arxiv-2405.04214».hasFDerivAt_saintVenantFluxG_lakeAtRest`,
  `Papers.«arxiv-2405.04214».hasDistinctRealEigenvalues_saintVenantDir`:
  exact Fréchet Jacobian derivatives at `(h₀, 0, 0)` and all-direction strict hyperbolicity.
* `Papers.«arxiv-2405.04214».IsSolutionViscousSaintVenant2D`,
  `Papers.«arxiv-2405.04214».IsPeriodic2D`,
  `Papers.«arxiv-2405.04214».linearSaintVenantInit`,
  `Papers.«arxiv-2405.04214».nonlinearSaintVenantInit`:
  nonlinear viscous Saint-Venant PDE, spatial periodicity, and radial benchmark initial data.

## Source correspondence

* Equations `(2.1)`--`(2.4)` (2-D Saint-Venant system, perturbation, linearization):
  `IsSolutionSaintVenant2D`, `IsSolutionPerturbedSaintVenant2D`,
  `isSolutionPerturbedSaintVenant2D_iff_isSolutionSaintVenant2D`,
  `hasFDerivAt_saintVenantFluxF_lakeAtRest`, `hasFDerivAt_saintVenantFluxG_lakeAtRest`,
  `hasDistinctRealEigenvalues_saintVenantDir`.
* Section 4 (viscous nonlinear Saint-Venant equation and linear/nonlinear initial data):
  `IsSolutionViscousSaintVenant2D`, `IsPeriodic2D`, `linearSaintVenantInit`,
  `nonlinearSaintVenantInit`.

## Formalization notes

* In Section 4.2 (unnumbered display for the nonlinear viscous Saint-Venant equation), the symbol
  $\bm f(\bm U)_x$ is a typographical variant for $\bm f(\bm u)_x$; formalized consistently on the
  state vector $\bm u = (h, q, p)^\top$ in `IsSolutionViscousSaintVenant2D`.
-/

@[expose] public section

namespace Papers.arxiv_2405_04214

open Matrix Polynomial

/-! ### 2-D Saint-Venant shallow-water systems and Jacobian linearization -/

section SaintVenant2D

/-- Nonlinear $x$-flux $\bm f(\bm u) = (q, q^2 / h + \frac{g}{2}h^2, pq / h)^\top$ for the
2-D Saint-Venant system, where $\bm u = (h, q, p)^\top$. -/
noncomputable def saintVenantFluxF (g : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, (u 1) ^ 2 / (u 0) + (g / 2) * (u 0) ^ 2, (u 2) * (u 1) / (u 0)]

@[simp, grind =] lemma saintVenantFluxF_zero (g : ℝ) (u : Fin 3 → ℝ) :
    saintVenantFluxF g u 0 = u 1 := rfl
@[simp, grind =] lemma saintVenantFluxF_one (g : ℝ) (u : Fin 3 → ℝ) :
    saintVenantFluxF g u 1 = (u 1) ^ 2 / (u 0) + (g / 2) * (u 0) ^ 2 := rfl
@[simp, grind =] lemma saintVenantFluxF_two (g : ℝ) (u : Fin 3 → ℝ) :
    saintVenantFluxF g u 2 = (u 2) * (u 1) / (u 0) := rfl

/-- Nonlinear $y$-flux $\bm g(\bm u) = (p, pq / h, p^2 / h + \frac{g}{2}h^2)^\top$ for the
2-D Saint-Venant system, where $\bm u = (h, q, p)^\top$. -/
noncomputable def saintVenantFluxG (g : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 2, (u 2) * (u 1) / (u 0), (u 2) ^ 2 / (u 0) + (g / 2) * (u 0) ^ 2]

@[simp, grind =] lemma saintVenantFluxG_zero (g : ℝ) (u : Fin 3 → ℝ) :
    saintVenantFluxG g u 0 = u 2 := rfl
@[simp, grind =] lemma saintVenantFluxG_one (g : ℝ) (u : Fin 3 → ℝ) :
    saintVenantFluxG g u 1 = (u 2) * (u 1) / (u 0) := rfl
@[simp, grind =] lemma saintVenantFluxG_two (g : ℝ) (u : Fin 3 → ℝ) :
    saintVenantFluxG g u 2 = (u 2) ^ 2 / (u 0) + (g / 2) * (u 0) ^ 2 := rfl

/-- Lake-at-rest steady state $(h_0, 0, 0)^\top$ of the 2-D Saint-Venant system. -/
def lakeAtRest (h₀ : ℝ) : Fin 3 → ℝ := ![h₀, 0, 0]

@[simp, grind =] lemma lakeAtRest_zero (h₀ : ℝ) : lakeAtRest h₀ 0 = h₀ := rfl
@[simp, grind =] lemma lakeAtRest_one (h₀ : ℝ) : lakeAtRest h₀ 1 = 0 := rfl
@[simp, grind =] lemma lakeAtRest_two (h₀ : ℝ) : lakeAtRest h₀ 2 = 0 := rfl

/-- Classical solution predicate for the inviscid 2-D Saint-Venant system
$\bm u_t + \bm f(\bm u)_x + \bm g(\bm u)_y = \bm 0$ with strict positivity of water depth
$h > 0$ guarding division by $h$. -/
def IsSolutionSaintVenant2D (g : ℝ) (u : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) : Prop :=
  (∀ x y t, 0 < u x y t 0) ∧
  (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ saintVenantFluxF g (u ξ y t))) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ saintVenantFluxG g (u x η t))) ∧
  ∀ x y t, partialT2D u x y t +
    partialX2D (fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) x y t +
    partialY2D (fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) x y t = 0

@[simp, grind =]
lemma isSolutionSaintVenant2D_iff (g : ℝ) (u : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionSaintVenant2D g u ↔
      (∀ x y t, 0 < u x y t 0) ∧
      (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ saintVenantFluxF g (u ξ y t))) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ saintVenantFluxG g (u x η t))) ∧
      ∀ x y t, partialT2D u x y t +
        partialX2D (fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) x y t +
        partialY2D (fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) x y t = 0 := Iff.rfl

private lemma differentiable_saintVenantFluxF_comp (g : ℝ) {v : ℝ → (Fin 3 → ℝ)}
    (hv : Differentiable ℝ v) (h0 : ∀ s, v s 0 ≠ 0) :
    Differentiable ℝ (fun s ↦ saintVenantFluxF g (v s)) := by
  rw [differentiable_pi]
  have hc : ∀ i, Differentiable ℝ (fun s ↦ v s i) := fun i s ↦ (differentiableAt_pi.mp (hv s)) i
  intro i; fin_cases i
  · exact hc 1
  · exact (((hc 1).pow 2).div (hc 0) h0).add (((hc 0).pow 2).const_mul (g / 2))
  · exact ((hc 2).mul (hc 1)).div (hc 0) h0

private lemma differentiable_saintVenantFluxG_comp (g : ℝ) {v : ℝ → (Fin 3 → ℝ)}
    (hv : Differentiable ℝ v) (h0 : ∀ s, v s 0 ≠ 0) :
    Differentiable ℝ (fun s ↦ saintVenantFluxG g (v s)) := by
  rw [differentiable_pi]
  have hc : ∀ i, Differentiable ℝ (fun s ↦ v s i) := fun i s ↦ (differentiableAt_pi.mp (hv s)) i
  intro i; fin_cases i
  · exact hc 2
  · exact ((hc 2).mul (hc 1)).div (hc 0) h0
  · exact (((hc 2).pow 2).div (hc 0) h0).add (((hc 0).pow 2).const_mul (g / 2))

/-- Any constant positive-depth lake-at-rest state solves the inviscid 2-D Saint-Venant PDE. -/
theorem isSolutionSaintVenant2D_lakeAtRest (g : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    IsSolutionSaintVenant2D g (fun _ _ _ ↦ lakeAtRest h₀) := by
  refine ⟨fun _ _ _ ↦ hh₀, fun _ _ ↦ differentiable_const _, fun _ _ ↦ differentiable_const _,
    fun _ _ ↦ differentiable_const _, fun _ _ ↦ differentiable_const _,
    fun _ _ ↦ differentiable_const _, fun _ _ _ ↦ ?_⟩
  simp [partialT2D_def, partialX2D_def, partialY2D_def]

/-- Equivalence between `IsSolutionSaintVenant2D` and the componentwise shallow-water system. -/
theorem isSolutionSaintVenant2D_iff_components (g : ℝ) (u : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionSaintVenant2D g u ↔
      (∀ x y t, 0 < u x y t 0) ∧
      (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
      (∀ x y t, deriv (fun τ ↦ u x y τ 0) t + deriv (fun ξ ↦ u ξ y t 1) x +
          deriv (fun η ↦ u x η t 2) y = 0) ∧
      (∀ x y t, deriv (fun τ ↦ u x y τ 1) t +
          deriv (fun ξ ↦ (u ξ y t 1) ^ 2 / (u ξ y t 0) + (g / 2) * (u ξ y t 0) ^ 2) x +
          deriv (fun η ↦ (u x η t 2) * (u x η t 1) / (u x η t 0)) y = 0) ∧
      (∀ x y t, deriv (fun τ ↦ u x y τ 2) t +
          deriv (fun ξ ↦ (u ξ y t 2) * (u ξ y t 1) / (u ξ y t 0)) x +
          deriv (fun η ↦ (u x η t 2) ^ 2 / (u x η t 0) + (g / 2) * (u x η t 0) ^ 2) y = 0) := by
  constructor
  · rintro ⟨hpos, ht, hx, hy, hfx, hgy, hpde⟩
    refine ⟨hpos, ht, hx, hy, ?_, ?_, ?_⟩ <;> intro x y t
    · have hi := congr_fun (hpde x y t) 0
      rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
        partialX2D_apply (u := fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) (hfx y t x),
        partialY2D_apply (u := fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) (hgy x t y)] at hi
      simpa using hi
    · have hi := congr_fun (hpde x y t) 1
      rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
        partialX2D_apply (u := fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) (hfx y t x),
        partialY2D_apply (u := fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) (hgy x t y)] at hi
      simpa using hi
    · have hi := congr_fun (hpde x y t) 2
      rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
        partialX2D_apply (u := fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) (hfx y t x),
        partialY2D_apply (u := fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) (hgy x t y)] at hi
      simpa using hi
  · rintro ⟨hpos, ht, hx, hy, he0, he1, he2⟩
    have hfx : ∀ y t, Differentiable ℝ (fun ξ ↦ saintVenantFluxF g (u ξ y t)) := fun y t ↦
      differentiable_saintVenantFluxF_comp g (hx y t) (fun ξ ↦ (hpos ξ y t).ne')
    have hgy : ∀ x t, Differentiable ℝ (fun η ↦ saintVenantFluxG g (u x η t)) := fun x t ↦
      differentiable_saintVenantFluxG_comp g (hy x t) (fun η ↦ (hpos x η t).ne')
    refine ⟨hpos, ht, hx, hy, hfx, hgy, fun x y t ↦ ?_⟩
    ext i
    rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
      partialX2D_apply (u := fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) (hfx y t x),
      partialY2D_apply (u := fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) (hgy x t y)]
    fin_cases i
    · simpa using he0 x y t
    · simpa using he1 x y t
    · simpa using he2 x y t

/-- Componentwise classical solution predicate for the perturbed 2-D Saint-Venant system around
a constant water depth $h_0$. -/
def IsSolutionPerturbedSaintVenant2D (g h₀ : ℝ) (u' : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) : Prop :=
  (∀ x y t, 0 < h₀ + u' x y t 0) ∧
  (∀ x y, Differentiable ℝ (fun τ ↦ u' x y τ)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ u' ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ u' x η t)) ∧
  (∀ x y t, deriv (fun τ ↦ u' x y τ 0) t + deriv (fun ξ ↦ u' ξ y t 1) x +
      deriv (fun η ↦ u' x η t 2) y = 0) ∧
  (∀ x y t, deriv (fun τ ↦ u' x y τ 1) t +
      deriv (fun ξ ↦ (u' ξ y t 1) ^ 2 / (h₀ + u' ξ y t 0) +
        (g / 2) * (h₀ + u' ξ y t 0) ^ 2) x +
      deriv (fun η ↦ u' x η t 2 * u' x η t 1 / (h₀ + u' x η t 0)) y = 0) ∧
  (∀ x y t, deriv (fun τ ↦ u' x y τ 2) t +
      deriv (fun ξ ↦ u' ξ y t 2 * u' ξ y t 1 / (h₀ + u' ξ y t 0)) x +
      deriv (fun η ↦ (u' x η t 2) ^ 2 / (h₀ + u' x η t 0) +
        (g / 2) * (h₀ + u' x η t 0) ^ 2) y = 0)

@[simp, grind =]
lemma isSolutionPerturbedSaintVenant2D_iff (g h₀ : ℝ) (u' : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionPerturbedSaintVenant2D g h₀ u' ↔
      (∀ x y t, 0 < h₀ + u' x y t 0) ∧
      (∀ x y, Differentiable ℝ (fun τ ↦ u' x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u' ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u' x η t)) ∧
      (∀ x y t, deriv (fun τ ↦ u' x y τ 0) t + deriv (fun ξ ↦ u' ξ y t 1) x +
          deriv (fun η ↦ u' x η t 2) y = 0) ∧
      (∀ x y t, deriv (fun τ ↦ u' x y τ 1) t +
          deriv (fun ξ ↦ (u' ξ y t 1) ^ 2 / (h₀ + u' ξ y t 0) +
            (g / 2) * (h₀ + u' ξ y t 0) ^ 2) x +
          deriv (fun η ↦ u' x η t 2 * u' x η t 1 / (h₀ + u' x η t 0)) y = 0) ∧
      (∀ x y t, deriv (fun τ ↦ u' x y τ 2) t +
          deriv (fun ξ ↦ u' ξ y t 2 * u' ξ y t 1 / (h₀ + u' ξ y t 0)) x +
          deriv (fun η ↦ (u' x η t 2) ^ 2 / (h₀ + u' x η t 0) +
            (g / 2) * (h₀ + u' x η t 0) ^ 2) y = 0) := Iff.rfl

/-- Substituting $\bm u = (h_0, 0, 0)^\top + \bm u'$ yields an exact equivalence between the
perturbed Saint-Venant system and the nonlinear Saint-Venant system. -/
theorem isSolutionPerturbedSaintVenant2D_iff_isSolutionSaintVenant2D (g h₀ : ℝ)
    (u' : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionPerturbedSaintVenant2D g h₀ u' ↔
      IsSolutionSaintVenant2D g (fun x y t ↦ lakeAtRest h₀ + u' x y t) := by
  rw [isSolutionSaintVenant2D_iff_components, isSolutionPerturbedSaintVenant2D_iff]
  have hdiff_add : ∀ {f : ℝ → (Fin 3 → ℝ)},
      Differentiable ℝ (fun s ↦ lakeAtRest h₀ + f s) ↔ Differentiable ℝ f := fun {f} ↦
    ⟨fun h ↦ by simpa using h.const_sub (lakeAtRest h₀), fun h ↦ (differentiable_const _).add h⟩
  simp [hdiff_add, deriv_const_add]

/-- Advective Jacobian matrix $A$ of the linearized 2-D Saint-Venant system about depth $h_0$. -/
def saintVenantMatrixA (g h₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then g * h₀ else 0

@[simp, grind =]
lemma saintVenantMatrixA_apply (g h₀ : ℝ) (i j : Fin 3) :
    saintVenantMatrixA g h₀ i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then g * h₀ else 0 := rfl

@[simp, grind =]
lemma saintVenantMatrixA_mulVec (g h₀ : ℝ) (v : Fin 3 → ℝ) :
    saintVenantMatrixA g h₀ *ᵥ v = ![v 1, g * h₀ * v 0, 0] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct]

/-- Advective Jacobian matrix $B$ of the linearized 2-D Saint-Venant system about depth $h_0$. -/
def saintVenantMatrixB (g h₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then g * h₀ else 0

@[simp, grind =]
lemma saintVenantMatrixB_apply (g h₀ : ℝ) (i j : Fin 3) :
    saintVenantMatrixB g h₀ i j =
      if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then g * h₀ else 0 := rfl

@[simp, grind =]
lemma saintVenantMatrixB_mulVec (g h₀ : ℝ) (v : Fin 3 → ℝ) :
    saintVenantMatrixB g h₀ *ᵥ v = ![v 2, 0, g * h₀ * v 0] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct]

/-- Classical solution predicate for the inviscid 2-D linearized Saint-Venant system
$\bm u'_t + A\bm u'_x + B\bm u'_y = \bm 0$. -/
def IsSolutionLinearizedSaintVenant2D (g h₀ : ℝ) (u' : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) : Prop :=
  (∀ x y, Differentiable ℝ (fun τ ↦ u' x y τ)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ u' ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ u' x η t)) ∧
  ∀ x y t, partialT2D u' x y t +
    saintVenantMatrixA g h₀ *ᵥ partialX2D u' x y t +
    saintVenantMatrixB g h₀ *ᵥ partialY2D u' x y t = 0

@[simp, grind =]
lemma isSolutionLinearizedSaintVenant2D_iff (g h₀ : ℝ) (u' : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionLinearizedSaintVenant2D g h₀ u' ↔
      (∀ x y, Differentiable ℝ (fun τ ↦ u' x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u' ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u' x η t)) ∧
      ∀ x y t, partialT2D u' x y t +
        saintVenantMatrixA g h₀ *ᵥ partialX2D u' x y t +
        saintVenantMatrixB g h₀ *ᵥ partialY2D u' x y t = 0 := Iff.rfl

/-- Equivalence of the linearized Saint-Venant vector PDE with its three scalar equations
$h'_t + q'_x + p'_y = 0$, $q'_t + g h_0 h'_x = 0$, $p'_t + g h_0 h'_y = 0$. -/
theorem isSolutionLinearizedSaintVenant2D_iff_components (g h₀ : ℝ)
    (u' : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionLinearizedSaintVenant2D g h₀ u' ↔
      (∀ x y, Differentiable ℝ (fun τ ↦ u' x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u' ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u' x η t)) ∧
      (∀ x y t, deriv (fun τ ↦ u' x y τ 0) t + deriv (fun ξ ↦ u' ξ y t 1) x +
          deriv (fun η ↦ u' x η t 2) y = 0) ∧
      (∀ x y t, deriv (fun τ ↦ u' x y τ 1) t + g * h₀ * deriv (fun ξ ↦ u' ξ y t 0) x = 0) ∧
      (∀ x y t, deriv (fun τ ↦ u' x y τ 2) t + g * h₀ * deriv (fun η ↦ u' x η t 0) y = 0) := by
  constructor
  · rintro ⟨ht, hx, hy, hpde⟩
    refine ⟨ht, hx, hy, ?_, ?_, ?_⟩ <;> intro x y t
    · have hi := congr_fun (hpde x y t) 0
      rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
        saintVenantMatrixA_mulVec, saintVenantMatrixB_mulVec,
        partialX2D_apply (hx y t x) 1, partialY2D_apply (hy x t y) 2] at hi
      simpa using hi
    · have hi := congr_fun (hpde x y t) 1
      rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
        saintVenantMatrixA_mulVec, saintVenantMatrixB_mulVec,
        partialX2D_apply (hx y t x) 0] at hi
      simpa using hi
    · have hi := congr_fun (hpde x y t) 2
      rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
        saintVenantMatrixA_mulVec, saintVenantMatrixB_mulVec,
        partialY2D_apply (hy x t y) 0] at hi
      simpa using hi
  · rintro ⟨ht, hx, hy, h0, h1, h2⟩
    refine ⟨ht, hx, hy, fun x y t ↦ ?_⟩
    ext i
    rw [Pi.add_apply, Pi.add_apply, partialT2D_apply (ht x y t),
      saintVenantMatrixA_mulVec, saintVenantMatrixB_mulVec]
    fin_cases i
    · dsimp
      rw [partialX2D_apply (hx y t x) 1, partialY2D_apply (hy x t y) 2]
      simpa using h0 x y t
    · dsimp
      rw [partialX2D_apply (hx y t x) 0]
      simpa using h1 x y t
    · dsimp
      rw [partialY2D_apply (hy x t y) 0]
      simpa using h2 x y t

/-- A twice spatially differentiable field solves `IsSolutionConvectionDiffusion2D A B 0 0` if and
only if it solves the linearized Saint-Venant system `IsSolutionLinearizedSaintVenant2D`. -/
theorem isSolutionConvectionDiffusion2D_saintVenant_zero_iff (g h₀ : ℝ)
    (u' : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionConvectionDiffusion2D (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀) 0 0 u' ↔
      (∀ y t, Differentiable ℝ (fun ξ ↦ partialX2D u' ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ partialY2D u' x η t)) ∧
      IsSolutionLinearizedSaintVenant2D g h₀ u' := by
  simp only [isSolutionConvectionDiffusion2D_iff, isSolutionLinearizedSaintVenant2D_iff,
    zero_mulVec, add_zero]
  tauto

/-- The Fréchet derivative of the $x$-flux $\bm f(\bm u)$ at the lake-at-rest state
$\bm u_0 = (h_0, 0, 0)^\top$ ($h_0 \ne 0$) equals the linear operator induced by $A$. -/
theorem hasFDerivAt_saintVenantFluxF_lakeAtRest (g : ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) :
    HasFDerivAt (saintVenantFluxF g)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (saintVenantMatrixA g h₀)))
      (lakeAtRest h₀) := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hp : ∀ j : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ ↦ v j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (lakeAtRest h₀) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  have hinv : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (v 0)⁻¹)
      ((-(h₀ ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
      (lakeAtRest h₀) := by
    refine ((hasFDerivAt_inv hh₀).comp (lakeAtRest h₀) (hp 0)).congr_fderiv ?_
    ext v; simp [mul_comm]
  fin_cases i
  · refine (hp 1).congr_fderiv ?_
    ext v; simp
  · have hq2 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 1 ^ 2)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (lakeAtRest h₀) := by
      refine ((hp 1).pow 2).congr_fderiv ?_
      ext v; simp
    have hdiv : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 1 ^ 2 * (v 0)⁻¹)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (lakeAtRest h₀) := by
      refine (hq2.fun_mul hinv).congr_fderiv ?_
      ext v; simp
    have hgrav : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (g / 2) * v 0 ^ 2)
        ((g * h₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
        (lakeAtRest h₀) := by
      refine (((hp 0).pow 2).const_mul (g / 2)).congr_fderiv ?_
      ext v; simp; ring
    refine (hdiv.fun_add hgrav).congr_fderiv ?_
    ext v; simp
  · have hmul : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 2 * v 1)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (lakeAtRest h₀) := by
      refine ((hp 2).fun_mul (hp 1)).congr_fderiv ?_
      ext v; simp
    refine (hmul.fun_mul hinv).congr_fderiv ?_
    ext v; simp

/-- Explicit Fréchet derivative evaluation `fderiv` of $\bm f$ at `(h₀, 0, 0)`. -/
theorem fderiv_saintVenantFluxF_lakeAtRest (g : ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) :
    fderiv ℝ (saintVenantFluxF g) (lakeAtRest h₀) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (saintVenantMatrixA g h₀)) :=
  (hasFDerivAt_saintVenantFluxF_lakeAtRest g hh₀).fderiv

/-- The Fréchet derivative of the $y$-flux $\bm g(\bm u)$ at the lake-at-rest state
$\bm u_0 = (h_0, 0, 0)^\top$ ($h_0 \ne 0$) equals the linear operator induced by $B$. -/
theorem hasFDerivAt_saintVenantFluxG_lakeAtRest (g : ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) :
    HasFDerivAt (saintVenantFluxG g)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (saintVenantMatrixB g h₀)))
      (lakeAtRest h₀) := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hp : ∀ j : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ ↦ v j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (lakeAtRest h₀) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  have hinv : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (v 0)⁻¹)
      ((-(h₀ ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
      (lakeAtRest h₀) := by
    refine ((hasFDerivAt_inv hh₀).comp (lakeAtRest h₀) (hp 0)).congr_fderiv ?_
    ext v; simp [mul_comm]
  fin_cases i
  · refine (hp 2).congr_fderiv ?_
    ext v; simp
  · have hmul : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 2 * v 1)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (lakeAtRest h₀) := by
      refine ((hp 2).fun_mul (hp 1)).congr_fderiv ?_
      ext v; simp
    refine (hmul.fun_mul hinv).congr_fderiv ?_
    ext v; simp
  · have hp2 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 2 ^ 2)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (lakeAtRest h₀) := by
      refine ((hp 2).pow 2).congr_fderiv ?_
      ext v; simp
    have hdiv : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 2 ^ 2 * (v 0)⁻¹)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (lakeAtRest h₀) := by
      refine (hp2.fun_mul hinv).congr_fderiv ?_
      ext v; simp
    have hgrav : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (g / 2) * v 0 ^ 2)
        ((g * h₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
        (lakeAtRest h₀) := by
      refine (((hp 0).pow 2).const_mul (g / 2)).congr_fderiv ?_
      ext v; simp; ring
    refine (hdiv.fun_add hgrav).congr_fderiv ?_
    ext v; simp

/-- Explicit Fréchet derivative evaluation `fderiv` of $\bm g$ at `(h₀, 0, 0)`. -/
theorem fderiv_saintVenantFluxG_lakeAtRest (g : ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) :
    fderiv ℝ (saintVenantFluxG g) (lakeAtRest h₀) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (saintVenantMatrixB g h₀)) :=
  (hasFDerivAt_saintVenantFluxG_lakeAtRest g hh₀).fderiv

/-- Characteristic polynomial of any directional combination $n_x A + n_y B$ of the linearized
2-D Saint-Venant matrices. -/
theorem charpoly_saintVenantDir (g h₀ nx ny : ℝ) :
    (nx • saintVenantMatrixA g h₀ + ny • saintVenantMatrixB g h₀).charpoly =
      X * (X ^ 2 - C ((nx ^ 2 + ny ^ 2) * (g * h₀))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, saintVenantMatrixA_apply,
    saintVenantMatrixB_apply]
  norm_num [Fin.ext_iff]
  ring

/-- Characteristic polynomial of `saintVenantMatrixA g h₀`. -/
theorem charpoly_saintVenantMatrixA (g h₀ : ℝ) :
    (saintVenantMatrixA g h₀).charpoly = X * (X ^ 2 - C (g * h₀)) := by
  simpa using charpoly_saintVenantDir g h₀ 1 0

/-- Characteristic polynomial of `saintVenantMatrixB g h₀`. -/
theorem charpoly_saintVenantMatrixB (g h₀ : ℝ) :
    (saintVenantMatrixB g h₀).charpoly = X * (X ^ 2 - C (g * h₀)) := by
  simpa using charpoly_saintVenantDir g h₀ 0 1

/-- For $g > 0$ and $h_0 > 0$, the linearized 2-D Saint-Venant system is strictly hyperbolic in
every unit direction $(n_x, n_y)$ with $n_x^2 + n_y^2 = 1$, having distinct real eigenvalues
$-\sqrt{g h_0}, 0, \sqrt{g h_0}$. -/
theorem hasDistinctRealEigenvalues_saintVenantDir {g h₀ nx ny : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀)
    (hunit : nx ^ 2 + ny ^ 2 = 1) :
    HasDistinctRealEigenvalues (nx • saintVenantMatrixA g h₀ + ny • saintVenantMatrixB g h₀) := by
  rw [hasDistinctRealEigenvalues_iff_charpoly_eq_prod]
  let c : ℝ := Real.sqrt (g * h₀)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hg hh₀)
  have hc_sq : c ^ 2 = g * h₀ := Real.sq_sqrt (mul_pos hg hh₀).le
  refine ⟨![-c, 0, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · rw [charpoly_saintVenantDir, hunit, one_mul, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, C_0, sub_zero, C_neg]
    rw [← hc_sq, C_pow]
    ring

/-- Strict hyperbolicity of `saintVenantMatrixA g h₀` for $g > 0$ and $h_0 > 0$. -/
theorem hasDistinctRealEigenvalues_saintVenantMatrixA {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    HasDistinctRealEigenvalues (saintVenantMatrixA g h₀) := by
  simpa using hasDistinctRealEigenvalues_saintVenantDir hg hh₀ (nx := 1) (ny := 0) (by norm_num)

/-- Strict hyperbolicity of `saintVenantMatrixB g h₀` for $g > 0$ and $h_0 > 0$. -/
theorem hasDistinctRealEigenvalues_saintVenantMatrixB {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    HasDistinctRealEigenvalues (saintVenantMatrixB g h₀) := by
  simpa using hasDistinctRealEigenvalues_saintVenantDir hg hh₀ (nx := 0) (ny := 1) (by norm_num)

end SaintVenant2D

/-! ### Nonlinear viscous Saint-Venant PDE, periodicity, and benchmark initial data -/

section ViscousAndBenchmarks

/-- Classical solution predicate for the nonlinear viscous 2-D Saint-Venant system
$\bm u_t + \bm f(\bm u)_x + \bm g(\bm u)_y = C\bm u_{xx} + D\bm u_{yy}$ with strict positivity
$h > 0$. -/
def IsSolutionViscousSaintVenant2D (g : ℝ) (C D : Matrix (Fin 3) (Fin 3) ℝ)
    (u : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) : Prop :=
  (∀ x y t, 0 < u x y t 0) ∧
  (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ partialX2D u ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ partialY2D u x η t)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ saintVenantFluxF g (u ξ y t))) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ saintVenantFluxG g (u x η t))) ∧
  ∀ x y t, partialT2D u x y t +
      partialX2D (fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) x y t +
      partialY2D (fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) x y t =
    C *ᵥ partialXX2D u x y t + D *ᵥ partialYY2D u x y t

@[simp, grind =]
lemma isSolutionViscousSaintVenant2D_iff (g : ℝ) (C D : Matrix (Fin 3) (Fin 3) ℝ)
    (u : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsSolutionViscousSaintVenant2D g C D u ↔
      (∀ x y t, 0 < u x y t 0) ∧
      (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ partialX2D u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ partialY2D u x η t)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ saintVenantFluxF g (u ξ y t))) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ saintVenantFluxG g (u x η t))) ∧
      ∀ x y t, partialT2D u x y t +
          partialX2D (fun ξ η τ ↦ saintVenantFluxF g (u ξ η τ)) x y t +
          partialY2D (fun ξ η τ ↦ saintVenantFluxG g (u ξ η τ)) x y t =
        C *ᵥ partialXX2D u x y t + D *ᵥ partialYY2D u x y t := Iff.rfl

/-- Any constant positive-depth lake-at-rest state solves the viscous 2-D Saint-Venant PDE for
arbitrary viscosity matrices $C, D$. -/
theorem isSolutionViscousSaintVenant2D_lakeAtRest (g : ℝ) (C D : Matrix (Fin 3) (Fin 3) ℝ)
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    IsSolutionViscousSaintVenant2D g C D (fun _ _ _ ↦ lakeAtRest h₀) := by
  refine ⟨fun _ _ _ ↦ hh₀, fun _ _ ↦ differentiable_const _, fun _ _ ↦ differentiable_const _,
    fun _ _ ↦ differentiable_const _, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun _ _ ↦ differentiable_const _, fun _ _ ↦ differentiable_const _, fun _ _ _ ↦ ?_⟩
  · simp [partialX2D_def]
  · simp [partialY2D_def]
  · simp [partialT2D_def, partialX2D_def, partialY2D_def, partialXX2D_def, partialYY2D_def]

/-- Spatial $(L_x, L_y)$-periodicity predicate with strictly positive periods $L_x, L_y > 0$. -/
def IsPeriodic2D {α : Type*} (Lx Ly : ℝ) (u : ℝ → ℝ → ℝ → α) : Prop :=
  0 < Lx ∧ 0 < Ly ∧ ∀ x y t, u (x + Lx) y t = u x y t ∧ u x (y + Ly) t = u x y t

@[simp, grind =]
lemma isPeriodic2D_iff {α : Type*} (Lx Ly : ℝ) (u : ℝ → ℝ → ℝ → α) :
    IsPeriodic2D Lx Ly u ↔
      0 < Lx ∧ 0 < Ly ∧ ∀ x y t, u (x + Lx) y t = u x y t ∧ u x (y + Ly) t = u x y t := Iff.rfl

/-- Every constant field is $(L_x, L_y)$-periodic for all positive periods $L_x, L_y > 0$. -/
theorem isPeriodic2D_const {α : Type*} {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (c : α) :
    IsPeriodic2D Lx Ly (fun _ _ _ ↦ c) :=
  ⟨hLx, hLy, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- A 2-D plane wave with integer-wavelength commensurability $k_x L_x = 2\pi m$,
$k_y L_y = 2\pi n$ is $(L_x, L_y)$-periodic. -/
theorem isPeriodic2D_planeWave2D {N : ℕ} (uHat : Fin N → ℂ) {Lx Ly kx ky : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (m n : ℤ)
    (hx : kx * Lx = 2 * Real.pi * m) (hy : ky * Ly = 2 * Real.pi * n) (ω : ℂ) :
    IsPeriodic2D Lx Ly (planeWave2D uHat kx ky ω) := by
  refine ⟨hLx, hLy, fun x y t ↦ ⟨?_, ?_⟩⟩ <;> ext i <;> simp only [planeWave2D_apply]
  · have hxC : (kx : ℂ) * (Lx : ℂ) = (2 * Real.pi : ℂ) * (m : ℤ) := by exact_mod_cast hx
    have harg : ω * (t : ℂ) + Complex.I * ((kx : ℂ) * ((x + Lx : ℝ) : ℂ) + ky * y) =
        (ω * t + Complex.I * (kx * x + ky * y)) + (m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      calc ω * t + Complex.I * ((kx : ℂ) * ((x : ℂ) + Lx) + ky * y)
          = (ω * t + Complex.I * (kx * x + ky * y)) + Complex.I * ((kx : ℂ) * Lx) := by ring
        _ = (ω * t + Complex.I * (kx * x + ky * y)) +
              (m : ℤ) * (2 * Real.pi * Complex.I) := by rw [hxC]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hyC : (ky : ℂ) * (Ly : ℂ) = (2 * Real.pi : ℂ) * (n : ℤ) := by exact_mod_cast hy
    have harg : ω * (t : ℂ) + Complex.I * (kx * x + (ky : ℂ) * ((y + Ly : ℝ) : ℂ)) =
        (ω * t + Complex.I * (kx * x + ky * y)) + (n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      calc ω * t + Complex.I * (kx * x + (ky : ℂ) * ((y : ℂ) + Ly))
          = (ω * t + Complex.I * (kx * x + ky * y)) + Complex.I * ((ky : ℂ) * Ly) := by ring
        _ = (ω * t + Complex.I * (kx * x + ky * y)) +
              (n : ℤ) * (2 * Real.pi * Complex.I) := by rw [hyC]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Benchmark initial condition for the linear numerical experiments on $[-30, 30]^2$, perturbing
the steady state $(10^{-2}, 0, 0)^\top$ on the open unit disk. -/
noncomputable def linearSaintVenantInit (x y : ℝ) : Fin 3 → ℝ :=
  ![if x ^ 2 + y ^ 2 < 1 then
      (10 : ℝ) ^ (-2 : ℤ) * (1 + (1 / 40 : ℝ) * Real.exp (2 * (1 - x ^ 2 - y ^ 2)))
    else (10 : ℝ) ^ (-2 : ℤ), 0, 0]

@[simp, grind =]
lemma linearSaintVenantInit_zero (x y : ℝ) :
    linearSaintVenantInit x y 0 =
      if x ^ 2 + y ^ 2 < 1 then
        (10 : ℝ) ^ (-2 : ℤ) * (1 + (1 / 40 : ℝ) * Real.exp (2 * (1 - x ^ 2 - y ^ 2)))
      else (10 : ℝ) ^ (-2 : ℤ) := rfl

@[simp, grind =] lemma linearSaintVenantInit_one (x y : ℝ) : linearSaintVenantInit x y 1 = 0 := rfl
@[simp, grind =] lemma linearSaintVenantInit_two (x y : ℝ) : linearSaintVenantInit x y 2 = 0 := rfl

/-- Benchmark initial condition for the nonlinear viscous Saint-Venant numerical experiments on
$[-30, 30]^2$, perturbing the lake-at-rest state $(1, 0, 0)^\top$ on the open unit disk. -/
noncomputable def nonlinearSaintVenantInit (x y : ℝ) : Fin 3 → ℝ :=
  ![if x ^ 2 + y ^ 2 < 1 then
      1 + (1 / 4000 : ℝ) * Real.exp (2 * (1 - x ^ 2 - y ^ 2))
    else 1, 0, 0]

@[simp, grind =]
lemma nonlinearSaintVenantInit_zero (x y : ℝ) :
    nonlinearSaintVenantInit x y 0 =
      if x ^ 2 + y ^ 2 < 1 then
        1 + (1 / 4000 : ℝ) * Real.exp (2 * (1 - x ^ 2 - y ^ 2))
      else 1 := rfl

@[simp, grind =]
lemma nonlinearSaintVenantInit_one (x y : ℝ) : nonlinearSaintVenantInit x y 1 = 0 := rfl
@[simp, grind =]
lemma nonlinearSaintVenantInit_two (x y : ℝ) : nonlinearSaintVenantInit x y 2 = 0 := rfl

/-- Strict depth positivity of `linearSaintVenantInit` everywhere on $\mathbb R^2$. -/
theorem linearSaintVenantInit_depth_pos (x y : ℝ) : 0 < linearSaintVenantInit x y 0 := by
  rw [linearSaintVenantInit_zero]; split_ifs <;> positivity

/-- Strict depth positivity of `nonlinearSaintVenantInit` everywhere on $\mathbb R^2$. -/
theorem nonlinearSaintVenantInit_depth_pos (x y : ℝ) : 0 < nonlinearSaintVenantInit x y 0 := by
  rw [nonlinearSaintVenantInit_zero]; split_ifs <;> positivity

/-- Outside the open unit disk ($x^2 + y^2 \ge 1$), `linearSaintVenantInit` equals the constant
steady state $(10^{-2}, 0, 0)^\top$. -/
theorem linearSaintVenantInit_eq_steady_of_ge_one {x y : ℝ} (h : 1 ≤ x ^ 2 + y ^ 2) :
    linearSaintVenantInit x y = lakeAtRest ((10 : ℝ) ^ (-2 : ℤ)) := by
  ext i; fin_cases i <;> simp [not_lt.mpr h]

/-- Outside the open unit disk ($x^2 + y^2 \ge 1$), `nonlinearSaintVenantInit` equals the lake at
rest $(1, 0, 0)^\top$. -/
theorem nonlinearSaintVenantInit_eq_lakeAtRest_of_ge_one {x y : ℝ} (h : 1 ≤ x ^ 2 + y ^ 2) :
    nonlinearSaintVenantInit x y = lakeAtRest 1 := by
  ext i; fin_cases i <;> simp [not_lt.mpr h]

/-- The linear benchmark initial depth attains its strict global maximum at $(0, 0)$. -/
theorem linearSaintVenantInit_strict_max_at_zero {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    linearSaintVenantInit x y 0 < linearSaintVenantInit 0 0 0 := by
  have hr_pos : 0 < x ^ 2 + y ^ 2 := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
  simp only [linearSaintVenantInit_zero]
  have h0_lt : (0 : ℝ) ^ 2 + 0 ^ 2 < 1 := by norm_num
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (-2 : ℤ) := by positivity
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0_lt h]
  split_ifs with h1
  · have hexp : Real.exp (2 * (1 - x ^ 2 - y ^ 2)) < Real.exp (2 * (1 - 0 ^ 2 - 0 ^ 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    refine mul_lt_mul_of_pos_left ?_ h10
    linarith [mul_lt_mul_of_pos_left hexp (show (0 : ℝ) < 1 / 40 by norm_num)]
  · have hexp_pos : 0 < Real.exp (2 * (1 - (0 : ℝ) ^ 2 - 0 ^ 2)) := Real.exp_pos _
    conv_lhs => rw [← mul_one ((10 : ℝ) ^ (-2 : ℤ))]
    refine mul_lt_mul_of_pos_left ?_ h10
    linarith [mul_pos (show (0 : ℝ) < 1 / 40 by norm_num) hexp_pos]

/-- The nonlinear benchmark initial depth attains its strict global maximum at $(0, 0)$. -/
theorem nonlinearSaintVenantInit_strict_max_at_zero {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    nonlinearSaintVenantInit x y 0 < nonlinearSaintVenantInit 0 0 0 := by
  have hr_pos : 0 < x ^ 2 + y ^ 2 := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
  simp only [nonlinearSaintVenantInit_zero]
  have h0_lt : (0 : ℝ) ^ 2 + 0 ^ 2 < 1 := by norm_num
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0_lt h]
  split_ifs with h1
  · have hexp : Real.exp (2 * (1 - x ^ 2 - y ^ 2)) < Real.exp (2 * (1 - 0 ^ 2 - 0 ^ 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [mul_lt_mul_of_pos_left hexp (show (0 : ℝ) < 1 / 4000 by norm_num)]
  · have hexp_pos : 0 < Real.exp (2 * (1 - (0 : ℝ) ^ 2 - 0 ^ 2)) := Real.exp_pos _
    linarith [mul_pos (show (0 : ℝ) < 1 / 4000 by norm_num) hexp_pos]

/-- Radial symmetry of `linearSaintVenantInit`. -/
theorem linearSaintVenantInit_radial {x₁ y₁ x₂ y₂ : ℝ}
    (h : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2) :
    linearSaintVenantInit x₁ y₁ = linearSaintVenantInit x₂ y₂ := by
  ext i
  fin_cases i
  · change linearSaintVenantInit x₁ y₁ 0 = linearSaintVenantInit x₂ y₂ 0
    simp only [linearSaintVenantInit_zero]
    have heq : 1 - x₁ ^ 2 - y₁ ^ 2 = 1 - x₂ ^ 2 - y₂ ^ 2 := by linarith
    rw [h, heq]
  · simp
  · simp

/-- Radial symmetry of `nonlinearSaintVenantInit`. -/
theorem nonlinearSaintVenantInit_radial {x₁ y₁ x₂ y₂ : ℝ}
    (h : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2) :
    nonlinearSaintVenantInit x₁ y₁ = nonlinearSaintVenantInit x₂ y₂ := by
  ext i
  fin_cases i
  · change nonlinearSaintVenantInit x₁ y₁ 0 = nonlinearSaintVenantInit x₂ y₂ 0
    simp only [nonlinearSaintVenantInit_zero]
    have heq : 1 - x₁ ^ 2 - y₁ ^ 2 = 1 - x₂ ^ 2 - y₂ ^ 2 := by linarith
    rw [h, heq]
  · simp
  · simp

end ViscousAndBenchmarks

end Papers.arxiv_2405_04214
