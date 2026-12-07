module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v2), https://arxiv.org/abs/2408.11171v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Delay PDE Operators and Waveform Relaxation Definitions

This module formalizes the differential operators, inhomogeneous delay PDE model problems,
classical subdomain Dirichlet and Neumann initial-boundary value problem predicates, spatial
reflection symmetries, and Dirichlet-Neumann (DNWR) and Neumann-Neumann (NNWR) waveform
relaxation iteration predicates under standard Lean axioms for `arXiv:2408.11171v2`.

## Main declarations

* `spatialDeriv`, `spatialDeriv2`, `timeDeriv`, `timeDeriv2`, `boundarySpatialDeriv`:
  pointwise spatial, temporal, and subdomain-interior normal spatial derivatives on `ℝ → ℝ → ℝ`.
* `reflectAt`, `reflectOrigin`: spatial reflection operators across `x = L` and `x = 0`, together
  with unconditional derivative and one-sided normal derivative transformation laws.
* `parabolicDelayOp`, `hyperbolicDelayOp`, `neutralDelayOp`: linear partial differential operators
  with constant time delay `τ`, together with `IsParabolicDelayModelSol`,
  `IsHyperbolicDelayModelSol`, `IsNeutralDelayModelSol` and linearity error-reduction theorems.
* `IsParabolicDirichletLeftSol`, `IsParabolicDirichletRightSol`, `IsParabolicNeumannLeftSol`,
  `IsParabolicNeumannRightSol` (and hyperbolic counterparts): classical subdomain solution
  predicates with zero, scalar-multiple, and reflection transfer theorems.

## Source correspondence

* `templateArxiv.tex`:
  * Parabolic model and DNWR/NNWR equations: `\label{eq_1}`, and Section 2.2.
  * Hyperbolic model and DNWR/NNWR equations: `\label{eq_9}`, `\label{eq_15}`.
  * Neutral model operator and error reduction: `\label{eq:neut}`.

## Formalization notes

* In Section 2.2, Section 3.2, and Section 4.2, the printed
  display equations write `∂_x φ_i^k = ∂_x e_1^k - ∂_x e_2^k` (and `∂_x e_1^k - ∂_x e_1^k` in
  `\label{eq_24}`) for both `i = 1, 2`, whereas the Laplace-domain derivations in the proofs use
  the outward-normal transmission condition `-∂_x φ_2^k = ∂_x e_1^k - ∂_x e_2^k` on `Ω_2`. Both
  the outward-normal predicates (`IsParabolicNNWRSeq`, `IsHyperbolicNNWRSeq`, `IsNeutralNNWRSeq`)
  and the literal printed variants (`IsParabolicNNWRLiteralSeq`, `IsHyperbolicNNWRLiteralSeq`,
  `IsNeutralNNWRLiteralEq24Seq`, `IsNeutralNNWRUnorientedSeq`) are formalized in
  `WaveDefs.lean`.
-/

public section

namespace Papers.arxiv_2408_11171

open Set Filter Topology
open scoped Pointwise

/-! ### 1. Spacetime Calculus and Spatial Reflection Operators -/

/-- First spatial partial derivative `∂_x u(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def spatialDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ u y t) x

theorem spatialDeriv_def (u : ℝ → ℝ → ℝ) :
    spatialDeriv u = fun x t ↦ deriv (fun y ↦ u y t) x := by rfl

@[simp, grind =]
theorem spatialDeriv_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv u x t = deriv (fun y ↦ u y t) x := by rfl

/-- Second spatial partial derivative `∂_{xx} u(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def spatialDeriv2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ deriv (fun z ↦ u z t) y) x

theorem spatialDeriv2_def (u : ℝ → ℝ → ℝ) :
    spatialDeriv2 u = fun x t ↦ deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by rfl

@[simp, grind =]
theorem spatialDeriv2_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv2 u x t = deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by rfl

/-- First temporal partial derivative `∂_t u(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def timeDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ u x s) t

theorem timeDeriv_def (u : ℝ → ℝ → ℝ) :
    timeDeriv u = fun x t ↦ deriv (fun s ↦ u x s) t := by rfl

@[simp, grind =]
theorem timeDeriv_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv u x t = deriv (fun s ↦ u x s) t := by rfl

/-- Second temporal partial derivative `∂_{tt} u(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def timeDeriv2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun r ↦ u x r) s) t

theorem timeDeriv2_def (u : ℝ → ℝ → ℝ) :
    timeDeriv2 u = fun x t ↦ deriv (fun s ↦ deriv (fun r ↦ u x r) s) t := by rfl

@[simp, grind =]
theorem timeDeriv2_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv2 u x t = deriv (fun s ↦ deriv (fun r ↦ u x r) s) t := by rfl

/-- One-sided spatial derivative of `u` along a closed spatial subdomain `Ωbar` at `(x, t)`. -/
noncomputable def boundarySpatialDeriv (u : ℝ → ℝ → ℝ) (Ωbar : Set ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y ↦ u y t) Ωbar x

theorem boundarySpatialDeriv_def (u : ℝ → ℝ → ℝ) (Ωbar : Set ℝ) :
    boundarySpatialDeriv u Ωbar = fun x t ↦ derivWithin (fun y ↦ u y t) Ωbar x := by rfl

@[simp, grind =]
theorem boundarySpatialDeriv_apply (u : ℝ → ℝ → ℝ) (Ωbar : Set ℝ) (x t : ℝ) :
    boundarySpatialDeriv u Ωbar x t = derivWithin (fun y ↦ u y t) Ωbar x := by rfl

theorem spatialDeriv_zero (x t : ℝ) : spatialDeriv 0 x t = 0 := by simp
theorem spatialDeriv2_zero (x t : ℝ) : spatialDeriv2 0 x t = 0 := by simp
theorem timeDeriv_zero (x t : ℝ) : timeDeriv 0 x t = 0 := by simp
theorem timeDeriv2_zero (x t : ℝ) : timeDeriv2 0 x t = 0 := by simp

theorem boundarySpatialDeriv_zero (Ωbar : Set ℝ) (x t : ℝ) :
    boundarySpatialDeriv 0 Ωbar x t = 0 := by simp

theorem spatialDeriv_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv (fun x t ↦ -u x t) x t = -spatialDeriv u x t := by simp

theorem spatialDeriv2_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv2 (fun x t ↦ -u x t) x t = -spatialDeriv2 u x t := by simp

theorem timeDeriv_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv (fun x t ↦ -u x t) x t = -timeDeriv u x t := by simp

theorem timeDeriv2_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv2 (fun x t ↦ -u x t) x t = -timeDeriv2 u x t := by simp

theorem boundarySpatialDeriv_neg (u : ℝ → ℝ → ℝ) (Ωbar : Set ℝ) (x t : ℝ) :
    boundarySpatialDeriv (fun x t ↦ -u x t) Ωbar x t = -boundarySpatialDeriv u Ωbar x t := by
  simp only [boundarySpatialDeriv_apply]; exact derivWithin.neg (f := fun y ↦ u y t)

theorem spatialDeriv_const_mul (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv (fun x t ↦ α * u x t) x t = α * spatialDeriv u x t := by
  simp [deriv_const_mul_field]

theorem spatialDeriv2_const_mul (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv2 (fun x t ↦ α * u x t) x t = α * spatialDeriv2 u x t := by
  simp [deriv_const_mul_field]

theorem timeDeriv_const_mul (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv (fun x t ↦ α * u x t) x t = α * timeDeriv u x t := by
  simp [deriv_const_mul_field]

theorem timeDeriv2_const_mul (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv2 (fun x t ↦ α * u x t) x t = α * timeDeriv2 u x t := by
  simp [deriv_const_mul_field]

theorem boundarySpatialDeriv_const_mul (α : ℝ) (u : ℝ → ℝ → ℝ) (Ωbar : Set ℝ) (x t : ℝ) :
    boundarySpatialDeriv (fun x t ↦ α * u x t) Ωbar x t =
      α * boundarySpatialDeriv u Ωbar x t := by
  simp [derivWithin_const_mul_field]

theorem spatialDeriv_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (hv : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    spatialDeriv (fun x t ↦ u x t + v x t) x t = spatialDeriv u x t + spatialDeriv v x t := by
  simp only [spatialDeriv_apply]; exact (hu.hasDerivAt.add hv.hasDerivAt).deriv

theorem spatialDeriv_sub {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (hv : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    spatialDeriv (fun x t ↦ u x t - v x t) x t = spatialDeriv u x t - spatialDeriv v x t := by
  simp only [spatialDeriv_apply]; exact (hu.hasDerivAt.sub hv.hasDerivAt).deriv

theorem timeDeriv_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t) (hv : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    timeDeriv (fun x t ↦ u x t + v x t) x t = timeDeriv u x t + timeDeriv v x t := by
  simp only [timeDeriv_apply]; exact (hu.hasDerivAt.add hv.hasDerivAt).deriv

theorem timeDeriv_sub {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t) (hv : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    timeDeriv (fun x t ↦ u x t - v x t) x t = timeDeriv u x t - timeDeriv v x t := by
  simp only [timeDeriv_apply]; exact (hu.hasDerivAt.sub hv.hasDerivAt).deriv

theorem boundarySpatialDeriv_add {u v : ℝ → ℝ → ℝ} {Ωbar : Set ℝ} {x t : ℝ}
    (hΩ : UniqueDiffWithinAt ℝ Ωbar x)
    (hu : DifferentiableWithinAt ℝ (fun y ↦ u y t) Ωbar x)
    (hv : DifferentiableWithinAt ℝ (fun y ↦ v y t) Ωbar x) :
    boundarySpatialDeriv (fun x t ↦ u x t + v x t) Ωbar x t =
      boundarySpatialDeriv u Ωbar x t + boundarySpatialDeriv v Ωbar x t :=
  (hu.hasDerivWithinAt.add hv.hasDerivWithinAt).derivWithin hΩ

theorem boundarySpatialDeriv_sub {u v : ℝ → ℝ → ℝ} {Ωbar : Set ℝ} {x t : ℝ}
    (hΩ : UniqueDiffWithinAt ℝ Ωbar x)
    (hu : DifferentiableWithinAt ℝ (fun y ↦ u y t) Ωbar x)
    (hv : DifferentiableWithinAt ℝ (fun y ↦ v y t) Ωbar x) :
    boundarySpatialDeriv (fun x t ↦ u x t - v x t) Ωbar x t =
      boundarySpatialDeriv u Ωbar x t - boundarySpatialDeriv v Ωbar x t :=
  (hu.hasDerivWithinAt.sub hv.hasDerivWithinAt).derivWithin hΩ

theorem spatialDeriv2_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hv₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z t) y)
    (hu₂ : DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x)
    (hv₂ : DifferentiableAt ℝ (deriv (fun z ↦ v z t)) x) :
    spatialDeriv2 (fun x t ↦ u x t + v x t) x t = spatialDeriv2 u x t + spatialDeriv2 v x t := by
  simp only [spatialDeriv2_apply]
  have hfg : (fun y ↦ deriv (fun z ↦ u z t + v z t) y) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ u z t) y + deriv (fun z ↦ v z t) y :=
    (hu₁.and hv₁).mono fun y hy ↦ (hy.1.hasDerivAt.add hy.2.hasDerivAt).deriv
  rw [hfg.deriv_eq]; exact (hu₂.hasDerivAt.add hv₂.hasDerivAt).deriv

theorem spatialDeriv2_sub {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hv₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z t) y)
    (hu₂ : DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x)
    (hv₂ : DifferentiableAt ℝ (deriv (fun z ↦ v z t)) x) :
    spatialDeriv2 (fun x t ↦ u x t - v x t) x t = spatialDeriv2 u x t - spatialDeriv2 v x t := by
  simp only [spatialDeriv2_apply]
  have hfg : (fun y ↦ deriv (fun z ↦ u z t - v z t) y) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ u z t) y - deriv (fun z ↦ v z t) y :=
    (hu₁.and hv₁).mono fun y hy ↦ (hy.1.hasDerivAt.sub hy.2.hasDerivAt).deriv
  rw [hfg.deriv_eq]; exact (hu₂.hasDerivAt.sub hv₂.hasDerivAt).deriv

theorem timeDeriv2_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ u x r) s)
    (hv₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ v x r) s)
    (hu₂ : DifferentiableAt ℝ (deriv (fun r ↦ u x r)) t)
    (hv₂ : DifferentiableAt ℝ (deriv (fun r ↦ v x r)) t) :
    timeDeriv2 (fun x t ↦ u x t + v x t) x t = timeDeriv2 u x t + timeDeriv2 v x t := by
  simp only [timeDeriv2_apply]
  have hfg : (fun s ↦ deriv (fun r ↦ u x r + v x r) s) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun r ↦ u x r) s + deriv (fun r ↦ v x r) s :=
    (hu₁.and hv₁).mono fun s hs ↦ (hs.1.hasDerivAt.add hs.2.hasDerivAt).deriv
  rw [hfg.deriv_eq]; exact (hu₂.hasDerivAt.add hv₂.hasDerivAt).deriv

theorem timeDeriv2_sub {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ u x r) s)
    (hv₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ v x r) s)
    (hu₂ : DifferentiableAt ℝ (deriv (fun r ↦ u x r)) t)
    (hv₂ : DifferentiableAt ℝ (deriv (fun r ↦ v x r)) t) :
    timeDeriv2 (fun x t ↦ u x t - v x t) x t = timeDeriv2 u x t - timeDeriv2 v x t := by
  simp only [timeDeriv2_apply]
  have hfg : (fun s ↦ deriv (fun r ↦ u x r - v x r) s) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun r ↦ u x r) s - deriv (fun r ↦ v x r) s :=
    (hu₁.and hv₁).mono fun s hs ↦ (hs.1.hasDerivAt.sub hs.2.hasDerivAt).deriv
  rw [hfg.deriv_eq]; exact (hu₂.hasDerivAt.sub hv₂.hasDerivAt).deriv

/-- Spatial reflection across `x = L`, sending `(x, t)` to `u(2L - x, t)`. -/
def reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := u (2 * L - x) t

theorem reflectAt_def (L : ℝ) (u : ℝ → ℝ → ℝ) :
    reflectAt L u = fun x t ↦ u (2 * L - x) t := by rfl

@[simp, grind =]
theorem reflectAt_apply (L : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    reflectAt L u x t = u (2 * L - x) t := by rfl

/-- Spatial reflection across the origin `x = 0`, sending `(x, t)` to `u(-x, t)`. -/
def reflectOrigin (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := u (-x) t

theorem reflectOrigin_def (u : ℝ → ℝ → ℝ) : reflectOrigin u = fun x t ↦ u (-x) t := by rfl

@[simp, grind =]
theorem reflectOrigin_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : reflectOrigin u x t = u (-x) t := by rfl

theorem reflectAt_zero (u : ℝ → ℝ → ℝ) : reflectAt 0 u = reflectOrigin u := by ext x t; simp
theorem reflectAt_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) : reflectAt L (reflectAt L u) = u := by
  ext x t; simp

theorem reflectOrigin_reflectOrigin (u : ℝ → ℝ → ℝ) : reflectOrigin (reflectOrigin u) = u := by
  ext x t; simp

theorem spatialDeriv_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv (reflectAt L u) x t = -spatialDeriv u (2 * L - x) t := by
  simp only [spatialDeriv_apply, reflectAt_apply]
  exact deriv_comp_const_sub (fun y ↦ u y t) (2 * L) x

theorem spatialDeriv2_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv2 (reflectAt L u) x t = spatialDeriv2 u (2 * L - x) t := by
  simp only [spatialDeriv2_apply, reflectAt_apply]
  have h₁ : (fun y ↦ deriv (fun z ↦ u (2 * L - z) t) y) =
      fun y ↦ -deriv (fun z ↦ u z t) (2 * L - y) := by
    ext y; exact deriv_comp_const_sub (fun z ↦ u z t) (2 * L) y
  simp [h₁, deriv_comp_const_sub]

theorem timeDeriv_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv (reflectAt L u) x t = timeDeriv u (2 * L - x) t := by rfl

theorem timeDeriv2_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv2 (reflectAt L u) x t = timeDeriv2 u (2 * L - x) t := by rfl

theorem spatialDeriv_reflectOrigin (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv (reflectOrigin u) x t = -spatialDeriv u (-x) t := by
  simp only [spatialDeriv_apply, reflectOrigin_apply]; exact deriv_comp_neg (fun y ↦ u y t) x

theorem spatialDeriv2_reflectOrigin (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialDeriv2 (reflectOrigin u) x t = spatialDeriv2 u (-x) t := by
  rw [← reflectAt_zero, spatialDeriv2_reflectAt]; simp

theorem timeDeriv_reflectOrigin (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv (reflectOrigin u) x t = timeDeriv u (-x) t := by rfl

theorem timeDeriv2_reflectOrigin (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv2 (reflectOrigin u) x t = timeDeriv2 u (-x) t := by rfl

theorem differentiableWithinAt_Ici_reflectAt {L t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Iic L) L) :
    DifferentiableWithinAt ℝ (fun y ↦ reflectAt L u y t) (Ici L) L := by
  have hsub : 2 * L - L = L := by ring
  have hu' : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Iic L) (2 * L - L) := hsub.symm ▸ hu
  exact hu'.comp L ((differentiableAt_const (2 * L)).sub differentiableAt_id).differentiableWithinAt
    (fun y hy ↦ by simp only [mem_Ici, mem_Iic] at hy ⊢; linarith)

theorem differentiableWithinAt_Iic_reflectAt {L t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Ici L) L) :
    DifferentiableWithinAt ℝ (fun y ↦ reflectAt L u y t) (Iic L) L := by
  have hsub : 2 * L - L = L := by ring
  have hu' : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Ici L) (2 * L - L) := hsub.symm ▸ hu
  exact hu'.comp L ((differentiableAt_const (2 * L)).sub differentiableAt_id).differentiableWithinAt
    (fun y hy ↦ by simp only [mem_Ici, mem_Iic] at hy ⊢; linarith)

theorem boundarySpatialDeriv_Ici_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySpatialDeriv (reflectAt L u) (Ici L) L t = -boundarySpatialDeriv u (Iic L) L t := by
  simp only [boundarySpatialDeriv_apply, reflectAt_apply]
  have hset : (2 * L) +ᵥ -(Ici L) = Iic L := by
    ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  have hpt : 2 * L - L = L := by ring
  rw [derivWithin_comp_const_sub (fun y ↦ u y t) (2 * L) (Ici L) L, hset, hpt]

theorem boundarySpatialDeriv_Ici_neg_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySpatialDeriv (fun x t ↦ -reflectAt L u x t) (Ici L) L t =
      boundarySpatialDeriv u (Iic L) L t := by
  rw [boundarySpatialDeriv_neg, boundarySpatialDeriv_Ici_reflectAt, neg_neg]

theorem boundarySpatialDeriv_Iic_reflectAt (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySpatialDeriv (reflectAt L u) (Iic L) L t = -boundarySpatialDeriv u (Ici L) L t := by
  simp only [boundarySpatialDeriv_apply, reflectAt_apply]
  have hset : (2 * L) +ᵥ -(Iic L) = Ici L := by
    ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  have hpt : 2 * L - L = L := by ring
  rw [derivWithin_comp_const_sub (fun y ↦ u y t) (2 * L) (Iic L) L, hset, hpt]

theorem differentiableWithinAt_Icc_right_reflectOrigin {a t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Icc (-a) 0) 0) :
    DifferentiableWithinAt ℝ (fun y ↦ reflectOrigin u y t) (Icc 0 a) 0 := by
  have hu' : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Icc (-a) 0) (-0) := by simpa using hu
  exact hu'.comp 0 differentiableAt_id.neg.differentiableWithinAt
    (fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)

theorem differentiableWithinAt_Icc_left_reflectOrigin {a t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Icc 0 a) 0) :
    DifferentiableWithinAt ℝ (fun y ↦ reflectOrigin u y t) (Icc (-a) 0) 0 := by
  have hu' : DifferentiableWithinAt ℝ (fun y ↦ u y t) (Icc 0 a) (-0) := by simpa using hu
  exact hu'.comp 0 differentiableAt_id.neg.differentiableWithinAt
    (fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)

theorem boundarySpatialDeriv_Icc_right_reflectOrigin (a : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySpatialDeriv (reflectOrigin u) (Icc 0 a) 0 t =
      -boundarySpatialDeriv u (Icc (-a) 0) 0 t := by
  simp only [boundarySpatialDeriv_apply, reflectOrigin_apply]
  rw [derivWithin_comp_neg (fun y ↦ u y t) (Icc 0 a) 0, show -(Icc (0 : ℝ) a) = Icc (-a) 0 by simp,
    neg_zero]

theorem boundarySpatialDeriv_Icc_right_neg_reflectOrigin (a : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySpatialDeriv (fun x t ↦ -reflectOrigin u x t) (Icc 0 a) 0 t =
      boundarySpatialDeriv u (Icc (-a) 0) 0 t := by
  rw [boundarySpatialDeriv_neg, boundarySpatialDeriv_Icc_right_reflectOrigin, neg_neg]

theorem boundarySpatialDeriv_Icc_left_reflectOrigin (a : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySpatialDeriv (reflectOrigin u) (Icc (-a) 0) 0 t =
      -boundarySpatialDeriv u (Icc 0 a) 0 t := by
  simp only [boundarySpatialDeriv_apply, reflectOrigin_apply]
  have hset : -(Icc (-a) (0 : ℝ)) = Icc 0 a := by simp
  rw [derivWithin_comp_neg (fun y ↦ u y t) (Icc (-a) 0) 0, hset, neg_zero]

theorem boundarySpatialDeriv_Icc_left_neg_reflectOrigin (a : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    boundarySpatialDeriv (fun x t ↦ -reflectOrigin u x t) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv u (Icc 0 a) 0 t := by
  rw [boundarySpatialDeriv_neg, boundarySpatialDeriv_Icc_left_reflectOrigin, neg_neg]

/-! ### 2. Delay PDE Differential Operators and Error Reduction -/

/-- Parabolic reaction-diffusion differential operator with constant time delay `τ`:
`∂_t u(x, t) - υ² ∂_{xx} u(x, t) + a₁ u(x, t) + a₂ u(x, t - τ)`. -/
noncomputable def parabolicDelayOp (υ a₁ a₂ τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t - υ ^ 2 * spatialDeriv2 u x t + a₁ * u x t + a₂ * u x (t - τ)

theorem parabolicDelayOp_def (υ a₁ a₂ τ : ℝ) (u : ℝ → ℝ → ℝ) :
    parabolicDelayOp υ a₁ a₂ τ u = fun x t ↦
      timeDeriv u x t - υ ^ 2 * spatialDeriv2 u x t + a₁ * u x t + a₂ * u x (t - τ) := by rfl

@[simp, grind =]
theorem parabolicDelayOp_apply (υ a₁ a₂ τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicDelayOp υ a₁ a₂ τ u x t =
      timeDeriv u x t - υ ^ 2 * spatialDeriv2 u x t + a₁ * u x t + a₂ * u x (t - τ) := by rfl

/-- Hyperbolic wave-type differential operator with constant time delay `τ`:
`∂_{tt} u(x, t) - c² ∂_{xx} u(x, t) - lam · u(x, t - τ)`. -/
noncomputable def hyperbolicDelayOp (c lam τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv2 u x t - c ^ 2 * spatialDeriv2 u x t - lam * u x (t - τ)

theorem hyperbolicDelayOp_def (c lam τ : ℝ) (u : ℝ → ℝ → ℝ) :
    hyperbolicDelayOp c lam τ u = fun x t ↦
      timeDeriv2 u x t - c ^ 2 * spatialDeriv2 u x t - lam * u x (t - τ) := by rfl

@[simp, grind =]
theorem hyperbolicDelayOp_apply (c lam τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    hyperbolicDelayOp c lam τ u x t =
      timeDeriv2 u x t - c ^ 2 * spatialDeriv2 u x t - lam * u x (t - τ) := by rfl

/-- Neutral partial differential operator with constant time delay `τ`:
`∂_t u(x, t) - μ² ∂_{xx} u(x, t) - μ² c² ∂_{xx} u(x, t - τ) - r u(x, t) - d u(x, t - τ)`. -/
noncomputable def neutralDelayOp (μ c r d τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t - μ ^ 2 * spatialDeriv2 u x t - μ ^ 2 * c ^ 2 * spatialDeriv2 u x (t - τ) -
    r * u x t - d * u x (t - τ)

theorem neutralDelayOp_def (μ c r d τ : ℝ) (u : ℝ → ℝ → ℝ) :
    neutralDelayOp μ c r d τ u = fun x t ↦
      timeDeriv u x t - μ ^ 2 * spatialDeriv2 u x t - μ ^ 2 * c ^ 2 * spatialDeriv2 u x (t - τ) -
        r * u x t - d * u x (t - τ) := by rfl

@[simp, grind =]
theorem neutralDelayOp_apply (μ c r d τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    neutralDelayOp μ c r d τ u x t =
      timeDeriv u x t - μ ^ 2 * spatialDeriv2 u x t - μ ^ 2 * c ^ 2 * spatialDeriv2 u x (t - τ) -
        r * u x t - d * u x (t - τ) := by rfl

theorem parabolicDelayOp_zero (υ a₁ a₂ τ x t : ℝ) : parabolicDelayOp υ a₁ a₂ τ 0 x t = 0 := by simp

theorem parabolicDelayOp_neg (υ a₁ a₂ τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicDelayOp υ a₁ a₂ τ (fun x t ↦ -u x t) x t = -parabolicDelayOp υ a₁ a₂ τ u x t := by
  simp only [parabolicDelayOp_apply, timeDeriv_neg, spatialDeriv2_neg]; ring

theorem parabolicDelayOp_const_mul (υ a₁ a₂ τ α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicDelayOp υ a₁ a₂ τ (fun x t ↦ α * u x t) x t =
      α * parabolicDelayOp υ a₁ a₂ τ u x t := by
  simp only [parabolicDelayOp_apply, timeDeriv_const_mul, spatialDeriv2_const_mul]; ring

theorem parabolicDelayOp_sub {υ a₁ a₂ τ : ℝ} {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u x s) t) (hvt : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hux₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hvx₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z t) y)
    (hux₂ : DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x)
    (hvx₂ : DifferentiableAt ℝ (deriv (fun z ↦ v z t)) x) :
    parabolicDelayOp υ a₁ a₂ τ (fun x t ↦ u x t - v x t) x t =
      parabolicDelayOp υ a₁ a₂ τ u x t - parabolicDelayOp υ a₁ a₂ τ v x t := by
  simp only [parabolicDelayOp_apply, timeDeriv_sub hut hvt, spatialDeriv2_sub hux₁ hvx₁ hux₂ hvx₂]
  ring

theorem parabolicDelayOp_reflectAt (υ a₁ a₂ τ L : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicDelayOp υ a₁ a₂ τ (reflectAt L u) x t =
      parabolicDelayOp υ a₁ a₂ τ u (2 * L - x) t := by
  simp only [parabolicDelayOp_apply, timeDeriv_reflectAt, spatialDeriv2_reflectAt, reflectAt_apply]

theorem hyperbolicDelayOp_zero (c lam τ x t : ℝ) : hyperbolicDelayOp c lam τ 0 x t = 0 := by simp

theorem hyperbolicDelayOp_neg (c lam τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    hyperbolicDelayOp c lam τ (fun x t ↦ -u x t) x t = -hyperbolicDelayOp c lam τ u x t := by
  simp only [hyperbolicDelayOp_apply, timeDeriv2_neg, spatialDeriv2_neg]; ring

theorem hyperbolicDelayOp_const_mul (c lam τ α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    hyperbolicDelayOp c lam τ (fun x t ↦ α * u x t) x t =
      α * hyperbolicDelayOp c lam τ u x t := by
  simp only [hyperbolicDelayOp_apply, timeDeriv2_const_mul, spatialDeriv2_const_mul]; ring

theorem hyperbolicDelayOp_sub {c lam τ : ℝ} {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hut₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ u x r) s)
    (hvt₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ v x r) s)
    (hut₂ : DifferentiableAt ℝ (deriv (fun r ↦ u x r)) t)
    (hvt₂ : DifferentiableAt ℝ (deriv (fun r ↦ v x r)) t)
    (hux₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hvx₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z t) y)
    (hux₂ : DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x)
    (hvx₂ : DifferentiableAt ℝ (deriv (fun z ↦ v z t)) x) :
    hyperbolicDelayOp c lam τ (fun x t ↦ u x t - v x t) x t =
      hyperbolicDelayOp c lam τ u x t - hyperbolicDelayOp c lam τ v x t := by
  simp only [hyperbolicDelayOp_apply, timeDeriv2_sub hut₁ hvt₁ hut₂ hvt₂,
    spatialDeriv2_sub hux₁ hvx₁ hux₂ hvx₂]; ring

theorem hyperbolicDelayOp_reflectOrigin (c lam τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    hyperbolicDelayOp c lam τ (reflectOrigin u) x t = hyperbolicDelayOp c lam τ u (-x) t := by
  simp only [hyperbolicDelayOp_apply, timeDeriv2_reflectOrigin, spatialDeriv2_reflectOrigin,
    reflectOrigin_apply]

theorem neutralDelayOp_zero (μ c r d τ x t : ℝ) : neutralDelayOp μ c r d τ 0 x t = 0 := by simp

theorem neutralDelayOp_neg (μ c r d τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    neutralDelayOp μ c r d τ (fun x t ↦ -u x t) x t = -neutralDelayOp μ c r d τ u x t := by
  simp only [neutralDelayOp_apply, timeDeriv_neg, spatialDeriv2_neg]; ring

theorem neutralDelayOp_const_mul (μ c r d τ α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    neutralDelayOp μ c r d τ (fun x t ↦ α * u x t) x t =
      α * neutralDelayOp μ c r d τ u x t := by
  simp only [neutralDelayOp_apply, timeDeriv_const_mul, spatialDeriv2_const_mul]; ring

theorem neutralDelayOp_sub {μ c r d τ : ℝ} {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hut : DifferentiableAt ℝ (fun s ↦ u x s) t) (hvt : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hux₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hvx₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z t) y)
    (hux₂ : DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x)
    (hvx₂ : DifferentiableAt ℝ (deriv (fun z ↦ v z t)) x)
    (hud₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z (t - τ)) y)
    (hvd₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ v z (t - τ)) y)
    (hud₂ : DifferentiableAt ℝ (deriv (fun z ↦ u z (t - τ))) x)
    (hvd₂ : DifferentiableAt ℝ (deriv (fun z ↦ v z (t - τ))) x) :
    neutralDelayOp μ c r d τ (fun x t ↦ u x t - v x t) x t =
      neutralDelayOp μ c r d τ u x t - neutralDelayOp μ c r d τ v x t := by
  simp only [neutralDelayOp_apply, timeDeriv_sub hut hvt,
    spatialDeriv2_sub hux₁ hvx₁ hux₂ hvx₂, spatialDeriv2_sub hud₁ hvd₁ hud₂ hvd₂]; ring

theorem neutralDelayOp_reflectOrigin (μ c r d τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    neutralDelayOp μ c r d τ (reflectOrigin u) x t = neutralDelayOp μ c r d τ u (-x) t := by
  simp only [neutralDelayOp_apply, timeDeriv_reflectOrigin, spatialDeriv2_reflectOrigin,
    reflectOrigin_apply]

/-- Classical solution predicate for the full-line inhomogeneous parabolic delay PDE with source
`f`, history `u₀` on `ℝ × [-τ, 0]`, and uniform spatial decay as `x → ±∞`. -/
def IsParabolicDelayModelSol (υ a₁ a₂ τ T : ℝ) (f u₀ u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ Ico (-τ) T) ∧
  (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
  (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
  (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
  (∀ x : ℝ, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ u x t = f x t) ∧
  (∀ x : ℝ, ∀ t ∈ Icc (-τ) 0, u x t = u₀ x t) ∧
  (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u x t) 0 atBot (Icc 0 t₁)) ∧
  (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u x t) 0 atTop (Icc 0 t₁))

theorem isParabolicDelayModelSol_def (υ a₁ a₂ τ T : ℝ) (f u₀ u : ℝ → ℝ → ℝ) :
    IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u =
      (ContinuousOn (Function.uncurry u) (univ ×ˢ Ico (-τ) T) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ u x t = f x t) ∧
      (∀ x : ℝ, ∀ t ∈ Icc (-τ) 0, u x t = u₀ x t) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u x t) 0 atBot (Icc 0 t₁)) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u x t) 0 atTop (Icc 0 t₁))) := by rfl

@[simp, grind =]
theorem isParabolicDelayModelSol_iff (υ a₁ a₂ τ T : ℝ) (f u₀ u : ℝ → ℝ → ℝ) :
    IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u ↔
      ContinuousOn (Function.uncurry u) (univ ×ˢ Ico (-τ) T) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ u x t = f x t) ∧
      (∀ x : ℝ, ∀ t ∈ Icc (-τ) 0, u x t = u₀ x t) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u x t) 0 atBot (Icc 0 t₁)) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ u x t) 0 atTop (Icc 0 t₁)) := by rfl

private theorem tendstoUniformlyOn_sub_zero {p : Filter ℝ} {s : Set ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : TendstoUniformlyOn (fun x t ↦ u₁ x t) 0 p s)
    (h₂ : TendstoUniformlyOn (fun x t ↦ u₂ x t) 0 p s) :
    TendstoUniformlyOn (fun x t ↦ u₁ x t - u₂ x t) 0 p s := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with x hx₁ hx₂ t ht
  have d₁ := hx₁ t ht
  have d₂ := hx₂ t ht
  simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at d₁ d₂ ⊢
  calc |u₁ x t - u₂ x t| ≤ |u₁ x t| + |u₂ x t| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add d₁ d₂
    _ = ε := add_halves ε

/-- Error-reduction theorem for the parabolic delay model problem: the difference of two solutions
sharing source `f` and history `u₀` solves the homogeneous error problem (`f = 0`, `u₀ = 0`). -/
theorem isParabolicDelayModelSol_sub {υ a₁ a₂ τ T : ℝ} {f u₀ u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u₁)
    (hu₂ : IsParabolicDelayModelSol υ a₁ a₂ τ T f u₀ u₂) :
    IsParabolicDelayModelSol υ a₁ a₂ τ T 0 0 (fun x t ↦ u₁ x t - u₂ x t) := by
  rcases hu₁ with ⟨hc₁, ht₁, hx₁, hxx₁, hpde₁, hhist₁, hbot₁, htop₁⟩
  rcases hu₂ with ⟨hc₂, ht₂, hx₂, hxx₂, hpde₂, hhist₂, hbot₂, htop₂⟩
  refine ⟨hc₁.sub hc₂, fun x t ht ↦ (ht₁ x t ht).sub (ht₂ x t ht),
    fun x t ht ↦ (hx₁ x t ht).sub (hx₂ x t ht), ?_, ?_, ?_,
    fun t₁ ht₁' ↦ tendstoUniformlyOn_sub_zero (hbot₁ t₁ ht₁') (hbot₂ t₁ ht₁'),
    fun t₁ ht₁' ↦ tendstoUniformlyOn_sub_zero (htop₁ t₁ ht₁') (htop₂ t₁ ht₁')⟩
  · intro x t ht
    have heq : deriv (fun y ↦ u₁ y t - u₂ y t) =
        fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y := by
      ext y
      exact ((hx₁ y t ht).hasDerivAt.sub (hx₂ y t ht).hasDerivAt).deriv
    change DifferentiableAt ℝ (deriv fun y ↦ u₁ y t - u₂ y t) x
    rw [heq]
    exact (hxx₁ x t ht).sub (hxx₂ x t ht)
  · intro x t ht
    rw [parabolicDelayOp_sub (ht₁ x t ht) (ht₂ x t ht)
      (Eventually.of_forall fun y ↦ hx₁ y t ht) (Eventually.of_forall fun y ↦ hx₂ y t ht)
      (hxx₁ x t ht) (hxx₂ x t ht), hpde₁ x t ht, hpde₂ x t ht, sub_self, Pi.zero_apply,
      Pi.zero_apply]
  · intro x t ht
    simp [hhist₁ x t ht, hhist₂ x t ht]

/-- Classical solution predicate for the inhomogeneous hyperbolic delay PDE on `[-a, b]` with
source `f`, history `φ` on `[-a, b] × [-τ, 0]`, initial velocity `φ_t` on `[-a, b] × [-τ, 0]`,
and Dirichlet boundary data `g_left`, `h_right` at `x = -a` and `x = b`. -/
def IsHyperbolicDelayModelSol (a b c lam τ T : ℝ) (f φ φ_t : ℝ → ℝ → ℝ)
    (g_left h_right : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry u) (Icc (-a) b ×ˢ Ico (-τ) T) ∧
  ContDiffOn ℝ 2 (Function.uncurry u) (Icc (-a) b ×ˢ Ioo 0 T) ∧
  (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ u x t = f x t) ∧
  (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0, u x t = φ x t) ∧
  (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ u x s) (Ico (-τ) T) t = φ_t x t) ∧
  (∀ t ∈ Ioo 0 T, u (-a) t = g_left t) ∧
  (∀ t ∈ Ioo 0 T, u b t = h_right t)

theorem isHyperbolicDelayModelSol_def (a b c lam τ T : ℝ) (f φ φ_t : ℝ → ℝ → ℝ)
    (g_left h_right : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u =
      (ContDiffOn ℝ 1 (Function.uncurry u) (Icc (-a) b ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry u) (Icc (-a) b ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ u x t = f x t) ∧
      (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0, u x t = φ x t) ∧
      (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0,
        derivWithin (fun s ↦ u x s) (Ico (-τ) T) t = φ_t x t) ∧
      (∀ t ∈ Ioo 0 T, u (-a) t = g_left t) ∧
      (∀ t ∈ Ioo 0 T, u b t = h_right t)) := by rfl

@[simp, grind =]
theorem isHyperbolicDelayModelSol_iff (a b c lam τ T : ℝ) (f φ φ_t : ℝ → ℝ → ℝ)
    (g_left h_right : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u ↔
      ContDiffOn ℝ 1 (Function.uncurry u) (Icc (-a) b ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry u) (Icc (-a) b ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ u x t = f x t) ∧
      (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0, u x t = φ x t) ∧
      (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0,
        derivWithin (fun s ↦ u x s) (Ico (-τ) T) t = φ_t x t) ∧
      (∀ t ∈ Ioo 0 T, u (-a) t = g_left t) ∧
      (∀ t ∈ Ioo 0 T, u b t = h_right t) := by rfl

private theorem contDiffAt_two_slices {u : ℝ → ℝ → ℝ} {a b T x t : ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc (-a) b ×ˢ Ioo 0 T))
    (hx : x ∈ Ioo (-a) b) (ht : t ∈ Ioo 0 T) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ u x r) s) ∧
    DifferentiableAt ℝ (deriv (fun r ↦ u x r)) t ∧
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y) ∧
    DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x := by
  have hmem : (Icc (-a) b ×ˢ Ioo 0 T) ∈ 𝓝 (x, t) :=
    prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Ioo_mem_nhds ht.1 ht.2)
  have hat : ContDiffAt ℝ 2 (Function.uncurry u) (x, t) := hu.contDiffAt hmem
  have h_time : ContDiffAt ℝ 2 (fun r ↦ u x r) t :=
    hat.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have h_space : ContDiffAt ℝ 2 (fun z ↦ u z t) x :=
    hat.comp x (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨(h_time.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp),
    (h_time.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp),
    (h_space.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp),
    (h_space.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)⟩

/-- Error-reduction theorem for the hyperbolic delay model problem: the difference of two solutions
sharing source `f`, history `φ`, `φ_t`, and boundary data `g_left`, `h_right` solves the
homogeneous error problem (`f = 0`, zero history, zero outer boundary data). -/
theorem isHyperbolicDelayModelSol_sub {a b c lam τ T : ℝ} {f φ φ_t : ℝ → ℝ → ℝ}
    {g_left h_right : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu₁ : IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u₁)
    (hu₂ : IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u₂) :
    IsHyperbolicDelayModelSol a b c lam τ T 0 0 0 0 0 (fun x t ↦ u₁ x t - u₂ x t) := by
  rcases hu₁ with ⟨hc1₁, hc2₁, hpde₁, hhist₁, hvel₁, hleft₁, hright₁⟩
  rcases hu₂ with ⟨hc1₂, hc2₂, hpde₂, hhist₂, hvel₂, hleft₂, hright₂⟩
  refine ⟨hc1₁.sub hc1₂, hc2₁.sub hc2₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    obtain ⟨hut₁, hut₂, hux₁, hux₂⟩ := contDiffAt_two_slices hc2₁ hx ht
    obtain ⟨hvt₁, hvt₂, hvx₁, hvx₂⟩ := contDiffAt_two_slices hc2₂ hx ht
    rw [hyperbolicDelayOp_sub hut₁ hvt₁ hut₂ hvt₂ hux₁ hvx₁ hux₂ hvx₂,
      hpde₁ x hx t ht, hpde₂ x hx t ht, sub_self, Pi.zero_apply, Pi.zero_apply]
  · intro x hx t ht
    simp [hhist₁ x hx t ht, hhist₂ x hx t ht]
  · intro x hx t ht
    have ht' : t ∈ Ico (-τ) T := ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩
    have hdiff₁ : DifferentiableWithinAt ℝ (fun s ↦ u₁ x s) (Ico (-τ) T) t :=
      ((hc1₁ (x, t) ⟨hx, ht'⟩).comp t
        (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
        (fun s hs ↦ ⟨hx, hs⟩)).differentiableWithinAt (by simp)
    have hdiff₂ : DifferentiableWithinAt ℝ (fun s ↦ u₂ x s) (Ico (-τ) T) t :=
      ((hc1₂ (x, t) ⟨hx, ht'⟩).comp t
        (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
        (fun s hs ↦ ⟨hx, hs⟩)).differentiableWithinAt (by simp)
    change derivWithin ((fun s ↦ u₁ x s) - fun s ↦ u₂ x s) (Ico (-τ) T) t = 0
    rw [(hdiff₁.hasDerivWithinAt.sub hdiff₂.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ico (-τ) T t ht'),
      hvel₁ x hx t ht, hvel₂ x hx t ht, sub_self]
  · intro t ht
    simp [hleft₁ t ht, hleft₂ t ht]
  · intro t ht
    simp [hright₁ t ht, hright₂ t ht]

/-- Classical solution predicate for the inhomogeneous neutral delay PDE on `[-a, b]` with source
`f`, history `H` on `[-a, b] × [-τ, 0]`, and Dirichlet boundary data `g_left`, `h_right`. -/
def IsNeutralDelayModelSol (a b μ c r d τ T : ℝ) (f H : ℝ → ℝ → ℝ)
    (g_left h_right : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc (-a) b ×ˢ Ico (-τ) T) ∧
  (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
  (∀ t ∈ Ico (-τ) T, DifferentiableOn ℝ (fun y ↦ u y t) (Ioo (-a) b)) ∧
  (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ico (-τ) T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
  (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ u x t = f x t) ∧
  (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0, u x t = H x t) ∧
  (∀ t ∈ Ioo 0 T, u (-a) t = g_left t) ∧
  (∀ t ∈ Ioo 0 T, u b t = h_right t)

theorem isNeutralDelayModelSol_def (a b μ c r d τ T : ℝ) (f H : ℝ → ℝ → ℝ)
    (g_left h_right : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u =
      (ContinuousOn (Function.uncurry u) (Icc (-a) b ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      (∀ t ∈ Ico (-τ) T, DifferentiableOn ℝ (fun y ↦ u y t) (Ioo (-a) b)) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ico (-τ) T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ u x t = f x t) ∧
      (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0, u x t = H x t) ∧
      (∀ t ∈ Ioo 0 T, u (-a) t = g_left t) ∧
      (∀ t ∈ Ioo 0 T, u b t = h_right t)) := by rfl

@[simp, grind =]
theorem isNeutralDelayModelSol_iff (a b μ c r d τ T : ℝ) (f H : ℝ → ℝ → ℝ)
    (g_left h_right : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u ↔
      ContinuousOn (Function.uncurry u) (Icc (-a) b ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      (∀ t ∈ Ico (-τ) T, DifferentiableOn ℝ (fun y ↦ u y t) (Ioo (-a) b)) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ico (-τ) T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
      (∀ x ∈ Ioo (-a) b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ u x t = f x t) ∧
      (∀ x ∈ Icc (-a) b, ∀ t ∈ Icc (-τ) 0, u x t = H x t) ∧
      (∀ t ∈ Ioo 0 T, u (-a) t = g_left t) ∧
      (∀ t ∈ Ioo 0 T, u b t = h_right t) := by rfl

/-- Error-reduction theorem for the neutral delay model problem: the difference of two solutions
sharing source `f`, history `H`, and boundary data `g_left`, `h_right` solves the homogeneous
error problem (`f = 0`, `H = 0`, zero outer boundary data). -/
theorem isNeutralDelayModelSol_sub {a b μ c r d τ T : ℝ} {f H : ℝ → ℝ → ℝ}
    {g_left h_right : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} (hτ : 0 ≤ τ)
    (hu₁ : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u₁)
    (hu₂ : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u₂) :
    IsNeutralDelayModelSol a b μ c r d τ T 0 0 0 0 (fun x t ↦ u₁ x t - u₂ x t) := by
  rcases hu₁ with ⟨hc₁, ht₁, hx₁, hxx₁, hpde₁, hhist₁, hleft₁, hright₁⟩
  rcases hu₂ with ⟨hc₂, ht₂, hx₂, hxx₂, hpde₂, hhist₂, hleft₂, hright₂⟩
  refine ⟨hc₁.sub hc₂, fun x hx t ht ↦ (ht₁ x hx t ht).sub (ht₂ x hx t ht),
    fun t ht ↦ (hx₁ t ht).sub (hx₂ t ht), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hmem : Ioo (-a) b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have heq : (deriv fun y ↦ u₁ y t - u₂ y t) =ᶠ[𝓝 x]
        ((deriv fun z ↦ u₁ z t) - deriv fun z ↦ u₂ z t) := by
      filter_upwards [hmem] with y hy
      exact (((hx₁ t ht).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt.sub
        ((hx₂ t ht).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt).deriv
    change DifferentiableAt ℝ (deriv fun y ↦ u₁ y t - u₂ y t) x
    exact ((hxx₁ x hx t ht).sub (hxx₂ x hx t ht)).congr_of_eventuallyEq heq
  · intro x hx t ht
    have ht_mem : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have htd_mem : t - τ ∈ Ico (-τ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem : Ioo (-a) b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hux₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u₁ z t) y := by
      filter_upwards [hmem] with y hy using (hx₁ t ht_mem).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
    have hvx₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u₂ z t) y := by
      filter_upwards [hmem] with y hy using (hx₂ t ht_mem).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
    have hud₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u₁ z (t - τ)) y := by
      filter_upwards [hmem] with y hy using
        (hx₁ (t - τ) htd_mem).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
    have hvd₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u₂ z (t - τ)) y := by
      filter_upwards [hmem] with y hy using
        (hx₂ (t - τ) htd_mem).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
    rw [neutralDelayOp_sub (ht₁ x hx t ht) (ht₂ x hx t ht)
      hux₁ hvx₁ (hxx₁ x hx t ht_mem) (hxx₂ x hx t ht_mem)
      hud₁ hvd₁ (hxx₁ x hx (t - τ) htd_mem) (hxx₂ x hx (t - τ) htd_mem),
      hpde₁ x hx t ht, hpde₂ x hx t ht, sub_self, Pi.zero_apply, Pi.zero_apply]
  · intro x hx t ht
    simp [hhist₁ x hx t ht, hhist₂ x hx t ht]
  · intro t ht
    simp [hleft₁ t ht, hleft₂ t ht]
  · intro t ht
    simp [hright₁ t ht, hright₂ t ht]

/-! ### 3. Classical Subdomain Dirichlet and Neumann IBVP Predicates -/

private theorem tendstoUniformlyOn_zero_sol (p : Filter ℝ) (s : Set ℝ) :
    TendstoUniformlyOn (0 : ℝ → ℝ → ℝ) 0 p s := by
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private theorem tendstoUniformlyOn_const_mul_zero {p : Filter ℝ} {s : Set ℝ} {u : ℝ → ℝ → ℝ}
    (α : ℝ) (hu : TendstoUniformlyOn (fun x t ↦ u x t) 0 p s) :
    TendstoUniformlyOn (fun x t ↦ α * u x t) 0 p s := by
  by_cases hα : α = 0
  · subst hα
    simpa only [zero_mul] using
      (by rw [Metric.tendstoUniformlyOn_iff]
          exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε :
        TendstoUniformlyOn (fun _ _ ↦ (0 : ℝ)) 0 p s)
  · rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    have hαpos : 0 < |α| := abs_pos.mpr hα
    filter_upwards [hu (ε / |α|) (div_pos hε hαpos)] with x hx t ht
    have d := hx t ht
    simp only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_mul] at d ⊢
    exact (lt_div_iff₀' hαpos).mp d

private theorem tendstoUniformlyOn_reflectAt_atTop {L : ℝ} {s : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : TendstoUniformlyOn (fun x t ↦ u x t) 0 atBot s) :
    TendstoUniformlyOn (fun x t ↦ reflectAt L u x t) 0 atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨B, hB⟩ := eventually_atBot.mp (hu ε hε)
  exact eventually_atTop.mpr ⟨2 * L - B, fun x hx t ht ↦ hB (2 * L - x) (by linarith) t ht⟩

/-- Classical Dirichlet subdomain solution predicate on `(-∞, L]` for the homogeneous parabolic
delay PDE with interface data `h_int`. -/
def IsParabolicDirichletLeftSol (υ a₁ a₂ τ L T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry e₁) (Iic L ×ˢ Ico (-τ) T) ∧
  (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₁ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₁ y t) (Iio L)) ∧
  (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₁ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₁ y t) (Iic L) L) ∧
  (∀ x < L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₁ x t = 0) ∧
  (∀ x ≤ L, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
  (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₁ x t) 0 atBot (Icc 0 t₁)) ∧
  (∀ t ∈ Ioo 0 T, e₁ L t = h_int t)

theorem isParabolicDirichletLeftSol_def (υ a₁ a₂ τ L T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) :
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int e₁ =
      (ContinuousOn (Function.uncurry e₁) (Iic L ×ˢ Ico (-τ) T) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₁ y t) (Iio L)) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₁ y t) (Iic L) L) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₁ x t = 0) ∧
      (∀ x ≤ L, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₁ x t) 0 atBot (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, e₁ L t = h_int t)) := by rfl

@[simp, grind =]
theorem isParabolicDirichletLeftSol_iff (υ a₁ a₂ τ L T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) :
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int e₁ ↔
      ContinuousOn (Function.uncurry e₁) (Iic L ×ˢ Ico (-τ) T) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₁ y t) (Iio L)) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₁ y t) (Iic L) L) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₁ x t = 0) ∧
      (∀ x ≤ L, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₁ x t) 0 atBot (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, e₁ L t = h_int t) := by rfl

/-- Classical Dirichlet subdomain solution predicate on `[L, ∞)` for the homogeneous parabolic
delay PDE with interface data `h_int`. -/
def IsParabolicDirichletRightSol (υ a₁ a₂ τ L T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry e₂) (Ici L ×ˢ Ico (-τ) T) ∧
  (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioi L)) ∧
  (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Ici L) L) ∧
  (∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₂ x t = 0) ∧
  (∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
  (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₂ x t) 0 atTop (Icc 0 t₁)) ∧
  (∀ t ∈ Ioo 0 T, e₂ L t = h_int t)

theorem isParabolicDirichletRightSol_def (υ a₁ a₂ τ L T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T h_int e₂ =
      (ContinuousOn (Function.uncurry e₂) (Ici L ×ˢ Ico (-τ) T) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioi L)) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Ici L) L) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₂ x t = 0) ∧
      (∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₂ x t) 0 atTop (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, e₂ L t = h_int t)) := by rfl

@[simp, grind =]
theorem isParabolicDirichletRightSol_iff (υ a₁ a₂ τ L T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T h_int e₂ ↔
      ContinuousOn (Function.uncurry e₂) (Ici L ×ˢ Ico (-τ) T) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioi L)) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Ici L) L) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₂ x t = 0) ∧
      (∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₂ x t) 0 atTop (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, e₂ L t = h_int t) := by rfl

/-- Classical Neumann subdomain solution predicate on `(-∞, L]` for the homogeneous parabolic
delay PDE with interface spatial derivative `flux`. -/
def IsParabolicNeumannLeftSol (υ a₁ a₂ τ L T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ₁) (Iic L ×ˢ Ico (-τ) T) ∧
  (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ φ₁ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ φ₁ y t) (Iio L)) ∧
  (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ φ₁ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ φ₁ y t) (Iic L) L) ∧
  (∀ x < L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ φ₁ x t = 0) ∧
  (∀ x ≤ L, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
  (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ φ₁ x t) 0 atBot (Icc 0 t₁)) ∧
  (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Iic L) L t = flux t)

theorem isParabolicNeumannLeftSol_def (υ a₁ a₂ τ L T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) :
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T flux φ₁ =
      (ContinuousOn (Function.uncurry φ₁) (Iic L ×ˢ Ico (-τ) T) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ φ₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ φ₁ y t) (Iio L)) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ φ₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ φ₁ y t) (Iic L) L) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ φ₁ x t = 0) ∧
      (∀ x ≤ L, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ φ₁ x t) 0 atBot (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Iic L) L t = flux t)) := by rfl

@[simp, grind =]
theorem isParabolicNeumannLeftSol_iff (υ a₁ a₂ τ L T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) :
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T flux φ₁ ↔
      ContinuousOn (Function.uncurry φ₁) (Iic L ×ˢ Ico (-τ) T) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ φ₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ φ₁ y t) (Iio L)) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ φ₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ φ₁ y t) (Iic L) L) ∧
      (∀ x < L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ φ₁ x t = 0) ∧
      (∀ x ≤ L, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ φ₁ x t) 0 atBot (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Iic L) L t = flux t) := by rfl

/-- Classical Neumann subdomain solution predicate on `[L, ∞)` for the homogeneous parabolic
delay PDE with interface spatial derivative `flux`. -/
def IsParabolicNeumannRightSol (υ a₁ a₂ τ L T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry e₂) (Ici L ×ˢ Ico (-τ) T) ∧
  (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioi L)) ∧
  (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Ici L) L) ∧
  (∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₂ x t = 0) ∧
  (∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
  (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₂ x t) 0 atTop (Icc 0 t₁)) ∧
  (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Ici L) L t = flux t)

theorem isParabolicNeumannRightSol_def (υ a₁ a₂ τ L T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T flux e₂ =
      (ContinuousOn (Function.uncurry e₂) (Ici L ×ˢ Ico (-τ) T) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioi L)) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Ici L) L) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₂ x t = 0) ∧
      (∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₂ x t) 0 atTop (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Ici L) L t = flux t)) := by rfl

@[simp, grind =]
theorem isParabolicNeumannRightSol_iff (υ a₁ a₂ τ L T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T flux e₂ ↔
      ContinuousOn (Function.uncurry e₂) (Ici L ×ˢ Ico (-τ) T) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioi L)) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Ici L) L) ∧
      (∀ x > L, ∀ t ∈ Ioo 0 T, parabolicDelayOp υ a₁ a₂ τ e₂ x t = 0) ∧
      (∀ x ≥ L, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t₁ ∈ Ioo 0 T, TendstoUniformlyOn (fun x t ↦ e₂ x t) 0 atTop (Icc 0 t₁)) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Ici L) L t = flux t) := by rfl

theorem isParabolicDirichletLeftSol_zero (υ a₁ a₂ τ L T : ℝ) :
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ parabolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ tendstoUniformlyOn_zero_sol _ _, fun _ _ ↦ rfl⟩

theorem isParabolicDirichletRightSol_zero (υ a₁ a₂ τ L T : ℝ) :
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ parabolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ tendstoUniformlyOn_zero_sol _ _, fun _ _ ↦ rfl⟩

theorem isParabolicNeumannLeftSol_zero (υ a₁ a₂ τ L T : ℝ) :
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ parabolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ tendstoUniformlyOn_zero_sol _ _,
    fun _ _ ↦ boundarySpatialDeriv_zero ..⟩

theorem isParabolicNeumannRightSol_zero (υ a₁ a₂ τ L T : ℝ) :
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ parabolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ tendstoUniformlyOn_zero_sol _ _,
    fun _ _ ↦ boundarySpatialDeriv_zero ..⟩

theorem isParabolicDirichletLeftSol_const_mul {υ a₁ a₂ τ L T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int e₁) :
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (fun t ↦ α * h_int t) (fun x t ↦ α * e₁ x t) := by
  rcases he with ⟨hc, ht, hx, hxx, hbd, hpde, hhist, hbot, hint⟩
  refine ⟨continuousOn_const.mul hc, fun x hx' t ht' ↦ (ht x hx' t ht').const_mul α,
    fun t ht' ↦ (hx t ht').const_mul α,
    fun x hx' t ht' ↦ by
      change DifferentiableAt ℝ (deriv fun y ↦ α * e₁ y t) x
      rw [deriv_const_mul_field']; exact (hxx x hx' t ht').const_mul α,
    fun t ht' ↦ (hbd t ht').const_mul α,
    fun x hx' t ht' ↦ by rw [parabolicDelayOp_const_mul, hpde x hx' t ht', mul_zero],
    fun x hx' t ht' ↦ by simp [hhist x hx' t ht'],
    fun t₁ ht₁ ↦ tendstoUniformlyOn_const_mul_zero α (hbot t₁ ht₁),
    fun t ht' ↦ by simp [hint t ht']⟩

theorem isParabolicDirichletRightSol_const_mul {υ a₁ a₂ τ L T : ℝ} {h_int : ℝ → ℝ}
    {e₂ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsParabolicDirichletRightSol υ a₁ a₂ τ L T h_int e₂) :
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T (fun t ↦ α * h_int t) (fun x t ↦ α * e₂ x t) := by
  rcases he with ⟨hc, ht, hx, hxx, hbd, hpde, hhist, htop, hint⟩
  refine ⟨continuousOn_const.mul hc, fun x hx' t ht' ↦ (ht x hx' t ht').const_mul α,
    fun t ht' ↦ (hx t ht').const_mul α,
    fun x hx' t ht' ↦ by
      change DifferentiableAt ℝ (deriv fun y ↦ α * e₂ y t) x
      rw [deriv_const_mul_field']; exact (hxx x hx' t ht').const_mul α,
    fun t ht' ↦ (hbd t ht').const_mul α,
    fun x hx' t ht' ↦ by rw [parabolicDelayOp_const_mul, hpde x hx' t ht', mul_zero],
    fun x hx' t ht' ↦ by simp [hhist x hx' t ht'],
    fun t₁ ht₁ ↦ tendstoUniformlyOn_const_mul_zero α (htop t₁ ht₁),
    fun t ht' ↦ by simp [hint t ht']⟩

theorem isParabolicNeumannLeftSol_const_mul {υ a₁ a₂ τ L T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (α : ℝ) (hφ : IsParabolicNeumannLeftSol υ a₁ a₂ τ L T flux φ₁) :
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T (fun t ↦ α * flux t) (fun x t ↦ α * φ₁ x t) := by
  have hd := isParabolicDirichletLeftSol_const_mul α
    ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, hφ.2.2.2.2.2.1,
      hφ.2.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_const_mul, hφ.2.2.2.2.2.2.2.2 t ht]⟩

theorem isParabolicNeumannRightSol_const_mul {υ a₁ a₂ τ L T : ℝ} {flux : ℝ → ℝ}
    {e₂ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsParabolicNeumannRightSol υ a₁ a₂ τ L T flux e₂) :
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T (fun t ↦ α * flux t) (fun x t ↦ α * e₂ x t) := by
  have hd := isParabolicDirichletRightSol_const_mul α
    ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_const_mul, he.2.2.2.2.2.2.2.2 t ht]⟩

/-- Spatial reflection across `x = L` maps a left parabolic Dirichlet solution to a right
parabolic Dirichlet solution sharing the same interface trace `h_int`. -/
theorem isParabolicDirichletRightSol_reflectAt {υ a₁ a₂ τ L T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (he₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int e₁) :
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T h_int (reflectAt L e₁) := by
  rcases he₁ with ⟨hc, ht, hx, hxx, hbd, hpde, hhist, hbot, hint⟩
  refine ⟨hc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp ↦ ⟨by change 2 * L - p.1 ≤ L; linarith [show L ≤ p.1 from hp.1], hp.2⟩),
    fun x hx' t ht' ↦ ht (2 * L - x) (by linarith) t ht',
    fun t ht' ↦ (hx t ht').comp
      ((differentiable_const (2 * L)).sub differentiable_id).differentiableOn
      (fun y hy ↦ by simp only [mem_Ioi, mem_Iio] at hy ⊢; linarith),
    ?_, fun t ht' ↦ differentiableWithinAt_Ici_reflectAt (hbd t ht'),
    fun x hx' t ht' ↦ by
      rw [parabolicDelayOp_reflectAt]; exact hpde (2 * L - x) (by linarith) t ht',
    fun x hx' t ht' ↦ hhist (2 * L - x) (by linarith) t ht',
    fun t₁ ht₁ ↦ tendstoUniformlyOn_reflectAt_atTop (hbot t₁ ht₁),
    fun t ht' ↦ by simp only [reflectAt_apply, show 2 * L - L = L by ring, hint t ht']⟩
  intro x hx' t ht'
  have heq : deriv (fun y ↦ reflectAt L e₁ y t) =
      fun y ↦ -deriv (fun z ↦ e₁ z t) (2 * L - y) := by
    ext y; exact deriv_comp_const_sub (fun z ↦ e₁ z t) (2 * L) y
  rw [heq]
  exact ((hxx (2 * L - x) (by linarith) t ht').comp x
    ((differentiableAt_const (2 * L)).sub differentiableAt_id)).neg

/-- Spatial reflection across `x = L` maps a left parabolic Neumann solution with flux `flux` to a
right parabolic Neumann solution with negated flux `-flux`. -/
theorem isParabolicNeumannRightSol_reflectAt {υ a₁ a₂ τ L T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (hφ₁ : IsParabolicNeumannLeftSol υ a₁ a₂ τ L T flux φ₁) :
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T (fun t ↦ -flux t) (reflectAt L φ₁) := by
  have hd := isParabolicDirichletRightSol_reflectAt
    ⟨hφ₁.1, hφ₁.2.1, hφ₁.2.2.1, hφ₁.2.2.2.1, hφ₁.2.2.2.2.1, hφ₁.2.2.2.2.2.1,
      hφ₁.2.2.2.2.2.2.1, hφ₁.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_Ici_reflectAt, hφ₁.2.2.2.2.2.2.2.2 t ht]⟩

/-- Odd spatial reflection `-reflectAt L φ₁` maps a left parabolic Neumann solution with flux
`flux` to a right parabolic Neumann solution preserving `flux`. -/
theorem isParabolicNeumannRightSol_neg_reflectAt {υ a₁ a₂ τ L T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (hφ₁ : IsParabolicNeumannLeftSol υ a₁ a₂ τ L T flux φ₁) :
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T flux (fun x t ↦ -reflectAt L φ₁ x t) := by
  simpa using isParabolicNeumannRightSol_const_mul (-1) (isParabolicNeumannRightSol_reflectAt hφ₁)

/-- Odd spatial reflection `-reflectAt L e₁` of a left parabolic Dirichlet solution solves the
right Neumann problem with matching interface derivative and negated interface trace `-h_int`. -/
theorem isParabolicNeumannRightSol_neg_reflectAt_of_dirichletLeft {υ a₁ a₂ τ L T : ℝ}
    {h_int : ℝ → ℝ} {e₁ : ℝ → ℝ → ℝ}
    (he₁ : IsParabolicDirichletLeftSol υ a₁ a₂ τ L T h_int e₁) :
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T (fun t ↦ boundarySpatialDeriv e₁ (Iic L) L t)
      (fun x t ↦ -reflectAt L e₁ x t) ∧
      (∀ t ∈ Ioo 0 T, -reflectAt L e₁ L t = -h_int t) :=
  ⟨isParabolicNeumannRightSol_neg_reflectAt
    ⟨he₁.1, he₁.2.1, he₁.2.2.1, he₁.2.2.2.1, he₁.2.2.2.2.1, he₁.2.2.2.2.2.1,
      he₁.2.2.2.2.2.2.1, he₁.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩,
    fun t ht ↦ by
      simp only [reflectAt_apply, show 2 * L - L = L by ring, he₁.2.2.2.2.2.2.2.2 t ht]⟩

/-- Classical Dirichlet subdomain solution predicate on `[-a, 0]` for the homogeneous hyperbolic
delay PDE with zero outer value at `-a` and interface data `h_int` at `0`. -/
def IsHyperbolicDirichletLeftSol (a c lam τ T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
  ContDiffOn ℝ 2 (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ioo 0 T) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₁ x t = 0) ∧
  (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
  (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₁ x s) (Ico (-τ) T) t = 0) ∧
  (∀ t ∈ Ioo 0 T, e₁ (-a) t = 0) ∧ (∀ t ∈ Ioo 0 T, e₁ 0 t = h_int t)

theorem isHyperbolicDirichletLeftSol_def (a c lam τ T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) :
    IsHyperbolicDirichletLeftSol a c lam τ T h_int e₁ =
      (ContDiffOn ℝ 1 (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₁ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₁ (-a) t = 0) ∧ (∀ t ∈ Ioo 0 T, e₁ 0 t = h_int t)) := by rfl

@[simp, grind =]
theorem isHyperbolicDirichletLeftSol_iff (a c lam τ T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) :
    IsHyperbolicDirichletLeftSol a c lam τ T h_int e₁ ↔
      ContDiffOn ℝ 1 (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₁ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₁ (-a) t = 0) ∧ (∀ t ∈ Ioo 0 T, e₁ 0 t = h_int t) := by rfl

/-- Classical Dirichlet subdomain solution predicate on `[0, b]` for the homogeneous hyperbolic
delay PDE with zero outer value at `b` and interface data `h_int` at `0`. -/
def IsHyperbolicDirichletRightSol (b c lam τ T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
  ContDiffOn ℝ 2 (Function.uncurry e₂) (Icc 0 b ×ˢ Ioo 0 T) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₂ x t = 0) ∧
  (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
  (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₂ x s) (Ico (-τ) T) t = 0) ∧
  (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧ (∀ t ∈ Ioo 0 T, e₂ 0 t = h_int t)

theorem isHyperbolicDirichletRightSol_def (b c lam τ T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsHyperbolicDirichletRightSol b c lam τ T h_int e₂ =
      (ContDiffOn ℝ 1 (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry e₂) (Icc 0 b ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₂ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧ (∀ t ∈ Ioo 0 T, e₂ 0 t = h_int t)) := by rfl

@[simp, grind =]
theorem isHyperbolicDirichletRightSol_iff (b c lam τ T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsHyperbolicDirichletRightSol b c lam τ T h_int e₂ ↔
      ContDiffOn ℝ 1 (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry e₂) (Icc 0 b ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₂ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧ (∀ t ∈ Ioo 0 T, e₂ 0 t = h_int t) := by rfl

/-- Classical Neumann subdomain solution predicate on `[-a, 0]` for the homogeneous hyperbolic
delay PDE with zero outer value at `-a` and interface spatial derivative `flux` at `0`. -/
def IsHyperbolicNeumannLeftSol (a c lam τ T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
  ContDiffOn ℝ 2 (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ioo 0 T) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ φ₁ x t = 0) ∧
  (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
  (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ φ₁ x s) (Ico (-τ) T) t = 0) ∧
  (∀ t ∈ Ioo 0 T, φ₁ (-a) t = 0) ∧
  (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Icc (-a) 0) 0 t = flux t)

theorem isHyperbolicNeumannLeftSol_def (a c lam τ T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) :
    IsHyperbolicNeumannLeftSol a c lam τ T flux φ₁ =
      (ContDiffOn ℝ 1 (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ φ₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ φ₁ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, φ₁ (-a) t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Icc (-a) 0) 0 t = flux t)) := by rfl

@[simp, grind =]
theorem isHyperbolicNeumannLeftSol_iff (a c lam τ T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) :
    IsHyperbolicNeumannLeftSol a c lam τ T flux φ₁ ↔
      ContDiffOn ℝ 1 (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ φ₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ φ₁ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, φ₁ (-a) t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Icc (-a) 0) 0 t = flux t) := by rfl

/-- Classical Neumann subdomain solution predicate on `[0, b]` for the homogeneous hyperbolic
delay PDE with zero outer value at `b` and interface spatial derivative `flux` at `0`. -/
def IsHyperbolicNeumannRightSol (b c lam τ T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
  ContDiffOn ℝ 2 (Function.uncurry e₂) (Icc 0 b ×ˢ Ioo 0 T) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₂ x t = 0) ∧
  (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
  (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₂ x s) (Ico (-τ) T) t = 0) ∧
  (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧
  (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Icc 0 b) 0 t = flux t)

theorem isHyperbolicNeumannRightSol_def (b c lam τ T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsHyperbolicNeumannRightSol b c lam τ T flux e₂ =
      (ContDiffOn ℝ 1 (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry e₂) (Icc 0 b ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₂ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Icc 0 b) 0 t = flux t)) := by rfl

@[simp, grind =]
theorem isHyperbolicNeumannRightSol_iff (b c lam τ T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsHyperbolicNeumannRightSol b c lam τ T flux e₂ ↔
      ContDiffOn ℝ 1 (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      ContDiffOn ℝ 2 (Function.uncurry e₂) (Icc 0 b ×ˢ Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, hyperbolicDelayOp c lam τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, derivWithin (fun s ↦ e₂ x s) (Ico (-τ) T) t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Icc 0 b) 0 t = flux t) := by rfl

theorem isHyperbolicDirichletLeftSol_zero (a c lam τ T : ℝ) :
    IsHyperbolicDirichletLeftSol a c lam τ T 0 0 :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ _ _ ↦ hyperbolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem isHyperbolicDirichletRightSol_zero (b c lam τ T : ℝ) :
    IsHyperbolicDirichletRightSol b c lam τ T 0 0 :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ _ _ ↦ hyperbolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem isHyperbolicNeumannLeftSol_zero (a c lam τ T : ℝ) :
    IsHyperbolicNeumannLeftSol a c lam τ T 0 0 :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ _ _ ↦ hyperbolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl,
    fun _ _ ↦ boundarySpatialDeriv_zero ..⟩

theorem isHyperbolicNeumannRightSol_zero (b c lam τ T : ℝ) :
    IsHyperbolicNeumannRightSol b c lam τ T 0 0 :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ _ _ ↦ hyperbolicDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl,
    fun _ _ ↦ boundarySpatialDeriv_zero ..⟩

theorem isHyperbolicDirichletLeftSol_const_mul {a c lam τ T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsHyperbolicDirichletLeftSol a c lam τ T h_int e₁) :
    IsHyperbolicDirichletLeftSol a c lam τ T (fun t ↦ α * h_int t) (fun x t ↦ α * e₁ x t) := by
  rcases he with ⟨hc1, hc2, hpde, hhist, hvel, hout, hint⟩
  refine ⟨contDiffOn_const.mul hc1, contDiffOn_const.mul hc2,
    fun x hx t ht ↦ by rw [hyperbolicDelayOp_const_mul, hpde x hx t ht, mul_zero],
    fun x hx t ht ↦ by simp [hhist x hx t ht],
    fun x hx t ht ↦ by rw [derivWithin_const_mul_field, hvel x hx t ht, mul_zero],
    fun t ht ↦ by simp [hout t ht], fun t ht ↦ by simp [hint t ht]⟩

theorem isHyperbolicDirichletRightSol_const_mul {b c lam τ T : ℝ} {h_int : ℝ → ℝ}
    {e₂ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsHyperbolicDirichletRightSol b c lam τ T h_int e₂) :
    IsHyperbolicDirichletRightSol b c lam τ T (fun t ↦ α * h_int t) (fun x t ↦ α * e₂ x t) := by
  rcases he with ⟨hc1, hc2, hpde, hhist, hvel, hout, hint⟩
  refine ⟨contDiffOn_const.mul hc1, contDiffOn_const.mul hc2,
    fun x hx t ht ↦ by rw [hyperbolicDelayOp_const_mul, hpde x hx t ht, mul_zero],
    fun x hx t ht ↦ by simp [hhist x hx t ht],
    fun x hx t ht ↦ by rw [derivWithin_const_mul_field, hvel x hx t ht, mul_zero],
    fun t ht ↦ by simp [hout t ht], fun t ht ↦ by simp [hint t ht]⟩

theorem isHyperbolicNeumannLeftSol_const_mul {a c lam τ T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (α : ℝ) (hφ : IsHyperbolicNeumannLeftSol a c lam τ T flux φ₁) :
    IsHyperbolicNeumannLeftSol a c lam τ T (fun t ↦ α * flux t) (fun x t ↦ α * φ₁ x t) := by
  have hd := isHyperbolicDirichletLeftSol_const_mul α
    ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, hφ.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_const_mul, hφ.2.2.2.2.2.2 t ht]⟩

theorem isHyperbolicNeumannRightSol_const_mul {b c lam τ T : ℝ} {flux : ℝ → ℝ}
    {e₂ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsHyperbolicNeumannRightSol b c lam τ T flux e₂) :
    IsHyperbolicNeumannRightSol b c lam τ T (fun t ↦ α * flux t) (fun x t ↦ α * e₂ x t) := by
  have hd := isHyperbolicDirichletRightSol_const_mul α
    ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_const_mul, he.2.2.2.2.2.2 t ht]⟩

/-- Spatial reflection across `0` maps a left hyperbolic Dirichlet solution on `[-a, 0]` to a right
hyperbolic Dirichlet solution on `[0, a]` sharing interface trace `h_int`. -/
theorem isHyperbolicDirichletRightSol_reflectOrigin {a c lam τ T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (he₁ : IsHyperbolicDirichletLeftSol a c lam τ T h_int e₁) :
    IsHyperbolicDirichletRightSol a c lam τ T h_int (reflectOrigin e₁) := by
  rcases he₁ with ⟨hc1, hc2, hpde, hhist, hvel, hout, hint⟩
  have hmap : ∀ s : Set ℝ, MapsTo (fun p : ℝ × ℝ ↦ (-p.1, p.2))
      (Icc 0 a ×ˢ s) (Icc (-a) 0 ×ˢ s) :=
    fun s p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hsm : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (-p.1, p.2)) := contDiff_fst.neg.prodMk contDiff_snd
  refine ⟨hc1.comp (hsm.contDiffOn.of_le le_top) (hmap _),
    hc2.comp (hsm.contDiffOn.of_le le_top) (hmap _),
    fun x hx t ht ↦ by
      rw [hyperbolicDelayOp_reflectOrigin]
      exact hpde (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht,
    fun x hx t ht ↦ hhist (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht,
    fun x hx t ht ↦ hvel (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht,
    fun t ht ↦ hout t ht, fun t ht ↦ by simpa [reflectOrigin_apply] using hint t ht⟩

/-- Spatial reflection across `0` maps a left hyperbolic Neumann solution on `[-a, 0]` with flux
`flux` to a right hyperbolic Neumann solution on `[0, a]` with negated flux `-flux`. -/
theorem isHyperbolicNeumannRightSol_reflectOrigin {a c lam τ T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (hφ₁ : IsHyperbolicNeumannLeftSol a c lam τ T flux φ₁) :
    IsHyperbolicNeumannRightSol a c lam τ T (fun t ↦ -flux t) (reflectOrigin φ₁) := by
  have hd := isHyperbolicDirichletRightSol_reflectOrigin
    ⟨hφ₁.1, hφ₁.2.1, hφ₁.2.2.1, hφ₁.2.2.2.1, hφ₁.2.2.2.2.1, hφ₁.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_Icc_right_reflectOrigin, hφ₁.2.2.2.2.2.2 t ht]⟩

/-- Odd reflection `-reflectOrigin φ₁` maps a left hyperbolic Neumann solution on `[-a, 0]` to a
right hyperbolic Neumann solution on `[0, a]` preserving `flux`. -/
theorem isHyperbolicNeumannRightSol_neg_reflectOrigin {a c lam τ T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (hφ₁ : IsHyperbolicNeumannLeftSol a c lam τ T flux φ₁) :
    IsHyperbolicNeumannRightSol a c lam τ T flux (fun x t ↦ -reflectOrigin φ₁ x t) := by
  simpa using isHyperbolicNeumannRightSol_const_mul (-1)
    (isHyperbolicNeumannRightSol_reflectOrigin hφ₁)

/-- Odd reflection `-reflectOrigin e₁` of a left hyperbolic Dirichlet solution on `[-a, 0]` solves
the right Neumann problem on `[0, a]` with matching flux and negated interface trace `-h_int`. -/
theorem isHyperbolicNeumannRightSol_neg_reflectOrigin_of_dirichletLeft {a c lam τ T : ℝ}
    {h_int : ℝ → ℝ} {e₁ : ℝ → ℝ → ℝ}
    (he₁ : IsHyperbolicDirichletLeftSol a c lam τ T h_int e₁) :
    IsHyperbolicNeumannRightSol a c lam τ T (fun t ↦ boundarySpatialDeriv e₁ (Icc (-a) 0) 0 t)
      (fun x t ↦ -reflectOrigin e₁ x t) ∧
      (∀ t ∈ Ioo 0 T, -reflectOrigin e₁ 0 t = -h_int t) :=
  ⟨isHyperbolicNeumannRightSol_neg_reflectOrigin
    ⟨he₁.1, he₁.2.1, he₁.2.2.1, he₁.2.2.2.1, he₁.2.2.2.2.1, he₁.2.2.2.2.2.1, fun _ _ ↦ rfl⟩,
    fun t ht ↦ by simp [reflectOrigin_apply, he₁.2.2.2.2.2.2 t ht]⟩

end Papers.arxiv_2408_11171
