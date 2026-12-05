module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Exact solutions and reductions of nonlinear Schr\"odinger equations with delay",
   arXiv:2411.19349 (v1), https://arxiv.org/abs/2411.19349v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Core Definitions for Nonlinear Schrödinger Equations with Delay

This module defines the differential operators, the one-dimensional nonlinear Schrödinger
equation with constant and variable time delay, the highlighted cubic delay potentials, and the
polar amplitude-phase decomposition system used throughout `Papers/arxiv-2411.19349`.

## Main declarations

- `Papers.arxiv_2411_19349.dt`, `dx`, `dxx`: first time derivative and first/second spatial
  derivatives of complex-valued functions `ℝ → ℝ → ℂ`.
- `Papers.arxiv_2411_19349.rdt`, `rdx`, `rdxx`: first time derivative and first/second spatial
  derivatives of real-valued functions `ℝ → ℝ → ℝ`.
- `Papers.arxiv_2411_19349.delayNlsResidual`, `IsDelayNlsSolOn`, `IsDelayNlsSol`: residual and
  classical solution predicates for `i u_t + k u_{xx} + F(|u|, |ū|) u = 0` with `ū = u(x, t - τ)`.
- `Papers.arxiv_2411_19349.delayNlsVarResidual`, `IsDelayNlsVarSolOn`, `IsDelayNlsVarSol`:
  variable-delay generalization with `τ = τ(x, t)`.
- `Papers.arxiv_2411_19349.cubicDelayPot1`, `cubicDelayPot2`, `cubicDelayPot3`: the three cubic
  delay potentials `b |ū|²`, `b |u| |ū|`, and `b₁ |u|² + b₂ |ū|²`.
- `Papers.arxiv_2411_19349.polarAnsatz`, `polarRealSystemRes1`, `polarRealSystemRes2`,
  `IsPolarSystemSolOn`, `IsPolarSystemSol`: polar representation `u = r e^{i φ}` and the coupled
  real PDE system with delay.

## Source correspondence

- `main.tex` (`arXiv:2411.19349v1`), Section 2.1, Section 2.2, and Remarks 3–4 (variable delay).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19349

/-- First partial time derivative `u_t(x, t)` of `u : ℝ → ℝ → ℂ`. -/
noncomputable def dt (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ u x s) t

/-- First partial spatial derivative `u_x(x, t)` of `u : ℝ → ℝ → ℂ`. -/
noncomputable def dx (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ u y t) x

/-- Second partial spatial derivative `u_{xx}(x, t)` of `u : ℝ → ℝ → ℂ`. -/
noncomputable def dxx (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ dx u y t) x

/-- First partial time derivative `f_t(x, t)` of `f : ℝ → ℝ → ℝ`. -/
noncomputable def rdt (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ f x s) t

/-- First partial spatial derivative `f_x(x, t)` of `f : ℝ → ℝ → ℝ`. -/
noncomputable def rdx (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ f y t) x

/-- Second partial spatial derivative `f_{xx}(x, t)` of `f : ℝ → ℝ → ℝ`. -/
noncomputable def rdxx (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ rdx f y t) x

@[simp, grind =]
theorem dt_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dt u x t = deriv (fun s ↦ u x s) t := rfl

@[simp, grind =]
theorem dx_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dx u x t = deriv (fun y ↦ u y t) x := rfl

@[simp, grind =]
theorem dxx_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxx u x t = deriv (fun y ↦ dx u y t) x := rfl

@[simp, grind =]
theorem rdt_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    rdt f x t = deriv (fun s ↦ f x s) t := rfl

@[simp, grind =]
theorem rdx_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    rdx f x t = deriv (fun y ↦ f y t) x := rfl

@[simp, grind =]
theorem rdxx_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    rdxx f x t = deriv (fun y ↦ rdx f y t) x := rfl

/-- Left-hand side residual `i u_t + k u_{xx} + F(|u|, |ū|) u` of the nonlinear Schrödinger
equation with constant delay `τ`, where `ū(x, t) = u(x, t - τ)`. -/
noncomputable def delayNlsResidual (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * dt u x t + (k : ℂ) * dxx u x t +
    (F ‖u x t‖ ‖u x (t - τ)‖ : ℂ) * u x t

@[simp, grind =]
theorem delayNlsResidual_apply (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    delayNlsResidual k τ F u x t =
      Complex.I * dt u x t + (k : ℂ) * dxx u x t +
        (F ‖u x t‖ ‖u x (t - τ)‖ : ℂ) * u x t := rfl

/-- Classical differentiability and pointwise satisfaction of the constant-delay nonlinear
Schrödinger equation on a space-time domain `D ⊆ ℝ × ℝ`. -/
def IsDelayNlsSolOn (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ dx u y t) x ∧
    delayNlsResidual k τ F u x t = 0

theorem isDelayNlsSolOn_def (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℂ) :
    IsDelayNlsSolOn k τ F D u =
      ∀ x t : ℝ, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ dx u y t) x ∧
        delayNlsResidual k τ F u x t = 0 := rfl

/-- Global classical solution predicate for the constant-delay nonlinear Schrödinger equation
on all of `ℝ × ℝ`. -/
def IsDelayNlsSol (k τ : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  IsDelayNlsSolOn k τ F Set.univ u

theorem isDelayNlsSol_def (k τ : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsDelayNlsSol k τ F u = IsDelayNlsSolOn k τ F Set.univ u := rfl

/-- Left-hand side residual `i u_t + k u_{xx} + F(|u|, |ū|) u` with variable delay `τ(x, t)`. -/
noncomputable def delayNlsVarResidual (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * dt u x t + (k : ℂ) * dxx u x t +
    (F ‖u x t‖ ‖u x (t - τ x t)‖ : ℂ) * u x t

@[simp, grind =]
theorem delayNlsVarResidual_apply (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    delayNlsVarResidual k τ F u x t =
      Complex.I * dt u x t + (k : ℂ) * dxx u x t +
        (F ‖u x t‖ ‖u x (t - τ x t)‖ : ℂ) * u x t := rfl

/-- Classical solution predicate for the variable-delay nonlinear Schrödinger equation on `D`. -/
def IsDelayNlsVarSolOn (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ dx u y t) x ∧
    delayNlsVarResidual k τ F u x t = 0

theorem isDelayNlsVarSolOn_def (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℂ) :
    IsDelayNlsVarSolOn k τ F D u =
      ∀ x t : ℝ, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ dx u y t) x ∧
        delayNlsVarResidual k τ F u x t = 0 := rfl

/-- Global classical solution predicate for the variable-delay nonlinear Schrödinger equation. -/
def IsDelayNlsVarSol (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  IsDelayNlsVarSolOn k τ F Set.univ u

theorem isDelayNlsVarSol_def (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsDelayNlsVarSol k τ F u = IsDelayNlsVarSolOn k τ F Set.univ u := rfl

theorem isDelayNlsVarSolOn_const_iff (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℂ) :
    IsDelayNlsVarSolOn k (fun _ _ ↦ τ) F D u ↔ IsDelayNlsSolOn k τ F D u :=
  Iff.rfl

theorem isDelayNlsVarSol_const_iff (k τ : ℝ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsDelayNlsVarSol k (fun _ _ ↦ τ) F u ↔ IsDelayNlsSol k τ F u :=
  Iff.rfl

/-- First cubic delay potential `F(|u|, |ū|) = b |ū|²`. -/
def cubicDelayPot1 (b _z₁ z₂ : ℝ) : ℝ :=
  b * z₂ ^ 2

/-- Second cubic delay potential `F(|u|, |ū|) = b |u| |ū|`. -/
def cubicDelayPot2 (b z₁ z₂ : ℝ) : ℝ :=
  b * z₁ * z₂

/-- Third cubic delay potential `F(|u|, |ū|) = b₁ |u|² + b₂ |ū|²`. -/
def cubicDelayPot3 (b₁ b₂ z₁ z₂ : ℝ) : ℝ :=
  b₁ * z₁ ^ 2 + b₂ * z₂ ^ 2

@[simp, grind =]
theorem cubicDelayPot1_apply (b z₁ z₂ : ℝ) :
    cubicDelayPot1 b z₁ z₂ = b * z₂ ^ 2 := rfl

@[simp, grind =]
theorem cubicDelayPot2_apply (b z₁ z₂ : ℝ) :
    cubicDelayPot2 b z₁ z₂ = b * z₁ * z₂ := rfl

@[simp, grind =]
theorem cubicDelayPot3_apply (b₁ b₂ z₁ z₂ : ℝ) :
    cubicDelayPot3 b₁ b₂ z₁ z₂ = b₁ * z₁ ^ 2 + b₂ * z₂ ^ 2 := rfl

/-- Polar amplitude-phase representation `u(x, t) = r(x, t) exp(i φ(x, t))`. -/
noncomputable def polarAnsatz (r φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  (r x t : ℂ) * Complex.exp ((φ x t : ℂ) * Complex.I)

@[simp, grind =]
theorem polarAnsatz_apply (r φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    polarAnsatz r φ x t = (r x t : ℂ) * Complex.exp ((φ x t : ℂ) * Complex.I) := rfl

/-- First real PDE residual `-r φ_t + k r_{xx} - k r φ_x² + F(r, r̄) r` from the polar
decomposition of the constant-delay nonlinear Schrödinger equation. -/
noncomputable def polarRealSystemRes1 (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (r φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(r x t) * rdt φ x t + k * rdxx r x t - k * r x t * (rdx φ x t) ^ 2 +
    F (r x t) (r x (t - τ)) * r x t

/-- Second real PDE residual `r_t + 2 k r_x φ_x + k r φ_{xx}` from the polar decomposition of
the nonlinear Schrödinger equation. -/
noncomputable def polarRealSystemRes2 (k : ℝ) (r φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  rdt r x t + 2 * k * rdx r x t * rdx φ x t + k * r x t * rdxx φ x t

@[simp, grind =]
theorem polarRealSystemRes1_apply (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (r φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    polarRealSystemRes1 k τ F r φ x t =
      -(r x t) * rdt φ x t + k * rdxx r x t - k * r x t * (rdx φ x t) ^ 2 +
        F (r x t) (r x (t - τ)) * r x t := rfl

@[simp, grind =]
theorem polarRealSystemRes2_apply (k : ℝ) (r φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    polarRealSystemRes2 k r φ x t =
      rdt r x t + 2 * k * rdx r x t * rdx φ x t + k * r x t * rdxx φ x t := rfl

/-- Classical solution predicate for the coupled real polar system with constant delay on `D`. -/
def IsPolarSystemSolOn (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (r φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ r x s) t ∧
    DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ r y t) x ∧
    DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
    DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ rdx φ y t) x ∧
    polarRealSystemRes1 k τ F r φ x t = 0 ∧
    polarRealSystemRes2 k r φ x t = 0

theorem isPolarSystemSolOn_def (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (r φ : ℝ → ℝ → ℝ) :
    IsPolarSystemSolOn k τ F D r φ =
      ∀ x t : ℝ, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ r x s) t ∧
        DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ r y t) x ∧
        DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
        DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ rdx φ y t) x ∧
        polarRealSystemRes1 k τ F r φ x t = 0 ∧
        polarRealSystemRes2 k r φ x t = 0 := rfl

/-- Global classical solution predicate for the coupled real polar system on `ℝ × ℝ`. -/
def IsPolarSystemSol (k τ : ℝ) (F : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ → ℝ) : Prop :=
  IsPolarSystemSolOn k τ F Set.univ r φ

theorem isPolarSystemSol_def (k τ : ℝ) (F : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ → ℝ) :
    IsPolarSystemSol k τ F r φ = IsPolarSystemSolOn k τ F Set.univ r φ := rfl

/-- First real PDE residual with variable delay `τ(x, t)`. -/
noncomputable def polarRealVarSystemRes1 (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (r φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(r x t) * rdt φ x t + k * rdxx r x t - k * r x t * (rdx φ x t) ^ 2 +
    F (r x t) (r x (t - τ x t)) * r x t

@[simp, grind =]
theorem polarRealVarSystemRes1_apply (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (r φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    polarRealVarSystemRes1 k τ F r φ x t =
      -(r x t) * rdt φ x t + k * rdxx r x t - k * r x t * (rdx φ x t) ^ 2 +
        F (r x t) (r x (t - τ x t)) * r x t := rfl

/-- Classical solution predicate for the coupled real polar system with variable delay on `D`. -/
def IsPolarVarSystemSolOn (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (r φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ r x s) t ∧
    DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ r y t) x ∧
    DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
    DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ rdx φ y t) x ∧
    polarRealVarSystemRes1 k τ F r φ x t = 0 ∧
    polarRealSystemRes2 k r φ x t = 0

theorem isPolarVarSystemSolOn_def (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (r φ : ℝ → ℝ → ℝ) :
    IsPolarVarSystemSolOn k τ F D r φ =
      ∀ x t : ℝ, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ r x s) t ∧
        DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ r y t) x ∧
        DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
        DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ rdx φ y t) x ∧
        polarRealVarSystemRes1 k τ F r φ x t = 0 ∧
        polarRealSystemRes2 k r φ x t = 0 := rfl

end Papers.arxiv_2411_19349
