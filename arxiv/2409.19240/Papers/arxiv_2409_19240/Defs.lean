module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Exact Operational Solution of Burgers' Equation on Bounded Intervals

Core domain predicates, Hopf–Cole reduction map, Laplace-domain two-point BVP operators,
fundamental operational solution expressions `(eq17)`/`(eq19)`/`(eq28)`, $4\times 4$ boundary
system matrix, and operational kernel transforms `(eq18)`/`(eq20)`/`(eq21)` for Kwassi Anani and
Mensah Folly-Gbetoula, *"Exact solution to a class of problems for the Burgers' equation on bounded
intervals"* (`arXiv:2409.19240`).

## Main declarations

* `Papers.arxiv_2409_19240.IsDirichletBurgersIBVP`: classical viscous Burgers IBVP `(eq01)–(eq04)`
  on `[l₁, l₂] × [0, T]` (or `[0, ∞)`).
* `Papers.arxiv_2409_19240.hopfColeInitialPotential`: potential $\varphi$ of `(eq07)`.
* `Papers.arxiv_2409_19240.IsReactionDiffusionIBVP`,
  `Papers.arxiv_2409_19240.IsHomRobinHeatIBVP`: classical linear reaction-diffusion IBVP
  `(eq10)–(eq13)` and homogeneous Robin heat specialization `(eq06)–(eq09)`.
* `Papers.arxiv_2409_19240.IsLaplaceTwoPointBVP`,
  `Papers.arxiv_2409_19240.IsHeatLaplaceTwoPointBVP`: Laplace-domain two-point BVP
  `(eq14)–(eq16)` and homogeneous specialization `(eq25)–(eq26)`.
* `Papers.arxiv_2409_19240.kernelHeatSource`,
  `Papers.arxiv_2409_19240.laplaceSourceKernel`,
  `Papers.arxiv_2409_19240.laplaceSourceKernelDeriv`: time-domain `(eq18)`/`(eq20)` and
  Laplace-domain `(eq21)` Green kernel integrals $r$, $R$, and $R_x$.
* `Papers.arxiv_2409_19240.boundaryMatrix`, `Papers.arxiv_2409_19240.boundaryVec`,
  `Papers.arxiv_2409_19240.boundaryRhs`: the $4\times 4$ linear boundary system.
* `Papers.arxiv_2409_19240.operationalSol`, `Papers.arxiv_2409_19240.operationalSolDeriv`,
  `Papers.arxiv_2409_19240.hopfColeLaplaceRatio`: operational formulas `(eq17)`, `(eq28)`, and
  implicit time-domain ratio `(eq27)`.

## Source correspondence

* Equations `(eq01)–(eq09)` (`Anani_Folly_elsarticle-template-num_R1.tex`, L163–206):
  `IsDirichletBurgersIBVP`, `hopfColeInitialPotential`, `IsHomRobinHeatIBVP`.
* Equations `(eq10)–(eq28)` (`Anani_Folly_elsarticle-template-num_R1.tex`, L210–372):
  `IsReactionDiffusionIBVP`, `IsLaplaceTwoPointBVP`, `IsHeatLaplaceTwoPointBVP`,
  `kernelHeatSource`, `kernelHeatInit`, `laplaceSourceKernel`, `laplaceSourceKernelDeriv`,
  `boundaryChi`, `boundaryMatrix`, `operationalSol`, `operationalSolDeriv`,
  `hopfColeLaplaceRatio`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2409_19240/Errata.lean`.
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2409_19240

open Filter MeasureTheory Set
open scoped Real

/-! ### Viscous Burgers IBVP `(eq01)–(eq04)` and Hopf–Cole potential `(eq07)` -/

section BurgersAndHeatDefs

/-- Classical solution predicate for the viscous Burgers initial-boundary value problem
`(eq01)–(eq04)` on `[l₁, l₂] × I` (typically `I = Ioc 0 T` or `Ioi 0`), with kinematic viscosity
`a ^ 2 > 0`, initial data `w₀`, and constant Dirichlet boundary values `α₁, α₂` at `l₁, l₂`.
Uses `TauCeti.PDE.IsClassicalViscousBurgersOn` on `(l₁, l₂) × I`. -/
def IsDirichletBurgersIBVP (a l₁ l₂ α₁ α₂ : ℝ) (I : Set ℝ)
    (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  a ≠ 0 ∧ l₁ < l₂ ∧
    TauCeti.PDE.IsClassicalViscousBurgersOn (a ^ 2) w (Ioo l₁ l₂) I ∧
    (∀ t ∈ {0} ∪ I, ContinuousOn (fun y ↦ w y t) (Icc l₁ l₂)) ∧
    (∀ x ∈ Icc l₁ l₂, w x 0 = w₀ x) ∧
    (∀ t ∈ {0} ∪ I, w l₁ t = α₁ ∧ w l₂ t = α₂)

/-- Definitional unfolding of `IsDirichletBurgersIBVP`. -/
theorem isDirichletBurgersIBVP_def (a l₁ l₂ α₁ α₂ : ℝ) (I : Set ℝ)
    (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) :
    IsDirichletBurgersIBVP a l₁ l₂ α₁ α₂ I w₀ w =
      (a ≠ 0 ∧ l₁ < l₂ ∧
        TauCeti.PDE.IsClassicalViscousBurgersOn (a ^ 2) w (Ioo l₁ l₂) I ∧
        (∀ t ∈ {0} ∪ I, ContinuousOn (fun y ↦ w y t) (Icc l₁ l₂)) ∧
        (∀ x ∈ Icc l₁ l₂, w x 0 = w₀ x) ∧
        (∀ t ∈ {0} ∪ I, w l₁ t = α₁ ∧ w l₂ t = α₂)) := rfl

/-- Equational characterization of `IsDirichletBurgersIBVP`. -/
@[simp, grind =]
theorem isDirichletBurgersIBVP_iff {a l₁ l₂ α₁ α₂ : ℝ} {I : Set ℝ}
    {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} :
    IsDirichletBurgersIBVP a l₁ l₂ α₁ α₂ I w₀ w ↔
      a ≠ 0 ∧ l₁ < l₂ ∧
        TauCeti.PDE.IsClassicalViscousBurgersOn (a ^ 2) w (Ioo l₁ l₂) I ∧
        (∀ t ∈ {0} ∪ I, ContinuousOn (fun y ↦ w y t) (Icc l₁ l₂)) ∧
        (∀ x ∈ Icc l₁ l₂, w x 0 = w₀ x) ∧
        (∀ t ∈ {0} ∪ I, w l₁ t = α₁ ∧ w l₂ t = α₂) := Iff.rfl

/-- Hopf–Cole initial potential `(eq07)`:
`φ(x) = u₀ * exp (-(1 / (2 * a ^ 2)) * ∫ y in l₁..x, w₀ y)`. -/
def hopfColeInitialPotential (a l₁ u₀ : ℝ) (w₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u₀ * Real.exp (-(1 / (2 * a ^ 2)) * ∫ y in l₁..x, w₀ y)

/-- Definitional unfolding of `hopfColeInitialPotential`. -/
theorem hopfColeInitialPotential_def (a l₁ u₀ : ℝ) (w₀ : ℝ → ℝ) :
    hopfColeInitialPotential a l₁ u₀ w₀ =
      fun x ↦ u₀ * Real.exp (-(1 / (2 * a ^ 2)) * ∫ y in l₁..x, w₀ y) := rfl

/-- Pointwise evaluation of `hopfColeInitialPotential`. -/
@[simp, grind =]
theorem hopfColeInitialPotential_apply (a l₁ u₀ : ℝ) (w₀ : ℝ → ℝ) (x : ℝ) :
    hopfColeInitialPotential a l₁ u₀ w₀ x =
      u₀ * Real.exp (-(1 / (2 * a ^ 2)) * ∫ y in l₁..x, w₀ y) := rfl

/-- Classical solution predicate for the nonhomogeneous linear reaction-diffusion IBVP
`(eq10)–(eq13)` on `[l₁, l₂] × I`:
`u_t - a^2 u_{xx} + b u = f` on `(l₁, l₂) × I`, `u(x, 0) = φ(x)` on `[l₁, l₂]`,
`αᵢ u(lᵢ, t) + βᵢ u_x(lᵢ, t) = gᵢ(t)` on `{0} ∪ I` with `αᵢ^2 + βᵢ^2 ≠ 0`. -/
def IsReactionDiffusionIBVP (a b l₁ l₂ α₁ β₁ α₂ β₂ : ℝ) (I : Set ℝ)
    (f : ℝ → ℝ → ℝ) (φ g₁ g₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  a ≠ 0 ∧ l₁ < l₂ ∧ α₁ ^ 2 + β₁ ^ 2 ≠ 0 ∧ α₂ ^ 2 + β₂ ^ 2 ≠ 0 ∧
    (∀ x ∈ Ioo l₁ l₂, ∀ t ∈ I,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      deriv (fun s ↦ u x s) t - a ^ 2 * deriv (deriv (fun y ↦ u y t)) x + b * u x t =
        f x t) ∧
    (∀ t ∈ {0} ∪ I,
      ContinuousOn (fun y ↦ u y t) (Icc l₁ l₂) ∧
      DifferentiableAt ℝ (fun y ↦ u y t) l₁ ∧
      DifferentiableAt ℝ (fun y ↦ u y t) l₂ ∧
      α₁ * u l₁ t + β₁ * deriv (fun y ↦ u y t) l₁ = g₁ t ∧
      α₂ * u l₂ t + β₂ * deriv (fun y ↦ u y t) l₂ = g₂ t) ∧
    (∀ x ∈ Icc l₁ l₂, u x 0 = φ x)

/-- Definitional unfolding of `IsReactionDiffusionIBVP`. -/
theorem isReactionDiffusionIBVP_def (a b l₁ l₂ α₁ β₁ α₂ β₂ : ℝ) (I : Set ℝ)
    (f : ℝ → ℝ → ℝ) (φ g₁ g₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsReactionDiffusionIBVP a b l₁ l₂ α₁ β₁ α₂ β₂ I f φ g₁ g₂ u =
      (a ≠ 0 ∧ l₁ < l₂ ∧ α₁ ^ 2 + β₁ ^ 2 ≠ 0 ∧ α₂ ^ 2 + β₂ ^ 2 ≠ 0 ∧
        (∀ x ∈ Ioo l₁ l₂, ∀ t ∈ I,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          deriv (fun s ↦ u x s) t - a ^ 2 * deriv (deriv (fun y ↦ u y t)) x + b * u x t =
            f x t) ∧
        (∀ t ∈ {0} ∪ I,
          ContinuousOn (fun y ↦ u y t) (Icc l₁ l₂) ∧
          DifferentiableAt ℝ (fun y ↦ u y t) l₁ ∧
          DifferentiableAt ℝ (fun y ↦ u y t) l₂ ∧
          α₁ * u l₁ t + β₁ * deriv (fun y ↦ u y t) l₁ = g₁ t ∧
          α₂ * u l₂ t + β₂ * deriv (fun y ↦ u y t) l₂ = g₂ t) ∧
        (∀ x ∈ Icc l₁ l₂, u x 0 = φ x)) := rfl

/-- Equational characterization of `IsReactionDiffusionIBVP`. -/
@[simp, grind =]
theorem isReactionDiffusionIBVP_iff {a b l₁ l₂ α₁ β₁ α₂ β₂ : ℝ} {I : Set ℝ}
    {f : ℝ → ℝ → ℝ} {φ g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsReactionDiffusionIBVP a b l₁ l₂ α₁ β₁ α₂ β₂ I f φ g₁ g₂ u ↔
      a ≠ 0 ∧ l₁ < l₂ ∧ α₁ ^ 2 + β₁ ^ 2 ≠ 0 ∧ α₂ ^ 2 + β₂ ^ 2 ≠ 0 ∧
        (∀ x ∈ Ioo l₁ l₂, ∀ t ∈ I,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          deriv (fun s ↦ u x s) t - a ^ 2 * deriv (deriv (fun y ↦ u y t)) x + b * u x t =
            f x t) ∧
        (∀ t ∈ {0} ∪ I,
          ContinuousOn (fun y ↦ u y t) (Icc l₁ l₂) ∧
          DifferentiableAt ℝ (fun y ↦ u y t) l₁ ∧
          DifferentiableAt ℝ (fun y ↦ u y t) l₂ ∧
          α₁ * u l₁ t + β₁ * deriv (fun y ↦ u y t) l₁ = g₁ t ∧
          α₂ * u l₂ t + β₂ * deriv (fun y ↦ u y t) l₂ = g₂ t) ∧
        (∀ x ∈ Icc l₁ l₂, u x 0 = φ x) := Iff.rfl

/-- Homogeneous Robin heat IBVP `(eq06)–(eq09)` obtained from `(eq10)–(eq13)` by specializing
`b = 0`, `f = 0`, `β₁ = 2 * a ^ 2`, `β₂ = 2 * a ^ 2`, and `g₁ = g₂ = 0`. -/
def IsHomRobinHeatIBVP (a l₁ l₂ α₁ α₂ : ℝ) (I : Set ℝ)
    (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsReactionDiffusionIBVP a 0 l₁ l₂ α₁ (2 * a ^ 2) α₂ (2 * a ^ 2) I
    (fun _ _ ↦ 0) φ (fun _ ↦ 0) (fun _ ↦ 0) u

/-- Definitional unfolding of `IsHomRobinHeatIBVP`. -/
theorem isHomRobinHeatIBVP_def (a l₁ l₂ α₁ α₂ : ℝ) (I : Set ℝ)
    (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHomRobinHeatIBVP a l₁ l₂ α₁ α₂ I φ u =
      IsReactionDiffusionIBVP a 0 l₁ l₂ α₁ (2 * a ^ 2) α₂ (2 * a ^ 2) I
        (fun _ _ ↦ 0) φ (fun _ ↦ 0) (fun _ ↦ 0) u := rfl

/-- Equational characterization of `IsHomRobinHeatIBVP`. -/
@[simp, grind =]
theorem isHomRobinHeatIBVP_iff {a l₁ l₂ α₁ α₂ : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsHomRobinHeatIBVP a l₁ l₂ α₁ α₂ I φ u ↔
      IsReactionDiffusionIBVP a 0 l₁ l₂ α₁ (2 * a ^ 2) α₂ (2 * a ^ 2) I
        (fun _ _ ↦ 0) φ (fun _ ↦ 0) (fun _ ↦ 0) u := Iff.rfl

end BurgersAndHeatDefs

/-! ### Laplace-domain two-point BVP `(eq14)–(eq16)` and `(eq25)–(eq26)` -/

section LaplaceBVPDefs

/-- Laplace-domain two-point boundary value problem `(eq14)–(eq16)` at parameter `p`:
`-a^2 U''(x) + (b + p) U(x) = H(x)` on `(l₁, l₂)`, with `H(x) = F(x, p) + φ(x)`,
continuous `U` and `U'` on `[l₁, l₂]`, and Robin boundary conditions
`αᵢ U(lᵢ) + βᵢ U'(lᵢ) = gᵢp`. -/
def IsLaplaceTwoPointBVP (a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p : ℝ)
    (H U : ℝ → ℝ) : Prop :=
  a ≠ 0 ∧ l₁ < l₂ ∧ α₁ ^ 2 + β₁ ^ 2 ≠ 0 ∧ α₂ ^ 2 + β₂ ^ 2 ≠ 0 ∧
    ContinuousOn U (Icc l₁ l₂) ∧
    ContinuousOn (deriv U) (Icc l₁ l₂) ∧
    (∀ x ∈ Icc l₁ l₂, DifferentiableAt ℝ U x) ∧
    (∀ x ∈ Ioo l₁ l₂,
      DifferentiableAt ℝ (deriv U) x ∧
      -(a ^ 2) * deriv (deriv U) x + (b + p) * U x = H x) ∧
    α₁ * U l₁ + β₁ * deriv U l₁ = g₁p ∧
    α₂ * U l₂ + β₂ * deriv U l₂ = g₂p

/-- Definitional unfolding of `IsLaplaceTwoPointBVP`. -/
theorem isLaplaceTwoPointBVP_def (a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p : ℝ)
    (H U : ℝ → ℝ) :
    IsLaplaceTwoPointBVP a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p H U =
      (a ≠ 0 ∧ l₁ < l₂ ∧ α₁ ^ 2 + β₁ ^ 2 ≠ 0 ∧ α₂ ^ 2 + β₂ ^ 2 ≠ 0 ∧
        ContinuousOn U (Icc l₁ l₂) ∧
        ContinuousOn (deriv U) (Icc l₁ l₂) ∧
        (∀ x ∈ Icc l₁ l₂, DifferentiableAt ℝ U x) ∧
        (∀ x ∈ Ioo l₁ l₂,
          DifferentiableAt ℝ (deriv U) x ∧
          -(a ^ 2) * deriv (deriv U) x + (b + p) * U x = H x) ∧
        α₁ * U l₁ + β₁ * deriv U l₁ = g₁p ∧
        α₂ * U l₂ + β₂ * deriv U l₂ = g₂p) := rfl

/-- Equational characterization of `IsLaplaceTwoPointBVP`. -/
@[simp, grind =]
theorem isLaplaceTwoPointBVP_iff {a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p : ℝ}
    {H U : ℝ → ℝ} :
    IsLaplaceTwoPointBVP a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p H U ↔
      a ≠ 0 ∧ l₁ < l₂ ∧ α₁ ^ 2 + β₁ ^ 2 ≠ 0 ∧ α₂ ^ 2 + β₂ ^ 2 ≠ 0 ∧
        ContinuousOn U (Icc l₁ l₂) ∧
        ContinuousOn (deriv U) (Icc l₁ l₂) ∧
        (∀ x ∈ Icc l₁ l₂, DifferentiableAt ℝ U x) ∧
        (∀ x ∈ Ioo l₁ l₂,
          DifferentiableAt ℝ (deriv U) x ∧
          -(a ^ 2) * deriv (deriv U) x + (b + p) * U x = H x) ∧
        α₁ * U l₁ + β₁ * deriv U l₁ = g₁p ∧
        α₂ * U l₂ + β₂ * deriv U l₂ = g₂p := Iff.rfl

/-- Homogeneous heat Laplace-domain two-point BVP `(eq19)`, `(eq25)–(eq26)`:
`-a^2 U''(x) + p U(x) = φ(x)` with `αᵢ U(lᵢ) + 2 a^2 U'(lᵢ) = 0`. -/
def IsHeatLaplaceTwoPointBVP (a p l₁ l₂ α₁ α₂ : ℝ) (φ U : ℝ → ℝ) : Prop :=
  IsLaplaceTwoPointBVP a 0 p l₁ l₂ α₁ (2 * a ^ 2) α₂ (2 * a ^ 2) 0 0 φ U

/-- Definitional unfolding of `IsHeatLaplaceTwoPointBVP`. -/
theorem isHeatLaplaceTwoPointBVP_def (a p l₁ l₂ α₁ α₂ : ℝ) (φ U : ℝ → ℝ) :
    IsHeatLaplaceTwoPointBVP a p l₁ l₂ α₁ α₂ φ U =
      IsLaplaceTwoPointBVP a 0 p l₁ l₂ α₁ (2 * a ^ 2) α₂ (2 * a ^ 2) 0 0 φ U := rfl

/-- Equational characterization of `IsHeatLaplaceTwoPointBVP`. -/
@[simp, grind =]
theorem isHeatLaplaceTwoPointBVP_iff {a p l₁ l₂ α₁ α₂ : ℝ} {φ U : ℝ → ℝ} :
    IsHeatLaplaceTwoPointBVP a p l₁ l₂ α₁ α₂ φ U ↔
      IsLaplaceTwoPointBVP a 0 p l₁ l₂ α₁ (2 * a ^ 2) α₂ (2 * a ^ 2) 0 0 φ U := Iff.rfl

end LaplaceBVPDefs

/-! ### Operational kernel `(eq18)`, `(eq20)`, `(eq21)`, boundary system, and `(eq17)`/`(eq28)` -/

section OperationalFormulas

/-- Initial-data heat-kernel contribution in `(eq18)` / `(eq20)`:
`r₀(x, t) = exp(-b t) / (2 a √(π t)) * ∫_{l₁}^{l₂} φ(ξ) exp(-(ξ - x)^2 / (4 a^2 t)) dξ`. -/
def kernelHeatInit (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
    ∫ ξ in l₁..l₂, φ ξ * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t))

/-- Definitional unfolding of `kernelHeatInit`. -/
theorem kernelHeatInit_def (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    kernelHeatInit a b l₁ l₂ φ x t =
      Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
        ∫ ξ in l₁..l₂, φ ξ * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t)) := rfl

/-- Full time-domain Green-kernel expression `(eq18)`:
`r(x, t) = r₀(x, t) + 1 / (2 a √π) ∫₀ᵗ dθ ∫_{l₁}^{l₂} exp(-b(t-θ))/√(t-θ) *`
`exp(-(ξ-x)^2/(4a^2(t-θ))) * f(ξ, θ) dξ`. -/
def kernelHeatSource (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  kernelHeatInit a b l₁ l₂ φ x t +
    1 / (2 * a * Real.sqrt Real.pi) *
      ∫ θ in (0 : ℝ)..t, ∫ ξ in l₁..l₂,
        Real.exp (-b * (t - θ)) / Real.sqrt (t - θ) *
          Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * (t - θ))) * f ξ θ

/-- Definitional unfolding of `kernelHeatSource`. -/
theorem kernelHeatSource_def (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    kernelHeatSource a b l₁ l₂ φ f x t =
      kernelHeatInit a b l₁ l₂ φ x t +
        1 / (2 * a * Real.sqrt Real.pi) *
          ∫ θ in (0 : ℝ)..t, ∫ ξ in l₁..l₂,
            Real.exp (-b * (t - θ)) / Real.sqrt (t - θ) *
              Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * (t - θ))) * f ξ θ := rfl

/-- Laplace-domain Green kernel integral `R(x, p)` generalizing `(eq21)` to `H(ξ) = F(ξ, p) + φ(ξ)`
and `√(b + p)`:
`R(x) = ∫_{l₁}^{l₂} H(ξ) / (2 a √(b + p)) * exp(-|ξ - x| √(b + p) / a) dξ`. -/
def laplaceSourceKernel (a b p l₁ l₂ : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in l₁..l₂,
    H ξ / (2 * a * Real.sqrt (b + p)) * Real.exp (-|ξ - x| * Real.sqrt (b + p) / a)

/-- Definitional unfolding of `laplaceSourceKernel`. -/
theorem laplaceSourceKernel_def (a b p l₁ l₂ : ℝ) (H : ℝ → ℝ) :
    laplaceSourceKernel a b p l₁ l₂ H = fun x ↦
      ∫ ξ in l₁..l₂,
        H ξ / (2 * a * Real.sqrt (b + p)) * Real.exp (-|ξ - x| * Real.sqrt (b + p) / a) := rfl

/-- Pointwise evaluation of `laplaceSourceKernel`. -/
@[simp, grind =]
theorem laplaceSourceKernel_apply (a b p l₁ l₂ : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    laplaceSourceKernel a b p l₁ l₂ H x =
      ∫ ξ in l₁..l₂,
        H ξ / (2 * a * Real.sqrt (b + p)) * Real.exp (-|ξ - x| * Real.sqrt (b + p) / a) := rfl

/-- Explicit spatial derivative `R_x(x, p)` of `laplaceSourceKernel` on `[l₁, l₂]`:
`R_x(x) = -(1 / (2 a^2)) * ∫_{l₁}^{x} H(ξ) exp(-(x - ξ)√(b + p)/a) dξ`
`+ (1 / (2 a^2)) * ∫_{x}^{l₂} H(ξ) exp(-(ξ - x)√(b + p)/a) dξ`. -/
def laplaceSourceKernelDeriv (a b p l₁ l₂ : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * a ^ 2)) *
    ((∫ ξ in x..l₂, H ξ * Real.exp (-(ξ - x) * Real.sqrt (b + p) / a)) -
     (∫ ξ in l₁..x, H ξ * Real.exp (-(x - ξ) * Real.sqrt (b + p) / a)))

/-- Definitional unfolding of `laplaceSourceKernelDeriv`. -/
theorem laplaceSourceKernelDeriv_def (a b p l₁ l₂ : ℝ) (H : ℝ → ℝ) :
    laplaceSourceKernelDeriv a b p l₁ l₂ H = fun x ↦
      (1 / (2 * a ^ 2)) *
        ((∫ ξ in x..l₂, H ξ * Real.exp (-(ξ - x) * Real.sqrt (b + p) / a)) -
         (∫ ξ in l₁..x, H ξ * Real.exp (-(x - ξ) * Real.sqrt (b + p) / a))) := rfl

/-- Pointwise evaluation of `laplaceSourceKernelDeriv`. -/
@[simp, grind =]
theorem laplaceSourceKernelDeriv_apply (a b p l₁ l₂ : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    laplaceSourceKernelDeriv a b p l₁ l₂ H x =
      (1 / (2 * a ^ 2)) *
        ((∫ ξ in x..l₂, H ξ * Real.exp (-(ξ - x) * Real.sqrt (b + p) / a)) -
         (∫ ξ in l₁..x, H ξ * Real.exp (-(x - ξ) * Real.sqrt (b + p) / a))) := rfl

/-- Exponential attenuation factor `χ(x, p) = exp(-x √(b + p) / a)`. -/
def boundaryChi (a b p x : ℝ) : ℝ :=
  Real.exp (-x * Real.sqrt (b + p) / a)

/-- Definitional unfolding of `boundaryChi`. -/
theorem boundaryChi_def (a b p : ℝ) :
    boundaryChi a b p = fun x ↦ Real.exp (-x * Real.sqrt (b + p) / a) := rfl

/-- Pointwise evaluation of `boundaryChi`. -/
@[simp, grind =]
theorem boundaryChi_apply (a b p x : ℝ) :
    boundaryChi a b p x = Real.exp (-x * Real.sqrt (b + p) / a) := rfl

/-- The `4 × 4` linear boundary system coefficient matrix `M` appearing in §2 (L261–266 and
`(eq22)` L322–327), satisfying `M *ᵥ [U(l₁), U_x(l₁), U(l₂), U_x(l₂)]ᵀ = [G₁, G₂, R(l₁), R(l₂)]ᵀ`.
(The paper erroneously printed `vecU = M *ᵥ vecRHS`; see `README.md#formalization-notes`.) -/
def boundaryMatrix (a b p l₁ l₂ α₁ β₁ α₂ β₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q := Real.sqrt (b + p)
  let χ := boundaryChi a b p (l₂ - l₁)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α₁
    | 0, 1 => β₁
    | 0, 2 => 0
    | 0, 3 => 0
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => α₂
    | 1, 3 => β₂
    | 2, 0 => 1 / 2
    | 2, 1 => a / (2 * q)
    | 2, 2 => -χ / 2
    | 2, 3 => -a * χ / (2 * q)
    | 3, 0 => -χ / 2
    | 3, 1 => a * χ / (2 * q)
    | 3, 2 => 1 / 2
    | 3, 3 => -a / (2 * q)

/-- Entrywise evaluation of `boundaryMatrix`. -/
@[simp, grind =]
theorem boundaryMatrix_apply (a b p l₁ l₂ α₁ β₁ α₂ β₂ : ℝ) (i j : Fin 4) :
    boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂ i j =
      let q := Real.sqrt (b + p)
      let χ := boundaryChi a b p (l₂ - l₁)
      match i, j with
      | 0, 0 => α₁ | 0, 1 => β₁ | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => α₂ | 1, 3 => β₂
      | 2, 0 => 1 / 2 | 2, 1 => a / (2 * q) | 2, 2 => -χ / 2 | 2, 3 => -a * χ / (2 * q)
      | 3, 0 => -χ / 2 | 3, 1 => a * χ / (2 * q) | 3, 2 => 1 / 2 | 3, 3 => -a / (2 * q) := rfl

/-- Boundary value/derivative column vector `![U(l₁), deriv U l₁, U(l₂), deriv U l₂]`. -/
def boundaryVec (l₁ l₂ : ℝ) (U : ℝ → ℝ) : Fin 4 → ℝ :=
  ![U l₁, deriv U l₁, U l₂, deriv U l₂]

/-- Definitional unfolding of `boundaryVec`. -/
theorem boundaryVec_def (l₁ l₂ : ℝ) (U : ℝ → ℝ) :
    boundaryVec l₁ l₂ U = ![U l₁, deriv U l₁, U l₂, deriv U l₂] := rfl

/-- Pointwise evaluation of `boundaryVec`. -/
@[simp, grind =]
theorem boundaryVec_apply (l₁ l₂ : ℝ) (U : ℝ → ℝ) (i : Fin 4) :
    boundaryVec l₁ l₂ U i = (![U l₁, deriv U l₁, U l₂, deriv U l₂] : Fin 4 → ℝ) i := rfl

/-- Right-hand side vector `![g₁p, g₂p, R(l₁), R(l₂)]` of the corrected `4 × 4` boundary system. -/
def boundaryRhs (g₁p g₂p r₁ r₂ : ℝ) : Fin 4 → ℝ :=
  ![g₁p, g₂p, r₁, r₂]

/-- Definitional unfolding of `boundaryRhs`. -/
theorem boundaryRhs_def (g₁p g₂p r₁ r₂ : ℝ) :
    boundaryRhs g₁p g₂p r₁ r₂ = ![g₁p, g₂p, r₁, r₂] := rfl

/-- Pointwise evaluation of `boundaryRhs`. -/
@[simp, grind =]
theorem boundaryRhs_apply (g₁p g₂p r₁ r₂ : ℝ) (i : Fin 4) :
    boundaryRhs g₁p g₂p r₁ r₂ i = (![g₁p, g₂p, r₁, r₂] : Fin 4 → ℝ) i := rfl

/-- Operational solution formula `(eq17)` / `(eq19)` in terms of boundary constants
`u₁ = U(l₁, p)`, `du₁ = U_x(l₁, p)`, `u₂ = U(l₂, p)`, `du₂ = U_x(l₂, p)`, and `R(x)`:
`U(x) = 1 / (2 √(b + p)) * exp(-(l₂ - x) √(b + p) / a) * (u₂ √(b + p) + a * du₂)`
`     + 1 / (2 √(b + p)) * exp(-(x - l₁) √(b + p) / a) * (u₁ √(b + p) - a * du₁) + R(x)`. -/
def operationalSol (a b p l₁ l₂ u₁ du₁ u₂ du₂ : ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  let q := Real.sqrt (b + p)
  (1 / (2 * q)) * Real.exp (-(l₂ - x) * q / a) * (u₂ * q + a * du₂) +
    (1 / (2 * q)) * Real.exp (-(x - l₁) * q / a) * (u₁ * q - a * du₁) +
    R x

/-- Definitional unfolding of `operationalSol`. -/
theorem operationalSol_def (a b p l₁ l₂ u₁ du₁ u₂ du₂ : ℝ) (R : ℝ → ℝ) :
    operationalSol a b p l₁ l₂ u₁ du₁ u₂ du₂ R = fun x ↦
      let q := Real.sqrt (b + p)
      (1 / (2 * q)) * Real.exp (-(l₂ - x) * q / a) * (u₂ * q + a * du₂) +
        (1 / (2 * q)) * Real.exp (-(x - l₁) * q / a) * (u₁ * q - a * du₁) +
        R x := rfl

/-- Pointwise evaluation of `operationalSol`. -/
@[simp, grind =]
theorem operationalSol_apply (a b p l₁ l₂ u₁ du₁ u₂ du₂ : ℝ) (R : ℝ → ℝ) (x : ℝ) :
    operationalSol a b p l₁ l₂ u₁ du₁ u₂ du₂ R x =
      let q := Real.sqrt (b + p)
      (1 / (2 * q)) * Real.exp (-(l₂ - x) * q / a) * (u₂ * q + a * du₂) +
        (1 / (2 * q)) * Real.exp (-(x - l₁) * q / a) * (u₁ * q - a * du₁) +
        R x := rfl

/-- Spatial derivative formula `(eq28)` (generalized to `√(b + p)` and `Rx(x)`):
`U_x(x) = 1 / (2 a) * exp(-(l₂ - x) √(b + p) / a) * (u₂ √(b + p) + a * du₂)`
`       - 1 / (2 a) * exp(-(x - l₁) √(b + p) / a) * (u₁ √(b + p) - a * du₁) + Rx(x)`. -/
def operationalSolDeriv (a b p l₁ l₂ u₁ du₁ u₂ du₂ : ℝ) (Rx : ℝ → ℝ) (x : ℝ) : ℝ :=
  let q := Real.sqrt (b + p)
  (1 / (2 * a)) * Real.exp (-(l₂ - x) * q / a) * (u₂ * q + a * du₂) -
    (1 / (2 * a)) * Real.exp (-(x - l₁) * q / a) * (u₁ * q - a * du₁) +
    Rx x

/-- Definitional unfolding of `operationalSolDeriv`. -/
theorem operationalSolDeriv_def (a b p l₁ l₂ u₁ du₁ u₂ du₂ : ℝ) (Rx : ℝ → ℝ) :
    operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx = fun x ↦
      let q := Real.sqrt (b + p)
      (1 / (2 * a)) * Real.exp (-(l₂ - x) * q / a) * (u₂ * q + a * du₂) -
        (1 / (2 * a)) * Real.exp (-(x - l₁) * q / a) * (u₁ * q - a * du₁) +
        Rx x := rfl

/-- Pointwise evaluation of `operationalSolDeriv`. -/
@[simp, grind =]
theorem operationalSolDeriv_apply (a b p l₁ l₂ u₁ du₁ u₂ du₂ : ℝ) (Rx : ℝ → ℝ) (x : ℝ) :
    operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx x =
      let q := Real.sqrt (b + p)
      (1 / (2 * a)) * Real.exp (-(l₂ - x) * q / a) * (u₂ * q + a * du₂) -
        (1 / (2 * a)) * Real.exp (-(x - l₁) * q / a) * (u₁ * q - a * du₁) +
        Rx x := rfl

/-- Implicit Hopf–Cole Laplace-inversion ratio `(eq27)` for time-domain originals `u, ux`
whose real Laplace transforms agree with `U` and `Ux`:
`w(x, t) = -2 a^2 * (ux x t / u x t)`. -/
def hopfColeLaplaceRatio (a : ℝ) (u ux : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * a ^ 2 * ux x t / u x t

/-- Definitional unfolding of `hopfColeLaplaceRatio`. -/
theorem hopfColeLaplaceRatio_def (a : ℝ) (u ux : ℝ → ℝ → ℝ) :
    hopfColeLaplaceRatio a u ux = fun x t ↦ -2 * a ^ 2 * ux x t / u x t := rfl

/-- Pointwise evaluation of `hopfColeLaplaceRatio`. -/
@[simp, grind =]
theorem hopfColeLaplaceRatio_apply (a : ℝ) (u ux : ℝ → ℝ → ℝ) (x t : ℝ) :
    hopfColeLaplaceRatio a u ux x t = -2 * a ^ 2 * ux x t / u x t := rfl

end OperationalFormulas

end Papers.arxiv_2409_19240
