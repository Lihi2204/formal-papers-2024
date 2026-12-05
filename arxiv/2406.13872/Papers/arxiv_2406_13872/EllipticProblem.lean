module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kucherova, Gbocho M. Terasaki, Selma
   Strango, Maxime Theillard, "Least SQuares Discretizations (LSQD): a robust and versatile
   meshless paradigm for solving elliptic PDEs", arXiv:2406.13872,
   https://arxiv.org/abs/2406.13872. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elliptic Problem Formulation, Exact Benchmarks, and 2D Domains

This module formalizes the continuous second-order linear elliptic boundary value problem,
exact analytical benchmarks, and 2D test domains from Kucherova, Terasaki, Strango, and
Theillard (2024), *Least SQuares Discretizations (LSQD): a robust and versatile meshless
paradigm for solving elliptic PDEs* (`arXiv:2406.13872`).

## Main declarations

* `ellipticOperator`, `robinBoundaryOperator`, `IsClassicalEllipticSolution`: continuous
  second-order elliptic operator `a * u - μ * Δ u`, generalized Robin/Dirichlet/Neumann
  boundary operator `β * u + γ * ⟪gradient u, n⟫_ℝ`, classical `C²` solution predicate,
  linearity lemmas, and pure Neumann constant-shift kernel invariance (`a = 0`, `β = 0`).
* `exactSol1D`, `exactSol1DEuclidean`, `deriv_exactSol1D`, `deriv2_exactSol1D`,
  `ellipticOperator_exactSol1DEuclidean`: 1D Poisson Dirichlet exact benchmark
  `u(x) = sin(7x) + cos(7x)` satisfying `-Δ u = 49 u`.
* `exactSol2D`, `gradient_exactSol2D`, `laplacian_exactSol2D`, `ellipticOperator_exactSol2D`,
  `robinBoundaryOperator_exactSol2D`: 2D elliptic and Helmholtz exact benchmark
  `u(x, y) = exp(x + y)` with explicit specializations for standard elliptic (`a = 1, μ = 1`),
  Helmholtz (`a = 1, μ = -100`), Dirichlet, Neumann, standard Robin, and degenerate Robin
  boundary conditions.
* `unitSquare2D`, `octofoilLevelSet`, `octofoilDomain`, `octofoilLevelSet_bounds`,
  `ball_subset_octofoilDomain`, `octofoilDomain_subset_ball`, `octofoilDomain_subset_unitSquare2D`,
  `octofoilDomain_starShaped`, `octofoilLevelSet_polar_eq_zero_iff`: unit square `[-1, 1]²` and
  level-set octofoil domain with radial enclosure bounds, star-shapedness about the origin,
  and polar zero-level characterization.

## Source correspondence

* Section 2.1, eqs. (1)–(2): `ellipticOperator`, `robinBoundaryOperator`,
  `IsClassicalEllipticSolution`.
* Section 2.3, eq. (11): `exactSol1D`, `exactSol1DEuclidean`, and 1D Poisson identities.
* Section 4.1, eq. (21): `unitSquare2D`, `octofoilLevelSet`, `octofoilDomain`, `exactSol2D`.
* Sections 4.2–4.4: 2D elliptic, Helmholtz, Robin, degenerate Robin, and pure Neumann
  constant-shift kernel properties.
-/

@[expose] public section

namespace Papers.arxiv_2406_13872

open InnerProductSpace Laplacian
open scoped RealInnerProductSpace

section Operators

/-- Continuous second-order linear elliptic differential operator
`L u (x) = a * u(x) - μ * Δ u(x)` on `d`-dimensional Euclidean space. -/
noncomputable def ellipticOperator {d : ℕ} (a μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  a * u x - μ * Δ u x

/-- Generalized boundary differential operator
`B u (x) = β * u(x) + γ * ⟪∇ u(x), n⟫_ℝ` on `d`-dimensional Euclidean space,
specializing to Dirichlet (`γ = 0`), Neumann (`β = 0`), or Robin (`β ≠ 0, γ ≠ 0`) conditions. -/
noncomputable def robinBoundaryOperator {d : ℕ} (β γ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  β * u x + γ * ⟪gradient u x, n⟫_ℝ

/-- Predicate asserting that `u` is a classical `C²` solution to the elliptic boundary value
problem `a * u - μ * Δ u = f` on `Ω` with generalized boundary condition
`β * u + γ * ⟪∇ u, normal⟫_ℝ = g` on `∂Ω`. -/
def IsClassicalEllipticSolution {d : ℕ} (a μ β γ : ℝ)
    (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d)))
    (normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧
    (∀ x ∈ Ω, ellipticOperator a μ u x = f x) ∧
    (∀ x ∈ «∂Ω», robinBoundaryOperator β γ u x (normal x) = g x)

/-- Definitional unfolding of `ellipticOperator`. -/
theorem ellipticOperator_def {d : ℕ} (a μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator a μ u x = a * u x - μ * Δ u x :=
  rfl

/-- Definitional unfolding of `robinBoundaryOperator`. -/
theorem robinBoundaryOperator_def {d : ℕ} (β γ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOperator β γ u x n = β * u x + γ * ⟪gradient u x, n⟫_ℝ :=
  rfl

/-- Definitional equivalence for `IsClassicalEllipticSolution`. -/
theorem isClassicalEllipticSolution_iff {d : ℕ} (a μ β γ : ℝ)
    (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d)))
    (normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal f g u ↔
      ContDiffOn ℝ 2 u Ω ∧
        (∀ x ∈ Ω, ellipticOperator a μ u x = f x) ∧
        (∀ x ∈ «∂Ω», robinBoundaryOperator β γ u x (normal x) = g x) :=
  Iff.rfl

/-- Definitional unfolding of `IsClassicalEllipticSolution`. -/
theorem isClassicalEllipticSolution_def {d : ℕ} (a μ β γ : ℝ)
    (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d)))
    (normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal f g u =
      (ContDiffOn ℝ 2 u Ω ∧
        (∀ x ∈ Ω, ellipticOperator a μ u x = f x) ∧
        (∀ x ∈ «∂Ω», robinBoundaryOperator β γ u x (normal x) = g x)) :=
  rfl

private lemma gradient_add_of_differentiableAt {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradient (u + v) x = gradient u x + gradient v x := by
  simp only [gradient, fderiv_add hu hv, map_add]

private lemma gradient_sub_of_differentiableAt {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradient (u - v) x = gradient u x - gradient v x := by
  simp only [gradient, fderiv_sub hu hv, map_sub]

private lemma gradient_smul_of_differentiableAt {d : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    gradient (c • u) x = c • gradient u x := by
  simp only [gradient, fderiv_const_smul hu c, map_smul]

/-- Additivity of `ellipticOperator` on `C²` functions at a point. -/
@[simp, grind =]
theorem ellipticOperator_add {d : ℕ} (a μ : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticOperator a μ (u + v) x =
      ellipticOperator a μ u x + ellipticOperator a μ v x := by
  simp only [ellipticOperator, Pi.add_apply, hu.laplacian_add hv]
  ring

/-- Subtractivity of `ellipticOperator` on `C²` functions at a point. -/
@[simp, grind =]
theorem ellipticOperator_sub {d : ℕ} (a μ : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticOperator a μ (u - v) x =
      ellipticOperator a μ u x - ellipticOperator a μ v x := by
  simp only [ellipticOperator, Pi.sub_apply, hu.laplacian_sub hv]
  ring

/-- Scalar homogeneity of `ellipticOperator` on `C²` functions at a point. -/
@[simp, grind =]
theorem ellipticOperator_smul {d : ℕ} (a μ c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    ellipticOperator a μ (c • u) x = c * ellipticOperator a μ u x := by
  simp only [ellipticOperator, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.laplacian_smul c hu]
  ring

/-- Evaluation of `ellipticOperator` on a constant function. -/
@[simp]
theorem ellipticOperator_const {d : ℕ} (a μ c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator a μ (fun _ => c) x = a * c := by
  simp [ellipticOperator]

/-- Additivity of `robinBoundaryOperator` on differentiable functions at a point. -/
@[simp, grind =]
theorem robinBoundaryOperator_add {d : ℕ} (β γ : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x n : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    robinBoundaryOperator β γ (u + v) x n =
      robinBoundaryOperator β γ u x n + robinBoundaryOperator β γ v x n := by
  simp only [robinBoundaryOperator, Pi.add_apply,
    gradient_add_of_differentiableAt hu hv, inner_add_left]
  ring

/-- Subtractivity of `robinBoundaryOperator` on differentiable functions at a point. -/
@[simp, grind =]
theorem robinBoundaryOperator_sub {d : ℕ} (β γ : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x n : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    robinBoundaryOperator β γ (u - v) x n =
      robinBoundaryOperator β γ u x n - robinBoundaryOperator β γ v x n := by
  simp only [robinBoundaryOperator, Pi.sub_apply,
    gradient_sub_of_differentiableAt hu hv, inner_sub_left]
  ring

/-- Scalar homogeneity of `robinBoundaryOperator` on differentiable functions at a point. -/
@[simp, grind =]
theorem robinBoundaryOperator_smul {d : ℕ} (β γ c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x n : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    robinBoundaryOperator β γ (c • u) x n = c * robinBoundaryOperator β γ u x n := by
  simp only [robinBoundaryOperator, Pi.smul_apply, smul_eq_mul,
    gradient_smul_of_differentiableAt c hu, real_inner_smul_left]
  ring

/-- Evaluation of `robinBoundaryOperator` on a constant function. -/
@[simp]
theorem robinBoundaryOperator_const {d : ℕ} (β γ c : ℝ)
    (x n : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOperator β γ (fun _ => c) x n = β * c := by
  simp [robinBoundaryOperator]

/-- Specialization of `robinBoundaryOperator` to Dirichlet boundary conditions (`γ = 0`). -/
@[simp, grind =]
theorem robinBoundaryOperator_dirichlet {d : ℕ} (β : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOperator β 0 u x n = β * u x := by
  simp [robinBoundaryOperator]

/-- Specialization of `robinBoundaryOperator` to Neumann boundary conditions (`β = 0`). -/
@[simp, grind =]
theorem robinBoundaryOperator_neumann {d : ℕ} (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOperator 0 γ u x n = γ * ⟪gradient u x, n⟫_ℝ := by
  simp [robinBoundaryOperator]

private lemma fderiv_add_const_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (c : F) :
    fderiv ℝ (fun y => u y + c) = fderiv ℝ u := by
  ext y v
  rw [fderiv_add_const c]

private lemma laplacian_add_const_eq {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y => u y + c) x = Δ u x := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo,
    fderiv_add_const_eq]

private lemma gradient_add_const_eq {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => u y + c) x = gradient u x := by
  simp only [gradient, fderiv_add_const_eq]

/-- Pure Neumann constant-shift invariance of the interior elliptic operator (`a = 0`):
shifting `u` by a constant `c` leaves `ellipticOperator 0 μ u` unchanged. -/
theorem ellipticOperator_pureNeumann_add_const {d : ℕ} (μ c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator 0 μ (fun y => u y + c) x = ellipticOperator 0 μ u x := by
  simp only [ellipticOperator, zero_mul, zero_sub, laplacian_add_const_eq]

/-- Pure Neumann constant-shift invariance of the boundary operator (`β = 0`):
shifting `u` by a constant `c` leaves `robinBoundaryOperator 0 γ u` unchanged. -/
theorem robinBoundaryOperator_pureNeumann_add_const {d : ℕ} (γ c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOperator 0 γ (fun y => u y + c) x n = robinBoundaryOperator 0 γ u x n := by
  simp only [robinBoundaryOperator, zero_mul, zero_add, gradient_add_const_eq]

/-- Pure Neumann constant-shift kernel invariance for classical solutions (`a = 0`, `β = 0`):
any constant shift `u + c` of a classical pure-Neumann Poisson solution solves the same
interior and boundary equations. -/
theorem IsClassicalEllipticSolution.pureNeumann_add_const {d : ℕ} (μ γ c : ℝ)
    {Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d))}
    {normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f g u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalEllipticSolution 0 μ 0 γ Ω «∂Ω» normal f g u) :
    IsClassicalEllipticSolution 0 μ 0 γ Ω «∂Ω» normal f g (fun y => u y + c) := by
  refine ⟨hu.1.add contDiffOn_const, ?_, ?_⟩
  · intro x hx
    rw [ellipticOperator_pureNeumann_add_const]
    exact hu.2.1 x hx
  · intro x hx
    rw [robinBoundaryOperator_pureNeumann_add_const]
    exact hu.2.2 x hx

/-- Superposition (additivity) of classical elliptic solutions on an open domain `Ω`,
assuming differentiability of both solutions at boundary points `∂Ω`. -/
theorem IsClassicalEllipticSolution.add {d : ℕ} (a μ β γ : ℝ)
    {Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f₁ f₂ g₁ g₂ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal f₁ g₁ u₁)
    (hu₂ : IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal f₂ g₂ u₂)
    (hb₁ : ∀ x ∈ «∂Ω», DifferentiableAt ℝ u₁ x)
    (hb₂ : ∀ x ∈ «∂Ω», DifferentiableAt ℝ u₂ x) :
    IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal (f₁ + f₂) (g₁ + g₂) (u₁ + u₂) := by
  refine ⟨hu₁.1.add hu₂.1, ?_, ?_⟩
  · intro x hx
    have hc₁ : ContDiffAt ℝ 2 u₁ x := hu₁.1.contDiffAt (hΩ.mem_nhds hx)
    have hc₂ : ContDiffAt ℝ 2 u₂ x := hu₂.1.contDiffAt (hΩ.mem_nhds hx)
    rw [ellipticOperator_add a μ hc₁ hc₂, Pi.add_apply, hu₁.2.1 x hx, hu₂.2.1 x hx]
  · intro x hx
    rw [robinBoundaryOperator_add β γ (hb₁ x hx) (hb₂ x hx), Pi.add_apply,
      hu₁.2.2 x hx, hu₂.2.2 x hx]

/-- Subtractivity of classical elliptic solutions on an open domain `Ω`,
assuming differentiability of both solutions at boundary points `∂Ω`. -/
theorem IsClassicalEllipticSolution.sub {d : ℕ} (a μ β γ : ℝ)
    {Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f₁ f₂ g₁ g₂ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal f₁ g₁ u₁)
    (hu₂ : IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal f₂ g₂ u₂)
    (hb₁ : ∀ x ∈ «∂Ω», DifferentiableAt ℝ u₁ x)
    (hb₂ : ∀ x ∈ «∂Ω», DifferentiableAt ℝ u₂ x) :
    IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal (f₁ - f₂) (g₁ - g₂) (u₁ - u₂) := by
  refine ⟨hu₁.1.sub hu₂.1, ?_, ?_⟩
  · intro x hx
    have hc₁ : ContDiffAt ℝ 2 u₁ x := hu₁.1.contDiffAt (hΩ.mem_nhds hx)
    have hc₂ : ContDiffAt ℝ 2 u₂ x := hu₂.1.contDiffAt (hΩ.mem_nhds hx)
    rw [ellipticOperator_sub a μ hc₁ hc₂, Pi.sub_apply, hu₁.2.1 x hx, hu₂.2.1 x hx]
  · intro x hx
    rw [robinBoundaryOperator_sub β γ (hb₁ x hx) (hb₂ x hx), Pi.sub_apply,
      hu₁.2.2 x hx, hu₂.2.2 x hx]

/-- Scalar homogeneity of classical elliptic solutions on an open domain `Ω`,
assuming differentiability at boundary points `∂Ω`. -/
theorem IsClassicalEllipticSolution.smul {d : ℕ} (a μ β γ c : ℝ)
    {Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f g u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal f g u)
    (hb : ∀ x ∈ «∂Ω», DifferentiableAt ℝ u x) :
    IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal (c • f) (c • g) (c • u) := by
  refine ⟨hu.1.const_smul c, ?_, ?_⟩
  · intro x hx
    have hc : ContDiffAt ℝ 2 u x := hu.1.contDiffAt (hΩ.mem_nhds hx)
    rw [ellipticOperator_smul a μ c hc, Pi.smul_apply, smul_eq_mul, hu.2.1 x hx]
  · intro x hx
    rw [robinBoundaryOperator_smul β γ c (hb x hx), Pi.smul_apply, smul_eq_mul, hu.2.2 x hx]

end Operators

section Benchmark1D

/-- Exact 1D benchmark solution `u(x) = sin(7x) + cos(7x)` for the 1D Dirichlet Poisson
problem on `[0, 1]`. -/
noncomputable def exactSol1D (x : ℝ) : ℝ :=
  Real.sin (7 * x) + Real.cos (7 * x)

/-- Lift of `exactSol1D` to `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def exactSol1DEuclidean (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  exactSol1D (x 0)

/-- Smoothness (`C^∞`) of `exactSol1D` on `ℝ`. -/
theorem contDiff_exactSol1D : ContDiff ℝ ⊤ exactSol1D :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).add
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_seven_mul (x : ℝ) : HasDerivAt (fun t : ℝ => 7 * t) 7 x := by
  simpa using (hasDerivAt_id x).const_mul 7

/-- First derivative of `exactSol1D`. -/
theorem hasDerivAt_exactSol1D (x : ℝ) :
    HasDerivAt exactSol1D (7 * Real.cos (7 * x) - 7 * Real.sin (7 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (7 * t)) (Real.cos (7 * x) * 7) x :=
    (hasDerivAt_seven_mul x).sin
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (7 * t)) (-Real.sin (7 * x) * 7) x :=
    (hasDerivAt_seven_mul x).cos
  have hadd : HasDerivAt exactSol1D (Real.cos (7 * x) * 7 + -Real.sin (7 * x) * 7) x :=
    h1.add h2
  convert hadd using 1
  ring

/-- First derivative `deriv exactSol1D x = 7 * cos(7x) - 7 * sin(7x)`. -/
@[simp]
theorem deriv_exactSol1D (x : ℝ) :
    deriv exactSol1D x = 7 * Real.cos (7 * x) - 7 * Real.sin (7 * x) :=
  (hasDerivAt_exactSol1D x).deriv

/-- Second derivative `deriv (deriv exactSol1D) x = -49 * exactSol1D x`. -/
@[simp]
theorem deriv2_exactSol1D (x : ℝ) :
    deriv (deriv exactSol1D) x = -49 * exactSol1D x := by
  have hfn : deriv exactSol1D = fun t : ℝ => 7 * Real.cos (7 * t) - 7 * Real.sin (7 * t) :=
    funext deriv_exactSol1D
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => 7 * Real.cos (7 * t))
      (7 * (-Real.sin (7 * x) * 7)) x :=
    (hasDerivAt_seven_mul x).cos.const_mul 7
  have h2 : HasDerivAt (fun t : ℝ => 7 * Real.sin (7 * t))
      (7 * (Real.cos (7 * x) * 7)) x :=
    (hasDerivAt_seven_mul x).sin.const_mul 7
  have hsub : HasDerivAt (fun t : ℝ => 7 * Real.cos (7 * t) - 7 * Real.sin (7 * t))
      (7 * (-Real.sin (7 * x) * 7) - 7 * (Real.cos (7 * x) * 7)) x :=
    h1.sub h2
  rw [hsub.deriv, exactSol1D]
  ring

private noncomputable def coordProj1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)

private lemma coordProj1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coordProj1D x = x 0 := by
  change ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, x⟫_ℝ = x 0
  exact EuclideanSpace.basisFun_inner (Fin 1) ℝ x 0

/-- Smoothness (`C^∞`) of `exactSol1DEuclidean` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_exactSol1DEuclidean : ContDiff ℝ ⊤ exactSol1DEuclidean := by
  have h : exactSol1DEuclidean = exactSol1D ∘ coordProj1D := by
    ext x
    simp [exactSol1DEuclidean, coordProj1D_apply]
  rw [h]
  exact contDiff_exactSol1D.comp coordProj1D.contDiff

/-- Laplacian of `exactSol1DEuclidean`: `Δ exactSol1DEuclidean x = -49 * exactSol1DEuclidean x`. -/
@[simp]
theorem laplacian_exactSol1DEuclidean (x : EuclideanSpace ℝ (Fin 1)) :
    Δ exactSol1DEuclidean x = -49 * exactSol1DEuclidean x := by
  have h1 : ∀ y, HasFDerivAt exactSol1DEuclidean
      ((deriv exactSol1D (y 0)) • coordProj1D) y := by
    intro y
    have hs : HasDerivAt exactSol1D (deriv exactSol1D (coordProj1D y)) (coordProj1D y) := by
      rw [deriv_exactSol1D]
      exact hasDerivAt_exactSol1D (coordProj1D y)
    have hf : HasFDerivAt (exactSol1D ∘ coordProj1D)
        ((deriv exactSol1D (coordProj1D y)) • coordProj1D) y :=
      hs.comp_hasFDerivAt y coordProj1D.hasFDerivAt
    convert hf using 1
    · ext z
      simp [exactSol1DEuclidean, coordProj1D_apply]
    · simp [coordProj1D_apply]
  have hfderiv : fderiv ℝ exactSol1DEuclidean =
      fun y => (deriv exactSol1D (coordProj1D y)) • coordProj1D := by
    ext y v
    rw [(h1 y).fderiv]
    simp [coordProj1D_apply]
  have h2 : HasFDerivAt (fderiv ℝ exactSol1DEuclidean)
      (((deriv (deriv exactSol1D) (coordProj1D x)) • coordProj1D).smulRight coordProj1D) x := by
    rw [hfderiv]
    have hd1 : Differentiable ℝ (deriv exactSol1D) := by
      rw [show deriv exactSol1D = fun t => 7 * Real.cos (7 * t) - 7 * Real.sin (7 * t) from
        funext deriv_exactSol1D]
      fun_prop
    have hs2 : HasDerivAt (deriv exactSol1D)
        (deriv (deriv exactSol1D) (coordProj1D x)) (coordProj1D x) :=
      (hd1 (coordProj1D x)).hasDerivAt
    exact (hs2.comp_hasFDerivAt x coordProj1D.hasFDerivAt).smul_const coordProj1D
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis exactSol1DEuclidean
    (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, h2.fderiv]
  simp [coordProj1D_apply, exactSol1DEuclidean]

/-- 1D Poisson equation evaluation:
`ellipticOperator 0 1 exactSol1DEuclidean x = 49 * exactSol1DEuclidean x`. -/
theorem ellipticOperator_exactSol1DEuclidean (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticOperator 0 1 exactSol1DEuclidean x = 49 * exactSol1DEuclidean x := by
  simp only [ellipticOperator, zero_mul, zero_sub, laplacian_exactSol1DEuclidean]
  ring

/-- `exactSol1DEuclidean` is a classical solution to the 1D Dirichlet Poisson problem
`-Δ u = 49 * u` on `Ω` with `u = g` on `∂Ω`. -/
theorem isClassicalEllipticSolution_exactSol1DEuclidean
    (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin 1)))
    (normal : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    IsClassicalEllipticSolution 0 1 1 0 Ω «∂Ω» normal
      (fun x => 49 * exactSol1DEuclidean x) exactSol1DEuclidean exactSol1DEuclidean := by
  refine ⟨(contDiff_exactSol1DEuclidean.of_le le_top).contDiffOn, ?_, ?_⟩
  · intro x _
    exact ellipticOperator_exactSol1DEuclidean x
  · intro x _
    simp

end Benchmark1D

section Benchmark2D

/-- Exact 2D benchmark solution `u(x, y) = exp(x + y)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exactSol2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (x 0 + x 1)

private noncomputable def onesVec2D : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private noncomputable def sumProj2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ onesVec2D

private lemma sumProj2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sumProj2D x = x 0 + x 1 := by
  simp [sumProj2D, onesVec2D, PiLp.inner_apply, Fin.sum_univ_two]

/-- Smoothness (`C^∞`) of `exactSol2D` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_exactSol2D : ContDiff ℝ ⊤ exactSol2D := by
  have h : exactSol2D = Real.exp ∘ sumProj2D := by
    ext x
    simp [exactSol2D, sumProj2D_apply]
  rw [h]
  exact Real.contDiff_exp.comp sumProj2D.contDiff

private lemma hasFDerivAt_exactSol2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exactSol2D (exactSol2D x • sumProj2D) x := by
  have h : exactSol2D = fun y => Real.exp (sumProj2D y) := by
    ext y
    simp [exactSol2D, sumProj2D_apply]
  rw [h]
  simpa [sumProj2D_apply] using sumProj2D.hasFDerivAt.exp

/-- Gradient of `exactSol2D`: `∇ exactSol2D x = (exp(x₀ + x₁), exp(x₀ + x₁))`. -/
@[simp]
theorem gradient_exactSol2D (x : EuclideanSpace ℝ (Fin 2)) :
    gradient exactSol2D x = WithLp.toLp 2 ![exactSol2D x, exactSol2D x] := by
  have hdual : (toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (exactSol2D x • onesVec2D) = exactSol2D x • sumProj2D := by
    ext v
    simp [sumProj2D]
  have hg : HasGradientAt exactSol2D (exactSol2D x • onesVec2D) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact hasFDerivAt_exactSol2D x
  rw [hg.gradient]
  ext i
  fin_cases i <;> simp [onesVec2D]

/-- Laplacian of `exactSol2D`: `Δ exactSol2D x = 2 * exactSol2D x`. -/
@[simp]
theorem laplacian_exactSol2D (x : EuclideanSpace ℝ (Fin 2)) :
    Δ exactSol2D x = 2 * exactSol2D x := by
  have hfderiv : fderiv ℝ exactSol2D = fun y => exactSol2D y • sumProj2D := by
    ext y v
    rw [(hasFDerivAt_exactSol2D y).fderiv]
  have h2 : HasFDerivAt (fderiv ℝ exactSol2D)
      ((exactSol2D x • sumProj2D).smulRight sumProj2D) x := by
    rw [hfderiv]
    exact (hasFDerivAt_exactSol2D x).smul_const sumProj2D
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis exactSol2D
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    bilinearIteratedFDerivTwo, h2.fderiv]
  simp [sumProj2D_apply]
  ring

/-- General elliptic operator evaluation on `exactSol2D`:
`ellipticOperator a μ exactSol2D x = (a - 2 * μ) * exactSol2D x`. -/
theorem ellipticOperator_exactSol2D (a μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticOperator a μ exactSol2D x = (a - 2 * μ) * exactSol2D x := by
  simp only [ellipticOperator, laplacian_exactSol2D]
  ring

/-- Standard 2D elliptic benchmark (`a = 1, μ = 1`):
`ellipticOperator 1 1 exactSol2D x = -exactSol2D x`. -/
theorem ellipticOperator_exactSol2D_one_one (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticOperator 1 1 exactSol2D x = -exactSol2D x := by
  rw [ellipticOperator_exactSol2D]
  ring

/-- 2D Helmholtz benchmark (`a = 1, μ = -100`):
`ellipticOperator 1 (-100) exactSol2D x = 201 * exactSol2D x`. -/
theorem ellipticOperator_exactSol2D_helmholtz (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticOperator 1 (-100) exactSol2D x = 201 * exactSol2D x := by
  rw [ellipticOperator_exactSol2D]
  ring

/-- General boundary operator evaluation on `exactSol2D`:
`robinBoundaryOperator β γ exactSol2D x n = (β + γ * (n 0 + n 1)) * exactSol2D x`. -/
theorem robinBoundaryOperator_exactSol2D (β γ : ℝ) (x n : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOperator β γ exactSol2D x n = (β + γ * (n 0 + n 1)) * exactSol2D x := by
  simp only [robinBoundaryOperator, gradient_exactSol2D, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Dirichlet boundary operator specialization (`β = 1, γ = 0`) on `exactSol2D`. -/
theorem robinBoundaryOperator_exactSol2D_dirichlet (x n : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOperator 1 0 exactSol2D x n = exactSol2D x := by
  rw [robinBoundaryOperator_exactSol2D]
  ring

/-- Neumann boundary operator specialization (`β = 0, γ = 1`) on `exactSol2D`. -/
theorem robinBoundaryOperator_exactSol2D_neumann (x n : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOperator 0 1 exactSol2D x n = (n 0 + n 1) * exactSol2D x := by
  rw [robinBoundaryOperator_exactSol2D]
  ring

/-- Standard Robin boundary operator specialization (`β = 1, γ = 1`) on `exactSol2D`. -/
theorem robinBoundaryOperator_exactSol2D_robin (x n : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOperator 1 1 exactSol2D x n = (1 + n 0 + n 1) * exactSol2D x := by
  rw [robinBoundaryOperator_exactSol2D]
  ring

/-- Degenerate Robin boundary operator specialization (`β = 1, γ = -1`) on `exactSol2D`. -/
theorem robinBoundaryOperator_exactSol2D_degenerateRobin (x n : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryOperator 1 (-1) exactSol2D x n = (1 - n 0 - n 1) * exactSol2D x := by
  rw [robinBoundaryOperator_exactSol2D]
  ring

/-- `exactSol2D` is a classical solution to the 2D elliptic/Helmholtz boundary value problem
on arbitrary `Ω` and `∂Ω` with exact right-hand sides `f` and `g`. -/
theorem isClassicalEllipticSolution_exactSol2D (a μ β γ : ℝ)
    (Ω «∂Ω» : Set (EuclideanSpace ℝ (Fin 2)))
    (normal : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsClassicalEllipticSolution a μ β γ Ω «∂Ω» normal
      (fun x => (a - 2 * μ) * exactSol2D x)
      (fun x => (β + γ * (normal x 0 + normal x 1)) * exactSol2D x)
      exactSol2D := by
  refine ⟨(contDiff_exactSol2D.of_le le_top).contDiffOn, ?_, ?_⟩
  · intro x _
    exact ellipticOperator_exactSol2D a μ x
  · intro x _
    exact robinBoundaryOperator_exactSol2D β γ x (normal x)

end Benchmark2D

section Domains2D

/-- Unit square domain `[-1, 1] × [-1, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Octofoil level-set function
`φ(x, y) = -(4/5 + (4/25) * sin(8 * arctan(y / x))) + √(x² + y²)`. -/
noncomputable def octofoilLevelSet (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(4 / 5 + 4 / 25 * Real.sin (8 * Real.arctan (x 1 / x 0))) +
    Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Interior octofoil domain `{x | octofoilLevelSet x < 0}` centered at the origin. -/
def octofoilDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | octofoilLevelSet x < 0}

private lemma norm_eq_sqrt_sq_add_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Evaluation of `octofoilLevelSet` at the origin: `octofoilLevelSet 0 = -(4 / 5)`. -/
@[simp]
theorem octofoilLevelSet_zero : octofoilLevelSet 0 = -(4 / 5) := by
  simp [octofoilLevelSet]

/-- The origin lies strictly inside `octofoilDomain`. -/
theorem zero_mem_octofoilDomain : (0 : EuclideanSpace ℝ (Fin 2)) ∈ octofoilDomain := by
  change octofoilLevelSet 0 < 0
  rw [octofoilLevelSet_zero]
  norm_num

/-- Two-sided radial enclosure bounds for `octofoilLevelSet`:
`‖x‖ - 24 / 25 ≤ octofoilLevelSet x ≤ ‖x‖ - 16 / 25`. -/
theorem octofoilLevelSet_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ - 24 / 25 ≤ octofoilLevelSet x ∧ octofoilLevelSet x ≤ ‖x‖ - 16 / 25 := by
  rw [octofoilLevelSet, ← norm_eq_sqrt_sq_add_sq]
  have h1 : -1 ≤ Real.sin (8 * Real.arctan (x 1 / x 0)) := Real.neg_one_le_sin _
  have h2 : Real.sin (8 * Real.arctan (x 1 / x 0)) ≤ 1 := Real.sin_le_one _
  constructor <;> linarith

/-- Inner open disk `B(0, 16/25)` is contained in `octofoilDomain`. -/
theorem ball_subset_octofoilDomain :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (16 / 25) ⊆ octofoilDomain := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  change octofoilLevelSet x < 0
  linarith [(octofoilLevelSet_bounds x).2]

/-- `octofoilDomain` is contained in the open disk `B(0, 24/25)`. -/
theorem octofoilDomain_subset_ball :
    octofoilDomain ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (24 / 25) := by
  intro x hx
  change octofoilLevelSet x < 0 at hx
  rw [Metric.mem_ball, dist_zero_right]
  linarith [(octofoilLevelSet_bounds x).1]

/-- `octofoilDomain` is contained in `unitSquare2D` (`[-1, 1]²`). -/
theorem octofoilDomain_subset_unitSquare2D : octofoilDomain ⊆ unitSquare2D := by
  intro x hx
  have hball : ‖x‖ < 24 / 25 := by
    simpa [Metric.mem_ball, dist_zero_right] using octofoilDomain_subset_ball hx
  have h0 : |x 0| ≤ 1 := by
    have := PiLp.norm_apply_le x 0
    rw [Real.norm_eq_abs] at this
    linarith
  have h1 : |x 1| ≤ 1 := by
    have := PiLp.norm_apply_le x 1
    rw [Real.norm_eq_abs] at this
    linarith
  exact ⟨abs_le.mp h0, abs_le.mp h1⟩

/-- `octofoilDomain` is star-shaped with respect to the origin:
if `x ∈ octofoilDomain` and `0 ≤ t ≤ 1`, then `t • x ∈ octofoilDomain`. -/
theorem octofoilDomain_starShaped :
    ∀ x ∈ octofoilDomain, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t • x) ∈ octofoilDomain := by
  intro x hx t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · simpa using zero_mem_octofoilDomain
  · change octofoilLevelSet (t • x) < 0
    change octofoilLevelSet x < 0 at hx
    have hdiv : (t • x) 1 / (t • x) 0 = x 1 / x 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_div_mul_left (x 1) (x 0) htpos.ne'
    have hsqrt : Real.sqrt ((t • x) 0 ^ 2 + (t • x) 1 ^ 2) =
        t * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [show (t * x 0) ^ 2 + (t * x 1) ^ 2 = t ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]
    have hle : t * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2
    rw [octofoilLevelSet, hdiv, hsqrt]
    rw [octofoilLevelSet] at hx
    linarith

private lemma sin_eight_mul_arctan_div (r θ : ℝ) (hr : 0 < r) :
    Real.sin (8 * Real.arctan ((r * Real.sin θ) / (r * Real.cos θ))) =
      Real.sin (8 * θ) := by
  by_cases hcos : Real.cos θ = 0
  · simp only [hcos, mul_zero, div_zero, Real.arctan_zero, Real.sin_zero]
    have h2 : Real.sin (2 * θ) = 0 := by
      rw [Real.sin_two_mul, hcos, mul_zero]
    have h4 : Real.sin (4 * θ) = 0 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, h2, mul_zero, zero_mul]
    rw [show 8 * θ = 2 * (4 * θ) by ring, Real.sin_two_mul, h4, mul_zero, zero_mul]
  · have hdiv : (r * Real.sin θ) / (r * Real.cos θ) = Real.tan θ := by
      rw [mul_div_mul_left _ _ hr.ne', Real.tan_eq_sin_div_cos]
    rw [hdiv]
    set α := Real.arctan (Real.tan θ)
    have htan : Real.tan α = Real.tan θ := Real.tan_arctan (Real.tan θ)
    have hcosα : Real.cos α ≠ 0 := (Real.cos_arctan_pos (Real.tan θ)).ne'
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hcosα hcos] at htan
    have hsin_sub : Real.sin (α - θ) = 0 := by
      rw [Real.sin_sub]
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
    have h8 : 8 * α = 8 * θ + ((4 * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    rw [h8, Real.sin_add_int_mul_two_pi]

/-- Polar evaluation of `octofoilLevelSet`: for `r > 0` and `θ : ℝ`,
`octofoilLevelSet (r cos θ, r sin θ) = -(4 / 5 + 4 / 25 * sin(8 θ)) + r`. -/
theorem octofoilLevelSet_polar (r θ : ℝ) (hr : 0 < r) :
    octofoilLevelSet (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      -(4 / 5 + 4 / 25 * Real.sin (8 * θ)) + r := by
  simp only [octofoilLevelSet, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [sin_eight_mul_arctan_div r θ hr]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hr.le]

/-- Polar zero-level characterization of the octofoil boundary:
for `r > 0` and `θ : ℝ`, `(r cos θ, r sin θ)` lies on the zero level set
if and only if `r = 4 / 5 + 4 / 25 * sin(8 θ)`. -/
theorem octofoilLevelSet_polar_eq_zero_iff (r θ : ℝ) (hr : 0 < r) :
    octofoilLevelSet (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) = 0 ↔
      r = 4 / 5 + 4 / 25 * Real.sin (8 * θ) := by
  rw [octofoilLevelSet_polar r θ hr]
  constructor <;> intro h <;> linarith

end Domains2D

end Papers.arxiv_2406_13872
