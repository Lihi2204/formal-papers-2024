module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caldana, Paola F. Antonietti, Luca
   Dede', "Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of
   Conservation Laws using Physics-Informed Machine Learning", arXiv:2402.16517,
   https://arxiv.org/abs/2402.16517, DOI: https://doi.org/10.1016/j.jcp.2024.113476. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Shared Carriers and Operators for Neural Artificial Viscosity in Discontinuous Galerkin Schemes

Foundational definitions and algebraic/analytic APIs shared across the formalization of
Matteo Caldana, Paola F. Antonietti, and Luca Dede', *"Discovering Artificial Viscosity Models for
Discontinuous Galerkin Approximation of Conservation Laws using Physics-Informed Machine Learning"*
(`arXiv:2402.16517`, *Journal of Computational Physics*, DOI `10.1016/j.jcp.2024.113476`).

## Main declarations

* **Coordinate partial derivatives, strong conservation law, and boundary conditions**:
  `coordSlice`, `DifferentiableCoordAt`, `coordPartial`, `spatialGradMatrix`,
  `convectionDiffusionFlux`, `IsStrongConvectionDiffusionSol`, `IsMixedBoundaryPartition`,
  `not_isMixedBoundaryPartition_self_frontier`, `HasMixedDirichletNeumannBC`, `HasSpatialPeriod`.
* **Broken polynomial spaces, oriented DG faces, and 1D uniform Legendre meshes**:
  `evalMvPolyEuclid`, `brokenPolySubmodule`, `brokenVecPolySubmodule`, `OrientedFace`, `pt1D`,
  `isMixedBoundaryPartition_openInterval1D_pureDirichlet`,
  `isMixedBoundaryPartition_openInterval1D_leftDirichletRightNeumann`,
  `uniformIntervalNode`, `uniformIntervalCell`, `uniformIntervalCells`, `uniformPeriodicFace1D`,
  `localLegendreMode1D`, `localLegendreBasis1D`.
* **Frobenius matrix contraction, adaptive CFL timestep, and Courant number**:
  `frobeniusInner`, `cflDenom`, `cflTimeStep`, `courantNumber`, `eulerHeatRatio`.
* **Discrete `q`-norms and training checkpoint state**:
  `vecQNormPow`, `vecQNorm`, `TrainingCheckpoint`, `TrainingCheckpoint.init`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec:math-model}`, lines 135–274), Section 3.3,
  Section 4, and Section 5.2 (`lines 999, 1089`).

## Formalization Notes

Note: Line 187 of `main.tex` writes $\boldsymbol{V}_k^h = [X_k^h]^d$ using spatial dimension $d$
rather than state dimension $m$, whereas lines 137 and 226 specify $m$ conserved components;
`brokenVecPolySubmodule` takes $m$ explicitly so scalar ($m = 1$) and vectorial ($m = 3, 4$)
conservation laws are both accommodated uniformly.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2402_16517

/-! ### Coordinate Partial Derivatives and Strong Conservation Laws -/

section CoordinateCalculus

/-- Affine line `s ↦ x + s • e_j` passing through `x : EuclideanSpace ℝ (Fin d)` in coordinate
direction `j : Fin d`. -/
def coordSlice {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + s • EuclideanSpace.single j (1 : ℝ)

theorem coordSlice_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    coordSlice x j s = x + s • EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem coordSlice_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordSlice x j 0 = x := by
  simp [coordSlice_def]

@[simp, grind =]
theorem coordSlice_add {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s₁ s₂ : ℝ) :
    coordSlice (coordSlice x j s₁) j s₂ = coordSlice x j (s₁ + s₂) := by
  rw [coordSlice_def, coordSlice_def, coordSlice_def, add_smul, add_assoc]

/-- Differentiability of `g : EuclideanSpace ℝ (Fin d) → ℝ` along coordinate `j` at `x`. -/
def DifferentiableCoordAt {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : Prop :=
  DifferentiableAt ℝ (fun s ↦ g (coordSlice x j s)) 0

@[simp, grind =]
theorem differentiableCoordAt_iff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} :
    DifferentiableCoordAt g x j ↔ DifferentiableAt ℝ (fun s ↦ g (coordSlice x j s)) 0 :=
  Iff.rfl

/-- Coordinate partial derivative `∂_{x_j} g(x)` defined via the directional slice `coordSlice`. -/
def coordPartial {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ g (coordSlice x j s)) 0

theorem coordPartial_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial g j x = deriv (fun s ↦ g (coordSlice x j s)) 0 := rfl

/-- If `s ↦ g (coordSlice x j s)` has derivative `d'` at `0`, then `coordPartial g j x = d'`. -/
theorem coordPartial_eq_of_hasDerivAt {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} {d' : ℝ}
    (h : HasDerivAt (fun s ↦ g (coordSlice x j s)) d' 0) :
    coordPartial g j x = d' :=
  h.deriv

/-- If `s ↦ g (coordSlice x j s)` has derivative `d'` at `0`, then `DifferentiableCoordAt g x j`. -/
theorem differentiableCoordAt_of_hasDerivAt {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} {d' : ℝ}
    (h : HasDerivAt (fun s ↦ g (coordSlice x j s)) d' 0) :
    DifferentiableCoordAt g x j :=
  h.differentiableAt

/-- Every Fréchet-differentiable scalar field at `x` is coordinate-differentiable in every
direction `j`, with `coordPartial g j x = fderiv ℝ g x (EuclideanSpace.single j 1)`. -/
theorem DifferentiableAt.differentiableCoordAt_and_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    DifferentiableCoordAt g x j ∧
      coordPartial g j x = fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) := by
  let Lslice : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))
  have hslice := (Lslice.hasFDerivAt (x := (0 : ℝ))).const_add x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + Lslice 0) := by
    simpa only [map_zero, add_zero] using hg.hasFDerivAt
  have hcomp := (hg'.comp (0 : ℝ) hslice).hasDerivAt
  have hfun : (g ∘ fun s : ℝ ↦ x + Lslice s) = fun s ↦ g (coordSlice x j s) := by
    funext s
    simp [Function.comp_apply, coordSlice_def, Lslice]
  have hval : (fderiv ℝ g x).comp Lslice 1 = fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) := by
    simp [Lslice]
  rw [hfun, hval] at hcomp
  exact ⟨differentiableCoordAt_of_hasDerivAt hcomp, coordPartial_eq_of_hasDerivAt hcomp⟩

@[simp]
theorem coordPartial_const {d : ℕ} (c : ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun _ ↦ c) j x = 0 := by
  simp [coordPartial_def]

/-- Spatial Jacobian matrix `∇w(x) ∈ ℝ^{m × d}` of a vector field
`w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ`, with `(r, j)` entry `∂_{x_j} w_r(x)`. -/
def spatialGradMatrix {d m : ℕ} (w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun r j ↦ coordPartial (fun z ↦ w z r) j x

theorem spatialGradMatrix_def {d m : ℕ} (w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradMatrix w x = Matrix.of fun r j ↦ coordPartial (fun z ↦ w z r) j x := rfl

@[simp, grind =]
theorem spatialGradMatrix_apply {d m : ℕ} (w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin m) (j : Fin d) :
    spatialGradMatrix w x r j = coordPartial (fun z ↦ w z r) j x := rfl

@[simp]
theorem spatialGradMatrix_const {d m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradMatrix (fun _ ↦ c) x = 0 := by
  ext r j
  simp

/-- Combined viscous-plus-convective flux `-μ(u(x, t)) ∇u(x, t) + f(u(x, t)) ∈ ℝ^{m × d}`
inside the spatial divergence of a convection–diffusion conservation law. -/
def convectionDiffusionFlux {d m : ℕ} (μ : (Fin m → ℝ) → ℝ)
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  -μ (u x t) • spatialGradMatrix (fun z ↦ u z t) x + f (u x t)

theorem convectionDiffusionFlux_def {d m : ℕ} (μ : (Fin m → ℝ) → ℝ)
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    convectionDiffusionFlux μ f u x t =
      -μ (u x t) • spatialGradMatrix (fun z ↦ u z t) x + f (u x t) := rfl

@[simp, grind =]
theorem convectionDiffusionFlux_apply {d m : ℕ} (μ : (Fin m → ℝ) → ℝ)
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (r : Fin m) (j : Fin d) :
    convectionDiffusionFlux μ f u x t r j =
      -μ (u x t) * coordPartial (fun z ↦ u z t r) j x + f (u x t) r j := by
  simp [convectionDiffusionFlux_def]

@[simp]
theorem convectionDiffusionFlux_zero_visc {d m : ℕ}
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    convectionDiffusionFlux (fun _ ↦ 0) f u x t = f (u x t) := by
  ext r j
  simp

/-- Classical strong solution of the nonlinear convection–diffusion conservation law
`∂_t u + ∇ · (-μ(u) ∇u + f(u)) = 0` on `Ω × (0, T]` (`T > 0`) with initial state
`u(x, 0) = u₀(x)` on `Ω`, guarding temporal and spatial differentiability of all differentiated
terms so totalized derivatives cannot evaluate trivially. -/
def IsStrongConvectionDiffusionSol {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (μ : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ) : Prop :=
  0 < T ∧
    (∀ x ∈ Ω, u x 0 = u₀ x) ∧
    ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ r : Fin m,
      DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
      (∀ j : Fin d,
        (∀ᶠ s in nhds (0 : ℝ),
          μ (u (coordSlice x j s) t) = 0 ∨
            DifferentiableCoordAt (fun z ↦ u z t r) (coordSlice x j s) j) ∧
        DifferentiableCoordAt (fun z ↦ convectionDiffusionFlux μ f u z t r j) x j) ∧
      deriv (fun s ↦ u x s r) t +
        (∑ j : Fin d,
          coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r j) j x) = 0

@[grind =]
theorem isStrongConvectionDiffusionSol_iff {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {μ : (Fin m → ℝ) → ℝ} {f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ} :
    IsStrongConvectionDiffusionSol Ω T μ f u₀ u ↔
      0 < T ∧
        (∀ x ∈ Ω, u x 0 = u₀ x) ∧
        ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, ∀ r : Fin m,
          DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
          (∀ j : Fin d,
            (∀ᶠ s in nhds (0 : ℝ),
              μ (u (coordSlice x j s) t) = 0 ∨
                DifferentiableCoordAt (fun z ↦ u z t r) (coordSlice x j s) j) ∧
            DifferentiableCoordAt (fun z ↦ convectionDiffusionFlux μ f u z t r j) x j) ∧
          deriv (fun s ↦ u x s r) t +
            (∑ j : Fin d,
              coordPartial (fun z ↦ convectionDiffusionFlux μ f u z t r j) j x) = 0 :=
  Iff.rfl

/-- Every spatially and temporally constant state `u(x, t) = c` is a classical strong solution of
the convection–diffusion conservation law on `Ω` for any `T > 0`, viscosity `μ`, and flux `f`. -/
theorem isStrongConvectionDiffusionSol_const {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {T : ℝ} (hT : 0 < T) (μ : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (c : Fin m → ℝ) :
    IsStrongConvectionDiffusionSol Ω T μ f (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨hT, fun _ _ ↦ rfl, fun x _ t _ r ↦ ⟨differentiableAt_const (c r), fun j ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · exact Eventually.of_forall fun s ↦ Or.inr (differentiableAt_const (c r))
  · simp only [DifferentiableCoordAt, convectionDiffusionFlux_apply, coordPartial_const, mul_zero,
      zero_add]
    exact differentiableAt_const (f c r j)
  · simp [convectionDiffusionFlux_apply]

/-- Boundary partition condition for mixed Dirichlet–Neumann boundary conditions on `frontier Ω`:
`ΓD, ΓN ⊆ frontier Ω`, `ΓD` is nonempty, `ΓN` and `ΓD` are disjoint (hence have disjoint relative
interiors in the subspace topology of `frontier Ω`), and `frontier Ω = closure ΓN ∪ closure ΓD`. -/
def IsMixedBoundaryPartition {d : ℕ} (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ΓD ⊆ frontier Ω ∧ ΓN ⊆ frontier Ω ∧ ΓD.Nonempty ∧ Disjoint ΓN ΓD ∧
    Disjoint (interior ((Subtype.val : frontier Ω → EuclideanSpace ℝ (Fin d)) ⁻¹' ΓN))
      (interior ((Subtype.val : frontier Ω → EuclideanSpace ℝ (Fin d)) ⁻¹' ΓD)) ∧
    frontier Ω = closure ΓN ∪ closure ΓD

@[simp, grind =]
theorem isMixedBoundaryPartition_iff {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} :
    IsMixedBoundaryPartition Ω ΓD ΓN ↔
      ΓD ⊆ frontier Ω ∧ ΓN ⊆ frontier Ω ∧ ΓD.Nonempty ∧ Disjoint ΓN ΓD ∧
        Disjoint (interior ((Subtype.val : frontier Ω → EuclideanSpace ℝ (Fin d)) ⁻¹' ΓN))
          (interior ((Subtype.val : frontier Ω → EuclideanSpace ℝ (Fin d)) ⁻¹' ΓD)) ∧
        frontier Ω = closure ΓN ∪ closure ΓD :=
  Iff.rfl

/-- Any mixed boundary partition `IsMixedBoundaryPartition Ω ΓD ΓN` has disjoint Dirichlet and
Neumann boundary parts `Disjoint ΓD ΓN`. -/
theorem IsMixedBoundaryPartition.disjoint {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsMixedBoundaryPartition Ω ΓD ΓN) : Disjoint ΓD ΓN :=
  h.2.2.2.1.symm

/-- Complete overlap `ΓD = ΓN = frontier Ω` never forms a valid mixed boundary partition. -/
theorem not_isMixedBoundaryPartition_self_frontier {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsMixedBoundaryPartition Ω (frontier Ω) (frontier Ω) := fun h ↦ by
  obtain ⟨x, hx⟩ := h.2.2.1
  exact Set.disjoint_left.mp h.2.2.2.1 hx hx

/-- Mixed Dirichlet–Neumann boundary condition imposing `u(x, t) = gD(x)` on `ΓD × (0, T]` and
convective normal flux `f(u(x, t)) nOut(x) = gN(x)` on `ΓN × (0, T]`. -/
def HasMixedDirichletNeumannBC {d m : ℕ} (ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (nOut : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (gD gN : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ) : Prop :=
  (∀ x ∈ ΓD, ∀ t ∈ Set.Ioc 0 T, u x t = gD x) ∧
    ∀ x ∈ ΓN, ∀ t ∈ Set.Ioc 0 T, (f (u x t)).mulVec (nOut x) = gN x

@[simp, grind =]
theorem hasMixedDirichletNeumannBC_iff {d m : ℕ} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {f : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {nOut : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {gD gN : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → Fin m → ℝ} :
    HasMixedDirichletNeumannBC ΓD ΓN T f nOut gD gN u ↔
      (∀ x ∈ ΓD, ∀ t ∈ Set.Ioc 0 T, u x t = gD x) ∧
        ∀ x ∈ ΓN, ∀ t ∈ Set.Ioc 0 T, (f (u x t)).mulVec (nOut x) = gN x :=
  Iff.rfl

/-- Coordinatewise spatial periodicity with period vector `L : Fin d → ℝ`. -/
def HasSpatialPeriod {d : ℕ} {α : Type*} (L : Fin d → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → α) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ j : Fin d, g (coordSlice x j (L j)) = g x

@[simp, grind =]
theorem hasSpatialPeriod_iff {d : ℕ} {α : Type*} {L : Fin d → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → α} :
    HasSpatialPeriod L g ↔
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ j : Fin d, g (coordSlice x j (L j)) = g x :=
  Iff.rfl

end CoordinateCalculus

/-! ### Broken Polynomial Spaces, Oriented Faces, and 1D Uniform Legendre Meshes -/

section BrokenPolynomialAndMeshes

/-- Evaluation of a multivariate polynomial `p : MvPolynomial (Fin d) ℝ` at a point
`x : EuclideanSpace ℝ (Fin d)`. -/
def evalMvPolyEuclid {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun j ↦ x j) p

theorem evalMvPolyEuclid_def {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPolyEuclid p x = MvPolynomial.eval (fun j ↦ x j) p := rfl

@[simp, grind =]
theorem evalMvPolyEuclid_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPolyEuclid 0 x = 0 := by
  simp [evalMvPolyEuclid_def]

@[simp, grind =]
theorem evalMvPolyEuclid_C {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPolyEuclid (MvPolynomial.C c) x = c := by
  simp [evalMvPolyEuclid_def]

@[simp, grind =]
theorem evalMvPolyEuclid_X {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPolyEuclid (MvPolynomial.X j) x = x j := by
  simp [evalMvPolyEuclid_def]

@[simp, grind =]
theorem evalMvPolyEuclid_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPolyEuclid (p + q) x = evalMvPolyEuclid p x + evalMvPolyEuclid q x := by
  simp [evalMvPolyEuclid_def]

@[simp, grind =]
theorem evalMvPolyEuclid_mul {d : ℕ} (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPolyEuclid (p * q) x = evalMvPolyEuclid p x * evalMvPolyEuclid q x := by
  simp [evalMvPolyEuclid_def]

@[simp, grind =]
theorem evalMvPolyEuclid_smul {d : ℕ} (c : ℝ) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPolyEuclid (c • p) x = c * evalMvPolyEuclid p x := by
  simp [evalMvPolyEuclid_def, MvPolynomial.smul_eval]

/-- Discontinuous broken polynomial finite element space `X_k^h`: scalar fields supported on the
union of mesh cells `K ∈ cells` whose restriction to each cell `K ∈ cells` agrees with a
multivariate polynomial of total degree at most `k`. -/
def brokenPolySubmodule {d : ℕ} (cells : Finset (Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {v | (∀ x, (∀ K ∈ cells, x ∉ K) → v x = 0) ∧
    ∀ K ∈ cells, ∃ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ k ∧ Set.EqOn (evalMvPolyEuclid p) v K}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨0, by simp, fun _ _ ↦ by simp⟩⟩
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    refine ⟨fun x hx ↦ by simp [hv₁.1 x hx, hv₂.1 x hx], fun K hK ↦ ?_⟩
    obtain ⟨p₁, hp₁, heq₁⟩ := hv₁.2 K hK
    obtain ⟨p₂, hp₂, heq₂⟩ := hv₂.2 K hK
    refine ⟨p₁ + p₂, (MvPolynomial.totalDegree_add p₁ p₂).trans (max_le hp₁ hp₂), fun x hx ↦ ?_⟩
    simp [heq₁ hx, heq₂ hx]
  smul_mem' c {v} hv := by
    refine ⟨fun x hx ↦ by simp [hv.1 x hx], fun K hK ↦ ?_⟩
    obtain ⟨p, hp, heq⟩ := hv.2 K hK
    refine ⟨c • p, ?_, fun x hx ↦ ?_⟩
    · rw [Algebra.smul_def]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hp)
    · simp [heq hx]

@[simp, grind =]
theorem mem_brokenPolySubmodule_iff {d : ℕ} {cells : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {k : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ brokenPolySubmodule cells k ↔
      (∀ x, (∀ K ∈ cells, x ∉ K) → v x = 0) ∧
        ∀ K ∈ cells, ∃ p : MvPolynomial (Fin d) ℝ,
          p.totalDegree ≤ k ∧ Set.EqOn (evalMvPolyEuclid p) v K :=
  Iff.rfl

/-- Degree monotonicity `X_{k₁}^h ≤ X_{k₂}^h` for `k₁ ≤ k₂`. -/
theorem brokenPolySubmodule_mono {d : ℕ} (cells : Finset (Set (EuclideanSpace ℝ (Fin d))))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    brokenPolySubmodule cells k₁ ≤ brokenPolySubmodule cells k₂ := by
  intro v hv
  exact ⟨hv.1, fun K hK ↦
    let ⟨p, hp, heq⟩ := hv.2 K hK
    ⟨p, hp.trans hk, heq⟩⟩

/-- Vector-valued broken polynomial finite element space `V_k^h = [X_k^h]^m` for systems of `m`
conserved state components. -/
def brokenVecPolySubmodule {d : ℕ} (cells : Finset (Set (EuclideanSpace ℝ (Fin d)))) (m k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) where
  carrier := {w | ∀ r : Fin m, (fun x ↦ w x r) ∈ brokenPolySubmodule cells k}
  zero_mem' := fun _ ↦ (brokenPolySubmodule cells k).zero_mem
  add_mem' {_ _} hw₁ hw₂ := fun r ↦ (brokenPolySubmodule cells k).add_mem (hw₁ r) (hw₂ r)
  smul_mem' c {_} hw := fun r ↦ (brokenPolySubmodule cells k).smul_mem c (hw r)

@[simp, grind =]
theorem mem_brokenVecPolySubmodule_iff {d : ℕ} {cells : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {m k : ℕ} {w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} :
    w ∈ brokenVecPolySubmodule cells m k ↔
      ∀ r : Fin m, (fun x ↦ w x r) ∈ brokenPolySubmodule cells k :=
  Iff.rfl

/-- Oriented mesh face carrying its geometric subset `face ⊆ ℝ^d`, outward normals
`normalMinus` and `normalPlus`, boundary measure `faceArea`, surface integration measure
`surfaceMeasure`, and one-sided value and spatial-gradient trace operators. -/
@[ext] structure OrientedFace (d m : ℕ) where
  /-- Underlying geometric face subset `F ⊆ ℝ^d`. -/
  face : Set (EuclideanSpace ℝ (Fin d))
  /-- Outward unit normal `n⁻` of element `K⁻` along `F`. -/
  normalMinus : EuclideanSpace ℝ (Fin d)
  /-- Outward unit normal `n⁺` of element `K⁺` along `F`. -/
  normalPlus : EuclideanSpace ℝ (Fin d)
  /-- Positive boundary measure `|F|` appearing in the interior-penalty weight `τ k^2 / |F|`. -/
  faceArea : ℝ
  /-- Surface integration measure supported on `F`. -/
  surfaceMeasure : Measure (EuclideanSpace ℝ (Fin d))
  /-- One-sided value trace `w ↦ w⁻` from `K⁻` onto `F`. -/
  traceMinus : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Fin m → ℝ
  /-- One-sided value trace `w ↦ w⁺` from `K⁺` onto `F`. -/
  tracePlus : (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Fin m → ℝ
  /-- One-sided spatial Jacobian trace `w ↦ (∇w)⁻` from `K⁻` onto `F`. -/
  gradTraceMinus :
    (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin d) ℝ
  /-- One-sided spatial Jacobian trace `w ↦ (∇w)⁺` from `K⁺` onto `F`. -/
  gradTracePlus :
    (EuclideanSpace ℝ (Fin d) → Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin d) ℝ

/-- Embedding `ξ ↦ ξ • e₀` of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def pt1D (ξ : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) ξ

theorem pt1D_def (ξ : ℝ) : pt1D ξ = EuclideanSpace.single (0 : Fin 1) ξ := rfl

@[simp, grind =]
theorem pt1D_apply_zero (ξ : ℝ) : pt1D ξ 0 = ξ := by simp [pt1D_def]

@[simp]
theorem pt1D_coord_zero (x : EuclideanSpace ℝ (Fin 1)) : pt1D (x 0) = x := by
  ext i; fin_cases i; simp

private def homeomorphEuclid1D : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun := pt1D
  left_inv := pt1D_coord_zero
  right_inv := pt1D_apply_zero
  continuous_toFun := PiLp.continuous_apply 2 _ 0
  continuous_invFun := by
    have hfn : pt1D = fun ξ : ℝ ↦ ξ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext ξ; ext i; fin_cases i; simp [pt1D_def]
    rw [hfn]
    exact continuous_id.smul continuous_const

private lemma frontier_openInterval1D {a b : ℝ} (hab : a < b) :
    frontier {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} = {pt1D a, pt1D b} := by
  have himg : {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} =
      homeomorphEuclid1D.symm '' Set.Ioo a b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioo]
    refine ⟨fun hx ↦ ⟨x 0, hx, pt1D_coord_zero x⟩, fun ⟨ξ, hξ, hxeq⟩ ↦ ?_⟩
    rw [← hxeq]
    exact hξ
  rw [himg, ← homeomorphEuclid1D.symm.image_frontier, frontier_Ioo hab, Set.image_pair]
  rfl

/-- Pure-Dirichlet boundary partition (`ΓD = {pt1D a, pt1D b}`, `ΓN = ∅`) on any nonempty open 1D
interval `(a, b) ⊂ ℝ^1` (`a < b`). -/
theorem isMixedBoundaryPartition_openInterval1D_pureDirichlet {a b : ℝ} (hab : a < b) :
    IsMixedBoundaryPartition {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}
      {pt1D a, pt1D b} ∅ := by
  rw [isMixedBoundaryPartition_iff, frontier_openInterval1D hab]
  refine ⟨Subset.rfl, Set.empty_subset _, ⟨pt1D a, Or.inl rfl⟩, by simp, ?_, ?_⟩
  · simp
  · rw [closure_empty, Set.empty_union, Set.insert_eq, closure_union, closure_singleton,
      closure_singleton]

/-- Mixed left-Dirichlet (`ΓD = {pt1D a}`) and right-Neumann (`ΓN = {pt1D b}`) boundary partition
on any nonempty open 1D interval `(a, b) ⊂ ℝ^1` (`a < b`). -/
theorem isMixedBoundaryPartition_openInterval1D_leftDirichletRightNeumann {a b : ℝ}
    (hab : a < b) :
    IsMixedBoundaryPartition {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}
      {pt1D a} {pt1D b} := by
  have hne : pt1D b ≠ pt1D a := fun h ↦ hab.ne' (by simpa using congrArg (fun z ↦ z 0) h)
  have hdisj : Disjoint ({pt1D b} : Set (EuclideanSpace ℝ (Fin 1))) {pt1D a} :=
    Set.disjoint_singleton.mpr hne
  rw [isMixedBoundaryPartition_iff, frontier_openInterval1D hab]
  refine ⟨fun x hx ↦ Or.inl hx, fun x hx ↦ Or.inr hx, ⟨pt1D a, rfl⟩, hdisj,
    Disjoint.mono interior_subset interior_subset (hdisj.preimage _), ?_⟩
  rw [closure_singleton, closure_singleton]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
  exact or_comm

/-- Grid node `x_j = j / N` of the `N`-element uniform partition of `[0, 1]`. -/
def uniformIntervalNode (N j : ℕ) : ℝ := (j : ℝ) / (N : ℝ)

theorem uniformIntervalNode_def (N j : ℕ) : uniformIntervalNode N j = (j : ℝ) / (N : ℝ) := rfl

/-- Open `j`-th subinterval cell `K_j = {x ∈ ℝ^1 : j / N < x_0 < (j + 1) / N}` of `(0, 1)`. -/
def uniformIntervalCell (N : ℕ) (j : Fin N) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | uniformIntervalNode N j.1 < x 0 ∧ x 0 < uniformIntervalNode N (j.1 + 1)}

theorem uniformIntervalCell_def (N : ℕ) (j : Fin N) : uniformIntervalCell N j =
    {x | uniformIntervalNode N j.1 < x 0 ∧ x 0 < uniformIntervalNode N (j.1 + 1)} := rfl

@[simp, grind =]
theorem mem_uniformIntervalCell_iff {N : ℕ} {j : Fin N}
    {x : EuclideanSpace ℝ (Fin 1)} : x ∈ uniformIntervalCell N j ↔
      uniformIntervalNode N j.1 < x 0 ∧ x 0 < uniformIntervalNode N (j.1 + 1) := Iff.rfl

/-- Finite mesh `𝒦_h` of all `N` open uniform cells on `(0, 1)`. -/
def uniformIntervalCells (N : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 1))) :=
  Finset.univ.image (uniformIntervalCell N)

theorem uniformIntervalCells_def (N : ℕ) :
    uniformIntervalCells N = Finset.univ.image (uniformIntervalCell N) := rfl

/-- Oriented 1D point face at `x_{j+1} = (j + 1) / N` separating `K_j` from `K_{(j+1) mod N}`
with unit Dirac surface measure, opposite unit normals `±1`, and supplied one-sided traces. -/
def uniformPeriodicFace1D (N m : ℕ) (j : Fin N)
    (cellValMinus cellValPlus : (EuclideanSpace ℝ (Fin 1) → Fin m → ℝ) → Fin m → ℝ)
    (cellGradMinus cellGradPlus :
      (EuclideanSpace ℝ (Fin 1) → Fin m → ℝ) → Matrix (Fin m) (Fin 1) ℝ) :
    OrientedFace 1 m where
  face := {pt1D (uniformIntervalNode N (j.1 + 1))}
  normalMinus := pt1D 1
  normalPlus := -pt1D 1
  faceArea := 1
  surfaceMeasure := Measure.dirac (pt1D (uniformIntervalNode N (j.1 + 1)))
  traceMinus := fun w _ ↦ cellValMinus w
  tracePlus := fun w _ ↦ cellValPlus w
  gradTraceMinus := fun w _ ↦ cellGradMinus w
  gradTracePlus := fun w _ ↦ cellGradPlus w

theorem uniformPeriodicFace1D_def (N m : ℕ) (j : Fin N)
    (cellValMinus cellValPlus : (EuclideanSpace ℝ (Fin 1) → Fin m → ℝ) → Fin m → ℝ)
    (cellGradMinus cellGradPlus :
      (EuclideanSpace ℝ (Fin 1) → Fin m → ℝ) → Matrix (Fin m) (Fin 1) ℝ) :
    uniformPeriodicFace1D N m j cellValMinus cellValPlus cellGradMinus cellGradPlus =
      ⟨{pt1D (uniformIntervalNode N (j.1 + 1))}, pt1D 1, -pt1D 1, 1,
        Measure.dirac (pt1D (uniformIntervalNode N (j.1 + 1))),
        fun w _ ↦ cellValMinus w, fun w _ ↦ cellValPlus w,
        fun w _ ↦ cellGradMinus w, fun w _ ↦ cellGradPlus w⟩ := rfl

@[simp]
theorem uniformPeriodicFace1D_normalPlus (N m : ℕ) (j : Fin N)
    (cellValMinus cellValPlus : (EuclideanSpace ℝ (Fin 1) → Fin m → ℝ) → Fin m → ℝ)
    (cellGradMinus cellGradPlus :
      (EuclideanSpace ℝ (Fin 1) → Fin m → ℝ) → Matrix (Fin m) (Fin 1) ℝ) :
    (uniformPeriodicFace1D N m j cellValMinus cellValPlus cellGradMinus cellGradPlus).normalPlus =
      -(uniformPeriodicFace1D N m j cellValMinus cellValPlus
        cellGradMinus cellGradPlus).normalMinus := rfl

/-- Local piecewise-linear (`k = 1`) orthogonal Legendre mode `(j, ℓ)` (`ℓ ∈ {0, 1}`) supported on
`uniformIntervalCell N j` of `(0, 1)`. -/
def localLegendreMode1D (N : ℕ) (j : Fin N) (ℓ : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if uniformIntervalNode N j.1 < x 0 ∧ x 0 < uniformIntervalNode N (j.1 + 1) then
    if ℓ.1 = 0 then 1 else 2 * (N : ℝ) * x 0 - (2 * (j.1 : ℝ) + 1)
  else 0

theorem localLegendreMode1D_def (N : ℕ) (j : Fin N) (ℓ : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    localLegendreMode1D N j ℓ x =
      if uniformIntervalNode N j.1 < x 0 ∧ x 0 < uniformIntervalNode N (j.1 + 1) then
        if ℓ.1 = 0 then 1 else 2 * (N : ℝ) * x 0 - (2 * (j.1 : ℝ) + 1)
      else 0 := rfl

/-- Indexed `2 N`-element piecewise-linear (`k = 1`) broken Legendre basis on
`uniformIntervalCells N`. -/
def localLegendreBasis1D (N : ℕ) (i : Fin (2 * N)) :
    EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
  fun x _ ↦ localLegendreMode1D N ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ x

theorem localLegendreBasis1D_def (N : ℕ) (i : Fin (2 * N)) :
    localLegendreBasis1D N i = fun x _ ↦
      localLegendreMode1D N ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ x := rfl

end BrokenPolynomialAndMeshes

/-! ### Frobenius Contraction, Adaptive CFL Timestep, and Courant Number -/

section CFLAndFrobenius

/-- Frobenius inner product `A : B = ∑_{r, j} A_{r, j} B_{r, j}` on `m × d` real matrices. -/
def frobeniusInner {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ∑ r : Fin m, ∑ j : Fin d, A r j * B r j

theorem frobeniusInner_def {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner A B = ∑ r : Fin m, ∑ j : Fin d, A r j * B r j := rfl

/-- Symmetry `A : B = B : A` of the Frobenius matrix inner product. -/
theorem frobeniusInner_comm {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_def, mul_comm]

@[simp, grind =]
theorem frobeniusInner_zero_left {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner 0 B = 0 := by
  simp [frobeniusInner_def]

@[simp, grind =]
theorem frobeniusInner_zero_right {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

/-- Left additivity `(A₁ + A₂) : B = A₁ : B + A₂ : B` of `frobeniusInner`. -/
theorem frobeniusInner_add_left {m d : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity `A : (B₁ + B₂) = A : B₁ + A : B₂` of `frobeniusInner`. -/
theorem frobeniusInner_add_right {m d : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity `(c • A) : B = c * (A : B)` of `frobeniusInner`. -/
theorem frobeniusInner_smul_left {m d : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity `A : (c • B) = c * (A : B)` of `frobeniusInner`. -/
theorem frobeniusInner_smul_right {m d : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

/-- Nonnegativity `0 ≤ A : A` of the squared Frobenius norm. -/
theorem frobeniusInner_self_nonneg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    0 ≤ frobeniusInner A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Denominator `(k^2 / h) * maxWaveSpeed + (k^4 / h^2) * maxVisc` of the adaptive convective-plus-
diffusive CFL timestep. -/
def cflDenom (k : ℕ) (h maxWaveSpeed maxVisc : ℝ) : ℝ :=
  ((k : ℝ) ^ 2 / h) * maxWaveSpeed + ((k : ℝ) ^ 4 / h ^ 2) * maxVisc

theorem cflDenom_def (k : ℕ) (h maxWaveSpeed maxVisc : ℝ) :
    cflDenom k h maxWaveSpeed maxVisc =
      ((k : ℝ) ^ 2 / h) * maxWaveSpeed + ((k : ℝ) ^ 4 / h ^ 2) * maxVisc := rfl

/-- Adaptive CFL timestep `cfl / ((k^2 / h) * maxWaveSpeed + (k^4 / h^2) * maxVisc)` combining
hyperbolic `O(h / k^2)` and parabolic `O(h^2 / k^4)` stability scales. -/
def cflTimeStep (cfl : ℝ) (k : ℕ) (h maxWaveSpeed maxVisc : ℝ) : ℝ :=
  cfl / cflDenom k h maxWaveSpeed maxVisc

theorem cflTimeStep_def (cfl : ℝ) (k : ℕ) (h maxWaveSpeed maxVisc : ℝ) :
    cflTimeStep cfl k h maxWaveSpeed maxVisc = cfl / cflDenom k h maxWaveSpeed maxVisc := rfl

/-- Maximum convective Courant number `maxWaveSpeed * dt / h`. -/
def courantNumber (maxWaveSpeed dt h : ℝ) : ℝ :=
  maxWaveSpeed * dt / h

theorem courantNumber_def (maxWaveSpeed dt h : ℝ) :
    courantNumber maxWaveSpeed dt h = maxWaveSpeed * dt / h := rfl

/-- Diatomic ideal-gas heat capacity ratio `γ = 7 / 5`. -/
def eulerHeatRatio : ℝ := 7 / 5

theorem eulerHeatRatio_def : eulerHeatRatio = 7 / 5 := rfl

/-- The diatomic ideal-gas adiabatic index `eulerHeatRatio = 7 / 5` strictly exceeds `1`. -/
theorem one_lt_eulerHeatRatio : 1 < eulerHeatRatio := by
  rw [eulerHeatRatio_def]; norm_num

end CFLAndFrobenius

/-! ### Discrete `q`-Norms and Training Checkpoint State -/

section NormsAndCheckpoint

/-- Unrooted discrete `q`-power sum `∑_i |v_i|^q = ‖v‖_q^q` on a finite index type `ι`. -/
def vecQNormPow {ι : Type*} [Fintype ι] (q : ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i : ι, |v i| ^ q

theorem vecQNormPow_def {ι : Type*} [Fintype ι] (q : ℝ) (v : ι → ℝ) :
    vecQNormPow q v = ∑ i : ι, |v i| ^ q := rfl

/-- Discrete `q`-norm `‖v‖_q = (∑_i |v_i|^q)^{1/q}` on a finite index type `ι`. -/
def vecQNorm {ι : Type*} [Fintype ι] (q : ℝ) (v : ι → ℝ) : ℝ :=
  (vecQNormPow q v) ^ (1 / q)

theorem vecQNorm_def {ι : Type*} [Fintype ι] (q : ℝ) (v : ι → ℝ) :
    vecQNorm q v = (vecQNormPow q v) ^ (1 / q) := rfl

/-- Nonnegativity `0 ≤ vecQNormPow q v` for every exponent `q : ℝ` and vector `v : ι → ℝ`. -/
theorem vecQNormPow_nonneg {ι : Type*} [Fintype ι] (q : ℝ) (v : ι → ℝ) :
    0 ≤ vecQNormPow q v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) q

/-- Nonnegativity `0 ≤ vecQNorm q v` for every exponent `q : ℝ` and vector `v : ι → ℝ`. -/
theorem vecQNorm_nonneg {ι : Type*} [Fintype ι] (q : ℝ) (v : ι → ℝ) :
    0 ≤ vecQNorm q v :=
  Real.rpow_nonneg (vecQNormPow_nonneg q v) (1 / q)

@[simp, grind =]
theorem vecQNormPow_one {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecQNormPow 1 v = ∑ i : ι, |v i| := by
  simp [vecQNormPow_def]

@[simp, grind =]
theorem vecQNorm_one {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecQNorm 1 v = ∑ i : ι, |v i| := by
  simp [vecQNorm_def]

@[simp, grind =]
theorem vecQNormPow_two {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecQNormPow 2 v = ∑ i : ι, v i ^ 2 := by
  rw [vecQNormPow_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

@[simp, grind =]
theorem vecQNormPow_zero_vec {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) :
    vecQNormPow q (0 : ι → ℝ) = 0 := by
  simp [vecQNormPow_def, Real.zero_rpow hq.ne']

@[simp, grind =]
theorem vecQNorm_zero_vec {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) :
    vecQNorm q (0 : ι → ℝ) = 0 := by
  rw [vecQNorm_def, vecQNormPow_zero_vec hq, Real.zero_rpow (one_div_ne_zero hq.ne')]

/-- Checkpoint and learning-rate state `(θ, θ*, L_best, lr)` maintained across training epochs,
with `bestLoss : WithTop ℝ` representing `∞` (`⊤`) prior to the first finite test improvement. -/
@[ext]
structure TrainingCheckpoint (ι : Type*) where
  /-- Active neural-network parameter vector `θ`. -/
  params : ι → ℝ
  /-- Best stable checkpoint parameter vector `θ*`. -/
  bestParams : ι → ℝ
  /-- Best test loss `L_best ∈ ℝ ∪ {∞}` observed so far (`⊤` before first improvement). -/
  bestLoss : WithTop ℝ
  /-- Current positive learning rate `lr`. -/
  learningRate : ℝ

/-- Initial training checkpoint setting `params = θ₀`, `bestParams = θ₀`, `bestLoss = ⊤`, and
`learningRate = lr₀`. -/
def TrainingCheckpoint.init {ι : Type*} (θ₀ : ι → ℝ) (lr₀ : ℝ) : TrainingCheckpoint ι :=
  ⟨θ₀, θ₀, ⊤, lr₀⟩

theorem TrainingCheckpoint.init_def {ι : Type*} (θ₀ : ι → ℝ) (lr₀ : ℝ) :
    TrainingCheckpoint.init θ₀ lr₀ = ⟨θ₀, θ₀, ⊤, lr₀⟩ := rfl

@[simp, grind =]
theorem TrainingCheckpoint.init_params {ι : Type*} (θ₀ : ι → ℝ) (lr₀ : ℝ) :
    (TrainingCheckpoint.init θ₀ lr₀).params = θ₀ := rfl

@[simp, grind =]
theorem TrainingCheckpoint.init_bestParams {ι : Type*} (θ₀ : ι → ℝ) (lr₀ : ℝ) :
    (TrainingCheckpoint.init θ₀ lr₀).bestParams = θ₀ := rfl

@[simp, grind =]
theorem TrainingCheckpoint.init_bestLoss {ι : Type*} (θ₀ : ι → ℝ) (lr₀ : ℝ) :
    (TrainingCheckpoint.init θ₀ lr₀).bestLoss = ⊤ := rfl

@[simp, grind =]
theorem TrainingCheckpoint.init_learningRate {ι : Type*} (θ₀ : ι → ℝ) (lr₀ : ℝ) :
    (TrainingCheckpoint.init θ₀ lr₀).learningRate = lr₀ := rfl

end NormsAndCheckpoint

end Papers.arxiv_2402_16517
