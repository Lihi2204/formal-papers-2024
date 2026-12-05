module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Yehorchenko, "Eikonal 2.0: General
   Solutions for Modified Eikonal Equations", arXiv:2412.09636 (v1),
   https://arxiv.org/abs/2412.09636v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Foundational Carriers and Definitions for Modified Eikonal Equations

This module defines the spacetime coordinate carriers, partial-derivative operators, solution
predicates for the modified and generalized eikonal equations, spatial and full spacetime Hessian
matrices and their ranks, first-order Lie point symmetry operators on `ScalarJet1 (n + 1)`
built on `Manifold.ScalarPdeVectorField`, and the contact/Legendre transformation carriers studied
in Iryna Yehorchenko, *Eikonal 2.0: General Solutions for Modified Eikonal Equations*,
`arXiv:2412.09636v1`, verified under standard Lean axioms.

## Main declarations

- `SpaceCoord`, `Spacetime`, `spacetimeEquivPi`, `spaceBasis`, `spacetimeBasis`: canonical
  Euclidean space and spacetime coordinates `(t, x) = (x_0, x_1, …, x_n)`.
- `timeDeriv`, `spaceDeriv`, `spacetimeDeriv`, `spaceGradVec`, `spaceGradNormSq`: partial
  derivatives `u_t`, `u_a`, spatial gradient vector, and squared Euclidean spatial gradient
  `u_a u_a`.
- `IsModifiedEikonalSolOn`, `IsGeneralizedEikonalSolOn`: classical `C^1` solution predicates for
  `u_a u_a = F(u_t)` and `u_a u_a = F(t, u, u_t)`.
- `spatialHessianMatrix`, `spacetimeHessianMatrix`, `spatialHessianRank`, `spacetimeHessianRank`:
  spatial `n × n` and full spacetime `(n + 1) × (n + 1)` Hessian matrices and their ranks.
- `prolong1Action`, `IsFirstOrderPdeSymmetryOn`, `generalizedEikonalJet1`, `modifiedEikonalJet1`:
  first-order prolongation action and on-shell Lie point symmetry criterion for first-order scalar
  PDEs on `Manifold.ScalarJet1 (n + 1)`.
- `FirstOrderContactMap`, `IsContactConsistentOn`, `legendreH`, `legendreCoordMap`,
  `legendreContactMap`: first-order contact transformation format and the
  spatial Legendre contact transformation of Section 2.

## Source correspondence

- `main.tex` (`arXiv:2412.09636v1`):
  - Section 1, `\label{eik1class}` (lines 41–46): `IsModifiedEikonalSolOn`, `spaceGradNormSq`.
  - Section 1, `\label{eik2class}` (lines 52–106): `IsGeneralizedEikonalSolOn`,
    `prolong1Action`, `IsFirstOrderPdeSymmetryOn`.
  - Section 2, `\label{contactgen}` (lines 117–126): `FirstOrderContactMap`,
    `IsContactConsistentOn`.
  - Section 2 (lines 127–147): `spatialHessianMatrix`, `spacetimeHessianMatrix`,
    `spatialHessianRank`, `spacetimeHessianRank`, `legendreH`, `legendreContactMap`.

## Formalization Notes

None in this foundational definitions module; see `README.md#formalization-notes` for
statement discrepancies in Sections 2 and 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_09636

open Filter Function Manifold Matrix Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### 1. Spacetime coordinates and standard basis vectors -/

/-- Canonical Euclidean space `ℝ^n` of spatial coordinates `(x_1, …, x_n)`, reusing
`TauCeti.CoordinateSpace n = EuclideanSpace ℝ (Fin n)`. -/
abbrev SpaceCoord (n : ℕ) := TauCeti.CoordinateSpace n

/-- Canonical spacetime `ℝ × ℝ^n` with time variable `t = x_0` and spatial vector
`x = (x_1, …, x_n)`. -/
abbrev Spacetime (n : ℕ) := ℝ × SpaceCoord n

/-- Standard `a`-th spatial basis vector in `SpaceCoord n`. -/
def spaceBasis {n : ℕ} (a : Fin n) : SpaceCoord n :=
  EuclideanSpace.single a 1

/-- Definitional unfolding of `spaceBasis` as `EuclideanSpace.single a 1`. -/
theorem spaceBasis_def {n : ℕ} (a : Fin n) :
    spaceBasis a = EuclideanSpace.single a (1 : ℝ) := by rfl

/-- Coordinate evaluation of `spaceBasis a` at `b` as a Kronecker delta. -/
@[simp]
theorem spaceBasis_apply {n : ℕ} (a b : Fin n) :
    spaceBasis a b = if b = a then 1 else 0 := by
  change EuclideanSpace.single a (1 : ℝ) b = if b = a then 1 else 0
  rw [← EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.basisFun (Fin n) ℝ).repr (EuclideanSpace.basisFun (Fin n) ℝ a) b = _
  simp [eq_comm]

/-- Continuous linear equivalence identifying `Spacetime n = ℝ × EuclideanSpace ℝ (Fin n)` with
`(Fin (n + 1) → ℝ)`, sending `0` to the time coordinate `t = x_0` and `Fin.succ a` to `x_a`. -/
def spacetimeEquivPi (n : ℕ) : Spacetime n ≃L[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.cases p.1 (fun a ↦ p.2 a)
  invFun z := (z 0, (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a ↦ z a.succ))
  left_inv p := by
    ext
    · simp
    · simp
  right_inv z := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro a; simp
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · exact continuous_fst
    · intro a
      exact (EuclideanSpace.proj a).continuous.comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (continuous_apply 0) ?_
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun a ↦ continuous_apply a.succ)

/-- Evaluating `spacetimeEquivPi n p` at index `0` extracts the time coordinate `p.1`. -/
@[simp]
theorem spacetimeEquivPi_apply_zero {n : ℕ} (p : Spacetime n) :
    spacetimeEquivPi n p 0 = p.1 := by rfl

/-- Evaluating `spacetimeEquivPi n p` at `a.succ` extracts the `a`-th spatial coordinate `p.2 a`. -/
@[simp]
theorem spacetimeEquivPi_apply_succ {n : ℕ} (p : Spacetime n) (a : Fin n) :
    spacetimeEquivPi n p a.succ = p.2 a := by rfl

/-- First component of `(spacetimeEquivPi n).symm z` is `z 0`. -/
@[simp]
theorem spacetimeEquivPi_symm_fst {n : ℕ} (z : Fin (n + 1) → ℝ) :
    ((spacetimeEquivPi n).symm z).1 = z 0 := by rfl

/-- `a`-th spatial coordinate of `(spacetimeEquivPi n).symm z` is `z a.succ`. -/
@[simp]
theorem spacetimeEquivPi_symm_snd_apply {n : ℕ} (z : Fin (n + 1) → ℝ) (a : Fin n) :
    ((spacetimeEquivPi n).symm z).2 a = z a.succ := by rfl

/-- Standard `μ`-th spacetime direction in `Spacetime n`, with `0` along time and `a.succ` along
the `a`-th space coordinate. -/
def spacetimeBasis {n : ℕ} (μ : Fin (n + 1)) : Spacetime n :=
  Fin.cases ((1 : ℝ), (0 : SpaceCoord n)) (fun a ↦ ((0 : ℝ), spaceBasis a)) μ

/-- Time direction `spacetimeBasis 0 = (1, 0)`. -/
@[simp]
theorem spacetimeBasis_zero (n : ℕ) :
    spacetimeBasis (0 : Fin (n + 1)) = ((1 : ℝ), (0 : SpaceCoord n)) := by rfl

/-- Spatial direction `spacetimeBasis a.succ = (0, spaceBasis a)`. -/
@[simp]
theorem spacetimeBasis_succ {n : ℕ} (a : Fin n) :
    spacetimeBasis a.succ = ((0 : ℝ), spaceBasis a) := by rfl

/-- `spacetimeEquivPi n` maps `spacetimeBasis μ` to `Pi.single μ 1`. -/
@[simp]
theorem spacetimeEquivPi_spacetimeBasis {n : ℕ} (μ : Fin (n + 1)) :
    spacetimeEquivPi n (spacetimeBasis μ) = Pi.single μ 1 := by
  ext ν
  refine Fin.cases ?_ ?_ μ
  · refine Fin.cases ?_ ?_ ν
    · simp
    · intro b; simp
  · intro a
    refine Fin.cases ?_ ?_ ν
    · simp
    · intro b
      by_cases h : b = a
      · subst h; simp
      · have h' : b.succ ≠ a.succ := fun heq ↦ h (Fin.succ_injective _ heq)
        simp [h, h']

/-! ### 2. Spacetime partial derivatives and the spatial gradient norm squared -/

section Partials

variable {n : ℕ}

/-- Time partial derivative `u_t(t, x) = ∂_{x_0} u(t, x)` of `u : Spacetime n → ℝ`. -/
def timeDeriv (u : Spacetime n → ℝ) (p : Spacetime n) : ℝ :=
  deriv (fun s : ℝ ↦ u (s, p.2)) p.1

/-- Unfolding of `timeDeriv` as the univariate derivative along time. -/
theorem timeDeriv_def (u : Spacetime n → ℝ) (p : Spacetime n) :
    timeDeriv u p = deriv (fun s : ℝ ↦ u (s, p.2)) p.1 := by rfl

/-- Spatial partial derivative `u_{x_a}(t, x)` of `u : Spacetime n → ℝ` along coordinate `a`,
defined via `TauCeti.coordinateDeriv [a]`. -/
def spaceDeriv (a : Fin n) (u : Spacetime n → ℝ) (p : Spacetime n) : ℝ :=
  TauCeti.coordinateDeriv [a] (fun y : SpaceCoord n ↦ u (p.1, y)) p.2

/-- Unfolding of `spaceDeriv` via `TauCeti.coordinateDeriv [a]`. -/
theorem spaceDeriv_def (a : Fin n) (u : Spacetime n → ℝ) (p : Spacetime n) :
    spaceDeriv a u p =
      TauCeti.coordinateDeriv [a] (fun y : SpaceCoord n ↦ u (p.1, y)) p.2 := by rfl

/-- Unified spacetime partial derivative `u_{x_μ}(p)` for `μ : Fin (n + 1)`. -/
def spacetimeDeriv (μ : Fin (n + 1)) (u : Spacetime n → ℝ) (p : Spacetime n) : ℝ :=
  fderiv ℝ u p (spacetimeBasis μ)

/-- Unfolding of `spacetimeDeriv` via `fderiv` along `spacetimeBasis μ`. -/
theorem spacetimeDeriv_def (μ : Fin (n + 1)) (u : Spacetime n → ℝ) (p : Spacetime n) :
    spacetimeDeriv μ u p = fderiv ℝ u p (spacetimeBasis μ) := by rfl

/-- Spatial gradient vector `(u_{x_1}(p), …, u_{x_n}(p)) ∈ SpaceCoord n`. -/
def spaceGradVec (u : Spacetime n → ℝ) (p : Spacetime n) : SpaceCoord n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a ↦ spaceDeriv a u p)

/-- `a`-th coordinate of `spaceGradVec u p` equals `spaceDeriv a u p`. -/
@[simp]
theorem spaceGradVec_apply (u : Spacetime n → ℝ) (p : Spacetime n) (a : Fin n) :
    spaceGradVec u p a = spaceDeriv a u p := by rfl

/-- Squared Euclidean norm `u_a u_a = ∑_{a=1}^n (u_{x_a})^2` of the spatial gradient. -/
def spaceGradNormSq (u : Spacetime n → ℝ) (p : Spacetime n) : ℝ :=
  ∑ a : Fin n, (spaceDeriv a u p) ^ 2

/-- Unfolding of `spaceGradNormSq` as the finite sum of squares of `spaceDeriv`. -/
theorem spaceGradNormSq_def (u : Spacetime n → ℝ) (p : Spacetime n) :
    spaceGradNormSq u p = ∑ a : Fin n, (spaceDeriv a u p) ^ 2 := by rfl

/-- `spaceGradNormSq u p` equals the squared Euclidean norm `‖spaceGradVec u p‖ ^ 2`. -/
theorem spaceGradNormSq_eq_norm_sq (u : Spacetime n → ℝ) (p : Spacetime n) :
    spaceGradNormSq u p = ‖spaceGradVec u p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [spaceGradNormSq_def]

/-- Nonnegativity `0 ≤ u_a u_a` of the squared Euclidean spatial gradient for real-valued `u`. -/
theorem spaceGradNormSq_nonneg (u : Spacetime n → ℝ) (p : Spacetime n) :
    0 ≤ spaceGradNormSq u p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expresses `timeDeriv u p` via the Fréchet derivative along `(1, 0)` when `u` is differentiable
at `p`. -/
theorem timeDeriv_eq_fderiv {u : Spacetime n → ℝ} {p : Spacetime n}
    (hu : DifferentiableAt ℝ u p) :
    timeDeriv u p = fderiv ℝ u p (1, 0) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : SpaceCoord n)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hslice : HasDerivAt (fun s : ℝ ↦ u (s, p.2)) (fderiv ℝ u p (1, 0)) p.1 :=
    hu.hasFDerivAt.comp_hasDerivAt p.1 hline
  rw [timeDeriv_def, hslice.deriv]

/-- Expresses `spaceDeriv a u p` via the Fréchet derivative along `(0, spaceBasis a)` when `u` is
differentiable at `p`. -/
theorem spaceDeriv_eq_fderiv {u : Spacetime n → ℝ} {p : Spacetime n}
    (hu : DifferentiableAt ℝ u p) (a : Fin n) :
    spaceDeriv a u p = fderiv ℝ u p (0, spaceBasis a) := by
  rw [spaceDeriv_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hslice : HasFDerivAt (fun y : SpaceCoord n ↦ u (p.1, y))
      ((fderiv ℝ u p).comp ((0 : SpaceCoord n →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (SpaceCoord n)))) p.2 :=
    hu.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [hslice.fderiv, spaceBasis_def]
  simp

/-- At a differentiable point `p`, `spacetimeDeriv 0 u p = timeDeriv u p`. -/
theorem spacetimeDeriv_zero_eq_timeDeriv {u : Spacetime n → ℝ} {p : Spacetime n}
    (hu : DifferentiableAt ℝ u p) :
    spacetimeDeriv 0 u p = timeDeriv u p := by
  rw [spacetimeDeriv_def, spacetimeBasis_zero, timeDeriv_eq_fderiv hu]

/-- At a differentiable point `p`, `spacetimeDeriv a.succ u p = spaceDeriv a u p`. -/
theorem spacetimeDeriv_succ_eq_spaceDeriv {u : Spacetime n → ℝ} {p : Spacetime n}
    (hu : DifferentiableAt ℝ u p) (a : Fin n) :
    spacetimeDeriv a.succ u p = spaceDeriv a u p := by
  rw [spacetimeDeriv_def, spacetimeBasis_succ, spaceDeriv_eq_fderiv hu]

/-- Coordinate expansion of `fderiv ℝ u p v` in terms of `timeDeriv` and `spaceDeriv`. -/
theorem fderiv_spacetime_apply {u : Spacetime n → ℝ} {p v : Spacetime n}
    (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ u p v = timeDeriv u p * v.1 + ∑ a : Fin n, spaceDeriv a u p * v.2 a := by
  have hv2 : v.2 = ∑ a : Fin n, v.2 a • spaceBasis a := by
    ext b
    simp [spaceBasis_apply]
  have hv : v = v.1 • ((1 : ℝ), (0 : SpaceCoord n)) +
      ∑ a : Fin n, v.2 a • ((0 : ℝ), spaceBasis a) := by
    ext
    · simp [Prod.fst_sum]
    · conv_lhs => rw [hv2]
      simp [Prod.snd_sum]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_sum, timeDeriv_eq_fderiv hu]
  simp only [map_smul, smul_eq_mul, spaceDeriv_eq_fderiv hu]
  ring_nf
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- `timeDeriv` depends only on the germ of `u` at `p`. -/
theorem timeDeriv_congr_nhds {u₁ u₂ : Spacetime n → ℝ} {p : Spacetime n}
    (h : u₁ =ᶠ[𝓝 p] u₂) : timeDeriv u₁ p = timeDeriv u₂ p := by
  have h1 : (fun s : ℝ ↦ u₁ (s, p.2)) =ᶠ[𝓝 p.1] (fun s : ℝ ↦ u₂ (s, p.2)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually h
  rw [timeDeriv_def, timeDeriv_def, h1.deriv_eq]

/-- `spaceDeriv` depends only on the germ of `u` at `p`. -/
theorem spaceDeriv_congr_nhds {u₁ u₂ : Spacetime n → ℝ} {p : Spacetime n}
    (h : u₁ =ᶠ[𝓝 p] u₂) (a : Fin n) : spaceDeriv a u₁ p = spaceDeriv a u₂ p := by
  have h2 : (fun y : SpaceCoord n ↦ u₁ (p.1, y)) =ᶠ[𝓝 p.2]
      (fun y : SpaceCoord n ↦ u₂ (p.1, y)) :=
    (continuousAt_const.prodMk continuousAt_id).eventually h
  rw [spaceDeriv_def, spaceDeriv_def]
  exact (Filter.EventuallyEq.coordinateDeriv h2 [a]).eq_of_nhds

end Partials

/-! ### 3. Modified and generalized eikonal PDE solution predicates -/

section EikonalPDE

variable {n : ℕ}

/-- Classical `C^1` solution predicate on `Ω ⊆ Spacetime n` for the modified eikonal equation
`u_a u_a = F(u_t)`. -/
def IsModifiedEikonalSolOn (F : ℝ → ℝ) (Ω : Set (Spacetime n)) (u : Spacetime n → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ ∀ p ∈ Ω, spaceGradNormSq u p = F (timeDeriv u p)

/-- Equivalence unfolding `IsModifiedEikonalSolOn`. -/
@[simp]
theorem isModifiedEikonalSolOn_iff (F : ℝ → ℝ) (Ω : Set (Spacetime n)) (u : Spacetime n → ℝ) :
    IsModifiedEikonalSolOn F Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧ ∀ p ∈ Ω, spaceGradNormSq u p = F (timeDeriv u p) := by rfl

/-- Classical `C^1` solution predicate on `Ω ⊆ Spacetime n` for the generalized eikonal class
`u_a u_a = F(t, u, u_t)`. -/
def IsGeneralizedEikonalSolOn (F : ℝ → ℝ → ℝ → ℝ) (Ω : Set (Spacetime n))
    (u : Spacetime n → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ ∀ p ∈ Ω, spaceGradNormSq u p = F p.1 (u p) (timeDeriv u p)

/-- Equivalence unfolding `IsGeneralizedEikonalSolOn`. -/
@[simp]
theorem isGeneralizedEikonalSolOn_iff (F : ℝ → ℝ → ℝ → ℝ) (Ω : Set (Spacetime n))
    (u : Spacetime n → ℝ) :
    IsGeneralizedEikonalSolOn F Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧ ∀ p ∈ Ω, spaceGradNormSq u p = F p.1 (u p) (timeDeriv u p) := by rfl

/-- Every modified eikonal solution `u_a u_a = F(u_t)` is a generalized eikonal solution for the
`(t, u)`-independent right-hand side `(t, u, q) ↦ F(q)`. -/
theorem IsModifiedEikonalSolOn.toGeneralized {F : ℝ → ℝ} {Ω : Set (Spacetime n)}
    {u : Spacetime n → ℝ} (h : IsModifiedEikonalSolOn F Ω u) :
    IsGeneralizedEikonalSolOn (fun _ _ q ↦ F q) Ω u := h

/-- Restriction of a modified eikonal solution to a subset `Ω' ⊆ Ω`. -/
theorem IsModifiedEikonalSolOn.mono {F : ℝ → ℝ} {Ω Ω' : Set (Spacetime n)}
    {u : Spacetime n → ℝ} (h : IsModifiedEikonalSolOn F Ω u) (hsub : Ω' ⊆ Ω) :
    IsModifiedEikonalSolOn F Ω' u :=
  ⟨h.1.mono hsub, fun p hp ↦ h.2 p (hsub hp)⟩

end EikonalPDE

/-! ### 4. Spatial and full spacetime Hessian matrices and their ranks -/

section Hessians

variable {n : ℕ}

/-- Spatial `n × n` Hessian matrix `(u_{x_a x_b}(p))_{a,b}` of `u : Spacetime n → ℝ` at `p`. -/
def spatialHessianMatrix (u : Spacetime n → ℝ) (p : Spacetime n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fderiv ℝ u) p (0, spaceBasis a) (0, spaceBasis b)

/-- Entry `(a, b)` of `spatialHessianMatrix u p`. -/
@[simp]
theorem spatialHessianMatrix_apply (u : Spacetime n → ℝ) (p : Spacetime n) (a b : Fin n) :
    spatialHessianMatrix u p a b =
      fderiv ℝ (fderiv ℝ u) p (0, spaceBasis a) (0, spaceBasis b) := by rfl

/-- Full spacetime `(n + 1) × (n + 1)` Hessian matrix `U = (u_{x_μ x_ν}(p))_{μ,ν}` of
`u : Spacetime n → ℝ` at `p`. -/
def spacetimeHessianMatrix (u : Spacetime n → ℝ) (p : Spacetime n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun μ ν ↦ fderiv ℝ (fderiv ℝ u) p (spacetimeBasis μ) (spacetimeBasis ν)

/-- Entry `(μ, ν)` of `spacetimeHessianMatrix u p`. -/
@[simp]
theorem spacetimeHessianMatrix_apply (u : Spacetime n → ℝ) (p : Spacetime n)
    (μ ν : Fin (n + 1)) :
    spacetimeHessianMatrix u p μ ν =
      fderiv ℝ (fderiv ℝ u) p (spacetimeBasis μ) (spacetimeBasis ν) := by rfl

/-- Rank of the `n × n` spatial Hessian matrix at `p`. -/
def spatialHessianRank (u : Spacetime n → ℝ) (p : Spacetime n) : ℕ :=
  (spatialHessianMatrix u p).rank

/-- Unfolding of `spatialHessianRank` via `Matrix.rank`. -/
theorem spatialHessianRank_def (u : Spacetime n → ℝ) (p : Spacetime n) :
    spatialHessianRank u p = (spatialHessianMatrix u p).rank := by rfl

/-- Rank of the `(n + 1) × (n + 1)` full spacetime Hessian matrix `U` at `p`. -/
def spacetimeHessianRank (u : Spacetime n → ℝ) (p : Spacetime n) : ℕ :=
  (spacetimeHessianMatrix u p).rank

/-- Unfolding of `spacetimeHessianRank` via `Matrix.rank`. -/
theorem spacetimeHessianRank_def (u : Spacetime n → ℝ) (p : Spacetime n) :
    spacetimeHessianRank u p = (spacetimeHessianMatrix u p).rank := by rfl

/-- `spatialHessianMatrix u p` is the principal spatial `n × n` submatrix of
`spacetimeHessianMatrix u p`. -/
theorem spatialHessianMatrix_eq_submatrix (u : Spacetime n → ℝ) (p : Spacetime n) :
    spatialHessianMatrix u p = (spacetimeHessianMatrix u p).submatrix Fin.succ Fin.succ := by
  ext a b
  simp

/-- The spatial Hessian rank never exceeds the full spacetime Hessian rank. -/
theorem spatialHessianRank_le_spacetimeHessianRank (u : Spacetime n → ℝ) (p : Spacetime n) :
    spatialHessianRank u p ≤ spacetimeHessianRank u p := by
  rw [spatialHessianRank_def, spacetimeHessianRank_def, spatialHessianMatrix_eq_submatrix,
    ← Matrix.eRank_toNat_eq_rank, ← Matrix.eRank_toNat_eq_rank]
  have h := Matrix.eRank_submatrix_le (spacetimeHessianMatrix u p) Fin.succ Fin.succ
  exact ENat.toNat_le_toNat h (lt_of_le_of_lt (Matrix.eRank_le_card_height _) (by simp)).ne

/-- The spatial Hessian rank is bounded above by the spatial dimension `n`. -/
theorem spatialHessianRank_le_n (u : Spacetime n → ℝ) (p : Spacetime n) :
    spatialHessianRank u p ≤ n := by
  simpa [spatialHessianRank_def] using Matrix.rank_le_width (spatialHessianMatrix u p)

/-- Symmetry of the full spacetime Hessian matrix for a `C^2` function at `p`. -/
theorem isSymm_spacetimeHessianMatrix {u : Spacetime n → ℝ} {p : Spacetime n}
    (hu : ContDiffAt ℝ 2 u p) : (spacetimeHessianMatrix u p).IsSymm := by
  ext μ ν
  simp only [Matrix.transpose_apply, spacetimeHessianMatrix_apply]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (spacetimeBasis ν) (spacetimeBasis μ)

/-- Symmetry of the spatial Hessian matrix for a `C^2` function at `p`. -/
theorem isSymm_spatialHessianMatrix {u : Spacetime n → ℝ} {p : Spacetime n}
    (hu : ContDiffAt ℝ 2 u p) : (spatialHessianMatrix u p).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, spatialHessianMatrix_apply]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (0, spaceBasis b) (0, spaceBasis a)

end Hessians

/-! ### 5. First-order PDE jet functionals and Lie point symmetry criterion -/

section FirstOrderSymmetries

variable {p : ℕ}

/-- First-order prolonged action `X^{[1]}(H)(z, u, u₁)` of a point vector field
`X : Manifold.ScalarPdeVectorField p` on a first-order scalar PDE functional
`H : Manifold.ScalarJet1 p → ℝ`. -/
def prolong1Action (X : ScalarPdeVectorField p) (H : ScalarJet1 p → ℝ)
    (q : ScalarJet1 p) : ℝ :=
  fderiv ℝ H q (X.xi q.1 q.2.1, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2)

/-- Unfolding of `prolong1Action` via `fderiv` on `ScalarJet1 p`. -/
theorem prolong1Action_def (X : ScalarPdeVectorField p) (H : ScalarJet1 p → ℝ)
    (q : ScalarJet1 p) :
    prolong1Action X H q =
      fderiv ℝ H q (X.xi q.1 q.2.1, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2) := by rfl

/-- On-shell Lie point symmetry predicate for a first-order scalar PDE `H(j¹u(z)) = 0` on a jet
domain `S ⊆ ScalarJet1 p`: for every smooth field `u : (Fin p → ℝ) → ℝ` and point `z` whose first
jet lies in `S` and satisfies `H(j¹u(z)) = 0`, the first prolongation `X^{[1]}(H)(j¹u(z))`
vanishes. -/
def IsFirstOrderPdeSymmetryOn (S : Set (ScalarJet1 p)) (X : ScalarPdeVectorField p)
    (H : ScalarJet1 p → ℝ) : Prop :=
  ∀ u : (Fin p → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ z : Fin p → ℝ,
    jet1Ext u z ∈ S → H (jet1Ext u z) = 0 → prolong1Action X H (jet1Ext u z) = 0

/-- Equivalence unfolding `IsFirstOrderPdeSymmetryOn`. -/
@[simp]
theorem isFirstOrderPdeSymmetryOn_iff (S : Set (ScalarJet1 p)) (X : ScalarPdeVectorField p)
    (H : ScalarJet1 p → ℝ) :
    IsFirstOrderPdeSymmetryOn S X H ↔
      ∀ u : (Fin p → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ z : Fin p → ℝ,
        jet1Ext u z ∈ S → H (jet1Ext u z) = 0 → prolong1Action X H (jet1Ext u z) = 0 := by rfl

/-- First-order jet functional `H_F(z, u, u₁) = ∑_{a=1}^n u_{a+1}^2 - F(z_0, u, u_0)` for the
generalized eikonal class `u_a u_a = F(t, u, u_t)`. -/
def generalizedEikonalJet1 {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ) (q : ScalarJet1 (n + 1)) : ℝ :=
  (∑ a : Fin n, (q.2.2 a.succ) ^ 2) - F (q.1 0) q.2.1 (q.2.2 0)

/-- Evaluation of `generalizedEikonalJet1 F q`. -/
@[simp]
theorem generalizedEikonalJet1_apply {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ) (q : ScalarJet1 (n + 1)) :
    generalizedEikonalJet1 F q =
      (∑ a : Fin n, (q.2.2 a.succ) ^ 2) - F (q.1 0) q.2.1 (q.2.2 0) := by rfl

/-- First-order jet functional `H_F(z, u, u₁) = ∑_{a=1}^n u_{a+1}^2 - F(u_0)` for the modified
eikonal class `u_a u_a = F(u_t)`. -/
def modifiedEikonalJet1 {n : ℕ} (F : ℝ → ℝ) (q : ScalarJet1 (n + 1)) : ℝ :=
  generalizedEikonalJet1 (fun _ _ w ↦ F w) q

/-- Evaluation of `modifiedEikonalJet1 F q`. -/
@[simp]
theorem modifiedEikonalJet1_apply {n : ℕ} (F : ℝ → ℝ) (q : ScalarJet1 (n + 1)) :
    modifiedEikonalJet1 F q = (∑ a : Fin n, (q.2.2 a.succ) ^ 2) - F (q.2.2 0) := by rfl

end FirstOrderSymmetries

/-! ### 6. First-order contact transformations and the Legendre transformation -/

section ContactAndLegendre

variable {m n : ℕ}

/-- First-order contact transformation format `x'_μ = φ_μ(x, u, u_x)`, `u' = Φ(x, u, u_x)`,
`u'_μ = Φ_μ(x, u, u_x)` on `m` independent variables. -/
@[ext]
structure FirstOrderContactMap (m : ℕ) where
  /-- Transformed independent coordinates `x'_μ = φ_μ(x, u, u_x)`. -/
  newCoord : ScalarJet1 m → (Fin m → ℝ)
  /-- Transformed dependent variable `u' = Φ(x, u, u_x)`. -/
  newVal : ScalarJet1 m → ℝ
  /-- Transformed first-derivative coordinates `u'_μ = Φ_μ(x, u, u_x)`. -/
  newDeriv : ScalarJet1 m → (Fin m → ℝ)

/-- Contact consistency (`du' - u'_μ dx'_μ = 0` on prolonged sections): whenever a `C^1` function
`u'` satisfies `u'(x'(z)) = Φ(j¹u(z))` on an open set `Ω`, its partial derivatives at `x'(z)`
equal `Φ_μ(j¹u(z))`. -/
def IsContactConsistentOn (C : FirstOrderContactMap m) (Ω : Set (Fin m → ℝ))
    (u u' : (Fin m → ℝ) → ℝ) : Prop :=
  (∀ z ∈ Ω, u' (C.newCoord (jet1Ext u z)) = C.newVal (jet1Ext u z)) ∧
    ∀ z ∈ Ω, ∀ μ : Fin m, spatialPartial μ u' (C.newCoord (jet1Ext u z)) =
      C.newDeriv (jet1Ext u z) μ

/-- Equivalence unfolding `IsContactConsistentOn`. -/
@[simp]
theorem isContactConsistentOn_iff (C : FirstOrderContactMap m) (Ω : Set (Fin m → ℝ))
    (u u' : (Fin m → ℝ) → ℝ) :
    IsContactConsistentOn C Ω u u' ↔
      (∀ z ∈ Ω, u' (C.newCoord (jet1Ext u z)) = C.newVal (jet1Ext u z)) ∧
        ∀ z ∈ Ω, ∀ μ : Fin m, spatialPartial μ u' (C.newCoord (jet1Ext u z)) =
          C.newDeriv (jet1Ext u z) μ := by rfl

/-- Spatial Legendre transform value `H = x_a u_{x_a} - u` of `u : Spacetime n → ℝ` at `p = (t, x)`
(Section 2, line 138). -/
def legendreH (u : Spacetime n → ℝ) (p : Spacetime n) : ℝ :=
  (∑ a : Fin n, p.2 a * spaceDeriv a u p) - u p

/-- Unfolding of `legendreH u p`. -/
theorem legendreH_def (u : Spacetime n → ℝ) (p : Spacetime n) :
    legendreH u p = (∑ a : Fin n, p.2 a * spaceDeriv a u p) - u p := by rfl

/-- Spatial Legendre coordinate map `p = (t, x) ↦ (y_0, y) = (t, ∇_x u(t, x))` in `Spacetime n`
(Section 2, lines 138–139). -/
def legendreCoordMap (u : Spacetime n → ℝ) (p : Spacetime n) : Spacetime n :=
  (p.1, spaceGradVec u p)

/-- Time component of `legendreCoordMap u p` is `p.1`. -/
@[simp]
theorem legendreCoordMap_fst (u : Spacetime n → ℝ) (p : Spacetime n) :
    (legendreCoordMap u p).1 = p.1 := by rfl

/-- Spatial component of `legendreCoordMap u p` is `spaceGradVec u p`. -/
@[simp]
theorem legendreCoordMap_snd (u : Spacetime n → ℝ) (p : Spacetime n) :
    (legendreCoordMap u p).2 = spaceGradVec u p := by rfl

/-- Contact-map representation of the spatial Legendre transformation
`y_0 = t`, `y_a = u_{x_a}`, `H = x_a u_{x_a} - u`, `H_{y_0} = -u_t`, `H_{y_a} = x_a` on
`ScalarJet1 (n + 1)` (Section 2, lines 138–141). -/
def legendreContactMap (n : ℕ) : FirstOrderContactMap (n + 1) where
  newCoord q := Fin.cases (q.1 0) (fun a ↦ q.2.2 a.succ)
  newVal q := (∑ a : Fin n, q.1 a.succ * q.2.2 a.succ) - q.2.1
  newDeriv q := Fin.cases (-q.2.2 0) (fun a ↦ q.1 a.succ)

/-- Transformed time coordinate `y_0 = t` of `legendreContactMap n`. -/
@[simp]
theorem legendreContactMap_newCoord_zero {n : ℕ} (q : ScalarJet1 (n + 1)) :
    (legendreContactMap n).newCoord q 0 = q.1 0 := by rfl

/-- Transformed spatial coordinate `y_a = u_{x_a}` of `legendreContactMap n`. -/
@[simp]
theorem legendreContactMap_newCoord_succ {n : ℕ} (q : ScalarJet1 (n + 1)) (a : Fin n) :
    (legendreContactMap n).newCoord q a.succ = q.2.2 a.succ := by rfl

/-- Transformed dependent value `H = x_a u_{x_a} - u` of `legendreContactMap n`. -/
@[simp]
theorem legendreContactMap_newVal {n : ℕ} (q : ScalarJet1 (n + 1)) :
    (legendreContactMap n).newVal q = (∑ a : Fin n, q.1 a.succ * q.2.2 a.succ) - q.2.1 := by rfl

/-- Transformed time derivative `H_{y_0} = -u_t` of `legendreContactMap n`. -/
@[simp]
theorem legendreContactMap_newDeriv_zero {n : ℕ} (q : ScalarJet1 (n + 1)) :
    (legendreContactMap n).newDeriv q 0 = -q.2.2 0 := by rfl

/-- Transformed spatial derivative `H_{y_a} = x_a` of `legendreContactMap n`. -/
@[simp]
theorem legendreContactMap_newDeriv_succ {n : ℕ} (q : ScalarJet1 (n + 1)) (a : Fin n) :
    (legendreContactMap n).newDeriv q a.succ = q.1 a.succ := by rfl

end ContactAndLegendre

end Papers.arxiv_2412_09636
