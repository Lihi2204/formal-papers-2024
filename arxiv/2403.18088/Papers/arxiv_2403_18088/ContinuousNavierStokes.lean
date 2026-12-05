module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Incompressible Navier–Stokes Equations and Integral Mass Balance

This module formalizes the continuous incompressible Navier–Stokes equations on $\mathbb{R}^d$
and the rectangular control-volume integral mass balance under standard Lean axioms from
Syver Døving Agdestein and Benjamin Sanderse, *Discretize first, filter next: learning
divergence-consistent closure models for large-eddy simulation* (`arXiv:2403.18088v2`).

## Main declarations

- **Continuous differential operators and Navier–Stokes equations**:
  `spatialPartial`, `contDiv`, `contGrad`, `contLaplacianVec`, `contConvectiveDiv`,
  `contConvectiveDiv_eq_advective_of_contDiv_eq_zero`, `IsContNavierStokesSolution`,
  `decayingShearVel2D`, `isContNavierStokesSolution_decayingShearVel2D`.
- **Control-volume integral mass balance**:
  `rectBoundaryFlux2D`, `rectBoundaryFlux2D_eq_zero`, `rectBoundaryFlux2D_div_vol_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 2.1 (`\label{eq:mass_continuous}`, `\label{eq:momentum_continuous}`):
    `contDiv`, `contGrad`, `contLaplacianVec`, `contConvectiveDiv`, `IsContNavierStokesSolution`.
  - Appendix A (`\label{eq:mass_integral}`):
    `rectBoundaryFlux2D`, `rectBoundaryFlux2D_eq_zero`, `rectBoundaryFlux2D_div_vol_eq_zero`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2403_18088

/-! ### Continuous differential operators and incompressible Navier–Stokes equations -/

private abbrev euclidProj {d : ℕ} (α : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) α

section ContinuousOperators
variable {d : ℕ}

/-- Continuous directional derivative $\partial_\alpha \varphi(x)$ along the $\alpha$-th standard
basis vector of $\mathbb{R}^d$. -/
def spatialPartial (α : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single α 1)
lemma spatialPartial_def (α : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial α φ x = fderiv ℝ φ x (EuclideanSpace.single α 1) := rfl

/-- When $\varphi$ is differentiable at $x$, the coordinate partial derivative agrees with the
one-dimensional derivative along the coordinate line $s \mapsto x + s e_\alpha$ at $s = 0$. -/
lemma spatialPartial_eq_deriv (α : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    spatialPartial α φ x = deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single α 1)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single α (1 : ℝ))
      (EuclideanSpace.single α 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ)) |>.const_add x
  have hbase : x + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ) = x := by simp
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • EuclideanSpace.single α 1) := by
    simpa only [hbase] using hφ.hasFDerivAt
  exact (h1.comp_hasDerivAt 0 hline).deriv.symm
@[simp] lemma deriv_line_eq_spatialPartial (α : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single α 1)) 0 = spatialPartial α φ x :=
  (spatialPartial_eq_deriv α hφ).symm
@[simp] lemma spatialPartial_const (α : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial α (fun _ ↦ c) x = 0 := by simp [spatialPartial]
@[simp, grind =] lemma spatialPartial_zero (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial α (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by simp [spatialPartial]
@[simp, grind =] lemma spatialPartial_neg (α : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial α (-φ) x = -spatialPartial α φ x := by simp [spatialPartial, fderiv_neg]
@[simp, grind =] lemma spatialPartial_smul (α : Fin d) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial α (c • φ) x = c * spatialPartial α φ x := by
  obtain rfl | hc := eq_or_ne c 0
  · simp [spatialPartial]
  · have : Invertible c := invertibleOfNonzero hc
    simp [spatialPartial, fderiv_const_smul_of_invertible]
@[simp] lemma spatialPartial_const_mul (α : Fin d) (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial α (fun y ↦ c * φ y) x = c * spatialPartial α φ x :=
  spatialPartial_smul α c φ x
lemma spatialPartial_add (α : Fin d) {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialPartial α (fun y ↦ φ y + ψ y) x = spatialPartial α φ x + spatialPartial α ψ x := by
  change fderiv ℝ (φ + ψ) x (EuclideanSpace.single α 1) = _; rw [fderiv_add hφ hψ]; rfl
lemma spatialPartial_sub (α : Fin d) {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialPartial α (fun y ↦ φ y - ψ y) x = spatialPartial α φ x - spatialPartial α ψ x := by
  change fderiv ℝ (φ - ψ) x (EuclideanSpace.single α 1) = _; rw [fderiv_sub hφ hψ]; rfl
lemma spatialPartial_mul (α : Fin d) {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialPartial α (fun y ↦ φ y * ψ y) x =
      φ x * spatialPartial α ψ x + ψ x * spatialPartial α φ x := by
  have hm := (hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv
  change fderiv ℝ (φ * ψ) x (EuclideanSpace.single α 1) = _; rw [hm]; simp [spatialPartial]
@[simp] lemma spatialPartial_coord (α β : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial α (fun y : EuclideanSpace ℝ (Fin d) ↦ y β) x = if α = β then 1 else 0 := by
  change fderiv ℝ (euclidProj β) x (EuclideanSpace.single α 1) = _
  rw [ContinuousLinearMap.fderiv]; simp [euclidProj, PiLp.single_apply, eq_comm]

/-- Continuous divergence $\nabla \cdot u(x) = \sum_{\alpha=1}^d \partial_\alpha u^\alpha(x)$ of a
velocity field on $\mathbb{R}^d$. -/
def contDiv (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α : Fin d, spatialPartial α (fun y ↦ u y α) x
lemma contDiv_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contDiv u x = ∑ α : Fin d, spatialPartial α (fun y ↦ u y α) x := rfl
@[simp] lemma contDiv_const (v : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    contDiv (fun _ ↦ v) x = 0 := by simp [contDiv]
@[simp, grind =] lemma contDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    contDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by simp [contDiv]

/-- Continuous pressure gradient $\nabla p(x) \in \mathbb{R}^d$ with components
$(\nabla p(x))^\alpha = \partial_\alpha p(x)$. -/
def contGrad (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ spatialPartial α p x)
lemma contGrad_def (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contGrad p x = WithLp.toLp 2 (fun α ↦ spatialPartial α p x) := rfl
@[simp, grind =] lemma contGrad_apply (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    contGrad p x α = spatialPartial α p x := rfl
@[simp] lemma contGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contGrad (fun _ ↦ c) x = 0 := by ext α; simp
@[simp, grind =] lemma contGrad_zero (x : EuclideanSpace ℝ (Fin d)) :
    contGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by ext α; simp

/-- Componentwise spatial vector Laplacian $\nabla^2 u(x) \in \mathbb{R}^d$ with components
$(\nabla^2 u(x))^\alpha = \sum_{\beta=1}^d \partial_\beta \partial_\beta u^\alpha(x)$. -/
def contLaplacianVec (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ ∑ β : Fin d, spatialPartial β (spatialPartial β (fun y ↦ u y α)) x)
lemma contLaplacianVec_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contLaplacianVec u x =
      WithLp.toLp 2
        (fun α ↦ ∑ β : Fin d, spatialPartial β (spatialPartial β (fun y ↦ u y α)) x) := rfl
@[simp, grind =] lemma contLaplacianVec_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    contLaplacianVec u x α =
      ∑ β : Fin d, spatialPartial β (spatialPartial β (fun y ↦ u y α)) x := rfl
@[simp] lemma contLaplacianVec_const (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contLaplacianVec (fun _ ↦ v) x = 0 := by
  ext α
  have hzero : ∀ β : Fin d,
      spatialPartial β (fun _ : EuclideanSpace ℝ (Fin d) ↦ v α) = fun _ ↦ (0 : ℝ) := by
    intro β; ext y; simp
  simp [hzero]
@[simp, grind =] lemma contLaplacianVec_zero (x : EuclideanSpace ℝ (Fin d)) :
    contLaplacianVec (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 :=
  contLaplacianVec_const 0 x

/-- Continuous convective divergence $\nabla \cdot (u u^\mathsf{T})(x) \in \mathbb{R}^d$ with
components $(\nabla \cdot (u u^\mathsf{T})(x))^\alpha = \sum_{\beta=1}^d \partial_\beta (u^\alpha
u^\beta)(x)$. -/
def contConvectiveDiv (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ ∑ β : Fin d, spatialPartial β (fun y ↦ u y α * u y β) x)
lemma contConvectiveDiv_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contConvectiveDiv u x =
      WithLp.toLp 2 (fun α ↦ ∑ β : Fin d, spatialPartial β (fun y ↦ u y α * u y β) x) := rfl
@[simp, grind =] lemma contConvectiveDiv_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    contConvectiveDiv u x α =
      ∑ β : Fin d, spatialPartial β (fun y ↦ u y α * u y β) x := rfl
@[simp] lemma contConvectiveDiv_const (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contConvectiveDiv (fun _ ↦ v) x = 0 := by ext α; simp
@[simp, grind =] lemma contConvectiveDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    contConvectiveDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 :=
  contConvectiveDiv_const 0 x

/-- For a differentiable velocity field $u$ satisfying $\nabla \cdot u(x) = 0$, the divergence-form
convective operator $\nabla \cdot (u u^\mathsf{T})$ agrees pointwise with the advective form
$(u \cdot \nabla) u$. -/
theorem contConvectiveDiv_eq_advective_of_contDiv_eq_zero
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hdiv : contDiv u x = 0)
    (α : Fin d) :
    contConvectiveDiv u x α = ∑ β : Fin d, u x β * spatialPartial β (fun y ↦ u y α) x := by
  have hcoord : ∀ γ : Fin d, DifferentiableAt ℝ (fun y ↦ u y γ) x := fun γ ↦
    (euclidProj γ).differentiableAt.comp x hu
  rw [contConvectiveDiv_apply]
  calc
    (∑ β : Fin d, spatialPartial β (fun y ↦ u y α * u y β) x)
      = ∑ β : Fin d, (u x α * spatialPartial β (fun y ↦ u y β) x +
          u x β * spatialPartial β (fun y ↦ u y α) x) :=
        Finset.sum_congr rfl fun β _ ↦ spatialPartial_mul β (hcoord α) (hcoord β)
    _ = u x α * contDiv u x + ∑ β : Fin d, u x β * spatialPartial β (fun y ↦ u y α) x := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, contDiv]
    _ = ∑ β : Fin d, u x β * spatialPartial β (fun y ↦ u y α) x := by
        rw [hdiv, mul_zero, zero_add]

/-- Classical smooth solution predicate for the continuous incompressible Navier–Stokes system
$\nabla \cdot u = 0$ and $\partial_t u + \nabla \cdot (u u^\mathsf{T}) = -\nabla p + \nu \nabla^2 u
+ f$ on $\mathbb{R}^d$ with kinematic viscosity $\nu$ and time-independent body force $f$. -/
def IsContNavierStokesSolution (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, Differentiable ℝ (fun t ↦ u t x)) ∧ (∀ t, ContDiff ℝ 2 (u t)) ∧
    (∀ t, Differentiable ℝ (p t)) ∧ (∀ t x, contDiv (u t) x = 0) ∧
    (∀ t x (α : Fin d), deriv (fun s ↦ u s x α) t + contConvectiveDiv (u t) x α =
      -contGrad (p t) x α + ν * contLaplacianVec (u t) x α + f x α)
@[simp, grind =] lemma isContNavierStokesSolution_iff (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsContNavierStokesSolution ν f u p ↔
      (∀ x, Differentiable ℝ (fun t ↦ u t x)) ∧ (∀ t, ContDiff ℝ 2 (u t)) ∧
        (∀ t, Differentiable ℝ (p t)) ∧ (∀ t x, contDiv (u t) x = 0) ∧
        (∀ t x (α : Fin d), deriv (fun s ↦ u s x α) t + contConvectiveDiv (u t) x α =
          -contGrad (p t) x α + ν * contLaplacianVec (u t) x α + f x α) := Iff.rfl
end ContinuousOperators

/-- Viscous decaying sinusoidal shear flow $u(t, x) = (e^{-\nu t} \sin(x_2), 0)$ on $\mathbb{R}^2$,
providing a non-stationary, spatially varying classical solution of the unforced incompressible
Navier–Stokes equations. -/
def decayingShearVel2D (ν : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.exp (-ν * t) * Real.sin (x 1)) • EuclideanSpace.single 0 1

/-- The viscous decaying sinusoidal shear flow solves the unforced two-dimensional continuous
incompressible Navier–Stokes system with zero pressure. -/
theorem isContNavierStokesSolution_decayingShearVel2D (ν : ℝ) :
    IsContNavierStokesSolution ν 0 (decayingShearVel2D ν) 0 := by
  have hsingle0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have hsin_diff : ∀ y : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 1)) y :=
    fun y ↦ Real.differentiable_sin.differentiableAt.comp y (euclidProj 1).differentiableAt
  have hcos_diff : ∀ y : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z 1)) y :=
    fun y ↦ Real.differentiable_cos.differentiableAt.comp y (euclidProj 1).differentiableAt
  have hsin_p0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      spatialPartial 0 (fun z ↦ Real.sin (z 1)) y = 0 := fun y ↦ by
    rw [spatialPartial_eq_deriv 0 (hsin_diff y)]
    have hl : (fun s : ℝ ↦ Real.sin ((y + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) =
        fun _ ↦ Real.sin (y 1) := by ext s; simp
    rw [hl, deriv_const]
  have hsin_p1 : ∀ y : EuclideanSpace ℝ (Fin 2),
      spatialPartial 1 (fun z ↦ Real.sin (z 1)) y = Real.cos (y 1) := fun y ↦ by
    rw [spatialPartial_eq_deriv 1 (hsin_diff y)]
    have hl : (fun s : ℝ ↦ Real.sin ((y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) =
        fun s ↦ Real.sin (y 1 + s) := by ext s; simp
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (y 1 + s)) (Real.cos (y 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).sin
    rw [hl, hd.deriv]
  have hcos_p1 : ∀ y : EuclideanSpace ℝ (Fin 2),
      spatialPartial 1 (fun z ↦ Real.cos (z 1)) y = -Real.sin (y 1) := fun y ↦ by
    rw [spatialPartial_eq_deriv 1 (hcos_diff y)]
    have hl : (fun s : ℝ ↦ Real.cos ((y + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) =
        fun s ↦ Real.cos (y 1 + s) := by ext s; simp
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (y 1 + s)) (-Real.sin (y 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).cos
    rw [hl, hd.deriv]
  refine ⟨fun x ↦ (((differentiable_id.const_mul (-ν)).exp).mul_const
    (Real.sin (x 1))).smul_const (EuclideanSpace.single 0 1), fun t ↦
    (contDiff_const.mul (Real.contDiff_sin.comp (euclidProj (1 : Fin 2)).contDiff)).smul
      contDiff_const, fun _ ↦ differentiable_const 0, fun t x ↦ by
      rw [contDiv, Fin.sum_univ_two]; simp [decayingShearVel2D, hsin_p0], fun t x α ↦ ?_⟩
  fin_cases α
  · change deriv (fun s ↦ decayingShearVel2D ν s x 0) t +
        contConvectiveDiv (decayingShearVel2D ν t) x 0 =
      -contGrad ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t) x 0 +
        ν * contLaplacianVec (decayingShearVel2D ν t) x 0 +
        (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x 0
    have hdt : HasDerivAt (fun s : ℝ ↦ decayingShearVel2D ν s x 0)
        ((-ν * Real.exp (-ν * t)) * Real.sin (x 1)) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * s))
          (Real.exp (-ν * t) * (-ν)) t := by simpa using ((hasDerivAt_id t).const_mul (-ν)).exp
      simpa [decayingShearVel2D, hsingle0, mul_comm, mul_left_comm, mul_assoc] using
        hexp.mul_const (Real.sin (x 1))
    have hconv : contConvectiveDiv (decayingShearVel2D ν t) x 0 = 0 := by
      rw [contConvectiveDiv_apply, Fin.sum_univ_two]
      have hf0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          decayingShearVel2D ν t y 0 * decayingShearVel2D ν t y 0) =
          fun y ↦ (Real.exp (-ν * t) * Real.sin (y 1)) *
            (Real.exp (-ν * t) * Real.sin (y 1)) := by ext y; simp [decayingShearVel2D]
      have hf1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          decayingShearVel2D ν t y 0 * decayingShearVel2D ν t y 1) = fun _ ↦ 0 := by
        ext y; simp [decayingShearVel2D]
      have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-ν * t) * Real.sin (y 1)) x := (differentiableAt_const _).mul (hsin_diff x)
      rw [hf0, hf1, spatialPartial_mul 0 hd hd]; simp [hsin_p0]
    have hlap : contLaplacianVec (decayingShearVel2D ν t) x 0 =
        -Real.exp (-ν * t) * Real.sin (x 1) := by
      rw [contLaplacianVec_apply, Fin.sum_univ_two]
      have hp0 : spatialPartial 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          decayingShearVel2D ν t y 0) = fun _ ↦ 0 := by ext y; simp [decayingShearVel2D, hsin_p0]
      have hp1 : spatialPartial 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          decayingShearVel2D ν t y 0) = fun y ↦ Real.exp (-ν * t) * Real.cos (y 1) := by
        ext y; simp [decayingShearVel2D, hsin_p1]
      rw [hp0, hp1]; simp [hcos_p1]
    rw [hdt.deriv, hconv, hlap]; simp; ring
  · change deriv (fun s ↦ decayingShearVel2D ν s x 1) t +
        contConvectiveDiv (decayingShearVel2D ν t) x 1 =
      -contGrad ((0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) t) x 1 +
        ν * contLaplacianVec (decayingShearVel2D ν t) x 1 +
        (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x 1
    have hzero_t : (fun s : ℝ ↦ decayingShearVel2D ν s x 1) = fun _ ↦ 0 := by
      ext s; simp [decayingShearVel2D]
    have hzero_y : (fun y : EuclideanSpace ℝ (Fin 2) ↦ decayingShearVel2D ν t y 1) =
        fun _ ↦ 0 := by ext y; simp [decayingShearVel2D]
    have hconv1 : contConvectiveDiv (decayingShearVel2D ν t) x 1 = 0 := by
      rw [contConvectiveDiv_apply, Fin.sum_univ_two]; simp [decayingShearVel2D]
    have hlap1 : contLaplacianVec (decayingShearVel2D ν t) x 1 = 0 := by
      rw [contLaplacianVec_apply, hzero_y]
      have hpz : ∀ β : Fin 2,
          spatialPartial β (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        intro β; ext y; simp
      simp [hpz]
    rw [hzero_t, hconv1, hlap1]; simp

private def vec2 (r s : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, s]

private lemma vec2_eq_smul_add (r s : ℝ) :
    vec2 r s =
      r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [vec2]

/-- Outward normal boundary flux $\int_{\partial \mathcal{O}} u \cdot n \, \mathrm{d}\Gamma$ of a
planar velocity field $u : \mathbb{R}^2 \to \mathbb{R}^2$ across the boundary of the rectangle
$\mathcal{O} = [a_1, b_1] \times [a_2, b_2]$. -/
def rectBoundaryFlux2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (∫ y in Set.Icc a₂ b₂, (u (WithLp.toLp 2 ![b₁, y]) 0 - u (WithLp.toLp 2 ![a₁, y]) 0)) +
    (∫ x in Set.Icc a₁ b₁, (u (WithLp.toLp 2 ![x, b₂]) 1 - u (WithLp.toLp 2 ![x, a₂]) 1))

lemma rectBoundaryFlux2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a₁ b₁ a₂ b₂ : ℝ) :
    rectBoundaryFlux2D u a₁ b₁ a₂ b₂ =
      (∫ y in Set.Icc a₂ b₂, (u (WithLp.toLp 2 ![b₁, y]) 0 - u (WithLp.toLp 2 ![a₁, y]) 0)) +
        (∫ x in Set.Icc a₁ b₁,
          (u (WithLp.toLp 2 ![x, b₂]) 1 - u (WithLp.toLp 2 ![x, a₂]) 1)) := rfl

/-- For a $C^1$ planar velocity field $u$ with $\nabla \cdot u = 0$ everywhere, the outward normal
boundary flux across any rectangle $[a_1, b_1] \times [a_2, b_2]$ with $a_1 \le b_1$ and
$a_2 \le b_2$ vanishes identically. -/
theorem rectBoundaryFlux2D_eq_zero {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hu : ContDiff ℝ 1 u) (hdiv : ∀ x, contDiv u x = 0) :
    rectBoundaryFlux2D u a₁ b₁ a₂ b₂ = 0 := by
  have hvec_cont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
    simp_rw [vec2_eq_smul_add]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hu_cd : ∀ α : Fin 2, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ u z α) :=
    fun α ↦ (euclidProj α).contDiff.comp hu
  have hu_diff : ∀ α : Fin 2, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ u z α) :=
    fun α ↦ (hu_cd α).differentiable one_ne_zero
  have hpart_cont : ∀ α : Fin 2,
      Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ spatialPartial α (fun w ↦ u w α) z) :=
    fun α ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α 1)).continuous.comp
      ((hu_cd α).continuous_fderiv one_ne_zero)
  let g₀ : ℝ → ℝ → ℝ := fun y x ↦ spatialPartial 0 (fun w ↦ u w 0) (vec2 x y)
  let g₁ : ℝ → ℝ → ℝ := fun x y ↦ spatialPartial 1 (fun w ↦ u w 1) (vec2 x y)
  have hg₀_cont : Continuous (Function.uncurry g₀) :=
    (hpart_cont 0).comp (hvec_cont.comp continuous_swap)
  have hg₁_cont : Continuous (Function.uncurry g₁) := (hpart_cont 1).comp hvec_cont
  have hftc₀ : ∀ y : ℝ, ∫ x in a₁..b₁, g₀ y x = u (vec2 b₁ y) 0 - u (vec2 a₁ y) 0 := fun y ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ u (vec2 r y) 0)
      (fun x _ ↦ ?_)
      ((hg₀_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    have hline : HasDerivAt (fun r : ℝ ↦ vec2 r y) (EuclideanSpace.single (0 : Fin 2) 1) x := by
      simp_rw [vec2_eq_smul_add]; simpa using ((hasDerivAt_id x).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    exact (hu_diff 0 (vec2 x y)).hasFDerivAt.comp_hasDerivAt x hline
  have hftc₁ : ∀ x : ℝ, ∫ y in a₂..b₂, g₁ x y = u (vec2 x b₂) 1 - u (vec2 x a₂) 1 := fun x ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ u (vec2 x s) 1)
      (fun y _ ↦ ?_)
      ((hg₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    have hline : HasDerivAt (fun s : ℝ ↦ vec2 x s) (EuclideanSpace.single (1 : Fin 2) 1) y := by
      simp_rw [vec2_eq_smul_add]; simpa using ((hasDerivAt_id y).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    exact (hu_diff 1 (vec2 x y)).hasFDerivAt.comp_hasDerivAt y hline
  have hI₁ : ∫ y in Set.Icc a₂ b₂, (u (vec2 b₁ y) 0 - u (vec2 a₁ y) 0) =
      ∫ y in a₂..b₂, ∫ x in a₁..b₁, g₀ y x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₂]
    exact intervalIntegral.integral_congr fun y _ ↦ (hftc₀ y).symm
  have hI₂ : ∫ x in Set.Icc a₁ b₁, (u (vec2 x b₂) 1 - u (vec2 x a₂) 1) =
      ∫ x in a₁..b₁, ∫ y in a₂..b₂, g₁ x y := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₁]
    exact intervalIntegral.integral_congr fun x _ ↦ (hftc₁ x).symm
  have hswap : ∫ y in a₂..b₂, ∫ x in a₁..b₁, g₀ y x = ∫ x in a₁..b₁, ∫ y in a₂..b₂, g₀ y x :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap
      ((hg₀_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  change (∫ y in Set.Icc a₂ b₂, (u (vec2 b₁ y) 0 - u (vec2 a₁ y) 0)) +
      (∫ x in Set.Icc a₁ b₁, (u (vec2 x b₂) 1 - u (vec2 x a₂) 1)) = 0
  rw [hI₁, hI₂, hswap]
  have hint₀ : ∀ x : ℝ, IntervalIntegrable (fun y ↦ g₀ y x) MeasureTheory.volume a₂ b₂ :=
    fun x ↦ (hg₀_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a₂ b₂
  have hint₁ : ∀ x : ℝ, IntervalIntegrable (g₁ x) MeasureTheory.volume a₂ b₂ :=
    fun x ↦ (hg₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a₂ b₂
  have hcont_bdy : Continuous (fun x ↦ u (vec2 x b₂) 1 - u (vec2 x a₂) 1) :=
    (((hu_cd 1).continuous.comp hvec_cont).comp (continuous_id.prodMk continuous_const)).sub
      (((hu_cd 1).continuous.comp hvec_cont).comp (continuous_id.prodMk continuous_const))
  have houter₁ : IntervalIntegrable (fun x ↦ ∫ y in a₂..b₂, g₁ x y) MeasureTheory.volume a₁ b₁ := by
    rw [show (fun x ↦ ∫ y in a₂..b₂, g₁ x y) = _ from funext hftc₁]
    exact hcont_bdy.intervalIntegrable a₁ b₁
  have houter₀ : IntervalIntegrable (fun x ↦ ∫ y in a₂..b₂, g₀ y x) MeasureTheory.volume a₁ b₁ := by
    have heq : (fun x ↦ ∫ y in a₂..b₂, g₀ y x) = fun x ↦ -(∫ y in a₂..b₂, g₁ x y) := by
      ext x; rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hd := hdiv (vec2 x y); rw [contDiv, Fin.sum_univ_two] at hd; linarith
    rw [heq]; exact houter₁.neg
  rw [← intervalIntegral.integral_add houter₀ houter₁]
  have hzero_in : ∀ x : ℝ, (∫ y in a₂..b₂, g₀ y x) + (∫ y in a₂..b₂, g₁ x y) = 0 := fun x ↦ by
    rw [← intervalIntegral.integral_add (hint₀ x) (hint₁ x)]
    have hpt : ∀ y : ℝ, g₀ y x + g₁ x y = 0 := fun y ↦ by
      have hd := hdiv (vec2 x y); rwa [contDiv, Fin.sum_univ_two] at hd
    simp [hpt]
  simp [hzero_in]

/-- Rectangular control-volume integral mass balance: for a $C^1$ divergence-free velocity field
$u : \mathbb{R}^2 \to \mathbb{R}^2$ on a non-degenerate rectangle
$\mathcal{O} = [a_1, b_1] \times [a_2, b_2]$ ($a_1 < b_1$, $a_2 < b_2$), the volume-normalized
outward boundary flux $|\mathcal{O}|^{-1} \int_{\partial \mathcal{O}} u \cdot n \, \mathrm{d}\Gamma$
vanishes. -/
theorem rectBoundaryFlux2D_div_vol_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (hu : ContDiff ℝ 1 u) (hdiv : ∀ x, contDiv u x = 0) :
    rectBoundaryFlux2D u a₁ b₁ a₂ b₂ / ((b₁ - a₁) * (b₂ - a₂)) = 0 := by
  rw [rectBoundaryFlux2D_eq_zero ha₁.le ha₂.le hu hdiv, zero_div]


end Papers.arxiv_2403_18088
