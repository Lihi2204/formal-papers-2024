module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter H. Nickeler, Michaela Kraus, "Rings,
   shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear
   hydrodynamics", arXiv:2401.08416 (v1), https://arxiv.org/abs/2401.08416v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ideal Hydrodynamics and Stationary 3D Incompressible Flows

Formalization of Sections 2.1 and 2.2 (equations (1)–(8)) of Nickeler and Kraus,
*Rings, shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear
hydrodynamics* (`arXiv:2401.08416v1`).

## Main declarations

* `IsIdealMassContinuity`, `isIdealMassContinuity_iff_pointwiseDiv`: ideal mass continuity
  equation (1), $\partial_t \rho + \nabla \cdot (\rho \mathbf{v}) = 0$.
* `IsIdealEulerMomentum`, `isIdealEulerMomentum_iff_gravitationalAccel`: ideal Euler momentum
  equation (2), $\rho (\partial_t \mathbf{v} + (\mathbf{v} \cdot \nabla)\mathbf{v}) =
  -\nabla p + \rho \mathbf{g}$ with $\mathbf{g} = -\nabla \phi$.
* `stationary_incompressible_mass_orthog`: stationary incompressible orthogonality (3),
  $\mathbf{v} \cdot \nabla \rho = 0$.
* `streamingVector`, `streamingVector_orthog_grad`, `pointwiseDiv_streamingVector_eq_zero`,
  `pointwiseDiv_eq_zero_of_streamingVector`: the auxiliary streaming vector (4),
  $\mathbf{w} = \sqrt{\rho}\mathbf{v}$, and its solenoidal/orthogonality system (5).
* `bernoulliPressure`, `bernoulliPressure_eq_streaming`: Bernoulli pressure (6),
  $\Pi = p + \frac{1}{2}\rho \|\mathbf{v}\|^2 = p + \frac{1}{2}\|\mathbf{w}\|^2$.
* `weber_convection_identity`: Lamb–Weber identity (7),
  $(\mathbf{w} \cdot \nabla)\mathbf{w} = \nabla(\frac{1}{2}\|\mathbf{w}\|^2) -
  \mathbf{w} \times (\nabla \times \mathbf{w})$.
* `directionalConvection_streamingVector_eq`, `stationary_incompressible_bernoulli_euler`:
  3D stationary Bernoulli–Euler momentum equation (8),
  $\nabla \Pi = \mathbf{w} \times (\nabla \times \mathbf{w}) - \rho \nabla \phi$.
* `exists_nontrivial_stationary_bernoulli_euler`: non-vacuity witness on a cylindrical rigid-body
  rotating flow with non-constant radial density and gravitational potential.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08416

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE TauCeti.PDE
open scoped Gradient RealInnerProductSpace Topology

/-! ### Private vector-calculus helpers -/

private lemma grad_apply_eq_fderiv_single_aux (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma pointwiseDiv_smul_aux {f : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    pointwiseDiv (fun y ↦ f y • u y) x = ⟪∇ f x, u x⟫_ℝ + f x * pointwiseDiv u x := by
  have hfderiv : fderiv ℝ (fun y ↦ f y • u y) x =
      f x • fderiv ℝ u x + (fderiv ℝ f x).smulRight (u x) :=
    (hf.hasFDerivAt.smul hu.hasFDerivAt).fderiv
  rw [pointwiseDiv_apply, pointwiseDiv_apply, hfderiv]
  change LinearMap.trace ℝ Vec3
      (f x • (fderiv ℝ u x : Vec3 →ₗ[ℝ] Vec3) +
        ((fderiv ℝ f x : Vec3 →ₗ[ℝ] ℝ).smulRight (u x))) =
    ⟪∇ f x, u x⟫_ℝ + f x * LinearMap.trace ℝ Vec3 (fderiv ℝ u x : Vec3 →ₗ[ℝ] Vec3)
  rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, inner_gradient_left, add_comm]
  rfl

private lemma directionalConvection_eq_spatialConvection_aux {a b : Vec3 → Vec3} {x : Vec3}
    (hb : DifferentiableAt ℝ b x) :
    directionalConvection a b x = spatialConvection a b x := by
  ext i
  have hcomp : (fun y ↦ b y i) = (proj i : Vec3 →L[ℝ] ℝ) ∘ b := rfl
  rw [directionalConvection_apply, spatialConvection_apply, real_inner_comm,
    inner_gradient_left, hcomp,
    fderiv_comp x (proj i : Vec3 →L[ℝ] ℝ).differentiableAt hb,
    (proj i : Vec3 →L[ℝ] ℝ).fderiv]
  rfl

/-! ### 1. Basic equations of ideal hydrodynamics (Section 2.1, eqs. (1)–(2)) -/

/-- Pointwise ideal mass continuity equation (eq. (1)):
$\partial_t \rho(t, x) + \langle \nabla \rho(t, x), \mathbf{v}(t, x) \rangle +
\rho(t, x)\, (\nabla \cdot \mathbf{v}(t))(x) = 0$. -/
def IsIdealMassContinuity (ρ : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) : Prop :=
  deriv (fun s ↦ ρ s x) t + ⟪∇ (ρ t) x, v t x⟫_ℝ + ρ t x * pointwiseDiv (v t) x = 0

/-- Definitional unfolding of `IsIdealMassContinuity`. -/
theorem isIdealMassContinuity_def (ρ : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) :
    IsIdealMassContinuity ρ v t x =
      (deriv (fun s ↦ ρ s x) t + ⟪∇ (ρ t) x, v t x⟫_ℝ +
        ρ t x * pointwiseDiv (v t) x = 0) := by
  unfold IsIdealMassContinuity; rfl

/-- Characterization of `IsIdealMassContinuity`. -/
@[simp, grind =]
theorem isIdealMassContinuity_iff (ρ : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) :
    IsIdealMassContinuity ρ v t x ↔
      deriv (fun s ↦ ρ s x) t + ⟪∇ (ρ t) x, v t x⟫_ℝ +
        ρ t x * pointwiseDiv (v t) x = 0 := by
  unfold IsIdealMassContinuity; exact Iff.rfl

/-- Equivalence of `IsIdealMassContinuity` with the conservative flux-divergence form
$\partial_t \rho(t, x) + \nabla \cdot (\rho(t, \cdot)\,\mathbf{v}(t, \cdot))(x) = 0$
(eq. (1)) when $\rho(t, \cdot)$ and $\mathbf{v}(t, \cdot)$ are Fréchet differentiable at $x$. -/
theorem isIdealMassContinuity_iff_pointwiseDiv {ρ : ℝ → Vec3 → ℝ} {v : ℝ → Vec3 → Vec3}
    {t : ℝ} {x : Vec3} (hρ : DifferentiableAt ℝ (ρ t) x) (hv : DifferentiableAt ℝ (v t) x) :
    IsIdealMassContinuity ρ v t x ↔
      deriv (fun s ↦ ρ s x) t + pointwiseDiv (fun y ↦ ρ t y • v t y) x = 0 := by
  rw [isIdealMassContinuity_iff, pointwiseDiv_smul_aux hρ hv, add_assoc]

/-- Pointwise ideal Euler momentum equation (eq. (2)) with gravitational potential $\phi$
($\mathbf{g} = -\nabla \phi$):
$\rho(t, x)\,(\partial_t \mathbf{v}(t, x) + (\mathbf{v}(t) \cdot \nabla)\mathbf{v}(t)(x)) =
-(\nabla p(t, x) + \rho(t, x)\,\nabla \phi(t, x))$. -/
def IsIdealEulerMomentum (ρ p φ : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) : Prop :=
  ρ t x • (deriv (fun s ↦ v s x) t + directionalConvection (v t) (v t) x) =
    -(∇ (p t) x + ρ t x • ∇ (φ t) x)

/-- Definitional unfolding of `IsIdealEulerMomentum`. -/
theorem isIdealEulerMomentum_def (ρ p φ : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) :
    IsIdealEulerMomentum ρ p φ v t x =
      (ρ t x • (deriv (fun s ↦ v s x) t + directionalConvection (v t) (v t) x) =
        -(∇ (p t) x + ρ t x • ∇ (φ t) x)) := by
  unfold IsIdealEulerMomentum; rfl

/-- Characterization of `IsIdealEulerMomentum`. -/
@[simp, grind =]
theorem isIdealEulerMomentum_iff (ρ p φ : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) :
    IsIdealEulerMomentum ρ p φ v t x ↔
      ρ t x • (deriv (fun s ↦ v s x) t + directionalConvection (v t) (v t) x) =
        -(∇ (p t) x + ρ t x • ∇ (φ t) x) := by
  unfold IsIdealEulerMomentum; exact Iff.rfl

/-- Equivalent formulation of `IsIdealEulerMomentum` explicitly writing the gravitational
acceleration $\mathbf{g}(t, x) = -\nabla \phi(t, x)$ as in eq. (2). -/
theorem isIdealEulerMomentum_iff_gravitationalAccel (ρ p φ : ℝ → Vec3 → ℝ)
    (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    IsIdealEulerMomentum ρ p φ v t x ↔
      ρ t x • (deriv (fun s ↦ v s x) t + directionalConvection (v t) (v t) x) =
        -∇ (p t) x + ρ t x • (-∇ (φ t) x) := by
  rw [isIdealEulerMomentum_iff, neg_add, smul_neg]

/-! ### 2. Stationary 3D incompressible flows and streaming vector (Section 2.2, eqs. (3)–(5)) -/

/-- For a stationary ($\partial_t \rho = 0$) and incompressible ($\nabla \cdot \mathbf{v} = 0$)
flow satisfying ideal mass continuity, the velocity field is orthogonal to the density gradient:
$\langle \mathbf{v}(t, x), \nabla \rho(t, x) \rangle = 0$ (eq. (3)). -/
theorem stationary_incompressible_mass_orthog {ρ : ℝ → Vec3 → ℝ} {v : ℝ → Vec3 → Vec3}
    {t : ℝ} {x : Vec3} (hmass : IsIdealMassContinuity ρ v t x)
    (hstat : deriv (fun s ↦ ρ s x) t = 0) (hincomp : pointwiseDiv (v t) x = 0) :
    ⟪v t x, ∇ (ρ t) x⟫_ℝ = 0 := by
  rw [isIdealMassContinuity_iff, hstat, hincomp, mul_zero, zero_add, add_zero,
    real_inner_comm] at hmass
  exact hmass

/-- Auxiliary streaming vector $\mathbf{w}(x) = \sqrt{\rho(x)}\,\mathbf{v}(x)$ (eq. (4)). -/
def streamingVector (ρ : Vec3 → ℝ) (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  Real.sqrt (ρ x) • v x

/-- Definitional formula for `streamingVector`. -/
theorem streamingVector_def (ρ : Vec3 → ℝ) (v : Vec3 → Vec3) (x : Vec3) :
    streamingVector ρ v x = Real.sqrt (ρ x) • v x := by
  unfold streamingVector; rfl

/-- Evaluation formula for `streamingVector`: $\mathbf{w}(x) = \sqrt{\rho(x)}\,\mathbf{v}(x)$. -/
@[simp, grind =]
theorem streamingVector_apply (ρ : Vec3 → ℝ) (v : Vec3 → Vec3) (x : Vec3) :
    streamingVector ρ v x = Real.sqrt (ρ x) • v x := by
  unfold streamingVector; rfl

/-- Squared Euclidean norm of the streaming vector when $0 \le \rho(x)$:
$\|\mathbf{w}(x)\|^2 = \rho(x)\,\|\mathbf{v}(x)\|^2$. -/
theorem streamingVector_norm_sq {ρ : Vec3 → ℝ} (v : Vec3 → Vec3) {x : Vec3} (hρ : 0 ≤ ρ x) :
    ‖streamingVector ρ v x‖ ^ 2 = ρ x * ‖v x‖ ^ 2 := by
  rw [streamingVector_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hρ]

/-- Fréchet differentiability of $\mathbf{w} = \sqrt{\rho}\,\mathbf{v}$ at a point where
$\rho(x) > 0$ and both $\rho$ and $\mathbf{v}$ are differentiable. -/
theorem differentiableAt_streamingVector {ρ : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (hρpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (streamingVector ρ v) x := by
  rw [show streamingVector ρ v = fun y ↦ Real.sqrt (ρ y) • v y from
    funext fun y ↦ streamingVector_apply ρ v y]
  exact (hρ.sqrt hρpos.ne').smul hv

/-- First conjunct of eq. (5): if $\mathbf{v}(x) \perp \nabla \rho(x)$, then
$\langle \mathbf{w}(x), \nabla \rho(x) \rangle = 0$. -/
theorem streamingVector_orthog_grad {ρ : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (horth : ⟪v x, ∇ ρ x⟫_ℝ = 0) :
    ⟪streamingVector ρ v x, ∇ ρ x⟫_ℝ = 0 := by
  rw [streamingVector_apply, real_inner_smul_left, horth, mul_zero]

/-- Pointwise divergence expansion of the streaming vector $\mathbf{w} = \sqrt{\rho}\,\mathbf{v}$
for $\rho(x) > 0$:
$(\nabla \cdot \mathbf{w})(x) = \frac{1}{2\sqrt{\rho(x)}}
\langle \mathbf{v}(x), \nabla \rho(x) \rangle + \sqrt{\rho(x)}\,(\nabla \cdot \mathbf{v})(x)$. -/
theorem pointwiseDiv_streamingVector_eq {ρ : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (hρpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x) :
    pointwiseDiv (streamingVector ρ v) x =
      (1 / (2 * Real.sqrt (ρ x))) * ⟪v x, ∇ ρ x⟫_ℝ +
        Real.sqrt (ρ x) * pointwiseDiv v x := by
  have hsqrt : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ y)) x := hρ.sqrt hρpos.ne'
  rw [show streamingVector ρ v = fun y ↦ Real.sqrt (ρ y) • v y from
    funext fun y ↦ streamingVector_apply ρ v y,
    pointwiseDiv_smul_aux hsqrt hv]
  congr 1
  rw [inner_gradient_left, fderiv_sqrt hρ hρpos.ne', smul_apply, smul_eq_mul,
    ← inner_gradient_left, real_inner_comm]

/-- Second conjunct of eq. (5): when $\rho(x) > 0$, $\nabla \cdot \mathbf{v}(x) = 0$, and
$\langle \mathbf{v}(x), \nabla \rho(x) \rangle = 0$, the streaming vector is solenoidal:
$(\nabla \cdot \mathbf{w})(x) = 0$. -/
theorem pointwiseDiv_streamingVector_eq_zero {ρ : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (hρpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x)
    (hdiv : pointwiseDiv v x = 0) (horth : ⟪v x, ∇ ρ x⟫_ℝ = 0) :
    pointwiseDiv (streamingVector ρ v) x = 0 := by
  rw [pointwiseDiv_streamingVector_eq hρpos hρ hv, horth, hdiv, mul_zero, mul_zero, add_zero]

/-- Converse to `pointwiseDiv_streamingVector_eq_zero`: when $\rho(x) > 0$, if
$\langle \mathbf{w}(x), \nabla \rho(x) \rangle = 0$ and $(\nabla \cdot \mathbf{w})(x) = 0$,
then $(\nabla \cdot \mathbf{v})(x) = 0$. -/
theorem pointwiseDiv_eq_zero_of_streamingVector {ρ : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (hρpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x)
    (horth : ⟪streamingVector ρ v x, ∇ ρ x⟫_ℝ = 0)
    (hdiv : pointwiseDiv (streamingVector ρ v) x = 0) :
    pointwiseDiv v x = 0 := by
  have hsq_pos : 0 < Real.sqrt (ρ x) := Real.sqrt_pos.mpr hρpos
  rw [streamingVector_apply, real_inner_smul_left] at horth
  have hv_orth : ⟪v x, ∇ ρ x⟫_ℝ = 0 := (mul_eq_zero.mp horth).resolve_left hsq_pos.ne'
  rw [pointwiseDiv_streamingVector_eq hρpos hρ hv, hv_orth, mul_zero, zero_add] at hdiv
  exact (mul_eq_zero.mp hdiv).resolve_left hsq_pos.ne'

/-! ### 3. Bernoulli pressure, Weber identity, and Bernoulli–Euler equation (eqs. (6)–(8)) -/

/-- Bernoulli pressure (total pressure) $\Pi(x) = p(x) + \frac{1}{2}\rho(x)\|\mathbf{v}(x)\|^2$
(eq. (6)). -/
def bernoulliPressure (ρ p : Vec3 → ℝ) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  p x + (1 / 2 : ℝ) * ρ x * ‖v x‖ ^ 2

/-- Definitional formula for `bernoulliPressure`. -/
theorem bernoulliPressure_def (ρ p : Vec3 → ℝ) (v : Vec3 → Vec3) (x : Vec3) :
    bernoulliPressure ρ p v x = p x + (1 / 2 : ℝ) * ρ x * ‖v x‖ ^ 2 := by
  unfold bernoulliPressure; rfl

/-- Evaluation formula for `bernoulliPressure`. -/
@[simp, grind =]
theorem bernoulliPressure_apply (ρ p : Vec3 → ℝ) (v : Vec3 → Vec3) (x : Vec3) :
    bernoulliPressure ρ p v x = p x + (1 / 2 : ℝ) * ρ x * ‖v x‖ ^ 2 := by
  unfold bernoulliPressure; rfl

/-- Streaming-vector form of the Bernoulli pressure when $0 \le \rho(x)$ (eq. (6)):
$\Pi(x) = p(x) + \frac{1}{2}\|\mathbf{w}(x)\|^2$. -/
theorem bernoulliPressure_eq_streaming {ρ : Vec3 → ℝ} (p : Vec3 → ℝ) (v : Vec3 → Vec3)
    {x : Vec3} (hρ : 0 ≤ ρ x) :
    bernoulliPressure ρ p v x = p x + (1 / 2 : ℝ) * ‖streamingVector ρ v x‖ ^ 2 := by
  rw [bernoulliPressure_apply, streamingVector_norm_sq v hρ, mul_assoc]

/-- Weber vector-calculus identity (eq. (7)): for any vector field $\mathbf{w}$ Fréchet
differentiable at $x$,
$(\mathbf{w} \cdot \nabla)\mathbf{w}(x) = \frac{1}{2}\nabla(\|\mathbf{w}\|^2)(x) -
\mathbf{w}(x) \times (\nabla \times \mathbf{w})(x)$. -/
theorem weber_convection_identity {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x) :
    directionalConvection w w x =
      (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w y‖ ^ 2) x - crossProduct3D (w x) (vecCurl w x) := by
  rw [directionalConvection_eq_spatialConvection_aux hw]
  exact spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt hw

/-- Self-convection identity for the streaming vector $\mathbf{w} = \sqrt{\rho}\,\mathbf{v}$:
when $\rho(x) > 0$ and $\langle \mathbf{w}(x), \nabla \rho(x) \rangle = 0$,
$(\mathbf{w} \cdot \nabla)\mathbf{w}(x) = \rho(x)\,(\mathbf{v} \cdot \nabla)\mathbf{v}(x)$. -/
theorem directionalConvection_streamingVector_eq {ρ : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (hρpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x)
    (horth : ⟪streamingVector ρ v x, ∇ ρ x⟫_ℝ = 0) :
    directionalConvection (streamingVector ρ v) (streamingVector ρ v) x =
      ρ x • directionalConvection v v x := by
  have hsqrt : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ y)) x := hρ.sqrt hρpos.ne'
  have hfderiv : fderiv ℝ (fun y ↦ Real.sqrt (ρ y) • v y) x =
      Real.sqrt (ρ x) • fderiv ℝ v x +
        (fderiv ℝ (fun y ↦ Real.sqrt (ρ y)) x).smulRight (v x) :=
    (hsqrt.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  rw [directionalConvection_apply,
    show streamingVector ρ v = fun y ↦ Real.sqrt (ρ y) • v y from
      funext fun y ↦ streamingVector_apply ρ v y,
    hfderiv, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, fderiv_sqrt hρ hρpos.ne',
    smul_apply, smul_eq_mul, ← inner_gradient_left, real_inner_comm]
  change Real.sqrt (ρ x) • (fderiv ℝ v x (Real.sqrt (ρ x) • v x)) +
      ((1 / (2 * Real.sqrt (ρ x))) * ⟪streamingVector ρ v x, ∇ ρ x⟫_ℝ) • v x =
    ρ x • directionalConvection v v x
  rw [horth, mul_zero, zero_smul, add_zero, map_smul, smul_smul,
    Real.mul_self_sqrt hρpos.le, directionalConvection_apply]

/-- **3D stationary Bernoulli–Euler momentum equation (eq. (8)).**
For a stationary incompressible flow with $\rho(x) > 0$, $\langle \mathbf{w}(x), \nabla \rho(x)
\rangle = 0$, and stationary Euler balance $\rho(x)\,(\mathbf{v} \cdot \nabla)\mathbf{v}(x) =
-(\nabla p(x) + \rho(x)\,\nabla \phi(x))$, the Bernoulli pressure $\Pi$ satisfies
$\nabla \Pi(x) = \mathbf{w}(x) \times (\nabla \times \mathbf{w})(x) - \rho(x)\,\nabla \phi(x)$. -/
theorem stationary_incompressible_bernoulli_euler {ρ p φ : Vec3 → ℝ} {v : Vec3 → Vec3}
    {x : Vec3} (hρpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x)
    (hp : DifferentiableAt ℝ p x)
    (horth : ⟪streamingVector ρ v x, ∇ ρ x⟫_ℝ = 0)
    (heuler : ρ x • directionalConvection v v x = -(∇ p x + ρ x • ∇ φ x)) :
    ∇ (bernoulliPressure ρ p v) x =
      crossProduct3D (streamingVector ρ v x) (vecCurl (streamingVector ρ v) x) -
        ρ x • ∇ φ x := by
  let w : Vec3 → Vec3 := streamingVector ρ v
  have hw : DifferentiableAt ℝ w x := differentiableAt_streamingVector hρpos hρ hv
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖w y‖ ^ 2) x := by
    have heq : (fun y ↦ ‖w y‖ ^ 2) = fun y ↦ ∑ k : Fin 3, (w y k) ^ 2 := funext fun y ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hw).pow 2
  have hev : bernoulliPressure ρ p v =ᶠ[𝓝 x] fun y ↦ p y + (1 / 2 : ℝ) * ‖w y‖ ^ 2 := by
    have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < ρ y :=
      hρ.continuousAt.eventually (Ioi_mem_nhds hρpos)
    exact hpos_ev.mono fun y hy ↦ bernoulliPressure_eq_streaming p v hy.le
  have hgrad_ber : ∇ (bernoulliPressure ρ p v) x =
      ∇ p x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w y‖ ^ 2) x := by
    have hfderiv : fderiv ℝ (bernoulliPressure ρ p v) x =
        fderiv ℝ (fun y ↦ p y + (1 / 2 : ℝ) * ‖w y‖ ^ 2) x := hev.fderiv_eq
    have hgrad_eq : ∇ (bernoulliPressure ρ p v) x =
        ∇ (fun y ↦ p y + (1 / 2 : ℝ) * ‖w y‖ ^ 2) x := by
      simp only [gradient, hfderiv]
    rw [hgrad_eq]
    change ∇ (p + (1 / 2 : ℝ) • fun y ↦ ‖w y‖ ^ 2) x = _
    rw [TauCeti.gradient_add hp (hnorm_diff.const_smul (1 / 2 : ℝ)),
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  have hweber := weber_convection_identity hw
  have hconv := directionalConvection_streamingVector_eq hρpos hρ hv horth
  have hhalf : (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w y‖ ^ 2) x =
      -(∇ p x + ρ x • ∇ φ x) + crossProduct3D (w x) (vecCurl w x) := by
    calc (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w y‖ ^ 2) x
        = directionalConvection w w x + crossProduct3D (w x) (vecCurl w x) := by
          rw [hweber]; abel
      _ = -(∇ p x + ρ x • ∇ φ x) + crossProduct3D (w x) (vecCurl w x) := by
          rw [hconv, heuler]
  rw [hgrad_ber, hhalf]
  abel

/-! ### 4. Non-vacuity witness: cylindrical rigid-body rotating flow -/

/-- Cylindrical rigid-body rotation velocity field $\mathbf{v}(x) = (-x_1, x_0, 0)$ on
$\mathbb{R}^3$. -/
private def cylindricalRotVel (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![-x 1, x 0, 0]

/-- Non-constant radial density $\rho(x) = 1 + x_0^2 + x_1^2 > 0$ on $\mathbb{R}^3$. -/
private def cylindricalRadialDensity (x : Vec3) : ℝ :=
  1 + x 0 ^ 2 + x 1 ^ 2

/-- Radial gravitational potential $\phi(x) = \frac{1}{2}(x_0^2 + x_1^2)$ balancing
centrifugal acceleration. -/
private def cylindricalGravPotential (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)

private lemma differentiable_cylindricalRotVel : Differentiable ℝ cylindricalRotVel := by
  have heq : cylindricalRotVel = fun x : Vec3 ↦ (-x 1) • single 0 1 + x 0 • single 1 1 := by
    ext x i; fin_cases i <;> simp [cylindricalRotVel]
  rw [heq]
  exact (((proj 1 : Vec3 →L[ℝ] ℝ).differentiable.neg).smul (differentiable_const _)).add
    ((proj 0 : Vec3 →L[ℝ] ℝ).differentiable.smul (differentiable_const _))

private lemma differentiable_cylindricalRadialDensity :
    Differentiable ℝ cylindricalRadialDensity := by
  unfold cylindricalRadialDensity
  exact ((differentiable_const 1).add ((proj 0 : Vec3 →L[ℝ] ℝ).differentiable.pow 2)).add
    ((proj 1 : Vec3 →L[ℝ] ℝ).differentiable.pow 2)

private lemma differentiable_cylindricalGravPotential :
    Differentiable ℝ cylindricalGravPotential := by
  unfold cylindricalGravPotential
  exact (differentiable_const (1 / 2 : ℝ)).mul
    (((proj 0 : Vec3 →L[ℝ] ℝ).differentiable.pow 2).add
      ((proj 1 : Vec3 →L[ℝ] ℝ).differentiable.pow 2))

private lemma grad_cylindricalRadialDensity (x : Vec3) :
    ∇ cylindricalRadialDensity x = (2 * x 0) • single 0 1 + (2 * x 1) • single 1 1 := by
  have hd : HasFDerivAt cylindricalRadialDensity
      ((2 * x 0) • (proj 0 : Vec3 →L[ℝ] ℝ) + (2 * x 1) • (proj 1 : Vec3 →L[ℝ] ℝ)) x :=
    (((hasFDerivAt_const (1 : ℝ) x).add ((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2)).add
      ((proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2)).congr_fderiv (by ext v; simp)
  ext i
  rw [grad_apply_eq_fderiv_single_aux, hd.fderiv]
  fin_cases i <;> simp

private lemma grad_cylindricalGravPotential (x : Vec3) :
    ∇ cylindricalGravPotential x = x 0 • single 0 1 + x 1 • single 1 1 := by
  have hd : HasFDerivAt cylindricalGravPotential
      (x 0 • (proj 0 : Vec3 →L[ℝ] ℝ) + x 1 • (proj 1 : Vec3 →L[ℝ] ℝ)) x :=
    ((((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2).add
      ((proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp; ring)
  ext i
  rw [grad_apply_eq_fderiv_single_aux, hd.fderiv]
  fin_cases i <;> simp

private lemma pointwiseDiv_cylindricalRotVel (x : Vec3) :
    pointwiseDiv cylindricalRotVel x = 0 := by
  let b := basisFun (Fin 3) ℝ
  rw [pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, Fin.sum_univ_three]
  have hd : HasFDerivAt cylindricalRotVel
      ((-(proj 1 : Vec3 →L[ℝ] ℝ)).smulRight (single 0 1) +
        (proj 0 : Vec3 →L[ℝ] ℝ).smulRight (single 1 1)) x := by
    have heq : cylindricalRotVel = fun y : Vec3 ↦ (-y 1) • single 0 1 + y 0 • single 1 1 := by
      ext y i; fin_cases i <;> simp [cylindricalRotVel]
    rw [heq]
    exact ((proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.neg.smul_const (single 0 1)).add
      ((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.smul_const (single 1 1))
  have hb : ∀ i : Fin 3, b.toBasis i = single i 1 := fun i ↦ by simp [b]
  rw [hd.fderiv, hb 0, hb 1, hb 2]
  simp [b]

private lemma directionalConvection_cylindricalRotVel (x : Vec3) :
    directionalConvection cylindricalRotVel cylindricalRotVel x =
      (-x 0) • single 0 1 + (-x 1) • single 1 1 := by
  have hd : HasFDerivAt cylindricalRotVel
      ((-(proj 1 : Vec3 →L[ℝ] ℝ)).smulRight (single 0 1) +
        (proj 0 : Vec3 →L[ℝ] ℝ).smulRight (single 1 1)) x := by
    have heq : cylindricalRotVel = fun y : Vec3 ↦ (-y 1) • single 0 1 + y 0 • single 1 1 := by
      ext y i; fin_cases i <;> simp [cylindricalRotVel]
    rw [heq]
    exact ((proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.neg.smul_const (single 0 1)).add
      ((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.smul_const (single 1 1))
  rw [directionalConvection_apply, hd.fderiv]
  ext i; fin_cases i <;> simp [cylindricalRotVel]

/-- **Non-vacuity witness for Sections 2.1–2.2 (eqs. (1)–(8)).**
There exist smooth non-trivial stationary fields $(\rho, \mathbf{v}, p, \phi)$ and a point
$x \in \mathbb{R}^3$ (specifically the cylindrical rigid-body rotating flow
$\mathbf{v}(x) = (-x_1, x_0, 0)$ with non-constant radial density $\rho(x) = 1 + x_0^2 + x_1^2$,
gravitational potential $\phi(x) = \frac{1}{2}(x_0^2 + x_1^2)$, and constant pressure $p = 0$)
such that $\rho(x) > 0$, $\nabla \rho(x) \ne 0$, $\mathbf{w}(x) \ne 0$,
$\langle \mathbf{w}(x), \nabla \rho(x) \rangle = 0$, $\nabla \cdot \mathbf{w}(x) = 0$,
and the stationary Bernoulli–Euler equation
$\nabla \Pi(x) = \mathbf{w}(x) \times (\nabla \times \mathbf{w})(x) - \rho(x)\,\nabla \phi(x)$
holds jointly. -/
theorem exists_nontrivial_stationary_bernoulli_euler :
    ∃ (ρ p φ : Vec3 → ℝ) (v : Vec3 → Vec3) (x : Vec3),
      0 < ρ x ∧
      DifferentiableAt ℝ ρ x ∧
      DifferentiableAt ℝ v x ∧
      DifferentiableAt ℝ p x ∧
      DifferentiableAt ℝ φ x ∧
      ∇ ρ x ≠ 0 ∧
      streamingVector ρ v x ≠ 0 ∧
      pointwiseDiv v x = 0 ∧
      ⟪streamingVector ρ v x, ∇ ρ x⟫_ℝ = 0 ∧
      pointwiseDiv (streamingVector ρ v) x = 0 ∧
      ρ x • directionalConvection v v x = -(∇ p x + ρ x • ∇ φ x) ∧
      ∇ (bernoulliPressure ρ p v) x =
        crossProduct3D (streamingVector ρ v x) (vecCurl (streamingVector ρ v) x) -
          ρ x • ∇ φ x := by
  let x₀ : Vec3 := single 0 1
  refine ⟨cylindricalRadialDensity, fun _ ↦ 0, cylindricalGravPotential,
    cylindricalRotVel, x₀, ?_, differentiable_cylindricalRadialDensity x₀,
    differentiable_cylindricalRotVel x₀, differentiableAt_const 0,
    differentiable_cylindricalGravPotential x₀, ?_, ?_,
    pointwiseDiv_cylindricalRotVel x₀, ?_, ?_, ?_, ?_⟩
  · simp [cylindricalRadialDensity, x₀]
  · intro h0
    have hc := congr_arg (fun u : Vec3 ↦ u 0) h0
    rw [grad_cylindricalRadialDensity] at hc
    simp [x₀] at hc
  · intro h0
    have hc := congr_arg (fun u : Vec3 ↦ u 1) h0
    simp [streamingVector_apply, cylindricalRotVel, cylindricalRadialDensity, x₀] at hc
  · apply streamingVector_orthog_grad
    rw [grad_cylindricalRadialDensity, PiLp.inner_apply, Fin.sum_univ_three]
    simp [cylindricalRotVel, x₀]
  · apply pointwiseDiv_streamingVector_eq_zero (by simp [cylindricalRadialDensity, x₀])
      (differentiable_cylindricalRadialDensity x₀) (differentiable_cylindricalRotVel x₀)
      (pointwiseDiv_cylindricalRotVel x₀)
    rw [grad_cylindricalRadialDensity, PiLp.inner_apply, Fin.sum_univ_three]
    simp [cylindricalRotVel, x₀]
  · have hgp : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x₀ = 0 := by simp [gradient]
    rw [directionalConvection_cylindricalRotVel, grad_cylindricalGravPotential, hgp, zero_add]
    ext i; fin_cases i <;> simp [x₀]
  · apply stationary_incompressible_bernoulli_euler (by simp [cylindricalRadialDensity, x₀])
      (differentiable_cylindricalRadialDensity x₀) (differentiable_cylindricalRotVel x₀)
      (differentiableAt_const 0)
    · apply streamingVector_orthog_grad
      rw [grad_cylindricalRadialDensity, PiLp.inner_apply, Fin.sum_univ_three]
      simp [cylindricalRotVel, x₀]
    · have hgp : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x₀ = 0 := by simp [gradient]
      rw [directionalConvection_cylindricalRotVel, grad_cylindricalGravPotential, hgp, zero_add]
      ext i; fin_cases i <;> simp [x₀]

end Papers.arxiv_2401_08416
