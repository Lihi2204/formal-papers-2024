module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Hoekstra, Daan Crommelin, Wouter
   Edeling, "Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics",
   arXiv:2407.14132, https://arxiv.org/abs/2407.14132, DOI:
   https://doi.org/10.1016/j.compfluid.2024.106469. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forced Barotropic Vorticity Equation, Filtered LES Decomposition, and QoI ODEs

This module formalizes the continuous two-dimensional forced barotropic vorticity-streamfunction
system on a doubly periodic domain, its filtered large-eddy simulation (LES) decomposition with
exact subgrid-scale tendency, the single-mode cosine forcing and spin-up initial condition, an
explicit non-degenerate steady-state solution witness, and the continuous time-derivative ODE
derivation for scale-selective quantities of interest (QoIs) in a real inner product space.

## Main declarations

- `Papers.arxiv_2407_14132.barotropicVelU`, `Papers.arxiv_2407_14132.barotropicVelV`,
  `Papers.arxiv_2407_14132.div2D_barotropicVel_eq_zero_of_comm`,
  `Papers.arxiv_2407_14132.scalarCurl2D_barotropicVel_eq_laplacian2D`: barotropic velocity
  components $(u, v) = (-\partial_y \psi, \partial_x \psi)$, incompressibility, and the
  vorticity-streamfunction relation $\omega = \partial_x v - \partial_y u = \Delta \psi$.
- `Papers.arxiv_2407_14132.barotropicJacobian`,
  `Papers.arxiv_2407_14132.convectiveDeriv2D_barotropicVel_eq_barotropicJacobian`,
  `Papers.arxiv_2407_14132.barotropicJacobian_antisymm`,
  `Papers.arxiv_2407_14132.barotropicJacobian_self`: the barotropic Jacobian advection bracket
  $J(\psi, \omega) = \partial_x \psi\,\partial_y \omega - \partial_y \psi\,\partial_x \omega$
  and its algebraic and bilinearity properties.
- `Papers.arxiv_2407_14132.IsBarotropicVorticitySol`,
  `Papers.arxiv_2407_14132.IsDoublePeriodic`, `Papers.arxiv_2407_14132.barotropicForcing`,
  `Papers.arxiv_2407_14132.barotropicInitCond`,
  `Papers.arxiv_2407_14132.curriedLaplacian2D_barotropicForcing`,
  `Papers.arxiv_2407_14132.steadyForcingVorticity`,
  `Papers.arxiv_2407_14132.steadyForcingStream`,
  `Papers.arxiv_2407_14132.isBarotropicVorticitySol_steadyForcing`: classical solutions of the
  forced barotropic vorticity equation, $2\pi$-double periodicity of the forcing and initial
  condition, exact Laplacian eigenfunction identity $\Delta F = -50 F$, and a concrete
  non-degenerate steady-state solution.
- `Papers.arxiv_2407_14132.exactSubgridTendency`,
  `Papers.arxiv_2407_14132.IsFilteredLesDirectSol`,
  `Papers.arxiv_2407_14132.IsFilteredLesClosureSol`,
  `Papers.arxiv_2407_14132.isFilteredLesDirectSol_iff_closureSol`,
  `Papers.arxiv_2407_14132.isFilteredLesDirectSol_of_isBarotropicVorticitySol`: continuous
  filtered LES formulation and equivalence with the subgrid-scale closure form.
- `Papers.arxiv_2407_14132.hasDerivAt_filteredEnergy_prod`,
  `Papers.arxiv_2407_14132.hasDerivAt_filteredEnergy`,
  `Papers.arxiv_2407_14132.hasDerivAt_filteredEnstrophy`,
  `Papers.arxiv_2407_14132.hasDerivAt_qoi_les`,
  `Papers.arxiv_2407_14132.hasDerivAt_qoi_tauSurrogate`,
  `Papers.arxiv_2407_14132.scaleSelectiveQoI`,
  `Papers.arxiv_2407_14132.scaleSelectiveGrad`,
  `Papers.arxiv_2407_14132.hasDerivAt_scaleSelectiveQoI`,
  `Papers.arxiv_2407_14132.hasDerivAt_scaleSelectiveQoI_les`,
  `Papers.arxiv_2407_14132.hasDerivAt_scaleSelectiveQoI_tauSurrogate`: abstract inner-product
  QoI time-derivative ODE chain from the product rule through the resolved/subgrid LES splitting.

## Source correspondence

Formalizes the continuous PDE, problem setup, filtered LES decomposition, and QoI ODE derivation
in Hoekstra, Crommelin, and Edeling (arXiv:2407.14132):

- `\label{sec:gov}`, `\label{eq: J}`:
  `barotropicVelU`, `barotropicVelV`, `div2D_barotropicVel_eq_zero_of_comm`,
  `scalarCurl2D_barotropicVel_eq_laplacian2D`, `barotropicJacobian`,
  `convectiveDeriv2D_barotropicVel_eq_barotropicJacobian`, `IsBarotropicVorticitySol`.
- `\label{eq: les1}`, `\label{eq: les2}`:
  `exactSubgridTendency`, `IsFilteredLesDirectSol`, `IsFilteredLesClosureSol`,
  `isFilteredLesDirectSol_iff_closureSol`, `isFilteredLesDirectSol_of_isBarotropicVorticitySol`.
- `\label{eq:4qoi}`, `\label{eq: ODE q3}`:
  `hasDerivAt_filteredEnergy_prod`, `hasDerivAt_filteredEnergy`, `hasDerivAt_filteredEnstrophy`,
  `hasDerivAt_qoi_les`, `hasDerivAt_qoi_tauSurrogate`, `scaleSelectiveQoI`, `scaleSelectiveGrad`,
  `hasDerivAt_scaleSelectiveQoI`, `hasDerivAt_scaleSelectiveQoI_les`,
  `hasDerivAt_scaleSelectiveQoI_tauSurrogate`.
- `\label{app: problem setup}`, `\label{eq:IC}`:
  `IsDoublePeriodic`, `barotropicForcing`, `isDoublePeriodic_barotropicForcing`,
  `curriedLaplacian2D_barotropicForcing`, `barotropicInitCond`,
  `isDoublePeriodic_barotropicInitCond`, `steadyForcingVorticity`, `steadyForcingStream`,
  `isBarotropicVorticitySol_steadyForcing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14132

/-! ### Private Calculus Helpers -/

private lemma curriedPartialX_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hg : DifferentiableAt ℝ (fun x' ↦ g x' y) x) :
    curriedPartialX (fun x' y' ↦ f x' y' + g x' y') x y =
      curriedPartialX f x y + curriedPartialX g x y := by
  rw [curriedPartialX_apply, curriedPartialX_apply, curriedPartialX_apply]
  exact (hf.hasDerivAt.add hg.hasDerivAt).deriv

private lemma curriedPartialY_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hg : DifferentiableAt ℝ (fun y' ↦ g x y') y) :
    curriedPartialY (fun x' y' ↦ f x' y' + g x' y') x y =
      curriedPartialY f x y + curriedPartialY g x y := by
  rw [curriedPartialY_apply, curriedPartialY_apply, curriedPartialY_apply]
  exact (hf.hasDerivAt.add hg.hasDerivAt).deriv

/-! ### Barotropic Streamfunction Velocity and Jacobian Bracket -/

section StreamfunctionVorticity

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be a planar streamfunction and
$(x, y) \in \mathbb{R}^2$. The horizontal barotropic velocity component is
$u(x, y) = -\partial_y \psi(x, y)$. -/
noncomputable def barotropicVelU (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := -curriedPartialY ψ x y

/-- Function-level unfolding of `barotropicVelU`. -/
lemma barotropicVelU_def (ψ : ℝ → ℝ → ℝ) :
    barotropicVelU ψ = fun x y ↦ -curriedPartialY ψ x y := by rfl

/-- Evaluation of `barotropicVelU` at $(x, y)$. -/
@[grind =]
lemma barotropicVelU_apply (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelU ψ x y = -curriedPartialY ψ x y := by rfl

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be a planar streamfunction and
$(x, y) \in \mathbb{R}^2$. The vertical barotropic velocity component is
$v(x, y) = \partial_x \psi(x, y)$. -/
noncomputable def barotropicVelV (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := curriedPartialX ψ x y

/-- Function-level unfolding of `barotropicVelV`. -/
lemma barotropicVelV_def (ψ : ℝ → ℝ → ℝ) :
    barotropicVelV ψ = curriedPartialX ψ := by rfl

/-- Evaluation of `barotropicVelV` at $(x, y)$. -/
@[grind =]
lemma barotropicVelV_apply (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelV ψ x y = curriedPartialX ψ x y := by rfl

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
barotropic horizontal velocity $-\partial_y \psi(x, y)$ is the negative of the Darcy-convention
velocity `streamVelU ψ x y`. -/
theorem barotropicVelU_eq_neg_streamVelU (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelU ψ x y = -streamVelU ψ x y := by
  rw [barotropicVelU_apply, streamVelU_apply]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
barotropic vertical velocity $\partial_x \psi(x, y)$ is the negative of the Darcy-convention
velocity `streamVelV ψ x y`. -/
theorem barotropicVelV_eq_neg_streamVelV (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelV ψ x y = -streamVelV ψ x y := by
  rw [barotropicVelV_apply, streamVelV_apply, neg_neg]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $d, x, y \in \mathbb{R}$. If
$y' \mapsto \psi(x, y')$ has derivative $d$ at $y$, then $u(x, y) = -d$. -/
theorem barotropicVelU_eq_of_hasDerivAt {ψ : ℝ → ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt (fun y' ↦ ψ x y') d y) : barotropicVelU ψ x y = -d := by
  rw [barotropicVelU_apply, curriedPartialY_eq_of_hasDerivAt h]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $d, x, y \in \mathbb{R}$. If
$x' \mapsto \psi(x', y)$ has derivative $d$ at $x$, then $v(x, y) = d$. -/
theorem barotropicVelV_eq_of_hasDerivAt {ψ : ℝ → ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt (fun x' ↦ ψ x' y) d x) : barotropicVelV ψ x y = d := by
  rw [barotropicVelV_apply, curriedPartialX_eq_of_hasDerivAt h]

@[simp]
theorem barotropicVelU_const (c x y : ℝ) : barotropicVelU (fun _ _ ↦ c) x y = 0 := by
  simp [barotropicVelU_apply]

@[simp]
theorem barotropicVelV_const (c x y : ℝ) : barotropicVelV (fun _ _ ↦ c) x y = 0 := by
  simp [barotropicVelV_apply]

@[simp]
theorem barotropicVelU_neg (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelU (fun x' y' ↦ -ψ x' y') x y = -barotropicVelU ψ x y := by
  simp [barotropicVelU_apply]

@[simp]
theorem barotropicVelV_neg (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelV (fun x' y' ↦ -ψ x' y') x y = -barotropicVelV ψ x y := by
  simp [barotropicVelV_apply]

@[simp]
theorem barotropicVelU_const_mul (c : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelU (fun x' y' ↦ c * ψ x' y') x y = c * barotropicVelU ψ x y := by
  simp [barotropicVelU_apply, mul_neg]

@[simp]
theorem barotropicVelV_const_mul (c : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicVelV (fun x' y' ↦ c * ψ x' y') x y = c * barotropicVelV ψ x y := by
  simp [barotropicVelV_apply]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$ satisfy
mixed-partial symmetry $\partial_{xy} \psi(x, y) = \partial_{yx} \psi(x, y)$. Then the barotropic
velocity field $(-\partial_y \psi, \partial_x \psi)$ is divergence-free at $(x, y)$. -/
theorem div2D_barotropicVel_eq_zero_of_comm (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    curriedDiv2D (barotropicVelU ψ) (barotropicVelV ψ) x y = 0 := by
  rw [curriedDiv2D_apply, barotropicVelU_def, barotropicVelV_def, curriedPartialX_neg,
    curriedPartialX_curriedPartialY, curriedPartialY_curriedPartialX, hcomm, neg_add_cancel]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar scalar curl $\partial_x v - \partial_y u$ of the barotropic velocity field
$(u, v) = (-\partial_y \psi, \partial_x \psi)$ equals the Laplacian $\Delta \psi(x, y)$. -/
@[simp, grind =]
theorem scalarCurl2D_barotropicVel_eq_laplacian2D (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedScalarCurl2D (barotropicVelU ψ) (barotropicVelV ψ) x y =
      curriedLaplacian2D ψ x y := by
  rw [curriedScalarCurl2D_apply, curriedLaplacian2D_apply, barotropicVelU_def, barotropicVelV_def,
    curriedPartialX_curriedPartialX, curriedPartialY_neg, curriedPartialY_curriedPartialY,
    sub_neg_eq_add]

/-- Let $\psi, \omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$.
The barotropic Jacobian advection bracket is
$J(\psi, \omega)(x, y) = \partial_x \psi(x, y)\,\partial_y \omega(x, y) -
\partial_y \psi(x, y)\,\partial_x \omega(x, y)$. -/
noncomputable def barotropicJacobian (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedPartialX ψ x y * curriedPartialY ω x y - curriedPartialY ψ x y * curriedPartialX ω x y

/-- Function-level unfolding of `barotropicJacobian`. -/
lemma barotropicJacobian_def (ψ ω : ℝ → ℝ → ℝ) :
    barotropicJacobian ψ ω = fun x y ↦
      curriedPartialX ψ x y * curriedPartialY ω x y -
        curriedPartialY ψ x y * curriedPartialX ω x y := by rfl

/-- Evaluation of `barotropicJacobian` at $(x, y)$. -/
@[grind =]
lemma barotropicJacobian_apply (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian ψ ω x y =
      curriedPartialX ψ x y * curriedPartialY ω x y -
        curriedPartialY ψ x y * curriedPartialX ω x y := by rfl

/-- Let $\psi, \omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$.
The barotropic Jacobian bracket $J(\psi, \omega)$ is the negative of `streamJacobian ψ ω`. -/
theorem barotropicJacobian_eq_neg_streamJacobian (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian ψ ω x y = -streamJacobian ψ ω x y := by
  rw [barotropicJacobian_apply, streamJacobian_apply]
  ring

/-- Let $\psi, \omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$.
The convective derivative $u\,\partial_x \omega + v\,\partial_y \omega$ along the barotropic
velocity $(u, v) = (-\partial_y \psi, \partial_x \psi)$ equals the Jacobian advection bracket
$J(\psi, \omega)(x, y)$. -/
@[simp, grind =]
theorem convectiveDeriv2D_barotropicVel_eq_barotropicJacobian (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedConvectiveDeriv2D (barotropicVelU ψ) (barotropicVelV ψ) ω x y =
      barotropicJacobian ψ ω x y := by
  simp only [curriedConvectiveDeriv2D_apply, barotropicVelU_apply, barotropicVelV_apply,
    barotropicJacobian_apply]
  ring

/-- Let $\psi, \omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$.
The barotropic Jacobian bracket is antisymmetric:
$J(\psi, \omega)(x, y) = -J(\omega, \psi)(x, y)$. -/
theorem barotropicJacobian_antisymm (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian ψ ω x y = -barotropicJacobian ω ψ x y := by
  rw [barotropicJacobian_apply, barotropicJacobian_apply]
  ring

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
self-advection Jacobian bracket $J(\psi, \psi)(x, y)$ vanishes. -/
@[simp, grind =]
theorem barotropicJacobian_self (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian ψ ψ x y = 0 := by
  rw [barotropicJacobian_apply]
  ring

@[simp]
theorem barotropicJacobian_const_left (c : ℝ) (ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian (fun _ _ ↦ c) ω x y = 0 := by
  simp [barotropicJacobian_apply]

@[simp]
theorem barotropicJacobian_const_right (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) :
    barotropicJacobian ψ (fun _ _ ↦ c) x y = 0 := by
  simp [barotropicJacobian_apply]

@[simp]
theorem barotropicJacobian_neg_left (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian (fun x' y' ↦ -ψ x' y') ω x y = -barotropicJacobian ψ ω x y := by
  simp only [barotropicJacobian_apply, curriedPartialX_neg, curriedPartialY_neg]
  ring

@[simp]
theorem barotropicJacobian_neg_right (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian ψ (fun x' y' ↦ -ω x' y') x y = -barotropicJacobian ψ ω x y := by
  simp only [barotropicJacobian_apply, curriedPartialX_neg, curriedPartialY_neg]
  ring

@[simp]
theorem barotropicJacobian_const_mul_left (c : ℝ) (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian (fun x' y' ↦ c * ψ x' y') ω x y = c * barotropicJacobian ψ ω x y := by
  simp only [barotropicJacobian_apply, curriedPartialX_const_mul, curriedPartialY_const_mul]
  ring

@[simp]
theorem barotropicJacobian_const_mul_right (c : ℝ) (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian ψ (fun x' y' ↦ c * ω x' y') x y = c * barotropicJacobian ψ ω x y := by
  simp only [barotropicJacobian_apply, curriedPartialX_const_mul, curriedPartialY_const_mul]
  ring

/-- Let $\psi_1, \psi_2, \omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and
$(x, y) \in \mathbb{R}^2$. If $\psi_1$ and $\psi_2$ have first-order partial derivatives at
$(x, y)$, then $J(\psi_1 + \psi_2, \omega)(x, y) = J(\psi_1, \omega)(x, y) +
J(\psi_2, \omega)(x, y)$. -/
theorem barotropicJacobian_add_left {ψ₁ ψ₂ : ℝ → ℝ → ℝ} (ω : ℝ → ℝ → ℝ) {x y : ℝ}
    (hx₁ : DifferentiableAt ℝ (fun x' ↦ ψ₁ x' y) x)
    (hx₂ : DifferentiableAt ℝ (fun x' ↦ ψ₂ x' y) x)
    (hy₁ : DifferentiableAt ℝ (fun y' ↦ ψ₁ x y') y)
    (hy₂ : DifferentiableAt ℝ (fun y' ↦ ψ₂ x y') y) :
    barotropicJacobian (fun x' y' ↦ ψ₁ x' y' + ψ₂ x' y') ω x y =
      barotropicJacobian ψ₁ ω x y + barotropicJacobian ψ₂ ω x y := by
  rw [barotropicJacobian_apply, barotropicJacobian_apply, barotropicJacobian_apply,
    curriedPartialX_add hx₁ hx₂, curriedPartialY_add hy₁ hy₂]
  ring

/-- Let $\psi, \omega_1, \omega_2 : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and
$(x, y) \in \mathbb{R}^2$. If $\omega_1$ and $\omega_2$ have first-order partial derivatives at
$(x, y)$, then $J(\psi, \omega_1 + \omega_2)(x, y) = J(\psi, \omega_1)(x, y) +
J(\psi, \omega_2)(x, y)$. -/
theorem barotropicJacobian_add_right (ψ : ℝ → ℝ → ℝ) {ω₁ ω₂ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hx₁ : DifferentiableAt ℝ (fun x' ↦ ω₁ x' y) x)
    (hx₂ : DifferentiableAt ℝ (fun x' ↦ ω₂ x' y) x)
    (hy₁ : DifferentiableAt ℝ (fun y' ↦ ω₁ x y') y)
    (hy₂ : DifferentiableAt ℝ (fun y' ↦ ω₂ x y') y) :
    barotropicJacobian ψ (fun x' y' ↦ ω₁ x' y' + ω₂ x' y') x y =
      barotropicJacobian ψ ω₁ x y + barotropicJacobian ψ ω₂ x y := by
  rw [barotropicJacobian_apply, barotropicJacobian_apply, barotropicJacobian_apply,
    curriedPartialX_add hx₁ hx₂, curriedPartialY_add hy₁ hy₂]
  ring

/-- Let $c \in \mathbb{R}$, $\omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Whenever $\psi$ is a constant scalar multiple of $\omega$, the
advection bracket $J(c \omega, \omega)(x, y)$ vanishes. -/
theorem barotropicJacobian_const_mul_self (c : ℝ) (ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    barotropicJacobian (fun x' y' ↦ c * ω x' y') ω x y = 0 := by
  rw [barotropicJacobian_const_mul_left, barotropicJacobian_self, mul_zero]

end StreamfunctionVorticity

/-! ### Governing Equations, Forcing, Initial Condition, and Exact Steady State -/

section GoverningEquations

/-- Let $\nu, \mu \in \mathbb{R}$, $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$\omega, \psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. The pair
$(\omega, \psi)$ is a classical solution of the forced barotropic vorticity-streamfunction
system if at every $(t, x, y) \in \mathbb{R}^3$,
$\partial_t \omega + J(\psi, \omega) = \nu \Delta \omega + \mu (F - \omega)$ and
$\Delta \psi = \omega$. -/
def IsBarotropicVorticitySol (ν μ : ℝ) (F : ℝ → ℝ → ℝ)
    (ω ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y, deriv (fun t' ↦ ω t' x y) t + barotropicJacobian (ψ t) (ω t) x y =
    ν * curriedLaplacian2D (ω t) x y + μ * (F x y - ω t x y)) ∧
  (∀ t x y, curriedLaplacian2D (ψ t) x y = ω t x y)

@[simp, grind =]
lemma isBarotropicVorticitySol_iff (ν μ : ℝ) (F : ℝ → ℝ → ℝ)
    (ω ψ : ℝ → ℝ → ℝ → ℝ) :
    IsBarotropicVorticitySol ν μ F ω ψ ↔
      (∀ t x y, deriv (fun t' ↦ ω t' x y) t + barotropicJacobian (ψ t) (ω t) x y =
        ν * curriedLaplacian2D (ω t) x y + μ * (F x y - ω t x y)) ∧
      (∀ t x y, curriedLaplacian2D (ψ t) x y = ω t x y) := by rfl

/-- Let $L \in \mathbb{R}$ and $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. The field $f$ is
doubly $L$-periodic if $f(x + L, y) = f(x, y)$ and $f(x, y + L) = f(x, y)$ for all
$(x, y) \in \mathbb{R}^2$. -/
def IsDoublePeriodic (L : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, f (x + L) y = f x y ∧ f x (y + L) = f x y

@[simp, grind =]
lemma isDoublePeriodic_iff (L : ℝ) (f : ℝ → ℝ → ℝ) :
    IsDoublePeriodic L f ↔ ∀ x y, f (x + L) y = f x y ∧ f x (y + L) = f x y := by rfl

/-- Let $L, c \in \mathbb{R}$ and $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. Constant scalar
multiplication preserves double $L$-periodicity. -/
theorem isDoublePeriodic_const_mul {L : ℝ} {f : ℝ → ℝ → ℝ} (c : ℝ)
    (hf : IsDoublePeriodic L f) : IsDoublePeriodic L (fun x y ↦ c * f x y) := by
  intro x y
  obtain ⟨hx, hy⟩ := hf x y
  exact ⟨by dsimp only; rw [hx], by dsimp only; rw [hy]⟩

/-- The single-mode barotropic forcing field
$F(x, y) = 2^{3/2} \cos(5x)\cos(5y)$. -/
noncomputable def barotropicForcing (x y : ℝ) : ℝ :=
  (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x) * Real.cos (5 * y)

/-- Function-level unfolding of `barotropicForcing`. -/
lemma barotropicForcing_def :
    barotropicForcing = fun x y ↦ (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x) * Real.cos (5 * y) :=
  by rfl

/-- Evaluation of `barotropicForcing` at $(x, y)$. -/
@[grind =]
lemma barotropicForcing_apply (x y : ℝ) :
    barotropicForcing x y = (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x) * Real.cos (5 * y) := by
  rfl

private lemma cos_nat_mul_add_two_pi (k : ℕ) (x : ℝ) :
    Real.cos ((k : ℝ) * (x + 2 * Real.pi)) = Real.cos ((k : ℝ) * x) := by
  have h : (k : ℝ) * (x + 2 * Real.pi) = (k : ℝ) * x + (k : ℕ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi]

private lemma sin_nat_mul_add_two_pi (k : ℕ) (x : ℝ) :
    Real.sin ((k : ℝ) * (x + 2 * Real.pi)) = Real.sin ((k : ℝ) * x) := by
  have h : (k : ℝ) * (x + 2 * Real.pi) = (k : ℝ) * x + (k : ℕ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_nat_mul_two_pi]

/-- The barotropic forcing $F(x, y) = 2^{3/2} \cos(5x)\cos(5y)$ is doubly $2\pi$-periodic. -/
theorem isDoublePeriodic_barotropicForcing :
    IsDoublePeriodic (2 * Real.pi) barotropicForcing := by
  intro x y
  constructor
  · simp only [barotropicForcing_apply]
    have h := cos_nat_mul_add_two_pi 5 x
    norm_num at h
    rw [h]
  · simp only [barotropicForcing_apply]
    have h := cos_nat_mul_add_two_pi 5 y
    norm_num at h
    rw [h]

/-- Let $(x, y) \in \mathbb{R}^2$. The horizontal first partial derivative of the forcing
$F(x, y) = 2^{3/2} \cos(5x)\cos(5y)$ is $-5 \cdot 2^{3/2} \sin(5x)\cos(5y)$. -/
theorem curriedPartialX_barotropicForcing (x y : ℝ) :
    curriedPartialX barotropicForcing x y =
      -5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sin (5 * x) * Real.cos (5 * y) := by
  rw [barotropicForcing_def]
  apply curriedPartialX_eq_of_hasDerivAt
  have h1 : HasDerivAt (fun x' : ℝ ↦ Real.cos (5 * x')) (-Real.sin (5 * x) * 5) x := by
    have hlin : HasDerivAt (fun x' : ℝ ↦ 5 * x') 5 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (5 : ℝ)
    exact (Real.hasDerivAt_cos (5 * x)).comp x hlin
  have h2 := (h1.const_mul ((2 : ℝ) ^ ((3 : ℝ) / 2))).mul_const (Real.cos (5 * y))
  convert h2 using 1
  ring

/-- Let $(x, y) \in \mathbb{R}^2$. The vertical first partial derivative of the forcing
$F(x, y) = 2^{3/2} \cos(5x)\cos(5y)$ is $-5 \cdot 2^{3/2} \cos(5x)\sin(5y)$. -/
theorem curriedPartialY_barotropicForcing (x y : ℝ) :
    curriedPartialY barotropicForcing x y =
      -5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x) * Real.sin (5 * y) := by
  rw [barotropicForcing_def]
  apply curriedPartialY_eq_of_hasDerivAt
  have h1 : HasDerivAt (fun y' : ℝ ↦ Real.cos (5 * y')) (-Real.sin (5 * y) * 5) y := by
    have hlin : HasDerivAt (fun y' : ℝ ↦ 5 * y') 5 y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (5 : ℝ)
    exact (Real.hasDerivAt_cos (5 * y)).comp y hlin
  have h2 := h1.const_mul ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x))
  convert h2 using 1
  ring

/-- Let $(x, y) \in \mathbb{R}^2$. The second horizontal partial derivative of the forcing
satisfies $\partial_{xx} F(x, y) = -25\,F(x, y)$. -/
theorem curriedPartialXX_barotropicForcing (x y : ℝ) :
    curriedPartialXX barotropicForcing x y = -25 * barotropicForcing x y := by
  rw [← curriedPartialX_curriedPartialX]
  have hx : curriedPartialX barotropicForcing =
      fun x' y' ↦ -5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sin (5 * x') * Real.cos (5 * y') := by
    ext x' y'; exact curriedPartialX_barotropicForcing x' y'
  rw [hx]
  apply curriedPartialX_eq_of_hasDerivAt
  have h1 : HasDerivAt (fun x' : ℝ ↦ Real.sin (5 * x')) (Real.cos (5 * x) * 5) x := by
    have hlin : HasDerivAt (fun x' : ℝ ↦ 5 * x') 5 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (5 : ℝ)
    exact (Real.hasDerivAt_sin (5 * x)).comp x hlin
  have h2 := (h1.const_mul (-5 * (2 : ℝ) ^ ((3 : ℝ) / 2))).mul_const (Real.cos (5 * y))
  convert h2 using 1
  rw [barotropicForcing_apply]
  ring

/-- Let $(x, y) \in \mathbb{R}^2$. The second vertical partial derivative of the forcing
satisfies $\partial_{yy} F(x, y) = -25\,F(x, y)$. -/
theorem curriedPartialYY_barotropicForcing (x y : ℝ) :
    curriedPartialYY barotropicForcing x y = -25 * barotropicForcing x y := by
  rw [← curriedPartialY_curriedPartialY]
  have hy : curriedPartialY barotropicForcing =
      fun x' y' ↦ -5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x') * Real.sin (5 * y') := by
    ext x' y'; exact curriedPartialY_barotropicForcing x' y'
  rw [hy]
  apply curriedPartialY_eq_of_hasDerivAt
  have h1 : HasDerivAt (fun y' : ℝ ↦ Real.sin (5 * y')) (Real.cos (5 * y) * 5) y := by
    have hlin : HasDerivAt (fun y' : ℝ ↦ 5 * y') 5 y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (5 : ℝ)
    exact (Real.hasDerivAt_sin (5 * y)).comp y hlin
  have h2 := h1.const_mul (-5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x))
  convert h2 using 1
  rw [barotropicForcing_apply]
  ring

/-- Let $(x, y) \in \mathbb{R}^2$. The forcing $F(x, y) = 2^{3/2} \cos(5x)\cos(5y)$ is an exact
eigenfunction of the planar Laplacian with eigenvalue $-50$: $\Delta F(x, y) = -50\,F(x, y)$. -/
theorem curriedLaplacian2D_barotropicForcing (x y : ℝ) :
    curriedLaplacian2D barotropicForcing x y = -50 * barotropicForcing x y := by
  rw [curriedLaplacian2D_apply, curriedPartialXX_barotropicForcing,
    curriedPartialYY_barotropicForcing]
  ring

/-- The spin-up initial vorticity field
$\omega_0(x, y) = \sin(4x)\sin(4y) + 0.4 \cos(3x)\cos(3y) + 0.3 \cos(5x)\cos(5y) +
0.02 \sin(x) + 0.02 \cos(y)$. -/
noncomputable def barotropicInitCond (x y : ℝ) : ℝ :=
  Real.sin (4 * x) * Real.sin (4 * y) +
    0.4 * Real.cos (3 * x) * Real.cos (3 * y) +
    0.3 * Real.cos (5 * x) * Real.cos (5 * y) +
    0.02 * Real.sin x + 0.02 * Real.cos y

/-- Function-level unfolding of `barotropicInitCond`. -/
lemma barotropicInitCond_def :
    barotropicInitCond = fun x y ↦
      Real.sin (4 * x) * Real.sin (4 * y) +
        0.4 * Real.cos (3 * x) * Real.cos (3 * y) +
        0.3 * Real.cos (5 * x) * Real.cos (5 * y) +
        0.02 * Real.sin x + 0.02 * Real.cos y := by rfl

/-- Evaluation of `barotropicInitCond` at $(x, y)$. -/
@[grind =]
lemma barotropicInitCond_apply (x y : ℝ) :
    barotropicInitCond x y =
      Real.sin (4 * x) * Real.sin (4 * y) +
        0.4 * Real.cos (3 * x) * Real.cos (3 * y) +
        0.3 * Real.cos (5 * x) * Real.cos (5 * y) +
        0.02 * Real.sin x + 0.02 * Real.cos y := by rfl

/-- The spin-up initial vorticity field $\omega_0$ is doubly $2\pi$-periodic. -/
theorem isDoublePeriodic_barotropicInitCond :
    IsDoublePeriodic (2 * Real.pi) barotropicInitCond := by
  intro x y
  have hs4x := sin_nat_mul_add_two_pi 4 x; norm_num at hs4x
  have hs4y := sin_nat_mul_add_two_pi 4 y; norm_num at hs4y
  have hc3x := cos_nat_mul_add_two_pi 3 x; norm_num at hc3x
  have hc3y := cos_nat_mul_add_two_pi 3 y; norm_num at hc3y
  have hc5x := cos_nat_mul_add_two_pi 5 x; norm_num at hc5x
  have hc5y := cos_nat_mul_add_two_pi 5 y; norm_num at hc5y
  constructor
  · simp only [barotropicInitCond_apply, hs4x, hc3x, hc5x, Real.sin_add_two_pi]
  · simp only [barotropicInitCond_apply, hs4y, hc3y, hc5y, Real.cos_add_two_pi]

/-- Let $\nu, \mu \in \mathbb{R}$. The steady-state vorticity field driven by the single-mode
forcing $F$ is $\omega(t, x, y) = \frac{\mu}{50\nu + \mu} F(x, y)$. -/
noncomputable def steadyForcingVorticity (ν μ : ℝ) (_t x y : ℝ) : ℝ :=
  (μ / (50 * ν + μ)) * barotropicForcing x y

/-- Function-level unfolding of `steadyForcingVorticity`. -/
lemma steadyForcingVorticity_def (ν μ : ℝ) :
    steadyForcingVorticity ν μ = fun _ x y ↦ (μ / (50 * ν + μ)) * barotropicForcing x y := by rfl

/-- Evaluation of `steadyForcingVorticity` at $(t, x, y)$. -/
@[grind =]
lemma steadyForcingVorticity_apply (ν μ t x y : ℝ) :
    steadyForcingVorticity ν μ t x y = (μ / (50 * ν + μ)) * barotropicForcing x y := by rfl

/-- Let $\nu, \mu \in \mathbb{R}$. The steady-state streamfunction paired with
`steadyForcingVorticity ν μ` is $\psi(t, x, y) = -\frac{1}{50}\,\omega(t, x, y)$. -/
noncomputable def steadyForcingStream (ν μ : ℝ) (t x y : ℝ) : ℝ :=
  -(1 / 50 : ℝ) * steadyForcingVorticity ν μ t x y

/-- Function-level unfolding of `steadyForcingStream`. -/
lemma steadyForcingStream_def (ν μ : ℝ) :
    steadyForcingStream ν μ = fun t x y ↦ -(1 / 50 : ℝ) * steadyForcingVorticity ν μ t x y := by
  rfl

/-- Evaluation of `steadyForcingStream` at $(t, x, y)$. -/
@[grind =]
lemma steadyForcingStream_apply (ν μ t x y : ℝ) :
    steadyForcingStream ν μ t x y = -(1 / 50 : ℝ) * steadyForcingVorticity ν μ t x y := by rfl

/-- For every $\nu, \mu, t \in \mathbb{R}$, the steady-state vorticity field
`steadyForcingVorticity ν μ t` is doubly $2\pi$-periodic. -/
theorem isDoublePeriodic_steadyForcingVorticity (ν μ t : ℝ) :
    IsDoublePeriodic (2 * Real.pi) (steadyForcingVorticity ν μ t) :=
  isDoublePeriodic_const_mul (μ / (50 * ν + μ)) isDoublePeriodic_barotropicForcing

/-- For every $\nu, \mu, t \in \mathbb{R}$, the steady-state streamfunction
`steadyForcingStream ν μ t` is doubly $2\pi$-periodic. -/
theorem isDoublePeriodic_steadyForcingStream (ν μ t : ℝ) :
    IsDoublePeriodic (2 * Real.pi) (steadyForcingStream ν μ t) :=
  isDoublePeriodic_const_mul (-(1 / 50 : ℝ)) (isDoublePeriodic_steadyForcingVorticity ν μ t)

/-- Let $\nu, \mu \in \mathbb{R}$ satisfy $50\nu + \mu \neq 0$. Then the steady-state pair
$(\omega, \psi)$ given by `steadyForcingVorticity ν μ` and `steadyForcingStream ν μ` is an exact
classical solution of the forced barotropic vorticity-streamfunction system with forcing $F$. -/
theorem isBarotropicVorticitySol_steadyForcing {ν μ : ℝ} (hden : 50 * ν + μ ≠ 0) :
    IsBarotropicVorticitySol ν μ barotropicForcing
      (steadyForcingVorticity ν μ) (steadyForcingStream ν μ) := by
  rw [isBarotropicVorticitySol_iff]
  constructor
  · intro t x y
    have hdt : deriv (fun t' ↦ steadyForcingVorticity ν μ t' x y) t = 0 := by
      simp only [steadyForcingVorticity_apply, deriv_const]
    have hJ : barotropicJacobian (steadyForcingStream ν μ t) (steadyForcingVorticity ν μ t) x y =
        0 := by
      have hψ : steadyForcingStream ν μ t =
          fun x' y' ↦ -(1 / 50 : ℝ) * steadyForcingVorticity ν μ t x' y' := by
        ext x' y'; exact steadyForcingStream_apply ν μ t x' y'
      rw [hψ, barotropicJacobian_const_mul_self]
    have hlap : curriedLaplacian2D (steadyForcingVorticity ν μ t) x y =
        -50 * steadyForcingVorticity ν μ t x y := by
      have hω : steadyForcingVorticity ν μ t =
          fun x' y' ↦ (μ / (50 * ν + μ)) * barotropicForcing x' y' := by
        ext x' y'; exact steadyForcingVorticity_apply ν μ t x' y'
      rw [hω, curriedLaplacian2D_const_mul, curriedLaplacian2D_barotropicForcing]
      ring
    rw [hdt, hJ, hlap, steadyForcingVorticity_apply]
    have h1 : ν * (-50 * (μ / (50 * ν + μ) * barotropicForcing x y)) +
        μ * (barotropicForcing x y - μ / (50 * ν + μ) * barotropicForcing x y) =
        μ * (1 - (50 * ν + μ) / (50 * ν + μ)) * barotropicForcing x y := by ring
    rw [h1, div_self hden]
    ring
  · intro t x y
    have hψ : steadyForcingStream ν μ t =
        fun x' y' ↦ (-(1 / 50 : ℝ) * (μ / (50 * ν + μ))) * barotropicForcing x' y' := by
      ext x' y'
      rw [steadyForcingStream_apply, steadyForcingVorticity_apply]
      ring
    rw [hψ, curriedLaplacian2D_const_mul, curriedLaplacian2D_barotropicForcing,
      steadyForcingVorticity_apply]
    ring

/-- Let $\nu, \mu \in \mathbb{R}$ satisfy $\mu \neq 0$ and $50\nu + \mu \neq 0$. Then the
steady-state vorticity solution is non-degenerate at $(0, 0, 0)$. -/
theorem steadyForcingVorticity_ne_zero {ν μ : ℝ} (hμ : μ ≠ 0) (hden : 50 * ν + μ ≠ 0) :
    steadyForcingVorticity ν μ 0 0 0 ≠ 0 := by
  rw [steadyForcingVorticity_apply, barotropicForcing_apply]
  have hpow : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact mul_ne_zero (div_ne_zero hμ hden) hpow

end GoverningEquations

/-! ### Continuous Filtered LES Decomposition -/

section FilteredLes

/-- Let `filter` be a spatial filter on planar fields,
$\psi, \omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and $(x, y) \in \mathbb{R}^2$.
The exact subgrid-scale tendency is
$\bar{r}(x, y) = \overline{J(\psi, \omega)}(x, y) - J(\bar{\psi}, \bar{\omega})(x, y)$. -/
noncomputable def exactSubgridTendency (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  filter (barotropicJacobian ψ ω) x y - barotropicJacobian (filter ψ) (filter ω) x y

/-- Function-level unfolding of `exactSubgridTendency`. -/
lemma exactSubgridTendency_def (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ψ ω : ℝ → ℝ → ℝ) :
    exactSubgridTendency filter ψ ω =
      fun x y ↦ filter (barotropicJacobian ψ ω) x y -
        barotropicJacobian (filter ψ) (filter ω) x y := by rfl

/-- Evaluation of `exactSubgridTendency` at $(x, y)$. -/
@[grind =]
lemma exactSubgridTendency_apply (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    exactSubgridTendency filter ψ ω x y =
      filter (barotropicJacobian ψ ω) x y -
        barotropicJacobian (filter ψ) (filter ω) x y := by rfl

/-- For the identity filter, the exact subgrid-scale tendency vanishes identically. -/
@[simp]
theorem exactSubgridTendency_id (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) :
    exactSubgridTendency id ψ ω x y = 0 := by
  simp [exactSubgridTendency_apply]

/-- Let `filter` be a spatial filter, $\nu, \mu \in \mathbb{R}$,
$F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$\omega, \psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. The pair
$(\omega, \psi)$ satisfies the directly filtered LES equations if at every $(t, x, y)$,
$\partial_t \bar{\omega} + \overline{J(\psi, \omega)} = \nu \Delta \bar{\omega} +
\mu(F - \bar{\omega})$ and $\Delta \bar{\psi} = \bar{\omega}$. -/
def IsFilteredLesDirectSol (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ν μ : ℝ)
    (F : ℝ → ℝ → ℝ) (ω ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y, deriv (fun t' ↦ filter (ω t') x y) t +
      filter (barotropicJacobian (ψ t) (ω t)) x y =
    ν * curriedLaplacian2D (filter (ω t)) x y + μ * (F x y - filter (ω t) x y)) ∧
  (∀ t x y, curriedLaplacian2D (filter (ψ t)) x y = filter (ω t) x y)

@[simp, grind =]
lemma isFilteredLesDirectSol_iff (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ν μ : ℝ)
    (F : ℝ → ℝ → ℝ) (ω ψ : ℝ → ℝ → ℝ → ℝ) :
    IsFilteredLesDirectSol filter ν μ F ω ψ ↔
      (∀ t x y, deriv (fun t' ↦ filter (ω t') x y) t +
          filter (barotropicJacobian (ψ t) (ω t)) x y =
        ν * curriedLaplacian2D (filter (ω t)) x y + μ * (F x y - filter (ω t) x y)) ∧
      (∀ t x y, curriedLaplacian2D (filter (ψ t)) x y = filter (ω t) x y) := by rfl

/-- Let `filter` be a spatial filter, $\nu, \mu \in \mathbb{R}$,
$F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
$\omega, \psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$r : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. The pair $(\omega, \psi)$ satisfies
the closure-form LES equations with subgrid tendency $r$ if at every $(t, x, y)$,
$\partial_t \bar{\omega} + J(\bar{\psi}, \bar{\omega}) = \nu \Delta \bar{\omega} +
\mu(F - \bar{\omega}) - r$ and $\Delta \bar{\psi} = \bar{\omega}$. -/
def IsFilteredLesClosureSol (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ν μ : ℝ)
    (F : ℝ → ℝ → ℝ) (ω ψ r : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x y, deriv (fun t' ↦ filter (ω t') x y) t +
      barotropicJacobian (filter (ψ t)) (filter (ω t)) x y =
    ν * curriedLaplacian2D (filter (ω t)) x y + μ * (F x y - filter (ω t) x y) - r t x y) ∧
  (∀ t x y, curriedLaplacian2D (filter (ψ t)) x y = filter (ω t) x y)

@[simp, grind =]
lemma isFilteredLesClosureSol_iff (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ν μ : ℝ)
    (F : ℝ → ℝ → ℝ) (ω ψ r : ℝ → ℝ → ℝ → ℝ) :
    IsFilteredLesClosureSol filter ν μ F ω ψ r ↔
      (∀ t x y, deriv (fun t' ↦ filter (ω t') x y) t +
          barotropicJacobian (filter (ψ t)) (filter (ω t)) x y =
        ν * curriedLaplacian2D (filter (ω t)) x y + μ * (F x y - filter (ω t) x y) - r t x y) ∧
      (∀ t x y, curriedLaplacian2D (filter (ψ t)) x y = filter (ω t) x y) := by rfl

/-- Let `filter` be a spatial filter, $\nu, \mu \in \mathbb{R}$,
$F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$\omega, \psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. The
directly filtered LES system is equivalent to the closure-form LES system equipped with the exact
subgrid-scale tendency $\bar{r} = \overline{J(\psi, \omega)} - J(\bar{\psi}, \bar{\omega})$. -/
theorem isFilteredLesDirectSol_iff_closureSol (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ν μ : ℝ)
    (F : ℝ → ℝ → ℝ) (ω ψ : ℝ → ℝ → ℝ → ℝ) :
    IsFilteredLesDirectSol filter ν μ F ω ψ ↔
      IsFilteredLesClosureSol filter ν μ F ω ψ
        (fun t ↦ exactSubgridTendency filter (ψ t) (ω t)) := by
  simp only [isFilteredLesDirectSol_iff, isFilteredLesClosureSol_iff, exactSubgridTendency_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun t x y ↦ by linarith [h1 t x y], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t x y ↦ by linarith [h1 t x y], h2⟩

/-- Let `filter` be a linear spatial filter on planar fields that fixes the forcing $F$ and
commutes with time differentiation and the planar Laplacian on $(\omega, \psi)$. If
$(\omega, \psi)$ solves the forced barotropic vorticity-streamfunction system, then
$(\omega, \psi)$ satisfies the directly filtered LES equations. -/
theorem isFilteredLesDirectSol_of_isBarotropicVorticitySol
    (filter : (ℝ → ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ → ℝ)) (ν μ : ℝ) (F : ℝ → ℝ → ℝ)
    (ω ψ : ℝ → ℝ → ℝ → ℝ) (hsol : IsBarotropicVorticitySol ν μ F ω ψ)
    (hF : filter F = F)
    (hdt : ∀ t x y, deriv (fun t' ↦ filter (ω t') x y) t =
      filter (fun x' y' ↦ deriv (fun t' ↦ ω t' x' y') t) x y)
    (hlapω : ∀ t, curriedLaplacian2D (filter (ω t)) = filter (curriedLaplacian2D (ω t)))
    (hlapψ : ∀ t, curriedLaplacian2D (filter (ψ t)) = filter (curriedLaplacian2D (ψ t))) :
    IsFilteredLesDirectSol filter ν μ F ω ψ := by
  rw [isBarotropicVorticitySol_iff] at hsol
  rw [isFilteredLesDirectSol_iff]
  constructor
  · intro t x y
    have heq : (fun x' y' ↦ deriv (fun t' ↦ ω t' x' y') t) + barotropicJacobian (ψ t) (ω t) =
        ν • curriedLaplacian2D (ω t) + μ • (F - ω t) := by
      ext x' y'
      simpa only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using hsol.1 t x' y'
    have hfilt := congrArg (fun g ↦ filter g x y) heq
    simp only [map_add, map_smul, map_sub, hF, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul] at hfilt
    rw [hdt t x y, hlapω t]
    exact hfilt
  · intro t x y
    have hpoiss : curriedLaplacian2D (ψ t) = ω t := by
      ext x' y'
      exact hsol.2 t x' y'
    rw [hlapψ t, hpoiss]

end FilteredLes

/-! ### QoI Time-Derivative ODE Derivation -/

section QoIOde

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Product-rule time derivative of the filtered kinetic energy
$E_R(t) = -\frac{1}{2}\langle R(\psi(t)), R(\omega(t))\rangle_{\mathbb{R}}$
(\eqref{eq: ODE q}). -/
theorem hasDerivAt_filteredEnergy_prod (R : H →L[ℝ] H) {ψ ω : ℝ → H} {ψ' ω' : H} {t : ℝ}
    (hψ : HasDerivAt ψ ψ' t) (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * ⟪R (ψ s), R (ω s)⟫_ℝ)
      (-(1 / 2 : ℝ) * (⟪R (ψ t), R ω'⟫_ℝ + ⟪R ψ', R (ω t)⟫_ℝ)) t := by
  have hRψ : HasDerivAt (fun s ↦ R (ψ s)) (R ψ') t := R.hasFDerivAt.comp_hasDerivAt t hψ
  have hRω : HasDerivAt (fun s ↦ R (ω s)) (R ω') t := R.hasFDerivAt.comp_hasDerivAt t hω
  exact (hRψ.inner ℝ hRω).const_mul (-(1 / 2 : ℝ))

/-- Let $R, L : H \to_L H$ be continuous linear operators with $L$ symmetric and commuting with
$R$, and let differentiable curves $\psi, \omega : \mathbb{R} \to H$ satisfy
$\omega(s) = L(\psi(s))$ for all $s$. Then the filtered kinetic energy satisfies
$\frac{\mathrm{d}}{\mathrm{d}t}\left(-\frac{1}{2}\langle R\psi, R\omega\rangle\right) =
\langle -R\psi(t), R\omega'\rangle$ (\eqref{eq:V_i1}). -/
theorem hasDerivAt_filteredEnergy (R L : H →L[ℝ] H)
    (hL : (L : H →ₗ[ℝ] H).IsSymmetric) (hRL : ∀ x, R (L x) = L (R x))
    {ψ ω : ℝ → H} {ω' : H} {t : ℝ}
    (hrel : ∀ s, ω s = L (ψ s)) (hψ : DifferentiableAt ℝ ψ t) (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * ⟪R (ψ s), R (ω s)⟫_ℝ) ⟪-R (ψ t), R ω'⟫_ℝ t := by
  have hψ' := hψ.hasDerivAt
  have hLψ : HasDerivAt ω (L (deriv ψ t)) t := by
    have hfun : (L ∘ ψ) = ω := funext fun s ↦ (hrel s).symm
    simpa [hfun] using L.hasFDerivAt.comp_hasDerivAt t hψ'
  have hω' : ω' = L (deriv ψ t) := hω.unique hLψ
  have hsym : ⟪R (deriv ψ t), R (ω t)⟫_ℝ = ⟪R (ψ t), R ω'⟫_ℝ := by
    rw [hrel t, hRL (ψ t), ← hL.apply_clm (R (deriv ψ t)) (R (ψ t)),
      ← hRL (deriv ψ t), ← hω', real_inner_comm]
  have hprod := hasDerivAt_filteredEnergy_prod R hψ' hω
  rw [hsym] at hprod
  convert hprod using 1
  rw [inner_neg_left]
  ring

/-- Time derivative of the filtered enstrophy
$Z_R(t) = \frac{1}{2}\langle R(\omega(t)), R(\omega(t))\rangle_{\mathbb{R}}$:
$\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{1}{2}\langle R\omega, R\omega\rangle\right) =
\langle R\omega(t), R\omega'\rangle$ (\eqref{eq: ODE q}, \eqref{eq:V_i1}). -/
theorem hasDerivAt_filteredEnstrophy (R : H →L[ℝ] H) {ω : ℝ → H} {ω' : H} {t : ℝ}
    (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪R (ω s), R (ω s)⟫_ℝ) ⟪R (ω t), R ω'⟫_ℝ t := by
  have hRω : HasDerivAt (fun s ↦ R (ω s)) (R ω') t := R.hasFDerivAt.comp_hasDerivAt t hω
  have hprod := (hRω.inner ℝ hRω).const_mul (1 / 2 : ℝ)
  convert hprod using 1
  rw [real_inner_comm (R ω') (R (ω t))]
  ring

/-- Substituting an LES evolution law $\omega'(t) = \mathrm{resolved} - r$ into the gradient
form $\frac{\mathrm{d}Q_i}{\mathrm{d}t} = \langle V_i(t), R_i \omega'(t)\rangle$ splits the
QoI time derivative into resolved-scale and subgrid-scale contributions (\eqref{eq: ODE q4}). -/
theorem hasDerivAt_qoi_les {d : ℕ} (Q : Fin d → ℝ → ℝ) (V : Fin d → ℝ → H)
    (R : Fin d → (H →L[ℝ] H)) {ω' resolved r : H} {t : ℝ} (i : Fin d)
    (hQ : HasDerivAt (Q i) ⟪V i t, R i ω'⟫_ℝ t) (hles : ω' = resolved - r) :
    HasDerivAt (Q i) (⟪V i t, R i resolved⟫_ℝ - ⟪V i t, R i r⟫_ℝ) t := by
  rw [hles, map_sub, inner_sub_right] at hQ
  exact hQ

/-- Substituting the reduced surrogate ansatz $r = \sum_{j=1}^m \tau_j P_j$ into the LES QoI
ODE yields $\frac{\mathrm{d}Q_i}{\mathrm{d}t} = \langle V_i(t), R_i\,\mathrm{resolved}\rangle -
\sum_{j=1}^m \tau_j \langle V_i(t), R_i P_j\rangle$ (\eqref{eq: ODE q3}). -/
theorem hasDerivAt_qoi_tauSurrogate {d m : ℕ} (Q : Fin d → ℝ → ℝ) (V : Fin d → ℝ → H)
    (R : Fin d → (H →L[ℝ] H)) (τ : Fin m → ℝ) (P : Fin m → H)
    {ω' resolved : H} {t : ℝ} (i : Fin d)
    (hQ : HasDerivAt (Q i) ⟪V i t, R i ω'⟫_ℝ t)
    (hles : ω' = resolved - ∑ j, τ j • P j) :
    HasDerivAt (Q i)
      (⟪V i t, R i resolved⟫_ℝ - ∑ j, τ j * ⟪V i t, R i (P j)⟫_ℝ) t := by
  have h1 := hasDerivAt_qoi_les Q V R i hQ hles
  have hsum : ⟪V i t, R i (∑ j, τ j • P j)⟫_ℝ = ∑ j, τ j * ⟪V i t, R i (P j)⟫_ℝ := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
  rwa [hsum] at h1

/-- The four scale-selective QoIs $(Q_1, Q_2, Q_3, Q_4) = (E_1, Z_2, E_3, Z_4)$ associated with
filter family $R : \mathrm{Fin}\,4 \to (H \to_L H)$ (\eqref{eq:4qoi}, \eqref{eq:E015}). -/
noncomputable def scaleSelectiveQoI (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) : Fin 4 → ℝ :=
  ![-(1 / 2 : ℝ) * ⟪R 0 ψ, R 0 ω⟫_ℝ, (1 / 2 : ℝ) * ⟪R 1 ω, R 1 ω⟫_ℝ,
    -(1 / 2 : ℝ) * ⟪R 2 ψ, R 2 ω⟫_ℝ, (1 / 2 : ℝ) * ⟪R 3 ω, R 3 ω⟫_ℝ]

lemma scaleSelectiveQoI_def (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveQoI R ψ ω =
      ![-(1 / 2 : ℝ) * ⟪R 0 ψ, R 0 ω⟫_ℝ, (1 / 2 : ℝ) * ⟪R 1 ω, R 1 ω⟫_ℝ,
        -(1 / 2 : ℝ) * ⟪R 2 ψ, R 2 ω⟫_ℝ, (1 / 2 : ℝ) * ⟪R 3 ω, R 3 ω⟫_ℝ] := by rfl

@[simp, grind =]
lemma scaleSelectiveQoI_zero (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveQoI R ψ ω 0 = -(1 / 2 : ℝ) * ⟪R 0 ψ, R 0 ω⟫_ℝ := by rfl

@[simp, grind =]
lemma scaleSelectiveQoI_one (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveQoI R ψ ω 1 = (1 / 2 : ℝ) * ⟪R 1 ω, R 1 ω⟫_ℝ := by rfl

@[simp, grind =]
lemma scaleSelectiveQoI_two (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveQoI R ψ ω 2 = -(1 / 2 : ℝ) * ⟪R 2 ψ, R 2 ω⟫_ℝ := by rfl

@[simp, grind =]
lemma scaleSelectiveQoI_three (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveQoI R ψ ω 3 = (1 / 2 : ℝ) * ⟪R 3 ω, R 3 ω⟫_ℝ := by rfl

/-- The four QoI gradient vectors $(V_1, V_2, V_3, V_4) = (-R_1 \psi, R_2 \omega, -R_3 \psi,
R_4 \omega)$ (\eqref{eq:V_i2}). -/
def scaleSelectiveGrad (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) : Fin 4 → H :=
  ![-R 0 ψ, R 1 ω, -R 2 ψ, R 3 ω]

lemma scaleSelectiveGrad_def (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveGrad R ψ ω = ![-R 0 ψ, R 1 ω, -R 2 ψ, R 3 ω] := by rfl

@[simp, grind =]
lemma scaleSelectiveGrad_zero (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveGrad R ψ ω 0 = -R 0 ψ := by rfl

@[simp, grind =]
lemma scaleSelectiveGrad_one (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveGrad R ψ ω 1 = R 1 ω := by rfl

@[simp, grind =]
lemma scaleSelectiveGrad_two (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveGrad R ψ ω 2 = -R 2 ψ := by rfl

@[simp, grind =]
lemma scaleSelectiveGrad_three (R : Fin 4 → (H →L[ℝ] H)) (ψ ω : H) :
    scaleSelectiveGrad R ψ ω 3 = R 3 ω := by rfl

/-- For each $i \in \{0, 1, 2, 3\}$, along curves $(\psi, \omega)$ satisfying
$\omega(s) = L(\psi(s))$ with $L$ symmetric and commuting with $R_i$, the $i$-th scale-selective
QoI satisfies $\frac{\mathrm{d}Q_i}{\mathrm{d}t} = \langle V_i(t), R_i \omega'(t)\rangle$
(\eqref{eq:V_i1}, \eqref{eq:V_i2}). -/
theorem hasDerivAt_scaleSelectiveQoI (R : Fin 4 → (H →L[ℝ] H)) (L : H →L[ℝ] H)
    (hL : (L : H →ₗ[ℝ] H).IsSymmetric) (hRL : ∀ i x, R i (L x) = L (R i x))
    {ψ ω : ℝ → H} {ω' : H} {t : ℝ} (i : Fin 4)
    (hrel : ∀ s, ω s = L (ψ s)) (hψ : DifferentiableAt ℝ ψ t) (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ scaleSelectiveQoI R (ψ s) (ω s) i)
      ⟪scaleSelectiveGrad R (ψ t) (ω t) i, R i ω'⟫_ℝ t := by
  fin_cases i
  · change HasDerivAt (fun s ↦ scaleSelectiveQoI R (ψ s) (ω s) 0)
      ⟪scaleSelectiveGrad R (ψ t) (ω t) 0, R 0 ω'⟫_ℝ t
    simpa only [scaleSelectiveQoI_zero, scaleSelectiveGrad_zero] using
      hasDerivAt_filteredEnergy (R 0) L hL (hRL 0) hrel hψ hω
  · change HasDerivAt (fun s ↦ scaleSelectiveQoI R (ψ s) (ω s) 1)
      ⟪scaleSelectiveGrad R (ψ t) (ω t) 1, R 1 ω'⟫_ℝ t
    simpa only [scaleSelectiveQoI_one, scaleSelectiveGrad_one] using
      hasDerivAt_filteredEnstrophy (R 1) hω
  · change HasDerivAt (fun s ↦ scaleSelectiveQoI R (ψ s) (ω s) 2)
      ⟪scaleSelectiveGrad R (ψ t) (ω t) 2, R 2 ω'⟫_ℝ t
    simpa only [scaleSelectiveQoI_two, scaleSelectiveGrad_two] using
      hasDerivAt_filteredEnergy (R 2) L hL (hRL 2) hrel hψ hω
  · change HasDerivAt (fun s ↦ scaleSelectiveQoI R (ψ s) (ω s) 3)
      ⟪scaleSelectiveGrad R (ψ t) (ω t) 3, R 3 ω'⟫_ℝ t
    simpa only [scaleSelectiveQoI_three, scaleSelectiveGrad_three] using
      hasDerivAt_filteredEnstrophy (R 3) hω

/-- Along an LES trajectory satisfying $\omega'(t) = \mathrm{resolved} - r$, each of the four
scale-selective QoIs obeys $\frac{\mathrm{d}Q_i}{\mathrm{d}t} =
\langle V_i(t), R_i\,\mathrm{resolved}\rangle - \langle V_i(t), R_i\,r\rangle$
(\eqref{eq: ODE q4}). -/
theorem hasDerivAt_scaleSelectiveQoI_les (R : Fin 4 → (H →L[ℝ] H)) (L : H →L[ℝ] H)
    (hL : (L : H →ₗ[ℝ] H).IsSymmetric) (hRL : ∀ i x, R i (L x) = L (R i x))
    {ψ ω : ℝ → H} {ω' resolved r : H} {t : ℝ} (i : Fin 4)
    (hrel : ∀ s, ω s = L (ψ s)) (hψ : DifferentiableAt ℝ ψ t) (hω : HasDerivAt ω ω' t)
    (hles : ω' = resolved - r) :
    HasDerivAt (fun s ↦ scaleSelectiveQoI R (ψ s) (ω s) i)
      (⟪scaleSelectiveGrad R (ψ t) (ω t) i, R i resolved⟫_ℝ -
        ⟪scaleSelectiveGrad R (ψ t) (ω t) i, R i r⟫_ℝ) t :=
  hasDerivAt_qoi_les (fun i s ↦ scaleSelectiveQoI R (ψ s) (ω s) i)
    (fun i s ↦ scaleSelectiveGrad R (ψ s) (ω s) i) R i
    (hasDerivAt_scaleSelectiveQoI R L hL hRL i hrel hψ hω) hles

/-- Substituting the tau-orthogonal surrogate $r = \sum_{j=1}^d \tau_j P_j$ into the 4-QoI
LES ODEs yields $\frac{\mathrm{d}Q_i}{\mathrm{d}t} =
\langle V_i(t), R_i\,\mathrm{resolved}\rangle -
\sum_{j=1}^d \tau_j \langle V_i(t), R_i P_j\rangle$ (\eqref{eq: ODE q3}). -/
theorem hasDerivAt_scaleSelectiveQoI_tauSurrogate {d : ℕ} (R : Fin 4 → (H →L[ℝ] H))
    (L : H →L[ℝ] H) (hL : (L : H →ₗ[ℝ] H).IsSymmetric) (hRL : ∀ i x, R i (L x) = L (R i x))
    (τ : Fin d → ℝ) (P : Fin d → H) {ψ ω : ℝ → H} {ω' resolved : H} {t : ℝ} (i : Fin 4)
    (hrel : ∀ s, ω s = L (ψ s)) (hψ : DifferentiableAt ℝ ψ t) (hω : HasDerivAt ω ω' t)
    (hles : ω' = resolved - ∑ j, τ j • P j) :
    HasDerivAt (fun s ↦ scaleSelectiveQoI R (ψ s) (ω s) i)
      (⟪scaleSelectiveGrad R (ψ t) (ω t) i, R i resolved⟫_ℝ -
        ∑ j, τ j * ⟪scaleSelectiveGrad R (ψ t) (ω t) i, R i (P j)⟫_ℝ) t :=
  hasDerivAt_qoi_tauSurrogate (fun i s ↦ scaleSelectiveQoI R (ψ s) (ω s) i)
    (fun i s ↦ scaleSelectiveGrad R (ψ s) (ω s) i) R τ P i
    (hasDerivAt_scaleSelectiveQoI R L hL hRL i hrel hψ hω) hles

end QoIOde

end Papers.arxiv_2407_14132
