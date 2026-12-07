module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shahabi, Reza Ghiassi, "A Numerical
   Technique for Coupling the Momentum and the Continuity Equations for Semi-Implicit 3D Ocean
   Models", arXiv:2408.00990 (v1), https://arxiv.org/abs/2408.00990v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Governing Equations for 3D Hydrostatic Free-Surface Ocean Models

This module formalizes the continuous governing equations, kinematic and dynamic boundary
conditions, Chezy quadratic bed-friction law, and moving-boundary Leibniz derivation of the
depth-integrated continuity equation for constant-density three-dimensional hydrostatic primitive
equation (HPE) ocean models under standard Lean axioms.

Space-time three-dimensional velocity and eddy-viscosity fields are represented on $\mathbb{R}^4$
as `(x, y, z, t) ↦ q x y z t`, free-surface elevation and surface/bottom stress fields on
$\mathbb{R}^3$ as `(x, y, t) ↦ xi x y t`, and still-water bathymetric depth on $\mathbb{R}^2$ as
`(x, y) ↦ h x y`, with differential and integral operators built directly from Mathlib's `deriv`
and Bochner `intervalIntegral`.

## Main declarations

- `Papers.arxiv_2408_00990.partialX`, `Papers.arxiv_2408_00990.partialY`,
  `Papers.arxiv_2408_00990.partialZ`, `Papers.arxiv_2408_00990.partialT`,
  `Papers.arxiv_2408_00990.partialXX`, `Papers.arxiv_2408_00990.partialYY`,
  `Papers.arxiv_2408_00990.horizLaplacian`, `Papers.arxiv_2408_00990.vertDiffusion`,
  `Papers.arxiv_2408_00990.materialDeriv`, `Papers.arxiv_2408_00990.surfPartialX`,
  `Papers.arxiv_2408_00990.surfPartialY`, `Papers.arxiv_2408_00990.surfPartialT`,
  `Papers.arxiv_2408_00990.depthPartialX`, `Papers.arxiv_2408_00990.depthPartialY`:
  partial, Laplacian, variable-viscosity vertical eddy-diffusion, and material derivative
  operators on 3D space-time, 2D free-surface, and 2D bathymetry fields, together with closed-form
  linearity, affine, quadratic, trigonometric, and hyperbolic evaluation rules.
- `Papers.arxiv_2408_00990.IsXMomentumAt`, `Papers.arxiv_2408_00990.IsXMomentumOn`,
  `Papers.arxiv_2408_00990.IsYMomentumAt`, `Papers.arxiv_2408_00990.IsYMomentumOn`,
  `Papers.arxiv_2408_00990.IsContinuity3DAt`, `Papers.arxiv_2408_00990.IsContinuity3DOn`:
  horizontal momentum equations with barotropic free-surface pressure gradient, horizontal
  Laplacian viscosity, variable vertical eddy diffusion, and Coriolis acceleration, together with
  three-dimensional incompressibility, Coriolis power neutrality, and hydrostatic rest invariance.
- `Papers.arxiv_2408_00990.IsBottomKinematicBCAt`,
  `Papers.arxiv_2408_00990.IsSurfaceKinematicBCAt`,
  `Papers.arxiv_2408_00990.depthIntegratedU`, `Papers.arxiv_2408_00990.depthIntegratedV`,
  `Papers.arxiv_2408_00990.IsDepthIntegratedContinuityAt`,
  `Papers.arxiv_2408_00990.isDepthIntegratedContinuityAt_of_continuity3D`:
  impermeable-bottom and moving-free-surface kinematic boundary conditions, depth-integrated
  horizontal volume transports, and the moving-boundary Leibniz + Fundamental Theorem of Calculus
  proof of depth-integrated continuity from 3D continuity and kinematic boundary conditions.
- `Papers.arxiv_2408_00990.IsSurfaceDynamicBCAt`,
  `Papers.arxiv_2408_00990.IsBottomDynamicBCAt`,
  `Papers.arxiv_2408_00990.chezyBedShearX`, `Papers.arxiv_2408_00990.chezyBedShearY`:
  wind and bed shear-stress dynamic boundary conditions, vertical integration of eddy diffusion to
  net boundary stress $\tau_w - \tau_b$, and Chezy's quadratic friction law (dissipation
  nonnegativity, strict positivity, Euclidean norm identity, and oddness).
- `Papers.arxiv_2408_00990.shearedUnsteadyU`,
  `Papers.arxiv_2408_00990.isDepthIntegratedContinuityAt_shearedUnsteady`,
  `Papers.arxiv_2408_00990.couetteVelocityU`,
  `Papers.arxiv_2408_00990.couetteVelocityU_global_witness`:
  explicit non-degenerate unsteady depth-sheared flow over a positive-depth sloping basin and
  steady Chezy-coupled wind-driven shear flow jointly witnessing all PDEs, boundary conditions,
  and moving-boundary regularity hypotheses.

## Source correspondence

- `arXiv:2408.00990v1`, Section 2 ("Governing Equations", lines 68–126 of `source.tex`):
  - Equation (1) ($x$-momentum HPE): `IsXMomentumAt`, `IsXMomentumOn`, `vertDiffusion_const`.
  - Equation (2) ($y$-momentum HPE): `IsYMomentumAt`, `IsYMomentumOn`, `coriolis_power_neutral`.
  - Equation (3) (3D continuity): `IsContinuity3DAt`, `IsContinuity3DOn`.
  - Equation (4) (impermeable bottom kinematic BC): `IsBottomKinematicBCAt`,
    `IsBottomKinematicBCOn`, `isBottomKinematicBCAt_iff_of_flat`.
  - Equation (5) (moving free-surface kinematic BC): `IsSurfaceKinematicBCAt`,
    `IsSurfaceKinematicBCOn`.
  - Equation (6) (depth-integrated continuity derived from Equations (3)–(5)):
    `depthIntegratedU`, `depthIntegratedV`, `IsDepthIntegratedContinuityAt`,
    `IsDepthIntegratedContinuityOn`, `surfPartialX_depthIntegratedU`,
    `surfPartialY_depthIntegratedV`, `depthIntegratedContinuity_residual_eq`,
    `isDepthIntegratedContinuityAt_of_continuity3D`,
    `isDepthIntegratedContinuityOn_of_continuity3DOn`.
  - Equation (7) (free-surface wind shear dynamic BC): `IsSurfaceDynamicBCAt`,
    `IsSurfaceDynamicBCOn`.
  - Equation (8) (bottom bed shear dynamic BC): `IsBottomDynamicBCAt`, `IsBottomDynamicBCOn`,
    `integral_vertDiffusion_const_eq_shear_sub`.
  - Equation (9) (Chezy quadratic bed-shear friction law): `chezyBedShearX`, `chezyBedShearY`,
    `chezyBedShear_dissipation_eq`, `chezyBedShear_dissipation_nonneg`,
    `chezyBedShear_dissipation_pos`, `chezyBedShear_norm_eq`, `chezyBedShearX_neg`,
    `chezyBedShearY_neg`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2408_00990

/-! ### Differential Operators on 3D Space-Time, Free-Surface, and Bathymetric Fields -/

section DifferentialOperators

/-- Partial derivative $\partial q / \partial x$ of a 3D space-time field. -/
noncomputable def partialX (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun x' ↦ q x' y z t) x

/-- Partial derivative $\partial q / \partial y$ of a 3D space-time field. -/
noncomputable def partialY (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun y' ↦ q x y' z t) y

/-- Partial derivative $\partial q / \partial z$ of a 3D space-time field. -/
noncomputable def partialZ (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun z' ↦ q x y z' t) z

/-- Partial derivative $\partial q / \partial t$ of a 3D space-time field. -/
noncomputable def partialT (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun t' ↦ q x y z t') t

/-- Second partial derivative $\partial^2 q / \partial x^2$ of a 3D space-time field. -/
noncomputable def partialXX (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialX (partialX q) x y z t

/-- Second partial derivative $\partial^2 q / \partial y^2$ of a 3D space-time field. -/
noncomputable def partialYY (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialY (partialY q) x y z t

/-- Horizontal Laplacian $\partial^2 q / \partial x^2 + \partial^2 q / \partial y^2$. -/
noncomputable def horizLaplacian (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialXX q x y z t + partialYY q x y z t

/-- Variable-coefficient vertical eddy-diffusion operator
$\frac{\partial}{\partial z}\!\left(\nu_z \frac{\partial q}{\partial z}\right)$. -/
noncomputable def vertDiffusion (nuZ q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialZ (fun x' y' z' t' ↦ nuZ x' y' z' t' * partialZ q x' y' z' t') x y z t

/-- Three-dimensional advective material derivative
$\frac{\partial q}{\partial t} + u \frac{\partial q}{\partial x} +
v \frac{\partial q}{\partial y} + w \frac{\partial q}{\partial z}$. -/
noncomputable def materialDeriv (u v w q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialT q x y z t + u x y z t * partialX q x y z t +
    v x y z t * partialY q x y z t + w x y z t * partialZ q x y z t

/-- Partial derivative $\partial \xi / \partial x$ of a 2D time-dependent surface field. -/
noncomputable def surfPartialX (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun x' ↦ xi x' y t) x

/-- Partial derivative $\partial \xi / \partial y$ of a 2D time-dependent surface field. -/
noncomputable def surfPartialY (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun y' ↦ xi x y' t) y

/-- Partial derivative $\partial \xi / \partial t$ of a 2D time-dependent surface field. -/
noncomputable def surfPartialT (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun t' ↦ xi x y t') t

/-- Partial derivative $\partial h / \partial x$ of a stationary bathymetric depth field. -/
noncomputable def depthPartialX (h : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ h x' y) x

/-- Partial derivative $\partial h / \partial y$ of a stationary bathymetric depth field. -/
noncomputable def depthPartialY (h : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ h x y') y

section OperatorDefs

variable (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ)

theorem partialX_def : partialX q x y z t = deriv (fun x' ↦ q x' y z t) x := by rfl
theorem partialY_def : partialY q x y z t = deriv (fun y' ↦ q x y' z t) y := by rfl
theorem partialZ_def : partialZ q x y z t = deriv (fun z' ↦ q x y z' t) z := by rfl
theorem partialT_def : partialT q x y z t = deriv (fun t' ↦ q x y z t') t := by rfl
theorem partialXX_def : partialXX q = partialX (partialX q) := by rfl
@[simp, grind =] theorem partialXX_apply :
    partialXX q x y z t = partialX (partialX q) x y z t := by rfl
theorem partialYY_def : partialYY q = partialY (partialY q) := by rfl
@[simp, grind =] theorem partialYY_apply :
    partialYY q x y z t = partialY (partialY q) x y z t := by rfl
theorem horizLaplacian_def :
    horizLaplacian q x y z t = partialXX q x y z t + partialYY q x y z t := by rfl
@[simp, grind =] theorem horizLaplacian_apply :
    horizLaplacian q x y z t = partialX (partialX q) x y z t + partialY (partialY q) x y z t := by
  rfl

end OperatorDefs

theorem vertDiffusion_def (nuZ q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    vertDiffusion nuZ q x y z t =
      partialZ (fun x' y' z' t' ↦ nuZ x' y' z' t' * partialZ q x' y' z' t') x y z t := by rfl

theorem materialDeriv_def (u v w q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    materialDeriv u v w q x y z t =
      partialT q x y z t + u x y z t * partialX q x y z t +
        v x y z t * partialY q x y z t + w x y z t * partialZ q x y z t := by rfl

@[simp, grind =] theorem materialDeriv_apply (u v w q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    materialDeriv u v w q x y z t =
      partialT q x y z t + u x y z t * partialX q x y z t +
        v x y z t * partialY q x y z t + w x y z t * partialZ q x y z t := by rfl

theorem surfPartialX_def (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialX xi x y t = deriv (fun x' ↦ xi x' y t) x := by rfl
theorem surfPartialY_def (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialY xi x y t = deriv (fun y' ↦ xi x y' t) y := by rfl
theorem surfPartialT_def (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialT xi x y t = deriv (fun t' ↦ xi x y t') t := by rfl
theorem depthPartialX_def (h : ℝ → ℝ → ℝ) (x y : ℝ) :
    depthPartialX h x y = deriv (fun x' ↦ h x' y) x := by rfl
theorem depthPartialY_def (h : ℝ → ℝ → ℝ) (x y : ℝ) :
    depthPartialY h x y = deriv (fun y' ↦ h x y') y := by rfl

/-- Evaluation of `partialX` from a `HasDerivAt` certificate along the $x$-slice. -/
theorem partialX_eq_of_hasDerivAt {q : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t d : ℝ}
    (hd : HasDerivAt (fun x' ↦ q x' y z t) d x) : partialX q x y z t = d := hd.deriv

/-- Evaluation of `partialY` from a `HasDerivAt` certificate along the $y$-slice. -/
theorem partialY_eq_of_hasDerivAt {q : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t d : ℝ}
    (hd : HasDerivAt (fun y' ↦ q x y' z t) d y) : partialY q x y z t = d := hd.deriv

/-- Evaluation of `partialZ` from a `HasDerivAt` certificate along the $z$-slice. -/
theorem partialZ_eq_of_hasDerivAt {q : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t d : ℝ}
    (hd : HasDerivAt (fun z' ↦ q x y z' t) d z) : partialZ q x y z t = d := hd.deriv

/-- Evaluation of `partialT` from a `HasDerivAt` certificate along the $t$-slice. -/
theorem partialT_eq_of_hasDerivAt {q : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t d : ℝ}
    (hd : HasDerivAt (fun t' ↦ q x y z t') d t) : partialT q x y z t = d := hd.deriv

/-- Evaluation of `surfPartialX` from a `HasDerivAt` certificate along the $x$-slice. -/
theorem surfPartialX_eq_of_hasDerivAt {xi : ℝ → ℝ → ℝ → ℝ} {x y t d : ℝ}
    (hd : HasDerivAt (fun x' ↦ xi x' y t) d x) : surfPartialX xi x y t = d := hd.deriv

/-- Evaluation of `surfPartialY` from a `HasDerivAt` certificate along the $y$-slice. -/
theorem surfPartialY_eq_of_hasDerivAt {xi : ℝ → ℝ → ℝ → ℝ} {x y t d : ℝ}
    (hd : HasDerivAt (fun y' ↦ xi x y' t) d y) : surfPartialY xi x y t = d := hd.deriv

/-- Evaluation of `surfPartialT` from a `HasDerivAt` certificate along the $t$-slice. -/
theorem surfPartialT_eq_of_hasDerivAt {xi : ℝ → ℝ → ℝ → ℝ} {x y t d : ℝ}
    (hd : HasDerivAt (fun t' ↦ xi x y t') d t) : surfPartialT xi x y t = d := hd.deriv

/-- Evaluation of `depthPartialX` from a `HasDerivAt` certificate along the $x$-slice. -/
theorem depthPartialX_eq_of_hasDerivAt {h : ℝ → ℝ → ℝ} {x y d : ℝ}
    (hd : HasDerivAt (fun x' ↦ h x' y) d x) : depthPartialX h x y = d := hd.deriv

/-- Evaluation of `depthPartialY` from a `HasDerivAt` certificate along the $y$-slice. -/
theorem depthPartialY_eq_of_hasDerivAt {h : ℝ → ℝ → ℝ} {x y d : ℝ}
    (hd : HasDerivAt (fun y' ↦ h x y') d y) : depthPartialY h x y = d := hd.deriv

@[simp] theorem partialX_of_indep (g : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialX (fun _ y' z' t' ↦ g y' z' t') x y z t = 0 := deriv_const x (g y z t)
@[simp] theorem partialY_of_indep (g : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialY (fun x' _ z' t' ↦ g x' z' t') x y z t = 0 := deriv_const y (g x z t)
@[simp] theorem partialZ_of_indep (g : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialZ (fun x' y' _ t' ↦ g x' y' t') x y z t = 0 := deriv_const z (g x y t)
@[simp] theorem partialT_of_indep (g : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialT (fun x' y' z' _ ↦ g x' y' z') x y z t = 0 := deriv_const t (g x y z)

@[simp] theorem partialX_const_mul (c : ℝ) (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialX (fun x' y' z' t' ↦ c * q x' y' z' t') x y z t = c * partialX q x y z t :=
  deriv_const_mul_field c
@[simp] theorem partialY_const_mul (c : ℝ) (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialY (fun x' y' z' t' ↦ c * q x' y' z' t') x y z t = c * partialY q x y z t :=
  deriv_const_mul_field c
@[simp] theorem partialZ_const_mul (c : ℝ) (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialZ (fun x' y' z' t' ↦ c * q x' y' z' t') x y z t = c * partialZ q x y z t :=
  deriv_const_mul_field c
@[simp] theorem partialT_const_mul (c : ℝ) (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialT (fun x' y' z' t' ↦ c * q x' y' z' t') x y z t = c * partialT q x y z t :=
  deriv_const_mul_field c

@[simp] theorem partialX_neg (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialX (fun x' y' z' t' ↦ -q x' y' z' t') x y z t = -partialX q x y z t := deriv.neg
@[simp] theorem partialY_neg (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialY (fun x' y' z' t' ↦ -q x' y' z' t') x y z t = -partialY q x y z t := deriv.neg
@[simp] theorem partialZ_neg (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialZ (fun x' y' z' t' ↦ -q x' y' z' t') x y z t = -partialZ q x y z t := deriv.neg
@[simp] theorem partialT_neg (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialT (fun x' y' z' t' ↦ -q x' y' z' t') x y z t = -partialT q x y z t := deriv.neg

/-- Linearity of `partialX` on sums of $x$-differentiable 3D fields. -/
theorem partialX_add {q₁ q₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hq₁ : DifferentiableAt ℝ (fun x' ↦ q₁ x' y z t) x)
    (hq₂ : DifferentiableAt ℝ (fun x' ↦ q₂ x' y z t) x) :
    partialX (fun x' y' z' t' ↦ q₁ x' y' z' t' + q₂ x' y' z' t') x y z t =
      partialX q₁ x y z t + partialX q₂ x y z t := deriv_add hq₁ hq₂

/-- Linearity of `partialY` on sums of $y$-differentiable 3D fields. -/
theorem partialY_add {q₁ q₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hq₁ : DifferentiableAt ℝ (fun y' ↦ q₁ x y' z t) y)
    (hq₂ : DifferentiableAt ℝ (fun y' ↦ q₂ x y' z t) y) :
    partialY (fun x' y' z' t' ↦ q₁ x' y' z' t' + q₂ x' y' z' t') x y z t =
      partialY q₁ x y z t + partialY q₂ x y z t := deriv_add hq₁ hq₂

/-- Linearity of `partialZ` on sums of $z$-differentiable 3D fields. -/
theorem partialZ_add {q₁ q₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hq₁ : DifferentiableAt ℝ (fun z' ↦ q₁ x y z' t) z)
    (hq₂ : DifferentiableAt ℝ (fun z' ↦ q₂ x y z' t) z) :
    partialZ (fun x' y' z' t' ↦ q₁ x' y' z' t' + q₂ x' y' z' t') x y z t =
      partialZ q₁ x y z t + partialZ q₂ x y z t := deriv_add hq₁ hq₂

/-- Linearity of `partialT` on sums of $t$-differentiable 3D fields. -/
theorem partialT_add {q₁ q₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hq₁ : DifferentiableAt ℝ (fun t' ↦ q₁ x y z t') t)
    (hq₂ : DifferentiableAt ℝ (fun t' ↦ q₂ x y z t') t) :
    partialT (fun x' y' z' t' ↦ q₁ x' y' z' t' + q₂ x' y' z' t') x y z t =
      partialT q₁ x y z t + partialT q₂ x y z t := deriv_add hq₁ hq₂

/-- Product rule for `partialZ` of two $z$-differentiable 3D fields. -/
theorem partialZ_mul {q₁ q₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hq₁ : DifferentiableAt ℝ (fun z' ↦ q₁ x y z' t) z)
    (hq₂ : DifferentiableAt ℝ (fun z' ↦ q₂ x y z' t) z) :
    partialZ (fun x' y' z' t' ↦ q₁ x' y' z' t' * q₂ x' y' z' t') x y z t =
      partialZ q₁ x y z t * q₂ x y z t + q₁ x y z t * partialZ q₂ x y z t := deriv_mul hq₁ hq₂

@[simp] theorem partialX_coord (x y z t : ℝ) : partialX (fun x' _ _ _ ↦ x') x y z t = 1 :=
  deriv_id x
@[simp] theorem partialY_coord (x y z t : ℝ) : partialY (fun _ y' _ _ ↦ y') x y z t = 1 :=
  deriv_id y
@[simp] theorem partialZ_coord (x y z t : ℝ) : partialZ (fun _ _ z' _ ↦ z') x y z t = 1 :=
  deriv_id z
@[simp] theorem partialT_coord (x y z t : ℝ) : partialT (fun _ _ _ t' ↦ t') x y z t = 1 :=
  deriv_id t

private lemma hasDerivAt_affine_one (k φ s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ k * s' + φ) k s :=
  (((hasDerivAt_id s).const_mul k).add_const φ).congr_deriv (by ring)

@[simp] theorem partialZ_affine (a b x y z t : ℝ) :
    partialZ (fun _ _ z' _ ↦ a * z' + b) x y z t = a := (hasDerivAt_affine_one a b z).deriv

@[simp] theorem partialZ_quadratic (a b c x y z t : ℝ) :
    partialZ (fun _ _ z' _ ↦ a * z' ^ 2 + b * z' + c) x y z t = 2 * a * z + b :=
  ((((hasDerivAt_pow 2 z).const_mul a).add ((hasDerivAt_id z).const_mul b)).add_const
    c).congr_deriv (by ring) |>.deriv

@[simp] theorem partialX_sin (k φ x y z t : ℝ) :
    partialX (fun x' _ _ _ ↦ Real.sin (k * x' + φ)) x y z t = k * Real.cos (k * x + φ) :=
  ((hasDerivAt_affine_one k φ x).sin.congr_deriv (by ring)).deriv

@[simp] theorem partialX_cos (k φ x y z t : ℝ) :
    partialX (fun x' _ _ _ ↦ Real.cos (k * x' + φ)) x y z t = -k * Real.sin (k * x + φ) :=
  ((hasDerivAt_affine_one k φ x).cos.congr_deriv (by ring)).deriv

@[simp] theorem partialY_sin (k φ x y z t : ℝ) :
    partialY (fun _ y' _ _ ↦ Real.sin (k * y' + φ)) x y z t = k * Real.cos (k * y + φ) :=
  partialX_sin k φ y x z t

@[simp] theorem partialY_cos (k φ x y z t : ℝ) :
    partialY (fun _ y' _ _ ↦ Real.cos (k * y' + φ)) x y z t = -k * Real.sin (k * y + φ) :=
  partialX_cos k φ y x z t

@[simp] theorem partialZ_sinh (k φ x y z t : ℝ) :
    partialZ (fun _ _ z' _ ↦ Real.sinh (k * z' + φ)) x y z t = k * Real.cosh (k * z + φ) :=
  ((hasDerivAt_affine_one k φ z).sinh.congr_deriv (by ring)).deriv

@[simp] theorem partialZ_cosh (k φ x y z t : ℝ) :
    partialZ (fun _ _ z' _ ↦ Real.cosh (k * z' + φ)) x y z t = k * Real.sinh (k * z + φ) :=
  ((hasDerivAt_affine_one k φ z).cosh.congr_deriv (by ring)).deriv

@[simp] theorem partialT_sin (ω φ x y z t : ℝ) :
    partialT (fun _ _ _ t' ↦ Real.sin (ω * t' + φ)) x y z t = ω * Real.cos (ω * t + φ) :=
  partialX_sin ω φ t y z x

@[simp] theorem partialT_cos (ω φ x y z t : ℝ) :
    partialT (fun _ _ _ t' ↦ Real.cos (ω * t' + φ)) x y z t = -ω * Real.sin (ω * t + φ) :=
  partialX_cos ω φ t y z x

/-- Constant vertical eddy viscosity reduction: when $\nu_z(x, y, z, t) = \nu$ is uniform,
$\frac{\partial}{\partial z}(\nu \frac{\partial q}{\partial z}) =
\nu \frac{\partial^2 q}{\partial z^2}$ unconditionally. -/
@[simp] theorem vertDiffusion_const (ν : ℝ) (q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    vertDiffusion (fun _ _ _ _ ↦ ν) q x y z t = ν * partialZ (partialZ q) x y z t :=
  partialZ_const_mul ν (partialZ q) x y z t

@[simp] theorem vertDiffusion_of_indep_z (nuZ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    vertDiffusion nuZ (fun x' y' _ t' ↦ g x' y' t') x y z t = 0 := by
  simp [vertDiffusion_def]

/-- Product-rule expansion of variable-coefficient vertical eddy diffusion. -/
theorem vertDiffusion_eq_add_of_differentiableAt {nuZ q : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hnu : DifferentiableAt ℝ (fun z' ↦ nuZ x y z' t) z)
    (hqz : DifferentiableAt ℝ (fun z' ↦ partialZ q x y z' t) z) :
    vertDiffusion nuZ q x y z t =
      partialZ nuZ x y z t * partialZ q x y z t +
        nuZ x y z t * partialZ (partialZ q) x y z t := partialZ_mul hnu hqz

@[simp] theorem surfPartialX_of_indep (g : ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialX (fun _ y' t' ↦ g y' t') x y t = 0 := deriv_const x (g y t)

@[simp] theorem surfPartialY_of_indep (g : ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialY (fun x' _ t' ↦ g x' t') x y t = 0 := deriv_const y (g x t)

@[simp] theorem surfPartialT_of_indep (g : ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialT (fun x' y' _ ↦ g x' y') x y t = 0 := deriv_const t (g x y)

@[simp] theorem surfPartialX_const_mul (c : ℝ) (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialX (fun x' y' t' ↦ c * xi x' y' t') x y t = c * surfPartialX xi x y t :=
  deriv_const_mul_field c

@[simp] theorem surfPartialY_const_mul (c : ℝ) (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialY (fun x' y' t' ↦ c * xi x' y' t') x y t = c * surfPartialY xi x y t :=
  deriv_const_mul_field c

@[simp] theorem surfPartialT_const_mul (c : ℝ) (xi : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    surfPartialT (fun x' y' t' ↦ c * xi x' y' t') x y t = c * surfPartialT xi x y t :=
  deriv_const_mul_field c

/-- Linearity of `surfPartialX` on sums of $x$-differentiable surface fields. -/
theorem surfPartialX_add {xi₁ xi₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun x' ↦ xi₁ x' y t) x)
    (h₂ : DifferentiableAt ℝ (fun x' ↦ xi₂ x' y t) x) :
    surfPartialX (fun x' y' t' ↦ xi₁ x' y' t' + xi₂ x' y' t') x y t =
      surfPartialX xi₁ x y t + surfPartialX xi₂ x y t := deriv_add h₁ h₂

/-- Linearity of `surfPartialY` on sums of $y$-differentiable surface fields. -/
theorem surfPartialY_add {xi₁ xi₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun y' ↦ xi₁ x y' t) y)
    (h₂ : DifferentiableAt ℝ (fun y' ↦ xi₂ x y' t) y) :
    surfPartialY (fun x' y' t' ↦ xi₁ x' y' t' + xi₂ x' y' t') x y t =
      surfPartialY xi₁ x y t + surfPartialY xi₂ x y t := deriv_add h₁ h₂

/-- Linearity of `surfPartialT` on sums of $t$-differentiable surface fields. -/
theorem surfPartialT_add {xi₁ xi₂ : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun t' ↦ xi₁ x y t') t)
    (h₂ : DifferentiableAt ℝ (fun t' ↦ xi₂ x y t') t) :
    surfPartialT (fun x' y' t' ↦ xi₁ x' y' t' + xi₂ x' y' t') x y t =
      surfPartialT xi₁ x y t + surfPartialT xi₂ x y t := deriv_add h₁ h₂

@[simp] theorem surfPartialX_affine (a b x y t : ℝ) :
    surfPartialX (fun x' _ _ ↦ a * x' + b) x y t = a := (hasDerivAt_affine_one a b x).deriv

@[simp] theorem surfPartialY_affine (a b x y t : ℝ) :
    surfPartialY (fun _ y' _ ↦ a * y' + b) x y t = a := (hasDerivAt_affine_one a b y).deriv

@[simp] theorem surfPartialT_affine (a b x y t : ℝ) :
    surfPartialT (fun _ _ t' ↦ a * t' + b) x y t = a := (hasDerivAt_affine_one a b t).deriv

@[simp] theorem surfPartialX_cos (k φ x y t : ℝ) :
    surfPartialX (fun x' _ _ ↦ Real.cos (k * x' + φ)) x y t = -k * Real.sin (k * x + φ) :=
  partialX_cos k φ x y 0 t

@[simp] theorem surfPartialY_cos (k φ x y t : ℝ) :
    surfPartialY (fun _ y' _ ↦ Real.cos (k * y' + φ)) x y t = -k * Real.sin (k * y + φ) :=
  partialY_cos k φ x y 0 t

@[simp] theorem surfPartialT_cos (ω φ x y t : ℝ) :
    surfPartialT (fun _ _ t' ↦ Real.cos (ω * t' + φ)) x y t = -ω * Real.sin (ω * t + φ) :=
  partialT_cos ω φ x y 0 t

@[simp] theorem depthPartialX_of_indep (g : ℝ → ℝ) (x y : ℝ) :
    depthPartialX (fun _ y' ↦ g y') x y = 0 := deriv_const x (g y)

@[simp] theorem depthPartialY_of_indep (g : ℝ → ℝ) (x y : ℝ) :
    depthPartialY (fun x' _ ↦ g x') x y = 0 := deriv_const y (g x)

@[simp] theorem depthPartialX_affine (a b x y : ℝ) :
    depthPartialX (fun x' _ ↦ a * x' + b) x y = a := (hasDerivAt_affine_one a b x).deriv

@[simp] theorem depthPartialY_affine (a b x y : ℝ) :
    depthPartialY (fun _ y' ↦ a * y' + b) x y = a := (hasDerivAt_affine_one a b y).deriv

end DifferentialOperators

/-! ### Hydrostatic Primitive Equations (Horizontal Momentum and 3D Continuity) -/

section HydrostaticPrimitiveEquations

/-- Pointwise $x$-direction hydrostatic primitive momentum equation at $(x, y, z, t)$ with
gravitational acceleration $g$, constant horizontal viscosity $\nu_h$, Coriolis parameter $f$, and
vertical eddy viscosity field $\nu_z$. -/
def IsXMomentumAt (g nuH f : ℝ) (nuZ u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  partialT u x y z t + u x y z t * partialX u x y z t +
      v x y z t * partialY u x y z t + w x y z t * partialZ u x y z t =
    -g * surfPartialX xi x y t + nuH * horizLaplacian u x y z t +
      vertDiffusion nuZ u x y z t + f * v x y z t

/-- Regional $x$-direction hydrostatic primitive momentum equation on
$\Omega \subseteq \mathbb{R}^4$. -/
def IsXMomentumOn (g nuH f : ℝ) (nuZ u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y z t, (x, y, z, t) ∈ Ω → IsXMomentumAt g nuH f nuZ u v w xi x y z t

/-- Pointwise $y$-direction hydrostatic primitive momentum equation at $(x, y, z, t)$ with
gravitational acceleration $g$, constant horizontal viscosity $\nu_h$, Coriolis parameter $f$, and
vertical eddy viscosity field $\nu_z$. -/
def IsYMomentumAt (g nuH f : ℝ) (nuZ u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  partialT v x y z t + u x y z t * partialX v x y z t +
      v x y z t * partialY v x y z t + w x y z t * partialZ v x y z t =
    -g * surfPartialY xi x y t + nuH * horizLaplacian v x y z t +
      vertDiffusion nuZ v x y z t - f * u x y z t

/-- Regional $y$-direction hydrostatic primitive momentum equation on
$\Omega \subseteq \mathbb{R}^4$. -/
def IsYMomentumOn (g nuH f : ℝ) (nuZ u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y z t, (x, y, z, t) ∈ Ω → IsYMomentumAt g nuH f nuZ u v w xi x y z t

/-- Pointwise three-dimensional incompressible continuity equation at $(x, y, z, t)$. -/
def IsContinuity3DAt (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  partialX u x y z t + partialY v x y z t + partialZ w x y z t = 0

/-- Regional three-dimensional incompressible continuity equation on
$\Omega \subseteq \mathbb{R}^4$. -/
def IsContinuity3DOn (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y z t, (x, y, z, t) ∈ Ω → IsContinuity3DAt u v w x y z t

section MomentumDefs

variable (g nuH f : ℝ) (nuZ u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)

theorem isXMomentumAt_def (x y z t : ℝ) :
    IsXMomentumAt g nuH f nuZ u v w xi x y z t =
      (partialT u x y z t + u x y z t * partialX u x y z t +
          v x y z t * partialY u x y z t + w x y z t * partialZ u x y z t =
        -g * surfPartialX xi x y t + nuH * horizLaplacian u x y z t +
          vertDiffusion nuZ u x y z t + f * v x y z t) := by rfl

@[simp, grind =] theorem isXMomentumAt_iff (x y z t : ℝ) :
    IsXMomentumAt g nuH f nuZ u v w xi x y z t ↔
      partialT u x y z t + u x y z t * partialX u x y z t +
          v x y z t * partialY u x y z t + w x y z t * partialZ u x y z t =
        -g * surfPartialX xi x y t +
          nuH * (partialX (partialX u) x y z t + partialY (partialY u) x y z t) +
          vertDiffusion nuZ u x y z t + f * v x y z t := Iff.rfl

/-- Reformulation of `IsXMomentumAt` in terms of `materialDeriv` and `horizLaplacian`. -/
theorem isXMomentumAt_iff_materialDeriv (x y z t : ℝ) :
    IsXMomentumAt g nuH f nuZ u v w xi x y z t ↔
      materialDeriv u v w u x y z t =
        -g * surfPartialX xi x y t + nuH * horizLaplacian u x y z t +
          vertDiffusion nuZ u x y z t + f * v x y z t := Iff.rfl

theorem isXMomentumOn_def (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsXMomentumOn g nuH f nuZ u v w xi Ω =
      ∀ x y z t, (x, y, z, t) ∈ Ω → IsXMomentumAt g nuH f nuZ u v w xi x y z t := by rfl

@[simp, grind =] theorem isXMomentumOn_iff (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsXMomentumOn g nuH f nuZ u v w xi Ω ↔
      ∀ x y z t, (x, y, z, t) ∈ Ω → IsXMomentumAt g nuH f nuZ u v w xi x y z t := Iff.rfl

theorem isYMomentumAt_def (x y z t : ℝ) :
    IsYMomentumAt g nuH f nuZ u v w xi x y z t =
      (partialT v x y z t + u x y z t * partialX v x y z t +
          v x y z t * partialY v x y z t + w x y z t * partialZ v x y z t =
        -g * surfPartialY xi x y t + nuH * horizLaplacian v x y z t +
          vertDiffusion nuZ v x y z t - f * u x y z t) := by rfl

@[simp, grind =] theorem isYMomentumAt_iff (x y z t : ℝ) :
    IsYMomentumAt g nuH f nuZ u v w xi x y z t ↔
      partialT v x y z t + u x y z t * partialX v x y z t +
          v x y z t * partialY v x y z t + w x y z t * partialZ v x y z t =
        -g * surfPartialY xi x y t +
          nuH * (partialX (partialX v) x y z t + partialY (partialY v) x y z t) +
          vertDiffusion nuZ v x y z t - f * u x y z t := Iff.rfl

/-- Reformulation of `IsYMomentumAt` in terms of `materialDeriv` and `horizLaplacian`. -/
theorem isYMomentumAt_iff_materialDeriv (x y z t : ℝ) :
    IsYMomentumAt g nuH f nuZ u v w xi x y z t ↔
      materialDeriv u v w v x y z t =
        -g * surfPartialY xi x y t + nuH * horizLaplacian v x y z t +
          vertDiffusion nuZ v x y z t - f * u x y z t := Iff.rfl

theorem isYMomentumOn_def (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsYMomentumOn g nuH f nuZ u v w xi Ω =
      ∀ x y z t, (x, y, z, t) ∈ Ω → IsYMomentumAt g nuH f nuZ u v w xi x y z t := by rfl

@[simp, grind =] theorem isYMomentumOn_iff (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsYMomentumOn g nuH f nuZ u v w xi Ω ↔
      ∀ x y z t, (x, y, z, t) ∈ Ω → IsYMomentumAt g nuH f nuZ u v w xi x y z t := Iff.rfl

end MomentumDefs

theorem isContinuity3DAt_def (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    IsContinuity3DAt u v w x y z t =
      (partialX u x y z t + partialY v x y z t + partialZ w x y z t = 0) := by rfl

@[simp, grind =] theorem isContinuity3DAt_iff (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    IsContinuity3DAt u v w x y z t ↔
      partialX u x y z t + partialY v x y z t + partialZ w x y z t = 0 := Iff.rfl

theorem isContinuity3DOn_def (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsContinuity3DOn u v w Ω =
      ∀ x y z t, (x, y, z, t) ∈ Ω → IsContinuity3DAt u v w x y z t := by rfl

@[simp, grind =] theorem isContinuity3DOn_iff (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsContinuity3DOn u v w Ω ↔ ∀ x y z t, (x, y, z, t) ∈ Ω → IsContinuity3DAt u v w x y z t :=
  Iff.rfl

/-- Coriolis power neutrality: the horizontal Coriolis acceleration $(f v, -f u)$ is everywhere
orthogonal to the horizontal velocity $(u, v)$ and performs zero mechanical work. -/
theorem coriolis_power_neutral (f u v : ℝ) : u * (f * v) + v * (-f * u) = 0 := by ring

/-- Pointwise kinetic-energy rate identity for smooth horizontal velocity solutions of the
hydrostatic primitive momentum equations, demonstrating exact cancellation of the Coriolis work. -/
theorem kinetic_power_balance_of_momentum {g nuH f : ℝ} {nuZ u v w : ℝ → ℝ → ℝ → ℝ → ℝ}
    {xi : ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hu : IsXMomentumAt g nuH f nuZ u v w xi x y z t)
    (hv : IsYMomentumAt g nuH f nuZ u v w xi x y z t) :
    u x y z t * materialDeriv u v w u x y z t + v x y z t * materialDeriv u v w v x y z t =
      -g * (u x y z t * surfPartialX xi x y t + v x y z t * surfPartialY xi x y t) +
        nuH * (u x y z t * horizLaplacian u x y z t + v x y z t * horizLaplacian v x y z t) +
        (u x y z t * vertDiffusion nuZ u x y z t + v x y z t * vertDiffusion nuZ v x y z t) := by
  rw [(isXMomentumAt_iff_materialDeriv g nuH f nuZ u v w xi x y z t).mp hu,
    (isYMomentumAt_iff_materialDeriv g nuH f nuZ u v w xi x y z t).mp hv]
  ring

private lemma partialXX_zero_field (x y z t : ℝ) :
    partialX (partialX fun _ _ _ _ ↦ (0 : ℝ)) x y z t = 0 := by
  have heq : partialX (fun _ _ _ _ ↦ (0 : ℝ)) = fun _ _ _ _ ↦ 0 := by ext; simp
  rw [heq]; simp

private lemma partialYY_zero_field (x y z t : ℝ) :
    partialY (partialY fun _ _ _ _ ↦ (0 : ℝ)) x y z t = 0 := by
  have heq : partialY (fun _ _ _ _ ↦ (0 : ℝ)) = fun _ _ _ _ ↦ 0 := by ext; simp
  rw [heq]; simp

/-- Hydrostatic rest-state invariance: zero velocity $u = v = w = 0$ with spatially uniform
still-water elevation $\xi(x, y, t) = \xi_0$ satisfies both horizontal momentum equations and 3D
continuity for arbitrary parameters $g, \nu_h, f$ and arbitrary vertical viscosity field $\nu_z$. -/
theorem hydrostatic_rest_state_invariance (g nuH f ξ₀ : ℝ) (nuZ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x y z t : ℝ) :
    IsXMomentumAt g nuH f nuZ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
        (fun _ _ _ ↦ ξ₀) x y z t ∧
      IsYMomentumAt g nuH f nuZ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
        (fun _ _ _ ↦ ξ₀) x y z t ∧
      IsContinuity3DAt (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) x y z t := by
  simp [partialXX_zero_field, partialYY_zero_field]

end HydrostaticPrimitiveEquations

/-! ### Kinematic Boundary Conditions and Moving-Boundary Depth-Integrated Continuity -/

section KinematicAndDepthIntegratedContinuity

/-- Impermeable-bottom kinematic boundary condition at $z = -h(x, y)$. -/
def IsBottomKinematicBCAt (h : ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  u x y (-h x y) t * depthPartialX h x y + v x y (-h x y) t * depthPartialY h x y +
    w x y (-h x y) t = 0

/-- Regional impermeable-bottom kinematic boundary condition on $S \subseteq \mathbb{R}^3$. -/
def IsBottomKinematicBCOn (h : ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y t, (x, y, t) ∈ S → IsBottomKinematicBCAt h u v w x y t

/-- Moving free-surface kinematic boundary condition at $z = \xi(x, y, t)$. -/
def IsSurfaceKinematicBCAt (xi : ℝ → ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  surfPartialT xi x y t + u x y (xi x y t) t * surfPartialX xi x y t +
    v x y (xi x y t) t * surfPartialY xi x y t = w x y (xi x y t) t

/-- Regional moving free-surface kinematic boundary condition on $S \subseteq \mathbb{R}^3$. -/
def IsSurfaceKinematicBCOn (xi : ℝ → ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y t, (x, y, t) ∈ S → IsSurfaceKinematicBCAt xi u v w x y t

/-- Depth-integrated $x$-velocity transport
$\int_{-h(x, y)}^{\xi(x, y, t)} u(x, y, z, t)\,\mathrm{d}z$. -/
noncomputable def depthIntegratedU (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  ∫ z in -h x y..xi x y t, u x y z t

/-- Depth-integrated $y$-velocity transport
$\int_{-h(x, y)}^{\xi(x, y, t)} v(x, y, z, t)\,\mathrm{d}z$. -/
noncomputable def depthIntegratedV (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  ∫ z in -h x y..xi x y t, v x y z t

/-- Pointwise depth-integrated continuity equation at $(x, y, t)$. -/
def IsDepthIntegratedContinuityAt (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  surfPartialT xi x y t + surfPartialX (depthIntegratedU h xi u) x y t +
    surfPartialY (depthIntegratedV h xi v) x y t = 0

/-- Regional depth-integrated continuity equation on $S \subseteq \mathbb{R}^3$. -/
def IsDepthIntegratedContinuityOn (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y t, (x, y, t) ∈ S → IsDepthIntegratedContinuityAt h xi u v x y t

theorem isBottomKinematicBCAt_def (h : ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsBottomKinematicBCAt h u v w x y t =
      (u x y (-h x y) t * depthPartialX h x y + v x y (-h x y) t * depthPartialY h x y +
        w x y (-h x y) t = 0) := by rfl

@[simp, grind =] theorem isBottomKinematicBCAt_iff (h : ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    IsBottomKinematicBCAt h u v w x y t ↔
      u x y (-h x y) t * depthPartialX h x y + v x y (-h x y) t * depthPartialY h x y +
        w x y (-h x y) t = 0 := Iff.rfl

theorem isBottomKinematicBCOn_def (h : ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ × ℝ)) :
    IsBottomKinematicBCOn h u v w S =
      ∀ x y t, (x, y, t) ∈ S → IsBottomKinematicBCAt h u v w x y t := by rfl

@[simp, grind =] theorem isBottomKinematicBCOn_iff (h : ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ × ℝ)) :
    IsBottomKinematicBCOn h u v w S ↔
      ∀ x y t, (x, y, t) ∈ S → IsBottomKinematicBCAt h u v w x y t := Iff.rfl

/-- Flat-bottom specialization of the impermeable bottom kinematic boundary condition. -/
theorem isBottomKinematicBCAt_iff_of_flat {h : ℝ → ℝ → ℝ} {u v w : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x y t : ℝ} (hx : depthPartialX h x y = 0) (hy : depthPartialY h x y = 0) :
    IsBottomKinematicBCAt h u v w x y t ↔ w x y (-h x y) t = 0 := by simp [hx, hy]

theorem isSurfaceKinematicBCAt_def (xi : ℝ → ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    IsSurfaceKinematicBCAt xi u v w x y t =
      (surfPartialT xi x y t + u x y (xi x y t) t * surfPartialX xi x y t +
        v x y (xi x y t) t * surfPartialY xi x y t = w x y (xi x y t) t) := by rfl

@[simp, grind =] theorem isSurfaceKinematicBCAt_iff (xi : ℝ → ℝ → ℝ → ℝ)
    (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsSurfaceKinematicBCAt xi u v w x y t ↔
      surfPartialT xi x y t + u x y (xi x y t) t * surfPartialX xi x y t +
        v x y (xi x y t) t * surfPartialY xi x y t = w x y (xi x y t) t := Iff.rfl

theorem isSurfaceKinematicBCOn_def (xi : ℝ → ℝ → ℝ → ℝ) (u v w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ × ℝ)) :
    IsSurfaceKinematicBCOn xi u v w S =
      ∀ x y t, (x, y, t) ∈ S → IsSurfaceKinematicBCAt xi u v w x y t := by rfl

@[simp, grind =] theorem isSurfaceKinematicBCOn_iff (xi : ℝ → ℝ → ℝ → ℝ)
    (u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ)) :
    IsSurfaceKinematicBCOn xi u v w S ↔
      ∀ x y t, (x, y, t) ∈ S → IsSurfaceKinematicBCAt xi u v w x y t := Iff.rfl

theorem depthIntegratedU_def (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    depthIntegratedU h xi u x y t = ∫ z in -h x y..xi x y t, u x y z t := by rfl

theorem depthIntegratedV_def (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    depthIntegratedV h xi v x y t = ∫ z in -h x y..xi x y t, v x y z t := by rfl

/-- Evaluation of `depthIntegratedU` on a depth-independent horizontal velocity field. -/
@[simp] theorem depthIntegratedU_of_indep_z (h : ℝ → ℝ → ℝ) (xi g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    depthIntegratedU h xi (fun x' y' _ t' ↦ g x' y' t') x y t =
      (xi x y t + h x y) * g x y t := by
  rw [depthIntegratedU_def, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]

/-- Evaluation of `depthIntegratedV` on a depth-independent horizontal velocity field. -/
@[simp] theorem depthIntegratedV_of_indep_z (h : ℝ → ℝ → ℝ) (xi g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    depthIntegratedV h xi (fun x' y' _ t' ↦ g x' y' t') x y t =
      (xi x y t + h x y) * g x y t := by
  rw [depthIntegratedV_def, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]

@[simp] theorem depthIntegratedU_const_mul (c : ℝ) (h : ℝ → ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    depthIntegratedU h xi (fun x' y' z' t' ↦ c * u x' y' z' t') x y t =
      c * depthIntegratedU h xi u x y t := intervalIntegral.integral_const_mul c _

@[simp] theorem depthIntegratedV_const_mul (c : ℝ) (h : ℝ → ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    depthIntegratedV h xi (fun x' y' z' t' ↦ c * v x' y' z' t') x y t =
      c * depthIntegratedV h xi v x y t := intervalIntegral.integral_const_mul c _

theorem isDepthIntegratedContinuityAt_def (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsDepthIntegratedContinuityAt h xi u v x y t =
      (surfPartialT xi x y t + surfPartialX (depthIntegratedU h xi u) x y t +
        surfPartialY (depthIntegratedV h xi v) x y t = 0) := by rfl

@[simp, grind =] theorem isDepthIntegratedContinuityAt_iff (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    IsDepthIntegratedContinuityAt h xi u v x y t ↔
      surfPartialT xi x y t + surfPartialX (depthIntegratedU h xi u) x y t +
        surfPartialY (depthIntegratedV h xi v) x y t = 0 := Iff.rfl

theorem isDepthIntegratedContinuityOn_def (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ)) :
    IsDepthIntegratedContinuityOn h xi u v S =
      ∀ x y t, (x, y, t) ∈ S → IsDepthIntegratedContinuityAt h xi u v x y t := by rfl

@[simp, grind =] theorem isDepthIntegratedContinuityOn_iff (h : ℝ → ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ)) :
    IsDepthIntegratedContinuityOn h xi u v S ↔
      ∀ x y t, (x, y, t) ∈ S → IsDepthIntegratedContinuityAt h xi u v x y t := Iff.rfl

/-- Moving-boundary Leibniz rule for the $x$-derivative of `depthIntegratedU` at an interior point
$x_0 \in (x_1, x_2)$ on a compact slab $[x_1, x_2] \times [z_1, z_2]$. -/
theorem hasDerivAt_depthIntegratedU_x {h : ℝ → ℝ → ℝ} {xi : ℝ → ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ → ℝ} {x₁ x₂ z₁ z₂ x₀ y₀ t₀ : ℝ} (hx₀ : x₀ ∈ Ioo x₁ x₂)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialX u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hu_x : ∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun x' ↦ u x' y₀ z t₀) x)
    (hh_mem : ∀ x ∈ Icc x₁ x₂, -h x y₀ ∈ Icc z₁ z₂)
    (hxi_mem : ∀ x ∈ Icc x₁ x₂, xi x y₀ t₀ ∈ Icc z₁ z₂)
    (hh_diff : DifferentiableAt ℝ (fun x ↦ h x y₀) x₀)
    (hxi_diff : DifferentiableAt ℝ (fun x ↦ xi x y₀ t₀) x₀) :
    HasDerivAt (fun x ↦ depthIntegratedU h xi u x y₀ t₀)
      (u x₀ y₀ (xi x₀ y₀ t₀) t₀ * surfPartialX xi x₀ y₀ t₀ +
        u x₀ y₀ (-h x₀ y₀) t₀ * depthPartialX h x₀ y₀ +
        ∫ z in -h x₀ y₀..xi x₀ y₀ t₀, partialX u x₀ y₀ z t₀) x₀ := by
  let δ : ℝ := min (x₀ - x₁) (x₂ - x₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)
  have hsub : Icc (x₀ - δ) (x₀ + δ) ⊆ Icc x₁ x₂ := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left (x₀ - x₁) (x₂ - x₀)],
     by linarith [hx.2, min_le_right (x₀ - x₁) (x₂ - x₀)]⟩
  have hswap : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1))
      (Icc z₁ z₂ ×ˢ Icc (x₀ - δ) (x₀ + δ)) (Icc x₁ x₂ ×ˢ Icc z₁ z₂) :=
    fun _ hp ↦ ⟨hsub hp.2, hp.1⟩
  have hr : HasDerivAt (fun x ↦ -h x y₀) (-depthPartialX h x₀ y₀) x₀ := hh_diff.hasDerivAt.neg
  have hs : HasDerivAt (fun x ↦ xi x y₀ t₀) (surfPartialX xi x₀ y₀ t₀) x₀ := hxi_diff.hasDerivAt
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := fun z x ↦ u x y₀ z t₀) (Ft := fun z x ↦ partialX u x y₀ z t₀) hδ
    (hu_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap)
    (hux_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap)
    (fun z hz x hx ↦ (hu_x x (hsub hx) z hz).hasDerivAt)
    (eventually_of_mem (Icc_mem_nhds hx₀.1 hx₀.2) hh_mem)
    (eventually_of_mem (Icc_mem_nhds hx₀.1 hx₀.2) hxi_mem) hr hs
  exact hleib.congr_deriv (by ring)

/-- Explicit `surfPartialX` formula for `depthIntegratedU` via the moving-boundary Leibniz rule. -/
theorem surfPartialX_depthIntegratedU {h : ℝ → ℝ → ℝ} {xi : ℝ → ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ → ℝ} {x₁ x₂ z₁ z₂ x₀ y₀ t₀ : ℝ} (hx₀ : x₀ ∈ Ioo x₁ x₂)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialX u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hu_x : ∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun x' ↦ u x' y₀ z t₀) x)
    (hh_mem : ∀ x ∈ Icc x₁ x₂, -h x y₀ ∈ Icc z₁ z₂)
    (hxi_mem : ∀ x ∈ Icc x₁ x₂, xi x y₀ t₀ ∈ Icc z₁ z₂)
    (hh_diff : DifferentiableAt ℝ (fun x ↦ h x y₀) x₀)
    (hxi_diff : DifferentiableAt ℝ (fun x ↦ xi x y₀ t₀) x₀) :
    surfPartialX (depthIntegratedU h xi u) x₀ y₀ t₀ =
      u x₀ y₀ (xi x₀ y₀ t₀) t₀ * surfPartialX xi x₀ y₀ t₀ +
        u x₀ y₀ (-h x₀ y₀) t₀ * depthPartialX h x₀ y₀ +
        ∫ z in -h x₀ y₀..xi x₀ y₀ t₀, partialX u x₀ y₀ z t₀ :=
  (hasDerivAt_depthIntegratedU_x hx₀ hu_cont hux_cont hu_x hh_mem hxi_mem hh_diff hxi_diff).deriv

/-- Moving-boundary Leibniz rule for the $y$-derivative of `depthIntegratedV` at an interior point
$y_0 \in (y_1, y_2)$ on a compact slab $[y_1, y_2] \times [z_1, z_2]$. -/
theorem hasDerivAt_depthIntegratedV_y {h : ℝ → ℝ → ℝ} {xi : ℝ → ℝ → ℝ → ℝ}
    {v : ℝ → ℝ → ℝ → ℝ → ℝ} {y₁ y₂ z₁ z₂ x₀ y₀ t₀ : ℝ} (hy₀ : y₀ ∈ Ioo y₁ y₂)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hvy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialY v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hv_y : ∀ y ∈ Icc y₁ y₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun y' ↦ v x₀ y' z t₀) y)
    (hh_mem : ∀ y ∈ Icc y₁ y₂, -h x₀ y ∈ Icc z₁ z₂)
    (hxi_mem : ∀ y ∈ Icc y₁ y₂, xi x₀ y t₀ ∈ Icc z₁ z₂)
    (hh_diff : DifferentiableAt ℝ (fun y ↦ h x₀ y) y₀)
    (hxi_diff : DifferentiableAt ℝ (fun y ↦ xi x₀ y t₀) y₀) :
    HasDerivAt (fun y ↦ depthIntegratedV h xi v x₀ y t₀)
      (v x₀ y₀ (xi x₀ y₀ t₀) t₀ * surfPartialY xi x₀ y₀ t₀ +
        v x₀ y₀ (-h x₀ y₀) t₀ * depthPartialY h x₀ y₀ +
        ∫ z in -h x₀ y₀..xi x₀ y₀ t₀, partialY v x₀ y₀ z t₀) y₀ := by
  let δ : ℝ := min (y₀ - y₁) (y₂ - y₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hy₀.1) (sub_pos.mpr hy₀.2)
  have hsub : Icc (y₀ - δ) (y₀ + δ) ⊆ Icc y₁ y₂ := fun y hy ↦
    ⟨by linarith [hy.1, min_le_left (y₀ - y₁) (y₂ - y₀)],
     by linarith [hy.2, min_le_right (y₀ - y₁) (y₂ - y₀)]⟩
  have hswap : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1))
      (Icc z₁ z₂ ×ˢ Icc (y₀ - δ) (y₀ + δ)) (Icc y₁ y₂ ×ˢ Icc z₁ z₂) :=
    fun _ hp ↦ ⟨hsub hp.2, hp.1⟩
  have hr : HasDerivAt (fun y ↦ -h x₀ y) (-depthPartialY h x₀ y₀) y₀ := hh_diff.hasDerivAt.neg
  have hs : HasDerivAt (fun y ↦ xi x₀ y t₀) (surfPartialY xi x₀ y₀ t₀) y₀ := hxi_diff.hasDerivAt
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := fun z y ↦ v x₀ y z t₀) (Ft := fun z y ↦ partialY v x₀ y z t₀) hδ
    (hv_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap)
    (hvy_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap)
    (fun z hz y hy ↦ (hv_y y (hsub hy) z hz).hasDerivAt)
    (eventually_of_mem (Icc_mem_nhds hy₀.1 hy₀.2) hh_mem)
    (eventually_of_mem (Icc_mem_nhds hy₀.1 hy₀.2) hxi_mem) hr hs
  exact hleib.congr_deriv (by ring)

/-- Explicit `surfPartialY` formula for `depthIntegratedV` via the moving-boundary Leibniz rule. -/
theorem surfPartialY_depthIntegratedV {h : ℝ → ℝ → ℝ} {xi : ℝ → ℝ → ℝ → ℝ}
    {v : ℝ → ℝ → ℝ → ℝ → ℝ} {y₁ y₂ z₁ z₂ x₀ y₀ t₀ : ℝ} (hy₀ : y₀ ∈ Ioo y₁ y₂)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hvy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialY v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hv_y : ∀ y ∈ Icc y₁ y₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun y' ↦ v x₀ y' z t₀) y)
    (hh_mem : ∀ y ∈ Icc y₁ y₂, -h x₀ y ∈ Icc z₁ z₂)
    (hxi_mem : ∀ y ∈ Icc y₁ y₂, xi x₀ y t₀ ∈ Icc z₁ z₂)
    (hh_diff : DifferentiableAt ℝ (fun y ↦ h x₀ y) y₀)
    (hxi_diff : DifferentiableAt ℝ (fun y ↦ xi x₀ y t₀) y₀) :
    surfPartialY (depthIntegratedV h xi v) x₀ y₀ t₀ =
      v x₀ y₀ (xi x₀ y₀ t₀) t₀ * surfPartialY xi x₀ y₀ t₀ +
        v x₀ y₀ (-h x₀ y₀) t₀ * depthPartialY h x₀ y₀ +
        ∫ z in -h x₀ y₀..xi x₀ y₀ t₀, partialY v x₀ y₀ z t₀ :=
  (hasDerivAt_depthIntegratedV_y hy₀ hv_cont hvy_cont hv_y hh_mem hxi_mem hh_diff hxi_diff).deriv

/-- Exact residual decomposition for depth-integrated continuity into the free-surface kinematic
residual, impermeable-bottom kinematic residual, and vertical integral of 3D divergence. -/
theorem depthIntegratedContinuity_residual_eq {h : ℝ → ℝ → ℝ} {xi : ℝ → ℝ → ℝ → ℝ}
    {u v w : ℝ → ℝ → ℝ → ℝ → ℝ} {x₁ x₂ y₁ y₂ z₁ z₂ x₀ y₀ t₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo x₁ x₂) (hy₀ : y₀ ∈ Ioo y₁ y₂)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialX u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hu_x : ∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun x' ↦ u x' y₀ z t₀) x)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hvy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialY v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hv_y : ∀ y ∈ Icc y₁ y₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun y' ↦ v x₀ y' z t₀) y)
    (hw_z : ∀ z ∈ uIcc (-h x₀ y₀) (xi x₀ y₀ t₀), DifferentiableAt ℝ (fun z' ↦ w x₀ y₀ z' t₀) z)
    (hwz_int : IntervalIntegrable (fun z ↦ partialZ w x₀ y₀ z t₀) volume
      (-h x₀ y₀) (xi x₀ y₀ t₀))
    (hh_x_mem : ∀ x ∈ Icc x₁ x₂, -h x y₀ ∈ Icc z₁ z₂)
    (hxi_x_mem : ∀ x ∈ Icc x₁ x₂, xi x y₀ t₀ ∈ Icc z₁ z₂)
    (hh_y_mem : ∀ y ∈ Icc y₁ y₂, -h x₀ y ∈ Icc z₁ z₂)
    (hxi_y_mem : ∀ y ∈ Icc y₁ y₂, xi x₀ y t₀ ∈ Icc z₁ z₂)
    (hh_x : DifferentiableAt ℝ (fun x ↦ h x y₀) x₀) (hh_y : DifferentiableAt ℝ (fun y ↦ h x₀ y) y₀)
    (hxi_x : DifferentiableAt ℝ (fun x ↦ xi x y₀ t₀) x₀)
    (hxi_y : DifferentiableAt ℝ (fun y ↦ xi x₀ y t₀) y₀) :
    surfPartialT xi x₀ y₀ t₀ + surfPartialX (depthIntegratedU h xi u) x₀ y₀ t₀ +
        surfPartialY (depthIntegratedV h xi v) x₀ y₀ t₀ =
      (surfPartialT xi x₀ y₀ t₀ + u x₀ y₀ (xi x₀ y₀ t₀) t₀ * surfPartialX xi x₀ y₀ t₀ +
          v x₀ y₀ (xi x₀ y₀ t₀) t₀ * surfPartialY xi x₀ y₀ t₀ - w x₀ y₀ (xi x₀ y₀ t₀) t₀) +
        (u x₀ y₀ (-h x₀ y₀) t₀ * depthPartialX h x₀ y₀ +
          v x₀ y₀ (-h x₀ y₀) t₀ * depthPartialY h x₀ y₀ + w x₀ y₀ (-h x₀ y₀) t₀) +
        ∫ z in -h x₀ y₀..xi x₀ y₀ t₀,
          (partialX u x₀ y₀ z t₀ + partialY v x₀ y₀ z t₀ + partialZ w x₀ y₀ z t₀) := by
  have hUx := surfPartialX_depthIntegratedU hx₀ hu_cont hux_cont hu_x hh_x_mem hxi_x_mem hh_x hxi_x
  have hVy := surfPartialY_depthIntegratedV hy₀ hv_cont hvy_cont hv_y hh_y_mem hxi_y_mem hh_y hxi_y
  have hx₀_mem : x₀ ∈ Icc x₁ x₂ := Ioo_subset_Icc_self hx₀
  have hy₀_mem : y₀ ∈ Icc y₁ y₂ := Ioo_subset_Icc_self hy₀
  have hcol_sub : uIcc (-h x₀ y₀) (xi x₀ y₀ t₀) ⊆ Icc z₁ z₂ :=
    uIcc_subset_Icc (hh_x_mem x₀ hx₀_mem) (hxi_x_mem x₀ hx₀_mem)
  have hux_int : IntervalIntegrable (fun z ↦ partialX u x₀ y₀ z t₀) volume
      (-h x₀ y₀) (xi x₀ y₀ t₀) :=
    ((hux_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦
      ⟨hx₀_mem, hz⟩).mono hcol_sub).intervalIntegrable
  have hvy_int : IntervalIntegrable (fun z ↦ partialY v x₀ y₀ z t₀) volume
      (-h x₀ y₀) (xi x₀ y₀ t₀) :=
    ((hvy_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦
      ⟨hy₀_mem, hz⟩).mono hcol_sub).intervalIntegrable
  have hftc : (∫ z in -h x₀ y₀..xi x₀ y₀ t₀, partialZ w x₀ y₀ z t₀) =
      w x₀ y₀ (xi x₀ y₀ t₀) t₀ - w x₀ y₀ (-h x₀ y₀) t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ (hw_z z hz).hasDerivAt) hwz_int
  have hadd₁ := intervalIntegral.integral_add (hux_int.add hvy_int) hwz_int
  have hadd₂ := intervalIntegral.integral_add hux_int hvy_int
  rw [hUx, hVy, hadd₁, hadd₂, hftc]; ring

/-- **Exact Moving-Boundary Derivation of Depth-Integrated Continuity**: if $(u, v)$ and their
horizontal derivatives $(\partial_x u, \partial_y v)$ satisfy compact-slab $C^1$ regularity on
$[x_1, x_2] \times [z_1, z_2]$ and $[y_1, y_2] \times [z_1, z_2]$ around an interior horizontal
point $(x_0, y_0) \in (x_1, x_2) \times (y_1, y_2)$ with $-h$ and $\xi$ valued in $[z_1, z_2]$, $w$
is differentiable in $z$ along the column between $-h(x_0, y_0)$ and $\xi(x_0, y_0, t_0)$, and
$(u, v, w, h, \xi)$ satisfies 3D continuity along the column together with the bottom and
free-surface kinematic boundary conditions at $(x_0, y_0, t_0)$, then the depth-integrated
continuity equation `IsDepthIntegratedContinuityAt h xi u v x₀ y₀ t₀` holds. -/
theorem isDepthIntegratedContinuityAt_of_continuity3D {h : ℝ → ℝ → ℝ} {xi : ℝ → ℝ → ℝ → ℝ}
    {u v w : ℝ → ℝ → ℝ → ℝ → ℝ} {x₁ x₂ y₁ y₂ z₁ z₂ x₀ y₀ t₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo x₁ x₂) (hy₀ : y₀ ∈ Ioo y₁ y₂)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialX u p.1 y₀ p.2 t₀) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hu_x : ∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun x' ↦ u x' y₀ z t₀) x)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hvy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialY v x₀ p.1 p.2 t₀) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hv_y : ∀ y ∈ Icc y₁ y₂, ∀ z ∈ Icc z₁ z₂, DifferentiableAt ℝ (fun y' ↦ v x₀ y' z t₀) y)
    (hw_z : ∀ z ∈ uIcc (-h x₀ y₀) (xi x₀ y₀ t₀), DifferentiableAt ℝ (fun z' ↦ w x₀ y₀ z' t₀) z)
    (hh_x_mem : ∀ x ∈ Icc x₁ x₂, -h x y₀ ∈ Icc z₁ z₂)
    (hxi_x_mem : ∀ x ∈ Icc x₁ x₂, xi x y₀ t₀ ∈ Icc z₁ z₂)
    (hh_y_mem : ∀ y ∈ Icc y₁ y₂, -h x₀ y ∈ Icc z₁ z₂)
    (hxi_y_mem : ∀ y ∈ Icc y₁ y₂, xi x₀ y t₀ ∈ Icc z₁ z₂)
    (hh_x : DifferentiableAt ℝ (fun x ↦ h x y₀) x₀) (hh_y : DifferentiableAt ℝ (fun y ↦ h x₀ y) y₀)
    (hxi_x : DifferentiableAt ℝ (fun x ↦ xi x y₀ t₀) x₀)
    (hxi_y : DifferentiableAt ℝ (fun y ↦ xi x₀ y t₀) y₀)
    (hcont3D : ∀ z ∈ uIcc (-h x₀ y₀) (xi x₀ y₀ t₀), IsContinuity3DAt u v w x₀ y₀ z t₀)
    (hbotBC : IsBottomKinematicBCAt h u v w x₀ y₀ t₀)
    (hsurfBC : IsSurfaceKinematicBCAt xi u v w x₀ y₀ t₀) :
    IsDepthIntegratedContinuityAt h xi u v x₀ y₀ t₀ := by
  have hx₀_mem : x₀ ∈ Icc x₁ x₂ := Ioo_subset_Icc_self hx₀
  have hy₀_mem : y₀ ∈ Icc y₁ y₂ := Ioo_subset_Icc_self hy₀
  have hcol_sub : uIcc (-h x₀ y₀) (xi x₀ y₀ t₀) ⊆ Icc z₁ z₂ :=
    uIcc_subset_Icc (hh_x_mem x₀ hx₀_mem) (hxi_x_mem x₀ hx₀_mem)
  have hux_col : ContinuousOn (fun z ↦ partialX u x₀ y₀ z t₀) (uIcc (-h x₀ y₀) (xi x₀ y₀ t₀)) :=
    (hux_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨hx₀_mem, hz⟩).mono
      hcol_sub
  have hvy_col : ContinuousOn (fun z ↦ partialY v x₀ y₀ z t₀) (uIcc (-h x₀ y₀) (xi x₀ y₀ t₀)) :=
    (hvy_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨hy₀_mem, hz⟩).mono
      hcol_sub
  have hwz_col : ContinuousOn (fun z ↦ partialZ w x₀ y₀ z t₀) (uIcc (-h x₀ y₀) (xi x₀ y₀ t₀)) :=
    (hux_col.add hvy_col).neg.congr fun z hz ↦ by
      dsimp only [Pi.neg_apply, Pi.add_apply]
      linarith [(isContinuity3DAt_iff u v w x₀ y₀ z t₀).mp (hcont3D z hz)]
  rw [isDepthIntegratedContinuityAt_iff, depthIntegratedContinuity_residual_eq hx₀ hy₀
    hu_cont hux_cont hu_x hv_cont hvy_cont hv_y hw_z hwz_col.intervalIntegrable
    hh_x_mem hxi_x_mem hh_y_mem hxi_y_mem hh_x hh_y hxi_x hxi_y]
  have hint_zero : (∫ z in -h x₀ y₀..xi x₀ y₀ t₀,
      (partialX u x₀ y₀ z t₀ + partialY v x₀ y₀ z t₀ + partialZ w x₀ y₀ z t₀)) = 0 := by
    rw [intervalIntegral.integral_congr fun z hz ↦
      (isContinuity3DAt_iff u v w x₀ y₀ z t₀).mp (hcont3D z hz)]
    exact intervalIntegral.integral_zero
  rw [hint_zero]
  linarith [(isBottomKinematicBCAt_iff h u v w x₀ y₀ t₀).mp hbotBC,
    (isSurfaceKinematicBCAt_iff xi u v w x₀ y₀ t₀).mp hsurfBC]

/-- Regional version of `isDepthIntegratedContinuityAt_of_continuity3D` establishing
`IsDepthIntegratedContinuityOn` throughout $(x_1, x_2) \times (y_1, y_2) \times T$. -/
theorem isDepthIntegratedContinuityOn_of_continuity3DOn {h : ℝ → ℝ → ℝ} {xi : ℝ → ℝ → ℝ → ℝ}
    {u v w : ℝ → ℝ → ℝ → ℝ → ℝ} {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ} {T : Set ℝ}
    (hu_cont : ∀ y ∈ Ioo y₁ y₂, ∀ t ∈ T,
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 y p.2 t) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hux_cont : ∀ y ∈ Ioo y₁ y₂, ∀ t ∈ T,
      ContinuousOn (fun p : ℝ × ℝ ↦ partialX u p.1 y p.2 t) (Icc x₁ x₂ ×ˢ Icc z₁ z₂))
    (hu_x : ∀ x ∈ Icc x₁ x₂, ∀ y ∈ Ioo y₁ y₂, ∀ z ∈ Icc z₁ z₂, ∀ t ∈ T,
      DifferentiableAt ℝ (fun x' ↦ u x' y z t) x)
    (hv_cont : ∀ x ∈ Ioo x₁ x₂, ∀ t ∈ T,
      ContinuousOn (fun p : ℝ × ℝ ↦ v x p.1 p.2 t) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hvy_cont : ∀ x ∈ Ioo x₁ x₂, ∀ t ∈ T,
      ContinuousOn (fun p : ℝ × ℝ ↦ partialY v x p.1 p.2 t) (Icc y₁ y₂ ×ˢ Icc z₁ z₂))
    (hv_y : ∀ x ∈ Ioo x₁ x₂, ∀ y ∈ Icc y₁ y₂, ∀ z ∈ Icc z₁ z₂, ∀ t ∈ T,
      DifferentiableAt ℝ (fun y' ↦ v x y' z t) y)
    (hw_z : ∀ x ∈ Ioo x₁ x₂, ∀ y ∈ Ioo y₁ y₂, ∀ z ∈ Icc z₁ z₂, ∀ t ∈ T,
      DifferentiableAt ℝ (fun z' ↦ w x y z' t) z)
    (hh_mem : ∀ x ∈ Icc x₁ x₂, ∀ y ∈ Icc y₁ y₂, -h x y ∈ Icc z₁ z₂)
    (hxi_mem : ∀ x ∈ Icc x₁ x₂, ∀ y ∈ Icc y₁ y₂, ∀ t ∈ T, xi x y t ∈ Icc z₁ z₂)
    (hh_x : ∀ x ∈ Ioo x₁ x₂, ∀ y ∈ Ioo y₁ y₂, DifferentiableAt ℝ (fun x' ↦ h x' y) x)
    (hh_y : ∀ x ∈ Ioo x₁ x₂, ∀ y ∈ Ioo y₁ y₂, DifferentiableAt ℝ (fun y' ↦ h x y') y)
    (hxi_x : ∀ x ∈ Ioo x₁ x₂, ∀ y ∈ Ioo y₁ y₂, ∀ t ∈ T, DifferentiableAt ℝ (fun x' ↦ xi x' y t) x)
    (hxi_y : ∀ x ∈ Ioo x₁ x₂, ∀ y ∈ Ioo y₁ y₂, ∀ t ∈ T, DifferentiableAt ℝ (fun y' ↦ xi x y' t) y)
    (hcont3D : IsContinuity3DOn u v w (Icc x₁ x₂ ×ˢ Icc y₁ y₂ ×ˢ Icc z₁ z₂ ×ˢ T))
    (hbotBC : IsBottomKinematicBCOn h u v w (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂ ×ˢ T))
    (hsurfBC : IsSurfaceKinematicBCOn xi u v w (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂ ×ˢ T)) :
    IsDepthIntegratedContinuityOn h xi u v (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂ ×ˢ T) := by
  rintro x₀ y₀ t₀ ⟨hx₀, hy₀, ht₀⟩
  have hx₀_Icc : x₀ ∈ Icc x₁ x₂ := Ioo_subset_Icc_self hx₀
  have hy₀_Icc : y₀ ∈ Icc y₁ y₂ := Ioo_subset_Icc_self hy₀
  have hcol : uIcc (-h x₀ y₀) (xi x₀ y₀ t₀) ⊆ Icc z₁ z₂ :=
    uIcc_subset_Icc (hh_mem x₀ hx₀_Icc y₀ hy₀_Icc) (hxi_mem x₀ hx₀_Icc y₀ hy₀_Icc t₀ ht₀)
  exact isDepthIntegratedContinuityAt_of_continuity3D hx₀ hy₀
    (hu_cont y₀ hy₀ t₀ ht₀) (hux_cont y₀ hy₀ t₀ ht₀)
    (fun x hx z hz ↦ hu_x x hx y₀ hy₀ z hz t₀ ht₀)
    (hv_cont x₀ hx₀ t₀ ht₀) (hvy_cont x₀ hx₀ t₀ ht₀)
    (fun y hy z hz ↦ hv_y x₀ hx₀ y hy z hz t₀ ht₀)
    (fun z hz ↦ hw_z x₀ hx₀ y₀ hy₀ z (hcol hz) t₀ ht₀)
    (fun x hx ↦ hh_mem x hx y₀ hy₀_Icc) (fun x hx ↦ hxi_mem x hx y₀ hy₀_Icc t₀ ht₀)
    (fun y hy ↦ hh_mem x₀ hx₀_Icc y hy) (fun y hy ↦ hxi_mem x₀ hx₀_Icc y hy t₀ ht₀)
    (hh_x x₀ hx₀ y₀ hy₀) (hh_y x₀ hx₀ y₀ hy₀)
    (hxi_x x₀ hx₀ y₀ hy₀ t₀ ht₀) (hxi_y x₀ hx₀ y₀ hy₀ t₀ ht₀)
    (fun z hz ↦ hcont3D x₀ y₀ z t₀ ⟨hx₀_Icc, hy₀_Icc, hcol hz, ht₀⟩)
    (hbotBC x₀ y₀ t₀ ⟨hx₀, hy₀, ht₀⟩) (hsurfBC x₀ y₀ t₀ ⟨hx₀, hy₀, ht₀⟩)

end KinematicAndDepthIntegratedContinuity

/-! ### Dynamic Shear-Stress Boundary Conditions and Chezy Quadratic Bed Friction -/

section DynamicBoundaryAndChezyFriction

/-- Free-surface wind shear-stress dynamic boundary condition at $z = \xi(x, y, t)$. -/
def IsSurfaceDynamicBCAt (nu : ℝ) (xi tauWx tauWy : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  nu * partialZ u x y (xi x y t) t = tauWx x y t ∧
    nu * partialZ v x y (xi x y t) t = tauWy x y t

/-- Regional free-surface wind shear-stress dynamic boundary condition on
$S \subseteq \mathbb{R}^3$. -/
def IsSurfaceDynamicBCOn (nu : ℝ) (xi tauWx tauWy : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y t, (x, y, t) ∈ S → IsSurfaceDynamicBCAt nu xi tauWx tauWy u v x y t

/-- Impermeable-bottom bed shear-stress dynamic boundary condition at $z = -h(x, y)$. -/
def IsBottomDynamicBCAt (nu : ℝ) (h : ℝ → ℝ → ℝ) (tauBx tauBy : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  nu * partialZ u x y (-h x y) t = tauBx x y t ∧
    nu * partialZ v x y (-h x y) t = tauBy x y t

/-- Regional impermeable-bottom bed shear-stress dynamic boundary condition on
$S \subseteq \mathbb{R}^3$. -/
def IsBottomDynamicBCOn (nu : ℝ) (h : ℝ → ℝ → ℝ) (tauBx tauBy : ℝ → ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y t, (x, y, t) ∈ S → IsBottomDynamicBCAt nu h tauBx tauBy u v x y t

/-- Chezy quadratic bed shear-stress $x$-component
$\tau_{bx} = \frac{g \sqrt{u^2 + v^2}}{C^2} u$. -/
noncomputable def chezyBedShearX (g C u v : ℝ) : ℝ := g * √(u ^ 2 + v ^ 2) / C ^ 2 * u

/-- Chezy quadratic bed shear-stress $y$-component
$\tau_{by} = \frac{g \sqrt{u^2 + v^2}}{C^2} v$. -/
noncomputable def chezyBedShearY (g C u v : ℝ) : ℝ := g * √(u ^ 2 + v ^ 2) / C ^ 2 * v

section DynamicBCDefs

variable (nu : ℝ) (h : ℝ → ℝ → ℝ) (xi tauWx tauWy tauBx tauBy : ℝ → ℝ → ℝ → ℝ)
  (u v : ℝ → ℝ → ℝ → ℝ → ℝ)

theorem isSurfaceDynamicBCAt_def (x y t : ℝ) :
    IsSurfaceDynamicBCAt nu xi tauWx tauWy u v x y t =
      (nu * partialZ u x y (xi x y t) t = tauWx x y t ∧
        nu * partialZ v x y (xi x y t) t = tauWy x y t) := by rfl

@[simp, grind =] theorem isSurfaceDynamicBCAt_iff (x y t : ℝ) :
    IsSurfaceDynamicBCAt nu xi tauWx tauWy u v x y t ↔
      nu * partialZ u x y (xi x y t) t = tauWx x y t ∧
        nu * partialZ v x y (xi x y t) t = tauWy x y t := Iff.rfl

theorem isSurfaceDynamicBCOn_def (S : Set (ℝ × ℝ × ℝ)) :
    IsSurfaceDynamicBCOn nu xi tauWx tauWy u v S =
      ∀ x y t, (x, y, t) ∈ S → IsSurfaceDynamicBCAt nu xi tauWx tauWy u v x y t := by rfl

@[simp, grind =] theorem isSurfaceDynamicBCOn_iff (S : Set (ℝ × ℝ × ℝ)) :
    IsSurfaceDynamicBCOn nu xi tauWx tauWy u v S ↔
      ∀ x y t, (x, y, t) ∈ S → IsSurfaceDynamicBCAt nu xi tauWx tauWy u v x y t := Iff.rfl

theorem isBottomDynamicBCAt_def (x y t : ℝ) :
    IsBottomDynamicBCAt nu h tauBx tauBy u v x y t =
      (nu * partialZ u x y (-h x y) t = tauBx x y t ∧
        nu * partialZ v x y (-h x y) t = tauBy x y t) := by rfl

@[simp, grind =] theorem isBottomDynamicBCAt_iff (x y t : ℝ) :
    IsBottomDynamicBCAt nu h tauBx tauBy u v x y t ↔
      nu * partialZ u x y (-h x y) t = tauBx x y t ∧
        nu * partialZ v x y (-h x y) t = tauBy x y t := Iff.rfl

theorem isBottomDynamicBCOn_def (S : Set (ℝ × ℝ × ℝ)) :
    IsBottomDynamicBCOn nu h tauBx tauBy u v S =
      ∀ x y t, (x, y, t) ∈ S → IsBottomDynamicBCAt nu h tauBx tauBy u v x y t := by rfl

@[simp, grind =] theorem isBottomDynamicBCOn_iff (S : Set (ℝ × ℝ × ℝ)) :
    IsBottomDynamicBCOn nu h tauBx tauBy u v S ↔
      ∀ x y t, (x, y, t) ∈ S → IsBottomDynamicBCAt nu h tauBx tauBy u v x y t := Iff.rfl

end DynamicBCDefs

/-- Vertical integration of constant-viscosity eddy diffusion yields the net wind-minus-bed shear
stresses $(\tau_{wx} - \tau_{bx}, \tau_{wy} - \tau_{by})$. -/
theorem integral_vertDiffusion_const_eq_shear_sub {nu : ℝ} {h : ℝ → ℝ → ℝ}
    {xi tauWx tauWy tauBx tauBy : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu_zz_diff : ∀ z ∈ uIcc (-h x y) (xi x y t),
      DifferentiableAt ℝ (fun z' ↦ partialZ u x y z' t) z)
    (hu_zz_int : IntervalIntegrable (fun z ↦ partialZ (partialZ u) x y z t) volume
      (-h x y) (xi x y t))
    (hv_zz_diff : ∀ z ∈ uIcc (-h x y) (xi x y t),
      DifferentiableAt ℝ (fun z' ↦ partialZ v x y z' t) z)
    (hv_zz_int : IntervalIntegrable (fun z ↦ partialZ (partialZ v) x y z t) volume
      (-h x y) (xi x y t))
    (hsurf : IsSurfaceDynamicBCAt nu xi tauWx tauWy u v x y t)
    (hbot : IsBottomDynamicBCAt nu h tauBx tauBy u v x y t) :
    (∫ z in -h x y..xi x y t, vertDiffusion (fun _ _ _ _ ↦ nu) u x y z t) =
        tauWx x y t - tauBx x y t ∧
      (∫ z in -h x y..xi x y t, vertDiffusion (fun _ _ _ _ ↦ nu) v x y z t) =
        tauWy x y t - tauBy x y t := by
  rcases (isSurfaceDynamicBCAt_iff nu xi tauWx tauWy u v x y t).mp hsurf with ⟨hsu, hsv⟩
  rcases (isBottomDynamicBCAt_iff nu h tauBx tauBy u v x y t).mp hbot with ⟨hbu, hbv⟩
  have hftc_u : (∫ z in -h x y..xi x y t, partialZ (partialZ u) x y z t) =
      partialZ u x y (xi x y t) t - partialZ u x y (-h x y) t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ (hu_zz_diff z hz).hasDerivAt)
      hu_zz_int
  have hftc_v : (∫ z in -h x y..xi x y t, partialZ (partialZ v) x y z t) =
      partialZ v x y (xi x y t) t - partialZ v x y (-h x y) t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ (hv_zz_diff z hz).hasDerivAt)
      hv_zz_int
  refine ⟨?_, ?_⟩
  · simp only [vertDiffusion_const, intervalIntegral.integral_const_mul, hftc_u]; linarith
  · simp only [vertDiffusion_const, intervalIntegral.integral_const_mul, hftc_v]; linarith

theorem chezyBedShearX_def (g C u v : ℝ) :
    chezyBedShearX g C u v = g * √(u ^ 2 + v ^ 2) / C ^ 2 * u := by rfl

@[simp, grind =] theorem chezyBedShearX_apply (g C u v : ℝ) :
    chezyBedShearX g C u v = g * √(u ^ 2 + v ^ 2) / C ^ 2 * u := by rfl

theorem chezyBedShearY_def (g C u v : ℝ) :
    chezyBedShearY g C u v = g * √(u ^ 2 + v ^ 2) / C ^ 2 * v := by rfl

@[simp, grind =] theorem chezyBedShearY_apply (g C u v : ℝ) :
    chezyBedShearY g C u v = g * √(u ^ 2 + v ^ 2) / C ^ 2 * v := by rfl

/-- Exact algebraic formula for the quadratic Chezy bed frictional power dissipation
$u \tau_{bx} + v \tau_{by} = \frac{g (u^2 + v^2)^{3/2}}{C^2}$. -/
theorem chezyBedShear_dissipation_eq (g C u v : ℝ) :
    u * chezyBedShearX g C u v + v * chezyBedShearY g C u v =
      g * √(u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) / C ^ 2 := by
  simp only [chezyBedShearX_apply, chezyBedShearY_apply]; ring

/-- Nonnegativity of Chezy bed frictional energy dissipation for $0 \le g$. -/
theorem chezyBedShear_dissipation_nonneg {g : ℝ} (hg : 0 ≤ g) (C u v : ℝ) :
    0 ≤ u * chezyBedShearX g C u v + v * chezyBedShearY g C u v := by
  rw [chezyBedShear_dissipation_eq]; positivity

/-- Strict positivity of Chezy bed frictional energy dissipation when $0 < g$, $C \ne 0$, and the
near-bed horizontal velocity $(u, v)$ is non-zero. -/
theorem chezyBedShear_dissipation_pos {g C u v : ℝ} (hg : 0 < g) (hC : C ≠ 0)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < u * chezyBedShearX g C u v + v * chezyBedShearY g C u v := by
  rw [chezyBedShear_dissipation_eq]
  have hsq : 0 < u ^ 2 + v ^ 2 := by rcases huv with hu | hv <;> positivity
  have hsqrt : 0 < √(u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr hsq
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  positivity

/-- Euclidean norm identity for the Chezy bed shear-stress vector: for $0 \le g$ and $C \ne 0$,
$\sqrt{\tau_{bx}^2 + \tau_{by}^2} = \frac{g (u^2 + v^2)}{C^2}$. -/
theorem chezyBedShear_norm_eq {g C : ℝ} (hg : 0 ≤ g) (hC : C ≠ 0) (u v : ℝ) :
    √(chezyBedShearX g C u v ^ 2 + chezyBedShearY g C u v ^ 2) =
      g * (u ^ 2 + v ^ 2) / C ^ 2 := by
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  have hsum_nonneg : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hsq : chezyBedShearX g C u v ^ 2 + chezyBedShearY g C u v ^ 2 =
      (g * (u ^ 2 + v ^ 2) / C ^ 2) ^ 2 := by
    simp only [chezyBedShearX_apply, chezyBedShearY_apply]
    calc (g * √(u ^ 2 + v ^ 2) / C ^ 2 * u) ^ 2 + (g * √(u ^ 2 + v ^ 2) / C ^ 2 * v) ^ 2
        = (g / C ^ 2) ^ 2 * (√(u ^ 2 + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2)) := by ring
      _ = (g / C ^ 2) ^ 2 * ((u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2)) := by rw [Real.sq_sqrt hsum_nonneg]
      _ = (g * (u ^ 2 + v ^ 2) / C ^ 2) ^ 2 := by ring
  rw [hsq]
  exact Real.sqrt_sq (div_nonneg (mul_nonneg hg hsum_nonneg) hC2.le)

/-- Oddness of the $x$-component of Chezy bed shear stress under horizontal velocity reversal. -/
theorem chezyBedShearX_neg (g C u v : ℝ) :
    chezyBedShearX g C (-u) (-v) = -chezyBedShearX g C u v := by
  simp only [chezyBedShearX_apply]
  have h : (-u) ^ 2 + (-v) ^ 2 = u ^ 2 + v ^ 2 := by ring
  rw [h]; ring

/-- Oddness of the $y$-component of Chezy bed shear stress under horizontal velocity reversal. -/
theorem chezyBedShearY_neg (g C u v : ℝ) :
    chezyBedShearY g C (-u) (-v) = -chezyBedShearY g C u v := by
  simp only [chezyBedShearY_apply]
  have h : (-u) ^ 2 + (-v) ^ 2 = u ^ 2 + v ^ 2 := by ring
  rw [h]; ring

end DynamicBoundaryAndChezyFriction

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Sloping positive-depth bathymetry $h(x, y) = 4 + y$ ($h \in [3, 5] > 0$ on $[-1, 1]^2$). -/
@[expose] def slopingBathymetry (_ y : ℝ) : ℝ := 4 + y

/-- Elevated free-surface field $\xi(x, y, t) = 1$, strictly above $-h(x, y)$ on $[-1, 1]^2$. -/
@[expose] def slopingFreeSurface (_ _ _ : ℝ) : ℝ := 1

/-- Unsteady, horizontally and vertically sheared along-isobath $x$-velocity field
$u(x, y, z, t) = \left(17 + \frac{4 g}{\nu_z C^2}\right) + y^2 +
\left(\frac{g}{\nu_z C^2} + 8\right) z + z^2 + (2 \nu_h + 2 \nu_z) t$. -/
@[expose] noncomputable def shearedUnsteadyU (g nuH nuZ C : ℝ) (_ y z t : ℝ) : ℝ :=
  (1 + 4 * (g / (nuZ * C ^ 2) + 8) - 16) + y ^ 2 +
    (g / (nuZ * C ^ 2) + 8) * z + z ^ 2 + (2 * nuH + 2 * nuZ) * t

/-- Prescribed $x$-wind stress $\tau_{wx} = \nu_z (\frac{g}{\nu_z C^2} + 10)$ at $z = \xi = 1$. -/
@[expose] noncomputable def shearedWindStressX (g nuZ C : ℝ) (_ _ _ : ℝ) : ℝ :=
  nuZ * (g / (nuZ * C ^ 2) + 10)

/-- Bed shear stress $\tau_{bx}(x, y, t) = \nu_z (\frac{g}{\nu_z C^2} - 2 y)$ at $z = -(4 + y)$. -/
@[expose] noncomputable def shearedBedStressX (g nuZ C : ℝ) (_ y _ : ℝ) : ℝ :=
  nuZ * (g / (nuZ * C ^ 2) - 2 * y)

private lemma partialXX_of_indep_x (f : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialX (partialX fun _ y' z' t' ↦ f y' z' t') x y z t = 0 := by
  have heq : partialX (fun _ y' z' t' ↦ f y' z' t') = fun _ _ _ _ ↦ 0 := by ext; simp
  rw [heq]; simp

private lemma partialYY_of_indep_y (f : ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    partialY (partialY fun x' _ z' t' ↦ f x' z' t') x y z t = 0 := by
  have heq : partialY (fun x' _ z' t' ↦ f x' z' t') = fun _ _ _ _ ↦ 0 := by ext; simp
  rw [heq]; simp

private lemma partialYY_shearedUnsteadyU (g nuH nuZ C x y z t : ℝ) :
    partialY (partialY (shearedUnsteadyU g nuH nuZ C)) x y z t = 2 := by
  have hpy : partialY (shearedUnsteadyU g nuH nuZ C) = fun _ y' _ _ ↦ 2 * y' := by
    ext x' y' z' t'
    have hd : HasDerivAt (fun y'' : ℝ ↦ shearedUnsteadyU g nuH nuZ C x' y'' z' t')
        (2 * y') y' := by
      dsimp [shearedUnsteadyU]
      exact (((((hasDerivAt_pow 2 y').const_add _).add_const _).add_const _).add_const
        _).congr_deriv (by ring)
    exact hd.deriv
  rw [hpy]; simp

private lemma partialZ_shearedUnsteadyU (g nuH nuZ C x y z t : ℝ) :
    partialZ (shearedUnsteadyU g nuH nuZ C) x y z t = (g / (nuZ * C ^ 2) + 8) + 2 * z := by
  have hd : HasDerivAt (fun z' : ℝ ↦ shearedUnsteadyU g nuH nuZ C x y z' t)
      ((g / (nuZ * C ^ 2) + 8) + 2 * z) z := by
    dsimp [shearedUnsteadyU]
    exact (((((hasDerivAt_id z).const_mul _).const_add _).add (hasDerivAt_pow 2 z)).add_const
      _).congr_deriv (by ring)
  exact hd.deriv

private lemma partialZZ_shearedUnsteadyU (g nuH nuZ C x y z t : ℝ) :
    partialZ (partialZ (shearedUnsteadyU g nuH nuZ C)) x y z t = 2 := by
  have heq : partialZ (shearedUnsteadyU g nuH nuZ C) =
      fun _ _ z' _ ↦ 2 * z' + (g / (nuZ * C ^ 2) + 8) := by
    ext x' y' z' t'; rw [partialZ_shearedUnsteadyU]; ring
  rw [heq, partialZ_affine]

private lemma partialT_shearedUnsteadyU (g nuH nuZ C x y z t : ℝ) :
    partialT (shearedUnsteadyU g nuH nuZ C) x y z t = 2 * nuH + 2 * nuZ := by
  have hd : HasDerivAt (fun t' : ℝ ↦ shearedUnsteadyU g nuH nuZ C x y z t')
      (2 * nuH + 2 * nuZ) t := by
    dsimp [shearedUnsteadyU]
    exact (((hasDerivAt_id t).const_mul (2 * nuH + 2 * nuZ)).const_add _).congr_deriv (by ring)
  exact hd.deriv

/-- **Joint Non-Vacuity Theorem (Unsteady Depth-Sheared Flow on a Sloping Positive-Depth Basin)**:
for arbitrary strictly positive physical parameters $0 < g$, $0 < \nu_h$, $0 < \nu_z$, and $0 < C$,
the unsteady depth-sheared velocity field `(shearedUnsteadyU g nuH nuZ C, 0, 0)` over
`slopingBathymetry` and `slopingFreeSurface` has strictly positive water depth on $[-1, 1]^2$,
positive bottom slip velocity, strictly positive unsteady acceleration, horizontal viscous forcing,
and Chezy bed frictional dissipation, non-zero bed slope, satisfies all governing PDEs and
kinematic/dynamic boundary conditions throughout $\mathbb{R}^4$, matches Chezy's quadratic
bed-shear law at $(0, 0, 0)$, and satisfies every compact-slab hypothesis of
`isDepthIntegratedContinuityAt_of_continuity3D` on $[-1, 1]^2 \times [-6, 2]$. -/
theorem isDepthIntegratedContinuityAt_shearedUnsteady {g nuH nuZ C : ℝ}
    (hg : 0 < g) (hnuH : 0 < nuH) (hnuZ : 0 < nuZ) (hC : 0 < C) :
    let u := shearedUnsteadyU g nuH nuZ C
    let v : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
    let w : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, 0 < slopingBathymetry x y ∧
      -slopingBathymetry x y < slopingFreeSurface x y 0) ∧
    u 0 0 (-slopingBathymetry 0 0) 0 = 1 ∧
    0 < partialT u 0 0 0 0 ∧ 0 < nuH * horizLaplacian u 0 0 0 0 ∧
    depthPartialY slopingBathymetry 0 0 = 1 ∧
    (∀ x y z t, IsXMomentumAt g nuH 0 (fun _ _ _ _ ↦ nuZ) u v w slopingFreeSurface x y z t) ∧
    (∀ x y z t, IsYMomentumAt g nuH 0 (fun _ _ _ _ ↦ nuZ) u v w slopingFreeSurface x y z t) ∧
    (∀ x y z t, IsContinuity3DAt u v w x y z t) ∧
    (∀ x y t, IsBottomKinematicBCAt slopingBathymetry u v w x y t) ∧
    (∀ x y t, IsSurfaceKinematicBCAt slopingFreeSurface u v w x y t) ∧
    (∀ x y t, IsSurfaceDynamicBCAt nuZ slopingFreeSurface
      (shearedWindStressX g nuZ C) (fun _ _ _ ↦ 0) u v x y t) ∧
    (∀ x y t, IsBottomDynamicBCAt nuZ slopingBathymetry
      (shearedBedStressX g nuZ C) (fun _ _ _ ↦ 0) u v x y t) ∧
    shearedBedStressX g nuZ C 0 0 0 =
      chezyBedShearX g C (u 0 0 (-slopingBathymetry 0 0) 0) (v 0 0 (-slopingBathymetry 0 0) 0) ∧
    0 < u 0 0 (-slopingBathymetry 0 0) 0 *
      chezyBedShearX g C (u 0 0 (-slopingBathymetry 0 0) 0) (v 0 0 (-slopingBathymetry 0 0) 0) +
      v 0 0 (-slopingBathymetry 0 0) 0 *
      chezyBedShearY g C (u 0 0 (-slopingBathymetry 0 0) 0) (v 0 0 (-slopingBathymetry 0 0) 0) ∧
    IsDepthIntegratedContinuityAt slopingBathymetry slopingFreeSurface u v 0 0 0 := by
  have hnuZ_ne : nuZ ≠ 0 := hnuZ.ne'
  have hC_ne : C ≠ 0 := hC.ne'
  have hpx_u : ∀ x y z t, partialX (shearedUnsteadyU g nuH nuZ C) x y z t = 0 := fun x y z t ↦
    partialX_of_indep (fun y' z' t' ↦ shearedUnsteadyU g nuH nuZ C 0 y' z' t') x y z t
  have hpxx_u : ∀ x y z t, partialX (partialX (shearedUnsteadyU g nuH nuZ C)) x y z t = 0 :=
    fun x y z t ↦ partialXX_of_indep_x
      (fun y' z' t' ↦ shearedUnsteadyU g nuH nuZ C 0 y' z' t') x y z t
  have hdpx_h : ∀ x y, depthPartialX slopingBathymetry x y = 0 := fun x y ↦
    depthPartialX_of_indep (fun y' ↦ 4 + y') x y
  have hdpy_h : ∀ x y, depthPartialY slopingBathymetry x y = 1 := fun x y ↦ by
    have heq : slopingBathymetry = fun _ y' ↦ 1 * y' + 4 := by
      ext _ y'; simp [slopingBathymetry]; ring
    rw [heq, depthPartialY_affine]
  have hspx_xi : ∀ x y t, surfPartialX slopingFreeSurface x y t = 0 := fun x y t ↦
    surfPartialX_of_indep (fun _ _ ↦ 1) x y t
  have hspy_xi : ∀ x y t, surfPartialY slopingFreeSurface x y t = 0 := fun x y t ↦
    surfPartialY_of_indep (fun _ _ ↦ 1) x y t
  have hspt_xi : ∀ x y t, surfPartialT slopingFreeSurface x y t = 0 := fun x y t ↦
    surfPartialT_of_indep (fun _ _ ↦ 1) x y t
  have hub : shearedUnsteadyU g nuH nuZ C 0 0 (-slopingBathymetry 0 0) 0 = 1 := by
    simp only [shearedUnsteadyU, slopingBathymetry]; ring
  refine ⟨?_, hub, ?_, ?_, hdpy_h 0 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ y hy; simp only [slopingBathymetry, slopingFreeSurface]
    exact ⟨by linarith [hy.1], by linarith [hy.1]⟩
  · rw [partialT_shearedUnsteadyU]; positivity
  · rw [horizLaplacian_apply, hpxx_u, partialYY_shearedUnsteadyU]; positivity
  · intro x y z t
    rw [isXMomentumAt_iff, partialT_shearedUnsteadyU, hpx_u, hpxx_u, partialYY_shearedUnsteadyU,
      vertDiffusion_const, partialZZ_shearedUnsteadyU, hspx_xi]; ring
  · intro x y z t; simp [hspy_xi, partialXX_zero_field, partialYY_zero_field]
  · intro x y z t; simp [hpx_u]
  · intro x y t; simp [hdpx_h]
  · intro x y t; simp [hspx_xi, hspy_xi, hspt_xi]
  · intro x y t; rw [isSurfaceDynamicBCAt_iff, partialZ_shearedUnsteadyU]
    exact ⟨by simp only [slopingFreeSurface, shearedWindStressX]; ring, by simp⟩
  · intro x y t; rw [isBottomDynamicBCAt_iff, partialZ_shearedUnsteadyU]
    exact ⟨by simp only [slopingBathymetry, shearedBedStressX]; ring, by simp⟩
  · dsimp only; rw [hub, chezyBedShearX_apply]; simp only [shearedBedStressX]
    norm_num; field_simp [hnuZ_ne, hC_ne]
  · dsimp only; exact chezyBedShear_dissipation_pos hg hC_ne (Or.inl (by rw [hub]; norm_num))
  · apply isDepthIntegratedContinuityAt_of_continuity3D (x₁ := -1) (x₂ := 1)
      (y₁ := -1) (y₂ := 1) (z₁ := -6) (z₂ := 2) (w := fun _ _ _ _ ↦ 0)
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · dsimp [shearedUnsteadyU]; fun_prop
    · have heq : (fun p : ℝ × ℝ ↦ partialX (shearedUnsteadyU g nuH nuZ C) p.1 0 p.2 0) =
          fun _ ↦ 0 := by ext p; exact hpx_u p.1 0 p.2 0
      rw [heq]; exact continuousOn_const
    · intro x _ z _; exact differentiableAt_const _
    · exact continuousOn_const
    · have heq : (fun p : ℝ × ℝ ↦ partialY (fun _ _ _ _ ↦ (0 : ℝ)) 0 p.1 p.2 0) = fun _ ↦ 0 := by
        ext p; simp
      rw [heq]; exact continuousOn_const
    · intro y _ z _; exact differentiableAt_const _
    · intro z _; exact differentiableAt_const _
    · intro x _; simp only [slopingBathymetry, mem_Icc]; norm_num
    · intro x _; simp only [slopingFreeSurface, mem_Icc]; norm_num
    · intro y hy; simp only [slopingBathymetry, mem_Icc]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · intro y _; simp only [slopingFreeSurface, mem_Icc]; norm_num
    · exact differentiableAt_const _
    · dsimp [slopingBathymetry]; exact differentiableAt_id.const_add 4
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · intro z _; simp [hpx_u]
    · simp [hdpx_h]
    · simp [hspx_xi, hspy_xi, hspt_xi]

/-- Steady wind-driven Couette velocity field
$u(x, y, z, t) = u_b + \frac{g u_b^2}{\nu_z C^2} (z + H_0)$ over still-water depth $H_0$. -/
@[expose] noncomputable def couetteVelocityU (g nuZ C H₀ ub : ℝ) (_ _ z _ : ℝ) : ℝ :=
  ub + g * ub ^ 2 / (nuZ * C ^ 2) * (z + H₀)

/-- Global non-vacuity of the full nine-equation system (including global nonlinear Chezy bed
friction): for all $0 < g$, $\nu_h \in \mathbb{R}$, $0 < \nu_z$, $0 < C$, $0 < H_0$, and $0 < u_b$,
`couetteVelocityU g nuZ C H₀ ub` satisfies all PDEs and wind/Chezy boundary conditions everywhere
on $\mathbb{R}^4$ with positive water depth and strictly positive bed frictional dissipation. -/
theorem couetteVelocityU_global_witness {g nuZ C H₀ ub : ℝ}
    (hg : 0 < g) (nuH : ℝ) (hnuZ : 0 < nuZ) (hC : 0 < C) (hH₀ : 0 < H₀)
    (hub : 0 < ub) (x y z t : ℝ) :
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ H₀
    let xi : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let u := couetteVelocityU g nuZ C H₀ ub
    let v : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
    let w : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
    let tauBx : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦
      chezyBedShearX g C (u x' y' (-h x' y') t') (v x' y' (-h x' y') t')
    let tauBy : ℝ → ℝ → ℝ → ℝ := fun x' y' t' ↦
      chezyBedShearY g C (u x' y' (-h x' y') t') (v x' y' (-h x' y') t')
    (-h x y < xi x y t) ∧
      IsXMomentumAt g nuH 0 (fun _ _ _ _ ↦ nuZ) u v w xi x y z t ∧
      IsYMomentumAt g nuH 0 (fun _ _ _ _ ↦ nuZ) u v w xi x y z t ∧
      IsContinuity3DAt u v w x y z t ∧
      IsBottomKinematicBCAt h u v w x y t ∧
      IsSurfaceKinematicBCAt xi u v w x y t ∧
      IsDepthIntegratedContinuityAt h xi u v x y t ∧
      IsSurfaceDynamicBCAt nuZ xi (fun _ _ _ ↦ g * ub ^ 2 / C ^ 2) (fun _ _ _ ↦ 0) u v x y t ∧
      IsBottomDynamicBCAt nuZ h tauBx tauBy u v x y t ∧
      0 < u x y (-h x y) t * tauBx x y t + v x y (-h x y) t * tauBy x y t := by
  have hnuZ_ne : nuZ ≠ 0 := hnuZ.ne'
  have hC_ne : C ≠ 0 := hC.ne'
  have hpz : ∀ x' y' z' t', partialZ (couetteVelocityU g nuZ C H₀ ub) x' y' z' t' =
      g * ub ^ 2 / (nuZ * C ^ 2) := fun x' y' z' t' ↦ by
    have heq : couetteVelocityU g nuZ C H₀ ub = fun _ _ z'' _ ↦
        (g * ub ^ 2 / (nuZ * C ^ 2)) * z'' + (ub + g * ub ^ 2 / (nuZ * C ^ 2) * H₀) := by
      ext _ _ z'' _; simp [couetteVelocityU]; ring
    rw [heq, partialZ_affine]
  have hpzz : ∀ x' y' z' t',
      partialZ (partialZ (couetteVelocityU g nuZ C H₀ ub)) x' y' z' t' = 0 := by
    intro x' y' z' t'
    have heq : partialZ (couetteVelocityU g nuZ C H₀ ub) =
        fun _ _ _ _ ↦ g * ub ^ 2 / (nuZ * C ^ 2) := by ext a b c d; exact hpz a b c d
    rw [heq]; simp
  have hpx : ∀ x' y' z' t', partialX (couetteVelocityU g nuZ C H₀ ub) x' y' z' t' = 0 :=
    fun x' y' z' t' ↦ partialX_of_indep
      (fun y'' z'' t'' ↦ couetteVelocityU g nuZ C H₀ ub 0 y'' z'' t'') x' y' z' t'
  have hpy : ∀ x' y' z' t', partialY (couetteVelocityU g nuZ C H₀ ub) x' y' z' t' = 0 :=
    fun x' y' z' t' ↦ partialY_of_indep
      (fun x'' z'' t'' ↦ couetteVelocityU g nuZ C H₀ ub x'' 0 z'' t'') x' y' z' t'
  have hpt : ∀ x' y' z' t', partialT (couetteVelocityU g nuZ C H₀ ub) x' y' z' t' = 0 :=
    fun x' y' z' t' ↦ partialT_of_indep
      (fun x'' y'' z'' ↦ couetteVelocityU g nuZ C H₀ ub x'' y'' z'' 0) x' y' z' t'
  have hpxx : partialX (partialX (couetteVelocityU g nuZ C H₀ ub)) x y z t = 0 :=
    partialXX_of_indep_x (fun y'' z'' t'' ↦ couetteVelocityU g nuZ C H₀ ub 0 y'' z'' t'') x y z t
  have hpyy : partialY (partialY (couetteVelocityU g nuZ C H₀ ub)) x y z t = 0 :=
    partialYY_of_indep_y (fun x'' z'' t'' ↦ couetteVelocityU g nuZ C H₀ ub x'' 0 z'' t'') x y z t
  have hub_at : ∀ x' y' t', couetteVelocityU g nuZ C H₀ ub x' y' (-H₀) t' = ub := by
    intro x' y' t'; simp [couetteVelocityU]
  have hV_zero : depthIntegratedV (fun _ _ ↦ H₀) (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) =
      fun _ _ _ ↦ 0 := by ext x' y' t'; simp
  refine ⟨by dsimp only; linarith, ?_, ?_, ?_, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · rw [isXMomentumAt_iff, hpt, hpx, hpy, hpxx, hpyy, vertDiffusion_const, hpzz]; simp
  · rw [isYMomentumAt_iff, partialXX_zero_field, partialYY_zero_field]; simp
  · rw [isContinuity3DAt_iff, hpx]; simp
  · rw [isDepthIntegratedContinuityAt_iff, hV_zero]
    have hU_x : surfPartialX (depthIntegratedU (fun _ _ ↦ H₀) (fun _ _ _ ↦ 0)
        (couetteVelocityU g nuZ C H₀ ub)) x y t = 0 :=
      surfPartialX_of_indep (fun y' t' ↦ depthIntegratedU (fun _ _ ↦ H₀) (fun _ _ _ ↦ 0)
        (couetteVelocityU g nuZ C H₀ ub) 0 y' t') x y t
    rw [hU_x]; simp
  · rw [isSurfaceDynamicBCAt_iff, hpz]; exact ⟨by field_simp [hnuZ_ne], by simp⟩
  · rw [isBottomDynamicBCAt_iff, hpz]
    refine ⟨?_, by simp⟩
    dsimp only; rw [hub_at, chezyBedShearX_apply]
    have hsqrt : √(ub ^ 2 + (0 : ℝ) ^ 2) = ub := by
      rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq hub.le]
    rw [hsqrt]; field_simp [hnuZ_ne, hC_ne]
  · dsimp only
    exact chezyBedShear_dissipation_pos hg hC_ne (Or.inl (by rw [hub_at]; exact hub.ne'))

end NonVacuityWitnesses

end Papers.arxiv_2408_00990
