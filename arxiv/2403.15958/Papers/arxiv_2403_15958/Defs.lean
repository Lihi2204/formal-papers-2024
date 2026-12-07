module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Emmanuel Witrant, "Convection-Enabled Boundary Control of a 2D Channel Flow",
   arXiv:2403.15958 (v2), https://arxiv.org/abs/2403.15958. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for 2D Channel Flow Boundary Control (`arXiv:2403.15958v2`)

This module defines the shared mathematical objects, differential operators, Poiseuille equilibrium
profiles, regulation error fields, boundary condition predicates, spatial regularity structures,
strong channel Navier-Stokes solutions (built on canonical `TauCeti.PDE.IsClassicalNavierStokesOn`
from `PaperLib.Analysis.PDE.IncompressibleFluid`), spatial integral functionals, and boundary
actuation profiles for Mohamed Camil Belhadjoudja, Miroslav Krstic, and Emmanuel Witrant,
*"Convection-Enabled Boundary Control of a 2D Channel Flow"* (`arXiv:2403.15958v2`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15958.mkVec2`, `Papers.arxiv_2403_15958.channelDomain`,
  `Papers.arxiv_2403_15958.toVecField2D`, `Papers.arxiv_2403_15958.toVecField`,
  `Papers.arxiv_2403_15958.toScalarField2D`, `Papers.arxiv_2403_15958.toScalarField`:
  Euclidean 2D channel domain $[0, L_x] \times [0, L_y] \subseteq \mathbb{R}^2$ and velocity /
  pressure field adapters for `TauCeti.PDE.IsClassicalNavierStokesOn`.
- `Papers.arxiv_2403_15958.partialX2D`, `partialY2D`, `partialXX2D`, `partialYY2D`,
  `laplacian2D`, `divergence2D`, `IsDivergenceFree2D`, `convectionX2D`, `convectionY2D`,
  `sliceAt`, `partialT`, `partialX`, `partialY`, `partialXX`, `partialYY`, `laplacian`,
  `divergence`, `convectionX`, `convectionY`:
  2D spatial and spatiotemporal differential operators (Section I).
- `Papers.arxiv_2403_15958.poiseuilleU`, `poiseuilleUDeriv`, `poiseuilleV`, `poiseuilleP`,
  `errorU`, `errorV`, `errorP`, `energyE2D`, `energyE`, `IsExponentiallyStabilized`:
  Poiseuille equilibrium, deviation variables, $L^2$ error energy, and exponential stabilization
  (Section II.A).
- `Papers.arxiv_2403_15958.IsChannelBoundaryState`, `IsErrorBoundaryState`, `IsNavierStokesAt`,
  `IsErrorNavierStokesAt`, `IsErrorSpatialState`, `IsAdmissibleSpatialProfile`,
  `IsStrongChannelSolution`:
  channel and error boundary conditions, pointwise PDE predicates, spatial state regularity,
  admissible spatial profiles, and strong solutions on $(0, \infty) \times [0, L_x] \times
  [0, L_y]$ (Sections II.A–II.B, III.A).
- `Papers.arxiv_2403_15958.shearIntegral2D`, `pressureBoundaryIntegral2D`, `cubicMeanProfile`,
  `energyRateIntegrand2D`, `energyRateRHS2D`, `exampleProfileF`, `sinusoidalControlProfile`:
  spatial energy functionals (Section III.B), Example 1 piecewise-constant profile, and Remark 1
  open-loop travelling-wave sinusoidal profile.
-/

public section

namespace Papers.arxiv_2403_15958

open MeasureTheory Set

/-! ### 2D Euclidean Channel Domain and Field Adapters -/

/-- Construct a point $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

lemma mkVec2_def (x y : ℝ) : mkVec2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
lemma mkVec2_apply_zero (x y : ℝ) : mkVec2 x y 0 = x := by rfl

@[simp]
lemma mkVec2_apply_one (x y : ℝ) : mkVec2 x y 1 = y := by rfl

@[simp]
lemma mkVec2_eta (q : EuclideanSpace ℝ (Fin 2)) : mkVec2 (q 0) (q 1) = q := by
  ext i
  fin_cases i <;> rfl

/-- The closed 2D channel domain $[0, L_x] \times [0, L_y] \subseteq \mathbb{R}^2$. -/
def channelDomain (Lx Ly : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Set.Icc 0 Lx ∧ q 1 ∈ Set.Icc 0 Ly}

@[simp]
lemma mem_channelDomain_iff {Lx Ly : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ channelDomain Lx Ly ↔ q 0 ∈ Set.Icc 0 Lx ∧ q 1 ∈ Set.Icc 0 Ly := by rfl

/-- Convert a pair of 2D scalar fields $(u, v)$ into a 2D vector field on
`EuclideanSpace ℝ (Fin 2)`. -/
def toVecField2D (u v : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (u (q 0) (q 1)) (v (q 0) (q 1))

lemma toVecField2D_def (u v : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toVecField2D u v q = mkVec2 (u (q 0) (q 1)) (v (q 0) (q 1)) := by rfl

@[simp]
lemma toVecField2D_apply_zero (u v : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toVecField2D u v q 0 = u (q 0) (q 1) := by rfl

@[simp]
lemma toVecField2D_apply_one (u v : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toVecField2D u v q 1 = v (q 0) (q 1) := by rfl

/-- Convert spatiotemporal scalar components $(U, V)$ into a time-dependent 2D vector field on
$\mathbb{R} \times \mathbb{R}^2$ matching `TauCeti.PDE.IsClassicalNavierStokesOn`. -/
def toVecField (U V : ℝ → ℝ → ℝ → ℝ) (tq : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (U (tq.2 0) (tq.2 1) tq.1) (V (tq.2 0) (tq.2 1) tq.1)

lemma toVecField_def (U V : ℝ → ℝ → ℝ → ℝ) (tq : ℝ × EuclideanSpace ℝ (Fin 2)) :
    toVecField U V tq = mkVec2 (U (tq.2 0) (tq.2 1) tq.1) (V (tq.2 0) (tq.2 1) tq.1) := by rfl

@[simp]
lemma toVecField_apply_zero (U V : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toVecField U V (t, q) 0 = U (q 0) (q 1) t := by rfl

@[simp]
lemma toVecField_apply_one (U V : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toVecField U V (t, q) 1 = V (q 0) (q 1) t := by rfl

/-- Convert a 2D scalar field $p(x, y)$ into a function on `EuclideanSpace ℝ (Fin 2)`. -/
def toScalarField2D (p : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p (q 0) (q 1)

@[simp]
lemma toScalarField2D_apply (p : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toScalarField2D p q = p (q 0) (q 1) := by rfl

/-- Convert a spatiotemporal scalar field $P(x, y, t)$ into a function on
$\mathbb{R} \times \mathbb{R}^2$ matching `TauCeti.PDE.IsClassicalNavierStokesOn`. -/
def toScalarField (P : ℝ → ℝ → ℝ → ℝ) (tq : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  P (tq.2 0) (tq.2 1) tq.1

@[simp]
lemma toScalarField_apply (P : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toScalarField P (t, q) = P (q 0) (q 1) t := by rfl

/-! ### Section I: 2D Spatial and Spatiotemporal Differential Operators -/

/-- Partial derivative with respect to $x$ of a 2D spatial scalar field $w(x, y)$. -/
noncomputable def partialX2D (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ w x' y) x

/-- Partial derivative with respect to $y$ of a 2D spatial scalar field $w(x, y)$. -/
noncomputable def partialY2D (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ w x y') y

/-- Second partial derivative with respect to $x$ of a 2D spatial scalar field $w(x, y)$. -/
noncomputable def partialXX2D (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ partialX2D w x' y) x

/-- Second partial derivative with respect to $y$ of a 2D spatial scalar field $w(x, y)$. -/
noncomputable def partialYY2D (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ partialY2D w x y') y

/-- Scalar 2D Laplacian $\Delta w = w_{xx} + w_{yy}$ of a spatial field $w(x, y)$. -/
noncomputable def laplacian2D (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialXX2D w x y + partialYY2D w x y

/-- Spatial divergence $\nabla \cdot (u, v) = u_x + v_y$ of a 2D velocity field $(u, v)$. -/
noncomputable def divergence2D (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX2D u x y + partialY2D v x y

/-- A 2D spatial vector field $(u, v)$ is divergence-free if $u_x + v_y = 0$ everywhere. -/
def IsDivergenceFree2D (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, divergence2D u v x y = 0

/-- First component $u u_x + v u_y$ of the 2D nonlinear convection operator
$(\mathbf{w} \cdot \nabla)\mathbf{w}$. -/
noncomputable def convectionX2D (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  u x y * partialX2D u x y + v x y * partialY2D u x y

/-- Second component $u v_x + v v_y$ of the 2D nonlinear convection operator
$(\mathbf{w} \cdot \nabla)\mathbf{w}$. -/
noncomputable def convectionY2D (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  u x y * partialX2D v x y + v x y * partialY2D v x y

/-- Spatial slice $(x, y) \mapsto W(x, y, t)$ of a time-dependent field $W$ at time $t$. -/
def sliceAt (W : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x y : ℝ) : ℝ :=
  W x y t

/-- Time partial derivative $W_t(x, y, t)$ of a spatiotemporal scalar field $W$. -/
noncomputable def partialT (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun t' ↦ W x y t') t

/-- Spatial partial derivative $W_x(x, y, t)$ of a spatiotemporal scalar field $W$. -/
noncomputable def partialX (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialX2D (sliceAt W t) x y

/-- Spatial partial derivative $W_y(x, y, t)$ of a spatiotemporal scalar field $W$. -/
noncomputable def partialY (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialY2D (sliceAt W t) x y

/-- Second spatial partial derivative $W_{xx}(x, y, t)$ of a spatiotemporal scalar field $W$. -/
noncomputable def partialXX (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialXX2D (sliceAt W t) x y

/-- Second spatial partial derivative $W_{yy}(x, y, t)$ of a spatiotemporal scalar field $W$. -/
noncomputable def partialYY (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialYY2D (sliceAt W t) x y

/-- Spatial Laplacian $\Delta W(x, y, t) = W_{xx}(x, y, t) + W_{yy}(x, y, t)$ of a
spatiotemporal scalar field $W$. -/
noncomputable def laplacian (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  laplacian2D (sliceAt W t) x y

/-- Spatial divergence $U_x(x, y, t) + V_y(x, y, t)$ of a spatiotemporal velocity field
$(U, V)$. -/
noncomputable def divergence (U V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  divergence2D (sliceAt U t) (sliceAt V t) x y

/-- Streamwise nonlinear convection term $U U_x + V U_y$ at $(x, y, t)$. -/
noncomputable def convectionX (U V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  convectionX2D (sliceAt U t) (sliceAt V t) x y

/-- Wall-normal nonlinear convection term $U V_x + V V_y$ at $(x, y, t)$. -/
noncomputable def convectionY (U V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  convectionY2D (sliceAt U t) (sliceAt V t) x y

lemma partialX2D_def (w : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX2D w x y = deriv (fun x' ↦ w x' y) x := by rfl

lemma partialY2D_def (w : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY2D w x y = deriv (fun y' ↦ w x y') y := by rfl

lemma partialXX2D_def (w : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXX2D w x y = deriv (fun x' ↦ partialX2D w x' y) x := by rfl

lemma partialYY2D_def (w : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialYY2D w x y = deriv (fun y' ↦ partialY2D w x y') y := by rfl

lemma laplacian2D_def (w : ℝ → ℝ → ℝ) (x y : ℝ) :
    laplacian2D w x y = partialXX2D w x y + partialYY2D w x y := by rfl

lemma divergence2D_def (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    divergence2D u v x y = partialX2D u x y + partialY2D v x y := by rfl

@[simp]
lemma isDivergenceFree2D_iff (u v : ℝ → ℝ → ℝ) :
    IsDivergenceFree2D u v ↔ ∀ x y : ℝ, divergence2D u v x y = 0 := by rfl

lemma convectionX2D_def (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    convectionX2D u v x y = u x y * partialX2D u x y + v x y * partialY2D u x y := by rfl

lemma convectionY2D_def (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    convectionY2D u v x y = u x y * partialX2D v x y + v x y * partialY2D v x y := by rfl

lemma sliceAt_def (W : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    sliceAt W t x y = W x y t := by rfl

lemma partialT_def (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT W x y t = deriv (fun t' ↦ W x y t') t := by rfl

lemma partialX_def (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX W x y t = partialX2D (sliceAt W t) x y := by rfl

lemma partialY_def (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY W x y t = partialY2D (sliceAt W t) x y := by rfl

lemma partialXX_def (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialXX W x y t = partialXX2D (sliceAt W t) x y := by rfl

lemma partialYY_def (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialYY W x y t = partialYY2D (sliceAt W t) x y := by rfl

lemma laplacian_def (W : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplacian W x y t = laplacian2D (sliceAt W t) x y := by rfl

lemma divergence_def (U V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    divergence U V x y t = divergence2D (sliceAt U t) (sliceAt V t) x y := by rfl

lemma convectionX_def (U V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    convectionX U V x y t = convectionX2D (sliceAt U t) (sliceAt V t) x y := by rfl

lemma convectionY_def (U V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    convectionY U V x y t = convectionY2D (sliceAt U t) (sliceAt V t) x y := by rfl

@[simp]
lemma partialX2D_const_x (f : ℝ → ℝ) (x y : ℝ) :
    partialX2D (fun _ y' ↦ f y') x y = 0 := by
  simp [partialX2D]

@[simp]
lemma partialXX2D_const_x (f : ℝ → ℝ) (x y : ℝ) :
    partialXX2D (fun _ y' ↦ f y') x y = 0 := by
  simp [partialXX2D]

@[simp]
lemma partialY2D_const_y (f : ℝ → ℝ) (x y : ℝ) :
    partialY2D (fun x' _ ↦ f x') x y = 0 := by
  simp [partialY2D]

@[simp]
lemma partialYY2D_const_y (f : ℝ → ℝ) (x y : ℝ) :
    partialYY2D (fun x' _ ↦ f x') x y = 0 := by
  simp [partialYY2D]

lemma partialX2D_zero (x y : ℝ) : partialX2D (fun _ _ ↦ 0) x y = 0 :=
  partialX2D_const_x (fun _ ↦ 0) x y

lemma partialY2D_zero (x y : ℝ) : partialY2D (fun _ _ ↦ 0) x y = 0 :=
  partialY2D_const_y (fun _ ↦ 0) x y

lemma partialXX2D_zero (x y : ℝ) : partialXX2D (fun _ _ ↦ 0) x y = 0 :=
  partialXX2D_const_x (fun _ ↦ 0) x y

lemma partialYY2D_zero (x y : ℝ) : partialYY2D (fun _ _ ↦ 0) x y = 0 :=
  partialYY2D_const_y (fun _ ↦ 0) x y

@[simp]
lemma laplacian2D_zero (x y : ℝ) : laplacian2D (fun _ _ ↦ 0) x y = 0 := by
  simp [laplacian2D]

@[simp]
lemma divergence2D_zero (x y : ℝ) :
    divergence2D (fun _ _ ↦ 0) (fun _ _ ↦ 0) x y = 0 := by
  simp [divergence2D]

@[simp]
lemma convectionX2D_zero (x y : ℝ) :
    convectionX2D (fun _ _ ↦ 0) (fun _ _ ↦ 0) x y = 0 := by
  simp [convectionX2D]

@[simp]
lemma convectionY2D_zero (x y : ℝ) :
    convectionY2D (fun _ _ ↦ 0) (fun _ _ ↦ 0) x y = 0 := by
  simp [convectionY2D]

/-! ### Section II.A: Poiseuille Equilibrium, Deviation Variables, and $L^2$ Energy -/

/-- Parabolic Poiseuille equilibrium streamwise velocity profile
$\bar{U}(y) = \frac{R}{2} a y (L_y - y)$ (`\eqref{equ}`). -/
noncomputable def poiseuilleU (R a Ly y : ℝ) : ℝ :=
  (R / 2) * a * y * (Ly - y)

/-- First derivative $\bar{U}'(y) = \frac{R}{2} a (L_y - 2y)$ of the Poiseuille streamwise
velocity profile. -/
noncomputable def poiseuilleUDeriv (R a Ly y : ℝ) : ℝ :=
  (R / 2) * a * (Ly - 2 * y)

/-- Equilibrium wall-normal velocity $\bar{V} = 0$ of the Poiseuille flow (`\eqref{eqv}`). -/
def poiseuilleV : ℝ := 0

/-- Equilibrium affine pressure profile $\bar{P}(x) = -a x + b$ (`\eqref{eqp}`). -/
def poiseuilleP (a b x : ℝ) : ℝ :=
  -a * x + b

lemma poiseuilleU_def (R a Ly y : ℝ) :
    poiseuilleU R a Ly y = (R / 2) * a * y * (Ly - y) := by rfl

lemma poiseuilleUDeriv_def (R a Ly y : ℝ) :
    poiseuilleUDeriv R a Ly y = (R / 2) * a * (Ly - 2 * y) := by rfl

@[simp]
lemma poiseuilleV_def : poiseuilleV = 0 := by rfl

lemma poiseuilleP_def (a b x : ℝ) :
    poiseuilleP a b x = -a * x + b := by rfl

@[simp]
lemma poiseuilleU_zero (R a Ly : ℝ) : poiseuilleU R a Ly 0 = 0 := by
  simp [poiseuilleU]

@[simp]
lemma poiseuilleU_Ly (R a Ly : ℝ) : poiseuilleU R a Ly Ly = 0 := by
  simp [poiseuilleU]

/-- Streamwise velocity regulation error $u(x, y, t) = U(x, y, t) - \bar{U}(y)$ (`\eqref{u}`). -/
noncomputable def errorU (R a Ly : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  U x y t - poiseuilleU R a Ly y

/-- Wall-normal velocity regulation error $v(x, y, t) = V(x, y, t) - \bar{V}$ (`\eqref{v}`). -/
def errorV (V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  V x y t - poiseuilleV

/-- Pressure regulation error $p(x, y, t) = P(x, y, t) - \bar{P}(x)$ (`\eqref{p}`). -/
def errorP (a b : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  P x y t - poiseuilleP a b x

/-- Spatial $L^2$ kinetic energy
$E = \frac{1}{2} \int_0^{L_x} \int_0^{L_y} (u(x, y)^2 + v(x, y)^2)\,dy\,dx$
(`\eqref{lyapu_2}`). -/
noncomputable def energyE2D (Lx Ly : ℝ) (u v : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, (u x y ^ 2 + v x y ^ 2)

/-- Time-dependent $L^2$ regulation error energy $E(t)$ of a velocity error field $(u, v)$. -/
noncomputable def energyE (Lx Ly : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  energyE2D Lx Ly (sliceAt u t) (sliceAt v t)

/-- Exponential stabilization in the $L^2$ sense at decay rate $\alpha$:
$E(t) \le E(0) e^{-\alpha t}$ for all $t \ge 0$ (`\eqref{exp_stab}`). -/
def IsExponentiallyStabilized (Lx Ly α : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → energyE Lx Ly u v t ≤ energyE Lx Ly u v 0 * Real.exp (-α * t)

lemma errorU_def (R a Ly : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    errorU R a Ly U x y t = U x y t - poiseuilleU R a Ly y := by rfl

lemma errorV_def (V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    errorV V x y t = V x y t - poiseuilleV := by rfl

@[simp]
lemma errorV_apply (V : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    errorV V x y t = V x y t :=
  sub_zero (V x y t)

@[simp]
lemma errorV_eq (V : ℝ → ℝ → ℝ → ℝ) :
    errorV V = V := by
  ext x y t
  exact sub_zero (V x y t)

lemma errorP_def (a b : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    errorP a b P x y t = P x y t - poiseuilleP a b x := by rfl

lemma energyE2D_def (Lx Ly : ℝ) (u v : ℝ → ℝ → ℝ) :
    energyE2D Lx Ly u v =
      (1 / 2) * ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, (u x y ^ 2 + v x y ^ 2) := by rfl

lemma energyE_def (Lx Ly : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    energyE Lx Ly u v t = energyE2D Lx Ly (sliceAt u t) (sliceAt v t) := by rfl

@[simp]
lemma isExponentiallyStabilized_iff (Lx Ly α : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    IsExponentiallyStabilized Lx Ly α u v ↔
      ∀ t : ℝ, 0 ≤ t → energyE Lx Ly u v t ≤ energyE Lx Ly u v 0 * Real.exp (-α * t) := by rfl

@[simp]
lemma energyE2D_zero (Lx Ly : ℝ) :
    energyE2D Lx Ly (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 0 := by
  simp [energyE2D]

@[simp]
lemma energyE_zero (Lx Ly : ℝ) (t : ℝ) :
    energyE Lx Ly (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) t = 0 := by
  unfold energyE sliceAt
  exact energyE2D_zero Lx Ly

/-! ### Boundary Conditions, Pointwise PDEs, Regularity, and Strong Solutions -/

/-- Instantaneous channel boundary conditions `\eqref{bc1_NSE}`–`\eqref{control1}` for the
physical flow state $(U, V, P)$ on $[0, L_x] \times [0, L_y]$. -/
structure IsChannelBoundaryState (Lx Ly a : ℝ) (F : ℝ → ℝ) (psiVal : ℝ)
    (U V P : ℝ → ℝ → ℝ) : Prop where
  /-- No-slip tangential velocity condition $U(x, 0) = 0$ for $x \in [0, L_x]$. -/
  u_bot : ∀ x ∈ Set.Icc 0 Lx, U x 0 = 0
  /-- No-slip tangential velocity condition $U(x, L_y) = 0$ for $x \in [0, L_x]$. -/
  u_top : ∀ x ∈ Set.Icc 0 Lx, U x Ly = 0
  /-- Streamwise periodicity $U(0, y) = U(L_x, y)$ for $y \in [0, L_y]$. -/
  u_per : ∀ y ∈ Set.Icc 0 Ly, U 0 y = U Lx y
  /-- Streamwise periodicity $V(0, y) = V(L_x, y)$ for $y \in [0, L_y]$. -/
  v_per : ∀ y ∈ Set.Icc 0 Ly, V 0 y = V Lx y
  /-- Streamwise periodicity $V_x(0, y) = V_x(L_x, y)$ for $y \in [0, L_y]$. -/
  vx_per : ∀ y ∈ Set.Icc 0 Ly, partialX2D V 0 y = partialX2D V Lx y
  /-- Constant streamwise pressure drop $P(0, y) = P(L_x, y) + a L_x$ for $y \in [0, L_y]$. -/
  p_drop : ∀ y ∈ Set.Icc 0 Ly, P 0 y = P Lx y + a * Lx
  /-- Bottom wall normal velocity actuation $V(x, 0) = F(x)\psi$ for $x \in [0, L_x]$. -/
  v_bot : ∀ x ∈ Set.Icc 0 Lx, V x 0 = F x * psiVal
  /-- Top wall opposite normal velocity actuation $V(x, L_y) = -F(x)\psi$ for $x \in [0, L_x]$. -/
  v_top : ∀ x ∈ Set.Icc 0 Lx, V x Ly = -F x * psiVal

/-- Instantaneous boundary conditions `\eqref{err_bo}`–`\eqref{err_b6}` for the deviation state
$(u, v, p)$ on $[0, L_x] \times [0, L_y]$. -/
structure IsErrorBoundaryState (Lx Ly : ℝ) (F : ℝ → ℝ) (psiVal : ℝ)
    (u v p : ℝ → ℝ → ℝ) : Prop where
  /-- Homogeneous Dirichlet condition $u(x, 0) = 0$ for $x \in [0, L_x]$. -/
  u_bot : ∀ x ∈ Set.Icc 0 Lx, u x 0 = 0
  /-- Homogeneous Dirichlet condition $u(x, L_y) = 0$ for $x \in [0, L_x]$. -/
  u_top : ∀ x ∈ Set.Icc 0 Lx, u x Ly = 0
  /-- Streamwise periodicity $u(0, y) = u(L_x, y)$ for $y \in [0, L_y]$. -/
  u_per : ∀ y ∈ Set.Icc 0 Ly, u 0 y = u Lx y
  /-- Streamwise periodicity $v(0, y) = v(L_x, y)$ for $y \in [0, L_y]$. -/
  v_per : ∀ y ∈ Set.Icc 0 Ly, v 0 y = v Lx y
  /-- Streamwise periodicity $v_x(0, y) = v_x(L_x, y)$ for $y \in [0, L_y]$. -/
  vx_per : ∀ y ∈ Set.Icc 0 Ly, partialX2D v 0 y = partialX2D v Lx y
  /-- Streamwise periodicity $p(0, y) = p(L_x, y)$ for $y \in [0, L_y]$. -/
  p_per : ∀ y ∈ Set.Icc 0 Ly, p 0 y = p Lx y
  /-- Bottom wall normal velocity actuation $v(x, 0) = F(x)\psi$ for $x \in [0, L_x]$. -/
  v_bot : ∀ x ∈ Set.Icc 0 Lx, v x 0 = F x * psiVal
  /-- Top wall opposite normal velocity actuation $v(x, L_y) = -F(x)\psi$ for $x \in [0, L_x]$. -/
  v_top : ∀ x ∈ Set.Icc 0 Lx, v x Ly = -F x * psiVal

/-- Pointwise 2D incompressible Navier-Stokes system `\eqref{NSE}` at $(x, y, t)$. -/
structure IsNavierStokesAt (R : ℝ) (U V P : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop where
  /-- Streamwise momentum equation $U_t - \frac{1}{R}\Delta U + U U_x + V U_y + P_x = 0$. -/
  mom_x :
    partialT U x y t - (1 / R) * laplacian U x y t +
      convectionX U V x y t + partialX P x y t = 0
  /-- Wall-normal momentum equation $V_t - \frac{1}{R}\Delta V + U V_x + V V_y + P_y = 0$. -/
  mom_y :
    partialT V x y t - (1 / R) * laplacian V x y t +
      convectionY U V x y t + partialY P x y t = 0
  /-- Incompressibility condition $U_x + V_y = 0$. -/
  incomp : divergence U V x y t = 0

/-- Pointwise 2D regulation error Navier-Stokes system `\eqref{Error_NS}` at $(x, y, t)$. -/
structure IsErrorNavierStokesAt (R a Ly : ℝ) (u v p : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop where
  /-- Streamwise error momentum equation
  $u_t - \frac{1}{R}\Delta u + u u_x + v u_y + \bar{U} u_x + \bar{U}' v + p_x = 0$. -/
  mom_x :
    partialT u x y t - (1 / R) * laplacian u x y t +
      convectionX u v x y t + poiseuilleU R a Ly y * partialX u x y t +
      poiseuilleUDeriv R a Ly y * v x y t + partialX p x y t = 0
  /-- Wall-normal error momentum equation
  $v_t - \frac{1}{R}\Delta v + u v_x + v v_y + \bar{U} v_x + p_y = 0$. -/
  mom_y :
    partialT v x y t - (1 / R) * laplacian v x y t +
      convectionY u v x y t + poiseuilleU R a Ly y * partialX v x y t +
      partialY p x y t = 0
  /-- Error incompressibility condition $u_x + v_y = 0$. -/
  incomp : divergence u v x y t = 0

/-- Spatial regularity, incompressibility, and boundary conditions at a fixed instant for a
deviation state $(u, v, p)$ on $[0, L_x] \times [0, L_y]$. Spatial $C^2$ regularity of $(u, v)$ and
$C^1$ regularity of $p$ hold on an open neighborhood of $[0, L_x] \times [0, L_y]$; the spatial
actuation profile $F$ is only required to be interval-integrable (covering discontinuous profiles
such as Example 1). -/
structure IsErrorSpatialState (Lx Ly : ℝ) (F : ℝ → ℝ) (psiVal : ℝ)
    (u v p : ℝ → ℝ → ℝ) : Prop extends IsErrorBoundaryState Lx Ly F psiVal u v p where
  /-- Pointwise incompressibility $u_x(x, y) + v_y(x, y) = 0$ on $[0, L_x] \times [0, L_y]$. -/
  incompressible : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
    partialX2D u x y + partialY2D v x y = 0
  /-- Existence of an open neighborhood of $[0, L_x] \times [0, L_y]$ on which $u, v$ are $C^2$
  and $p$ is $C^1$. -/
  exists_open_reg : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) ⊆ U ∧
    ContDiffOn ℝ 2 (Function.uncurry u) U ∧
    ContDiffOn ℝ 2 (Function.uncurry v) U ∧
    ContDiffOn ℝ 1 (Function.uncurry p) U
  /-- Interval integrability of the spatial boundary actuation profile $F$ on $0..L_x$. -/
  integrable_F : IntervalIntegrable F volume 0 Lx

/-- Admissibility conditions on the spatial boundary actuation profile $F$ on $[0, L_x]$
(Theorem 1, lines 224–227). -/
structure IsAdmissibleSpatialProfile (Lx : ℝ) (F : ℝ → ℝ) : Prop where
  /-- Endpoint value periodicity $F(0) = F(L_x)$. -/
  periodic_val : F 0 = F Lx
  /-- Endpoint derivative periodicity $F'(0) = F'(L_x)$. -/
  periodic_deriv : deriv F 0 = deriv F Lx
  /-- Interval integrability of $F$ on $0..L_x$. -/
  integrable_F : IntervalIntegrable F volume 0 Lx
  /-- Zero spatial mean $\int_0^{L_x} F(x)\,dx = 0$ ensuring net zero mass flux. -/
  mean_zero : (∫ x in (0 : ℝ)..Lx, F x) = 0
  /-- Nonzero spatial cubic mean $\int_0^{L_x} F(x)^3\,dx \neq 0$ enabling cubic stabilization. -/
  cubic_mean_ne_zero : (∫ x in (0 : ℝ)..Lx, F x ^ 3) ≠ 0

/-- A classical strong solution $(U, V, P)$ on $[0, L_x] \times [0, L_y] \times (0, +\infty)$
(continuous up to $t = 0$) to the 2D incompressible channel Navier-Stokes system
`\eqref{NSE}`–`\eqref{control1}`, formulated directly on the canonical
`TauCeti.PDE.IsClassicalNavierStokesOn` carrier from `PaperLib.Analysis.PDE.IncompressibleFluid`.
Differentiation under the integral sign for $E(t)$ is proved from the joint continuity of
$(U, V, U_t, V_t)$ rather than assumed. -/
structure IsStrongChannelSolution (Lx Ly R a : ℝ) (F : ℝ → ℝ) (ψ : ℝ → ℝ)
    (U V P : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- Classical 2D incompressible Navier-Stokes solution on `(0, ∞) × Ω` for an open spatial
  neighborhood `Ω ⊇ [0, Lx] × [0, Ly]`, with spatially $C^1$ pressure. -/
  exists_open_ns : ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)),
    IsOpen Ω ∧ channelDomain Lx Ly ⊆ Ω ∧
    TauCeti.PDE.IsClassicalNavierStokesOn (1 / R) 0 (Set.Ioi 0) Ω
      (toVecField U V) (toScalarField P) ∧
    (∀ t > 0, ContDiffOn ℝ 1 (fun q ↦ toScalarField P (t, q)) Ω)
  /-- Physical channel boundary conditions `\eqref{bc1_NSE}`–`\eqref{control1}` for all $t > 0$. -/
  boundary : ∀ t > 0,
    IsChannelBoundaryState Lx Ly a F (ψ t) (sliceAt U t) (sliceAt V t) (sliceAt P t)
  /-- Joint continuity of $U$ on $[0, \infty) \times [0, L_x] \times [0, L_y]$. -/
  cont_U : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ U q.2.1 q.2.2 q.1)
    (Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
  /-- Joint continuity of $V$ on $[0, \infty) \times [0, L_x] \times [0, L_y]$. -/
  cont_V : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ V q.2.1 q.2.2 q.1)
    (Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
  /-- Joint continuity of $U_t$ on $(0, \infty) \times [0, L_x] \times [0, L_y]$. -/
  cont_Ut : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialT U q.2.1 q.2.2 q.1)
    (Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
  /-- Joint continuity of $V_t$ on $(0, \infty) \times [0, L_x] \times [0, L_y]$. -/
  cont_Vt : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialT V q.2.1 q.2.2 q.1)
    (Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))

/-! ### Spatial Energy Functionals and Boundary Actuation Profiles -/

/-- Spatial Poiseuille-shear production integral
$\int_0^{L_x} \int_0^{L_y} u(x, y) \bar{U}'(y) v(x, y)\,dy\,dx$. -/
noncomputable def shearIntegral2D (Lx Ly R a : ℝ) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * poiseuilleUDeriv R a Ly y * v x y

lemma shearIntegral2D_def (Lx Ly R a : ℝ) (u v : ℝ → ℝ → ℝ) :
    shearIntegral2D Lx Ly R a u v =
      ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * poiseuilleUDeriv R a Ly y * v x y := by rfl

/-- Spatial pressure-boundary integral
$\int_0^{L_x} F(x) [p(x, 0) + p(x, L_y)]\,dx$ appearing in `\eqref{beta_thm}`. -/
noncomputable def pressureBoundaryIntegral2D
    (Lx Ly : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Lx, F x * (p x 0 + p x Ly)

lemma pressureBoundaryIntegral2D_def (Lx Ly : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ) :
    pressureBoundaryIntegral2D Lx Ly F p =
      ∫ x in (0 : ℝ)..Lx, F x * (p x 0 + p x Ly) := by rfl

/-- Spatial cubic mean $\int_0^{L_x} F(x)^3\,dx$ of the boundary actuation profile $F$. -/
noncomputable def cubicMeanProfile (Lx : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Lx, F x ^ 3

lemma cubicMeanProfile_def (Lx : ℝ) (F : ℝ → ℝ) :
    cubicMeanProfile Lx F = ∫ x in (0 : ℝ)..Lx, F x ^ 3 := by rfl

/-- Pointwise spatial integrand on the right-hand side of `\eqref{foo}`. -/
noncomputable def energyRateIntegrand2D
    (R a Ly : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  u x y *
      ((1 / R) * laplacian2D u x y - convectionX2D u v x y -
        poiseuilleU R a Ly y * partialX2D u x y -
        poiseuilleUDeriv R a Ly y * v x y - partialX2D p x y) +
    v x y *
      ((1 / R) * laplacian2D v x y - convectionY2D u v x y -
        poiseuilleU R a Ly y * partialX2D v x y - partialY2D p x y)

lemma energyRateIntegrand2D_def (R a Ly : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) :
    energyRateIntegrand2D R a Ly u v p x y =
      u x y *
          ((1 / R) * laplacian2D u x y - convectionX2D u v x y -
            poiseuilleU R a Ly y * partialX2D u x y -
            poiseuilleUDeriv R a Ly y * v x y - partialX2D p x y) +
        v x y *
          ((1 / R) * laplacian2D v x y - convectionY2D u v x y -
            poiseuilleU R a Ly y * partialX2D v x y - partialY2D p x y) := by rfl

/-- Total 2D spatial integral on the right-hand side of `\eqref{foo}`. -/
noncomputable def energyRateRHS2D (Lx Ly R a : ℝ) (u v p : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, energyRateIntegrand2D R a Ly u v p x y

lemma energyRateRHS2D_def (Lx Ly R a : ℝ) (u v p : ℝ → ℝ → ℝ) :
    energyRateRHS2D Lx Ly R a u v p =
      ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, energyRateIntegrand2D R a Ly u v p x y := by rfl

/-- Piecewise-constant spatial actuation profile $F(x)$ from Example 1 (`\eqref{f_def}`). -/
noncomputable def exampleProfileF (Lx θ ε x : ℝ) : ℝ :=
  if x ∈ Set.Ico ε (Lx - ε) then θ else θ * (2 * ε - Lx) / (2 * ε)

lemma exampleProfileF_def (Lx θ ε x : ℝ) :
    exampleProfileF Lx θ ε x =
      if x ∈ Set.Ico ε (Lx - ε) then θ else θ * (2 * ε - Lx) / (2 * ε) := by rfl

/-- Open-loop travelling-wave sinusoidal boundary control input
$V(x, 0, t) = -2 A \cos(\omega (x - c t))$ discussed in Remark 1. -/
noncomputable def sinusoidalControlProfile (A ω c x t : ℝ) : ℝ :=
  -2 * A * Real.cos (ω * (x - c * t))

lemma sinusoidalControlProfile_def (A ω c x t : ℝ) :
    sinusoidalControlProfile A ω c x t = -2 * A * Real.cos (ω * (x - c * t)) := by rfl

end Papers.arxiv_2403_15958
