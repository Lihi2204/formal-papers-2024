module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Heydarnia, Jolan Wauters, Tom Lefebvre,
   Guillaume Crevecoeur, "Optimal Path Planning of Airborne Wind Energy Systems with a Flexible
   Tether", arXiv:2407.14258, https://arxiv.org/abs/2407.14258. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14258.AircraftAndWinch
public import Papers.arxiv_2407_14258.TetherDAE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# AWES Differential-Algebraic Plant and State-Space Dynamics (`arXiv:2407.14258`)

Formalization of the 14-dimensional differential state space, algebraic/control/homotopy carriers,
aerodynamic surface force-torque model, logarithmic wind-shear profile, and semi-explicit index-1
DAE right-hand side from Omid Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur,
*Optimal Path Planning of Airborne Wind Energy Systems with a Flexible Tether*
(`arXiv:2407.14258`, <https://arxiv.org/abs/2407.14258>):

1. **State, algebraic, control, and homotopy carriers**: `DiffState`, `AlgState`, `CtrlInput`,
`HomotopyAuxInput`,
   `HomotopyCtrlInput`, and `HomotopyParams`.
2. **Aerodynamic surface evaluation and logarithmic wind shear**: `AeroSurfaceSpec`,
   `aeroForceTorqueB`, `LogWindSpec`, `logWindSpeed`, and `logWindVelW`.
3. **Semi-explicit DAE dynamics and differential equivalence**: `TetherMode`, `AWESPlant`,
`awesDiffRhs`, `awesAlgResidual`,
   `isDiffStateDerivAt_iff_awesEqs`, and `isDiffStateDerivAt_implies_posW_and_velW_deriv`.

## Main declarations

- `Papers.arxiv_2407_14258.DiffState`, `Papers.arxiv_2407_14258.AlgState`,
  `Papers.arxiv_2407_14258.CtrlInput`, `Papers.arxiv_2407_14258.HomotopyCtrlInput`,
  `Papers.arxiv_2407_14258.HomotopyParams`.
- `Papers.arxiv_2407_14258.AeroSurfaceSpec`, `Papers.arxiv_2407_14258.aeroForceTorqueB`,
  `Papers.arxiv_2407_14258.LogWindSpec`, `Papers.arxiv_2407_14258.logWindVelW`,
  `Papers.arxiv_2407_14258.AWESPlant`, `Papers.arxiv_2407_14258.TetherMode`.
- `Papers.arxiv_2407_14258.awesDiffRhs`, `Papers.arxiv_2407_14258.awesAlgResidual`,
  `Papers.arxiv_2407_14258.isDiffStateDerivAt_iff_awesEqs`,
  `Papers.arxiv_2407_14258.isDiffStateDerivAt_implies_posW_and_velW_deriv`.

## Source correspondence

- `clean_main.tex` lines 302–339.
- `clean_main.tex` lines 381–409.
- `clean_main.tex` lines 424, 449–465 (logarithmic wind shear and rigid-tether ablation coupling).

## Formalization Notes

Uses the repaired frame-direction convention (`DiffState.velW` via
`(windFrameOW ζ)⁻¹ * attitudeOB`), repaired Euler and spherical velocity Jacobians, and causal
tether shooting.
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open InnerProductGeometry Matrix WithLp
open scoped EuclideanSpace RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section StateAndControlCarriers

/-- Differential state vector $\mathbf{x} \in \mathbb{R}^{14}$ of the AWES DAE: winch angle,
winch angular velocity, body-frame linear velocity,
body-frame angular velocity, Euler angles, and spherical coordinates. -/
@[ext]
structure DiffState where
  /-- Winch drum angle $\theta_{\mathrm{winch}}$ ($\mathrm{rad}$). -/
  thetaWinch : ℝ
  /-- Winch drum angular velocity $\dot{\theta}_{\mathrm{winch}}$ ($\mathrm{rad}/\mathrm{s}$). -/
  thetaWinchDot : ℝ
  /-- Aircraft linear velocity $\mathbf{v}_{\mathrm{aircraft}}^{\mathcal{B}}$ in body frame. -/
  velB : ℝ³
  /-- Aircraft angular velocity $\boldsymbol{\omega}_{\mathrm{aircraft}}^{\mathcal{B}}$ in body. -/
  omegaB : ℝ³
  /-- Euler angles $\mathbf{q}_a = (\phi, \theta, \psi)^\top$. -/
  eulerAngles : ℝ³
  /-- Spherical position coordinates $\mathbf{q}_s = (\lambda, \eta, r)^\top$. -/
  sphericalCoords : ℝ³

instance : Zero DiffState where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

instance : Add DiffState where
  add x y :=
    ⟨x.thetaWinch + y.thetaWinch, x.thetaWinchDot + y.thetaWinchDot,
      x.velB + y.velB, x.omegaB + y.omegaB,
      x.eulerAngles + y.eulerAngles, x.sphericalCoords + y.sphericalCoords⟩

instance : Sub DiffState where
  sub x y :=
    ⟨x.thetaWinch - y.thetaWinch, x.thetaWinchDot - y.thetaWinchDot,
      x.velB - y.velB, x.omegaB - y.omegaB,
      x.eulerAngles - y.eulerAngles, x.sphericalCoords - y.sphericalCoords⟩

/-- Zero differential state has zero winch angle. -/
@[simp] theorem DiffState.zero_thetaWinch : (0 : DiffState).thetaWinch = 0 := rfl
/-- Zero differential state has zero winch angular velocity. -/
@[simp] theorem DiffState.zero_thetaWinchDot : (0 : DiffState).thetaWinchDot = 0 := rfl
/-- Zero differential state has zero body velocity. -/
@[simp] theorem DiffState.zero_velB : (0 : DiffState).velB = 0 := rfl
/-- Zero differential state has zero body angular velocity. -/
@[simp] theorem DiffState.zero_omegaB : (0 : DiffState).omegaB = 0 := rfl
/-- Zero differential state has zero Euler angles. -/
@[simp] theorem DiffState.zero_eulerAngles : (0 : DiffState).eulerAngles = 0 := rfl
/-- Zero differential state has zero spherical coordinates. -/
@[simp] theorem DiffState.zero_sphericalCoords : (0 : DiffState).sphericalCoords = 0 := rfl

/-- Winch angle of `x - y`. -/
@[simp] theorem DiffState.sub_thetaWinch (x y : DiffState) :
    (x - y).thetaWinch = x.thetaWinch - y.thetaWinch := rfl
/-- Winch angular velocity of `x - y`. -/
@[simp] theorem DiffState.sub_thetaWinchDot (x y : DiffState) :
    (x - y).thetaWinchDot = x.thetaWinchDot - y.thetaWinchDot := rfl
/-- Body velocity of `x - y`. -/
@[simp] theorem DiffState.sub_velB (x y : DiffState) : (x - y).velB = x.velB - y.velB := rfl
/-- Body angular velocity of `x - y`. -/
@[simp] theorem DiffState.sub_omegaB (x y : DiffState) :
    (x - y).omegaB = x.omegaB - y.omegaB := rfl
/-- Euler angles of `x - y`. -/
@[simp] theorem DiffState.sub_eulerAngles (x y : DiffState) :
    (x - y).eulerAngles = x.eulerAngles - y.eulerAngles := rfl
/-- Spherical coordinates of `x - y`. -/
@[simp] theorem DiffState.sub_sphericalCoords (x y : DiffState) :
    (x - y).sphericalCoords = x.sphericalCoords - y.sphericalCoords := rfl

/-- Roll Euler angle $\phi$ extracted from `Papers.arxiv_2407_14258.DiffState`. -/
def DiffState.roll (x : DiffState) : ℝ := x.eulerAngles.ofLp 0
/-- Pitch Euler angle $\theta$ extracted from `Papers.arxiv_2407_14258.DiffState`. -/
def DiffState.pitch (x : DiffState) : ℝ := x.eulerAngles.ofLp 1
/-- Yaw Euler angle $\psi$ extracted from `Papers.arxiv_2407_14258.DiffState`. -/
def DiffState.yaw (x : DiffState) : ℝ := x.eulerAngles.ofLp 2
/-- Wind-frame azimuth angle $\lambda$ extracted from `Papers.arxiv_2407_14258.DiffState`. -/
def DiffState.azimuth (x : DiffState) : ℝ := x.sphericalCoords.ofLp 0
/-- Wind-frame polar elevation angle $\eta$ extracted from `Papers.arxiv_2407_14258.DiffState`. -/
def DiffState.elevation (x : DiffState) : ℝ := x.sphericalCoords.ofLp 1
/-- Radial distance $r$ from the winch origin extracted from `Papers.arxiv_2407_14258.DiffState`.
-/
def DiffState.radialDist (x : DiffState) : ℝ := x.sphericalCoords.ofLp 2

/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.roll`. -/
theorem DiffState.roll_def (x : DiffState) : x.roll = x.eulerAngles.ofLp 0 := rfl
/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.pitch`. -/
theorem DiffState.pitch_def (x : DiffState) : x.pitch = x.eulerAngles.ofLp 1 := rfl
/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.yaw`. -/
theorem DiffState.yaw_def (x : DiffState) : x.yaw = x.eulerAngles.ofLp 2 := rfl
/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.azimuth`. -/
theorem DiffState.azimuth_def (x : DiffState) : x.azimuth = x.sphericalCoords.ofLp 0 := rfl
/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.elevation`. -/
theorem DiffState.elevation_def (x : DiffState) : x.elevation = x.sphericalCoords.ofLp 1 := rfl
/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.radialDist`. -/
theorem DiffState.radialDist_def (x : DiffState) : x.radialDist = x.sphericalCoords.ofLp 2 := rfl

/-- Subtraction of `Papers.arxiv_2407_14258.DiffState` vanishes if and only if the states are
equal. -/
@[simp]
theorem DiffState.sub_eq_zero {x y : DiffState} : x - y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by ext1 <;> simp⟩
  ext1
  · exact _root_.sub_eq_zero.mp (congrArg DiffState.thetaWinch h)
  · exact _root_.sub_eq_zero.mp (congrArg DiffState.thetaWinchDot h)
  · exact _root_.sub_eq_zero.mp (congrArg DiffState.velB h)
  · exact _root_.sub_eq_zero.mp (congrArg DiffState.omegaB h)
  · exact _root_.sub_eq_zero.mp (congrArg DiffState.eulerAngles h)
  · exact _root_.sub_eq_zero.mp (congrArg DiffState.sphericalCoords h)

/-- Flattened 14-coordinate vector $\mathbf{x} \in \mathbb{R}^{14}$ matching
`\label{eq:diffrential_states}`. -/
def DiffState.toFin14 (x : DiffState) : Fin 14 → ℝ :=
  ![x.thetaWinch, x.thetaWinchDot, x.velB.ofLp 0, x.velB.ofLp 1, x.velB.ofLp 2,
    x.omegaB.ofLp 0, x.omegaB.ofLp 1, x.omegaB.ofLp 2, x.eulerAngles.ofLp 0,
    x.eulerAngles.ofLp 1, x.eulerAngles.ofLp 2, x.sphericalCoords.ofLp 0,
    x.sphericalCoords.ofLp 1, x.sphericalCoords.ofLp 2]

/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.toFin14`. -/
theorem DiffState.toFin14_def (x : DiffState) :
    x.toFin14 =
      ![x.thetaWinch, x.thetaWinchDot, x.velB.ofLp 0, x.velB.ofLp 1, x.velB.ofLp 2,
        x.omegaB.ofLp 0, x.omegaB.ofLp 1, x.omegaB.ofLp 2, x.eulerAngles.ofLp 0,
        x.eulerAngles.ofLp 1, x.eulerAngles.ofLp 2, x.sphericalCoords.ofLp 0,
        x.sphericalCoords.ofLp 1, x.sphericalCoords.ofLp 2] := rfl

/-- Reconstruction of `Papers.arxiv_2407_14258.DiffState` from a 14-coordinate vector. -/
def DiffState.ofFin14 (v : Fin 14 → ℝ) : DiffState where
  thetaWinch := v 0
  thetaWinchDot := v 1
  velB := toLp 2 ![v 2, v 3, v 4]
  omegaB := toLp 2 ![v 5, v 6, v 7]
  eulerAngles := toLp 2 ![v 8, v 9, v 10]
  sphericalCoords := toLp 2 ![v 11, v 12, v 13]

/-- Canonical embedding of `Papers.arxiv_2407_14258.DiffState` into `EuclideanSpace ℝ (Fin 14)`.
-/
def DiffState.toEuclidean (x : DiffState) : EuclideanSpace ℝ (Fin 14) :=
  toLp 2 x.toFin14

/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.toEuclidean`. -/
theorem DiffState.toEuclidean_def (x : DiffState) :
    x.toEuclidean = toLp 2 x.toFin14 := rfl

/-- Left inverse identity for `Papers.arxiv_2407_14258.DiffState.toFin14`. -/
@[simp]
theorem DiffState.ofFin14_toFin14 (x : DiffState) : DiffState.ofFin14 x.toFin14 = x := by
  ext <;> first | rfl | (rename_i i; fin_cases i <;> rfl)

/-- Right inverse identity for `Papers.arxiv_2407_14258.DiffState.ofFin14`. -/
@[simp]
theorem DiffState.toFin14_ofFin14 (v : Fin 14 → ℝ) : (DiffState.ofFin14 v).toFin14 = v := by
  ext i
  fin_cases i <;> rfl

/-- `Papers.arxiv_2407_14258.DiffState.toEuclidean` preserves subtraction. -/
@[simp]
theorem DiffState.toEuclidean_sub (x y : DiffState) :
    (x - y).toEuclidean = x.toEuclidean - y.toEuclidean := by
  ext i
  fin_cases i <;>
    simp [DiffState.toEuclidean_def, DiffState.toFin14_def]

private lemma hasDerivAt_euclidean_iff {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-- Derivative of `s ↦ (x s).toEuclidean` decomposes identically into derivatives of all six
differential state blocks. -/
theorem hasDerivAt_toEuclidean_iff {x : ℝ → DiffState} {x' : DiffState} {t : ℝ} :
    HasDerivAt (fun s ↦ (x s).toEuclidean) x'.toEuclidean t ↔
      HasDerivAt (fun s ↦ (x s).thetaWinch) x'.thetaWinch t ∧
      HasDerivAt (fun s ↦ (x s).thetaWinchDot) x'.thetaWinchDot t ∧
      HasDerivAt (fun s ↦ (x s).velB) x'.velB t ∧
      HasDerivAt (fun s ↦ (x s).omegaB) x'.omegaB t ∧
      HasDerivAt (fun s ↦ (x s).eulerAngles) x'.eulerAngles t ∧
      HasDerivAt (fun s ↦ (x s).sphericalCoords) x'.sphericalCoords t := by
  rw [hasDerivAt_euclidean_iff (n := 14), hasDerivAt_euclidean_iff (n := 3),
    hasDerivAt_euclidean_iff (n := 3), hasDerivAt_euclidean_iff (n := 3),
    hasDerivAt_euclidean_iff (n := 3)]
  constructor
  · intro h
    refine ⟨h 0, h 1, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; exacts [h 2, h 3, h 4]
    · fin_cases i; exacts [h 5, h 6, h 7]
    · fin_cases i; exacts [h 8, h 9, h 10]
    · fin_cases i; exacts [h 11, h 12, h 13]
  · rintro ⟨h0, h1, hv, hω, hqa, hqs⟩ i
    fin_cases i <;>
      first | exact h0 | exact h1 | exact hv _ | exact hω _ | exact hqa _ | exact hqs _

/-- Aircraft position $\mathbf{p}_{\mathrm{aircraft}}^{\mathcal{W}}$ in the wind frame computed
from `Papers.arxiv_2407_14258.DiffState`. -/
noncomputable def DiffState.posW (x : DiffState) : ℝ³ :=
  sphericalPosW x.azimuth x.elevation x.radialDist

/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.posW`. -/
theorem DiffState.posW_def (x : DiffState) :
    x.posW = sphericalPosW x.azimuth x.elevation x.radialDist := rfl

/-- Aircraft linear velocity $\mathbf{v}_{\mathrm{aircraft}}^{\mathcal{W}}$ in the wind frame
for wind-frame azimuth $\zeta$:
$\mathbf{v}_{\mathrm{aircraft}}^{\mathcal{W}} =
(\mathrm{R}_{\mathcal{O}}^{\mathcal{W}})^{-1} \mathrm{R}_{\mathcal{O}}^{\mathcal{B}}
\mathbf{v}_{\mathrm{aircraft}}^{\mathcal{B}}$ ($\mathcal{B} \to \mathcal{O} \to \mathcal{W}$). -/
noncomputable def DiffState.velW (x : DiffState) (ζ : ℝ) : ℝ³ :=
  so3LinearIsometryEquiv ((windFrameOW ζ)⁻¹ * attitudeOB x.roll x.pitch x.yaw) x.velB

/-- Definitional unfolding of `Papers.arxiv_2407_14258.DiffState.velW`. -/
theorem DiffState.velW_def (x : DiffState) (ζ : ℝ) :
    x.velW ζ =
      so3LinearIsometryEquiv ((windFrameOW ζ)⁻¹ * attitudeOB x.roll x.pitch x.yaw) x.velB :=
  rfl

/-- Algebraic state vector $\mathbf{z} = (\phi_N, \theta_N, T)^\top \in \mathbb{R}^3$. -/
abbrev AlgState : Type := Fin 3 → ℝ

/-- Control input vector $\mathbf{u} = (\tau_{\mathrm{generator}}, \delta_{\mathrm{aileron}},
\delta_{\mathrm{elevator}}, \delta_{\mathrm{rudder}})^\top \in \mathbb{R}^4$. -/
@[ext]
structure CtrlInput where
  /-- Generator/motor torque $\tau_{\mathrm{generator}}$ ($\mathrm{N}\,\mathrm{m}$). -/
  tauGen : ℝ
  /-- Aileron deflection $\delta_{\mathrm{aileron}}$ ($\mathrm{rad}$). -/
  deltaAileron : ℝ
  /-- Elevator deflection $\delta_{\mathrm{elevator}}$ ($\mathrm{rad}$). -/
  deltaElevator : ℝ
  /-- Rudder deflection $\delta_{\mathrm{rudder}}$ ($\mathrm{rad}$). -/
  deltaRudder : ℝ

instance : Zero CtrlInput where
  zero := ⟨0, 0, 0, 0⟩

/-- Auxiliary fictitious homotopy control vector $\hat{\mathbf{u}} =
(\mathbf{f}_{\mathrm{fict}}^{\mathcal{B},\top},
\boldsymbol{\tau}_{\mathrm{fict}}^{\mathcal{B},\top},
f_{\mathrm{aircraft,prop}}^{\mathcal{B}})^\top \in \mathbb{R}^7$. -/
@[ext]
structure HomotopyAuxInput where
  /-- Fictitious body-frame force $\mathbf{f}_{\mathrm{fict}}^{\mathcal{B}}$. -/
  fictForceB : ℝ³
  /-- Fictitious body-frame torque $\boldsymbol{\tau}_{\mathrm{fict}}^{\mathcal{B}}$. -/
  fictTorqueB : ℝ³
  /-- Non-physical $x^{\mathcal{B}}$-axis propulsion/brake force
  $f_{\mathrm{prop}}^{\mathcal{B}}$. -/
  propForceB : ℝ

instance : Zero HomotopyAuxInput where
  zero := ⟨0, 0, 0⟩

/-- Augmented homotopy control vector $\tilde{\mathbf{u}} = (\mathbf{u}^\top,
\hat{\mathbf{u}}^\top)^\top \in \mathbb{R}^{11}$. -/
@[ext]
structure HomotopyCtrlInput where
  /-- Physical aircraft and generator control inputs $\mathbf{u}$. -/
  base : CtrlInput
  /-- Auxiliary homotopy fictitious force, torque, and propulsion inputs $\hat{\mathbf{u}}$. -/
  aux : HomotopyAuxInput

instance : Zero HomotopyCtrlInput where
  zero := ⟨0, 0⟩

/-- Homotopy parameter vector $\mathbf{\Phi} = (\Phi_1, \Phi_2, \Phi_3)^\top \in \mathbb{R}^3$
for the 3-stage homotopy OCP (`\label{eq:ocp_homotopy}`, $n_\Phi = 3$). -/
@[ext]
structure HomotopyParams where
  /-- Stage 1 parameter $\Phi_1$: interpolates aerodynamic and fictitious forces/torques. -/
  phi1 : ℝ
  /-- Stage 2 parameter $\Phi_2$: scales auxiliary body $x$-axis propulsion/brake force. -/
  phi2 : ℝ
  /-- Stage 3 parameter $\Phi_3$: blends trajectory-tracking and power-harvesting objectives. -/
  phi3 : ℝ

instance : Zero HomotopyParams where
  zero := ⟨0, 0, 0⟩

/-- Zero homotopy parameter has `phi1 = 0`. -/
@[simp] theorem HomotopyParams.zero_phi1 : (0 : HomotopyParams).phi1 = 0 := rfl
/-- Zero homotopy parameter has `phi2 = 0`. -/
@[simp] theorem HomotopyParams.zero_phi2 : (0 : HomotopyParams).phi2 = 0 := rfl
/-- Zero homotopy parameter has `phi3 = 0`. -/
@[simp] theorem HomotopyParams.zero_phi3 : (0 : HomotopyParams).phi3 = 0 := rfl

/-- Box admissibility $\underline{\mathbf{\Phi}} \le \mathbf{\Phi} \le \overline{\mathbf{\Phi}}$
for homotopy parameters. -/
def HomotopyParams.inBox (lb ub Φ : HomotopyParams) : Prop :=
  lb.phi1 ≤ Φ.phi1 ∧ Φ.phi1 ≤ ub.phi1 ∧
  lb.phi2 ≤ Φ.phi2 ∧ Φ.phi2 ≤ ub.phi2 ∧
  lb.phi3 ≤ Φ.phi3 ∧ Φ.phi3 ≤ ub.phi3

/-- Definitional unfolding of `Papers.arxiv_2407_14258.HomotopyParams.inBox`. -/
theorem HomotopyParams.inBox_iff (lb ub Φ : HomotopyParams) :
    HomotopyParams.inBox lb ub Φ ↔
      lb.phi1 ≤ Φ.phi1 ∧ Φ.phi1 ≤ ub.phi1 ∧
      lb.phi2 ≤ Φ.phi2 ∧ Φ.phi2 ≤ ub.phi2 ∧
      lb.phi3 ≤ Φ.phi3 ∧ Φ.phi3 ≤ ub.phi3 := Iff.rfl

/-- Unit-cube homotopy box $[0, 1]^3$ lower bound $(0, 0, 0)$. -/
def HomotopyParams.unitLower : HomotopyParams := ⟨0, 0, 0⟩
/-- Unit-cube homotopy box $[0, 1]^3$ upper bound $(1, 1, 1)$. -/
def HomotopyParams.unitUpper : HomotopyParams := ⟨1, 1, 1⟩

/-- Definitional unfolding of `Papers.arxiv_2407_14258.HomotopyParams.unitLower`. -/
theorem HomotopyParams.unitLower_def : HomotopyParams.unitLower = ⟨0, 0, 0⟩ := rfl
/-- Definitional unfolding of `Papers.arxiv_2407_14258.HomotopyParams.unitUpper`. -/
theorem HomotopyParams.unitUpper_def : HomotopyParams.unitUpper = ⟨1, 1, 1⟩ := rfl

/-- Zero lies inside the unit homotopy box $[0, 1]^3$. -/
theorem HomotopyParams.zero_inBox_unit :
    HomotopyParams.inBox HomotopyParams.unitLower HomotopyParams.unitUpper 0 := by
  rw [HomotopyParams.inBox_iff]
  dsimp [HomotopyParams.unitLower, HomotopyParams.unitUpper]
  norm_num

/-- Stage 1 parameter $(1, 0, 1)$ lies inside the unit homotopy box $[0, 1]^3$. -/
theorem HomotopyParams.stageOne_inBox_unit :
    HomotopyParams.inBox HomotopyParams.unitLower HomotopyParams.unitUpper ⟨1, 0, 1⟩ := by
  rw [HomotopyParams.inBox_iff]
  dsimp [HomotopyParams.unitLower, HomotopyParams.unitUpper]
  norm_num

/-- Penalty inner product $\mathbf{s}^\top \mathbf{\Phi}$ in `\label{eq:ocp_homotopy}`. -/
def homotopyPenalty (s Φ : HomotopyParams) : ℝ :=
  s.phi1 * Φ.phi1 + s.phi2 * Φ.phi2 + s.phi3 * Φ.phi3

/-- Definitional unfolding of `Papers.arxiv_2407_14258.homotopyPenalty`. -/
theorem homotopyPenalty_def (s Φ : HomotopyParams) :
    homotopyPenalty s Φ = s.phi1 * Φ.phi1 + s.phi2 * Φ.phi2 + s.phi3 * Φ.phi3 := rfl

/-- Homotopy penalty vanishes at $\mathbf{\Phi} = 0$. -/
@[simp]
theorem homotopyPenalty_zero_right (s : HomotopyParams) : homotopyPenalty s 0 = 0 := by
  rw [homotopyPenalty_def]
  simp

/-- For positive penalty weights $\mathbf{s} > 0$ and nonnegative $\mathbf{\Phi} \ge 0$, the
penalty $\mathbf{s}^\top \mathbf{\Phi}$ is nonnegative. -/
theorem homotopyPenalty_nonneg {s Φ : HomotopyParams}
    (hs1 : 0 < s.phi1) (hs2 : 0 < s.phi2) (hs3 : 0 < s.phi3)
    (h1 : 0 ≤ Φ.phi1) (h2 : 0 ≤ Φ.phi2) (h3 : 0 ≤ Φ.phi3) :
    0 ≤ homotopyPenalty s Φ := by
  rw [homotopyPenalty_def]
  have hp1 : 0 ≤ s.phi1 * Φ.phi1 := mul_nonneg (le_of_lt hs1) h1
  have hp2 : 0 ≤ s.phi2 * Φ.phi2 := mul_nonneg (le_of_lt hs2) h2
  have hp3 : 0 ≤ s.phi3 * Φ.phi3 := mul_nonneg (le_of_lt hs3) h3
  linarith

/-- For strictly positive penalty weights $\mathbf{s} > 0$ and $\mathbf{\Phi} \ge 0$, the penalty
$\mathbf{s}^\top \mathbf{\Phi}$ vanishes if and only if $\mathbf{\Phi} = 0$. -/
theorem homotopyPenalty_eq_zero_iff {s Φ : HomotopyParams}
    (hs1 : 0 < s.phi1) (hs2 : 0 < s.phi2) (hs3 : 0 < s.phi3)
    (h1 : 0 ≤ Φ.phi1) (h2 : 0 ≤ Φ.phi2) (h3 : 0 ≤ Φ.phi3) :
    homotopyPenalty s Φ = 0 ↔ Φ = 0 := by
  rw [homotopyPenalty_def]
  have hp1 : 0 ≤ s.phi1 * Φ.phi1 := mul_nonneg (le_of_lt hs1) h1
  have hp2 : 0 ≤ s.phi2 * Φ.phi2 := mul_nonneg (le_of_lt hs2) h2
  have hp3 : 0 ≤ s.phi3 * Φ.phi3 := mul_nonneg (le_of_lt hs3) h3
  constructor
  · intro hsum
    have hz1 : s.phi1 * Φ.phi1 = 0 := by linarith
    have hz2 : s.phi2 * Φ.phi2 = 0 := by linarith
    have hz3 : s.phi3 * Φ.phi3 = 0 := by linarith
    have hφ1 : Φ.phi1 = 0 := (mul_eq_zero.mp hz1).resolve_left (ne_of_gt hs1)
    have hφ2 : Φ.phi2 = 0 := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hs2)
    have hφ3 : Φ.phi3 = 0 := (mul_eq_zero.mp hz3).resolve_left (ne_of_gt hs3)
    ext <;> assumption
  · rintro rfl
    simp

end StateAndControlCarriers

section AeroAndWindModels

/-- Geometric reference lengths and surface polynomial model for aerodynamic force and torque
computation (Section 2.3). -/
@[ext]
structure AeroSurfaceSpec where
  /-- Quadratic aerodynamic coefficient polynomials for wing, elevator, and rudder. -/
  wing : WingAeroModel
  /-- Wing reference area $S$ ($\mathrm{m}^2$). -/
  wingArea : ℝ
  /-- Wing span $b$ ($\mathrm{m}$); $42.5\,\mathrm{m}$ for MegPapers.arxiv_2407_14258. -/
  wingSpan : ℝ
  /-- Mean aerodynamic chord $c$ ($\mathrm{m}$). -/
  meanChord : ℝ
  /-- Elevator-to-wing reference area ratio. -/
  elevAreaRatio : ℝ
  /-- Rudder-to-wing reference area ratio. -/
  rudderAreaRatio : ℝ
  /-- Aileron roll moment control derivative $C_{l,\delta_a}$. -/
  aileronRollGain : ℝ
  /-- Elevator pitching moment control derivative $C_{m,\delta_e}$. -/
  elevatorPitchGain : ℝ
  /-- Rudder yaw moment control derivative $C_{n,\delta_r}$. -/
  rudderYawGain : ℝ
  /-- Positivity of wing reference area. -/
  wingArea_pos : 0 < wingArea
  /-- Positivity of wing span. -/
  wingSpan_pos : 0 < wingSpan
  /-- Positivity of mean aerodynamic chord. -/
  meanChord_pos : 0 < meanChord
  /-- Nonnegativity of elevator area ratio. -/
  elevAreaRatio_nonneg : 0 ≤ elevAreaRatio
  /-- Nonnegativity of rudder area ratio. -/
  rudderAreaRatio_nonneg : 0 ≤ rudderAreaRatio

/-- Body-frame aerodynamic force and torque $(\mathbf{f}_{\mathrm{aero}}^{\mathcal{B}},
\boldsymbol{\tau}_{\mathrm{aero}}^{\mathcal{B}})$ computed from dynamic pressure
$\frac{1}{2} \rho \|\mathbf{v}_a^{\mathcal{B}}\|^2$, `Papers.arxiv_2407_14258.angleOfAttack`,
`Papers.arxiv_2407_14258.sideslipAngle`,
polynomial coefficients `Papers.arxiv_2407_14258.aeroPolyEval`, and control surface deflections
$\delta$. -/
noncomputable def aeroForceTorqueB (aero : AeroSurfaceSpec) (airDensity : ℝ) (vAppB : ℝ³)
    (u : CtrlInput) : ℝ³ × ℝ³ :=
  let qDyn := (1 / 2 : ℝ) * airDensity * ‖vAppB‖ ^ 2
  let α := angleOfAttack vAppB
  let β := sideslipAngle vAppB
  let cL := aeroPolyEval aero.wing.wingLift α +
    aero.elevAreaRatio * aeroPolyEval aero.wing.elevLift α
  let cD := aeroPolyEval aero.wing.wingDrag α +
    aero.elevAreaRatio * aeroPolyEval aero.wing.elevDrag α +
    aero.rudderAreaRatio * aeroPolyEval aero.wing.rudderDrag β
  let cY := aero.rudderAreaRatio * aeroPolyEval aero.wing.rudderLift β
  let cM := aeroPolyEval aero.wing.wingPitchMoment α +
    aero.elevatorPitchGain * u.deltaElevator
  let cRoll := aero.aileronRollGain * u.deltaAileron
  let cYaw := aero.rudderAreaRatio * aeroPolyEval aero.wing.rudderLift β +
    aero.rudderYawGain * u.deltaRudder
  let vDir := if ‖vAppB‖ = 0 then 0 else (1 / ‖vAppB‖) • vAppB
  let liftDir : ℝ³ := toLp 2 ![-Real.sin α, 0, -Real.cos α]
  let sideDir : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let fAero := (-(qDyn * aero.wingArea * cD)) • vDir +
    (qDyn * aero.wingArea * cL) • liftDir +
    (qDyn * aero.wingArea * cY) • sideDir
  let tauAero : ℝ³ := toLp 2
    ![qDyn * aero.wingArea * aero.wingSpan * cRoll,
      qDyn * aero.wingArea * aero.meanChord * cM,
      qDyn * aero.wingArea * aero.wingSpan * cYaw]
  (fAero, tauAero)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.aeroForceTorqueB`. -/
theorem aeroForceTorqueB_def (aero : AeroSurfaceSpec) (airDensity : ℝ) (vAppB : ℝ³)
    (u : CtrlInput) :
    aeroForceTorqueB aero airDensity vAppB u =
      let qDyn := (1 / 2 : ℝ) * airDensity * ‖vAppB‖ ^ 2
      let α := angleOfAttack vAppB
      let β := sideslipAngle vAppB
      let cL := aeroPolyEval aero.wing.wingLift α +
        aero.elevAreaRatio * aeroPolyEval aero.wing.elevLift α
      let cD := aeroPolyEval aero.wing.wingDrag α +
        aero.elevAreaRatio * aeroPolyEval aero.wing.elevDrag α +
        aero.rudderAreaRatio * aeroPolyEval aero.wing.rudderDrag β
      let cY := aero.rudderAreaRatio * aeroPolyEval aero.wing.rudderLift β
      let cM := aeroPolyEval aero.wing.wingPitchMoment α +
        aero.elevatorPitchGain * u.deltaElevator
      let cRoll := aero.aileronRollGain * u.deltaAileron
      let cYaw := aero.rudderAreaRatio * aeroPolyEval aero.wing.rudderLift β +
        aero.rudderYawGain * u.deltaRudder
      let vDir := if ‖vAppB‖ = 0 then 0 else (1 / ‖vAppB‖) • vAppB
      let liftDir : ℝ³ := toLp 2 ![-Real.sin α, 0, -Real.cos α]
      let sideDir : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 1
      ((-(qDyn * aero.wingArea * cD)) • vDir +
        (qDyn * aero.wingArea * cL) • liftDir +
        (qDyn * aero.wingArea * cY) • sideDir,
        toLp 2
          ![qDyn * aero.wingArea * aero.wingSpan * cRoll,
            qDyn * aero.wingArea * aero.meanChord * cM,
            qDyn * aero.wingArea * aero.wingSpan * cYaw]) := rfl

/-- Zero apparent velocity yields zero aerodynamic force and torque. -/
@[simp]
theorem aeroForceTorqueB_zero_vel (aero : AeroSurfaceSpec) (airDensity : ℝ) (u : CtrlInput) :
    aeroForceTorqueB aero airDensity 0 u = (0, 0) := by
  rw [aeroForceTorqueB_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, neg_zero, zero_smul, ↓reduceIte, add_zero]
  ext i <;> fin_cases i <;> rfl

/-- Zero air density yields zero aerodynamic force and torque. -/
@[simp]
theorem aeroForceTorqueB_zero_density (aero : AeroSurfaceSpec) (vAppB : ℝ³) (u : CtrlInput) :
    aeroForceTorqueB aero 0 vAppB u = (0, 0) := by
  rw [aeroForceTorqueB_def]
  simp only [mul_zero, zero_mul, neg_zero, zero_smul, add_zero]
  ext i <;> fin_cases i <;> rfl

/-- Logarithmic atmospheric wind-shear profile specification (Section 4):
$v_{\mathrm{wind}}(z) = v_{\mathrm{ref}} \frac{\ln(\max(z, z_0) / z_0)}{\ln(z_{\mathrm{ref}}/z_0)}
\mathbf{E}_1^{\mathcal{W}}$. -/
@[ext]
structure LogWindSpec where
  /-- Wind direction azimuth $\zeta$ relative to inertial $x$-axis. -/
  windDirAzimuth : ℝ
  /-- Reference wind speed $v_{\mathrm{ref}}$ at height $z_{\mathrm{ref}}$ ($\mathrm{m/s}$). -/
  refSpeed : ℝ
  /-- Reference altitude $z_{\mathrm{ref}}$ ($\mathrm{m}$). -/
  refHeight : ℝ
  /-- Surface roughness length $z_0$ ($\mathrm{m}$). -/
  roughnessLength : ℝ
  /-- Nonnegativity of reference wind speed. -/
  refSpeed_nonneg : 0 ≤ refSpeed
  /-- Positivity of surface roughness length. -/
  roughnessLength_pos : 0 < roughnessLength
  /-- Reference height strictly exceeds roughness length ($z_0 < z_{\mathrm{ref}}$). -/
  roughness_lt_refHeight : roughnessLength < refHeight

/-- Scalar logarithmic wind-shear speed at wind-frame height $z$, guarded below roughness length
$z_0$ via $\max(z, z_0)$ to avoid logarithmic sign artifacts. -/
noncomputable def logWindSpeed (w : LogWindSpec) (z : ℝ) : ℝ :=
  w.refSpeed * (Real.log (max z w.roughnessLength / w.roughnessLength) /
    Real.log (w.refHeight / w.roughnessLength))

/-- Definitional unfolding of `Papers.arxiv_2407_14258.logWindSpeed`. -/
theorem logWindSpeed_def (w : LogWindSpec) (z : ℝ) :
    logWindSpeed w z =
      w.refSpeed * (Real.log (max z w.roughnessLength / w.roughnessLength) /
        Real.log (w.refHeight / w.roughnessLength)) := rfl

/-- At reference height $z_{\mathrm{ref}}$, `Papers.arxiv_2407_14258.logWindSpeed` equals
`w.refSpeed`. -/
@[simp]
theorem logWindSpeed_refHeight (w : LogWindSpec) :
    logWindSpeed w w.refHeight = w.refSpeed := by
  rw [logWindSpeed_def, max_eq_left (le_of_lt w.roughness_lt_refHeight)]
  have hgt : 1 < w.refHeight / w.roughnessLength :=
    (one_lt_div w.roughnessLength_pos).mpr w.roughness_lt_refHeight
  have hlog : Real.log (w.refHeight / w.roughnessLength) ≠ 0 :=
    ne_of_gt (Real.log_pos hgt)
  rw [div_self hlog, mul_one]

/-- At or below roughness height $z \le z_0$, `Papers.arxiv_2407_14258.logWindSpeed` vanishes. -/
theorem logWindSpeed_eq_zero_of_le (w : LogWindSpec) {z : ℝ} (hz : z ≤ w.roughnessLength) :
    logWindSpeed w z = 0 := by
  rw [logWindSpeed_def, max_eq_right hz, div_self (ne_of_gt w.roughnessLength_pos),
    Real.log_one, zero_div, mul_zero]

/-- `Papers.arxiv_2407_14258.logWindSpeed` is always nonnegative. -/
theorem logWindSpeed_nonneg (w : LogWindSpec) (z : ℝ) : 0 ≤ logWindSpeed w z := by
  rw [logWindSpeed_def]
  have hnum : 0 ≤ Real.log (max z w.roughnessLength / w.roughnessLength) :=
    Real.log_nonneg ((one_le_div w.roughnessLength_pos).mpr (le_max_right z w.roughnessLength))
  have hden : 0 < Real.log (w.refHeight / w.roughnessLength) :=
    Real.log_pos ((one_lt_div w.roughnessLength_pos).mpr w.roughness_lt_refHeight)
  exact mul_nonneg w.refSpeed_nonneg (div_nonneg hnum (le_of_lt hden))

/-- Wind-frame velocity vector $\mathbf{v}_{\mathrm{wind}}^{\mathcal{W}}(z) =
v_{\mathrm{wind}}(z) \mathbf{E}_1^{\mathcal{W}}$. -/
noncomputable def logWindVelW (w : LogWindSpec) (z : ℝ) : ℝ³ :=
  logWindSpeed w z • EuclideanSpace.basisFun (Fin 3) ℝ 0

/-- Definitional unfolding of `Papers.arxiv_2407_14258.logWindVelW`. -/
theorem logWindVelW_def (w : LogWindSpec) (z : ℝ) :
    logWindVelW w z = logWindSpeed w z • EuclideanSpace.basisFun (Fin 3) ℝ 0 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.logWindVelW`. -/
@[simp]
theorem logWindVelW_apply (w : LogWindSpec) (z : ℝ) (i : Fin 3) :
    (logWindVelW w z).ofLp i = if i = 0 then logWindSpeed w z else 0 := by
  rw [logWindVelW_def, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Pi.single_apply]
  fin_cases i <;> simp

end AeroAndWindModels

section PlantAndDAEDynamics

/-- Selection between the quasi-static flexible tether model (Section 2.5) and the simplified
rigid-tether ablation model (Section 4.1). -/
inductive TetherMode where
  /-- Full quasi-static flexible tether shooting model including drag and gravity. -/
  | flexible
  /-- Simplified rigid-tether shooting model with whole-tether drag applied at the aircraft. -/
  | rigidAblation
  deriving DecidableEq

/-- Complete physical AWES plant specification combining rigid-body aircraft, aerodynamic surfaces,
1-DOF winch, flexible/rigid tether, logarithmic wind profile, and atmospheric density profile. -/
@[ext]
structure AWESPlant where
  /-- Rigid-body aircraft mass and inertia parameters. -/
  aircraft : AircraftParams
  /-- Aerodynamic surface geometry and static polynomial model. -/
  aero : AeroSurfaceSpec
  /-- 1-DOF winch and generator parameters. -/
  winch : WinchParams
  /-- Tether discretization and material parameters. -/
  tether : TetherParams
  /-- Logarithmic atmospheric wind-shear specification. -/
  wind : LogWindSpec
  /-- Air density function $\rho(z)$ ($\mathrm{kg}/\mathrm{m}^3$) in wind-frame height $z$. -/
  airDensity : ℝ → ℝ

/-- Body-frame apparent wind velocity at state `x` for `Papers.arxiv_2407_14258.AWESPlant`. -/
noncomputable def plantApparentVelB (plant : AWESPlant) (x : DiffState) : ℝ³ :=
  apparentVelB x.roll x.pitch x.yaw plant.wind.windDirAzimuth (x.velW plant.wind.windDirAzimuth)
    (logWindVelW plant.wind (x.posW.ofLp 2))

/-- Definitional unfolding of `Papers.arxiv_2407_14258.plantApparentVelB`. -/
theorem plantApparentVelB_def (plant : AWESPlant) (x : DiffState) :
    plantApparentVelB plant x =
      apparentVelB x.roll x.pitch x.yaw plant.wind.windDirAzimuth
        (x.velW plant.wind.windDirAzimuth) (logWindVelW plant.wind (x.posW.ofLp 2)) := rfl

/-- Aircraft-end tether constraint force $\mathbf{f}_0$ and shooting residual
$\mathbf{g}(\mathbf{x}, \mathbf{z})$ under flexible or rigid-ablation mode. -/
noncomputable def plantTetherEndForceAndResidual (plant : AWESPlant) (mode : TetherMode)
    (x : DiffState) (z : AlgState) : ℝ³ × ℝ³ :=
  let lTether := tetherLength plant.winch.radius x.thetaWinch
  let p_a := x.posW
  let v_a := x.velW plant.wind.windDirAzimuth
  match mode with
  | .flexible =>
      let res := tetherShootChain plant.tether lTether p_a v_a plant.airDensity
        (logWindVelW plant.wind) z
      (res.1, p_a - res.2)
  | .rigidAblation =>
      let res := rigidTetherShoot plant.tether lTether p_a v_a z
      (res.1, p_a - res.2)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.plantTetherEndForceAndResidual` in flexible
mode. -/
theorem plantTetherEndForceAndResidual_flexible (plant : AWESPlant) (x : DiffState)
    (z : AlgState) :
    plantTetherEndForceAndResidual plant .flexible x z =
      let res := tetherShootChain plant.tether (tetherLength plant.winch.radius x.thetaWinch)
        x.posW (x.velW plant.wind.windDirAzimuth) plant.airDensity (logWindVelW plant.wind) z
      (res.1, x.posW - res.2) := rfl

/-- Definitional unfolding of `Papers.arxiv_2407_14258.plantTetherEndForceAndResidual` in rigid
ablation mode. -/
theorem plantTetherEndForceAndResidual_rigid (plant : AWESPlant) (x : DiffState)
    (z : AlgState) :
    plantTetherEndForceAndResidual plant .rigidAblation x z =
      let res := rigidTetherShoot plant.tether (tetherLength plant.winch.radius x.thetaWinch)
        x.posW (x.velW plant.wind.windDirAzimuth) z
      (res.1, x.posW - res.2) := rfl

/-- Effective body-frame aerodynamic force and torque (with homotopy blending) and total
body-frame tether force (adding `Papers.arxiv_2407_14258.rigidTetherWholeDrag` and
`Papers.arxiv_2407_14258.rigidTetherWholeGravity`
when `mode = .rigidAblation`). -/
noncomputable def plantEffectiveAeroAndTetherB (plant : AWESPlant) (mode : TetherMode)
    (Φ : HomotopyParams) (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) :
    (ℝ³ × ℝ³) × ℝ³ :=
  let vAppB := plantApparentVelB plant x
  let rho := plant.airDensity (x.posW.ofLp 2)
  let fAeroTau0 := aeroForceTorqueB plant.aero rho vAppB u.base
  let fAeroTau :=
    ((1 - Φ.phi1) • fAeroTau0.1 + Φ.phi1 • u.aux.fictForceB +
        (Φ.phi2 * u.aux.propForceB) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
      (1 - Φ.phi1) • fAeroTau0.2 + Φ.phi1 • u.aux.fictTorqueB)
  let f0 := (plantTetherEndForceAndResidual plant mode x z).1
  let fTetherBase := aircraftTetherForceB x.roll x.pitch x.yaw plant.wind.windDirAzimuth f0
  let fTetherB := match mode with
    | .flexible => fTetherBase
    | .rigidAblation =>
        let vAppW := apparentVelW (x.velW plant.wind.windDirAzimuth)
          (logWindVelW plant.wind (x.posW.ofLp 2))
        let vAppPerpW := velNormal x.posW vAppW
        let lTether := tetherLength plant.winch.radius x.thetaWinch
        let fDragW := rigidTetherWholeDrag rho plant.tether.dragCoeff lTether
          plant.tether.diameter vAppPerpW
        let fGravW := rigidTetherWholeGravity plant.tether.density lTether plant.tether.gravity
        let fRigidB := so3LinearIsometryEquiv
          ((attitudeOB x.roll x.pitch x.yaw)⁻¹ * windFrameOW plant.wind.windDirAzimuth)
          (fDragW + fGravW)
        fTetherBase + fRigidB
  (fAeroTau, fTetherB)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.plantEffectiveAeroAndTetherB`. -/
theorem plantEffectiveAeroAndTetherB_def (plant : AWESPlant) (mode : TetherMode)
    (Φ : HomotopyParams) (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) :
    plantEffectiveAeroAndTetherB plant mode Φ x u z =
      let vAppB := plantApparentVelB plant x
      let rho := plant.airDensity (x.posW.ofLp 2)
      let fAeroTau0 := aeroForceTorqueB plant.aero rho vAppB u.base
      let fAeroTau :=
        ((1 - Φ.phi1) • fAeroTau0.1 + Φ.phi1 • u.aux.fictForceB +
            (Φ.phi2 * u.aux.propForceB) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
          (1 - Φ.phi1) • fAeroTau0.2 + Φ.phi1 • u.aux.fictTorqueB)
      let f0 := (plantTetherEndForceAndResidual plant mode x z).1
      let fTetherBase := aircraftTetherForceB x.roll x.pitch x.yaw plant.wind.windDirAzimuth f0
      let fTetherB := match mode with
        | .flexible => fTetherBase
        | .rigidAblation =>
            let vAppW := apparentVelW (x.velW plant.wind.windDirAzimuth)
              (logWindVelW plant.wind (x.posW.ofLp 2))
            let vAppPerpW := velNormal x.posW vAppW
            let lTether := tetherLength plant.winch.radius x.thetaWinch
            let fDragW := rigidTetherWholeDrag rho plant.tether.dragCoeff lTether
              plant.tether.diameter vAppPerpW
            let fGravW := rigidTetherWholeGravity plant.tether.density lTether plant.tether.gravity
            let fRigidB := so3LinearIsometryEquiv
              ((attitudeOB x.roll x.pitch x.yaw)⁻¹ * windFrameOW plant.wind.windDirAzimuth)
              (fDragW + fGravW)
            fTetherBase + fRigidB
      (fAeroTau, fTetherB) := rfl

/-- At $\mathbf{\Phi} = 0$, `Papers.arxiv_2407_14258.plantEffectiveAeroAndTetherB` is independent
of the auxiliary
homotopy controls `u.aux`. -/
theorem plantEffectiveAeroAndTetherB_zero (plant : AWESPlant) (mode : TetherMode)
    (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) :
    plantEffectiveAeroAndTetherB plant mode 0 x u z =
      plantEffectiveAeroAndTetherB plant mode 0 x ⟨u.base, 0⟩ z := by
  dsimp only [plantEffectiveAeroAndTetherB]
  simp only [HomotopyParams.zero_phi1, HomotopyParams.zero_phi2, zero_smul, zero_mul, add_zero]

/-- At Stage 1 ($\Phi_1 = 1$, $\Phi_2 = 0$), the effective aircraft force and torque in
`Papers.arxiv_2407_14258.plantEffectiveAeroAndTetherB` depend solely on the fictitious inputs
$\mathbf{f}_{\mathrm{fict}}$ and $\boldsymbol{\tau}_{\mathrm{fict}}$. -/
theorem homotopyAeroForceTorque_stageOne (plant : AWESPlant) (mode : TetherMode) (Φ3 : ℝ)
    (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) :
    (plantEffectiveAeroAndTetherB plant mode ⟨1, 0, Φ3⟩ x u z).1 =
      (u.aux.fictForceB, u.aux.fictTorqueB) := by
  dsimp only [plantEffectiveAeroAndTetherB]
  ext <;> simp

/-- Semi-explicit differential right-hand side $\mathbf{f}(\mathbf{x}, \tilde{\mathbf{u}},
\mathbf{z}, \mathbf{\Phi})$ uniting winch, rigid-body
dynamics, Euler
kinematics, and spherical kinematics. -/
noncomputable def awesDiffRhs (plant : AWESPlant) (mode : TetherMode) (Φ : HomotopyParams)
    (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) : DiffState :=
  let eff := plantEffectiveAeroAndTetherB plant mode Φ x u z
  let fAeroB := eff.1.1
  let tauAeroB := eff.1.2
  let fTetherB := eff.2
  let fWinchNorm := ‖winchForceN z‖
  let fTotalB := totalAircraftForceB fAeroB fTetherB plant.aircraft.mass plant.tether.gravity
    x.roll x.pitch x.yaw
  let vW := x.velW plant.wind.windDirAzimuth
  { thetaWinch := x.thetaWinchDot
    thetaWinchDot := (plant.winch.radius * fWinchNorm - u.base.tauGen -
      plant.winch.damping * x.thetaWinchDot) / plant.winch.inertia
    velB := plant.aircraft.mass⁻¹ • fTotalB - cross3 x.omegaB x.velB
    omegaB := toLp 2 (plant.aircraft.inertia⁻¹ *ᵥ
      (tauAeroB - cross3 x.omegaB (toLp 2 (plant.aircraft.inertia *ᵥ x.omegaB.ofLp))).ofLp)
    eulerAngles := toLp 2 ((eulerBodyJacobian x.pitch x.yaw)⁻¹ *ᵥ x.omegaB.ofLp)
    sphericalCoords := toLp 2
      ((sphericalVelocityJacobianOrdered x.azimuth x.elevation x.radialDist)⁻¹ *ᵥ vW.ofLp) }

/-- Definitional unfolding of `Papers.arxiv_2407_14258.awesDiffRhs`. -/
theorem awesDiffRhs_def (plant : AWESPlant) (mode : TetherMode) (Φ : HomotopyParams)
    (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) :
    awesDiffRhs plant mode Φ x u z =
      let eff := plantEffectiveAeroAndTetherB plant mode Φ x u z
      let fTotalB := totalAircraftForceB eff.1.1 eff.2 plant.aircraft.mass plant.tether.gravity
        x.roll x.pitch x.yaw
      let vW := x.velW plant.wind.windDirAzimuth
      { thetaWinch := x.thetaWinchDot
        thetaWinchDot := (plant.winch.radius * ‖winchForceN z‖ - u.base.tauGen -
          plant.winch.damping * x.thetaWinchDot) / plant.winch.inertia
        velB := plant.aircraft.mass⁻¹ • fTotalB - cross3 x.omegaB x.velB
        omegaB := toLp 2 (plant.aircraft.inertia⁻¹ *ᵥ
          (eff.1.2 - cross3 x.omegaB (toLp 2 (plant.aircraft.inertia *ᵥ x.omegaB.ofLp))).ofLp)
        eulerAngles := toLp 2 ((eulerBodyJacobian x.pitch x.yaw)⁻¹ *ᵥ x.omegaB.ofLp)
        sphericalCoords := toLp 2
          ((sphericalVelocityJacobianOrdered x.azimuth x.elevation x.radialDist)⁻¹ *ᵥ
            vW.ofLp) } := rfl

/-- Semi-explicit algebraic residual $\mathbf{g}(\mathbf{x}, \mathbf{z})$. -/
noncomputable def awesAlgResidual (plant : AWESPlant) (mode : TetherMode)
    (x : DiffState) (z : AlgState) : ℝ³ :=
  (plantTetherEndForceAndResidual plant mode x z).2

/-- Definitional unfolding of `Papers.arxiv_2407_14258.awesAlgResidual`. -/
theorem awesAlgResidual_def (plant : AWESPlant) (mode : TetherMode)
    (x : DiffState) (z : AlgState) :
    awesAlgResidual plant mode x z = (plantTetherEndForceAndResidual plant mode x z).2 := rfl

/-- Trajectory time-derivative condition $\dot{\mathbf{x}}(t) =
\mathbf{f}(\mathbf{x}(t), \tilde{\mathbf{u}}(t), \mathbf{z}(t), \mathbf{\Phi})$. -/
def IsDiffStateDerivAt (plant : AWESPlant) (mode : TetherMode) (Φ : HomotopyParams)
    (x : ℝ → DiffState) (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ (x s).toEuclidean)
    (awesDiffRhs plant mode Φ (x t) (u t) (z t)).toEuclidean t

/-- Unfolding characterization of `Papers.arxiv_2407_14258.IsDiffStateDerivAt`. -/
theorem isDiffStateDerivAt_iff (plant : AWESPlant) (mode : TetherMode) (Φ : HomotopyParams)
    (x : ℝ → DiffState) (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState) (t : ℝ) :
    IsDiffStateDerivAt plant mode Φ x u z t ↔
      HasDerivAt (fun s ↦ (x s).toEuclidean)
        (awesDiffRhs plant mode Φ (x t) (u t) (z t)).toEuclidean t := Iff.rfl

private lemma hasDerivAt_inv_mulVec_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsUnit M.det) (v : Fin 3 → ℝ) :
    HasDerivAt f (toLp 2 (M⁻¹ *ᵥ v)) t ↔ M *ᵥ f'.ofLp = v := by
  constructor
  · intro h
    simpa only [ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
      Matrix.one_mulVec] using congrArg (M *ᵥ ·) (congrArg WithLp.ofLp (hf.unique h))
  · intro h
    have hq : f'.ofLp = M⁻¹ *ᵥ v := by
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM,
        Matrix.one_mulVec] using congrArg (M⁻¹ *ᵥ ·) h
    exact ((toLp_ofLp (p := 2) f').symm.trans (congrArg (toLp 2) hq)) ▸ hf

private lemma vec3_ofLp_eq (v : ℝ³) : ![v.ofLp 0, v.ofLp 1, v.ofLp 2] = v.ofLp := by
  ext i; fin_cases i <;> rfl

/-- **DAE Differential-Equation Equivalence Theorem**: away from the Euler gimbal-lock and
spherical-coordinate singularities ($\cos\theta \neq 0$, $r \neq 0$, $\cos\eta \neq 0$), a
trajectory solves $\dot{\mathbf{x}}(t) = \mathbf{f}(\mathbf{x}(t), \tilde{\mathbf{u}}(t),
\mathbf{z}(t), \mathbf{\Phi})$ at $t$ if and only if it simultaneously satisfies the winch
kinematics, 1-DOF winch equation, Newton–Euler translational and rotational
equations, Euler body-rate equation,
and spherical velocity equation. -/
theorem isDiffStateDerivAt_iff_awesEqs (plant : AWESPlant) (mode : TetherMode)
    (Φ : HomotopyParams) {x : ℝ → DiffState} {u : ℝ → HomotopyCtrlInput} {z : ℝ → AlgState}
    {t : ℝ} (hθ : Real.cos (x t).pitch ≠ 0) (hr : (x t).radialDist ≠ 0)
    (hη : Real.cos (x t).elevation ≠ 0)
    {thetaDDot : ℝ} {vB' ωB' q_a' q_s' : ℝ³}
    (hθw : HasDerivAt (fun s ↦ (x s).thetaWinchDot) thetaDDot t)
    (hvB : HasDerivAt (fun s ↦ (x s).velB) vB' t)
    (hωB : HasDerivAt (fun s ↦ (x s).omegaB) ωB' t)
    (hqa : HasDerivAt (fun s ↦ (x s).eulerAngles) q_a' t)
    (hqs : HasDerivAt (fun s ↦ (x s).sphericalCoords) q_s' t) :
    IsDiffStateDerivAt plant mode Φ x u z t ↔
      let eff := plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)
      let fTotalB := totalAircraftForceB eff.1.1 eff.2 plant.aircraft.mass plant.tether.gravity
        (x t).roll (x t).pitch (x t).yaw
      HasDerivAt (fun s ↦ (x s).thetaWinch) (x t).thetaWinchDot t ∧
      winchResidual plant.winch (x t).thetaWinchDot thetaDDot ‖winchForceN (z t)‖
        (u t).base.tauGen = 0 ∧
      newtonEulerTransResidual plant.aircraft.mass (x t).velB vB' (x t).omegaB fTotalB = 0 ∧
      newtonEulerRotResidual plant.aircraft.inertia (x t).omegaB ωB' eff.1.2 = 0 ∧
      eulerBodyJacobian (x t).pitch (x t).yaw *ᵥ q_a'.ofLp = (x t).omegaB.ofLp ∧
      sphericalVelocityJacobianOrdered (x t).azimuth (x t).elevation (x t).radialDist *ᵥ
        q_s'.ofLp = ((x t).velW plant.wind.windDirAzimuth).ofLp := by
  have heulDet : IsUnit (eulerBodyJacobian (x t).pitch (x t).yaw).det := by
    rw [det_eulerBodyJacobian, isUnit_iff_ne_zero]; exact hθ
  have hsphDet : IsUnit
      (sphericalVelocityJacobianOrdered (x t).azimuth (x t).elevation (x t).radialDist).det := by
    rw [det_sphericalVelocityJacobianOrdered, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero 2 hr) hη
  rw [IsDiffStateDerivAt, hasDerivAt_toEuclidean_iff]
  dsimp only [awesDiffRhs]
  have h2 : HasDerivAt (fun s ↦ (x s).thetaWinchDot)
      ((plant.winch.radius * ‖winchForceN (z t)‖ - (u t).base.tauGen -
        plant.winch.damping * (x t).thetaWinchDot) / plant.winch.inertia) t ↔
      winchResidual plant.winch (x t).thetaWinchDot thetaDDot ‖winchForceN (z t)‖
        (u t).base.tauGen = 0 := by
    rw [winchResidual_solve_accel]
    exact ⟨fun h ↦ hθw.unique h, fun h ↦ h ▸ hθw⟩
  have h3 : HasDerivAt (fun s ↦ (x s).velB)
      (plant.aircraft.mass⁻¹ •
          totalAircraftForceB
            (plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)).1.1
            (plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)).2
            plant.aircraft.mass plant.tether.gravity (x t).roll (x t).pitch (x t).yaw -
        cross3 (x t).omegaB (x t).velB) t ↔
      newtonEulerTransResidual plant.aircraft.mass (x t).velB vB' (x t).omegaB
        (totalAircraftForceB
          (plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)).1.1
          (plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)).2
          plant.aircraft.mass plant.tether.gravity (x t).roll (x t).pitch (x t).yaw) = 0 := by
    rw [newtonEulerTrans_eq_zero_iff]
    exact ⟨fun h ↦ hvB.unique h, fun h ↦ h ▸ hvB⟩
  have h4 : HasDerivAt (fun s ↦ (x s).omegaB)
      (toLp 2 (plant.aircraft.inertia⁻¹ *ᵥ
        ((plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)).1.2 -
          cross3 (x t).omegaB (toLp 2 (plant.aircraft.inertia *ᵥ (x t).omegaB.ofLp))).ofLp)) t ↔
      newtonEulerRotResidual plant.aircraft.inertia (x t).omegaB ωB'
        (plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)).1.2 = 0 := by
    rw [newtonEulerRot_eq_zero_iff]
    exact ⟨fun h ↦ hωB.unique h, fun h ↦ h ▸ hωB⟩
  rw [h2, h3, h4, hasDerivAt_inv_mulVec_iff hqa heulDet, hasDerivAt_inv_mulVec_iff hqs hsphDet]

/-- **6-DOF Inertial and Wind-Frame Transport Consistency Theorem**: along any solution to
$\dot{\mathbf{x}}(t) = \mathbf{f}(\mathbf{x}(t), \tilde{\mathbf{u}}(t), \mathbf{z}(t),
\mathbf{\Phi})$ away from Euler and spherical coordinate singularities ($\cos\theta \neq 0$,
$r \neq 0$, $\cos\eta \neq 0$), the wind-frame aircraft position derivative equals
`Papers.arxiv_2407_14258.DiffState.velW` and the wind-frame velocity derivative satisfies Newton's
second law
$m \dot{\mathbf{v}}^{\mathcal{W}} =
(\mathrm{R}_{\mathcal{O}}^{\mathcal{W}})^{-1} \mathrm{R}_{\mathcal{O}}^{\mathcal{B}}
\mathbf{f}_{\mathrm{total}}^{\mathcal{B}}$. -/
theorem isDiffStateDerivAt_implies_posW_and_velW_deriv (plant : AWESPlant) (mode : TetherMode)
    (Φ : HomotopyParams) {x : ℝ → DiffState} {u : ℝ → HomotopyCtrlInput} {z : ℝ → AlgState}
    {t : ℝ} (hθ : Real.cos (x t).pitch ≠ 0) (hr : (x t).radialDist ≠ 0)
    (hη : Real.cos (x t).elevation ≠ 0)
    (hdiff : IsDiffStateDerivAt plant mode Φ x u z t) :
    let eff := plantEffectiveAeroAndTetherB plant mode Φ (x t) (u t) (z t)
    let fTotalB := totalAircraftForceB eff.1.1 eff.2 plant.aircraft.mass plant.tether.gravity
      (x t).roll (x t).pitch (x t).yaw
    HasDerivAt (fun s ↦ (x s).posW) ((x t).velW plant.wind.windDirAzimuth) t ∧
    HasDerivAt (fun s ↦ (x s).velW plant.wind.windDirAzimuth)
      (plant.aircraft.mass⁻¹ •
        so3LinearIsometryEquiv ((windFrameOW plant.wind.windDirAzimuth)⁻¹ *
          attitudeOB (x t).roll (x t).pitch (x t).yaw) fTotalB) t := by
  intro eff fTotalB
  rcases (hasDerivAt_toEuclidean_iff.mp ((isDiffStateDerivAt_iff plant mode Φ x u z t).mp hdiff))
    with ⟨-, -, hvB, -, hqa, hqs⟩
  have hqa_i := hasDerivAt_euclidean_iff.mp hqa
  have hqs_i := hasDerivAt_euclidean_iff.mp hqs
  have heulDet : IsUnit (eulerBodyJacobian (x t).pitch (x t).yaw).det := by
    rw [det_eulerBodyJacobian, isUnit_iff_ne_zero]; exact hθ
  have hsphDet : IsUnit
      (sphericalVelocityJacobianOrdered (x t).azimuth (x t).elevation (x t).radialDist).det := by
    rw [det_sphericalVelocityJacobianOrdered, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero 2 hr) hη
  refine ⟨?_, ?_⟩
  · have hpos := hasDerivAt_sphericalPosW_ordered (hqs_i 0) (hqs_i 1) (hqs_i 2)
    rw [vec3_ofLp_eq] at hpos
    change HasDerivAt (fun s ↦ (x s).posW)
      (toLp 2 (sphericalVelocityJacobianOrdered (x t).azimuth (x t).elevation (x t).radialDist *ᵥ
        (awesDiffRhs plant mode Φ (x t) (u t) (z t)).sphericalCoords.ofLp)) t at hpos
    rw [awesDiffRhs_def] at hpos
    dsimp only at hpos
    rw [ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hsphDet, Matrix.one_mulVec,
      toLp_ofLp] at hpos
    exact hpos
  · have hNE := @newtonEulerTrans_attitudeOB_iff_body
      (fun s ↦ (x s).eulerAngles.ofLp 0) (fun s ↦ (x s).eulerAngles.ofLp 1)
      (fun s ↦ (x s).eulerAngles.ofLp 2) _ _ _ t plant.aircraft.mass (fun s ↦ (x s).velB)
      (fun s ↦ so3LinearIsometryEquiv (attitudeOB (x s).roll (x s).pitch (x s).yaw) (x s).velB)
      _ fTotalB (hqa_i 0) (hqa_i 1) (hqa_i 2) hvB (fun _ ↦ rfl)
    let ωRHS := toLp 2 (eulerBodyJacobian (x t).pitch (x t).yaw *ᵥ
      ![(awesDiffRhs plant mode Φ (x t) (u t) (z t)).eulerAngles.ofLp 0,
        (awesDiffRhs plant mode Φ (x t) (u t) (z t)).eulerAngles.ofLp 1,
        (awesDiffRhs plant mode Φ (x t) (u t) (z t)).eulerAngles.ofLp 2])
    have hω_eq : ωRHS = (x t).omegaB := by
      dsimp only [ωRHS]
      rw [vec3_ofLp_eq, awesDiffRhs_def]
      dsimp only
      rw [ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ heulDet, Matrix.one_mulVec,
        toLp_ofLp]
    have hvB_eq : (awesDiffRhs plant mode Φ (x t) (u t) (z t)).velB + cross3 ωRHS (x t).velB =
        plant.aircraft.mass⁻¹ • fTotalB := by
      rw [hω_eq, awesDiffRhs_def]
      dsimp only [eff, fTotalB]
      abel
    have hL :=
      ((so3LinearIsometryEquiv (windFrameOW plant.wind.windDirAzimuth)⁻¹).toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt t hNE.1)
    change HasDerivAt
      (fun s ↦ so3LinearIsometryEquiv (windFrameOW plant.wind.windDirAzimuth)⁻¹
        (so3LinearIsometryEquiv (attitudeOB (x s).roll (x s).pitch (x s).yaw) (x s).velB))
      (so3LinearIsometryEquiv (windFrameOW plant.wind.windDirAzimuth)⁻¹
        (so3LinearIsometryEquiv (attitudeOB (x t).roll (x t).pitch (x t).yaw)
          ((awesDiffRhs plant mode Φ (x t) (u t) (z t)).velB + cross3 ωRHS (x t).velB))) t at hL
    rw [hvB_eq, ← so3LinearIsometryEquiv_mul_apply, map_smul] at hL
    simpa only [DiffState.velW_def, ← so3LinearIsometryEquiv_mul_apply] using hL

end PlantAndDAEDynamics


end

end Papers.arxiv_2407_14258
