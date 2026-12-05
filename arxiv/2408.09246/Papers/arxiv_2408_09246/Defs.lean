module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho, "Time
   Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint",
   arXiv:2408.09246v1, https://arxiv.org/abs/2408.09246v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Core Definitions for Rate Feedback Attitude Tracking Controller (arXiv:2408.09246v1)

Core definitions for Seungyeop Han, Byeong-Un Jo, and Koki Ho,
*Time Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint*
(`arXiv:2408.09246v1`), covering Sections 2.1, 2.2, 2.3, 2.4.1, and 2.4.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09246

open Matrix Real
open scoped Quaternion

/-! ## Section 2.1: Problem Statement (Quaternions, Kinematics, and Rigid-Body Dynamics) -/

/-- A 3-dimensional real geometric vector in $\mathbb{R}^3$ (`AAStemplatev2_0_6.tex:44-53`). -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Euclidean norm $\|\mathbf{v}\|_2 = \sqrt{\mathbf{v} \cdot \mathbf{v}}$ of a 3D vector
(`AAStemplatev2_0_6.tex:80-114`). -/
def vecNorm (v : Vec3) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

/-- Unfolding lemma for `vecNorm`. -/
@[simp]
theorem vecNorm_def (v : Vec3) : vecNorm v = Real.sqrt (v ⬝ᵥ v) := by rfl

/-- Unit vector $\hat{\mathbf{v}} = \mathbf{v} / \|\mathbf{v}\|$ with zero-guard at
$\mathbf{v} = 0$, Section 2.3, Eq. (15) (`AAStemplatev2_0_6.tex:47,207-211`). -/
def unitVec (v : Vec3) : Vec3 :=
  if 0 < vecNorm v then (vecNorm v)⁻¹ • v else 0

/-- Unfolding lemma for `unitVec`, Eq. (15). -/
theorem unitVec_def (v : Vec3) :
    unitVec v = if 0 < vecNorm v then (vecNorm v)⁻¹ • v else 0 := by rfl

/-- Shuster (JPL) quaternion multiplication $\bar{\mathbf{p}} \otimes \bar{\mathbf{q}} =
\bar{\mathbf{q}} \bar{\mathbf{p}}$ (opposite multiplication in $\mathbb{H}$), Section 2.1,
Eq. (3) (`AAStemplatev2_0_6.tex:91-96`). -/
def jplMul (p q : ℍ[ℝ]) : ℍ[ℝ] :=
  q * p

/-- Unfolding lemma for `jplMul`, Eq. (3). -/
@[simp]
theorem jplMul_def (p q : ℍ[ℝ]) : jplMul p q = q * p := by rfl

/-- Attitude quaternion kinematics $\dot{\bar{\mathbf{q}}} = \frac{1}{2} \bar{\boldsymbol{\omega}}
\otimes \bar{\mathbf{q}}$, Section 2.1, Eqs. (2) and (5) (`AAStemplatev2_0_6.tex:83-89,108-111`). -/
def quatKinematics (ω : Vec3) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • jplMul (Quaternion.pureOfVec ω) q

/-- Unfolding lemma for `quatKinematics`, Eq. (2). -/
@[simp]
theorem quatKinematics_def (ω : Vec3) (q : ℍ[ℝ]) :
    quatKinematics ω q = (1 / 2 : ℝ) • jplMul (Quaternion.pureOfVec ω) q := by rfl

/-- Right-hand side of spacecraft attitude dynamics
$J \dot{\boldsymbol{\omega}}_{\mathcal{B}} = \mathbf{u} + \mathbf{d} -
\boldsymbol{\omega}_{\mathcal{B}} \times J \boldsymbol{\omega}_{\mathcal{B}}$, Eq. (4)
(`AAStemplatev2_0_6.tex:100-105`). -/
def attitudeDynamicsRhs (J : Matrix (Fin 3) (Fin 3) ℝ) (ωB u d : Vec3) : Vec3 :=
  u + d - ωB ⨯₃ (J *ᵥ ωB)

/-- Unfolding lemma for `attitudeDynamicsRhs`, Eq. (4). -/
@[simp]
theorem attitudeDynamicsRhs_def (J : Matrix (Fin 3) (Fin 3) ℝ) (ωB u d : Vec3) :
    attitudeDynamicsRhs J ωB u d = u + d - ωB ⨯₃ (J *ᵥ ωB) := by rfl

/-- Angular acceleration $\dot{\boldsymbol{\omega}}_{\mathcal{B}} =
J^{-1}(\mathbf{u} + \mathbf{d} - \boldsymbol{\omega}_{\mathcal{B}} \times
J \boldsymbol{\omega}_{\mathcal{B}})$ from Eqs. (4) and (13)
(`AAStemplatev2_0_6.tex:101-104,196-198`). -/
def omegaBDeriv (J : Matrix (Fin 3) (Fin 3) ℝ) (ωB u d : Vec3) : Vec3 :=
  J⁻¹ *ᵥ attitudeDynamicsRhs J ωB u d

/-- Unfolding lemma for `omegaBDeriv`. -/
@[simp]
theorem omegaBDeriv_def (J : Matrix (Fin 3) (Fin 3) ℝ) (ωB u d : Vec3) :
    omegaBDeriv J ωB u d = J⁻¹ *ᵥ attitudeDynamicsRhs J ωB u d := by rfl

/-! ## Section 2.2: Error Quaternion and Kinematics -/

/-- Error quaternion $\bar{\mathbf{q}}_e \equiv \bar{\mathbf{q}}_{\mathcal{D}/\mathcal{B}} =
\bar{\mathbf{q}}_{\mathcal{D}} \otimes \bar{\mathbf{q}}_{\mathcal{B}}^{-1}$, Eq. (6)
(`\label{eq:error_state}`, `AAStemplatev2_0_6.tex:121-128`). -/
def errorQuat (qD qB : ℍ[ℝ]) : ℍ[ℝ] :=
  jplMul qD (star qB)

/-- Unfolding lemma for `errorQuat`, Eq. (6). -/
@[simp]
theorem errorQuat_def (qD qB : ℍ[ℝ]) : errorQuat qD qB = jplMul qD (star qB) := by rfl

/-- Angular velocity error $\boldsymbol{\omega}_e \equiv \boldsymbol{\omega}_{\mathcal{D}} -
\boldsymbol{\omega}_{\mathcal{B}}$, Eq. (6) (`\label{eq:error_state}`,
`AAStemplatev2_0_6.tex:125-127`). -/
def errorRate (ωD ωB : Vec3) : Vec3 :=
  ωD - ωB

/-- Unfolding lemma for `errorRate`, Eq. (6). -/
@[simp]
theorem errorRate_def (ωD ωB : Vec3) : errorRate ωD ωB = ωD - ωB := by rfl

/-- Angular velocity error expressed in frame $\mathcal{B}$:
$\boldsymbol{\omega}_e^{\mathcal{B}} = T_{\mathcal{B}/\mathcal{D}}
\boldsymbol{\omega}_{\mathcal{D}}^{\mathcal{D}} - \boldsymbol{\omega}_{\mathcal{B}}^{\mathcal{B}}$
(`AAStemplatev2_0_6.tex:128`). -/
def errorRateBody (TBD : Matrix (Fin 3) (Fin 3) ℝ) (ωDD ωBB : Vec3) : Vec3 :=
  TBD *ᵥ ωDD - ωBB

/-- Unfolding lemma for `errorRateBody`. -/
@[simp]
theorem errorRateBody_def (TBD : Matrix (Fin 3) (Fin 3) ℝ) (ωDD ωBB : Vec3) :
    errorRateBody TBD ωDD ωBB = TBD *ᵥ ωDD - ωBB := by rfl

/-- Instantaneous eigen-axis $\hat{\mathbf{e}} = \frac{\mathbf{q}_e}{\|\mathbf{q}_e\|}$, Eq. (8)
(`\label{eq:eigenaxis}`, `AAStemplatev2_0_6.tex:144-146`). -/
def eigenAxis (qe : ℍ[ℝ]) : Vec3 :=
  (vecNorm (Quaternion.vecOfQuat qe))⁻¹ • Quaternion.vecOfQuat qe

/-- Unfolding lemma for `eigenAxis`, Eq. (8). -/
@[simp]
theorem eigenAxis_def (qe : ℍ[ℝ]) :
    eigenAxis qe = (vecNorm (Quaternion.vecOfQuat qe))⁻¹ • Quaternion.vecOfQuat qe := by rfl

/-- Attitude error angle $\theta_e = 2 \arccos(q_e) \in [0, 2\pi]$, Eq. (8)
(`\label{eq:eigenaxis}`, `AAStemplatev2_0_6.tex:144-146`). -/
def errorAngle (qe : ℍ[ℝ]) : ℝ :=
  2 * Real.arccos qe.re

/-- Unfolding lemma for `errorAngle`, Eq. (8). -/
@[simp]
theorem errorAngle_def (qe : ℍ[ℝ]) :
    errorAngle qe = 2 * Real.arccos qe.re := by rfl

/-- Time derivative of the attitude error angle $\dot{\theta}_e = \boldsymbol{\omega}_e \cdot
\hat{\mathbf{e}}$, Eq. (10) (`\label{eq:errorangle_dot}`, `AAStemplatev2_0_6.tex:158-161`). -/
def errorAngleDot (ωe eHat : Vec3) : ℝ :=
  ωe ⬝ᵥ eHat

/-- Unfolding lemma for `errorAngleDot`, Eq. (10). -/
@[simp]
theorem errorAngleDot_def (ωe eHat : Vec3) : errorAngleDot ωe eHat = ωe ⬝ᵥ eHat := by rfl

/-- True perpendicular component of $\boldsymbol{\omega}_e$ with respect to unit eigen-axis
$\hat{\mathbf{e}}$: $\boldsymbol{\omega}_{e_\perp} = \boldsymbol{\omega}_e -
(\hat{\mathbf{e}} \cdot \boldsymbol{\omega}_e)\hat{\mathbf{e}}$, Eq. (11)
(`AAStemplatev2_0_6.tex:173-178`). -/
def errorRatePerp (ωe eHat : Vec3) : Vec3 :=
  ωe - (eHat ⬝ᵥ ωe) • eHat

/-- Unfolding lemma for `errorRatePerp`. -/
@[simp]
theorem errorRatePerp_def (ωe eHat : Vec3) :
    errorRatePerp ωe eHat = ωe - (eHat ⬝ᵥ ωe) • eHat := by rfl

/-- Literal display formula $\boldsymbol{\omega}_e - (\hat{\mathbf{e}} \cdot \boldsymbol{\omega}_e)
\boldsymbol{\omega}_e$ printed on line 178 (`AAStemplatev2_0_6.tex:177-178`). -/
def errorRatePerpPaper (ωe eHat : Vec3) : Vec3 :=
  ωe - (eHat ⬝ᵥ ωe) • ωe

/-- Unfolding lemma for `errorRatePerpPaper`. -/
@[simp]
theorem errorRatePerpPaper_def (ωe eHat : Vec3) :
    errorRatePerpPaper ωe eHat = ωe - (eHat ⬝ᵥ ωe) • ωe := by rfl

/-- First line of Eq. (11) for $\dot{\hat{\mathbf{e}}}$ (quotient rule form,
`AAStemplatev2_0_6.tex:165-170`). -/
def eigenAxisDotQuotient (qeVec qeVecDot : Vec3) : Vec3 :=
  (vecNorm qeVec ^ 3)⁻¹ • ((qeVec ⬝ᵥ qeVec) • qeVecDot - (qeVec ⬝ᵥ qeVecDot) • qeVec)

/-- Unfolding lemma for `eigenAxisDotQuotient`. -/
@[simp]
theorem eigenAxisDotQuotient_def (qeVec qeVecDot : Vec3) :
    eigenAxisDotQuotient qeVec qeVecDot =
      (vecNorm qeVec ^ 3)⁻¹ • ((qeVec ⬝ᵥ qeVec) • qeVecDot - (qeVec ⬝ᵥ qeVecDot) • qeVec) := by rfl

/-- Second line of Eq. (11) for $\dot{\hat{\mathbf{e}}}$ (vector triple product form,
`AAStemplatev2_0_6.tex:172`). -/
def eigenAxisDotTriple (qeVec qeVecDot : Vec3) : Vec3 :=
  (vecNorm qeVec ^ 3)⁻¹ • (qeVec ⨯₃ (qeVecDot ⨯₃ qeVec))

/-- Unfolding lemma for `eigenAxisDotTriple`. -/
@[simp]
theorem eigenAxisDotTriple_def (qeVec qeVecDot : Vec3) :
    eigenAxisDotTriple qeVec qeVecDot =
      (vecNorm qeVec ^ 3)⁻¹ • (qeVec ⨯₃ (qeVecDot ⨯₃ qeVec)) := by rfl

/-- Third line of Eq. (11) for $\dot{\hat{\mathbf{e}}}$ (`AAStemplatev2_0_6.tex:173`). -/
def eigenAxisDotExpanded (qe : ℍ[ℝ]) (ωe : Vec3) : Vec3 :=
  let v := Quaternion.vecOfQuat qe
  (2 * vecNorm v ^ 3)⁻¹ •
    (v ⨯₃ (qe.re • (ωe ⨯₃ v) - (v ⬝ᵥ v) • ωe + (ωe ⬝ᵥ v) • v))

/-- Unfolding lemma for `eigenAxisDotExpanded`. -/
@[simp]
theorem eigenAxisDotExpanded_def (qe : ℍ[ℝ]) (ωe : Vec3) :
    eigenAxisDotExpanded qe ωe =
      let v := Quaternion.vecOfQuat qe
      (2 * vecNorm v ^ 3)⁻¹ •
        (v ⨯₃ (qe.re • (ωe ⨯₃ v) - (v ⬝ᵥ v) • ωe + (ωe ⬝ᵥ v) • v)) := by rfl

/-- Fourth line of Eq. (11) for $\dot{\hat{\mathbf{e}}}$:
$\frac{1}{2}\left(\frac{q_e}{\|\mathbf{q}_e\|} \boldsymbol{\omega}_{e_\perp} +
\boldsymbol{\omega}_{e_\perp} \times \hat{\mathbf{e}}\right)$ (`AAStemplatev2_0_6.tex:174`). -/
def eigenAxisDot (qe : ℍ[ℝ]) (ωePerp : Vec3) : Vec3 :=
  (1 / 2 : ℝ) •
    ((qe.re / vecNorm (Quaternion.vecOfQuat qe)) • ωePerp + ωePerp ⨯₃ eigenAxis qe)

/-- Unfolding lemma for `eigenAxisDot`, Eq. (11). -/
@[simp]
theorem eigenAxisDot_def (qe : ℍ[ℝ]) (ωePerp : Vec3) :
    eigenAxisDot qe ωePerp =
      (1 / 2 : ℝ) •
        ((qe.re / vecNorm (Quaternion.vecOfQuat qe)) • ωePerp + ωePerp ⨯₃ eigenAxis qe) := by rfl

/-! ## Section 2.3: Sliding Surface and Its Stability -/

/-- Sliding surface vector $\mathbf{s} = \boldsymbol{\omega}_{\mathcal{D}} +
\boldsymbol{\omega}_R - \boldsymbol{\omega}_{\mathcal{B}}$, Eq. (12)
(`AAStemplatev2_0_6.tex:189-191`). -/
def slidingSurface (ωD ωR ωB : Vec3) : Vec3 :=
  ωD + ωR - ωB

/-- Unfolding lemma for `slidingSurface`, Eq. (12). -/
@[simp]
theorem slidingSurface_def (ωD ωR ωB : Vec3) :
    slidingSurface ωD ωR ωB = ωD + ωR - ωB := by rfl

/-- Time derivative of the sliding vector in frame $\mathcal{B}$, Eq. (13)
(`AAStemplatev2_0_6.tex:193-199`). -/
def slidingSurfaceDot (J : Matrix (Fin 3) (Fin 3) ℝ)
    (ωDDot ωRDot ωB u d : Vec3) : Vec3 :=
  ωDDot + ωRDot - omegaBDeriv J ωB u d

/-- Unfolding lemma for `slidingSurfaceDot`, Eq. (13). -/
@[simp]
theorem slidingSurfaceDot_def (J : Matrix (Fin 3) (Fin 3) ℝ)
    (ωDDot ωRDot ωB u d : Vec3) :
    slidingSurfaceDot J ωDDot ωRDot ωB u d = ωDDot + ωRDot - omegaBDeriv J ωB u d := by rfl

/-- Finite-time sliding mode control command $\mathbf{u}$, Eq. (14) (`\label{eq:control_law}`,
`AAStemplatev2_0_6.tex:201-204`). -/
def controlLaw (J : Matrix (Fin 3) (Fin 3) ℝ) (β1 β2 dMax : ℝ)
    (ωDDot ωRDot ωB s : Vec3) : Vec3 :=
  J *ᵥ (ωDDot + ωRDot + (β1 * vecNorm s ^ β2) • unitVec s) +
    dMax • unitVec s + ωB ⨯₃ (J *ᵥ ωB)

/-- Unfolding lemma for `controlLaw`, Eq. (14). -/
@[simp]
theorem controlLaw_def (J : Matrix (Fin 3) (Fin 3) ℝ) (β1 β2 dMax : ℝ)
    (ωDDot ωRDot ωB s : Vec3) :
    controlLaw J β1 β2 dMax ωDDot ωRDot ωB s =
      J *ᵥ (ωDDot + ωRDot + (β1 * vecNorm s ^ β2) • unitVec s) +
        dMax • unitVec s + ωB ⨯₃ (J *ᵥ ωB) := by rfl

/-- Lyapunov candidate function $V(\mathbf{s}) = \frac{1}{2} \mathbf{s}^\top J \mathbf{s}$,
Eq. (16) (`AAStemplatev2_0_6.tex:217-219`). -/
def lyapunovV (J : Matrix (Fin 3) (Fin 3) ℝ) (s : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s))

/-- Unfolding lemma for `lyapunovV`, Eq. (16). -/
@[simp]
theorem lyapunovV_def (J : Matrix (Fin 3) (Fin 3) ℝ) (s : Vec3) :
    lyapunovV J s = (1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s)) := by rfl

/-- Time derivative of the Lyapunov function $\dot{V} = \mathbf{s}^\top J \dot{\mathbf{s}}$,
Eq. (17) (`AAStemplatev2_0_6.tex:222-223`). -/
def lyapunovVDot (J : Matrix (Fin 3) (Fin 3) ℝ) (s sDot : Vec3) : ℝ :=
  s ⬝ᵥ (J *ᵥ sDot)

/-- Unfolding lemma for `lyapunovVDot`, Eq. (17). -/
@[simp]
theorem lyapunovVDot_def (J : Matrix (Fin 3) (Fin 3) ℝ) (s sDot : Vec3) :
    lyapunovVDot J s sDot = s ⬝ᵥ (J *ᵥ sDot) := by rfl

/-- Minimum eigenvalue $\lambda_{\min}(J)$ of a symmetric ($3 \times 3$ Hermitian) matrix $J$,
Eq. (17) (`AAStemplatev2_0_6.tex:228`). -/
def lambdaMin {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hJ.eigenvalues

/-- Unfolding lemma for `lambdaMin`. -/
theorem lambdaMin_def {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) :
    lambdaMin hJ = Finset.univ.inf' Finset.univ_nonempty hJ.eigenvalues := by rfl

/-- Maximum eigenvalue $\lambda_{\max}(J)$ of a symmetric ($3 \times 3$ Hermitian) matrix $J$,
Eqs. (17) and (22) (`AAStemplatev2_0_6.tex:228,274`). -/
def lambdaMax {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hJ.eigenvalues

/-- Unfolding lemma for `lambdaMax`. -/
theorem lambdaMax_def {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) :
    lambdaMax hJ = Finset.univ.sup' Finset.univ_nonempty hJ.eigenvalues := by rfl

/-! ## Section 2.4.1 & 2.4.2: Maximum Acceleration and Maximum Regulating Rate -/

/-- Regulating angular velocity vector $\boldsymbol{\omega}_R = \omega_R \hat{\mathbf{e}}$,
Eq. (19) (`AAStemplatev2_0_6.tex:256-259`). -/
def regulatingRateVec (ωR : ℝ) (eHat : Vec3) : Vec3 :=
  ωR • eHat

/-- Unfolding lemma for `regulatingRateVec`, Eq. (19). -/
@[simp]
theorem regulatingRateVec_def (ωR : ℝ) (eHat : Vec3) :
    regulatingRateVec ωR eHat = ωR • eHat := by rfl

/-- Available control torque margin
$u_{\max} - \|J {}^{\mathcal{B}}\dot{\boldsymbol{\omega}}_{\mathcal{D}}\| -
\|\boldsymbol{\omega}_{\mathcal{B}} \times J \boldsymbol{\omega}_{\mathcal{B}}\|$ in Eq. (20)
(`AAStemplatev2_0_6.tex:263-265`). -/
def torqueMargin (J : Matrix (Fin 3) (Fin 3) ℝ) (uMax : ℝ)
    (ωDDot ωB : Vec3) : ℝ :=
  uMax - vecNorm (J *ᵥ ωDDot) - vecNorm (ωB ⨯₃ (J *ᵥ ωB))

/-- Unfolding lemma for `torqueMargin`. -/
@[simp]
theorem torqueMargin_def (J : Matrix (Fin 3) (Fin 3) ℝ) (uMax : ℝ)
    (ωDDot ωB : Vec3) :
    torqueMargin J uMax ωDDot ωB =
      uMax - vecNorm (J *ᵥ ωDDot) - vecNorm (ωB ⨯₃ (J *ᵥ ωB)) := by rfl

/-- Maximum acceleration along the eigen-axis $\hat{\mathbf{e}}$, Eq. (20)
(`\label{eq:alpha_max}`, `AAStemplatev2_0_6.tex:263-266`). -/
def alphaMax (J : Matrix (Fin 3) (Fin 3) ℝ) (γ uMax : ℝ)
    (ωDDot ωB eHat : Vec3) : ℝ :=
  (γ / vecNorm (J *ᵥ eHat)) * torqueMargin J uMax ωDDot ωB

/-- Unfolding lemma for `alphaMax`, Eq. (20). -/
@[simp]
theorem alphaMax_def (J : Matrix (Fin 3) (Fin 3) ℝ) (γ uMax : ℝ)
    (ωDDot ωB eHat : Vec3) :
    alphaMax J γ uMax ωDDot ωB eHat =
      (γ / vecNorm (J *ᵥ eHat)) * torqueMargin J uMax ωDDot ωB := by rfl

/-- Linear saturation function $\sigma(x; \eta)$, Eq. (23) (`AAStemplatev2_0_6.tex:276-283`). -/
def linSat (x η : ℝ) : ℝ :=
  if x < η then x / η else 1

/-- Unfolding lemma for `linSat`, Eq. (23). -/
theorem linSat_def (x η : ℝ) : linSat x η = if x < η then x / η else 1 := by rfl

/-- Regulating acceleration $\alpha_R = (1 - \sigma(\theta_e; \eta))\alpha_{\min} +
\sigma(\theta_e; \eta)\alpha_{\max}$, Eq. (21) (`\label{eq:alpha_R}`,
`AAStemplatev2_0_6.tex:269-271`). -/
def alphaR (θe η αMin αMaxVal : ℝ) : ℝ :=
  (1 - linSat θe η) * αMin + linSat θe η * αMaxVal

/-- Unfolding lemma for `alphaR`, Eq. (21). -/
@[simp]
theorem alphaR_def (θe η αMin αMaxVal : ℝ) :
    alphaR θe η αMin αMaxVal = (1 - linSat θe η) * αMin + linSat θe η * αMaxVal := by rfl

/-- Minimum value of $\alpha_{\max}(\hat{\mathbf{x}})$ over unit vectors, realized along the major
inertia axis with eigenvalue $\lambda_{\max}(J)$, Eq. (22) (`AAStemplatev2_0_6.tex:272-275`). -/
def alphaMin {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (γ uMax : ℝ) (ωDDot ωB : Vec3) : ℝ :=
  (γ / lambdaMax hJ) * torqueMargin J uMax ωDDot ωB

/-- Unfolding lemma for `alphaMin`, Eq. (22). -/
@[simp]
theorem alphaMin_def {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (γ uMax : ℝ) (ωDDot ωB : Vec3) :
    alphaMin hJ γ uMax ωDDot ωB = (γ / lambdaMax hJ) * torqueMargin J uMax ωDDot ωB := by rfl

/-- Discriminant radical $(\boldsymbol{\omega}_{\mathcal{D}} \cdot \hat{\mathbf{e}})^2 +
\omega_{\max}^2 - (\boldsymbol{\omega}_{\mathcal{D}} \cdot \boldsymbol{\omega}_{\mathcal{D}})$
in Eqs. (24) and (25) (`AAStemplatev2_0_6.tex:286-294`). -/
def omegaRMaxRadicand (ωD eHat : Vec3) (ωMax : ℝ) : ℝ :=
  (ωD ⬝ᵥ eHat) ^ 2 + ωMax ^ 2 - (ωD ⬝ᵥ ωD)

/-- Unfolding lemma for `omegaRMaxRadicand`. -/
@[simp]
theorem omegaRMaxRadicand_def (ωD eHat : Vec3) (ωMax : ℝ) :
    omegaRMaxRadicand ωD eHat ωMax = (ωD ⬝ᵥ eHat) ^ 2 + ωMax ^ 2 - (ωD ⬝ᵥ ωD) := by rfl

/-- Maximum regulating rate $\omega_{R_{\max}}$, Eq. (24) (`\label{eq:omega_max}`,
`AAStemplatev2_0_6.tex:286-289`). -/
def omegaRMax (ωD eHat : Vec3) (ωMax : ℝ) : ℝ :=
  -(ωD ⬝ᵥ eHat) + Real.sqrt (omegaRMaxRadicand ωD eHat ωMax)

/-- Unfolding lemma for `omegaRMax`, Eq. (24). -/
@[simp]
theorem omegaRMax_def (ωD eHat : Vec3) (ωMax : ℝ) :
    omegaRMax ωD eHat ωMax = -(ωD ⬝ᵥ eHat) + Real.sqrt (omegaRMaxRadicand ωD eHat ωMax) := by rfl

/-- Projected derivative $\dot{\omega}_{\mathcal{D}_e} = \dot{\boldsymbol{\omega}}_{\mathcal{D}}
\cdot \hat{\mathbf{e}} + \boldsymbol{\omega}_{\mathcal{D}} \cdot \dot{\hat{\mathbf{e}}}$
(`AAStemplatev2_0_6.tex:294`). -/
def omegaDeDot (ωD ωDDot eHat eHatDot : Vec3) : ℝ :=
  ωDDot ⬝ᵥ eHat + ωD ⬝ᵥ eHatDot

/-- Unfolding lemma for `omegaDeDot`. -/
@[simp]
theorem omegaDeDot_def (ωD ωDDot eHat eHatDot : Vec3) :
    omegaDeDot ωD ωDDot eHat eHatDot = ωDDot ⬝ᵥ eHat + ωD ⬝ᵥ eHatDot := by rfl

/-- Time derivative of the maximum regulating rate $\dot{\omega}_{R_{\max}}$, Eq. (25)
(`\label{eq:omega_max_dot}`, `AAStemplatev2_0_6.tex:290-294`). -/
def omegaRMaxDot (ωD ωDDot eHat eHatDot : Vec3) (ωMax : ℝ) : ℝ :=
  let ωDe := omegaDeDot ωD ωDDot eHat eHatDot
  (-ωDe) + ((ωD ⬝ᵥ eHat) * ωDe - (ωDDot ⬝ᵥ ωD)) / Real.sqrt (omegaRMaxRadicand ωD eHat ωMax)

/-- Unfolding lemma for `omegaRMaxDot`, Eq. (25). -/
@[simp]
theorem omegaRMaxDot_def (ωD ωDDot eHat eHatDot : Vec3) (ωMax : ℝ) :
    omegaRMaxDot ωD ωDDot eHat eHatDot ωMax =
      -(omegaDeDot ωD ωDDot eHat eHatDot) +
        ((ωD ⬝ᵥ eHat) * omegaDeDot ωD ωDDot eHat eHatDot - (ωDDot ⬝ᵥ ωD)) /
          Real.sqrt (omegaRMaxRadicand ωD eHat ωMax) := by rfl

end Papers.arxiv_2408_09246
