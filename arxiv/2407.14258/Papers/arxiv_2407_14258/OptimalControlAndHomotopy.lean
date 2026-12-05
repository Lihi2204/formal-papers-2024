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

public import Papers.arxiv_2407_14258.AWESPlant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Periodic Optimal Control Problem and Penalty-Based Homotopy (`arXiv:2407.14258`)

Formalization of the periodic continuous-time optimal control problem (Section 3.1), penalty-based
homotopy reformulation (Section 3.2), and cold-start index-1 DAE ODE reduction (Section 4) from
Omid Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur, *Optimal Path Planning of
Airborne Wind Energy Systems with a Flexible Tether* (`arXiv:2407.14258`,
<https://arxiv.org/abs/2407.14258>):

1. **Stage cost, path admissibility, and cold-start consistency**: `CostWeights`, `ocpStageCost`,
   `PathBounds`, `IsPathAdmissible`, and `coldStartResidual`.
2. **Periodic OCP and homotopy OCP equivalence**: `IsOcpFeasible`, `IsOcpOptimal`,
`IsHomotopyOcpFeasible`,
   `IsHomotopyOcpOptimal`, `homotopyOcp_equiv_original_at_zero`,
   `homotopyOcp_optimal_at_zero_implies_original`, and `coldStart_massless_ode_reduction`.

## Main declarations

- `Papers.arxiv_2407_14258.CostWeights`, `Papers.arxiv_2407_14258.ocpStageCost`,
  `Papers.arxiv_2407_14258.PathBounds`, `Papers.arxiv_2407_14258.IsPathAdmissible`,
  `Papers.arxiv_2407_14258.coldStartResidual`.
- `Papers.arxiv_2407_14258.IsOcpFeasible`, `Papers.arxiv_2407_14258.IsOcpOptimal`,
  `Papers.arxiv_2407_14258.ocpObjective`, `Papers.arxiv_2407_14258.IsHomotopyOcpFeasible`,
  `Papers.arxiv_2407_14258.IsHomotopyOcpOptimal`, `Papers.arxiv_2407_14258.homotopyObjective`.
- `Papers.arxiv_2407_14258.homotopyOcp_equiv_original_at_zero`,
  `Papers.arxiv_2407_14258.homotopyOcp_optimal_at_zero_implies_original`,
  `Papers.arxiv_2407_14258.coldStart_massless_ode_reduction`.

## Source correspondence

- `clean_main.tex` lines 285–297, 341–360, 369–419, and 435–445.

## Formalization Notes

Uses the ground-clearance nonsingularity criterion from `TetherDAE` in
`coldStart_massless_ode_reduction`.
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open MeasureTheory WithLp
open scoped EuclideanSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section OcpAndHomotopyFormulation

/-- Diagonal stage-cost weight matrix $\Gamma = \mathrm{diag}(\gamma_{\omega,0}, \gamma_{\omega,1},
\gamma_{\omega,2}, \gamma_\beta)$ for `\label{eq:cost}`. -/
@[ext]
structure CostWeights where
  /-- Weights on body angular acceleration components $\dot{\boldsymbol{\omega}}^{\mathcal{B}}$. -/
  gammaOmega : Fin 3 → ℝ
  /-- Weight on aerodynamic sideslip angle $\beta$. -/
  gammaBeta : ℝ
  /-- Nonnegativity of angular acceleration weights. -/
  gammaOmega_nonneg : ∀ i, 0 ≤ gammaOmega i
  /-- Nonnegativity of sideslip penalty weight. -/
  gammaBeta_nonneg : 0 ≤ gammaBeta

/-- Homotopy trajectory-tracking diagonal weights $\Lambda \in \mathbb{R}^{14}$ for
`\label{eq:cost_homotopy}` and positive penalty vector $\mathbf{s} \in \mathbb{R}_+^3$ for
`\label{eq:ocp_homotopy}`. -/
@[ext]
structure HomotopyWeights where
  /-- Diagonal state tracking weights $\Lambda_i \ge 0$ across all 14 differential states. -/
  stateWeights : Fin 14 → ℝ
  /-- Strictly positive penalty vector $\mathbf{s} \in \mathbb{R}_+^3$. -/
  penalty : HomotopyParams
  /-- Nonnegativity of state tracking weights. -/
  stateWeights_nonneg : ∀ i, 0 ≤ stateWeights i
  /-- Positivity of $\mathbf{s}_1$. -/
  penalty_phi1_pos : 0 < penalty.phi1
  /-- Positivity of $\mathbf{s}_2$. -/
  penalty_phi2_pos : 0 < penalty.phi2
  /-- Positivity of $\mathbf{s}_3$. -/
  penalty_phi3_pos : 0 < penalty.phi3

/-- Diagonal weighted squared norm $\|\boldsymbol{\xi}\|_{\Gamma}^2$ with
$\boldsymbol{\xi} = (\dot{\boldsymbol{\omega}}^{\mathcal{B},\top}, \beta)^\top$. -/
def weightedXiSqNorm (w : CostWeights) (omegaBDot : ℝ³) (beta : ℝ) : ℝ :=
  (∑ i : Fin 3, w.gammaOmega i * (omegaBDot.ofLp i) ^ 2) + w.gammaBeta * beta ^ 2

/-- Definitional unfolding of `Papers.arxiv_2407_14258.weightedXiSqNorm`. -/
theorem weightedXiSqNorm_def (w : CostWeights) (omegaBDot : ℝ³) (beta : ℝ) :
    weightedXiSqNorm w omegaBDot beta =
      (∑ i : Fin 3, w.gammaOmega i * (omegaBDot.ofLp i) ^ 2) + w.gammaBeta * beta ^ 2 := rfl

/-- Stage cost $c_\Phi(\mathbf{x}, \tilde{\mathbf{u}}, \mathbf{z}, \mathbf{\Phi})$ for the
homotopy OCP, reducing to $c(\mathbf{x}, \mathbf{u}, \mathbf{z})$ when $\mathbf{\Phi} = 0$. -/
noncomputable def homotopyStageCost (plant : AWESPlant) (mode : TetherMode)
    (cw : CostWeights) (stateW : Fin 14 → ℝ) (x0 : ℝ → DiffState)
    (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) (Φ : HomotopyParams) (t : ℝ) : ℝ :=
  let ωBDot := (awesDiffRhs plant mode Φ x u z).omegaB
  let β := sideslipAngle (plantApparentVelB plant x)
  let P := generatorPower x.thetaWinchDot u.base.tauGen
  let track := ∑ i : Fin 14, stateW i * ((x - x0 t).toFin14 i) ^ 2
  weightedXiSqNorm cw ωBDot β - (1 - Φ.phi3) * P + Φ.phi3 * track

/-- Definitional unfolding of `Papers.arxiv_2407_14258.homotopyStageCost`. -/
theorem homotopyStageCost_def (plant : AWESPlant) (mode : TetherMode)
    (cw : CostWeights) (stateW : Fin 14 → ℝ) (x0 : ℝ → DiffState)
    (x : DiffState) (u : HomotopyCtrlInput) (z : AlgState) (Φ : HomotopyParams) (t : ℝ) :
    homotopyStageCost plant mode cw stateW x0 x u z Φ t =
      weightedXiSqNorm cw (awesDiffRhs plant mode Φ x u z).omegaB
          (sideslipAngle (plantApparentVelB plant x)) -
        (1 - Φ.phi3) * generatorPower x.thetaWinchDot u.base.tauGen +
        Φ.phi3 * (∑ i : Fin 14, stateW i * ((x - x0 t).toFin14 i) ^ 2) := rfl

/-- Original OCP stage cost $c(\mathbf{x}, \mathbf{u}, \mathbf{z}) = -P +
\|\boldsymbol{\xi}\|_{\Gamma}^2$. -/
noncomputable def ocpStageCost (plant : AWESPlant) (mode : TetherMode) (cw : CostWeights)
    (x : DiffState) (u : CtrlInput) (z : AlgState) : ℝ :=
  let ωBDot := (awesDiffRhs plant mode 0 x ⟨u, 0⟩ z).omegaB
  let β := sideslipAngle (plantApparentVelB plant x)
  weightedXiSqNorm cw ωBDot β - generatorPower x.thetaWinchDot u.tauGen

/-- Definitional unfolding of `Papers.arxiv_2407_14258.ocpStageCost`. -/
theorem ocpStageCost_def (plant : AWESPlant) (mode : TetherMode) (cw : CostWeights)
    (x : DiffState) (u : CtrlInput) (z : AlgState) :
    ocpStageCost plant mode cw x u z =
      weightedXiSqNorm cw (awesDiffRhs plant mode 0 x ⟨u, 0⟩ z).omegaB
          (sideslipAngle (plantApparentVelB plant x)) -
        generatorPower x.thetaWinchDot u.tauGen := rfl

/-- At $\mathbf{\Phi} = 0$, `Papers.arxiv_2407_14258.homotopyStageCost` coincides identically with
`Papers.arxiv_2407_14258.ocpStageCost`. -/
@[simp]
theorem homotopyStageCost_zero (plant : AWESPlant) (mode : TetherMode) (cw : CostWeights)
    (stateW : Fin 14 → ℝ) (x0 : ℝ → DiffState) (x : DiffState) (u : HomotopyCtrlInput)
    (z : AlgState) (t : ℝ) :
    homotopyStageCost plant mode cw stateW x0 x u z 0 t =
      ocpStageCost plant mode cw x u.base z := by
  have hω : (awesDiffRhs plant mode 0 x u z).omegaB =
      (awesDiffRhs plant mode 0 x ⟨u.base, 0⟩ z).omegaB := by
    rw [awesDiffRhs_def, awesDiffRhs_def, plantEffectiveAeroAndTetherB_zero]
  rw [homotopyStageCost_def, ocpStageCost_def, hω]
  simp

/-- Physical path inequality constraint bounds $\mathbf{H} \le 0$ (`clean_main.tex:348-354`):
tether tension, collision safety elevation bounds, flight region,
winch velocity, and actuator limits. -/
@[ext]
structure PathBounds where
  /-- Maximum admissible winch tether tension $T_{\max} > 0$. -/
  maxTension : ℝ
  /-- Minimum tether-body elevation angle $\underline{\theta}_T$. -/
  thetaTLow : ℝ
  /-- Maximum tether-body elevation angle $\overline{\theta}_T$. -/
  thetaTHigh : ℝ
  /-- Minimum radial tether distance $r_{\min} > 0$. -/
  rMin : ℝ
  /-- Maximum radial tether distance $r_{\max} \ge r_{\min}$. -/
  rMax : ℝ
  /-- Minimum wind-frame elevation angle $\eta_{\min} > 0$. -/
  etaMin : ℝ
  /-- Maximum wind-frame elevation angle $\eta_{\max} < \pi / 2$. -/
  etaMax : ℝ
  /-- Maximum winch angular speed $|\dot{\theta}_{\mathrm{winch}}|$. -/
  maxWinchSpeed : ℝ
  /-- Maximum generator torque magnitude $|\tau_{\mathrm{generator}}|$. -/
  maxTauGen : ℝ
  /-- Maximum aileron, elevator, and rudder deflection magnitude $|\delta|$. -/
  maxDeflection : ℝ
  /-- Positivity of maximum tension. -/
  maxTension_pos : 0 < maxTension
  /-- Consistency of collision elevation bounds. -/
  thetaT_le : thetaTLow ≤ thetaTHigh
  /-- Positivity of minimum flight radius. -/
  rMin_pos : 0 < rMin
  /-- Consistency of radial flight bounds. -/
  r_le : rMin ≤ rMax
  /-- Positivity of minimum elevation angle. -/
  etaMin_pos : 0 < etaMin
  /-- Upper elevation strictly below zenith $\pi/2$. -/
  etaMax_lt : etaMax < Real.pi / 2
  /-- Consistency of elevation angle bounds. -/
  eta_le : etaMin ≤ etaMax

/-- Path inequality constraints $\mathbf{H}(\mathbf{x}, \mathbf{u}, \mathbf{z}) \le 0$
combining positive tether length ($0 < \theta_{\mathrm{winch}}$), positive forward longitudinal
airspeed ($0 < v_{a,x}^{\mathcal{B}}$, guarding aerodynamic flow angles), positive/bounded tether
tension, ground clearance, nonsingular pitch, tether-aircraft collision safety
(`Papers.arxiv_2407_14258.IsTetherCollisionSafe`), flight envelope, and actuator bounds. -/
noncomputable def IsPathAdmissible (plant : AWESPlant) (mode : TetherMode) (b : PathBounds)
    (x : DiffState) (u : CtrlInput) (z : AlgState) : Prop :=
  0 < x.thetaWinch ∧
  0 < (plantApparentVelB plant x).ofLp 0 ∧
  0 < z 2 ∧ z 2 ≤ b.maxTension ∧
  0 < (winchNodePosN (segmentNomLength plant.tether
    (tetherLength plant.winch.radius x.thetaWinch)) z).ofLp 2 ∧
  Real.cos x.pitch ≠ 0 ∧
  IsTetherCollisionSafe b.thetaTLow b.thetaTHigh
    (aircraftTetherForceB x.roll x.pitch x.yaw plant.wind.windDirAzimuth
      (plantTetherEndForceAndResidual plant mode x z).1) ∧
  b.rMin ≤ x.radialDist ∧ x.radialDist ≤ b.rMax ∧
  b.etaMin ≤ x.elevation ∧ x.elevation ≤ b.etaMax ∧
  |x.thetaWinchDot| ≤ b.maxWinchSpeed ∧
  |u.tauGen| ≤ b.maxTauGen ∧
  |u.deltaAileron| ≤ b.maxDeflection ∧
  |u.deltaElevator| ≤ b.maxDeflection ∧
  |u.deltaRudder| ≤ b.maxDeflection

/-- Unfolding characterization of `Papers.arxiv_2407_14258.IsPathAdmissible`. -/
theorem isPathAdmissible_iff (plant : AWESPlant) (mode : TetherMode) (b : PathBounds)
    (x : DiffState) (u : CtrlInput) (z : AlgState) :
    IsPathAdmissible plant mode b x u z ↔
      0 < x.thetaWinch ∧
      0 < (plantApparentVelB plant x).ofLp 0 ∧
      0 < z 2 ∧ z 2 ≤ b.maxTension ∧
      0 < (winchNodePosN (segmentNomLength plant.tether
        (tetherLength plant.winch.radius x.thetaWinch)) z).ofLp 2 ∧
      Real.cos x.pitch ≠ 0 ∧
      IsTetherCollisionSafe b.thetaTLow b.thetaTHigh
        (aircraftTetherForceB x.roll x.pitch x.yaw plant.wind.windDirAzimuth
          (plantTetherEndForceAndResidual plant mode x z).1) ∧
      b.rMin ≤ x.radialDist ∧ x.radialDist ≤ b.rMax ∧
      b.etaMin ≤ x.elevation ∧ x.elevation ≤ b.etaMax ∧
      |x.thetaWinchDot| ≤ b.maxWinchSpeed ∧
      |u.tauGen| ≤ b.maxTauGen ∧
      |u.deltaAileron| ≤ b.maxDeflection ∧
      |u.deltaElevator| ≤ b.maxDeflection ∧
      |u.deltaRudder| ≤ b.maxDeflection := Iff.rfl

/-- Initial cold-start consistency residual $\Psi(\mathbf{x}(0), \mathbf{z}(0))$, pairing
$\mathbf{g}(\mathbf{x}_0, \mathbf{z}_0)$ with the initial
wind-frame position anchor $\mathbf{p}_{\mathrm{aircraft}}^{\mathcal{W}}(0) - \mathbf{p}_0$. -/
noncomputable def coldStartResidual (plant : AWESPlant) (mode : TetherMode) (p0 : ℝ³)
    (x0 : DiffState) (z0 : AlgState) : ℝ³ × ℝ³ :=
  (awesAlgResidual plant mode x0 z0, x0.posW - p0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.coldStartResidual`. -/
theorem coldStartResidual_def (plant : AWESPlant) (mode : TetherMode) (p0 : ℝ³)
    (x0 : DiffState) (z0 : AlgState) :
    coldStartResidual plant mode p0 x0 z0 = (awesAlgResidual plant mode x0 z0, x0.posW - p0) := rfl

/-- Vanishing of `Papers.arxiv_2407_14258.coldStartResidual` characterizes simultaneous algebraic
consistency and
initial aircraft position anchoring. -/
theorem coldStartResidual_eq_zero_iff (plant : AWESPlant) (mode : TetherMode) (p0 : ℝ³)
    (x0 : DiffState) (z0 : AlgState) :
    coldStartResidual plant mode p0 x0 z0 = 0 ↔
      awesAlgResidual plant mode x0 z0 = 0 ∧ x0.posW = p0 := by
  rw [coldStartResidual, Prod.mk_eq_zero, sub_eq_zero]

/-- Periodic continuous-time Optimal Control Problem feasibility. -/
def IsOcpFeasible (plant : AWESPlant) (mode : TetherMode) (b : PathBounds) (cw : CostWeights)
    (p0 : ℝ³) (T : ℝ) (x : ℝ → DiffState) (u : ℝ → CtrlInput) (z : ℝ → AlgState) : Prop :=
  0 < T ∧
  (∀ t ∈ Set.Ico (0 : ℝ) T,
    IsDiffStateDerivAt plant mode 0 x (fun s ↦ ⟨u s, 0⟩) z t ∧
    awesAlgResidual plant mode (x t) (z t) = 0 ∧
    IsPathAdmissible plant mode b (x t) (u t) (z t)) ∧
  x 0 - x T = 0 ∧
  coldStartResidual plant mode p0 (x 0) (z 0) = 0 ∧
  IntervalIntegrable (fun t ↦ ocpStageCost plant mode cw (x t) (u t) (z t)) volume 0 T

/-- Unfolding characterization of `Papers.arxiv_2407_14258.IsOcpFeasible`. -/
theorem isOcpFeasible_iff (plant : AWESPlant) (mode : TetherMode) (b : PathBounds)
    (cw : CostWeights) (p0 : ℝ³) (T : ℝ) (x : ℝ → DiffState) (u : ℝ → CtrlInput)
    (z : ℝ → AlgState) :
    IsOcpFeasible plant mode b cw p0 T x u z ↔
      0 < T ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T,
        IsDiffStateDerivAt plant mode 0 x (fun s ↦ ⟨u s, 0⟩) z t ∧
        awesAlgResidual plant mode (x t) (z t) = 0 ∧
        IsPathAdmissible plant mode b (x t) (u t) (z t)) ∧
      x 0 - x T = 0 ∧
      coldStartResidual plant mode p0 (x 0) (z 0) = 0 ∧
      IntervalIntegrable (fun t ↦ ocpStageCost plant mode cw (x t) (u t) (z t)) volume 0 T :=
  Iff.rfl

/-- Average-power and regularization objective $\frac{1}{T} \int_0^T c(\mathbf{x}(t),
\mathbf{u}(t), \mathbf{z}(t))\,dt$. -/
noncomputable def ocpObjective (plant : AWESPlant) (mode : TetherMode) (cw : CostWeights)
    (T : ℝ) (x : ℝ → DiffState) (u : ℝ → CtrlInput) (z : ℝ → AlgState) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, ocpStageCost plant mode cw (x t) (u t) (z t)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.ocpObjective`. -/
theorem ocpObjective_def (plant : AWESPlant) (mode : TetherMode) (cw : CostWeights)
    (T : ℝ) (x : ℝ → DiffState) (u : ℝ → CtrlInput) (z : ℝ → AlgState) :
    ocpObjective plant mode cw T x u z =
      (1 / T) * ∫ t in (0 : ℝ)..T, ocpStageCost plant mode cw (x t) (u t) (z t) := rfl

/-- Global optimality of a feasible trajectory for the periodic OCP. -/
def IsOcpOptimal (plant : AWESPlant) (mode : TetherMode) (b : PathBounds) (cw : CostWeights)
    (p0 : ℝ³) (T : ℝ) (x : ℝ → DiffState) (u : ℝ → CtrlInput) (z : ℝ → AlgState) : Prop :=
  IsOcpFeasible plant mode b cw p0 T x u z ∧
  ∀ x' u' z', IsOcpFeasible plant mode b cw p0 T x' u' z' →
    ocpObjective plant mode cw T x u z ≤ ocpObjective plant mode cw T x' u' z'

/-- Homotopy Optimal Control Problem feasibility. -/
def IsHomotopyOcpFeasible (plant : AWESPlant) (mode : TetherMode) (b : PathBounds)
    (cw : CostWeights) (hw : HomotopyWeights) (lb ub : HomotopyParams) (x0 : ℝ → DiffState)
    (p0 : ℝ³) (T : ℝ) (x : ℝ → DiffState) (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState)
    (Φ : HomotopyParams) : Prop :=
  0 < T ∧
  HomotopyParams.inBox lb ub Φ ∧
  (∀ t ∈ Set.Ico (0 : ℝ) T,
    IsDiffStateDerivAt plant mode Φ x u z t ∧
    awesAlgResidual plant mode (x t) (z t) = 0 ∧
    IsPathAdmissible plant mode b (x t) (u t).base (z t)) ∧
  x 0 - x T = 0 ∧
  coldStartResidual plant mode p0 (x 0) (z 0) = 0 ∧
  IntervalIntegrable
    (fun t ↦ homotopyStageCost plant mode cw hw.stateWeights x0 (x t) (u t) (z t) Φ t +
      homotopyPenalty hw.penalty Φ) volume 0 T

/-- Unfolding characterization of `Papers.arxiv_2407_14258.IsHomotopyOcpFeasible`. -/
theorem isHomotopyOcpFeasible_iff (plant : AWESPlant) (mode : TetherMode) (b : PathBounds)
    (cw : CostWeights) (hw : HomotopyWeights) (lb ub : HomotopyParams) (x0 : ℝ → DiffState)
    (p0 : ℝ³) (T : ℝ) (x : ℝ → DiffState) (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState)
    (Φ : HomotopyParams) :
    IsHomotopyOcpFeasible plant mode b cw hw lb ub x0 p0 T x u z Φ ↔
      0 < T ∧
      HomotopyParams.inBox lb ub Φ ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T,
        IsDiffStateDerivAt plant mode Φ x u z t ∧
        awesAlgResidual plant mode (x t) (z t) = 0 ∧
        IsPathAdmissible plant mode b (x t) (u t).base (z t)) ∧
      x 0 - x T = 0 ∧
      coldStartResidual plant mode p0 (x 0) (z 0) = 0 ∧
      IntervalIntegrable
        (fun t ↦ homotopyStageCost plant mode cw hw.stateWeights x0 (x t) (u t) (z t) Φ t +
          homotopyPenalty hw.penalty Φ) volume 0 T := Iff.rfl

/-- Homotopy OCP objective $\frac{1}{T} \int_0^T (c_\Phi + \mathbf{s}^\top \mathbf{\Phi})\,dt$. -/
noncomputable def homotopyObjective (plant : AWESPlant) (mode : TetherMode) (cw : CostWeights)
    (hw : HomotopyWeights) (x0 : ℝ → DiffState) (T : ℝ) (x : ℝ → DiffState)
    (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState) (Φ : HomotopyParams) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T,
    (homotopyStageCost plant mode cw hw.stateWeights x0 (x t) (u t) (z t) Φ t +
      homotopyPenalty hw.penalty Φ)

/-- Global optimality of $(\mathbf{x}, \tilde{\mathbf{u}}, \mathbf{z}, \mathbf{\Phi})$ for the
homotopy OCP. -/
def IsHomotopyOcpOptimal (plant : AWESPlant) (mode : TetherMode) (b : PathBounds)
    (cw : CostWeights) (hw : HomotopyWeights) (lb ub : HomotopyParams) (x0 : ℝ → DiffState)
    (p0 : ℝ³) (T : ℝ) (x : ℝ → DiffState) (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState)
    (Φ : HomotopyParams) : Prop :=
  IsHomotopyOcpFeasible plant mode b cw hw lb ub x0 p0 T x u z Φ ∧
  ∀ x' u' z' Φ', IsHomotopyOcpFeasible plant mode b cw hw lb ub x0 p0 T x' u' z' Φ' →
    homotopyObjective plant mode cw hw x0 T x u z Φ ≤
      homotopyObjective plant mode cw hw x0 T x' u' z' Φ'

/-- For $T > 0$ and an integrable stage cost, the constant homotopy penalty separates out of the
time average in `\label{eq:ocp_homotopy}`:
$\frac{1}{T}\int_0^T (c_\Phi + \mathbf{s}^\top \mathbf{\Phi})\,dt =
\frac{1}{T}\int_0^T c_\Phi\,dt + \mathbf{s}^\top \mathbf{\Phi}$. -/
theorem homotopyObjective_eq_avg_add_penalty (plant : AWESPlant) (mode : TetherMode)
    (cw : CostWeights) (hw : HomotopyWeights) (x0 : ℝ → DiffState) {T : ℝ} (hT : 0 < T)
    (x : ℝ → DiffState) (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState) (Φ : HomotopyParams)
    (hint : IntervalIntegrable
      (fun t ↦ homotopyStageCost plant mode cw hw.stateWeights x0 (x t) (u t) (z t) Φ t)
      volume 0 T) :
    homotopyObjective plant mode cw hw x0 T x u z Φ =
      (1 / T) * ∫ t in (0 : ℝ)..T,
        homotopyStageCost plant mode cw hw.stateWeights x0 (x t) (u t) (z t) Φ t +
      homotopyPenalty hw.penalty Φ := by
  have hTne : T ≠ 0 := ne_of_gt hT
  rw [homotopyObjective, intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_add, ← mul_assoc,
    one_div_mul_cancel hTne, one_mul]

/-- **Exact Homotopy Reduction Theorem ($\mathbf{\Phi} = 0$)**: whenever $0 \in
[\underline{\mathbf{\Phi}}, \overline{\mathbf{\Phi}}]$, an augmented trajectory
$(\mathbf{x}, \tilde{\mathbf{u}}, \mathbf{z})$ is feasible at $\mathbf{\Phi} = 0$ for the
homotopy OCP if and only if $(\mathbf{x}, \mathbf{u}, \mathbf{z})$
(with $\mathbf{u} = \tilde{\mathbf{u}}_{\mathrm{base}}$) is feasible for the original OCP, and
both achieve the exact same objective value. -/
theorem homotopyOcp_equiv_original_at_zero (plant : AWESPlant) (mode : TetherMode)
    (b : PathBounds) (cw : CostWeights) (hw : HomotopyWeights) {lb ub : HomotopyParams}
    (hzero : HomotopyParams.inBox lb ub 0) (x0 : ℝ → DiffState) (p0 : ℝ³) (T : ℝ)
    (x : ℝ → DiffState) (u : ℝ → HomotopyCtrlInput) (z : ℝ → AlgState) :
    (IsHomotopyOcpFeasible plant mode b cw hw lb ub x0 p0 T x u z 0 ↔
      IsOcpFeasible plant mode b cw p0 T x (fun s ↦ (u s).base) z) ∧
    homotopyObjective plant mode cw hw x0 T x u z 0 =
      ocpObjective plant mode cw T x (fun s ↦ (u s).base) z := by
  have hrhs_fun : ∀ s, awesDiffRhs plant mode 0 (x s) (u s) (z s) =
      awesDiffRhs plant mode 0 (x s) ⟨(u s).base, 0⟩ (z s) := by
    intro s
    rw [awesDiffRhs_def, awesDiffRhs_def, plantEffectiveAeroAndTetherB_zero]
  have hcost_fun :
      (fun t ↦ homotopyStageCost plant mode cw hw.stateWeights x0 (x t) (u t) (z t) 0 t +
        homotopyPenalty hw.penalty 0) =
      fun t ↦ ocpStageCost plant mode cw (x t) (u t).base (z t) := by
    ext t
    rw [homotopyPenalty_zero_right, add_zero, homotopyStageCost_zero]
  refine ⟨?_, ?_⟩
  · simp only [IsHomotopyOcpFeasible, IsOcpFeasible, isDiffStateDerivAt_iff, hzero, true_and,
      hrhs_fun, hcost_fun]
  · simp only [homotopyObjective, ocpObjective, hcost_fun]

/-- Every feasible solution $(\mathbf{x}, \mathbf{u}, \mathbf{z})$ of the original OCP embeds
canonically at $(\mathbf{\Phi} = 0, \hat{\mathbf{u}} = 0)$ as a feasible solution of the
homotopy OCP with identical objective value. -/
theorem homotopyOcp_feasible_lift_zero (plant : AWESPlant) (mode : TetherMode)
    (b : PathBounds) (cw : CostWeights) (hw : HomotopyWeights) {lb ub : HomotopyParams}
    (hzero : HomotopyParams.inBox lb ub 0) (x0 : ℝ → DiffState) (p0 : ℝ³) (T : ℝ)
    {x : ℝ → DiffState} {u : ℝ → CtrlInput} {z : ℝ → AlgState}
    (hfeas : IsOcpFeasible plant mode b cw p0 T x u z) :
    IsHomotopyOcpFeasible plant mode b cw hw lb ub x0 p0 T x (fun s ↦ ⟨u s, 0⟩) z 0 ∧
      homotopyObjective plant mode cw hw x0 T x (fun s ↦ ⟨u s, 0⟩) z 0 =
        ocpObjective plant mode cw T x u z := by
  have heq := homotopyOcp_equiv_original_at_zero plant mode b cw hw hzero x0 p0 T x
    (fun s ↦ ⟨u s, 0⟩) z
  exact ⟨heq.1.mpr hfeas, heq.2⟩

/-- **Homotopy Optimality Recovery at $\mathbf{\Phi} = 0$**: if an augmented trajectory
$(\mathbf{x}, \tilde{\mathbf{u}}, \mathbf{z})$ is globally optimal for the homotopy OCP at
$\mathbf{\Phi} = 0$, then $(\mathbf{x}, \tilde{\mathbf{u}}_{\mathrm{base}}, \mathbf{z})$ is
globally optimal for the original OCP. -/
theorem homotopyOcp_optimal_at_zero_implies_original (plant : AWESPlant) (mode : TetherMode)
    (b : PathBounds) (cw : CostWeights) (hw : HomotopyWeights) {lb ub : HomotopyParams}
    (hzero : HomotopyParams.inBox lb ub 0) (x0 : ℝ → DiffState) (p0 : ℝ³) (T : ℝ)
    {x : ℝ → DiffState} {u : ℝ → HomotopyCtrlInput} {z : ℝ → AlgState}
    (hopt : IsHomotopyOcpOptimal plant mode b cw hw lb ub x0 p0 T x u z 0) :
    IsOcpOptimal plant mode b cw p0 T x (fun s ↦ (u s).base) z := by
  have heq := homotopyOcp_equiv_original_at_zero plant mode b cw hw hzero x0 p0 T x u z
  refine ⟨heq.1.mp hopt.1, fun x' u' z' hfeas' ↦ ?_⟩
  have hlift := homotopyOcp_feasible_lift_zero plant mode b cw hw hzero x0 p0 T hfeas'
  have hle := hopt.2 x' (fun s ↦ ⟨u' s, 0⟩) z' 0 hlift.1
  linarith [heq.2, hlift.2]

/-- **Cold-Start Index-1 Massless Tether ODE Reduction**: given
$l_{\mathrm{tether},0} > 0$, positive winch tension $z_{0,2} > 0$, strict ground clearance at the
winch node, and a cold-started DAE trajectory satisfying
`Papers.arxiv_2407_14258.coldStartResidual = 0` and
`Papers.arxiv_2407_14258.masslessTetherAlgMap = 0` near $t_0$ (with standing $N \ge 1$ from
`Papers.arxiv_2407_14258.TetherParams`),
there exists a local $C^1$ algebraic solver $\zeta$ with $\mathbf{z}(t) = \zeta(\mathbf{p}_a(t))$
and the trajectory satisfies a pure reduced ODE near $t_0$. -/
theorem coldStart_massless_ode_reduction
    (p : TetherParams)
    {x : ℝ → DiffState} {u : ℝ → CtrlInput} {z : ℝ → AlgState}
    {lTether : ℝ} (hl : 0 < lTether) {p0 : ℝ³} {t₀ : ℝ}
    (hx_cont : ContinuousAt (fun t ↦ (x t).posW) t₀)
    (hz_cont : ContinuousAt z t₀)
    (hz0_pos : 0 < z t₀ 2)
    (hground : 0 < (winchNodePosN (segmentNomLength p lTether) (z t₀)).ofLp 2)
    (hinit : masslessTetherAlgMap p lTether p0 (z t₀) = 0 ∧ (x t₀).posW = p0)
    (hzero : ∀ᶠ t in nhds t₀, masslessTetherAlgMap p lTether (x t).posW (z t) = 0)
    {f : ℝ³ → CtrlInput → AlgState → ℝ³}
    (hode : ∀ᶠ t in nhds t₀, HasDerivAt (fun s ↦ (x s).posW) (f (x t).posW (u t) (z t)) t) :
    ∃ U : Set ℝ³, ∃ ζ : ℝ³ → AlgState,
      IsOpen U ∧ p0 ∈ U ∧ ContDiffOn ℝ 1 ζ U ∧ ζ p0 = z t₀ ∧
      (∀ᶠ t in nhds t₀,
        z t = ζ (x t).posW ∧
          HasDerivAt (fun s ↦ (x s).posW) (f (x t).posW (u t) (ζ (x t).posW)) t) := by
  have hcos : Real.cos (z t₀ 0) ≠ 0 :=
    (isUnit_masslessTetherAlgJacobian_of_groundClearance p hl hz0_pos hground).1
  obtain ⟨U, ζ, hU_open, hp0_U, hζ_diff, hζ_self, -, hequiv⟩ :=
    masslessTetherAlgMap_has_local_implicit_branch p hl hz0_pos hcos hinit.1
  have htend : Filter.Tendsto (fun t ↦ ((x t).posW, z t)) (nhds t₀) (nhds (p0, z t₀)) := by
    rw [← hinit.2]
    exact hx_cont.prodMk hz_cont
  refine ⟨U, ζ, hU_open, hp0_U, hζ_diff, hζ_self, ?_⟩
  filter_upwards [htend.eventually hequiv, hzero, hode] with t hteq hgt hdt
  have hzt : z t = ζ (x t).posW := hteq.mp hgt
  exact ⟨hzt, hzt ▸ hdt⟩

end OcpAndHomotopyFormulation

end

end Papers.arxiv_2407_14258
