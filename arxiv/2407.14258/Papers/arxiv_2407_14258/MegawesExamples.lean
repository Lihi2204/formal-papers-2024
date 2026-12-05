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

public import Papers.arxiv_2407_14258.OptimalControlAndHomotopy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# MegAWES Parameter Instantiation and Joint Non-Vacuity (`arXiv:2407.14258`)

Concrete Section 4 MegAWES plant instantiation ($42.5\,\mathrm{m}$ wing span, $15\,\mathrm{m/s}$
logarithmic wind-shear profile, $N = 10$ tether segments, $90\,\mathrm{s}$ / $270$-node multiple
shooting parameters) and explicit joint non-vacuity proofs for both the original periodic optimal
control problem (`\label{eq:ocp}`, $\mathbf{\Phi} = 0$) and the Stage 1 penalty homotopy optimal
control problem (`\label{eq:ocp_homotopy}`, $\mathbf{\Phi} = (1, 0, 1)$) from Omid Heydarnia,
Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur, *Optimal Path Planning of Airborne Wind
Energy Systems with a Flexible Tether* (`arXiv:2407.14258`,
<https://arxiv.org/abs/2407.14258>):

1. **Concrete MegAWES plant and path bounds** (`clean_main.tex:424-426`):
   `Papers.arxiv_2407_14258.megawesPlant`, `Papers.arxiv_2407_14258.megawesPathBounds`,
   `Papers.arxiv_2407_14258.megawesCostWeights`,
   `Papers.arxiv_2407_14258.megawesHomotopyWeights`,
   `Papers.arxiv_2407_14258.megawesHorizonSec`, `Papers.arxiv_2407_14258.megawesShootingNodes`.
2. **Joint non-vacuity at $\mathbf{\Phi} = 0$ in rigid-ablation mode**:
   `Papers.arxiv_2407_14258.megawesSteadyEq_isOcpFeasible` constructs an explicit equilibrium
   trajectory with
   strictly positive tether tension, strict ground clearance, tether-aircraft collision safety,
   exact aerodynamic lift-drag-tether-gravity balance, and exact Hooke tether closure (see
   `Papers.arxiv_2407_14258.FlexibleTetherExamples` for the $N = 10$ flexible-tether witness).
3. **Time-varying periodic pumping witness**:
   `Papers.arxiv_2407_14258.megawesStageOnePeriodic_isHomotopyOcpFeasible` constructs an explicit
   non-constant
   $2\pi$-periodic trajectory with oscillating winch angle, oscillating radial position and body
   velocity, varying positive tension, and nonzero generator torque solving Stage 1 of the homotopy
   OCP.

## Main declarations

- `Papers.arxiv_2407_14258.megawesPlant`, `Papers.arxiv_2407_14258.megawesPathBounds`,
  `Papers.arxiv_2407_14258.megawesCostWeights`,
  `Papers.arxiv_2407_14258.megawesHomotopyWeights`, `Papers.arxiv_2407_14258.megawesHorizonSec`,
  `Papers.arxiv_2407_14258.megawesShootingNodes`.
- `Papers.arxiv_2407_14258.megawesEqState`, `Papers.arxiv_2407_14258.megawesEqInput`,
  `Papers.arxiv_2407_14258.megawesEqAlg`.
- `Papers.arxiv_2407_14258.megawesSteadyEq_isOcpFeasible`,
  `Papers.arxiv_2407_14258.megawesStageOnePeriodic_isHomotopyOcpFeasible`.

## Source correspondence

- `clean_main.tex` lines 424–426 (MegAWES $42.5\,\mathrm{m}$ span, $15\,\mathrm{m/s}$ logarithmic
  wind, $90\,\mathrm{s}$ / $N_t = 270$ shooting nodes, $N = 10$ tether segments):
  `Papers.arxiv_2407_14258.megawesPlant`, `Papers.arxiv_2407_14258.megawesHorizonSec`,
  `Papers.arxiv_2407_14258.megawesShootingNodes`.
- `clean_main.tex` lines 285–297, 330–354, 435–445:
  `Papers.arxiv_2407_14258.megawesSteadyEq_isOcpFeasible`.
- `clean_main.tex` lines 369–419:
  `Papers.arxiv_2407_14258.megawesStageOnePeriodic_isHomotopyOcpFeasible`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open InnerProductGeometry Matrix MeasureTheory WithLp
open scoped EuclideanSpace RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section MegawesPlantDefinition

/-- Reference dynamic pressure $\frac{1}{2} \rho v_{\mathrm{ref}}^2$ at $15\,\mathrm{m/s}$. -/
noncomputable def megawesQDyn : ℝ := (1 / 2 : ℝ) * (49 / 40) * 15 ^ 2
/-- Reference equilibrium wing drag force ($\mathrm{N}$). -/
noncomputable def megawesForceDrag : ℝ := megawesQDyn * 150 * (1 / 10)
/-- Reference equilibrium wing lift force ($\mathrm{N}$). -/
noncomputable def megawesForceLift : ℝ := megawesQDyn * 150 * 1
/-- Scalar coefficient for equilibrium rigid-tether drag. -/
noncomputable def megawesEqTetherDragC : ℝ :=
  (1 / 8 : ℝ) * (49 / 40) * 1 * 399 * (3 / 100) * 9
/-- Equilibrium winch tether tension $T_{\mathrm{eq}}$ ($\mathrm{N}$). -/
noncomputable def megawesTensionEq : ℝ :=
  (5 / 4) * (megawesForceDrag + (27 / 5) * megawesEqTetherDragC)
/-- Aircraft mass $m$ ($\mathrm{kg}$) balancing lift, tether vertical pull, tether drag, and
rigid-tether gravitational weight. -/
noncomputable def megawesMassVal : ℝ :=
  (megawesForceLift - (3 / 5) * megawesTensionEq - (36 / 5) * megawesEqTetherDragC - 399) / 10
/-- Effective axial tether stiffness $E A$ ($\mathrm{N}$). -/
noncomputable def megawesEA : ℝ := (10 / 11 : ℝ) * 399 * megawesTensionEq

/-- Positivity of the reference equilibrium tension `Papers.arxiv_2407_14258.megawesTensionEq`. -/
theorem megawesTensionEq_pos : 0 < megawesTensionEq := by
  dsimp only [megawesTensionEq, megawesForceDrag, megawesEqTetherDragC, megawesQDyn]
  norm_num

/-- Positivity of the MegAWES aircraft mass `Papers.arxiv_2407_14258.megawesMassVal`. -/
theorem megawesMassVal_pos : 0 < megawesMassVal := by
  dsimp only [megawesMassVal, megawesForceLift, megawesTensionEq, megawesForceDrag,
    megawesEqTetherDragC, megawesQDyn]
  norm_num

/-- Positivity of the effective tether axial stiffness `Papers.arxiv_2407_14258.megawesEA`. -/
theorem megawesEA_pos : 0 < megawesEA := by
  have hT := megawesTensionEq_pos
  dsimp only [megawesEA]
  positivity

private lemma megawesTensionEq_le_bound : megawesTensionEq ≤ 10000 := by
  dsimp only [megawesTensionEq, megawesForceDrag, megawesEqTetherDragC, megawesQDyn]
  norm_num

/-- Lower bound $E A \ge 900\,\mathrm{kN}$ on the effective MegAWES tether stiffness
`Papers.arxiv_2407_14258.megawesEA`. -/
theorem megawesEA_ge_bound : 900000 ≤ megawesEA := by
  dsimp only [megawesEA, megawesTensionEq, megawesForceDrag, megawesEqTetherDragC, megawesQDyn]
  norm_num

/-- Static aerodynamic polynomials for the MegAWES wing, elevator, and rudder. -/
noncomputable def megawesWingAero : WingAeroModel where
  wingLift := { c2 := 0, c1 := 5, c0 := 1 }
  wingDrag := { c2 := 1, c1 := 0, c0 := 1 / 10 }
  wingPitchMoment := { c2 := 0, c1 := -1, c0 := 0 }
  elevLift := { c2 := 0, c1 := 1, c0 := 0 }
  elevDrag := { c2 := 1, c1 := 0, c0 := 0 }
  rudderLift := { c2 := 0, c1 := 1, c0 := 0 }
  rudderDrag := { c2 := 1, c1 := 0, c0 := 0 }

/-- Aerodynamic surface geometry for the $42.5\,\mathrm{m}$ wingspan MegAWES aircraft. -/
noncomputable def megawesAeroSpec : AeroSurfaceSpec where
  wing := megawesWingAero
  wingArea := 150
  wingSpan := 42.5
  meanChord := 4
  elevAreaRatio := 1 / 5
  rudderAreaRatio := 1 / 10
  aileronRollGain := 1
  elevatorPitchGain := 1
  rudderYawGain := 1
  wingArea_pos := by norm_num
  wingSpan_pos := by norm_num
  meanChord_pos := by norm_num
  elevAreaRatio_nonneg := by norm_num
  rudderAreaRatio_nonneg := by norm_num

/-- Rigid-body aircraft parameters for the MegAWES instantiation. -/
noncomputable def megawesAircraftParams : AircraftParams where
  mass := megawesMassVal
  inertia := Matrix.diagonal ![1000, 1000, 2000]
  mass_pos := megawesMassVal_pos
  inertia_symm := Matrix.isSymm_diagonal _
  inertia_posDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    fin_cases i <;> dsimp at hi <;>
      nlinarith [mul_self_pos.mpr hi, mul_self_nonneg (x 0), mul_self_nonneg (x 1),
        mul_self_nonneg (x 2)]

/-- Ground-station winch parameters for the MegAWES instantiation. -/
noncomputable def megawesWinchParams : WinchParams where
  inertia := 50
  radius := 1 / 2
  damping := 1
  inertia_pos := by norm_num
  radius_pos := by norm_num
  damping_nonneg := by norm_num

/-- Discretized $N = 10$ tether parameters for the MegAWES instantiation (`clean_main.tex:506`). -/
noncomputable def megawesTetherParams : TetherParams where
  numInternalNodes := 10
  density := 1 / 5
  diameter := 3 / 100
  dragCoeff := 1
  youngModulus := megawesEA
  area := 1
  gravity := 10
  density_pos := by norm_num
  diameter_pos := by norm_num
  dragCoeff_nonneg := by norm_num
  youngModulus_pos := megawesEA_pos
  area_pos := by norm_num
  gravity_nonneg := by norm_num
  numInternalNodes_pos := by norm_num

/-- Logarithmic wind-shear profile with $15\,\mathrm{m/s}$ reference speed (`clean_main.tex:424`).
-/
noncomputable def megawesWindSpec : LogWindSpec where
  windDirAzimuth := 0
  refSpeed := 15
  refHeight := 240
  roughnessLength := 1 / 10
  refSpeed_nonneg := by norm_num
  roughnessLength_pos := by norm_num
  roughness_lt_refHeight := by norm_num

/-- Megawatt-scale MegAWES plant instance (`clean_main.tex:424-426`) with $42.5\,\mathrm{m}$ wing
span, $15\,\mathrm{m/s}$ logarithmic wind profile, and $N = 10$ tether segments ($11$ lumped
masses). -/
noncomputable def megawesPlant : AWESPlant where
  aircraft := megawesAircraftParams
  aero := megawesAeroSpec
  winch := megawesWinchParams
  tether := megawesTetherParams
  wind := megawesWindSpec
  airDensity := fun _ ↦ 49 / 40

/-- Reference MegAWES trajectory path bounds (`clean_main.tex:348-354`). -/
noncomputable def megawesPathBounds : PathBounds where
  maxTension := 1000000
  thetaTLow := -(Real.pi / 2)
  thetaTHigh := Real.pi / 2
  rMin := 100
  rMax := 1000
  etaMin := 1 / 10
  etaMax := Real.pi / 3
  maxWinchSpeed := 50
  maxTauGen := 1000000
  maxDeflection := 1
  maxTension_pos := by norm_num
  thetaT_le := by linarith [Real.pi_pos]
  rMin_pos := by norm_num
  r_le := by norm_num
  etaMin_pos := by norm_num
  etaMax_lt := by linarith [Real.pi_pos]
  eta_le := by linarith [Real.two_le_pi]

/-- Reference cost weights $\Gamma$ for MegAWES. -/
def megawesCostWeights : CostWeights where
  gammaOmega := fun _ ↦ 1
  gammaBeta := 1
  gammaOmega_nonneg := fun _ ↦ by norm_num
  gammaBeta_nonneg := by norm_num

/-- Reference homotopy penalty and tracking weights. -/
def megawesHomotopyWeights : HomotopyWeights where
  stateWeights := fun _ ↦ 1
  penalty := ⟨1, 1, 1⟩
  stateWeights_nonneg := fun _ ↦ by norm_num
  penalty_phi1_pos := by norm_num
  penalty_phi2_pos := by norm_num
  penalty_phi3_pos := by norm_num

/-- Multiple-shooting horizon $T_f = 90\,\mathrm{s}$ from Section 4 (`clean_main.tex:426`). -/
def megawesHorizonSec : ℝ := 90
/-- Number of multiple-shooting intervals $N_t = 270$ from Section 4 (`clean_main.tex:426`). -/
def megawesShootingNodes : ℕ := 270

/-- Reference aircraft elevation angle $\eta_{\mathrm{eq}} = \arcsin(3/5)$. -/
noncomputable def megawesEtaEq : ℝ := Real.arcsin (3 / 5)
/-- Reference winch force polar angle $\theta_{N,\mathrm{eq}} = \arcsin(4/5)$. -/
noncomputable def megawesThetaNEq : ℝ := Real.arcsin (4 / 5)

end MegawesPlantDefinition

section TrigAndRigidTetherHelpers

private lemma sin_megawesEtaEq : Real.sin megawesEtaEq = 3 / 5 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

private lemma cos_megawesEtaEq : Real.cos megawesEtaEq = 4 / 5 := by
  have hsq : Real.cos megawesEtaEq ^ 2 = (4 / 5 : ℝ) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq megawesEtaEq
    rw [sin_megawesEtaEq] at h1
    linarith
  have hnonneg : 0 ≤ Real.cos megawesEtaEq := Real.cos_arcsin_nonneg _
  nlinarith

private lemma sin_megawesThetaNEq : Real.sin megawesThetaNEq = 4 / 5 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

private lemma cos_megawesThetaNEq : Real.cos megawesThetaNEq = 3 / 5 := by
  have hsq : Real.cos megawesThetaNEq ^ 2 = (3 / 5 : ℝ) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq megawesThetaNEq
    rw [sin_megawesThetaNEq] at h1
    linarith
  have hnonneg : 0 ≤ Real.cos megawesThetaNEq := Real.cos_arcsin_nonneg _
  nlinarith

/-- Admissibility interval $\eta_{\mathrm{eq}} \in [0.1, \pi/3]$ for
`Papers.arxiv_2407_14258.megawesEtaEq`. -/
theorem megawesEtaEq_bounds : 1 / 10 ≤ megawesEtaEq ∧ megawesEtaEq ≤ Real.pi / 3 := by
  have hmem := Real.arcsin_mem_Icc (3 / 5 : ℝ)
  have hlo : (1 / 10 : ℝ) < megawesEtaEq := by
    have h1 : (1 / 10 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
    have hsin : Real.sin (1 / 10 : ℝ) < Real.sin megawesEtaEq := by
      rw [sin_megawesEtaEq]
      have hsle : Real.sin (1 / 10 : ℝ) ≤ 1 / 10 := Real.sin_le (by norm_num)
      linarith
    exact Real.strictMonoOn_sin.lt_iff_lt h1 hmem |>.mp hsin
  have hhi : megawesEtaEq < Real.pi / 3 := by
    have h2 : Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin : Real.sin megawesEtaEq < Real.sin (Real.pi / 3) := by
      rw [sin_megawesEtaEq, Real.sin_pi_div_three]
      have hsq : (6 / 5 : ℝ) ^ 2 < √3 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have hlt : (6 / 5 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
      linarith
    exact Real.strictMonoOn_sin.lt_iff_lt hmem h2 |>.mp hsin
  exact ⟨le_of_lt hlo, le_of_lt hhi⟩

private lemma sphericalDir_zero_etaEq :
    sphericalDir 0 megawesEtaEq = toLp 2 ![4 / 5, 0, 3 / 5] := by
  ext i
  fin_cases i
  · simp [sphericalDir_apply_zero, cos_megawesEtaEq]
  · simp [sphericalDir_apply_one]
  · simp [sphericalDir_apply_two, sin_megawesEtaEq]

/-- Reference winch force unit direction $(4/5, 0, 3/5)^\top$ at $\phi_N = 0$ and
$\theta_N = \theta_{N,\mathrm{eq}}$. -/
theorem winchUnitDir_zero_thetaNEq :
    winchUnitDir 0 megawesThetaNEq = toLp 2 ![4 / 5, 0, 3 / 5] := by
  ext i
  fin_cases i
  · simp [winchUnitDir_apply_zero, sin_megawesThetaNEq]
  · simp [winchUnitDir_apply_one]
  · simp [winchUnitDir_apply_two, cos_megawesThetaNEq]

/-- Coordinate action of $(\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}(0, 0, \pi))^{-1}
\mathrm{R}_{\mathcal{O}}^{\mathcal{W}}(0)$ on $\mathbb{R}^3$. -/
theorem so3_inv_attitudeOB_pi_mul_windFrameOW (v : ℝ³) :
    so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0) v =
      toLp 2 ![-v.ofLp 0, v.ofLp 1, -v.ofLp 2] := by
  rw [so3LinearIsometryEquiv_apply]
  ext i
  fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma so3_inv_windFrameOW_mul_attitudeOB_pi (v : ℝ³) :
    so3LinearIsometryEquiv ((windFrameOW 0)⁻¹ * attitudeOB 0 0 Real.pi) v =
      toLp 2 ![-v.ofLp 0, v.ofLp 1, -v.ofLp 2] := by
  rw [so3LinearIsometryEquiv_apply]
  ext i
  fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma rigidTetherShoot_of_cross3_eq_zero (p : TetherParams) (lTether : ℝ)
    {p_a v_a : ℝ³} (hcross : cross3 p_a v_a = 0) (z : Fin 3 → ℝ) :
    rigidTetherShoot p lTether p_a v_a z =
      (winchForceN z, masslessTetherNodeTipPos p lTether z) := by
  have hst : ∀ k : ℕ,
      rigidTetherShootState p lTether p_a v_a z k =
        (winchForceN z, masslessTetherPosSeq p lTether z k) := by
    intro k
    induction k with
    | zero => simp [rigidTetherShootState_zero, masslessTetherPosSeq_zero]
    | succ k ih =>
        simp [rigidTetherShootState_succ, ih, rigidTetherShootStep_def, tetherNodeAccel_def,
          tetherAngVel_def, hcross, masslessTetherPosSeq_succ]
  rw [rigidTetherShoot_def, masslessTetherNodeTipPos_def, hst]

private lemma megawesTipPos_eq_of_length {lTether T : ℝ} (hl : 0 < lTether) (hT : 0 < T)
    (hEA : T = megawesEA / ((10 / 11 : ℝ) * lTether)) :
    masslessTetherNodeTipPos megawesTetherParams lTether ![0, megawesThetaNEq, T] =
      (lTether + 1) • toLp 2 ![4 / 5, 0, 3 / 5] := by
  have hcf := masslessTetherNodeTipPos_eq_closedForm megawesTetherParams lTether
    (z := ![0, megawesThetaNEq, T]) (by simpa using hT)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hcf
  rw [hcf, winchUnitDir_zero_thetaNEq]
  congr 1
  rw [segmentNomLength_def]
  have hEApos : megawesEA ≠ 0 := ne_of_gt megawesEA_pos
  have hl0 : lTether ≠ 0 := ne_of_gt hl
  have hN : (megawesTetherParams.numInternalNodes : ℝ) = 10 := by
    dsimp [megawesTetherParams]
  have hE : megawesTetherParams.youngModulus = megawesEA := rfl
  have hA : megawesTetherParams.area = 1 := rfl
  rw [hN, hE, hA, hEA]
  field_simp [hEApos, hl0]
  ring

end TrigAndRigidTetherHelpers

section NonVacuityWitnesses

/-- Steady equilibrium differential state $\mathbf{x}_{\mathrm{eq}}$ for MegAWES at radial
distance $400\,\mathrm{m}$, elevation $\eta = \arcsin(3/5)$, height $240\,\mathrm{m}$, and
upwind heading $\psi = \pi$. -/
noncomputable def megawesEqState : DiffState where
  thetaWinch := 798
  thetaWinchDot := 0
  velB := 0
  omegaB := 0
  eulerAngles := toLp 2 ![0, 0, Real.pi]
  sphericalCoords := toLp 2 ![0, megawesEtaEq, 400]

/-- Steady equilibrium control input $\mathbf{u}_{\mathrm{eq}}$ holding the stationary winch
drum against `megawesTensionEq`. -/
noncomputable def megawesEqInput : CtrlInput where
  tauGen := (1 / 2) * megawesTensionEq
  deltaAileron := 0
  deltaElevator := 0
  deltaRudder := 0

/-- Steady equilibrium algebraic state $\mathbf{z}_{\mathrm{eq}} = (0, \arcsin(4/5),
T_{\mathrm{eq}})^\top$. -/
noncomputable def megawesEqAlg : AlgState :=
  ![0, megawesThetaNEq, megawesTensionEq]

private lemma megawesEqState_posW :
    megawesEqState.posW = (400 : ℝ) • toLp 2 ![4 / 5, 0, 3 / 5] := by
  rw [DiffState.posW_def, DiffState.azimuth_def, DiffState.elevation_def, DiffState.radialDist_def,
    sphericalPosW_def]
  change (400 : ℝ) • sphericalDir 0 megawesEtaEq = _
  rw [sphericalDir_zero_etaEq]

private lemma megawesEqState_velW : megawesEqState.velW 0 = 0 := by
  rw [DiffState.velW_def]
  change so3LinearIsometryEquiv _ (0 : ℝ³) = 0
  exact map_zero _

private lemma megawesEqState_apparentVelB :
    plantApparentVelB megawesPlant megawesEqState = toLp 2 ![15, 0, 0] := by
  rw [plantApparentVelB_def, apparentVelB_def, apparentVelW_def, DiffState.roll_def,
    DiffState.pitch_def, DiffState.yaw_def]
  change so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0)
      (megawesEqState.velW 0 - logWindVelW megawesWindSpec (megawesEqState.posW.ofLp 2)) = _
  have hz : (megawesEqState.posW).ofLp 2 = 240 := by
    rw [megawesEqState_posW, PiLp.smul_apply, smul_eq_mul]
    norm_num
  rw [megawesEqState_velW, hz, logWindVelW_def]
  change so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0)
      (0 - logWindSpeed megawesWindSpec megawesWindSpec.refHeight •
        EuclideanSpace.basisFun (Fin 3) ℝ 0) = _
  rw [logWindSpeed_refHeight, zero_sub, map_neg, so3_inv_attitudeOB_pi_mul_windFrameOW]
  ext i
  fin_cases i
  · simp [megawesWindSpec, EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply]

private lemma megawesEqState_tetherRes :
    plantTetherEndForceAndResidual megawesPlant .rigidAblation megawesEqState megawesEqAlg =
      (megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5], 0) := by
  rw [plantTetherEndForceAndResidual_rigid]
  have hlen : tetherLength megawesPlant.winch.radius megawesEqState.thetaWinch = 399 := by
    rw [tetherLength_def]
    change (1 / 2 : ℝ) * 798 = 399
    norm_num
  have haz : megawesPlant.wind.windDirAzimuth = 0 := rfl
  rw [haz, hlen, megawesEqState_velW, rigidTetherShoot_of_cross3_eq_zero _ _ (cross3_zero_right _)]
  have hforce : winchForceN megawesEqAlg = megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5] := by
    rw [winchForceN_def]
    change megawesTensionEq • winchUnitDir 0 megawesThetaNEq = _
    rw [winchUnitDir_zero_thetaNEq]
  have htip : masslessTetherNodeTipPos megawesPlant.tether 399 megawesEqAlg =
      megawesEqState.posW := by
    change masslessTetherNodeTipPos megawesTetherParams 399
        ![0, megawesThetaNEq, megawesTensionEq] = _
    rw [megawesTipPos_eq_of_length (by norm_num) megawesTensionEq_pos (by
        dsimp only [megawesEA]; field_simp), megawesEqState_posW]
    norm_num
  dsimp only
  rw [hforce, htip, sub_self]

private lemma megawesEq_aero_eval :
    aeroForceTorqueB megawesAeroSpec (49 / 40) (toLp 2 ![15, 0, 0]) megawesEqInput =
      (toLp 2 ![-megawesForceDrag, 0, -megawesForceLift], 0) := by
  have hvnorm : ‖(toLp 2 ![15, 0, 0] : ℝ³)‖ = 15 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hα : angleOfAttack (toLp 2 ![15, 0, 0]) = 0 := by
    rw [angleOfAttack_def]
    simp
  have hβ : sideslipAngle (toLp 2 ![15, 0, 0]) = 0 := by
    rw [sideslipAngle_def]
    simp
  rw [aeroForceTorqueB_def, hvnorm, hα, hβ]
  simp only [aeroPolyEval_zero, Real.sin_zero, Real.cos_zero, neg_zero, OfNat.ofNat_ne_zero,
    ↓reduceIte]
  ext1
  · ext i
    fin_cases i
    · simp [megawesAeroSpec, megawesWingAero, megawesForceDrag, megawesQDyn,
        EuclideanSpace.basisFun_apply]
    · simp [megawesAeroSpec, megawesWingAero, EuclideanSpace.basisFun_apply]
    · simp [megawesAeroSpec, megawesWingAero, megawesForceLift, megawesQDyn,
        EuclideanSpace.basisFun_apply]
  · ext i
    fin_cases i <;> simp [megawesAeroSpec, megawesWingAero, megawesEqInput]

private lemma megawesEq_rigidDragAndGravB :
    let vAppW := apparentVelW (megawesEqState.velW megawesPlant.wind.windDirAzimuth)
      (logWindVelW megawesPlant.wind (megawesEqState.posW.ofLp 2))
    let vAppPerpW := velNormal megawesEqState.posW vAppW
    let lTether := tetherLength megawesPlant.winch.radius megawesEqState.thetaWinch
    let fDragW := rigidTetherWholeDrag (megawesPlant.airDensity (megawesEqState.posW.ofLp 2))
      megawesPlant.tether.dragCoeff lTether megawesPlant.tether.diameter vAppPerpW
    let fGravW := rigidTetherWholeGravity megawesPlant.tether.density lTether
      megawesPlant.tether.gravity
    so3LinearIsometryEquiv
      ((attitudeOB megawesEqState.roll megawesEqState.pitch megawesEqState.yaw)⁻¹ *
        windFrameOW megawesPlant.wind.windDirAzimuth) (fDragW + fGravW) =
      toLp 2 ![-(megawesEqTetherDragC * (27 / 5)), 0, megawesEqTetherDragC * (36 / 5) + 399] := by
  intro vAppW vAppPerpW lTether fDragW fGravW
  have hz : (megawesEqState.posW).ofLp 2 = 240 := by
    rw [megawesEqState_posW, PiLp.smul_apply, smul_eq_mul]; norm_num
  have haz : megawesPlant.wind.windDirAzimuth = 0 := rfl
  have hvw : megawesEqState.velW megawesPlant.wind.windDirAzimuth = 0 := by
    rw [haz]; exact megawesEqState_velW
  have hvapp : vAppW = toLp 2 ![-15, 0, 0] := by
    dsimp only [vAppW]
    rw [hvw, hz, apparentVelW_def, logWindVelW_def]
    change 0 - logWindSpeed megawesWindSpec megawesWindSpec.refHeight •
      EuclideanSpace.basisFun (Fin 3) ℝ 0 = _
    rw [logWindSpeed_refHeight]
    ext i; fin_cases i <;>
      simp [megawesWindSpec, EuclideanSpace.basisFun_apply]
  have hvperp : vAppPerpW = toLp 2 ![-(27 / 5), 0, 36 / 5] := by
    dsimp only [vAppPerpW]
    rw [velNormal_def, velParallel_def, hvapp, megawesEqState_posW]
    have hinn : ⟪(400 : ℝ) • (toLp 2 ![4 / 5, 0, 3 / 5] : ℝ³),
        (toLp 2 ![-15, 0, 0] : ℝ³)⟫ = -4800 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    have hnorm : ‖(400 : ℝ) • (toLp 2 ![4 / 5, 0, 3 / 5] : ℝ³)‖ ^ 2 = 160000 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
      norm_num
    rw [hinn, hnorm]
    ext i; fin_cases i <;> simp <;> norm_num
  have hvperp_norm : ‖vAppPerpW‖ = 9 := by
    rw [hvperp, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 3, ‖(toLp 2 ![-(27 / 5), 0, 36 / 5] : ℝ³).ofLp i‖ ^ 2 = 81 := by
      rw [Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hsq, show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl : lTether = 399 := by
    dsimp only [lTether]; rw [tetherLength_def]; change (1 / 2 : ℝ) * 798 = 399; norm_num
  have hdragW : fDragW =
      toLp 2 ![megawesEqTetherDragC * (27 / 5), 0, -(megawesEqTetherDragC * (36 / 5))] := by
    dsimp only [fDragW]
    rw [rigidTetherWholeDrag_def, hvperp_norm, hvperp, hl]
    ext i; fin_cases i <;> simp [megawesPlant, megawesTetherParams, megawesEqTetherDragC]
  have hgravW : fGravW = toLp 2 ![0, 0, -399] := by
    dsimp only [fGravW]
    rw [rigidTetherWholeGravity_def, hl]
    ext i; fin_cases i <;>
      simp [megawesPlant, megawesTetherParams, EuclideanSpace.basisFun_apply]; norm_num
  rw [DiffState.roll_def, DiffState.pitch_def, DiffState.yaw_def, haz, hdragW, hgravW]
  change so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0) _ = _
  rw [so3_inv_attitudeOB_pi_mul_windFrameOW]
  ext i; fin_cases i <;> simp; ring

/-- **Joint Non-Vacuity Theorem (Original MegAWES OCP, $\mathbf{\Phi} = 0$, Rigid Ablation)**:
the $42.5\,\mathrm{m}$ MegAWES plant under $15\,\mathrm{m/s}$ logarithmic wind shear and $N = 10$
massless rigid-tether segments admits a concrete steady equilibrium periodic trajectory solving
`\label{eq:ocp}` (`Papers.arxiv_2407_14258.IsOcpFeasible`) with strictly positive tension, strict
ground clearance,
and tether collision safety. -/
theorem megawesSteadyEq_isOcpFeasible :
    IsOcpFeasible megawesPlant .rigidAblation megawesPathBounds megawesCostWeights
      megawesEqState.posW megawesHorizonSec
      (fun _ ↦ megawesEqState) (fun _ ↦ megawesEqInput) (fun _ ↦ megawesEqAlg) := by
  have heff : plantEffectiveAeroAndTetherB megawesPlant .rigidAblation 0 megawesEqState
      ⟨megawesEqInput, 0⟩ megawesEqAlg =
      ((toLp 2 ![-megawesForceDrag, 0, -megawesForceLift], 0),
        megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5] +
          toLp 2 ![-(megawesEqTetherDragC * (27 / 5)), 0,
            megawesEqTetherDragC * (36 / 5) + 399]) := by
    rw [plantEffectiveAeroAndTetherB_def, megawesEqState_apparentVelB, megawesEqState_tetherRes]
    dsimp only
    change (((1 - (0 : ℝ)) • (aeroForceTorqueB megawesAeroSpec (49 / 40) (toLp 2 ![15, 0, 0])
          megawesEqInput).1 + (0 : ℝ) • 0 + ((0 : ℝ) * 0) • _,
        (1 - (0 : ℝ)) • (aeroForceTorqueB megawesAeroSpec (49 / 40) (toLp 2 ![15, 0, 0])
          megawesEqInput).2 + (0 : ℝ) • 0), _) = _
    rw [megawesEq_aero_eval]
    have hbase : aircraftTetherForceB megawesEqState.roll megawesEqState.pitch megawesEqState.yaw
        megawesPlant.wind.windDirAzimuth (megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5]) =
        megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5] := by
      rw [aircraftTetherForceB_def, DiffState.roll_def, DiffState.pitch_def, DiffState.yaw_def]
      change -(so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0) _) = _
      rw [so3_inv_attitudeOB_pi_mul_windFrameOW]
      ext i; fin_cases i <;> simp
    have hdrag := megawesEq_rigidDragAndGravB
    dsimp only at hdrag
    ext1
    · ext1 <;> simp
    · simp only [hbase, hdrag]
  have hdiff : awesDiffRhs megawesPlant .rigidAblation 0 megawesEqState ⟨megawesEqInput, 0⟩
      megawesEqAlg = 0 := by
    rw [awesDiffRhs_def, heff]
    dsimp only
    have hwinchNorm : ‖winchForceN megawesEqAlg‖ = megawesTensionEq := by
      change ‖winchForceN ![0, megawesThetaNEq, megawesTensionEq]‖ = megawesTensionEq
      rw [norm_winchForceN (le_of_lt megawesTensionEq_pos)]
      rfl
    have hftot : totalAircraftForceB (toLp 2 ![-megawesForceDrag, 0, -megawesForceLift])
        (megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5] +
          toLp 2 ![-(megawesEqTetherDragC * (27 / 5)), 0,
            megawesEqTetherDragC * (36 / 5) + 399])
        megawesPlant.aircraft.mass megawesPlant.tether.gravity
        megawesEqState.roll megawesEqState.pitch megawesEqState.yaw = 0 := by
      rw [totalAircraftForceB_def, gravityForceB_def, DiffState.roll_def, DiffState.pitch_def,
        DiffState.yaw_def]
      have hgrav : so3LinearIsometryEquiv (attitudeOB 0 0 Real.pi)⁻¹
          ((megawesMassVal * 10) • EuclideanSpace.basisFun (Fin 3) ℝ 2) =
          toLp 2 ![0, 0, megawesMassVal * 10] := by
        rw [so3LinearIsometryEquiv_apply]
        ext i; fin_cases i <;>
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            EuclideanSpace.basisFun_apply]
      change _ + _ + so3LinearIsometryEquiv (attitudeOB 0 0 Real.pi)⁻¹
        ((megawesMassVal * 10) • EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0
      rw [hgrav]
      ext i; fin_cases i
      · simp [megawesTensionEq]; ring
      · simp
      · simp [megawesMassVal]; ring
    have haz : megawesPlant.wind.windDirAzimuth = 0 := rfl
    rw [hwinchNorm, hftot, haz, megawesEqState_velW]
    ext1 <;> simp [megawesEqState, megawesPlant, megawesWinchParams, megawesEqInput]
  have halg : awesAlgResidual megawesPlant .rigidAblation megawesEqState megawesEqAlg = 0 := by
    rw [awesAlgResidual_def, megawesEqState_tetherRes]
  have hadm : IsPathAdmissible megawesPlant .rigidAblation megawesPathBounds
      megawesEqState megawesEqInput megawesEqAlg := by
    rw [isPathAdmissible_iff, megawesEqState_tetherRes]
    have hθpos : 0 < megawesEqState.thetaWinch := by change (0 : ℝ) < 798; norm_num
    have hvappx : 0 < (plantApparentVelB megawesPlant megawesEqState).ofLp 0 := by
      rw [megawesEqState_apparentVelB]; norm_num
    have hTpos : 0 < megawesEqAlg 2 := by change 0 < megawesTensionEq; exact megawesTensionEq_pos
    have hTmax : megawesEqAlg 2 ≤ megawesPathBounds.maxTension := by
      change megawesTensionEq ≤ 1000000
      linarith [megawesTensionEq_le_bound]
    have hground : 0 < (winchNodePosN (segmentNomLength megawesPlant.tether
        (tetherLength megawesPlant.winch.radius megawesEqState.thetaWinch))
        megawesEqAlg).ofLp 2 := by
      rw [winchNodePosN_apply, segmentNomLength_def, tetherLength_def]
      change 0 < (1 / 2 : ℝ) * 798 / ((10 : ℝ) + 1) * (winchUnitDir 0 megawesThetaNEq).ofLp 2
      rw [winchUnitDir_zero_thetaNEq]
      norm_num
    have hpitch : Real.cos megawesEqState.pitch ≠ 0 := by
      rw [DiffState.pitch_def]
      change Real.cos 0 ≠ 0
      simp
    have hcoll : IsTetherCollisionSafe megawesPathBounds.thetaTLow megawesPathBounds.thetaTHigh
        (aircraftTetherForceB megawesEqState.roll megawesEqState.pitch megawesEqState.yaw
          megawesPlant.wind.windDirAzimuth (megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5])) := by
      have hbase : aircraftTetherForceB megawesEqState.roll megawesEqState.pitch megawesEqState.yaw
          megawesPlant.wind.windDirAzimuth (megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5]) =
          megawesTensionEq • toLp 2 ![4 / 5, 0, 3 / 5] := by
        rw [aircraftTetherForceB_def, DiffState.roll_def, DiffState.pitch_def, DiffState.yaw_def]
        change -(so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0) _) = _
        rw [so3_inv_attitudeOB_pi_mul_windFrameOW]
        ext i; fin_cases i <;> simp
      rw [hbase, isTetherCollisionSafe_iff]
      refine ⟨?_, (tetherBodyElevationAngle_mem_Icc _).1, (tetherBodyElevationAngle_mem_Icc _).2⟩
      intro h0
      have h2 := congrArg (fun v : ℝ³ ↦ v.ofLp 2) h0
      simp at h2
      linarith [megawesTensionEq_pos]
    refine ⟨hθpos, hvappx, hTpos, hTmax, hground, hpitch, hcoll,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [DiffState.radialDist_def]; change 100 ≤ (400 : ℝ); norm_num
    · rw [DiffState.radialDist_def]; change (400 : ℝ) ≤ 1000; norm_num
    · rw [DiffState.elevation_def]; exact megawesEtaEq_bounds.1
    · rw [DiffState.elevation_def]; exact megawesEtaEq_bounds.2
    · simp [megawesEqState, megawesPathBounds]
    · change |(1 / 2 : ℝ) * megawesTensionEq| ≤ 1000000
      rw [abs_of_pos (mul_pos (by norm_num) megawesTensionEq_pos)]
      linarith [megawesTensionEq_le_bound]
    · simp [megawesEqInput, megawesPathBounds]
    · simp [megawesEqInput, megawesPathBounds]
    · simp [megawesEqInput, megawesPathBounds]
  rw [isOcpFeasible_iff]
  refine ⟨by norm_num [megawesHorizonSec], fun t _ ↦ ⟨?_, halg, hadm⟩, ?_, ?_, ?_⟩
  · rw [isDiffStateDerivAt_iff, hdiff]
    exact (hasDerivAt_const t megawesEqState.toEuclidean).congr_deriv (by
      ext i; fin_cases i <;> rfl)
  · simp
  · rw [coldStartResidual_eq_zero_iff]
    exact ⟨halg, rfl⟩
  · exact intervalIntegrable_const
      (c := ocpStageCost megawesPlant .rigidAblation megawesCostWeights
        megawesEqState megawesEqInput megawesEqAlg)

section StageOnePeriodicWitness

private noncomputable def stageOnePhi : HomotopyParams := ⟨1, 0, 1⟩
private noncomputable def stageOneUDir : ℝ³ := toLp 2 ![4 / 5, 0, 3 / 5]

private noncomputable def stageOneX (t : ℝ) : DiffState where
  thetaWinch := 798 + Real.sin t
  thetaWinchDot := Real.cos t
  velB := (-(1 / 2 : ℝ) * Real.cos t) • stageOneUDir
  omegaB := 0
  eulerAngles := toLp 2 ![0, 0, Real.pi]
  sphericalCoords := toLp 2 ![0, megawesEtaEq, 400 + (1 / 2) * Real.sin t]

private noncomputable def stageOneL (t : ℝ) : ℝ := 399 + (1 / 2) * Real.sin t
private noncomputable def stageOneT (t : ℝ) : ℝ := megawesEA / ((10 / 11 : ℝ) * stageOneL t)
private noncomputable def stageOneZ (t : ℝ) : AlgState := ![0, megawesThetaNEq, stageOneT t]

private noncomputable def stageOneFTether (t : ℝ) : ℝ³ :=
  (plantEffectiveAeroAndTetherB megawesPlant .rigidAblation stageOnePhi
    (stageOneX t) 0 (stageOneZ t)).2

private noncomputable def stageOneVelBDot (t : ℝ) : ℝ³ :=
  ((1 / 2 : ℝ) * Real.sin t) • stageOneUDir

private noncomputable def stageOneU (t : ℝ) : HomotopyCtrlInput where
  base :=
    { tauGen := (1 / 2) * stageOneT t - Real.cos t + 50 * Real.sin t
      deltaAileron := 0
      deltaElevator := 0
      deltaRudder := 0 }
  aux :=
    { fictForceB := megawesMassVal • stageOneVelBDot t - stageOneFTether t -
        gravityForceB megawesMassVal 10 0 0 Real.pi
      fictTorqueB := 0
      propForceB := 0 }

private lemma stageOneL_ge (t : ℝ) : 398 ≤ stageOneL t := by
  have hs := Real.neg_one_le_sin t; dsimp only [stageOneL]; linarith

private lemma stageOneL_pos (t : ℝ) : 0 < stageOneL t := by linarith [stageOneL_ge t]

private lemma stageOneT_pos (t : ℝ) : 0 < stageOneT t := by
  dsimp only [stageOneT]
  exact div_pos megawesEA_pos (mul_pos (by norm_num) (stageOneL_pos t))

private lemma stageOneT_le (t : ℝ) : stageOneT t ≤ 2 * megawesTensionEq := by
  dsimp only [stageOneT, megawesEA]
  have hlow : (399 : ℝ) / 2 ≤ stageOneL t := by linarith [stageOneL_ge t]
  rw [div_le_iff₀ (mul_pos (by norm_num) (stageOneL_pos t))]
  nlinarith [megawesTensionEq_pos]

private lemma stageOneX_velW (t : ℝ) :
    (stageOneX t).velW 0 = ((1 / 2 : ℝ) * Real.cos t) • stageOneUDir := by
  rw [DiffState.velW_def, DiffState.roll_def, DiffState.pitch_def, DiffState.yaw_def]
  change so3LinearIsometryEquiv ((windFrameOW 0)⁻¹ * attitudeOB 0 0 Real.pi)
    ((-(1 / 2 : ℝ) * Real.cos t) • stageOneUDir) = _
  rw [so3_inv_windFrameOW_mul_attitudeOB_pi]
  ext i; fin_cases i <;> simp [stageOneUDir]

private lemma stageOneX_posW (t : ℝ) :
    (stageOneX t).posW = (stageOneL t + 1) • stageOneUDir := by
  rw [DiffState.posW_def, DiffState.azimuth_def, DiffState.elevation_def,
    DiffState.radialDist_def, sphericalPosW_def]
  change (400 + (1 / 2) * Real.sin t) • sphericalDir 0 megawesEtaEq = _
  rw [sphericalDir_zero_etaEq]
  congr 1; dsimp only [stageOneL, stageOneUDir]; ring

private lemma stageOne_tetherRes (t : ℝ) :
    plantTetherEndForceAndResidual megawesPlant .rigidAblation (stageOneX t) (stageOneZ t) =
      (stageOneT t • stageOneUDir, 0) := by
  rw [plantTetherEndForceAndResidual_rigid]
  have haz : megawesPlant.wind.windDirAzimuth = 0 := rfl
  have hlen : tetherLength megawesPlant.winch.radius (stageOneX t).thetaWinch = stageOneL t := by
    rw [tetherLength_def]
    change (1 / 2 : ℝ) * (798 + Real.sin t) = 399 + (1 / 2) * Real.sin t
    ring
  have hcross : cross3 (stageOneX t).posW ((stageOneX t).velW 0) = 0 := by
    rw [stageOneX_posW t, stageOneX_velW t, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, smul_zero]
  rw [haz, hlen, rigidTetherShoot_of_cross3_eq_zero _ _ hcross]
  have hforce : winchForceN (stageOneZ t) = stageOneT t • stageOneUDir := by
    rw [winchForceN_def]
    change stageOneT t • winchUnitDir 0 megawesThetaNEq = _
    dsimp only [stageOneUDir]
    rw [winchUnitDir_zero_thetaNEq]
  have htip : masslessTetherNodeTipPos megawesPlant.tether (stageOneL t) (stageOneZ t) =
      (stageOneX t).posW := by
    change masslessTetherNodeTipPos megawesTetherParams (stageOneL t)
      ![0, megawesThetaNEq, stageOneT t] = _
    rw [megawesTipPos_eq_of_length (stageOneL_pos t) (stageOneT_pos t) rfl, stageOneX_posW t]
    rfl
  dsimp only
  rw [hforce, htip, sub_self]

private lemma stageOne_apparentVelB_x_pos (t : ℝ) :
    0 < (plantApparentVelB megawesPlant (stageOneX t)).ofLp 0 := by
  rw [plantApparentVelB_def, apparentVelB_def, apparentVelW_def, DiffState.roll_def,
    DiffState.pitch_def, DiffState.yaw_def]
  change 0 < (so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0)
    ((stageOneX t).velW 0 - logWindVelW megawesWindSpec ((stageOneX t).posW.ofLp 2))).ofLp 0
  rw [so3_inv_attitudeOB_pi_mul_windFrameOW]
  have hvw0 : ((stageOneX t).velW 0).ofLp 0 = (2 / 5 : ℝ) * Real.cos t := by
    rw [stageOneX_velW t]; simp [stageOneUDir]; ring
  have hz : (stageOneX t).posW.ofLp 2 = (400 + (1 / 2) * Real.sin t) * (3 / 5) := by
    rw [stageOneX_posW t]; simp [stageOneUDir, stageOneL]; ring
  have hz_ge : 2397 / 10 ≤ (stageOneX t).posW.ofLp 2 := by
    rw [hz]; linarith [Real.neg_one_le_sin t]
  have hwind_ge : 15 / 2 ≤ logWindSpeed megawesWindSpec ((stageOneX t).posW.ofLp 2) := by
    rw [logWindSpeed_def]
    have hden_val : megawesWindSpec.refHeight / megawesWindSpec.roughnessLength = 2400 := by
      dsimp [megawesWindSpec]; norm_num
    have hden_pos : 0 < Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) := by
      rw [hden_val]; exact Real.log_pos (by norm_num)
    have hnum_ge : (2397 : ℝ) ≤
        max ((stageOneX t).posW.ofLp 2) megawesWindSpec.roughnessLength /
          megawesWindSpec.roughnessLength := by
      have hmax : max ((stageOneX t).posW.ofLp 2) (1 / 10 : ℝ) = (stageOneX t).posW.ofLp 2 :=
        max_eq_left (by linarith)
      change (2397 : ℝ) ≤ max ((stageOneX t).posW.ofLp 2) (1 / 10 : ℝ) / (1 / 10 : ℝ)
      rw [hmax]; linarith
    have hlog : Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) ≤
        2 * Real.log (max ((stageOneX t).posW.ofLp 2) megawesWindSpec.roughnessLength /
          megawesWindSpec.roughnessLength) := by
      rw [hden_val]
      calc Real.log 2400
          ≤ Real.log ((2397 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 2397 := Real.log_pow _ 2
        _ ≤ 2 * Real.log (max ((stageOneX t).posW.ofLp 2) megawesWindSpec.roughnessLength /
              megawesWindSpec.roughnessLength) := by
            linarith [Real.log_le_log (by norm_num) hnum_ge]
    have hdiv : 1 / 2 ≤
        Real.log (max ((stageOneX t).posW.ofLp 2) megawesWindSpec.roughnessLength /
          megawesWindSpec.roughnessLength) /
        Real.log (megawesWindSpec.refHeight / megawesWindSpec.roughnessLength) :=
      (le_div_iff₀ hden_pos).mpr (by linarith)
    have href : megawesWindSpec.refSpeed = 15 := rfl
    rw [href]; linarith
  have hcos_le : (2 / 5 : ℝ) * Real.cos t ≤ 2 / 5 := by linarith [Real.cos_le_one t]
  simp only [Matrix.cons_val_zero, PiLp.sub_apply, hvw0, logWindVelW_apply, ↓reduceIte]
  linarith

private lemma stageOne_eff_snd (t : ℝ) :
    (plantEffectiveAeroAndTetherB megawesPlant .rigidAblation stageOnePhi (stageOneX t)
      (stageOneU t) (stageOneZ t)).2 = stageOneFTether t := by
  dsimp only [stageOneFTether]
  rw [plantEffectiveAeroAndTetherB_def, plantEffectiveAeroAndTetherB_def]

/-- **Joint Non-Vacuity Theorem (Time-Varying Periodic Pumping Trajectory, Stage 1 Homotopy
OCP)**: the $42.5\,\mathrm{m}$ MegAWES plant admits a non-constant $2\pi$-periodic trajectory
with oscillating winch angle $\theta_{\mathrm{winch}}(t) = 798 + \sin t$, oscillating radial
distance $r(t) = 400 + \frac{1}{2}\sin t$, oscillating body velocity, and strictly positive
varying tension solving the homotopy OCP at Stage 1
($\Phi_1 = 1, \Phi_2 = 0, \Phi_3 = 1$). -/
theorem megawesStageOnePeriodic_isHomotopyOcpFeasible :
    let Φ1 : HomotopyParams := ⟨1, 0, 1⟩
    let uDir : ℝ³ := toLp 2 ![4 / 5, 0, 3 / 5]
    let xFn : ℝ → DiffState := fun t ↦
      { thetaWinch := 798 + Real.sin t
        thetaWinchDot := Real.cos t
        velB := (-(1 / 2 : ℝ) * Real.cos t) • uDir
        omegaB := 0
        eulerAngles := toLp 2 ![0, 0, Real.pi]
        sphericalCoords := toLp 2 ![0, megawesEtaEq, 400 + (1 / 2) * Real.sin t] }
    ∃ uFn : ℝ → HomotopyCtrlInput, ∃ zFn : ℝ → AlgState,
      xFn 0 ≠ xFn (Real.pi / 2) ∧
      IsHomotopyOcpFeasible megawesPlant .rigidAblation megawesPathBounds megawesCostWeights
        megawesHomotopyWeights HomotopyParams.unitLower HomotopyParams.unitUpper
        xFn (xFn 0).posW (2 * Real.pi) xFn uFn zFn Φ1 := by
  intro Φ1 uDir xFn
  change ∃ uFn : ℝ → HomotopyCtrlInput, ∃ zFn : ℝ → AlgState,
    stageOneX 0 ≠ stageOneX (Real.pi / 2) ∧
    IsHomotopyOcpFeasible megawesPlant .rigidAblation megawesPathBounds megawesCostWeights
      megawesHomotopyWeights HomotopyParams.unitLower HomotopyParams.unitUpper
      stageOneX (stageOneX 0).posW (2 * Real.pi) stageOneX uFn zFn stageOnePhi
  have hne : stageOneX 0 ≠ stageOneX (Real.pi / 2) := by
    intro h
    have h0 := congrArg DiffState.thetaWinch h
    simp [stageOneX] at h0
  refine ⟨stageOneU, stageOneZ, hne, ?_⟩
  rw [isHomotopyOcpFeasible_iff]
  refine ⟨by positivity [Real.pi_pos], HomotopyParams.stageOne_inBox_unit, fun t _ ↦ ⟨?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · have hθ : Real.cos (stageOneX t).pitch ≠ 0 := by
      rw [DiffState.pitch_def]; change Real.cos 0 ≠ 0; simp
    have hr : (stageOneX t).radialDist ≠ 0 := by
      rw [DiffState.radialDist_def]; change 400 + (1 / 2) * Real.sin t ≠ 0
      linarith [Real.neg_one_le_sin t]
    have hη : Real.cos (stageOneX t).elevation ≠ 0 := by
      rw [DiffState.elevation_def]; change Real.cos megawesEtaEq ≠ 0
      rw [cos_megawesEtaEq]; norm_num
    have hθw : HasDerivAt (fun s ↦ (stageOneX s).thetaWinchDot) (-Real.sin t) t :=
      Real.hasDerivAt_cos t
    have hvB : HasDerivAt (fun s ↦ (stageOneX s).velB) (stageOneVelBDot t) t := by
      have hsc : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.cos s) ((1 / 2 : ℝ) * Real.sin t) t := by
        have hc := (Real.hasDerivAt_cos t).const_mul (-(1 / 2 : ℝ))
        refine hc.congr_deriv ?_; ring
      exact hsc.smul_const stageOneUDir
    have hωB : HasDerivAt (fun s ↦ (stageOneX s).omegaB) 0 t := hasDerivAt_const t 0
    have hqa : HasDerivAt (fun s ↦ (stageOneX s).eulerAngles) 0 t :=
      hasDerivAt_const t (toLp 2 ![0, 0, Real.pi])
    let q_s' : ℝ³ := toLp 2 ![0, 0, (1 / 2 : ℝ) * Real.cos t]
    have hqs : HasDerivAt (fun s ↦ (stageOneX s).sphericalCoords) q_s' t := by
      have hfun : (fun s ↦ (stageOneX s).sphericalCoords) = fun s ↦
          toLp 2 ![0, megawesEtaEq, 400] +
            ((1 / 2 : ℝ) * Real.sin s) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
        ext s i; fin_cases i <;>
          simp [stageOneX, EuclideanSpace.basisFun_apply]
      rw [hfun]
      have hd := ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).smul_const
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)
      have hconst := (hasDerivAt_const t (toLp 2 ![0, megawesEtaEq, 400])).fun_add hd
      refine hconst.congr_deriv ?_
      ext i; fin_cases i <;>
        simp [q_s', EuclideanSpace.basisFun_apply]
    rw [isDiffStateDerivAt_iff_awesEqs megawesPlant .rigidAblation stageOnePhi hθ hr hη
      hθw hvB hωB hqa hqs]
    dsimp only
    have heff_u : plantEffectiveAeroAndTetherB megawesPlant .rigidAblation stageOnePhi
        (stageOneX t) (stageOneU t) (stageOneZ t) =
        (((stageOneU t).aux.fictForceB, (stageOneU t).aux.fictTorqueB), stageOneFTether t) := by
      have h1 : (plantEffectiveAeroAndTetherB megawesPlant .rigidAblation stageOnePhi
          (stageOneX t) (stageOneU t) (stageOneZ t)).1 =
          ((stageOneU t).aux.fictForceB, (stageOneU t).aux.fictTorqueB) :=
        homotopyAeroForceTorque_stageOne megawesPlant .rigidAblation 1
          (stageOneX t) (stageOneU t) (stageOneZ t)
      exact Prod.ext h1 (stageOne_eff_snd t)
    rw [heff_u]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have htw : (fun s ↦ (stageOneX s).thetaWinch) = fun s ↦ 798 + Real.sin s := rfl
      rw [htw]
      exact ((hasDerivAt_const t (798 : ℝ)).fun_add (Real.hasDerivAt_sin t)).congr_deriv (by
        change 0 + Real.cos t = Real.cos t; ring)
    · rw [winchResidual_def]
      have hwn : ‖winchForceN (stageOneZ t)‖ = stageOneT t := by
        have hzt : stageOneZ t 2 = stageOneT t := rfl
        rw [norm_winchForceN (by rw [hzt]; exact le_of_lt (stageOneT_pos t)), hzt]
      rw [hwn]
      change 50 * (-Real.sin t) + 1 * Real.cos t -
        ((1 / 2 : ℝ) * stageOneT t - ((1 / 2) * stageOneT t - Real.cos t + 50 * Real.sin t)) = 0
      ring
    · rw [newtonEulerTransResidual_def, totalAircraftForceB_def, DiffState.roll_def,
        DiffState.pitch_def, DiffState.yaw_def]
      have hω0 : (stageOneX t).omegaB = 0 := rfl
      have hm : megawesPlant.aircraft.mass = megawesMassVal := rfl
      have hg : megawesPlant.tether.gravity = 10 := rfl
      rw [hω0, cross3_zero_left, smul_zero, add_zero, hm, hg]
      change megawesMassVal • stageOneVelBDot t -
          ((megawesMassVal • stageOneVelBDot t - stageOneFTether t -
              gravityForceB megawesMassVal 10 0 0 Real.pi) +
            stageOneFTether t + gravityForceB megawesMassVal 10 0 0 Real.pi) = 0
      abel
    · rw [newtonEulerRotResidual_def]
      have hω0 : (stageOneX t).omegaB = 0 := rfl
      have hτ0 : (stageOneU t).aux.fictTorqueB = 0 := rfl
      rw [hω0, hτ0]
      simp
    · have hω0 : (stageOneX t).omegaB = 0 := rfl
      rw [hω0]
      simp
    · rw [DiffState.azimuth_def, DiffState.elevation_def, DiffState.radialDist_def]
      change sphericalVelocityJacobianOrdered 0 megawesEtaEq (400 + (1 / 2) * Real.sin t) *ᵥ
        q_s'.ofLp = ((stageOneX t).velW 0).ofLp
      rw [stageOneX_velW t]
      ext i; fin_cases i <;>
        simp [q_s', stageOneUDir, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cos_megawesEtaEq,
          sin_megawesEtaEq] <;> ring
  · rw [awesAlgResidual_def, stageOne_tetherRes t]
  · rw [isPathAdmissible_iff, stageOne_tetherRes t]
    have hθpos : 0 < (stageOneX t).thetaWinch := by
      change (0 : ℝ) < 798 + Real.sin t; linarith [Real.neg_one_le_sin t]
    have hvappx : 0 < (plantApparentVelB megawesPlant (stageOneX t)).ofLp 0 :=
      stageOne_apparentVelB_x_pos t
    have hTpos : 0 < stageOneZ t 2 := stageOneT_pos t
    have hTmax : stageOneZ t 2 ≤ megawesPathBounds.maxTension := by
      change stageOneT t ≤ 1000000
      linarith [stageOneT_le t, megawesTensionEq_le_bound]
    have hground : 0 < (winchNodePosN (segmentNomLength megawesPlant.tether
        (tetherLength megawesPlant.winch.radius (stageOneX t).thetaWinch))
        (stageOneZ t)).ofLp 2 := by
      rw [winchNodePosN_apply, segmentNomLength_def, tetherLength_def]
      change 0 < (1 / 2 : ℝ) * (798 + Real.sin t) / ((10 : ℝ) + 1) *
        (winchUnitDir 0 megawesThetaNEq).ofLp 2
      rw [winchUnitDir_zero_thetaNEq]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hl := stageOneL_pos t
      dsimp only [stageOneL] at hl
      have hlin : 0 < (1 / 2 : ℝ) * (798 + Real.sin t) := by linarith
      positivity
    have hpitch : Real.cos (stageOneX t).pitch ≠ 0 := by
      rw [DiffState.pitch_def]; change Real.cos 0 ≠ 0; simp
    have hcoll : IsTetherCollisionSafe megawesPathBounds.thetaTLow megawesPathBounds.thetaTHigh
        (aircraftTetherForceB (stageOneX t).roll (stageOneX t).pitch (stageOneX t).yaw
          megawesPlant.wind.windDirAzimuth (stageOneT t • stageOneUDir)) := by
      have hbase : aircraftTetherForceB (stageOneX t).roll (stageOneX t).pitch (stageOneX t).yaw
          megawesPlant.wind.windDirAzimuth (stageOneT t • stageOneUDir) =
          stageOneT t • stageOneUDir := by
        rw [aircraftTetherForceB_def, DiffState.roll_def, DiffState.pitch_def, DiffState.yaw_def]
        change -(so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0) _) = _
        rw [so3_inv_attitudeOB_pi_mul_windFrameOW]
        ext i; fin_cases i <;> simp [stageOneUDir]
      rw [hbase, isTetherCollisionSafe_iff]
      refine ⟨?_, (tetherBodyElevationAngle_mem_Icc _).1, (tetherBodyElevationAngle_mem_Icc _).2⟩
      intro h0
      have h2 := congrArg (fun v : ℝ³ ↦ v.ofLp 2) h0
      simp [stageOneUDir] at h2
      linarith [stageOneT_pos t]
    refine ⟨hθpos, hvappx, hTpos, hTmax, hground, hpitch, hcoll,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [DiffState.radialDist_def]
      change 100 ≤ 400 + (1 / 2 : ℝ) * Real.sin t; linarith [Real.neg_one_le_sin t]
    · rw [DiffState.radialDist_def]
      change 400 + (1 / 2 : ℝ) * Real.sin t ≤ 1000; linarith [Real.sin_le_one t]
    · rw [DiffState.elevation_def]; exact megawesEtaEq_bounds.1
    · rw [DiffState.elevation_def]; exact megawesEtaEq_bounds.2
    · change |Real.cos t| ≤ 50
      exact le_trans (Real.abs_cos_le_one t) (by norm_num)
    · change |(1 / 2 : ℝ) * stageOneT t - Real.cos t + 50 * Real.sin t| ≤ 1000000
      have h1 : |(1 / 2 : ℝ) * stageOneT t| ≤ megawesTensionEq := by
        rw [abs_of_pos (mul_pos (by norm_num) (stageOneT_pos t))]
        linarith [stageOneT_le t]
      have h2 : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
      have h3 : |50 * Real.sin t| ≤ 50 := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [Real.abs_sin_le_one t]
      have htri := abs_add_le ((1 / 2 : ℝ) * stageOneT t - Real.cos t) (50 * Real.sin t)
      have htri2 := abs_sub_le ((1 / 2 : ℝ) * stageOneT t) 0 (Real.cos t)
      rw [sub_zero, zero_sub, abs_neg] at htri2
      linarith [megawesTensionEq_le_bound]
    · simp [stageOneU, megawesPathBounds]
    · simp [stageOneU, megawesPathBounds]
    · simp [stageOneU, megawesPathBounds]
  · rw [DiffState.sub_eq_zero]
    ext1 <;> simp [stageOneX, Real.sin_two_pi, Real.cos_two_pi]
  · rw [coldStartResidual_eq_zero_iff]
    exact ⟨by rw [awesAlgResidual_def, stageOne_tetherRes 0], rfl⟩
  · have hconst :
        (fun t ↦ homotopyStageCost megawesPlant .rigidAblation megawesCostWeights
            megawesHomotopyWeights.stateWeights stageOneX (stageOneX t) (stageOneU t)
            (stageOneZ t) stageOnePhi t +
          homotopyPenalty megawesHomotopyWeights.penalty stageOnePhi) = fun _ ↦ (2 : ℝ) := by
      ext t
      rw [homotopyStageCost_def, awesDiffRhs_def, homotopyPenalty_def]
      dsimp only
      have h1 : (plantEffectiveAeroAndTetherB megawesPlant .rigidAblation stageOnePhi
          (stageOneX t) (stageOneU t) (stageOneZ t)).1 =
          ((stageOneU t).aux.fictForceB, (stageOneU t).aux.fictTorqueB) :=
        homotopyAeroForceTorque_stageOne megawesPlant .rigidAblation 1
          (stageOneX t) (stageOneU t) (stageOneZ t)
      have hωDot : (toLp 2 (megawesPlant.aircraft.inertia⁻¹ *ᵥ
          ((plantEffectiveAeroAndTetherB megawesPlant .rigidAblation stageOnePhi (stageOneX t)
              (stageOneU t) (stageOneZ t)).1.2 -
            cross3 (stageOneX t).omegaB
              (toLp 2 (megawesPlant.aircraft.inertia *ᵥ
                (stageOneX t).omegaB.ofLp))).ofLp)) = 0 := by
        rw [h1]
        have hτ0 : (stageOneU t).aux.fictTorqueB = 0 := rfl
        have hω0 : (stageOneX t).omegaB = 0 := rfl
        rw [hτ0, hω0]
        simp
      have hβ : sideslipAngle (plantApparentVelB megawesPlant (stageOneX t)) = 0 := by
        rw [plantApparentVelB_def, apparentVelB_def, apparentVelW_def, sideslipAngle_def,
          DiffState.roll_def, DiffState.pitch_def, DiffState.yaw_def]
        change Real.arctan ((so3LinearIsometryEquiv ((attitudeOB 0 0 Real.pi)⁻¹ * windFrameOW 0)
          ((stageOneX t).velW 0 -
            logWindVelW megawesPlant.wind ((stageOneX t).posW.ofLp 2))).ofLp 1 / _) = 0
        rw [so3_inv_attitudeOB_pi_mul_windFrameOW]
        have hvw1 : ((stageOneX t).velW 0).ofLp 1 = 0 := by
          rw [stageOneX_velW t]
          simp [stageOneUDir]
        simp [hvw1]
      have hsub : stageOneX t - stageOneX t = 0 := DiffState.sub_eq_zero.mpr rfl
      have hsum : (∑ i : Fin 14, megawesHomotopyWeights.stateWeights i *
          ((0 : DiffState).toFin14 i) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        fin_cases i <;> simp [DiffState.toFin14_def]
      rw [hωDot, hβ, hsub, hsum, weightedXiSqNorm_def]
      simp [stageOnePhi, megawesCostWeights, megawesHomotopyWeights]
      norm_num
    rw [hconst]
    exact intervalIntegrable_const (c := (2 : ℝ))

end StageOnePeriodicWitness

end NonVacuityWitnesses

end

end Papers.arxiv_2407_14258
