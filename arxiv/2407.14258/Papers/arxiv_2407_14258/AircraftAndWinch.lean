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

public import Papers.arxiv_2407_14258.Kinematics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rigid-Body Aircraft Dynamics, Aerodynamics, and Winch Model (`arXiv:2407.14258`)

Formalization of the rigid-body aircraft Newton–Euler dynamics (Section 2.2), static polynomial
aerodynamic model (Section 2.3), and 1-DOF winch–generator dynamics (Section 2.4) from Omid
Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur, *Optimal Path Planning of Airborne
Wind Energy Systems with a Flexible Tether* (`arXiv:2407.14258`,
<https://arxiv.org/abs/2407.14258>), on `EuclideanSpace ℝ (Fin 3)`, `Matrix (Fin 3) (Fin 3) ℝ`,
and `Matrix.specialOrthogonalGroup (Fin 3) ℝ`:

1. **Physical parameter structures**: `Papers.arxiv_2407_14258.AircraftParams` (positive mass,
symmetric positive
   definite inertia tensor with invertibility
   `Papers.arxiv_2407_14258.AircraftParams.isUnit_inertia`),
   `Papers.arxiv_2407_14258.AeroPolyCoeffs` (quadratic aerodynamic coefficient polynomials with
   derivative
   `Papers.arxiv_2407_14258.hasDerivAt_aeroPolyEval`), `Papers.arxiv_2407_14258.WingAeroModel`
   (wing, elevator, and rudder polynomials),
   and `Papers.arxiv_2407_14258.WinchParams` (positive inertia and radius, nonnegative viscous
   damping).
2. **Rigid-body Newton–Euler dynamics**: gravitational force
`Papers.arxiv_2407_14258.gravityForceB`, total body-frame
   force `Papers.arxiv_2407_14258.totalAircraftForceB`, translational and rotational Newton–Euler
   residuals
   `Papers.arxiv_2407_14258.newtonEulerTransResidual` and
   `Papers.arxiv_2407_14258.newtonEulerRotResidual`, frame-equivalence theorem
   `Papers.arxiv_2407_14258.newtonEulerTrans_inertial_iff_body` (with Euler-attitude
   specialization
   `Papers.arxiv_2407_14258.newtonEulerTrans_attitudeOB_iff_body`), translational and rotational
   kinetic energy
   balances (`Papers.arxiv_2407_14258.hasDerivAt_transKineticEnergy`,
   `Papers.arxiv_2407_14258.hasDerivAt_rotKineticEnergy`), Euler
   free-top conservation laws (`Papers.arxiv_2407_14258.hasDerivAt_rotKineticEnergy_torqueFree`,
   `Papers.arxiv_2407_14258.hasDerivAt_angMomNormSq_torqueFree`), and explicit ODE forms
   (`Papers.arxiv_2407_14258.newtonEulerTrans_eq_zero_iff`,
   `Papers.arxiv_2407_14258.newtonEulerRot_eq_zero_iff`).
3. **Aerodynamic flow kinematics**: wind-frame apparent velocity
`Papers.arxiv_2407_14258.apparentVelW`, body-frame
   apparent velocity `Papers.arxiv_2407_14258.apparentVelB` with norm preservation
   `Papers.arxiv_2407_14258.norm_apparentVelB_eq_norm_apparentVelW`, angle of attack
   `Papers.arxiv_2407_14258.angleOfAttack`, sideslip
   angle `Papers.arxiv_2407_14258.sideslipAngle`, range bounds (`(-π/2, π/2)`), and exact time
   derivatives away from
   $v_{a,x}^{\mathcal{B}} = 0$.
4. **Winch and generator dynamics**: 1-DOF winch residual `Papers.arxiv_2407_14258.winchResidual`,
generator power
   `Papers.arxiv_2407_14258.generatorPower`, power–energy balance
   `Papers.arxiv_2407_14258.hasDerivAt_winchKineticEnergy`, and steady
   frictionless reel-out power identity
   `Papers.arxiv_2407_14258.generatorPower_steady_frictionless`.

## Main declarations

- `Papers.arxiv_2407_14258.AircraftParams`,
  `Papers.arxiv_2407_14258.AircraftParams.isUnit_inertia`,
  `Papers.arxiv_2407_14258.sampleAircraftParams`.
- `Papers.arxiv_2407_14258.AeroPolyCoeffs`, `Papers.arxiv_2407_14258.aeroPolyEval`,
  `Papers.arxiv_2407_14258.hasDerivAt_aeroPolyEval`,
  `Papers.arxiv_2407_14258.hasDerivAt_aeroPolyEval_comp`,
  `Papers.arxiv_2407_14258.WingAeroModel`, `Papers.arxiv_2407_14258.sampleAeroPolyCoeffs`,
  `Papers.arxiv_2407_14258.sampleWingAeroModel`.
- `Papers.arxiv_2407_14258.WinchParams`, `Papers.arxiv_2407_14258.sampleWinchParams`.
- `Papers.arxiv_2407_14258.gravityForceB`, `Papers.arxiv_2407_14258.norm_gravityForceB`,
  `Papers.arxiv_2407_14258.totalAircraftForceB`,
  `Papers.arxiv_2407_14258.newtonEulerTransResidual`,
  `Papers.arxiv_2407_14258.newtonEulerRotResidual`.
- `Papers.arxiv_2407_14258.hasDerivAt_so3LinearIsometryEquiv_apply`,
  `Papers.arxiv_2407_14258.newtonEulerTrans_inertial_iff_body`,
  `Papers.arxiv_2407_14258.newtonEulerTrans_attitudeOB_iff_body`,
  `Papers.arxiv_2407_14258.hasDerivAt_transKineticEnergy`,
  `Papers.arxiv_2407_14258.hasDerivAt_transKineticEnergy_aircraft`,
  `Papers.arxiv_2407_14258.hasDerivAt_rotKineticEnergy`,
  `Papers.arxiv_2407_14258.hasDerivAt_rotKineticEnergy_torqueFree`,
  `Papers.arxiv_2407_14258.hasDerivAt_angMomNormSq`,
  `Papers.arxiv_2407_14258.hasDerivAt_angMomNormSq_torqueFree`,
  `Papers.arxiv_2407_14258.newtonEulerTrans_eq_zero_iff`,
  `Papers.arxiv_2407_14258.newtonEulerRot_eq_zero_iff`,
  `Papers.arxiv_2407_14258.erratum_gravityForceB_transpose_pitch_sign`,
  `Papers.arxiv_2407_14258.not_newtonEulerTrans_of_inv_attitudeOB`.
- `Papers.arxiv_2407_14258.apparentVelW`, `Papers.arxiv_2407_14258.apparentVelB`,
  `Papers.arxiv_2407_14258.norm_apparentVelB_eq_norm_apparentVelW`,
  `Papers.arxiv_2407_14258.angleOfAttack`, `Papers.arxiv_2407_14258.sideslipAngle`,
  `Papers.arxiv_2407_14258.angleOfAttack_mem_Ioo`,
  `Papers.arxiv_2407_14258.sideslipAngle_mem_Ioo`, `Papers.arxiv_2407_14258.tan_angleOfAttack`,
  `Papers.arxiv_2407_14258.tan_sideslipAngle`,
  `Papers.arxiv_2407_14258.hasDerivAt_angleOfAttack`,
  `Papers.arxiv_2407_14258.hasDerivAt_sideslipAngle`.
- `Papers.arxiv_2407_14258.winchResidual`, `Papers.arxiv_2407_14258.generatorPower`,
  `Papers.arxiv_2407_14258.winchResidual_eq_zero_iff`,
  `Papers.arxiv_2407_14258.winchResidual_solve_accel`,
  `Papers.arxiv_2407_14258.hasDerivAt_winchKineticEnergy`,
  `Papers.arxiv_2407_14258.generatorPower_steady`,
  `Papers.arxiv_2407_14258.generatorPower_steady_frictionless`.

## Source correspondence

- `clean_main.tex` lines 115–126 (`\label{eq:f1}`, Eqs. (6)):
  `Papers.arxiv_2407_14258.AircraftParams`, `Papers.arxiv_2407_14258.newtonEulerTransResidual`,
  `Papers.arxiv_2407_14258.newtonEulerRotResidual`,
  `Papers.arxiv_2407_14258.newtonEulerTrans_inertial_iff_body`,
  `Papers.arxiv_2407_14258.newtonEulerTrans_eq_zero_iff`,
  `Papers.arxiv_2407_14258.newtonEulerRot_eq_zero_iff`.
- `clean_main.tex` lines 128–138 (`\label{eq:aircraft}`,
  Eqs. (7)): `Papers.arxiv_2407_14258.gravityForceB`,
  `Papers.arxiv_2407_14258.totalAircraftForceB`.
- `clean_main.tex` lines 140–151 (`\label{eq:V_a}`, Eqs. (8)):
  `Papers.arxiv_2407_14258.apparentVelW`, `Papers.arxiv_2407_14258.apparentVelB`,
  `Papers.arxiv_2407_14258.angleOfAttack`, `Papers.arxiv_2407_14258.sideslipAngle`,
  `Papers.arxiv_2407_14258.hasDerivAt_angleOfAttack`,
  `Papers.arxiv_2407_14258.hasDerivAt_sideslipAngle`.
- `clean_main.tex` lines 153–160 (`\label{eq:aero_coefs}`, Eq. (9)):
  `Papers.arxiv_2407_14258.AeroPolyCoeffs`, `Papers.arxiv_2407_14258.aeroPolyEval`,
  `Papers.arxiv_2407_14258.hasDerivAt_aeroPolyEval`,
  `Papers.arxiv_2407_14258.WingAeroModel`.
- `clean_main.tex` lines 162–169 (`\label{eq:f2}`, Eq. (10)) and line 346:
  `Papers.arxiv_2407_14258.WinchParams`, `Papers.arxiv_2407_14258.winchResidual`,
  `Papers.arxiv_2407_14258.generatorPower`,
  `Papers.arxiv_2407_14258.hasDerivAt_winchKineticEnergy`,
  `Papers.arxiv_2407_14258.generatorPower_steady_frictionless`.

## Formalization Notes

- **Section 2.1–2.2 (`clean_main.tex:71, 134, 264`) attitude orientation discrepancy**:
  Eq. (1)–(4) and `\label{eq:euler}` ($\dot{R} = R\widehat{\boldsymbol{\omega}^{\mathcal{B}}}$)
  define `Papers.arxiv_2407_14258.attitudeOB` as body-to-inertial ($\mathcal{B} \to \mathcal{O}$),
  matching
  `Papers.arxiv_2407_14258.windFrameOW` ($\mathcal{W} \to \mathcal{O}$) and
  `Papers.arxiv_2407_14258.tetherFrameWT`
  ($\mathcal{T} \to \mathcal{W}$), whereas `clean_main.tex:71, 134, 264` apply
  $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}$ as an $\mathcal{O} \to \mathcal{B}$ map without
  transposing (`Papers.arxiv_2407_14258.erratum_gravityForceB_transpose_pitch_sign`,
  `Papers.arxiv_2407_14258.not_newtonEulerTrans_of_inv_attitudeOB`). Using
  `(Papers.arxiv_2407_14258.attitudeOB φ θ ψ)⁻¹` for
  $\mathcal{O} \to \mathcal{B}$ in `Papers.arxiv_2407_14258.gravityForceB`,
  `Papers.arxiv_2407_14258.apparentVelB`, and
  `Papers.arxiv_2407_14258.aircraftTetherForceB` restores full 6-DOF Newton–Euler consistency.
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open InnerProductGeometry Matrix WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section HelperLemmas

private lemma hasDerivAt_euclidean_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma hasDerivAt_matrix_mulVec_euclid (J : Matrix (Fin 3) (Fin 3) ℝ)
    {ω : ℝ → ℝ³} {ω' : ℝ³} {t : ℝ} (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ toLp 2 (J *ᵥ (ω s).ofLp)) (toLp 2 (J *ᵥ ω'.ofLp)) t := by
  have hcoord := hasDerivAt_euclidean_iff.mp hω
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  have hsum : (fun s ↦ (toLp 2 (J *ᵥ (ω s).ofLp)).ofLp i) =
      fun s ↦ ∑ j : Fin 3, J i j * (ω s).ofLp j := by
    ext s
    simp [Matrix.mulVec, dotProduct]
  rw [hsum]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hcoord j).const_mul (J i j)
  refine hd.congr_deriv ?_
  simp [Matrix.mulVec, dotProduct]

private lemma inner_matrix_mulVec_comm {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsSymm)
    (u v : ℝ³) :
    ⟪u, toLp 2 (J *ᵥ v.ofLp)⟫ = ⟪v, toLp 2 (J *ᵥ u.ofLp)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, ofLp_toLp, ofLp_toLp, dotProduct_comm _ u.ofLp,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ.eq]

end HelperLemmas

section PhysicalParamsAndAeroPoly

/-- Physical parameters of a rigid-wing aircraft: positive mass and symmetric positive definite
inertia tensor in the body reference frame. -/
@[ext]
structure AircraftParams where
  /-- Aircraft mass $m$ ($\mathrm{kg}$). -/
  mass : ℝ
  /-- Aircraft $3 \times 3$ inertia tensor $\mathrm{J}$ expressed in the body frame. -/
  inertia : Matrix (Fin 3) (Fin 3) ℝ
  /-- Positivity of aircraft mass: $0 < m$. -/
  mass_pos : 0 < mass
  /-- Symmetry of the inertia tensor: $\mathrm{J}^\top = \mathrm{J}$. -/
  inertia_symm : inertia.IsSymm
  /-- Positive definiteness of the inertia tensor. -/
  inertia_posDef : inertia.PosDef

/-- The inertia tensor of any `Papers.arxiv_2407_14258.AircraftParams` is invertible (`IsUnit
p.inertia`). -/
theorem AircraftParams.isUnit_inertia (p : AircraftParams) : IsUnit p.inertia :=
  p.inertia_posDef.isUnit

/-- Concrete non-degenerate `Papers.arxiv_2407_14258.AircraftParams` instance with unit mass and
distinct positive
principal moments of inertia $(2, 3, 4)$. -/
noncomputable def sampleAircraftParams : AircraftParams where
  mass := 1
  inertia := Matrix.diagonal ![2, 3, 4]
  mass_pos := by norm_num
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

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sampleAircraftParams`. -/
theorem sampleAircraftParams_def :
    sampleAircraftParams =
      { mass := 1
        inertia := Matrix.diagonal ![2, 3, 4]
        mass_pos := sampleAircraftParams.mass_pos
        inertia_symm := sampleAircraftParams.inertia_symm
        inertia_posDef := sampleAircraftParams.inertia_posDef } :=
  rfl

/-- Mass field of `Papers.arxiv_2407_14258.sampleAircraftParams`. -/
@[simp]
theorem sampleAircraftParams_mass : sampleAircraftParams.mass = 1 :=
  rfl

/-- Inertia matrix field of `Papers.arxiv_2407_14258.sampleAircraftParams`. -/
@[simp]
theorem sampleAircraftParams_inertia : sampleAircraftParams.inertia = Matrix.diagonal ![2, 3, 4] :=
  rfl

/-- Quadratic polynomial coefficients $(\mathcal{C}_{i,2}, \mathcal{C}_{i,1}, \mathcal{C}_{i,0})$
for static aerodynamic force and moment surrogates. -/
@[ext]
structure AeroPolyCoeffs where
  /-- Quadratic coefficient $\mathcal{C}_{i,2}$. -/
  c2 : ℝ
  /-- Linear coefficient $\mathcal{C}_{i,1}$. -/
  c1 : ℝ
  /-- Constant coefficient $\mathcal{C}_{i,0}$. -/
  c0 : ℝ

/-- Evaluation of a quadratic aerodynamic coefficient polynomial at angle $\alpha$:
$\mathcal{C}_i(\alpha) = \mathcal{C}_{i,2} \alpha^2 + \mathcal{C}_{i,1} \alpha +
\mathcal{C}_{i,0}$. -/
def aeroPolyEval (coeffs : AeroPolyCoeffs) (α : ℝ) : ℝ :=
  coeffs.c2 * α ^ 2 + coeffs.c1 * α + coeffs.c0

/-- Definitional unfolding of `Papers.arxiv_2407_14258.aeroPolyEval`. -/
theorem aeroPolyEval_def (coeffs : AeroPolyCoeffs) (α : ℝ) :
    aeroPolyEval coeffs α = coeffs.c2 * α ^ 2 + coeffs.c1 * α + coeffs.c0 :=
  rfl

/-- Evaluating `Papers.arxiv_2407_14258.aeroPolyEval` at zero yields the constant coefficient
$\mathcal{C}_{i,0}$. -/
@[simp]
theorem aeroPolyEval_zero (coeffs : AeroPolyCoeffs) : aeroPolyEval coeffs 0 = coeffs.c0 := by
  rw [aeroPolyEval_def]
  ring

/-- Derivative of the quadratic aerodynamic polynomial `Papers.arxiv_2407_14258.aeroPolyEval
coeffs` at angle
$\alpha$:
$\frac{d}{d\alpha} \mathcal{C}_i(\alpha) = 2 \mathcal{C}_{i,2} \alpha + \mathcal{C}_{i,1}$. -/
theorem hasDerivAt_aeroPolyEval (coeffs : AeroPolyCoeffs) (α : ℝ) :
    HasDerivAt (aeroPolyEval coeffs) (2 * coeffs.c2 * α + coeffs.c1) α := by
  have hfun : aeroPolyEval coeffs =
      fun x : ℝ ↦ coeffs.c2 * (x * x) + coeffs.c1 * x + coeffs.c0 := by
    ext x
    rw [aeroPolyEval_def, sq]
  rw [hfun]
  have hid := hasDerivAt_id α
  have hsq : HasDerivAt (fun x : ℝ ↦ x * x) (2 * α) α :=
    (hid.mul hid).congr_deriv (by simp only [id_eq, one_mul, mul_one]; ring)
  have ht1 := hsq.const_mul coeffs.c2
  have ht2 := hid.const_mul coeffs.c1
  have hd := (ht1.add ht2).add (hasDerivAt_const α coeffs.c0)
  refine hd.congr_deriv ?_
  simp only [mul_one, add_zero]
  ring

/-- Time derivative of a quadratic aerodynamic coefficient polynomial along a differentiable angle
trajectory $\alpha(s)$. -/
theorem hasDerivAt_aeroPolyEval_comp (coeffs : AeroPolyCoeffs) {α : ℝ → ℝ} {α' t : ℝ}
    (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ aeroPolyEval coeffs (α s))
      ((2 * coeffs.c2 * α t + coeffs.c1) * α') t :=
  (hasDerivAt_aeroPolyEval coeffs (α t)).comp t hα

/-- Static aerodynamic polynomial model for the aircraft wing (lift, drag, pitching moment),
elevator (lift, drag), and rudder (lift, drag). -/
@[ext]
structure WingAeroModel where
  /-- Wing lift coefficient polynomial $\mathcal{C}_{L,\mathrm{wing}}(\alpha)$. -/
  wingLift : AeroPolyCoeffs
  /-- Wing drag coefficient polynomial $\mathcal{C}_{D,\mathrm{wing}}(\alpha)$. -/
  wingDrag : AeroPolyCoeffs
  /-- Wing pitching moment coefficient polynomial $\mathcal{C}_{M,\mathrm{wing}}(\alpha)$. -/
  wingPitchMoment : AeroPolyCoeffs
  /-- Elevator lift coefficient polynomial $\mathcal{C}_{L,\mathrm{elev}}(\alpha)$. -/
  elevLift : AeroPolyCoeffs
  /-- Elevator drag coefficient polynomial $\mathcal{C}_{D,\mathrm{elev}}(\alpha)$. -/
  elevDrag : AeroPolyCoeffs
  /-- Rudder lift coefficient polynomial $\mathcal{C}_{L,\mathrm{rud}}(\beta)$. -/
  rudderLift : AeroPolyCoeffs
  /-- Rudder drag coefficient polynomial $\mathcal{C}_{D,\mathrm{rud}}(\beta)$. -/
  rudderDrag : AeroPolyCoeffs

/-- Concrete non-degenerate `Papers.arxiv_2407_14258.AeroPolyCoeffs` witness with nonzero
quadratic, linear, and
constant terms. -/
def sampleAeroPolyCoeffs : AeroPolyCoeffs where
  c2 := 1
  c1 := 2
  c0 := 1

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sampleAeroPolyCoeffs`. -/
theorem sampleAeroPolyCoeffs_def :
    sampleAeroPolyCoeffs = { c2 := 1, c1 := 2, c0 := 1 } :=
  rfl

/-- Quadratic coefficient of `Papers.arxiv_2407_14258.sampleAeroPolyCoeffs`. -/
@[simp]
theorem sampleAeroPolyCoeffs_c2 : sampleAeroPolyCoeffs.c2 = 1 :=
  rfl

/-- Linear coefficient of `Papers.arxiv_2407_14258.sampleAeroPolyCoeffs`. -/
@[simp]
theorem sampleAeroPolyCoeffs_c1 : sampleAeroPolyCoeffs.c1 = 2 :=
  rfl

/-- Constant coefficient of `Papers.arxiv_2407_14258.sampleAeroPolyCoeffs`. -/
@[simp]
theorem sampleAeroPolyCoeffs_c0 : sampleAeroPolyCoeffs.c0 = 1 :=
  rfl

/-- Concrete `Papers.arxiv_2407_14258.WingAeroModel` instance witnessing non-vacuity of the
aerodynamic surface
polynomial collection. -/
def sampleWingAeroModel : WingAeroModel where
  wingLift := { c2 := 0, c1 := 5, c0 := 1 }
  wingDrag := { c2 := 1, c1 := 0, c0 := 1 }
  wingPitchMoment := { c2 := 0, c1 := -1, c0 := 0 }
  elevLift := { c2 := 0, c1 := 2, c0 := 0 }
  elevDrag := { c2 := 1, c1 := 0, c0 := 0 }
  rudderLift := { c2 := 0, c1 := 2, c0 := 0 }
  rudderDrag := { c2 := 1, c1 := 0, c0 := 0 }

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
theorem sampleWingAeroModel_def :
    sampleWingAeroModel =
      { wingLift := { c2 := 0, c1 := 5, c0 := 1 }
        wingDrag := { c2 := 1, c1 := 0, c0 := 1 }
        wingPitchMoment := { c2 := 0, c1 := -1, c0 := 0 }
        elevLift := { c2 := 0, c1 := 2, c0 := 0 }
        elevDrag := { c2 := 1, c1 := 0, c0 := 0 }
        rudderLift := { c2 := 0, c1 := 2, c0 := 0 }
        rudderDrag := { c2 := 1, c1 := 0, c0 := 0 } } :=
  rfl

/-- Wing lift polynomial of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
@[simp]
theorem sampleWingAeroModel_wingLift :
    sampleWingAeroModel.wingLift = { c2 := 0, c1 := 5, c0 := 1 } :=
  rfl

/-- Wing drag polynomial of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
@[simp]
theorem sampleWingAeroModel_wingDrag :
    sampleWingAeroModel.wingDrag = { c2 := 1, c1 := 0, c0 := 1 } :=
  rfl

/-- Wing pitching moment polynomial of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
@[simp]
theorem sampleWingAeroModel_wingPitchMoment :
    sampleWingAeroModel.wingPitchMoment = { c2 := 0, c1 := -1, c0 := 0 } :=
  rfl

/-- Elevator lift polynomial of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
@[simp]
theorem sampleWingAeroModel_elevLift :
    sampleWingAeroModel.elevLift = { c2 := 0, c1 := 2, c0 := 0 } :=
  rfl

/-- Elevator drag polynomial of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
@[simp]
theorem sampleWingAeroModel_elevDrag :
    sampleWingAeroModel.elevDrag = { c2 := 1, c1 := 0, c0 := 0 } :=
  rfl

/-- Rudder lift polynomial of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
@[simp]
theorem sampleWingAeroModel_rudderLift :
    sampleWingAeroModel.rudderLift = { c2 := 0, c1 := 2, c0 := 0 } :=
  rfl

/-- Rudder drag polynomial of `Papers.arxiv_2407_14258.sampleWingAeroModel`. -/
@[simp]
theorem sampleWingAeroModel_rudderDrag :
    sampleWingAeroModel.rudderDrag = { c2 := 1, c1 := 0, c0 := 0 } :=
  rfl

/-- Physical parameters of the 1-DOF ground-station winch drum: rotational inertia
$J_{\mathrm{winch}} > 0$, drum radius $r_{\mathrm{winch}} > 0$, and viscous friction damping
$b_{\mathrm{winch}} \ge 0$. -/
@[ext]
structure WinchParams where
  /-- Winch drum moment of inertia $J_{\mathrm{winch}}$ ($\mathrm{kg}\,\mathrm{m}^2$). -/
  inertia : ℝ
  /-- Winch drum radius $r_{\mathrm{winch}}$ ($\mathrm{m}$). -/
  radius : ℝ
  /-- Viscous friction coefficient $b_{\mathrm{winch}}$ ($\mathrm{N}\,\mathrm{m}\,\mathrm{s}$). -/
  damping : ℝ
  /-- Positivity of winch rotational inertia: $0 < J_{\mathrm{winch}}$. -/
  inertia_pos : 0 < inertia
  /-- Positivity of winch drum radius: $0 < r_{\mathrm{winch}}$. -/
  radius_pos : 0 < radius
  /-- Nonnegativity of viscous damping coefficient: $0 \le b_{\mathrm{winch}}$. -/
  damping_nonneg : 0 ≤ damping

/-- Concrete non-degenerate `Papers.arxiv_2407_14258.WinchParams` instance with strictly positive
inertia, radius,
and damping. -/
def sampleWinchParams : WinchParams where
  inertia := 2
  radius := 1
  damping := 1
  inertia_pos := by norm_num
  radius_pos := by norm_num
  damping_nonneg := by norm_num

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sampleWinchParams`. -/
theorem sampleWinchParams_def :
    sampleWinchParams =
      { inertia := 2
        radius := 1
        damping := 1
        inertia_pos := by norm_num
        radius_pos := by norm_num
        damping_nonneg := by norm_num } :=
  rfl

/-- Rotational inertia field of `Papers.arxiv_2407_14258.sampleWinchParams`. -/
@[simp]
theorem sampleWinchParams_inertia : sampleWinchParams.inertia = 2 :=
  rfl

/-- Drum radius field of `Papers.arxiv_2407_14258.sampleWinchParams`. -/
@[simp]
theorem sampleWinchParams_radius : sampleWinchParams.radius = 1 :=
  rfl

/-- Viscous damping field of `Papers.arxiv_2407_14258.sampleWinchParams`. -/
@[simp]
theorem sampleWinchParams_damping : sampleWinchParams.damping = 1 :=
  rfl

end PhysicalParamsAndAeroPoly

section RigidBodyAircraftDynamics

/-- Body-frame gravitational force vector
$(\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1} (m g \mathbf{E}_3^{\mathcal{O}})$ acting on
the aircraft (`\label{eq:forces}`, using the inverse of the $\mathcal{B} \to \mathcal{O}$ attitude
matrix `Papers.arxiv_2407_14258.attitudeOB`). -/
noncomputable def gravityForceB (m g φ θ ψ : ℝ) : ℝ³ :=
  so3LinearIsometryEquiv (attitudeOB φ θ ψ)⁻¹ ((m * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.gravityForceB`. -/
theorem gravityForceB_def (m g φ θ ψ : ℝ) :
    gravityForceB m g φ θ ψ =
      so3LinearIsometryEquiv (attitudeOB φ θ ψ)⁻¹
        ((m * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2) :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.gravityForceB`. -/
@[simp]
theorem gravityForceB_apply (m g φ θ ψ : ℝ) (i : Fin 3) :
    (gravityForceB m g φ θ ψ).ofLp i =
      (so3LinearIsometryEquiv (attitudeOB φ θ ψ)⁻¹
        ((m * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2)).ofLp i :=
  rfl

/-- Zero mass yields zero gravitational force. -/
@[simp]
theorem gravityForceB_zero_mass (g φ θ ψ : ℝ) : gravityForceB 0 g φ θ ψ = 0 := by
  rw [gravityForceB_def, zero_mul, zero_smul, map_zero]

/-- Zero gravitational acceleration yields zero gravitational force. -/
@[simp]
theorem gravityForceB_zero_gravity (m φ θ ψ : ℝ) : gravityForceB m 0 φ θ ψ = 0 := by
  rw [gravityForceB_def, mul_zero, zero_smul, map_zero]

/-- At zero Euler angles, `Papers.arxiv_2407_14258.gravityForceB` aligns with the third standard
basis vector. -/
theorem gravityForceB_zero_angles (m g : ℝ) :
    gravityForceB m g 0 0 0 = (m * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  rw [gravityForceB_def, attitudeOB_def, rotX_zero, rotY_zero, rotZ_zero, mul_one, mul_one,
    inv_one, so3LinearIsometryEquiv_one, LinearIsometryEquiv.coe_one, id_eq]

/-- Euclidean norm of `Papers.arxiv_2407_14258.gravityForceB` equals `|m * g|`, invariant under
attitude angles. -/
@[simp]
theorem norm_gravityForceB (m g φ θ ψ : ℝ) : ‖gravityForceB m g φ θ ψ‖ = |m * g| := by
  have hnorm : ‖EuclideanSpace.basisFun (Fin 3) ℝ 2‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2
  rw [gravityForceB_def, LinearIsometryEquiv.norm_map, norm_smul, hnorm, mul_one,
    Real.norm_eq_abs]

/-- Total body-frame force acting on the aircraft: sum of aerodynamic, tether, and gravitational
forces. -/
noncomputable def totalAircraftForceB (fAeroB fTetherB : ℝ³) (m g φ θ ψ : ℝ) : ℝ³ :=
  fAeroB + fTetherB + gravityForceB m g φ θ ψ

/-- Definitional unfolding of `Papers.arxiv_2407_14258.totalAircraftForceB`. -/
theorem totalAircraftForceB_def (fAeroB fTetherB : ℝ³) (m g φ θ ψ : ℝ) :
    totalAircraftForceB fAeroB fTetherB m g φ θ ψ =
      fAeroB + fTetherB + gravityForceB m g φ θ ψ :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.totalAircraftForceB`. -/
@[simp]
theorem totalAircraftForceB_apply (fAeroB fTetherB : ℝ³) (m g φ θ ψ : ℝ) (i : Fin 3) :
    (totalAircraftForceB fAeroB fTetherB m g φ θ ψ).ofLp i =
      fAeroB.ofLp i + fTetherB.ofLp i + (gravityForceB m g φ θ ψ).ofLp i :=
  rfl

/-- With zero aerodynamic and tether forces, `Papers.arxiv_2407_14258.totalAircraftForceB` reduces
to gravity. -/
@[simp]
theorem totalAircraftForceB_zero_aero_tether (m g φ θ ψ : ℝ) :
    totalAircraftForceB 0 0 m g φ θ ψ = gravityForceB m g φ θ ψ := by
  rw [totalAircraftForceB_def, zero_add, zero_add]

/-- Body-frame translational Newton–Euler equation residual
$m \dot{\mathbf{v}}^{\mathcal{B}} + m (\boldsymbol{\omega}^{\mathcal{B}} \times
\mathbf{v}^{\mathcal{B}}) - \mathbf{f}^{\mathcal{B}}$. -/
noncomputable def newtonEulerTransResidual (m : ℝ) (vB vB' ωB fB : ℝ³) : ℝ³ :=
  m • vB' + m • cross3 ωB vB - fB

/-- Definitional unfolding of `Papers.arxiv_2407_14258.newtonEulerTransResidual`. -/
theorem newtonEulerTransResidual_def (m : ℝ) (vB vB' ωB fB : ℝ³) :
    newtonEulerTransResidual m vB vB' ωB fB = m • vB' + m • cross3 ωB vB - fB :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.newtonEulerTransResidual`. -/
@[simp]
theorem newtonEulerTransResidual_apply (m : ℝ) (vB vB' ωB fB : ℝ³) (i : Fin 3) :
    (newtonEulerTransResidual m vB vB' ωB fB).ofLp i =
      m * vB'.ofLp i + m * (cross3 ωB vB).ofLp i - fB.ofLp i :=
  rfl

/-- Body-frame rotational Newton–Euler equation residual
$\mathrm{J} \dot{\boldsymbol{\omega}}^{\mathcal{B}} + \boldsymbol{\omega}^{\mathcal{B}} \times
(\mathrm{J} \boldsymbol{\omega}^{\mathcal{B}}) - \boldsymbol{\tau}^{\mathcal{B}}$. -/
noncomputable def newtonEulerRotResidual (J : Matrix (Fin 3) (Fin 3) ℝ) (ωB ωB' τB : ℝ³) : ℝ³ :=
  toLp 2 (J *ᵥ ωB'.ofLp) + cross3 ωB (toLp 2 (J *ᵥ ωB.ofLp)) - τB

/-- Definitional unfolding of `Papers.arxiv_2407_14258.newtonEulerRotResidual`. -/
theorem newtonEulerRotResidual_def (J : Matrix (Fin 3) (Fin 3) ℝ) (ωB ωB' τB : ℝ³) :
    newtonEulerRotResidual J ωB ωB' τB =
      toLp 2 (J *ᵥ ωB'.ofLp) + cross3 ωB (toLp 2 (J *ᵥ ωB.ofLp)) - τB :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.newtonEulerRotResidual`. -/
@[simp]
theorem newtonEulerRotResidual_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (ωB ωB' τB : ℝ³)
    (i : Fin 3) :
    (newtonEulerRotResidual J ωB ωB' τB).ofLp i =
      (J *ᵥ ωB'.ofLp) i + (cross3 ωB (toLp 2 (J *ᵥ ωB.ofLp))).ofLp i - τB.ofLp i :=
  rfl

/-- Time derivative of a moving-frame vector `s ↦ so3LinearIsometryEquiv (R s) (vB s)` when
$\dot{R}(t) = R(t) \widehat{\omega_B(t)}$ and $\dot{v}_B(t) = v_B'$:
$\frac{d}{dt}(R v_B)(t) = R(t)(v_B' + \omega_B(t) \times v_B(t))$. -/
theorem hasDerivAt_so3LinearIsometryEquiv_apply
    {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {ωB vB : ℝ → ℝ³} {vB' : ℝ³} {t : ℝ}
    (hR : ∀ i j : Fin 3, HasDerivAt (fun s ↦ (R s : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (((R t : Matrix (Fin 3) (Fin 3) ℝ) * so3Hat (ωB t)) i j) t)
    (hvB : HasDerivAt vB vB' t) :
    HasDerivAt (fun s ↦ so3LinearIsometryEquiv (R s) (vB s))
      (so3LinearIsometryEquiv (R t) (vB' + cross3 (ωB t) (vB t))) t := by
  have hvB_coord := hasDerivAt_euclidean_iff.mp hvB
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  have hfun : (fun s ↦ (so3LinearIsometryEquiv (R s) (vB s)).ofLp i) =
      fun s ↦ ∑ j : Fin 3, (R s : Matrix (Fin 3) (Fin 3) ℝ) i j * (vB s).ofLp j := by
    ext s
    simp [so3LinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hR i j).mul (hvB_coord j)
  refine hd.congr_deriv ?_
  have hmul :
      ∑ j : Fin 3, (((R t : Matrix (Fin 3) (Fin 3) ℝ) * so3Hat (ωB t)) i j * (vB t).ofLp j +
        (R t : Matrix (Fin 3) (Fin 3) ℝ) i j * vB'.ofLp j) =
      (((R t : Matrix (Fin 3) (Fin 3) ℝ) * so3Hat (ωB t)) *ᵥ (vB t).ofLp +
        (R t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ vB'.ofLp) i := by
    simp [Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
  rw [hmul, ← Matrix.mulVec_mulVec, so3Hat_mulVec_eq_cross3]
  simp [so3LinearIsometryEquiv_apply, Matrix.mulVec_add, add_comm]

/-- **Frame-Equivalence Theorem for Translational Newton–Euler Dynamics**:
if $R(s) \in \mathrm{SO}(3)$ has entrywise derivative $R(t) \widehat{\omega_B(t)}$ at $t$,
$v_B$ has derivative $v_B'$ at $t$, and $v_O(s) = R(s) v_B(s)$, then
$v_O$ has derivative $v_O' = R(t)(v_B' + \omega_B(t) \times v_B(t))$ at $t$, and the inertial
Newton law $m v_O' = R(t) f_B$ holds if and only if the body-frame residual
`Papers.arxiv_2407_14258.newtonEulerTransResidual` vanishes. -/
theorem newtonEulerTrans_inertial_iff_body
    {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {ωB vB vO : ℝ → ℝ³} {vB' : ℝ³}
    {t m : ℝ} {fB : ℝ³}
    (hR : ∀ i j : Fin 3, HasDerivAt (fun s ↦ (R s : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (((R t : Matrix (Fin 3) (Fin 3) ℝ) * so3Hat (ωB t)) i j) t)
    (hvB : HasDerivAt vB vB' t)
    (hvO : ∀ s, vO s = so3LinearIsometryEquiv (R s) (vB s)) :
    let vO' := so3LinearIsometryEquiv (R t) (vB' + cross3 (ωB t) (vB t))
    HasDerivAt vO vO' t ∧
      (m • vO' = so3LinearIsometryEquiv (R t) fB ↔
        newtonEulerTransResidual m (vB t) vB' (ωB t) fB = 0) := by
  intro vO'
  have hfun : vO = fun s ↦ so3LinearIsometryEquiv (R s) (vB s) := funext hvO
  refine ⟨hfun ▸ hasDerivAt_so3LinearIsometryEquiv_apply hR hvB, ?_⟩
  rw [← map_smul, (so3LinearIsometryEquiv (R t)).injective.eq_iff, smul_add,
    newtonEulerTransResidual_def, sub_eq_zero]

/-- Specialization of `Papers.arxiv_2407_14258.newtonEulerTrans_inertial_iff_body` to the
Euler-angle attitude
trajectory `Papers.arxiv_2407_14258.attitudeOB (φ s) (θ s) (ψ s)` with body angular velocity
$\omega_B(t) = J(\theta(t), \psi(t)) (\phi', \theta', \psi')^\top$. -/
theorem newtonEulerTrans_attitudeOB_iff_body
    {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t m : ℝ} {vB vO : ℝ → ℝ³} {vB' fB : ℝ³}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (hvB : HasDerivAt vB vB' t)
    (hvO : ∀ s, vO s = so3LinearIsometryEquiv (attitudeOB (φ s) (θ s) (ψ s)) (vB s)) :
    let ωB := toLp 2 (eulerBodyJacobian (θ t) (ψ t) *ᵥ ![φ', θ', ψ'])
    let vO' := so3LinearIsometryEquiv (attitudeOB (φ t) (θ t) (ψ t)) (vB' + cross3 ωB (vB t))
    HasDerivAt vO vO' t ∧
      (m • vO' = so3LinearIsometryEquiv (attitudeOB (φ t) (θ t) (ψ t)) fB ↔
        newtonEulerTransResidual m (vB t) vB' ωB fB = 0) :=
  @newtonEulerTrans_inertial_iff_body
    (fun s ↦ attitudeOB (φ s) (θ s) (ψ s))
    (fun _ ↦ toLp 2 (eulerBodyJacobian (θ t) (ψ t) *ᵥ ![φ', θ', ψ']))
    vB vO vB' t m fB
    (hasDerivAt_attitudeOB_eq_mul_so3Hat hφ hθ hψ) hvB hvO

/-- **Translational Kinetic Energy Balance**: along a solution to the body-frame translational
Newton–Euler equation (`Papers.arxiv_2407_14258.newtonEulerTransResidual m (vB t) vB' (ωB t) fB =
0`) with
`HasDerivAt vB vB' t`, the time derivative of the translational kinetic energy
$\frac{1}{2} m \|v_B(s)\|^2$ equals the mechanical power $\langle v_B(t), f_B \rangle$. -/
theorem hasDerivAt_transKineticEnergy {m t : ℝ} {vB ωB : ℝ → ℝ³} {vB' fB : ℝ³}
    (hvB : HasDerivAt vB vB' t)
    (hres : newtonEulerTransResidual m (vB t) vB' (ωB t) fB = 0) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * m * ‖vB s‖ ^ 2) ⟪vB t, fB⟫ t := by
  have hfB : fB = m • vB' + m • cross3 (ωB t) (vB t) :=
    (sub_eq_zero.mp hres).symm
  have hpow : ⟪vB t, fB⟫ = m * ⟪vB t, vB'⟫ := by
    rw [hfB, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_cross3_self, mul_zero, add_zero]
  have hd := (hvB.norm_sq).const_mul ((1 / 2 : ℝ) * m)
  refine hd.congr_deriv ?_
  rw [hpow]
  ring

/-- Translational kinetic energy balance under the decomposed aircraft force
`Papers.arxiv_2407_14258.totalAircraftForceB`: kinetic energy rate equals the sum of aerodynamic,
tether, and
gravitational mechanical powers. -/
theorem hasDerivAt_transKineticEnergy_aircraft {m g φ θ ψ t : ℝ} {vB ωB : ℝ → ℝ³}
    {vB' fAeroB fTetherB : ℝ³} (hvB : HasDerivAt vB vB' t)
    (hres : newtonEulerTransResidual m (vB t) vB' (ωB t)
      (totalAircraftForceB fAeroB fTetherB m g φ θ ψ) = 0) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * m * ‖vB s‖ ^ 2)
      (⟪vB t, fAeroB⟫ + ⟪vB t, fTetherB⟫ + ⟪vB t, gravityForceB m g φ θ ψ⟫) t := by
  have hd := hasDerivAt_transKineticEnergy hvB hres
  refine hd.congr_deriv ?_
  rw [totalAircraftForceB_def, inner_add_right, inner_add_right]

/-- **Rotational Kinetic Energy Balance**: for a symmetric inertia matrix `J.IsSymm`, along a
solution to the body-frame Euler rotational equation
(`Papers.arxiv_2407_14258.newtonEulerRotResidual J (ωB t) ωB' τB = 0`) with `HasDerivAt ωB ωB' t`,
the time
derivative of the rotational kinetic energy
$\frac{1}{2} \langle \omega_B(s), \mathrm{J}\omega_B(s) \rangle$ equals the rotational mechanical
power $\langle \omega_B(t), \tau_B \rangle$. -/
theorem hasDerivAt_rotKineticEnergy {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsSymm)
    {t : ℝ} {ωB : ℝ → ℝ³} {ωB' τB : ℝ³} (hωB : HasDerivAt ωB ωB' t)
    (hres : newtonEulerRotResidual J (ωB t) ωB' τB = 0) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪ωB s, toLp 2 (J *ᵥ (ωB s).ofLp)⟫)
      ⟪ωB t, τB⟫ t := by
  have hτB : τB = toLp 2 (J *ᵥ ωB'.ofLp) + cross3 (ωB t) (toLp 2 (J *ᵥ (ωB t).ofLp)) :=
    (sub_eq_zero.mp hres).symm
  have hpow : ⟪ωB t, τB⟫ = ⟪ωB t, toLp 2 (J *ᵥ ωB'.ofLp)⟫ := by
    rw [hτB, inner_add_right, inner_self_cross3, add_zero]
  have hJω : HasDerivAt (fun s ↦ toLp 2 (J *ᵥ (ωB s).ofLp)) (toLp 2 (J *ᵥ ωB'.ofLp)) t :=
    hasDerivAt_matrix_mulVec_euclid J hωB
  have hinner := (hωB.inner ℝ hJω).const_mul (1 / 2 : ℝ)
  refine hinner.congr_deriv ?_
  rw [inner_matrix_mulVec_comm hJ ωB' (ωB t), hpow]
  ring

/-- **Euler Free-Top Energy Conservation**: in the torque-free case ($\tau_B = 0$) with symmetric
inertia `J.IsSymm`, the rotational kinetic energy has derivative $0$. -/
theorem hasDerivAt_rotKineticEnergy_torqueFree {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsSymm)
    {t : ℝ} {ωB : ℝ → ℝ³} {ωB' : ℝ³} (hωB : HasDerivAt ωB ωB' t)
    (hres : newtonEulerRotResidual J (ωB t) ωB' 0 = 0) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪ωB s, toLp 2 (J *ᵥ (ωB s).ofLp)⟫) 0 t := by
  simpa only [inner_zero_right] using hasDerivAt_rotKineticEnergy hJ hωB hres

/-- Time derivative of the squared Euclidean norm of body-frame angular momentum
$\|\mathrm{J}\omega_B(s)\|^2$ along the Euler rotational equation equals
$2 \langle \mathrm{J}\omega_B(t), \tau_B \rangle$. -/
theorem hasDerivAt_angMomNormSq {J : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    {ωB : ℝ → ℝ³} {ωB' τB : ℝ³} (hωB : HasDerivAt ωB ωB' t)
    (hres : newtonEulerRotResidual J (ωB t) ωB' τB = 0) :
    HasDerivAt (fun s ↦ ‖toLp 2 (J *ᵥ (ωB s).ofLp)‖ ^ 2)
      (2 * ⟪toLp 2 (J *ᵥ (ωB t).ofLp), τB⟫) t := by
  have hJω : HasDerivAt (fun s ↦ toLp 2 (J *ᵥ (ωB s).ofLp)) (toLp 2 (J *ᵥ ωB'.ofLp)) t :=
    hasDerivAt_matrix_mulVec_euclid J hωB
  have hτB : τB = toLp 2 (J *ᵥ ωB'.ofLp) + cross3 (ωB t) (toLp 2 (J *ᵥ (ωB t).ofLp)) :=
    (sub_eq_zero.mp hres).symm
  have hpow : ⟪toLp 2 (J *ᵥ (ωB t).ofLp), τB⟫ =
      ⟪toLp 2 (J *ᵥ (ωB t).ofLp), toLp 2 (J *ᵥ ωB'.ofLp)⟫ := by
    rw [hτB, inner_add_right, inner_cross3_self, add_zero]
  exact hJω.norm_sq.congr_deriv (by rw [hpow])

/-- **Euler Free-Top Angular Momentum Norm Conservation**: in the torque-free case ($\tau_B = 0$),
the squared Euclidean norm $\|\mathrm{J}\omega_B(s)\|^2$ has derivative $0$. -/
theorem hasDerivAt_angMomNormSq_torqueFree {J : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    {ωB : ℝ → ℝ³} {ωB' : ℝ³} (hωB : HasDerivAt ωB ωB' t)
    (hres : newtonEulerRotResidual J (ωB t) ωB' 0 = 0) :
    HasDerivAt (fun s ↦ ‖toLp 2 (J *ᵥ (ωB s).ofLp)‖ ^ 2) 0 t := by
  simpa only [inner_zero_right, mul_zero] using hasDerivAt_angMomNormSq hωB hres

/-- Explicit ODE form of the translational Newton–Euler equation for
`Papers.arxiv_2407_14258.AircraftParams`:
$\dot{\mathbf{v}}^{\mathcal{B}} = m^{-1} \mathbf{f}^{\mathcal{B}} -
\boldsymbol{\omega}^{\mathcal{B}} \times \mathbf{v}^{\mathcal{B}}$. -/
theorem newtonEulerTrans_eq_zero_iff (p : AircraftParams) (vB vB' ωB fB : ℝ³) :
    newtonEulerTransResidual p.mass vB vB' ωB fB = 0 ↔
      vB' = p.mass⁻¹ • fB - cross3 ωB vB := by
  have hm : p.mass ≠ 0 := ne_of_gt p.mass_pos
  rw [newtonEulerTransResidual_def, sub_eq_zero]
  constructor
  · intro h
    have h1 : p.mass • vB' = fB - p.mass • cross3 ωB vB := eq_sub_of_add_eq h
    have h2 : vB' = p.mass⁻¹ • (fB - p.mass • cross3 ωB vB) :=
      ((inv_smul_eq_iff₀ hm).mpr h1.symm).symm
    rw [h2, smul_sub, smul_smul, inv_mul_cancel₀ hm, one_smul]
  · intro h
    rw [h, smul_sub, smul_smul, mul_inv_cancel₀ hm, one_smul, sub_add_cancel]

/-- Explicit ODE form of the rotational Newton–Euler equation for
`Papers.arxiv_2407_14258.AircraftParams`:
$\dot{\boldsymbol{\omega}}^{\mathcal{B}} = \mathrm{J}^{-1} \bigl(\boldsymbol{\tau}^{\mathcal{B}} -
\boldsymbol{\omega}^{\mathcal{B}} \times (\mathrm{J}\boldsymbol{\omega}^{\mathcal{B}})\bigr)$. -/
theorem newtonEulerRot_eq_zero_iff (p : AircraftParams) (ωB ωB' τB : ℝ³) :
    newtonEulerRotResidual p.inertia ωB ωB' τB = 0 ↔
      ωB' = toLp 2 (p.inertia⁻¹ *ᵥ (τB - cross3 ωB (toLp 2 (p.inertia *ᵥ ωB.ofLp))).ofLp) := by
  have hdet : IsUnit p.inertia.det := (Matrix.isUnit_iff_isUnit_det _).mp p.isUnit_inertia
  rw [newtonEulerRotResidual_def, sub_eq_zero]
  constructor
  · intro h
    have h1 : toLp 2 (p.inertia *ᵥ ωB'.ofLp) = τB - cross3 ωB (toLp 2 (p.inertia *ᵥ ωB.ofLp)) :=
      eq_sub_of_add_eq h
    have h2 : p.inertia *ᵥ ωB'.ofLp = (τB - cross3 ωB (toLp 2 (p.inertia *ᵥ ωB.ofLp))).ofLp :=
      congrArg WithLp.ofLp h1
    have h3 : ωB'.ofLp = p.inertia⁻¹ *ᵥ (τB - cross3 ωB (toLp 2 (p.inertia *ᵥ ωB.ofLp))).ofLp := by
      have hmul := congrArg (p.inertia⁻¹ *ᵥ ·) h2
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact (WithLp.toLp_ofLp (p := 2) ωB').symm.trans (congrArg (toLp 2) h3)
  · intro h
    have h1 : p.inertia *ᵥ ωB'.ofLp = (τB - cross3 ωB (toLp 2 (p.inertia *ᵥ ωB.ofLp))).ofLp := by
      rw [h, ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h2 : toLp 2 (p.inertia *ᵥ ωB'.ofLp) = τB - cross3 ωB (toLp 2 (p.inertia *ᵥ ωB.ofLp)) :=
      (congrArg (toLp 2) h1).trans (WithLp.toLp_ofLp (p := 2) _)
    rw [h2, sub_add_cancel]

end RigidBodyAircraftDynamics

section AerodynamicFlowModel

/-- Wind-frame apparent aircraft velocity
$\mathbf{v}_a^{\mathcal{W}} = \mathbf{v}_{\mathrm{aircraft}}^{\mathcal{W}} -
\mathbf{v}_{\mathrm{wind}}^{\mathcal{W}}$. -/
def apparentVelW (vAircraftW vWindW : ℝ³) : ℝ³ :=
  vAircraftW - vWindW

/-- Definitional unfolding of `Papers.arxiv_2407_14258.apparentVelW`. -/
theorem apparentVelW_def (vAircraftW vWindW : ℝ³) :
    apparentVelW vAircraftW vWindW = vAircraftW - vWindW :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.apparentVelW`. -/
@[simp]
theorem apparentVelW_apply (vAircraftW vWindW : ℝ³) (i : Fin 3) :
    (apparentVelW vAircraftW vWindW).ofLp i = vAircraftW.ofLp i - vWindW.ofLp i :=
  rfl

/-- Apparent velocity vanishes when aircraft and wind velocities coincide. -/
@[simp]
theorem apparentVelW_self (v : ℝ³) : apparentVelW v v = 0 := by
  rw [apparentVelW_def, sub_self]

/-- Zero wind velocity leaves aircraft velocity unchanged. -/
@[simp]
theorem apparentVelW_zero_right (v : ℝ³) : apparentVelW v 0 = v := by
  rw [apparentVelW_def, sub_zero]

/-- Body-frame apparent aircraft velocity obtained by transforming
`Papers.arxiv_2407_14258.apparentVelW` via
$(\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1} \mathrm{R}_{\mathcal{O}}^{\mathcal{W}}$
($\mathcal{W} \to \mathcal{O} \to \mathcal{B}$). -/
noncomputable def apparentVelB (φ θ ψ ζ : ℝ) (vAircraftW vWindW : ℝ³) : ℝ³ :=
  so3LinearIsometryEquiv ((attitudeOB φ θ ψ)⁻¹ * windFrameOW ζ)
    (apparentVelW vAircraftW vWindW)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.apparentVelB`. -/
theorem apparentVelB_def (φ θ ψ ζ : ℝ) (vAircraftW vWindW : ℝ³) :
    apparentVelB φ θ ψ ζ vAircraftW vWindW =
      so3LinearIsometryEquiv ((attitudeOB φ θ ψ)⁻¹ * windFrameOW ζ)
        (apparentVelW vAircraftW vWindW) :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.apparentVelB`. -/
@[simp]
theorem apparentVelB_apply (φ θ ψ ζ : ℝ) (vAircraftW vWindW : ℝ³) (i : Fin 3) :
    (apparentVelB φ θ ψ ζ vAircraftW vWindW).ofLp i =
      (so3LinearIsometryEquiv ((attitudeOB φ θ ψ)⁻¹ * windFrameOW ζ)
        (apparentVelW vAircraftW vWindW)).ofLp i :=
  rfl

/-- Body-frame apparent velocity vanishes when aircraft and wind velocities coincide. -/
@[simp]
theorem apparentVelB_self (φ θ ψ ζ : ℝ) (v : ℝ³) : apparentVelB φ θ ψ ζ v v = 0 := by
  rw [apparentVelB_def, apparentVelW_self, map_zero]

/-- Frame rotation preserves the Euclidean airspeed norm:
$\|\mathbf{v}_a^{\mathcal{B}}\| = \|\mathbf{v}_a^{\mathcal{W}}\|$. -/
@[simp]
theorem norm_apparentVelB_eq_norm_apparentVelW (φ θ ψ ζ : ℝ) (vAircraftW vWindW : ℝ³) :
    ‖apparentVelB φ θ ψ ζ vAircraftW vWindW‖ = ‖apparentVelW vAircraftW vWindW‖ := by
  rw [apparentVelB_def, LinearIsometryEquiv.norm_map]

/-- Aerodynamic angle of attack
$\alpha = -\arctan(v_{a,z}^{\mathcal{B}} / v_{a,x}^{\mathcal{B}})$. -/
noncomputable def angleOfAttack (vAppB : ℝ³) : ℝ :=
  -Real.arctan (vAppB.ofLp 2 / vAppB.ofLp 0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.angleOfAttack`. -/
theorem angleOfAttack_def (vAppB : ℝ³) :
    angleOfAttack vAppB = -Real.arctan (vAppB.ofLp 2 / vAppB.ofLp 0) :=
  rfl

/-- Angle of attack evaluates to zero at zero apparent velocity. -/
@[simp]
theorem angleOfAttack_zero : angleOfAttack 0 = 0 := by
  rw [angleOfAttack_def, PiLp.zero_apply, zero_div, Real.arctan_zero, neg_zero]

/-- `Papers.arxiv_2407_14258.angleOfAttack` always takes values in the open interval $(-\pi/2,
\pi/2)$. -/
theorem angleOfAttack_mem_Ioo (vAppB : ℝ³) :
    angleOfAttack vAppB ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [angleOfAttack_def]
  have h := Real.arctan_mem_Ioo (vAppB.ofLp 2 / vAppB.ofLp 0)
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Aerodynamic sideslip angle
$\beta = \arctan(v_{a,y}^{\mathcal{B}} / v_{a,x}^{\mathcal{B}})$. -/
noncomputable def sideslipAngle (vAppB : ℝ³) : ℝ :=
  Real.arctan (vAppB.ofLp 1 / vAppB.ofLp 0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sideslipAngle`. -/
theorem sideslipAngle_def (vAppB : ℝ³) :
    sideslipAngle vAppB = Real.arctan (vAppB.ofLp 1 / vAppB.ofLp 0) :=
  rfl

/-- Sideslip angle evaluates to zero at zero apparent velocity. -/
@[simp]
theorem sideslipAngle_zero : sideslipAngle 0 = 0 := by
  rw [sideslipAngle_def, PiLp.zero_apply, zero_div, Real.arctan_zero]

/-- `Papers.arxiv_2407_14258.sideslipAngle` always takes values in the open interval $(-\pi/2,
\pi/2)$. -/
theorem sideslipAngle_mem_Ioo (vAppB : ℝ³) :
    sideslipAngle vAppB ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo (vAppB.ofLp 1 / vAppB.ofLp 0)

/-- Tangent of `Papers.arxiv_2407_14258.angleOfAttack` recovers the negative
vertical-to-longitudinal apparent
velocity ratio. -/
theorem tan_angleOfAttack (vAppB : ℝ³) :
    Real.tan (angleOfAttack vAppB) = -(vAppB.ofLp 2 / vAppB.ofLp 0) := by
  rw [angleOfAttack_def, Real.tan_neg, Real.tan_arctan]

/-- Tangent of `Papers.arxiv_2407_14258.sideslipAngle` recovers the lateral-to-longitudinal
apparent velocity
ratio. -/
theorem tan_sideslipAngle (vAppB : ℝ³) :
    Real.tan (sideslipAngle vAppB) = vAppB.ofLp 1 / vAppB.ofLp 0 := by
  rw [sideslipAngle_def, Real.tan_arctan]

/-- Recovering vertical body-frame apparent velocity from `Papers.arxiv_2407_14258.angleOfAttack`
when
$v_{a,x}^{\mathcal{B}} \neq 0$. -/
theorem mul_tan_angleOfAttack {vAppB : ℝ³} (hx : vAppB.ofLp 0 ≠ 0) :
    vAppB.ofLp 0 * Real.tan (angleOfAttack vAppB) = -vAppB.ofLp 2 := by
  rw [tan_angleOfAttack, mul_neg, mul_div_cancel₀ _ hx]

/-- Recovering lateral body-frame apparent velocity from `Papers.arxiv_2407_14258.sideslipAngle`
when
$v_{a,x}^{\mathcal{B}} \neq 0$. -/
theorem mul_tan_sideslipAngle {vAppB : ℝ³} (hx : vAppB.ofLp 0 ≠ 0) :
    vAppB.ofLp 0 * Real.tan (sideslipAngle vAppB) = vAppB.ofLp 1 := by
  rw [tan_sideslipAngle, mul_div_cancel₀ _ hx]

/-- Exact time derivative of `Papers.arxiv_2407_14258.angleOfAttack (vAppB s)` at $t$ when
$v_{a,x}^{\mathcal{B}}(t) \neq 0$:
$\dot{\alpha}(t) = \frac{v_{a,z} \dot{v}_{a,x} - v_{a,x} \dot{v}_{a,z}}{v_{a,x}^2 + v_{a,z}^2}$. -/
theorem hasDerivAt_angleOfAttack {vAppB : ℝ → ℝ³} {vAppB' : ℝ³} {t : ℝ}
    (hv : HasDerivAt vAppB vAppB' t) (hx : (vAppB t).ofLp 0 ≠ 0) :
    HasDerivAt (fun s ↦ angleOfAttack (vAppB s))
      (((vAppB t).ofLp 2 * vAppB'.ofLp 0 - (vAppB t).ofLp 0 * vAppB'.ofLp 2) /
        ((vAppB t).ofLp 0 ^ 2 + (vAppB t).ofLp 2 ^ 2)) t := by
  have hc := hasDerivAt_euclidean_iff.mp hv
  have hfun : (fun s ↦ angleOfAttack (vAppB s)) =
      fun s ↦ -Real.arctan ((vAppB s).ofLp 2 / (vAppB s).ofLp 0) := by
    ext s
    rw [angleOfAttack_def]
  rw [hfun]
  have hd := (((hc 2).div (hc 0) hx).arctan).neg
  refine hd.congr_deriv ?_
  have hden : (vAppB t).ofLp 0 ^ 2 + (vAppB t).ofLp 2 ^ 2 ≠ 0 := by
    have hsq : 0 < (vAppB t).ofLp 0 ^ 2 := sq_pos_of_ne_zero hx
    nlinarith [sq_nonneg ((vAppB t).ofLp 2)]
  dsimp only [Pi.div_apply]
  field_simp [hx, hden]
  ring

/-- Exact time derivative of `Papers.arxiv_2407_14258.sideslipAngle (vAppB s)` at $t$ when
$v_{a,x}^{\mathcal{B}}(t) \neq 0$:
$\dot{\beta}(t) = \frac{v_{a,x} \dot{v}_{a,y} - v_{a,y} \dot{v}_{a,x}}{v_{a,x}^2 + v_{a,y}^2}$. -/
theorem hasDerivAt_sideslipAngle {vAppB : ℝ → ℝ³} {vAppB' : ℝ³} {t : ℝ}
    (hv : HasDerivAt vAppB vAppB' t) (hx : (vAppB t).ofLp 0 ≠ 0) :
    HasDerivAt (fun s ↦ sideslipAngle (vAppB s))
      (((vAppB t).ofLp 0 * vAppB'.ofLp 1 - (vAppB t).ofLp 1 * vAppB'.ofLp 0) /
        ((vAppB t).ofLp 0 ^ 2 + (vAppB t).ofLp 1 ^ 2)) t := by
  have hc := hasDerivAt_euclidean_iff.mp hv
  have hfun : (fun s ↦ sideslipAngle (vAppB s)) =
      fun s ↦ Real.arctan ((vAppB s).ofLp 1 / (vAppB s).ofLp 0) := by
    ext s
    rw [sideslipAngle_def]
  rw [hfun]
  have hd := ((hc 1).div (hc 0) hx).arctan
  refine hd.congr_deriv ?_
  have hden : (vAppB t).ofLp 0 ^ 2 + (vAppB t).ofLp 1 ^ 2 ≠ 0 := by
    have hsq : 0 < (vAppB t).ofLp 0 ^ 2 := sq_pos_of_ne_zero hx
    nlinarith [sq_nonneg ((vAppB t).ofLp 1)]
  dsimp only [Pi.div_apply]
  field_simp [hx, hden]

end AerodynamicFlowModel

section WinchModel

/-- Residual of the 1-DOF winch–generator dynamics equation:
$J_{\mathrm{winch}} \ddot{\theta}_{\mathrm{winch}} +
b_{\mathrm{winch}} \dot{\theta}_{\mathrm{winch}} -
(r_{\mathrm{winch}} \|\mathbf{f}_{\mathrm{winch,tether}}\| - \tau_{\mathrm{generator}})$. -/
def winchResidual (w : WinchParams) (thetaDot thetaDDot fWinchNorm tauGen : ℝ) : ℝ :=
  w.inertia * thetaDDot + w.damping * thetaDot - (w.radius * fWinchNorm - tauGen)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.winchResidual`. -/
theorem winchResidual_def (w : WinchParams) (thetaDot thetaDDot fWinchNorm tauGen : ℝ) :
    winchResidual w thetaDot thetaDDot fWinchNorm tauGen =
      w.inertia * thetaDDot + w.damping * thetaDot - (w.radius * fWinchNorm - tauGen) :=
  rfl

/-- `Papers.arxiv_2407_14258.winchResidual` vanishes at zero velocity, acceleration, tether force,
and generator
torque. -/
@[simp]
theorem winchResidual_zero_inputs (w : WinchParams) : winchResidual w 0 0 0 0 = 0 := by
  rw [winchResidual_def]
  ring

/-- Characterization of `Papers.arxiv_2407_14258.winchResidual = 0` as the 1-DOF winch dynamic
balance. -/
theorem winchResidual_eq_zero_iff (w : WinchParams) (thetaDot thetaDDot fWinchNorm tauGen : ℝ) :
    winchResidual w thetaDot thetaDDot fWinchNorm tauGen = 0 ↔
      w.inertia * thetaDDot + w.damping * thetaDot = w.radius * fWinchNorm - tauGen := by
  rw [winchResidual_def, sub_eq_zero]

/-- Explicit angular-acceleration ODE form of the winch equation using $J_{\mathrm{winch}} > 0$. -/
theorem winchResidual_solve_accel (w : WinchParams) (thetaDot thetaDDot fWinchNorm tauGen : ℝ) :
    winchResidual w thetaDot thetaDDot fWinchNorm tauGen = 0 ↔
      thetaDDot = (w.radius * fWinchNorm - tauGen - w.damping * thetaDot) / w.inertia := by
  have hJ : w.inertia ≠ 0 := ne_of_gt w.inertia_pos
  rw [winchResidual_eq_zero_iff]
  constructor
  · intro h
    field_simp [hJ]
    linarith
  · intro h
    rw [h]
    field_simp [hJ]
    linarith

/-- Instantaneous electrical/mechanical generator power
$P = \dot{\theta}_{\mathrm{winch}} \tau_{\mathrm{generator}}$. -/
def generatorPower (thetaDot tauGen : ℝ) : ℝ :=
  thetaDot * tauGen

/-- Definitional unfolding of `Papers.arxiv_2407_14258.generatorPower`. -/
theorem generatorPower_def (thetaDot tauGen : ℝ) :
    generatorPower thetaDot tauGen = thetaDot * tauGen :=
  rfl

/-- Zero winch angular velocity yields zero generator power. -/
@[simp]
theorem generatorPower_zero_left (tauGen : ℝ) : generatorPower 0 tauGen = 0 := by
  rw [generatorPower_def, zero_mul]

/-- Zero generator torque yields zero generator power. -/
@[simp]
theorem generatorPower_zero_right (thetaDot : ℝ) : generatorPower thetaDot 0 = 0 := by
  rw [generatorPower_def, mul_zero]

/-- **Winch Power–Energy Balance**: along a solution to the 1-DOF winch equation
(`Papers.arxiv_2407_14258.winchResidual w (thetaDot t) thetaDDot fWinchNorm tauGen = 0`) with
`HasDerivAt thetaDot thetaDDot t`, the time derivative of the winch rotational kinetic energy
$\frac{1}{2} J_{\mathrm{winch}} \dot{\theta}_{\mathrm{winch}}^2$ equals the tether reel-out power
minus viscous dissipation minus generator power. -/
theorem hasDerivAt_winchKineticEnergy (w : WinchParams) {t : ℝ} {thetaDot : ℝ → ℝ}
    {thetaDDot fWinchNorm tauGen : ℝ} (hθ : HasDerivAt thetaDot thetaDDot t)
    (hres : winchResidual w (thetaDot t) thetaDDot fWinchNorm tauGen = 0) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * w.inertia * (thetaDot s) ^ 2)
      (w.radius * thetaDot t * fWinchNorm - w.damping * (thetaDot t) ^ 2 -
        generatorPower (thetaDot t) tauGen) t := by
  have hsq : HasDerivAt (fun s ↦ (thetaDot s) ^ 2) (2 * thetaDot t * thetaDDot) t := by
    have hm : HasDerivAt (fun s ↦ thetaDot s * thetaDot s) (2 * thetaDot t * thetaDDot) t :=
      (hθ.mul hθ).congr_deriv (by ring)
    simpa only [sq] using hm
  have hd := hsq.const_mul ((1 / 2 : ℝ) * w.inertia)
  refine hd.congr_deriv ?_
  have hbal := (winchResidual_eq_zero_iff w (thetaDot t) thetaDDot fWinchNorm tauGen).mp hres
  rw [generatorPower_def]
  linear_combination thetaDot t * hbal

/-- At steady winch angular velocity ($\ddot{\theta}_{\mathrm{winch}} = 0$), generator power equals
tether reel-out power minus viscous friction dissipation. -/
theorem generatorPower_steady (w : WinchParams) {thetaDot fWinchNorm tauGen : ℝ}
    (hres : winchResidual w thetaDot 0 fWinchNorm tauGen = 0) :
    generatorPower thetaDot tauGen =
      w.radius * thetaDot * fWinchNorm - w.damping * thetaDot ^ 2 := by
  have hbal := (winchResidual_eq_zero_iff w thetaDot 0 fWinchNorm tauGen).mp hres
  rw [generatorPower_def]
  linear_combination thetaDot * hbal

/-- **Steady Frictionless Winch Power Identity**: at steady angular velocity
($\ddot{\theta}_{\mathrm{winch}} = 0$) with zero viscous friction ($b_{\mathrm{winch}} = 0$),
generator power equals reel-out speed times tether force norm:
$P = r_{\mathrm{winch}} \dot{\theta}_{\mathrm{winch}} \|\mathbf{f}_{\mathrm{winch,tether}}\|$. -/
theorem generatorPower_steady_frictionless (w : WinchParams) (hd : w.damping = 0)
    {thetaDot fWinchNorm tauGen : ℝ}
    (hres : winchResidual w thetaDot 0 fWinchNorm tauGen = 0) :
    generatorPower thetaDot tauGen = w.radius * thetaDot * fWinchNorm := by
  rw [generatorPower_steady w hres, hd, zero_mul, sub_zero]

end WinchModel

section ErratumAttitudeFrameDirection

/-- **Counterexample 1 to un-transposed $\mathrm{R}_{\mathcal{O}}^{\mathcal{B}}$ in
`clean_main.tex:71, 134, 264`**: at pure nose-up pitch $(\phi, \theta, \psi) = (0, \pi/4, 0)$
with positive mass $m > 0$ and gravity $g > 0$, the body $x$-axis points above the horizontal plane
(negative downward-inertial $z$-component), so the true body-frame gravity component
`Papers.arxiv_2407_14258.gravityForceB` along $x^{\mathcal{B}}$ is negative (pulling aft), whereas
applying the
un-inverted $\mathcal{B} \to \mathcal{O}$ matrix `Papers.arxiv_2407_14258.attitudeOB` to
$mg\mathbf{E}_3^{\mathcal{O}}$
yields the opposite positive sign. -/
theorem erratum_gravityForceB_transpose_pitch_sign {m g : ℝ} (hm : 0 < m) (hg : 0 < g) :
    (so3LinearIsometryEquiv (attitudeOB 0 (Real.pi / 4) 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 0)).ofLp 2 < 0 ∧
    (gravityForceB m g 0 (Real.pi / 4) 0).ofLp 0 < 0 ∧
    0 < (so3LinearIsometryEquiv (attitudeOB 0 (Real.pi / 4) 0)
      ((m * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2)).ofLp 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  · have hval : (gravityForceB m g 0 (Real.pi / 4) 0).ofLp 0 = -(m * g * (√2 / 2)) := by
      simp [gravityForceB_apply, Matrix.mul_apply, Fin.sum_univ_three,
        EuclideanSpace.basisFun_apply]
    rw [hval]
    exact neg_lt_zero.mpr (by positivity)
  · have hval : (so3LinearIsometryEquiv (attitudeOB 0 (Real.pi / 4) 0)
        ((m * g) • EuclideanSpace.basisFun (Fin 3) ℝ 2)).ofLp 0 = m * g * (√2 / 2) := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
    rw [hval]
    positivity

/-- **Counterexample 2 to mixing $\mathcal{O} \to \mathcal{B}$ frame maps with
`Papers.arxiv_2407_14258.eulerBodyJacobian`**: along the pure-pitching trajectory $\phi = 0,
\theta(s) = s, \psi = 0$
with constant body velocity $\mathbf{v}^{\mathcal{B}} = \mathbf{e}_0$ and $\boldsymbol{\omega}_B =
J(0,0)(0,1,0)^\top = \mathbf{e}_1$, treating `Papers.arxiv_2407_14258.attitudeOB` as mapping
$\mathcal{O} \to
\mathcal{B}$ ($\mathbf{v}^{\mathcal{O}} = (\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1}
\mathbf{v}^{\mathcal{B}}$) violates the inertial-body Newton–Euler identity
$m \dot{\mathbf{v}}^{\mathcal{O}} = (\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1}
(m \boldsymbol{\omega}_B \times \mathbf{v}^{\mathcal{B}})$. -/
theorem not_newtonEulerTrans_of_inv_attitudeOB :
    let φ : ℝ → ℝ := fun _ ↦ 0
    let θ : ℝ → ℝ := id
    let ψ : ℝ → ℝ := fun _ ↦ 0
    let vB : ℝ → ℝ³ := fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ 0
    let ωB : ℝ³ := toLp 2 (eulerBodyJacobian 0 0 *ᵥ ![0, 1, 0])
    let fB : ℝ³ := cross3 ωB (vB 0)
    let vO : ℝ → ℝ³ := fun s ↦
      so3LinearIsometryEquiv (attitudeOB (φ s) (θ s) (ψ s))⁻¹ (vB s)
    let vO' := so3LinearIsometryEquiv (attitudeOB 0 0 0)⁻¹ fB
    ¬ HasDerivAt vO vO' 0 := by
  intro φ θ ψ vB ωB fB vO vO' hd
  have h2 := ((hasDerivAt_euclidean_iff.mp hd) 2)
  have hfun : (fun s ↦ (vO s).ofLp 2) = fun s ↦ Real.sin s := by
    ext s
    simp [vO, φ, θ, ψ, vB, Matrix.mul_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  have hsin : HasDerivAt (fun s ↦ (vO s).ofLp 2) (Real.cos 0) 0 := by
    rw [hfun]
    exact Real.hasDerivAt_sin 0
  have heq := h2.unique hsin
  have hvO'_val : vO'.ofLp 2 = -1 := by
    simp [vO', fB, ωB, vB, Matrix.mul_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply,
      crossProduct, Matrix.mulVec, dotProduct]
  rw [hvO'_val, Real.cos_zero] at heq
  norm_num at heq

end ErratumAttitudeFrameDirection

end

end Papers.arxiv_2407_14258
