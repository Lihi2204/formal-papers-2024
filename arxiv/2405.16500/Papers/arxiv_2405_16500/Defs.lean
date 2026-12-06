module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushil Chhetri, Krishna Kiran Vamsi Dasu, K
   N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda, "Optimal Intervention
   Strategies and Cost-effectiveness Analysis study of Tuberculosis with reference to TPT,
   Malnutrition and Diabetes Management", arXiv:2405.16500, https://arxiv.org/abs/2405.16500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for the Tuberculosis Transmission and Optimal Control Model

This module formalizes the foundational objects of the five-compartment tuberculosis
transmission and optimal intervention model of Chhetri et al. (`arXiv:2405.16500`):

1. **Model parameters and positivity conditions**: `TBParams` packages the 14 scalar rates
   `lambda1`–`lambda7`, `b`, `sigma`, and `mu1`–`mu5`, together with the aggregate removal rate
   `TBParams.omega`, parameter sign predicates `TBParams.Nonneg` and `TBParams.StrictPos`, and the
   baseline numerical instantiation `table2TBParams` with `table2ScaledInitialState` and
   `table2InitialState`.
2. **Compartmental vector fields and thresholds**: `tbDriftVF`, `tbUncontrolledVF`,
   `tbControlDirections`, and `tbControlledVF` define the autonomous uncontrolled system and the
   9-channel control-affine intervention system on `EuclideanSpace ℝ (Fin 5)` (with coordinates
   `U, T_l, T_d, T_t, R` at indices `0, 1, 2, 3, 4`), accompanied by the basic reproduction number
   `tbBasicReprodNum` (exceeding `1` for `table2TBParams`) and the biologically feasible region
   `tbFeasibleRegion`.
3. **Admissible controls and objective functional**: `ControlBounds`, `admissibleControlSet`
   (shown compact, convex, and containing `0`), `CostWeights`, `tbLagrangian`, and
   `tbCostFunctional` define the finite-horizon quadratic-control and disease-burden objective.

## Main declarations

- `TBParams`, `TBParams.omega`, `TBParams.Nonneg`, `TBParams.StrictPos`, `table2TBParams`,
  `table2ScaledInitialState`, `table2InitialState`
- `tbDriftVF`, `tbUncontrolledVF`, `tbControlDirections`, `tbControlledVF`, `tbBasicReprodNum`,
  `tbFeasibleRegion`
- `ControlBounds`, `admissibleControlSet`, `unitControlBounds`
- `CostWeights`, `CostWeights.weightAt`, `table2CostWeights`, `tbLagrangian`, `tbCostFunctional`
- `CEAQuadrant`, `TBStrategy`

## Source correspondence

- Section 2 (`(2.1)`–`(2.5)`, Table 1): `TBParams`, `tbDriftVF`, `tbUncontrolledVF`.
- Section 2.1 (`ω = min{κ, μ₁, μ₂, μ₄, μ₅}`, `Ω`): `TBParams.omega`, `tbFeasibleRegion`.
- Section 2.4 (`R_0`): `tbBasicReprodNum`.
- Section 3 (`(3.1)`–`(3.5)`, `U_c`, `(3.6)`, `(3.12)`): `tbControlDirections`, `tbControlledVF`,
  `ControlBounds`, `admissibleControlSet`, `CostWeights`, `tbLagrangian`, `tbCostFunctional`.
- Section 3.3 & Table 2: `table2TBParams`, `table2ScaledInitialState`, `table2InitialState`,
  `table2CostWeights`, `table2BasicReprodNum_gt_one`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2405_16500

/-! ## Epidemiological Parameters and Baseline Numerical Values -/

section Parameters

/-- Epidemiological parameters for the five-compartment tuberculosis transmission model on
compartments `(U, T_l, T_d, T_t, R)`: linear and bilinear transition rates `lambda1` through
`lambda7`, recruitment rate `b`, natural cure rate `sigma`, and compartment death rates `mu1`
through `mu5`. -/
@[ext]
structure TBParams where
  /-- Rate at which uninfected individuals (`U`) transition directly to active TB (`T_d`). -/
  lambda1 : ℝ
  /-- Bilinear transmission rate from latent TB (`T_l`) to uninfected individuals (`U`). -/
  lambda2 : ℝ
  /-- Progression rate from latent TB infection (`T_l`) to active TB disease (`T_d`). -/
  lambda3 : ℝ
  /-- Rate at which active TB cases (`T_d`) initiate treatment (`T_t`). -/
  lambda4 : ℝ
  /-- Recovery rate from treatment (`T_t`) to recovered (`R`). -/
  lambda5 : ℝ
  /-- Default rate from treatment (`T_t`) back to active TB (`T_d`). -/
  lambda6 : ℝ
  /-- Recurrence rate from recovered (`R`) back to active TB (`T_d`). -/
  lambda7 : ℝ
  /-- Natural birth / recruitment rate into the uninfected compartment (`U`). -/
  b : ℝ
  /-- Natural cure rate of active TB disease (`T_d`). -/
  sigma : ℝ
  /-- Natural death rate of uninfected individuals (`U`). -/
  mu1 : ℝ
  /-- Death rate of latently infected individuals (`T_l`). -/
  mu2 : ℝ
  /-- Death rate of actively diseased individuals (`T_d`). -/
  mu3 : ℝ
  /-- Death rate of individuals undergoing treatment (`T_t`). -/
  mu4 : ℝ
  /-- Death rate of recovered individuals (`R`). -/
  mu5 : ℝ

namespace TBParams

/-- Aggregate minimum total-population removal rate
`min (mu3 + sigma) (min mu1 (min mu2 (min mu4 mu5)))`. -/
def omega (p : TBParams) : ℝ :=
  min (p.mu3 + p.sigma) (min p.mu1 (min p.mu2 (min p.mu4 p.mu5)))

/-- Defining equality for `TBParams.omega`. -/
theorem omega_def (p : TBParams) :
    p.omega = min (p.mu3 + p.sigma) (min p.mu1 (min p.mu2 (min p.mu4 p.mu5))) := by rfl

/-- `TBParams.omega` is at most `mu3 + sigma`. -/
theorem omega_le_mu3_add_sigma (p : TBParams) : p.omega ≤ p.mu3 + p.sigma := by
  rw [omega_def]; exact min_le_left _ _

/-- `TBParams.omega` is at most `mu1`. -/
theorem omega_le_mu1 (p : TBParams) : p.omega ≤ p.mu1 := by
  rw [omega_def]; exact (min_le_right _ _).trans (min_le_left _ _)

/-- `TBParams.omega` is at most `mu2`. -/
theorem omega_le_mu2 (p : TBParams) : p.omega ≤ p.mu2 := by
  rw [omega_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- `TBParams.omega` is at most `mu4`. -/
theorem omega_le_mu4 (p : TBParams) : p.omega ≤ p.mu4 := by
  rw [omega_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))

/-- `TBParams.omega` is at most `mu5`. -/
theorem omega_le_mu5 (p : TBParams) : p.omega ≤ p.mu5 := by
  rw [omega_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))

/-- Nonnegativity of all 14 parameters in `TBParams`. -/
structure Nonneg (p : TBParams) : Prop where
  /-- Nonnegativity of `lambda1`. -/
  lambda1_nonneg : 0 ≤ p.lambda1
  /-- Nonnegativity of `lambda2`. -/
  lambda2_nonneg : 0 ≤ p.lambda2
  /-- Nonnegativity of `lambda3`. -/
  lambda3_nonneg : 0 ≤ p.lambda3
  /-- Nonnegativity of `lambda4`. -/
  lambda4_nonneg : 0 ≤ p.lambda4
  /-- Nonnegativity of `lambda5`. -/
  lambda5_nonneg : 0 ≤ p.lambda5
  /-- Nonnegativity of `lambda6`. -/
  lambda6_nonneg : 0 ≤ p.lambda6
  /-- Nonnegativity of `lambda7`. -/
  lambda7_nonneg : 0 ≤ p.lambda7
  /-- Nonnegativity of `b`. -/
  b_nonneg : 0 ≤ p.b
  /-- Nonnegativity of `sigma`. -/
  sigma_nonneg : 0 ≤ p.sigma
  /-- Nonnegativity of `mu1`. -/
  mu1_nonneg : 0 ≤ p.mu1
  /-- Nonnegativity of `mu2`. -/
  mu2_nonneg : 0 ≤ p.mu2
  /-- Nonnegativity of `mu3`. -/
  mu3_nonneg : 0 ≤ p.mu3
  /-- Nonnegativity of `mu4`. -/
  mu4_nonneg : 0 ≤ p.mu4
  /-- Nonnegativity of `mu5`. -/
  mu5_nonneg : 0 ≤ p.mu5

/-- Coordinatewise characterization of `TBParams.Nonneg`. -/
theorem nonneg_iff (p : TBParams) :
    p.Nonneg ↔
      0 ≤ p.lambda1 ∧ 0 ≤ p.lambda2 ∧ 0 ≤ p.lambda3 ∧ 0 ≤ p.lambda4 ∧
      0 ≤ p.lambda5 ∧ 0 ≤ p.lambda6 ∧ 0 ≤ p.lambda7 ∧ 0 ≤ p.b ∧
      0 ≤ p.sigma ∧ 0 ≤ p.mu1 ∧ 0 ≤ p.mu2 ∧ 0 ≤ p.mu3 ∧
      0 ≤ p.mu4 ∧ 0 ≤ p.mu5 :=
  ⟨fun h ↦ ⟨h.lambda1_nonneg, h.lambda2_nonneg, h.lambda3_nonneg, h.lambda4_nonneg,
      h.lambda5_nonneg, h.lambda6_nonneg, h.lambda7_nonneg, h.b_nonneg, h.sigma_nonneg,
      h.mu1_nonneg, h.mu2_nonneg, h.mu3_nonneg, h.mu4_nonneg, h.mu5_nonneg⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- If all parameters of `p` are nonnegative, then `0 ≤ p.omega`. -/
theorem Nonneg.omega_nonneg {p : TBParams} (hp : p.Nonneg) : 0 ≤ p.omega := by
  rw [omega_def]
  exact le_min (add_nonneg hp.mu3_nonneg hp.sigma_nonneg)
    (le_min hp.mu1_nonneg (le_min hp.mu2_nonneg (le_min hp.mu4_nonneg hp.mu5_nonneg)))

/-- Strict positivity of all 14 parameters in `TBParams`. -/
structure StrictPos (p : TBParams) : Prop where
  /-- Strict positivity of `lambda1`. -/
  lambda1_pos : 0 < p.lambda1
  /-- Strict positivity of `lambda2`. -/
  lambda2_pos : 0 < p.lambda2
  /-- Strict positivity of `lambda3`. -/
  lambda3_pos : 0 < p.lambda3
  /-- Strict positivity of `lambda4`. -/
  lambda4_pos : 0 < p.lambda4
  /-- Strict positivity of `lambda5`. -/
  lambda5_pos : 0 < p.lambda5
  /-- Strict positivity of `lambda6`. -/
  lambda6_pos : 0 < p.lambda6
  /-- Strict positivity of `lambda7`. -/
  lambda7_pos : 0 < p.lambda7
  /-- Strict positivity of `b`. -/
  b_pos : 0 < p.b
  /-- Strict positivity of `sigma`. -/
  sigma_pos : 0 < p.sigma
  /-- Strict positivity of `mu1`. -/
  mu1_pos : 0 < p.mu1
  /-- Strict positivity of `mu2`. -/
  mu2_pos : 0 < p.mu2
  /-- Strict positivity of `mu3`. -/
  mu3_pos : 0 < p.mu3
  /-- Strict positivity of `mu4`. -/
  mu4_pos : 0 < p.mu4
  /-- Strict positivity of `mu5`. -/
  mu5_pos : 0 < p.mu5

/-- Coordinatewise characterization of `TBParams.StrictPos`. -/
theorem strictPos_iff (p : TBParams) :
    p.StrictPos ↔
      0 < p.lambda1 ∧ 0 < p.lambda2 ∧ 0 < p.lambda3 ∧ 0 < p.lambda4 ∧
      0 < p.lambda5 ∧ 0 < p.lambda6 ∧ 0 < p.lambda7 ∧ 0 < p.b ∧
      0 < p.sigma ∧ 0 < p.mu1 ∧ 0 < p.mu2 ∧ 0 < p.mu3 ∧
      0 < p.mu4 ∧ 0 < p.mu5 :=
  ⟨fun h ↦ ⟨h.lambda1_pos, h.lambda2_pos, h.lambda3_pos, h.lambda4_pos,
      h.lambda5_pos, h.lambda6_pos, h.lambda7_pos, h.b_pos, h.sigma_pos,
      h.mu1_pos, h.mu2_pos, h.mu3_pos, h.mu4_pos, h.mu5_pos⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- Strict positivity of `TBParams` implies nonnegativity of all parameters. -/
theorem StrictPos.nonneg {p : TBParams} (hp : p.StrictPos) : p.Nonneg :=
  ⟨hp.lambda1_pos.le, hp.lambda2_pos.le, hp.lambda3_pos.le, hp.lambda4_pos.le,
   hp.lambda5_pos.le, hp.lambda6_pos.le, hp.lambda7_pos.le, hp.b_pos.le,
   hp.sigma_pos.le, hp.mu1_pos.le, hp.mu2_pos.le, hp.mu3_pos.le,
   hp.mu4_pos.le, hp.mu5_pos.le⟩

/-- Strict positivity of `TBParams` implies `0 < p.omega`. -/
theorem StrictPos.omega_pos {p : TBParams} (hp : p.StrictPos) : 0 < p.omega := by
  rw [omega_def]
  exact lt_min (add_pos hp.mu3_pos hp.sigma_pos)
    (lt_min hp.mu1_pos (lt_min hp.mu2_pos (lt_min hp.mu4_pos hp.mu5_pos)))

end TBParams

/-- Baseline numerical epidemiological parameter bundle calibrated for India TB dynamics. -/
noncomputable def table2TBParams : TBParams where
  lambda1 := 83 / 1000
  lambda2 := 53 / 10000
  lambda3 := 2 / 10
  lambda4 := 241 / 1000
  lambda5 := 1 / 10
  lambda6 := 891 / 10000
  lambda7 := 3 / 10000
  b := 30417 / 100
  sigma := 13 / 1000
  mu1 := 8 / 10000
  mu2 := 1 / 1000
  mu3 := 1 / 1000
  mu4 := 1 / 1000
  mu5 := 8 / 10000

/-- Defining equality for `table2TBParams`. -/
theorem table2TBParams_def :
    table2TBParams =
      { lambda1 := 83 / 1000
        lambda2 := 53 / 10000
        lambda3 := 2 / 10
        lambda4 := 241 / 1000
        lambda5 := 1 / 10
        lambda6 := 891 / 10000
        lambda7 := 3 / 10000
        b := 30417 / 100
        sigma := 13 / 1000
        mu1 := 8 / 10000
        mu2 := 1 / 1000
        mu3 := 1 / 1000
        mu4 := 1 / 1000
        mu5 := 8 / 10000 } := by rfl

/-- Value of `table2TBParams.lambda1`. -/
@[simp] theorem table2TBParams_lambda1 : table2TBParams.lambda1 = 83 / 1000 := by rfl

/-- Value of `table2TBParams.lambda2`. -/
@[simp] theorem table2TBParams_lambda2 : table2TBParams.lambda2 = 53 / 10000 := by rfl

/-- Value of `table2TBParams.lambda3`. -/
@[simp] theorem table2TBParams_lambda3 : table2TBParams.lambda3 = 2 / 10 := by rfl

/-- Value of `table2TBParams.lambda4`. -/
@[simp] theorem table2TBParams_lambda4 : table2TBParams.lambda4 = 241 / 1000 := by rfl

/-- Value of `table2TBParams.lambda5`. -/
@[simp] theorem table2TBParams_lambda5 : table2TBParams.lambda5 = 1 / 10 := by rfl

/-- Value of `table2TBParams.lambda6`. -/
@[simp] theorem table2TBParams_lambda6 : table2TBParams.lambda6 = 891 / 10000 := by rfl

/-- Value of `table2TBParams.lambda7`. -/
@[simp] theorem table2TBParams_lambda7 : table2TBParams.lambda7 = 3 / 10000 := by rfl

/-- Value of `table2TBParams.b`. -/
@[simp] theorem table2TBParams_b : table2TBParams.b = 30417 / 100 := by rfl

/-- Value of `table2TBParams.sigma`. -/
@[simp] theorem table2TBParams_sigma : table2TBParams.sigma = 13 / 1000 := by rfl

/-- Value of `table2TBParams.mu1`. -/
@[simp] theorem table2TBParams_mu1 : table2TBParams.mu1 = 8 / 10000 := by rfl

/-- Value of `table2TBParams.mu2`. -/
@[simp] theorem table2TBParams_mu2 : table2TBParams.mu2 = 1 / 1000 := by rfl

/-- Value of `table2TBParams.mu3`. -/
@[simp] theorem table2TBParams_mu3 : table2TBParams.mu3 = 1 / 1000 := by rfl

/-- Value of `table2TBParams.mu4`. -/
@[simp] theorem table2TBParams_mu4 : table2TBParams.mu4 = 1 / 1000 := by rfl

/-- Value of `table2TBParams.mu5`. -/
@[simp] theorem table2TBParams_mu5 : table2TBParams.mu5 = 8 / 10000 := by rfl

/-- All 14 baseline parameters in `table2TBParams` are strictly positive. -/
theorem table2TBParams_strictPos : table2TBParams.StrictPos :=
  ⟨by norm_num [table2TBParams_lambda1], by norm_num [table2TBParams_lambda2],
   by norm_num [table2TBParams_lambda3], by norm_num [table2TBParams_lambda4],
   by norm_num [table2TBParams_lambda5], by norm_num [table2TBParams_lambda6],
   by norm_num [table2TBParams_lambda7], by norm_num [table2TBParams_b],
   by norm_num [table2TBParams_sigma], by norm_num [table2TBParams_mu1],
   by norm_num [table2TBParams_mu2], by norm_num [table2TBParams_mu3],
   by norm_num [table2TBParams_mu4], by norm_num [table2TBParams_mu5]⟩

/-- All 14 baseline parameters in `table2TBParams` are nonnegative. -/
theorem table2TBParams_nonneg : table2TBParams.Nonneg :=
  table2TBParams_strictPos.nonneg

/-- The aggregate minimum removal rate for `table2TBParams` equals `8 / 10000`. -/
theorem table2TBParams_omega : table2TBParams.omega = 8 / 10000 := by
  rw [TBParams.omega_def]
  simp only [table2TBParams_mu3, table2TBParams_sigma, table2TBParams_mu1,
    table2TBParams_mu2, table2TBParams_mu4, table2TBParams_mu5]
  norm_num

/-- Scaled baseline initial state `(75570, 3443, 2310, 1892, 16082 / 10)` in
`EuclideanSpace ℝ (Fin 5)` used for the numerical simulation trajectories. -/
noncomputable def table2ScaledInitialState : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![75570, 3443, 2310, 1892, 16082 / 10]

/-- Defining equality for `table2ScaledInitialState`. -/
theorem table2ScaledInitialState_def :
    table2ScaledInitialState = WithLp.toLp 2 ![75570, 3443, 2310, 1892, 16082 / 10] := by rfl

/-- Zeroth coordinate (`U(0)`) of `table2ScaledInitialState`. -/
@[simp, grind =]
theorem table2ScaledInitialState_apply_0 : table2ScaledInitialState 0 = 75570 := by rfl

/-- First coordinate (`T_l(0)`) of `table2ScaledInitialState`. -/
@[simp, grind =]
theorem table2ScaledInitialState_apply_1 : table2ScaledInitialState 1 = 3443 := by rfl

/-- Second coordinate (`T_d(0)`) of `table2ScaledInitialState`. -/
@[simp, grind =]
theorem table2ScaledInitialState_apply_2 : table2ScaledInitialState 2 = 2310 := by rfl

/-- Third coordinate (`T_t(0)`) of `table2ScaledInitialState`. -/
@[simp, grind =]
theorem table2ScaledInitialState_apply_3 : table2ScaledInitialState 3 = 1892 := by rfl

/-- Fourth coordinate (`R(0)`) of `table2ScaledInitialState`. -/
@[simp, grind =]
theorem table2ScaledInitialState_apply_4 : table2ScaledInitialState 4 = 16082 / 10 := by rfl

/-- `table2ScaledInitialState` lies in the nonnegative orthant `ODE.nonnegOrthant (Fin 5)`. -/
theorem table2ScaledInitialState_mem_nonnegOrthant :
    table2ScaledInitialState ∈ ODE.nonnegOrthant (Fin 5) := by
  intro i
  fin_cases i <;> simp; norm_num

/-- Unscaled baseline initial population vector in `EuclideanSpace ℝ (Fin 5)`. -/
def table2InitialState : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2
    ![7557 * 10 ^ 5, 3443 * 10 ^ 5, 2310 * 10 ^ 4, 1892 * 10 ^ 3, 1608.2 * 10 ^ 2]

/-- Defining equality for `table2InitialState`. -/
theorem table2InitialState_def :
    table2InitialState =
      WithLp.toLp 2
        ![7557 * 10 ^ 5, 3443 * 10 ^ 5, 2310 * 10 ^ 4, 1892 * 10 ^ 3, 1608.2 * 10 ^ 2] := by
  rfl

/-- Zeroth coordinate (`U(0)`) of `table2InitialState`. -/
@[simp, grind =]
theorem table2InitialState_apply_0 : table2InitialState 0 = 7557 * 10 ^ 5 := by rfl

/-- First coordinate (`T_l(0)`) of `table2InitialState`. -/
@[simp, grind =]
theorem table2InitialState_apply_1 : table2InitialState 1 = 3443 * 10 ^ 5 := by rfl

/-- Second coordinate (`T_d(0)`) of `table2InitialState`. -/
@[simp, grind =]
theorem table2InitialState_apply_2 : table2InitialState 2 = 2310 * 10 ^ 4 := by rfl

/-- Third coordinate (`T_t(0)`) of `table2InitialState`. -/
@[simp, grind =]
theorem table2InitialState_apply_3 : table2InitialState 3 = 1892 * 10 ^ 3 := by rfl

/-- Fourth coordinate (`R(0)`) of `table2InitialState`. -/
@[simp, grind =]
theorem table2InitialState_apply_4 : table2InitialState 4 = 1608.2 * 10 ^ 2 := by rfl

/-- `table2InitialState` lies in the nonnegative orthant `ODE.nonnegOrthant (Fin 5)`. -/
theorem table2InitialState_mem_nonnegOrthant :
    table2InitialState ∈ ODE.nonnegOrthant (Fin 5) := by
  intro i
  fin_cases i <;> simp; norm_num

end Parameters

/-! ## Compartmental Vector Fields, Reproduction Threshold, and Feasible Region -/

section VectorFields

/-- Drift vector field on `EuclideanSpace ℝ (Fin 5)` with compartments `(U, T_l, T_d, T_t, R)`
at indices `0, 1, 2, 3, 4`. -/
def tbDriftVF (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    p.b - (p.lambda1 + p.mu1) * x 0 - p.lambda2 * x 1 * x 0,
    p.lambda2 * x 1 * x 0 - (p.lambda3 + p.mu2) * x 1,
    p.lambda1 * x 0 + p.lambda3 * x 1 - (p.lambda4 + p.mu3 + p.sigma) * x 2 +
      p.lambda6 * x 3 + p.lambda7 * x 4,
    p.lambda4 * x 2 - (p.lambda5 + p.lambda6 + p.mu4) * x 3,
    p.lambda5 * x 3 - (p.lambda7 + p.mu5) * x 4
  ]

/-- Defining equality for `tbDriftVF`. -/
theorem tbDriftVF_def (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftVF p x = WithLp.toLp 2 ![
      p.b - (p.lambda1 + p.mu1) * x 0 - p.lambda2 * x 1 * x 0,
      p.lambda2 * x 1 * x 0 - (p.lambda3 + p.mu2) * x 1,
      p.lambda1 * x 0 + p.lambda3 * x 1 - (p.lambda4 + p.mu3 + p.sigma) * x 2 +
        p.lambda6 * x 3 + p.lambda7 * x 4,
      p.lambda4 * x 2 - (p.lambda5 + p.lambda6 + p.mu4) * x 3,
      p.lambda5 * x 3 - (p.lambda7 + p.mu5) * x 4
    ] := by rfl

/-- Zeroth coordinate (`dU/dt`) of `tbDriftVF`. -/
@[simp, grind =]
theorem tbDriftVF_apply_0 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftVF p x 0 = p.b - (p.lambda1 + p.mu1) * x 0 - p.lambda2 * x 1 * x 0 := by rfl

/-- First coordinate (`dT_l/dt`) of `tbDriftVF`. -/
@[simp, grind =]
theorem tbDriftVF_apply_1 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftVF p x 1 = p.lambda2 * x 1 * x 0 - (p.lambda3 + p.mu2) * x 1 := by rfl

/-- Second coordinate (`dT_d/dt`) of `tbDriftVF`. -/
@[simp, grind =]
theorem tbDriftVF_apply_2 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftVF p x 2 =
      p.lambda1 * x 0 + p.lambda3 * x 1 - (p.lambda4 + p.mu3 + p.sigma) * x 2 +
        p.lambda6 * x 3 + p.lambda7 * x 4 := by rfl

/-- Third coordinate (`dT_t/dt`) of `tbDriftVF`. -/
@[simp, grind =]
theorem tbDriftVF_apply_3 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftVF p x 3 = p.lambda4 * x 2 - (p.lambda5 + p.lambda6 + p.mu4) * x 3 := by rfl

/-- Fourth coordinate (`dR/dt`) of `tbDriftVF`. -/
@[simp, grind =]
theorem tbDriftVF_apply_4 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftVF p x 4 = p.lambda5 * x 3 - (p.lambda7 + p.mu5) * x 4 := by rfl

/-- Uncontrolled five-compartment TB transmission vector field. -/
def tbUncontrolledVF (p : TBParams) : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  tbDriftVF p

/-- Defining equality for `tbUncontrolledVF`. -/
theorem tbUncontrolledVF_def (p : TBParams) : tbUncontrolledVF p = tbDriftVF p := by rfl

/-- Evaluation formula for `tbUncontrolledVF`. -/
@[grind =]
theorem tbUncontrolledVF_apply (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbUncontrolledVF p x = tbDriftVF p x := by rfl

/-- Control direction vector field for control channel `k : Fin 9`, acting linearly on `T_l` for
`k ∈ {0, 3, 6}`, on `T_d` for `k ∈ {1, 4, 7}`, and on `T_t` for `k ∈ {2, 5, 8}`. -/
noncomputable def tbControlDirections (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  if k.val % 3 = 0 then -(x 1) • EuclideanSpace.single 1 1
  else if k.val % 3 = 1 then -(x 2) • EuclideanSpace.single 2 1
  else -(x 3) • EuclideanSpace.single 3 1

/-- Defining equality for `tbControlDirections`. -/
theorem tbControlDirections_def (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections k x =
      if k.val % 3 = 0 then -(x 1) • EuclideanSpace.single 1 1
      else if k.val % 3 = 1 then -(x 2) • EuclideanSpace.single 2 1
      else -(x 3) • EuclideanSpace.single 3 1 := by rfl

/-- Control direction for `k = 0` (`μ_{1T}`). -/
theorem tbControlDirections_0 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 0 x = -(x 1) • EuclideanSpace.single 1 1 := by rfl

/-- Control direction for `k = 1` (`μ_{2T}`). -/
theorem tbControlDirections_1 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 1 x = -(x 2) • EuclideanSpace.single 2 1 := by rfl

/-- Control direction for `k = 2` (`μ_{3T}`). -/
theorem tbControlDirections_2 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 2 x = -(x 3) • EuclideanSpace.single 3 1 := by rfl

/-- Control direction for `k = 3` (`μ_{1M}`). -/
theorem tbControlDirections_3 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 3 x = -(x 1) • EuclideanSpace.single 1 1 := by rfl

/-- Control direction for `k = 4` (`μ_{2M}`). -/
theorem tbControlDirections_4 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 4 x = -(x 2) • EuclideanSpace.single 2 1 := by rfl

/-- Control direction for `k = 5` (`μ_{3M}`). -/
theorem tbControlDirections_5 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 5 x = -(x 3) • EuclideanSpace.single 3 1 := by rfl

/-- Control direction for `k = 6` (`μ_{1D}`). -/
theorem tbControlDirections_6 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 6 x = -(x 1) • EuclideanSpace.single 1 1 := by rfl

/-- Control direction for `k = 7` (`μ_{2D}`). -/
theorem tbControlDirections_7 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 7 x = -(x 2) • EuclideanSpace.single 2 1 := by rfl

/-- Control direction for `k = 8` (`μ_{3D}`). -/
theorem tbControlDirections_8 (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections 8 x = -(x 3) • EuclideanSpace.single 3 1 := by rfl

/-- Zeroth coordinate (`U`) of `tbControlDirections k x` vanishes. -/
@[simp, grind =]
theorem tbControlDirections_apply_0 (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections k x 0 = 0 := by
  fin_cases k <;> simp [tbControlDirections_def]

/-- First coordinate (`T_l`) of `tbControlDirections k x`. -/
@[simp, grind =]
theorem tbControlDirections_apply_1 (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections k x 1 = if k.val % 3 = 0 then -x 1 else 0 := by
  fin_cases k <;> simp [tbControlDirections_def]

/-- Second coordinate (`T_d`) of `tbControlDirections k x`. -/
@[simp, grind =]
theorem tbControlDirections_apply_2 (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections k x 2 = if k.val % 3 = 1 then -x 2 else 0 := by
  fin_cases k <;> simp [tbControlDirections_def]

/-- Third coordinate (`T_t`) of `tbControlDirections k x`. -/
@[simp, grind =]
theorem tbControlDirections_apply_3 (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections k x 3 = if k.val % 3 = 2 then -x 3 else 0 := by
  fin_cases k <;> simp [tbControlDirections_def]

/-- Fourth coordinate (`R`) of `tbControlDirections k x` vanishes. -/
@[simp, grind =]
theorem tbControlDirections_apply_4 (k : Fin 9) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlDirections k x 4 = 0 := by
  fin_cases k <;> simp [tbControlDirections_def]

/-- Controlled five-compartment TB vector field with 9 intervention controls `u : Fin 9 → ℝ`
corresponding to `(μ_{1T}, μ_{2T}, μ_{3T}, μ_{1M}, μ_{2M}, μ_{3M}, μ_{1D}, μ_{2D}, μ_{3D})`. -/
noncomputable def tbControlledVF (p : TBParams) (u : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  tbDriftVF p x + ∑ k : Fin 9, u k • tbControlDirections k x

/-- Defining equality for `tbControlledVF`. -/
theorem tbControlledVF_def (p : TBParams) (u : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlledVF p u x = tbDriftVF p x + ∑ k : Fin 9, u k • tbControlDirections k x := by rfl

private theorem sum_fin9 (f : Fin 9 → ℝ) :
    (∑ k : Fin 9, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _
  ring

private theorem sum_fin9_apply (f : Fin 9 → EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    (∑ k : Fin 9, f k) i = ∑ k : Fin 9, f k i := by
  have h : ∀ s : Finset (Fin 9), (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, PiLp.add_apply, ih]
  exact h Finset.univ

/-- Zeroth coordinate (`dU/dt`) of `tbControlledVF`. -/
@[simp, grind =]
theorem tbControlledVF_apply_0 (p : TBParams) (u : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlledVF p u x 0 = p.b - (p.lambda1 + p.mu1) * x 0 - p.lambda2 * x 1 * x 0 := by
  rw [tbControlledVF_def, PiLp.add_apply, sum_fin9_apply, tbDriftVF_apply_0]
  simp [PiLp.smul_apply]

/-- First coordinate (`dT_l/dt`) of `tbControlledVF`. -/
@[simp, grind =]
theorem tbControlledVF_apply_1 (p : TBParams) (u : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlledVF p u x 1 =
      p.lambda2 * x 1 * x 0 - (p.lambda3 + u 0 + u 3 + u 6 + p.mu2) * x 1 := by
  rw [tbControlledVF_def, PiLp.add_apply, sum_fin9_apply, sum_fin9, tbDriftVF_apply_1]
  simp only [PiLp.smul_apply, smul_eq_mul, tbControlDirections_apply_1]
  norm_num
  ring

/-- Second coordinate (`dT_d/dt`) of `tbControlledVF`. -/
@[simp, grind =]
theorem tbControlledVF_apply_2 (p : TBParams) (u : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlledVF p u x 2 =
      p.lambda1 * x 0 + p.lambda3 * x 1 -
        (p.lambda4 + u 1 + u 4 + u 7 + p.mu3 + p.sigma) * x 2 +
        p.lambda6 * x 3 + p.lambda7 * x 4 := by
  rw [tbControlledVF_def, PiLp.add_apply, sum_fin9_apply, sum_fin9, tbDriftVF_apply_2]
  simp only [PiLp.smul_apply, smul_eq_mul, tbControlDirections_apply_2]
  norm_num
  ring

/-- Third coordinate (`dT_t/dt`) of `tbControlledVF`. -/
@[simp, grind =]
theorem tbControlledVF_apply_3 (p : TBParams) (u : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlledVF p u x 3 =
      p.lambda4 * x 2 - (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) * x 3 := by
  rw [tbControlledVF_def, PiLp.add_apply, sum_fin9_apply, sum_fin9, tbDriftVF_apply_3]
  simp only [PiLp.smul_apply, smul_eq_mul, tbControlDirections_apply_3]
  norm_num
  ring

/-- Fourth coordinate (`dR/dt`) of `tbControlledVF`. -/
@[simp, grind =]
theorem tbControlledVF_apply_4 (p : TBParams) (u : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlledVF p u x 4 = p.lambda5 * x 3 - (p.lambda7 + p.mu5) * x 4 := by
  rw [tbControlledVF_def, PiLp.add_apply, sum_fin9_apply, tbDriftVF_apply_4]
  simp [PiLp.smul_apply]

/-- Setting all nine controls to zero reduces `tbControlledVF` to `tbUncontrolledVF`. -/
@[simp]
theorem tbControlledVF_zero (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbControlledVF p 0 x = tbUncontrolledVF p x := by
  rw [tbControlledVF_def, tbUncontrolledVF_def]
  simp

/-- Basic reproduction number `R_0 = lambda2 * b / ((lambda1 + mu1) * (lambda3 + mu2))`. -/
noncomputable def tbBasicReprodNum (p : TBParams) : ℝ :=
  p.lambda2 * p.b / ((p.lambda1 + p.mu1) * (p.lambda3 + p.mu2))

/-- Defining equality for `tbBasicReprodNum`. -/
theorem tbBasicReprodNum_def (p : TBParams) :
    tbBasicReprodNum p = p.lambda2 * p.b / ((p.lambda1 + p.mu1) * (p.lambda3 + p.mu2)) := by rfl

/-- Nonnegativity of `tbBasicReprodNum` under `TBParams.Nonneg`. -/
theorem tbBasicReprodNum_nonneg {p : TBParams} (hp : p.Nonneg) : 0 ≤ tbBasicReprodNum p := by
  rw [tbBasicReprodNum_def]
  exact div_nonneg (mul_nonneg hp.lambda2_nonneg hp.b_nonneg)
    (mul_nonneg (add_nonneg hp.lambda1_nonneg hp.mu1_nonneg)
      (add_nonneg hp.lambda3_nonneg hp.mu2_nonneg))

/-- Strict positivity of `tbBasicReprodNum` under `TBParams.StrictPos`. -/
theorem tbBasicReprodNum_pos {p : TBParams} (hp : p.StrictPos) : 0 < tbBasicReprodNum p := by
  rw [tbBasicReprodNum_def]
  exact div_pos (mul_pos hp.lambda2_pos hp.b_pos)
    (mul_pos (add_pos hp.lambda1_pos hp.mu1_pos) (add_pos hp.lambda3_pos hp.mu2_pos))

/-- The baseline basic reproduction number exceeds `1`. -/
theorem table2BasicReprodNum_gt_one : 1 < tbBasicReprodNum table2TBParams := by
  rw [tbBasicReprodNum_def]
  simp only [table2TBParams_lambda2, table2TBParams_b, table2TBParams_lambda1,
    table2TBParams_mu1, table2TBParams_lambda3, table2TBParams_mu2]
  norm_num

/-- Biologically feasible invariant region `{x ∈ ODE.nonnegOrthant (Fin 5) | ∑ i, x i ≤ b / ω}`. -/
def tbFeasibleRegion (p : TBParams) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | x ∈ ODE.nonnegOrthant (Fin 5) ∧ ∑ i, x i ≤ p.b / p.omega}

/-- Defining equality for `tbFeasibleRegion`. -/
theorem tbFeasibleRegion_def (p : TBParams) :
    tbFeasibleRegion p = {x | x ∈ ODE.nonnegOrthant (Fin 5) ∧ ∑ i, x i ≤ p.b / p.omega} := by
  rfl

/-- Coordinatewise membership characterization for `tbFeasibleRegion`. -/
@[grind =]
theorem mem_tbFeasibleRegion_iff {p : TBParams} {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ tbFeasibleRegion p ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ p.b / p.omega := by
  rw [tbFeasibleRegion_def]; rfl

/-- Every point of `tbFeasibleRegion p` lies in `ODE.nonnegOrthant (Fin 5)`. -/
theorem tbFeasibleRegion_subset_nonnegOrthant (p : TBParams) :
    tbFeasibleRegion p ⊆ ODE.nonnegOrthant (Fin 5) := fun _ hx ↦ by
  rw [mem_tbFeasibleRegion_iff] at hx
  exact hx.1

/-- The origin belongs to `tbFeasibleRegion p` whenever `p.Nonneg`. -/
theorem zero_mem_tbFeasibleRegion {p : TBParams} (hp : p.Nonneg) :
    (0 : EuclideanSpace ℝ (Fin 5)) ∈ tbFeasibleRegion p := by
  rw [mem_tbFeasibleRegion_iff]
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  simpa using div_nonneg hp.b_nonneg hp.omega_nonneg

/-- The scaled baseline initial state lies in `tbFeasibleRegion table2TBParams`. -/
theorem table2ScaledInitialState_mem_tbFeasibleRegion :
    table2ScaledInitialState ∈ tbFeasibleRegion table2TBParams := by
  rw [mem_tbFeasibleRegion_iff]
  refine ⟨table2ScaledInitialState_mem_nonnegOrthant, ?_⟩
  rw [Fin.sum_univ_five]
  simp only [table2ScaledInitialState_apply_0, table2ScaledInitialState_apply_1,
    table2ScaledInitialState_apply_2, table2ScaledInitialState_apply_3,
    table2ScaledInitialState_apply_4, table2TBParams_b, table2TBParams_omega]
  norm_num

end VectorFields

/-! ## Admissible Control Bounds and Objective Cost Functional -/

section ControlsAndCost

/-- Componentwise upper resource bounds `umax : Fin 9 → ℝ` for the nine intervention controls. -/
@[ext]
structure ControlBounds where
  /-- Upper bound on each control channel `k : Fin 9`. -/
  umax : Fin 9 → ℝ
  /-- Nonnegativity of every control upper bound. -/
  nonneg : ∀ k, 0 ≤ umax k

/-- Canonical unit upper-bound configuration `umax ≡ 1` on all nine control channels. -/
def unitControlBounds : ControlBounds where
  umax := fun _ ↦ 1
  nonneg := fun _ ↦ zero_le_one

/-- Defining equality for `unitControlBounds`. -/
theorem unitControlBounds_def :
    unitControlBounds = ⟨fun _ ↦ 1, fun _ ↦ zero_le_one⟩ := by rfl

/-- Coordinate value of `unitControlBounds.umax`. -/
@[simp]
theorem unitControlBounds_umax (k : Fin 9) : unitControlBounds.umax k = 1 := by rfl

/-- Admissible control box `{u : Fin 9 → ℝ | ∀ k, u k ∈ Set.Icc 0 (B.umax k)}`. -/
def admissibleControlSet (B : ControlBounds) : Set (Fin 9 → ℝ) :=
  {u | ∀ k, u k ∈ Set.Icc 0 (B.umax k)}

/-- Defining equality for `admissibleControlSet`. -/
theorem admissibleControlSet_def (B : ControlBounds) :
    admissibleControlSet B = {u | ∀ k, u k ∈ Set.Icc 0 (B.umax k)} := by rfl

/-- Coordinatewise membership characterization for `admissibleControlSet`. -/
@[grind =]
theorem mem_admissibleControlSet_iff {B : ControlBounds} {u : Fin 9 → ℝ} :
    u ∈ admissibleControlSet B ↔ ∀ k, 0 ≤ u k ∧ u k ≤ B.umax k := by
  rw [admissibleControlSet_def]; rfl

private theorem admissibleControlSet_eq_pi (B : ControlBounds) :
    admissibleControlSet B = Set.pi univ (fun k ↦ Icc 0 (B.umax k)) := by
  ext u
  simp [mem_admissibleControlSet_iff, Pi.le_def, forall_and]

/-- `admissibleControlSet B` is compact in `Fin 9 → ℝ`. -/
theorem isCompact_admissibleControlSet (B : ControlBounds) :
    IsCompact (admissibleControlSet B) := by
  rw [admissibleControlSet_eq_pi B]
  exact isCompact_univ_pi fun k ↦ isCompact_Icc (a := 0) (b := B.umax k)

/-- `admissibleControlSet B` is closed in `Fin 9 → ℝ`. -/
theorem isClosed_admissibleControlSet (B : ControlBounds) :
    IsClosed (admissibleControlSet B) :=
  (isCompact_admissibleControlSet B).isClosed

/-- `admissibleControlSet B` is convex in `Fin 9 → ℝ`. -/
theorem convex_admissibleControlSet (B : ControlBounds) :
    Convex ℝ (admissibleControlSet B) := by
  rw [admissibleControlSet_eq_pi]
  exact convex_pi fun k _ ↦ convex_Icc 0 (B.umax k)

/-- The zero control lies in `admissibleControlSet B`. -/
theorem zero_mem_admissibleControlSet (B : ControlBounds) :
    (0 : Fin 9 → ℝ) ∈ admissibleControlSet B := by
  rw [mem_admissibleControlSet_iff]
  exact fun k ↦ ⟨le_rfl, B.nonneg k⟩

/-- Positive objective weight constants `(A1, A2, A3)` for TPT, malnutrition, and diabetes
interventions. -/
@[ext]
structure CostWeights where
  /-- Cost weight for TPT intervention controls (`μ_{1T}, μ_{2T}, μ_{3T}`). -/
  A1 : ℝ
  /-- Cost weight for malnutrition intervention controls (`μ_{1M}, μ_{2M}, μ_{3M}`). -/
  A2 : ℝ
  /-- Cost weight for diabetes intervention controls (`μ_{1D}, μ_{2D}, μ_{3D}`). -/
  A3 : ℝ
  /-- Strict positivity of `A1`. -/
  A1_pos : 0 < A1
  /-- Strict positivity of `A2`. -/
  A2_pos : 0 < A2
  /-- Strict positivity of `A3`. -/
  A3_pos : 0 < A3

namespace CostWeights

/-- Objective weight associated with control index `k : Fin 9`: `A1` for `{0, 1, 2}`, `A2` for
`{3, 4, 5}`, and `A3` for `{6, 7, 8}`. -/
def weightAt (w : CostWeights) (k : Fin 9) : ℝ :=
  if k.val < 3 then w.A1 else if k.val < 6 then w.A2 else w.A3

/-- Defining equality for `CostWeights.weightAt`. -/
theorem weightAt_def (w : CostWeights) (k : Fin 9) :
    w.weightAt k = if k.val < 3 then w.A1 else if k.val < 6 then w.A2 else w.A3 := by rfl

/-- `CostWeights.weightAt` at index `0` equals `A1`. -/
@[simp] theorem weightAt_0 (w : CostWeights) : w.weightAt 0 = w.A1 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `1` equals `A1`. -/
@[simp] theorem weightAt_1 (w : CostWeights) : w.weightAt 1 = w.A1 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `2` equals `A1`. -/
@[simp] theorem weightAt_2 (w : CostWeights) : w.weightAt 2 = w.A1 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `3` equals `A2`. -/
@[simp] theorem weightAt_3 (w : CostWeights) : w.weightAt 3 = w.A2 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `4` equals `A2`. -/
@[simp] theorem weightAt_4 (w : CostWeights) : w.weightAt 4 = w.A2 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `5` equals `A2`. -/
@[simp] theorem weightAt_5 (w : CostWeights) : w.weightAt 5 = w.A2 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `6` equals `A3`. -/
@[simp] theorem weightAt_6 (w : CostWeights) : w.weightAt 6 = w.A3 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `7` equals `A3`. -/
@[simp] theorem weightAt_7 (w : CostWeights) : w.weightAt 7 = w.A3 := by simp [weightAt_def w]

/-- `CostWeights.weightAt` at index `8` equals `A3`. -/
@[simp] theorem weightAt_8 (w : CostWeights) : w.weightAt 8 = w.A3 := by simp [weightAt_def w]

/-- Every channel weight `w.weightAt k` is strictly positive. -/
theorem weightAt_pos (w : CostWeights) (k : Fin 9) : 0 < w.weightAt k := by
  rw [weightAt_def]
  split_ifs
  · exact w.A1_pos
  · exact w.A2_pos
  · exact w.A3_pos

end CostWeights

/-- Baseline numerical cost weights `A1 = 55`, `A2 = 30`, `A3 = 100`. -/
def table2CostWeights : CostWeights where
  A1 := 55
  A2 := 30
  A3 := 100
  A1_pos := by norm_num
  A2_pos := by norm_num
  A3_pos := by norm_num

/-- Defining equality for `table2CostWeights`. -/
theorem table2CostWeights_def :
    table2CostWeights =
      { A1 := 55
        A2 := 30
        A3 := 100
        A1_pos := by norm_num
        A2_pos := by norm_num
        A3_pos := by norm_num } := by rfl

/-- Value of `table2CostWeights.A1`. -/
@[simp] theorem table2CostWeights_A1 : table2CostWeights.A1 = 55 := by rfl

/-- Value of `table2CostWeights.A2`. -/
@[simp] theorem table2CostWeights_A2 : table2CostWeights.A2 = 30 := by rfl

/-- Value of `table2CostWeights.A3`. -/
@[simp] theorem table2CostWeights_A3 : table2CostWeights.A3 = 100 := by rfl

/-- Running-cost Lagrangian combining weighted quadratic intervention effort and total infected
population `x 1 + x 2 + x 3` (`T_l + T_d + T_t`). -/
def tbLagrangian (w : CostWeights) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) : ℝ :=
  w.A1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
  w.A2 * (u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) +
  w.A3 * (u 6 ^ 2 + u 7 ^ 2 + u 8 ^ 2) +
  (x 1 + x 2 + x 3)

/-- Curried defining equality for `tbLagrangian`. -/
theorem tbLagrangian_def (w : CostWeights) :
    tbLagrangian w = fun x u ↦
      w.A1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
      w.A2 * (u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) +
      w.A3 * (u 6 ^ 2 + u 7 ^ 2 + u 8 ^ 2) +
      (x 1 + x 2 + x 3) := by rfl

/-- Pointwise evaluation formula for `tbLagrangian`. -/
@[grind =]
theorem tbLagrangian_apply (w : CostWeights) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    tbLagrangian w x u =
      w.A1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
      w.A2 * (u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) +
      w.A3 * (u 6 ^ 2 + u 7 ^ 2 + u 8 ^ 2) +
      (x 1 + x 2 + x 3) := by rfl

/-- Equivalent `Fin 9`-sum expression for `tbLagrangian` via `CostWeights.weightAt`. -/
theorem tbLagrangian_eq_sum (w : CostWeights) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    tbLagrangian w x u = (∑ k : Fin 9, w.weightAt k * u k ^ 2) + (x 1 + x 2 + x 3) := by
  rw [tbLagrangian_apply w, sum_fin9]
  simp only [CostWeights.weightAt_0 w, CostWeights.weightAt_1 w, CostWeights.weightAt_2 w,
    CostWeights.weightAt_3 w, CostWeights.weightAt_4 w, CostWeights.weightAt_5 w,
    CostWeights.weightAt_6 w, CostWeights.weightAt_7 w, CostWeights.weightAt_8 w]
  ring

/-- Objective cost functional `∫ t in 0..T, tbLagrangian w (x t) (u t)` over `[0, T]`. -/
noncomputable def tbCostFunctional (w : CostWeights) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) (u : ℝ → Fin 9 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, tbLagrangian w (x t) (u t)

/-- Curried defining equality for `tbCostFunctional`. -/
theorem tbCostFunctional_def (w : CostWeights) (T : ℝ) :
    tbCostFunctional w T = fun x u ↦ ∫ t in (0 : ℝ)..T, tbLagrangian w (x t) (u t) := by rfl

/-- Evaluation formula for `tbCostFunctional`. -/
@[grind =]
theorem tbCostFunctional_apply (w : CostWeights) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) (u : ℝ → Fin 9 → ℝ) :
    tbCostFunctional w T x u = ∫ t in (0 : ℝ)..T, tbLagrangian w (x t) (u t) := by rfl

/-- The four open quadrants of the cost-effectiveness analysis (CEA) plane, with incremental
effectiveness on the horizontal East-West axis and incremental cost on the vertical
North-South axis. -/
inductive CEAQuadrant
  | NE
  | NW
  | SW
  | SE
  deriving DecidableEq, Repr

/-- The seven tuberculosis intervention strategies evaluated in the 2025 cost-effectiveness
analysis, listed in ascending order of cases averted. -/
inductive TBStrategy
  | D
  | TPT
  | TPT_D
  | MN
  | MN_D
  | TPT_MN
  | TPT_MN_D
  deriving DecidableEq, Repr

end ControlsAndCost

attribute [nolint defsWithUnderscore]
  TBParams.lambda1 TBParams.lambda2 TBParams.lambda3 TBParams.lambda4 TBParams.lambda5
  TBParams.lambda6 TBParams.lambda7 TBParams.b TBParams.sigma TBParams.mu1 TBParams.mu2
  TBParams.mu3 TBParams.mu4 TBParams.mu5 TBParams.omega
  table2TBParams table2ScaledInitialState table2InitialState
  tbDriftVF tbUncontrolledVF tbControlDirections tbControlledVF tbBasicReprodNum tbFeasibleRegion
  ControlBounds.umax unitControlBounds admissibleControlSet
  CostWeights.A1 CostWeights.A2 CostWeights.A3 CostWeights.weightAt
  table2CostWeights tbLagrangian tbCostFunctional
  instDecidableEqCEAQuadrant instReprCEAQuadrant instReprCEAQuadrant.repr
  instDecidableEqTBStrategy instReprTBStrategy instReprTBStrategy.repr

end Papers.arxiv_2405_16500
