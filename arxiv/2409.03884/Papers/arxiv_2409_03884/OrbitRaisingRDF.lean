module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Jawaharlal Ayyanathan, Ehsan
   Taheri, "Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control
   Problems", arXiv:2409.03884, https://arxiv.org/abs/2409.03884. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03884.TriggerFactors
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Time-Triggered Orbit-Raising Reduced Desensitization Formulation

Formalization under standard Lean axioms of Section 4 (`\label{sec:orbraisrdf}`, lines
193–212) and the orbit-raising problem setup of Section 5.3 of Praveen Jawaharlal Ayyanathan
and Ehsan Taheri, *"Time-Triggered Reduced Desensitization Formulation For Solving Optimal
Control Problems"* (`arXiv:2409.03884`):

- **Spacecraft mass profiles and planar polar state dynamics (`\eqref{eq:OR_eq}`)**:
  linear mass profile `orbitMass` (`m_0 + \dot{m}(t - t_0)`), depleted mass profile
  `absOrbitMass` (`m_0 - |\dot{m}| t`), their reconciliation (`orbitMass_eq_absOrbitMass`),
  polar state embedding `orbitRaisingVec`, radial and transverse acceleration fields
  `radialVelRhs`, `transVelRhs`, vector field `orbitRaisingRhs`, and admissible trajectory
  predicate `IsOrbitRaisingTrajectory`.
- **Hamiltonian and thrust costate equation (`\eqref{eq:OR_CT}`)**:
  `orbitRaisingHamiltonian`, exact thrust derivative `hasDerivAt_orbitRaisingHamiltonian_thrust`,
  thrust costate RHS `orbitRaisingThrustCostateRhs`, unit-velocity-costate identity
  `neg_deriv_orbitRaisingHamiltonian_thrust_eq`, and closed-form constant-steering solutions
  (`orbitRaisingThrustCostateConst`, `orbitRaisingThrustCostateConst_terminal`,
  `hasDerivAt_orbitRaisingThrustCostateConst`,
  `hasDerivAt_orbitRaisingThrustCostateConst_zero_mDot`).
- **Exact physical balance laws along `\eqref{eq:OR_eq}`**:
  time derivatives of `specificAngularMomentum` (`hasDerivAt_specificAngularMomentum`) and
  `specificMechanicalEnergy` (`hasDerivAt_specificMechanicalEnergy`), plus zero-thrust
  conservation laws.
- **Time-triggered desensitized cost functional and circular-orbit boundary residual
  (`\eqref{eq:bcor}`)**:
  `orbitRaisingDesensitizedCost`, sharp-smoothing window convergence
  `tendsto_orbitRaisingDesensitizedCost`, and terminal boundary residual
  `orbitRaisingResidual` (`orbitRaisingResidual_eq_zero_iff`).
- **Concrete non-vacuity and Picard–Lindelöf local ODE existence**:
  unpowered circular-orbit witness (`circularOrbit_isOrbitRaisingTrajectory`), active-thrust
  radial-hover trajectory and costate witness (`radialThrustHover_isOrbitRaisingTrajectory`),
  and local existence of solutions to `\eqref{eq:OR_eq}` from the benchmark initial state
  (`exists_local_orbitRaising_solution_at_benchmark_init`).

## Main declarations

- `orbitMass`, `absOrbitMass`, `orbitMass_eq_absOrbitMass`
- `orbitRaisingVec`, `radialVelRhs`, `transVelRhs`, `orbitRaisingRhs`,
  `IsOrbitRaisingTrajectory`
- `orbitRaisingHamiltonian`, `hasDerivAt_orbitRaisingHamiltonian_thrust`,
  `orbitRaisingThrustCostateRhs`, `neg_deriv_orbitRaisingHamiltonian_thrust_eq`,
  `orbitRaisingThrustCostateConst`, `orbitRaisingThrustCostateConst_terminal`,
  `hasDerivAt_orbitRaisingThrustCostateConst`,
  `hasDerivAt_orbitRaisingThrustCostateConst_zero_mDot`
- `specificAngularMomentum`, `hasDerivAt_specificAngularMomentum`,
  `specificMechanicalEnergy`, `hasDerivAt_specificMechanicalEnergy`,
  `specificAngularMomentum_const_of_zero_thrust`,
  `specificMechanicalEnergy_const_of_zero_thrust`
- `orbitRaisingDesensitizedCost`, `tendsto_orbitRaisingDesensitizedCost`,
  `orbitRaisingResidual`, `orbitRaisingResidual_eq_zero_iff`
- `circularOrbit_isOrbitRaisingTrajectory`, `radialThrustHover_isOrbitRaisingTrajectory`,
  `exists_local_orbitRaising_solution`, `exists_local_orbitRaising_solution_at_benchmark_init`

## Source correspondence

- `MainAASCO.tex`, Section 4 (`\label{sec:orbraisrdf}`, lines
  193–212), Equations `\eqref{eq:OR_eq}`–`\eqref{eq:bcor}`, and Section 5.3 (lines 331–332).

## Formalization Notes

None in Section 4; the time-triggered window factor `windowTrigger`
imported from `TriggerFactors` incorporates the sign correction to the second trigger factor.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_03884

/-! ### 1. Spacecraft mass profiles and planar polar state dynamics -/

section PlanarPolarDynamics

/-- Linear spacecraft mass profile `m(t) = m₀ + \dot{m}(t - t₀)`. -/
def orbitMass (m₀ mDot t₀ t : ℝ) : ℝ := m₀ + mDot * (t - t₀)

/-- Definitional unfolding of `orbitMass`. -/
lemma orbitMass_def (m₀ mDot t₀ t : ℝ) :
    orbitMass m₀ mDot t₀ t = m₀ + mDot * (t - t₀) := rfl

/-- Pointwise evaluation of `orbitMass`. -/
@[simp, grind =]
lemma orbitMass_apply (m₀ mDot t₀ t : ℝ) :
    orbitMass m₀ mDot t₀ t = m₀ + mDot * (t - t₀) := rfl

/-- Depleted spacecraft mass profile `m(t) = m₀ - |\dot{m}| t` anchored at `t₀ = 0`. -/
def absOrbitMass (m₀ absMDot t : ℝ) : ℝ := m₀ - absMDot * t

/-- Definitional unfolding of `absOrbitMass`. -/
lemma absOrbitMass_def (m₀ absMDot t : ℝ) :
    absOrbitMass m₀ absMDot t = m₀ - absMDot * t := rfl

/-- Pointwise evaluation of `absOrbitMass`. -/
@[simp, grind =]
lemma absOrbitMass_apply (m₀ absMDot t : ℝ) :
    absOrbitMass m₀ absMDot t = m₀ - absMDot * t := rfl

/-- Reconciliation of the two spacecraft mass denominator forms for nonpositive mass-flow rate
`\dot{m} ≤ 0` and initial time `t₀ = 0`: `m₀ + \dot{m}(t - 0) = m₀ - |\dot{m}| t`. -/
theorem orbitMass_eq_absOrbitMass {m₀ mDot t : ℝ} (hmDot : mDot ≤ 0) :
    orbitMass m₀ mDot 0 t = absOrbitMass m₀ |mDot| t := by
  rw [orbitMass_apply, absOrbitMass_apply, abs_of_nonpos hmDot]
  ring

private lemma hasDerivAt_orbitMass (m₀ mDot t₀ t : ℝ) :
    HasDerivAt (orbitMass m₀ mDot t₀) mDot t := by
  have hd := (hasDerivAt_const t m₀).add (((hasDerivAt_id t).sub_const t₀).const_mul mDot)
  refine hd.congr_deriv ?_
  ring

/-- Planar polar state vector `(r, u, v)` embedded in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def orbitRaisingVec (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r, u, v]

/-- Definitional unfolding of `orbitRaisingVec`. -/
lemma orbitRaisingVec_def (r u v : ℝ) :
    orbitRaisingVec r u v = WithLp.toLp 2 ![r, u, v] := rfl

/-- Pointwise evaluation of `orbitRaisingVec`. -/
@[simp, grind =]
lemma orbitRaisingVec_apply (r u v : ℝ) :
    orbitRaisingVec r u v = WithLp.toLp 2 ![r, u, v] := rfl

private lemma hasDerivAt_orbitRaisingVec {r u v : ℝ → ℝ} {dr du dv t : ℝ}
    (hr : HasDerivAt r dr t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ orbitRaisingVec (r s) (u s) (v s)) (orbitRaisingVec dr du dv) t := by
  have hi : ∀ i : Fin 3, HasDerivAt (fun s ↦ ![r s, u s, v s] i) (![dr, du, dv] i) t := by
    intro i
    fin_cases i
    · exact hr
    · exact hu
    · exact hv
  have hpi := hasFDerivAt_pi.mpr fun i ↦ (hi i).hasFDerivAt
  have hcomp :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
      t hpi).hasDerivAt
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ext i
  fin_cases i <;> simp

/-- Radial acceleration right-hand side
`\dot{u} = v² / r - \mu / r² + (T / (m₀ + \dot{m}(t - t₀))) \sin \phi`. -/
noncomputable def radialVelRhs (μ T m₀ mDot t₀ r v φ t : ℝ) : ℝ :=
  v ^ 2 / r - μ / r ^ 2 + (T / orbitMass m₀ mDot t₀ t) * Real.sin φ

/-- Definitional unfolding of `radialVelRhs`. -/
lemma radialVelRhs_def (μ T m₀ mDot t₀ r v φ t : ℝ) :
    radialVelRhs μ T m₀ mDot t₀ r v φ t =
      v ^ 2 / r - μ / r ^ 2 + (T / orbitMass m₀ mDot t₀ t) * Real.sin φ := rfl

/-- Pointwise evaluation of `radialVelRhs`. -/
@[simp, grind =]
lemma radialVelRhs_apply (μ T m₀ mDot t₀ r v φ t : ℝ) :
    radialVelRhs μ T m₀ mDot t₀ r v φ t =
      v ^ 2 / r - μ / r ^ 2 + (T / orbitMass m₀ mDot t₀ t) * Real.sin φ := rfl

/-- Transverse acceleration right-hand side
`\dot{v} = -(u v) / r + (T / (m₀ + \dot{m}(t - t₀))) \cos \phi`. -/
noncomputable def transVelRhs (T m₀ mDot t₀ r u v φ t : ℝ) : ℝ :=
  -(u * v) / r + (T / orbitMass m₀ mDot t₀ t) * Real.cos φ

/-- Definitional unfolding of `transVelRhs`. -/
lemma transVelRhs_def (T m₀ mDot t₀ r u v φ t : ℝ) :
    transVelRhs T m₀ mDot t₀ r u v φ t =
      -(u * v) / r + (T / orbitMass m₀ mDot t₀ t) * Real.cos φ := rfl

/-- Pointwise evaluation of `transVelRhs`. -/
@[simp, grind =]
lemma transVelRhs_apply (T m₀ mDot t₀ r u v φ t : ℝ) :
    transVelRhs T m₀ mDot t₀ r u v φ t =
      -(u * v) / r + (T / orbitMass m₀ mDot t₀ t) * Real.cos φ := rfl

/-- Vector-field right-hand side of the planar orbit-raising equations of motion on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def orbitRaisingRhs
    (μ T m₀ mDot t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  orbitRaisingVec (x 1)
    (radialVelRhs μ T m₀ mDot t₀ (x 0) (x 2) φ t)
    (transVelRhs T m₀ mDot t₀ (x 0) (x 1) (x 2) φ t)

/-- Definitional unfolding of `orbitRaisingRhs`. -/
lemma orbitRaisingRhs_def
    (μ T m₀ mDot t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ t : ℝ) :
    orbitRaisingRhs μ T m₀ mDot t₀ x φ t =
      orbitRaisingVec (x 1)
        (radialVelRhs μ T m₀ mDot t₀ (x 0) (x 2) φ t)
        (transVelRhs T m₀ mDot t₀ (x 0) (x 1) (x 2) φ t) := rfl

/-- Pointwise evaluation of `orbitRaisingRhs`. -/
@[simp, grind =]
lemma orbitRaisingRhs_apply
    (μ T m₀ mDot t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (φ t : ℝ) :
    orbitRaisingRhs μ T m₀ mDot t₀ x φ t =
      orbitRaisingVec (x 1)
        (radialVelRhs μ T m₀ mDot t₀ (x 0) (x 2) φ t)
        (transVelRhs T m₀ mDot t₀ (x 0) (x 1) (x 2) φ t) := rfl

/-- Admissible planar orbit-raising trajectory `(r, u, v)` under thrust steering angle `\phi` on
`[t₀, t_f]`: positive radius `r(t) > 0`, positive mass `m(t) > 0`, exact ODE satisfaction on
`[t₀, t_f]`, and initial state `(r(t₀), u(t₀), v(t₀)) = (r₀, 0, v₀)`. -/
def IsOrbitRaisingTrajectory
    (μ T m₀ mDot t₀ tf r₀ v₀ : ℝ) (r u v φ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc t₀ tf, 0 < r t) ∧
    (∀ t ∈ Set.Icc t₀ tf, 0 < orbitMass m₀ mDot t₀ t) ∧
    (∀ t ∈ Set.Icc t₀ tf,
      HasDerivAt r (u t) t ∧
        HasDerivAt u (radialVelRhs μ T m₀ mDot t₀ (r t) (v t) (φ t) t) t ∧
        HasDerivAt v (transVelRhs T m₀ mDot t₀ (r t) (u t) (v t) (φ t) t) t) ∧
    r t₀ = r₀ ∧ u t₀ = 0 ∧ v t₀ = v₀

/-- Definitional unfolding of `IsOrbitRaisingTrajectory`. -/
lemma isOrbitRaisingTrajectory_def
    (μ T m₀ mDot t₀ tf r₀ v₀ : ℝ) (r u v φ : ℝ → ℝ) :
    IsOrbitRaisingTrajectory μ T m₀ mDot t₀ tf r₀ v₀ r u v φ =
      ((∀ t ∈ Set.Icc t₀ tf, 0 < r t) ∧
        (∀ t ∈ Set.Icc t₀ tf, 0 < orbitMass m₀ mDot t₀ t) ∧
        (∀ t ∈ Set.Icc t₀ tf,
          HasDerivAt r (u t) t ∧
            HasDerivAt u (radialVelRhs μ T m₀ mDot t₀ (r t) (v t) (φ t) t) t ∧
            HasDerivAt v (transVelRhs T m₀ mDot t₀ (r t) (u t) (v t) (φ t) t) t) ∧
        r t₀ = r₀ ∧ u t₀ = 0 ∧ v t₀ = v₀) := rfl

/-- Unfolding equivalence for `IsOrbitRaisingTrajectory`. -/
@[simp, grind =]
lemma isOrbitRaisingTrajectory_iff
    {μ T m₀ mDot t₀ tf r₀ v₀ : ℝ} {r u v φ : ℝ → ℝ} :
    IsOrbitRaisingTrajectory μ T m₀ mDot t₀ tf r₀ v₀ r u v φ ↔
      (∀ t ∈ Set.Icc t₀ tf, 0 < r t) ∧
        (∀ t ∈ Set.Icc t₀ tf, 0 < orbitMass m₀ mDot t₀ t) ∧
        (∀ t ∈ Set.Icc t₀ tf,
          HasDerivAt r (u t) t ∧
            HasDerivAt u (radialVelRhs μ T m₀ mDot t₀ (r t) (v t) (φ t) t) t ∧
            HasDerivAt v (transVelRhs T m₀ mDot t₀ (r t) (u t) (v t) (φ t) t) t) ∧
        r t₀ = r₀ ∧ u t₀ = 0 ∧ v t₀ = v₀ := Iff.rfl

/-- Any `IsOrbitRaisingTrajectory` solves the `EuclideanSpace ℝ (Fin 3)` vector ODE
`\dot{x} = \mathrm{orbitRaisingRhs}(x, \phi, t)` at every `t ∈ [t₀, t_f]`. -/
theorem hasDerivAt_orbitRaisingVec_of_isOrbitRaisingTrajectory
    {μ T m₀ mDot t₀ tf r₀ v₀ : ℝ} {r u v φ : ℝ → ℝ}
    (htraj : IsOrbitRaisingTrajectory μ T m₀ mDot t₀ tf r₀ v₀ r u v φ)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    HasDerivAt (fun s ↦ orbitRaisingVec (r s) (u s) (v s))
      (orbitRaisingRhs μ T m₀ mDot t₀ (orbitRaisingVec (r t) (u t) (v t)) (φ t) t) t := by
  obtain ⟨hr, hu, hv⟩ := (isOrbitRaisingTrajectory_iff.mp htraj).2.2.1 t ht
  simpa [orbitRaisingRhs_apply] using hasDerivAt_orbitRaisingVec hr hu hv

end PlanarPolarDynamics

/-! ### 2. Orbit-raising Hamiltonian and thrust costate ODE -/

section HamiltonianAndThrustCostate

/-- Optimal control Hamiltonian
`H = \lambda_r u + \lambda_u \dot{u} + \lambda_v \dot{v}` for the planar orbit-raising
problem. -/
noncomputable def orbitRaisingHamiltonian
    (μ T m₀ mDot t₀ r u v lamR lamU lamV φ t : ℝ) : ℝ :=
  lamR * u +
    lamU * radialVelRhs μ T m₀ mDot t₀ r v φ t +
    lamV * transVelRhs T m₀ mDot t₀ r u v φ t

/-- Definitional unfolding of `orbitRaisingHamiltonian`. -/
lemma orbitRaisingHamiltonian_def
    (μ T m₀ mDot t₀ r u v lamR lamU lamV φ t : ℝ) :
    orbitRaisingHamiltonian μ T m₀ mDot t₀ r u v lamR lamU lamV φ t =
      lamR * u +
        lamU * radialVelRhs μ T m₀ mDot t₀ r v φ t +
        lamV * transVelRhs T m₀ mDot t₀ r u v φ t := rfl

/-- Pointwise evaluation of `orbitRaisingHamiltonian`. -/
@[simp, grind =]
lemma orbitRaisingHamiltonian_apply
    (μ T m₀ mDot t₀ r u v lamR lamU lamV φ t : ℝ) :
    orbitRaisingHamiltonian μ T m₀ mDot t₀ r u v lamR lamU lamV φ t =
      lamR * u +
        lamU * radialVelRhs μ T m₀ mDot t₀ r v φ t +
        lamV * transVelRhs T m₀ mDot t₀ r u v φ t := rfl

/-- Exact partial derivative of the orbit-raising Hamiltonian with respect to thrust `T`:
`\partial H / \partial T = (\lambda_u \sin \phi + \lambda_v \cos \phi) / m(t)`. -/
theorem hasDerivAt_orbitRaisingHamiltonian_thrust
    (μ T m₀ mDot t₀ r u v lamR lamU lamV φ t : ℝ) :
    HasDerivAt
      (fun T' ↦ orbitRaisingHamiltonian μ T' m₀ mDot t₀ r u v lamR lamU lamV φ t)
      ((lamU * Real.sin φ + lamV * Real.cos φ) / orbitMass m₀ mDot t₀ t) T := by
  set m : ℝ := orbitMass m₀ mDot t₀ t
  have h1 : HasDerivAt (fun T' : ℝ ↦ lamU * ((T' / m) * Real.sin φ))
      (lamU * ((1 / m) * Real.sin φ)) T :=
    (((hasDerivAt_id T).div_const m).mul_const (Real.sin φ)).const_mul lamU
  have h2 : HasDerivAt (fun T' : ℝ ↦ lamV * ((T' / m) * Real.cos φ))
      (lamV * ((1 / m) * Real.cos φ)) T :=
    (((hasDerivAt_id T).div_const m).mul_const (Real.cos φ)).const_mul lamV
  have hd :=
    ((hasDerivAt_const T (lamR * u + lamU * (v ^ 2 / r - μ / r ^ 2) +
      lamV * (-(u * v) / r))).add h1).add h2
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun T' ↦ ?_)).congr_deriv ?_
  · simp only [orbitRaisingHamiltonian_apply, radialVelRhs_apply, transVelRhs_apply, Pi.add_apply]
    ring
  · ring

/-- Right-hand side of the Reduced Desensitization Formulation thrust costate equation:
`\dot{\lambda}_T = -((\sin \phi + \cos \phi) / (m₀ + \dot{m}(t - t₀)))`. -/
noncomputable def orbitRaisingThrustCostateRhs (m₀ mDot t₀ φ t : ℝ) : ℝ :=
  -((Real.sin φ + Real.cos φ) / orbitMass m₀ mDot t₀ t)

/-- Definitional unfolding of `orbitRaisingThrustCostateRhs`. -/
lemma orbitRaisingThrustCostateRhs_def (m₀ mDot t₀ φ t : ℝ) :
    orbitRaisingThrustCostateRhs m₀ mDot t₀ φ t =
      -((Real.sin φ + Real.cos φ) / orbitMass m₀ mDot t₀ t) := rfl

/-- Pointwise evaluation of `orbitRaisingThrustCostateRhs`. -/
@[simp, grind =]
lemma orbitRaisingThrustCostateRhs_apply (m₀ mDot t₀ φ t : ℝ) :
    orbitRaisingThrustCostateRhs m₀ mDot t₀ φ t =
      -((Real.sin φ + Real.cos φ) / orbitMass m₀ mDot t₀ t) := rfl

/-- When the velocity costates are set to unit constants `\lambda_u = 1` and `\lambda_v = 1`,
`-\partial H / \partial T` coincides with `orbitRaisingThrustCostateRhs`. -/
theorem neg_deriv_orbitRaisingHamiltonian_thrust_eq
    {m₀ mDot t₀ lamU lamV φ t : ℝ} (hU : lamU = 1) (hV : lamV = 1) :
    -((lamU * Real.sin φ + lamV * Real.cos φ) / orbitMass m₀ mDot t₀ t) =
      orbitRaisingThrustCostateRhs m₀ mDot t₀ φ t := by
  rw [hU, hV, orbitRaisingThrustCostateRhs_apply, one_mul, one_mul]

/-- Closed-form thrust costate trajectory for constant steering `\phi(t) \equiv \phi₀` and
nonzero mass-flow rate `\dot{m} \neq 0` satisfying `\lambda_T(t_f) = 0`:
`\lambda_T(t) = ((\sin \phi₀ + \cos \phi₀) / \dot{m}) \ln(m(t_f) / m(t))`. -/
noncomputable def orbitRaisingThrustCostateConst (m₀ mDot t₀ tf φ₀ t : ℝ) : ℝ :=
  ((Real.sin φ₀ + Real.cos φ₀) / mDot) *
    Real.log (orbitMass m₀ mDot t₀ tf / orbitMass m₀ mDot t₀ t)

/-- Definitional unfolding of `orbitRaisingThrustCostateConst`. -/
lemma orbitRaisingThrustCostateConst_def (m₀ mDot t₀ tf φ₀ t : ℝ) :
    orbitRaisingThrustCostateConst m₀ mDot t₀ tf φ₀ t =
      ((Real.sin φ₀ + Real.cos φ₀) / mDot) *
        Real.log (orbitMass m₀ mDot t₀ tf / orbitMass m₀ mDot t₀ t) := rfl

/-- Pointwise evaluation of `orbitRaisingThrustCostateConst`. -/
@[simp, grind =]
lemma orbitRaisingThrustCostateConst_apply (m₀ mDot t₀ tf φ₀ t : ℝ) :
    orbitRaisingThrustCostateConst m₀ mDot t₀ tf φ₀ t =
      ((Real.sin φ₀ + Real.cos φ₀) / mDot) *
        Real.log (orbitMass m₀ mDot t₀ tf / orbitMass m₀ mDot t₀ t) := rfl

/-- Terminal transversality condition `\lambda_T(t_f) = 0` for
`orbitRaisingThrustCostateConst` whenever `m(t_f) \neq 0`. -/
theorem orbitRaisingThrustCostateConst_terminal
    {m₀ mDot t₀ tf φ₀ : ℝ} (hm : orbitMass m₀ mDot t₀ tf ≠ 0) :
    orbitRaisingThrustCostateConst m₀ mDot t₀ tf φ₀ tf = 0 := by
  rw [orbitRaisingThrustCostateConst_apply, div_self hm, Real.log_one, mul_zero]

/-- Exact time derivative of `orbitRaisingThrustCostateConst`: for `\dot{m} \neq 0`, `m(t) > 0`,
and `m(t_f) > 0`, `orbitRaisingThrustCostateConst` solves the thrust costate differential
equation with constant steering `\phi₀`. -/
theorem hasDerivAt_orbitRaisingThrustCostateConst
    {m₀ mDot t₀ tf φ₀ t : ℝ} (hmDot : mDot ≠ 0)
    (hmt : 0 < orbitMass m₀ mDot t₀ t) (hmtf : 0 < orbitMass m₀ mDot t₀ tf) :
    HasDerivAt (orbitRaisingThrustCostateConst m₀ mDot t₀ tf φ₀)
      (orbitRaisingThrustCostateRhs m₀ mDot t₀ φ₀ t) t := by
  have hinv : HasDerivAt
      (fun s ↦ (orbitMass m₀ mDot t₀ s)⁻¹)
      (-mDot / orbitMass m₀ mDot t₀ t ^ 2) t :=
    (hasDerivAt_orbitMass m₀ mDot t₀ t).inv hmt.ne'
  have hdiv : HasDerivAt
      (fun s ↦ orbitMass m₀ mDot t₀ tf / orbitMass m₀ mDot t₀ s)
      (orbitMass m₀ mDot t₀ tf * (-mDot / orbitMass m₀ mDot t₀ t ^ 2)) t := by
    simpa [div_eq_mul_inv] using hinv.const_mul (orbitMass m₀ mDot t₀ tf)
  have hlog : HasDerivAt
      (fun s ↦ Real.log (orbitMass m₀ mDot t₀ tf / orbitMass m₀ mDot t₀ s))
      ((orbitMass m₀ mDot t₀ tf * (-mDot / orbitMass m₀ mDot t₀ t ^ 2)) /
        (orbitMass m₀ mDot t₀ tf / orbitMass m₀ mDot t₀ t)) t :=
    hdiv.log (div_pos hmtf hmt).ne'
  have hd := hlog.const_mul ((Real.sin φ₀ + Real.cos φ₀) / mDot)
  have hfn :
      orbitRaisingThrustCostateConst m₀ mDot t₀ tf φ₀ =
        fun s ↦ ((Real.sin φ₀ + Real.cos φ₀) / mDot) *
          Real.log (orbitMass m₀ mDot t₀ tf / orbitMass m₀ mDot t₀ s) := rfl
  rw [hfn]
  refine hd.congr_deriv ?_
  rw [orbitRaisingThrustCostateRhs_apply]
  have hmt_ne : orbitMass m₀ mDot t₀ t ≠ 0 := hmt.ne'
  have hmtf_ne : orbitMass m₀ mDot t₀ tf ≠ 0 := hmtf.ne'
  field_simp [hmDot, hmt_ne, hmtf_ne]

/-- Constant-mass (`\dot{m} = 0`, `m₀ \neq 0`) closed-form solution of the thrust costate
differential equation with constant steering `\phi₀`:
`t \mapsto ((\sin \phi₀ + \cos \phi₀) / m₀)(t_f - t)` vanishes at `t_f` and satisfies the thrust
costate ODE everywhere. -/
theorem hasDerivAt_orbitRaisingThrustCostateConst_zero_mDot
    {m₀ mDot t₀ tf φ₀ : ℝ} (hmDot : mDot = 0) (hm₀ : m₀ ≠ 0) :
    orbitMass m₀ mDot t₀ tf ≠ 0 ∧
      ((Real.sin φ₀ + Real.cos φ₀) / m₀) * (tf - tf) = 0 ∧
      ∀ t : ℝ, HasDerivAt
        (fun s ↦ ((Real.sin φ₀ + Real.cos φ₀) / m₀) * (tf - s))
        (orbitRaisingThrustCostateRhs m₀ mDot t₀ φ₀ t) t := by
  refine ⟨?_, ?_, fun t ↦ ?_⟩
  · simpa [orbitMass_apply, hmDot] using hm₀
  · ring
  · have hd := ((hasDerivAt_id t).const_sub tf).const_mul ((Real.sin φ₀ + Real.cos φ₀) / m₀)
    refine hd.congr_deriv ?_
    rw [orbitRaisingThrustCostateRhs_apply, orbitMass_apply, hmDot]
    ring

end HamiltonianAndThrustCostate

/-! ### 3. Exact physical balance laws along the planar polar equations of motion -/

section PhysicalBalanceLaws

/-- Specific angular momentum `h = r v` in planar polar coordinates. -/
def specificAngularMomentum (r v : ℝ) : ℝ := r * v

/-- Definitional unfolding of `specificAngularMomentum`. -/
lemma specificAngularMomentum_def (r v : ℝ) :
    specificAngularMomentum r v = r * v := rfl

/-- Pointwise evaluation of `specificAngularMomentum`. -/
@[simp, grind =]
lemma specificAngularMomentum_apply (r v : ℝ) :
    specificAngularMomentum r v = r * v := rfl

/-- Exact specific angular momentum balance along `\dot{r} = u` and
`\dot{v} = -(u v) / r + (T / m(t)) \cos \phi` when `r(t) \neq 0`:
`\frac{d}{dt}(r v) = (T r / m(t)) \cos \phi`. -/
theorem hasDerivAt_specificAngularMomentum
    {T m₀ mDot t₀ : ℝ} {r u v φ : ℝ → ℝ} {t : ℝ}
    (hr_ne : r t ≠ 0)
    (hr : HasDerivAt r (u t) t)
    (hv : HasDerivAt v (transVelRhs T m₀ mDot t₀ (r t) (u t) (v t) (φ t) t) t) :
    HasDerivAt (fun s ↦ specificAngularMomentum (r s) (v s))
      ((T * r t / orbitMass m₀ mDot t₀ t) * Real.cos (φ t)) t := by
  have hd := hr.mul hv
  have hfn : (fun s ↦ specificAngularMomentum (r s) (v s)) = fun s ↦ r s * v s := rfl
  rw [hfn]
  refine hd.congr_deriv ?_
  rw [transVelRhs_apply]
  have hcancel : r t * (-(u t * v t) / r t) = -(u t * v t) := by
    rw [mul_div_cancel₀ _ hr_ne]
  calc
    u t * v t + r t * (-(u t * v t) / r t + (T / orbitMass m₀ mDot t₀ t) * Real.cos (φ t))
      = u t * v t + r t * (-(u t * v t) / r t) +
          r t * ((T / orbitMass m₀ mDot t₀ t) * Real.cos (φ t)) := by ring
    _ = u t * v t + -(u t * v t) +
          r t * ((T / orbitMass m₀ mDot t₀ t) * Real.cos (φ t)) := by rw [hcancel]
    _ = (T * r t / orbitMass m₀ mDot t₀ t) * Real.cos (φ t) := by ring

/-- Specific mechanical energy `\varepsilon = (u² + v²) / 2 - \mu / r` in planar polar
coordinates. -/
noncomputable def specificMechanicalEnergy (μ r u v : ℝ) : ℝ :=
  (u ^ 2 + v ^ 2) / 2 - μ / r

/-- Definitional unfolding of `specificMechanicalEnergy`. -/
lemma specificMechanicalEnergy_def (μ r u v : ℝ) :
    specificMechanicalEnergy μ r u v = (u ^ 2 + v ^ 2) / 2 - μ / r := rfl

/-- Pointwise evaluation of `specificMechanicalEnergy`. -/
@[simp, grind =]
lemma specificMechanicalEnergy_apply (μ r u v : ℝ) :
    specificMechanicalEnergy μ r u v = (u ^ 2 + v ^ 2) / 2 - μ / r := rfl

/-- Exact specific mechanical energy work-rate identity along the planar polar equations of
motion when `r(t) \neq 0`:
`\frac{d}{dt}\left(\frac{u² + v²}{2} - \frac{\mu}{r}\right) =
  \frac{T}{m(t)}(u \sin \phi + v \cos \phi)`. -/
theorem hasDerivAt_specificMechanicalEnergy
    {μ T m₀ mDot t₀ : ℝ} {r u v φ : ℝ → ℝ} {t : ℝ}
    (hr_ne : r t ≠ 0)
    (hr : HasDerivAt r (u t) t)
    (hu : HasDerivAt u (radialVelRhs μ T m₀ mDot t₀ (r t) (v t) (φ t) t) t)
    (hv : HasDerivAt v (transVelRhs T m₀ mDot t₀ (r t) (u t) (v t) (φ t) t) t) :
    HasDerivAt (fun s ↦ specificMechanicalEnergy μ (r s) (u s) (v s))
      ((T / orbitMass m₀ mDot t₀ t) * (u t * Real.sin (φ t) + v t * Real.cos (φ t))) t := by
  have hkin : HasDerivAt (fun s ↦ (u s ^ 2 + v s ^ 2) / 2)
      ((2 * u t ^ (2 - 1) * radialVelRhs μ T m₀ mDot t₀ (r t) (v t) (φ t) t +
        2 * v t ^ (2 - 1) * transVelRhs T m₀ mDot t₀ (r t) (u t) (v t) (φ t) t) / 2) t :=
    ((hu.pow 2).add (hv.pow 2)).div_const 2
  have hpot : HasDerivAt (fun s ↦ μ * (r s)⁻¹) (μ * (-u t / r t ^ 2)) t :=
    (hr.inv hr_ne).const_mul μ
  have hd := hkin.sub hpot
  have hfn :
      (fun s ↦ specificMechanicalEnergy μ (r s) (u s) (v s)) =
        fun s ↦ (u s ^ 2 + v s ^ 2) / 2 - μ * (r s)⁻¹ := by
    ext s
    rw [specificMechanicalEnergy_apply, div_eq_mul_inv μ (r s)]
  rw [hfn]
  refine hd.congr_deriv ?_
  rw [radialVelRhs_apply, transVelRhs_apply]
  field_simp [hr_ne]
  ring

/-- Along any admissible trajectory `IsOrbitRaisingTrajectory`, specific angular momentum and
specific mechanical energy satisfy their exact thrust-torque and thrust-power balance equations
at every `t ∈ [t₀, t_f]`. -/
theorem balanceLaws_of_isOrbitRaisingTrajectory
    {μ T m₀ mDot t₀ tf r₀ v₀ : ℝ} {r u v φ : ℝ → ℝ}
    (htraj : IsOrbitRaisingTrajectory μ T m₀ mDot t₀ tf r₀ v₀ r u v φ)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    HasDerivAt (fun s ↦ specificAngularMomentum (r s) (v s))
        ((T * r t / orbitMass m₀ mDot t₀ t) * Real.cos (φ t)) t ∧
      HasDerivAt (fun s ↦ specificMechanicalEnergy μ (r s) (u s) (v s))
        ((T / orbitMass m₀ mDot t₀ t) * (u t * Real.sin (φ t) + v t * Real.cos (φ t))) t := by
  obtain ⟨hr_pos, -, hode, -⟩ := isOrbitRaisingTrajectory_iff.mp htraj
  have hr_ne : r t ≠ 0 := (hr_pos t ht).ne'
  obtain ⟨hr, hu, hv⟩ := hode t ht
  exact ⟨hasDerivAt_specificAngularMomentum hr_ne hr hv,
    hasDerivAt_specificMechanicalEnergy hr_ne hr hu hv⟩

private lemma eq_on_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {t₀ tf : ℝ}
    (hd : ∀ t ∈ Set.Icc t₀ tf, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Icc t₀ tf, g t = g t₀ := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ tf :=
      fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
    have hcont : ContinuousOn g (Set.Icc t₀ t) :=
      fun s hs ↦ (hd s (hsub hs)).continuousAt.continuousWithinAt
    have hd' : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt g ((fun _ : ℝ ↦ (0 : ℝ)) s) s :=
      fun s hs ↦ hd s (hsub (Ioo_subset_Icc_self hs))
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont hd'
    have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiv : (g t - g t₀) / (t - t₀) = 0 := hc.symm
    linarith [(div_eq_zero_iff.mp hdiv).resolve_right hne]

/-- Conservation of specific angular momentum along any coasting (`T = 0`) trajectory
`IsOrbitRaisingTrajectory` on `[t₀, t_f]`. -/
theorem specificAngularMomentum_const_of_zero_thrust
    {μ m₀ mDot t₀ tf r₀ v₀ : ℝ} {r u v φ : ℝ → ℝ}
    (htraj : IsOrbitRaisingTrajectory μ 0 m₀ mDot t₀ tf r₀ v₀ r u v φ)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    specificAngularMomentum (r t) (v t) = specificAngularMomentum r₀ v₀ := by
  have hd : ∀ s ∈ Set.Icc t₀ tf,
      HasDerivAt (fun τ ↦ specificAngularMomentum (r τ) (v τ)) 0 s := by
    intro s hs
    simpa using (balanceLaws_of_isOrbitRaisingTrajectory htraj hs).1
  have heq := eq_on_Icc_of_hasDerivAt_zero hd t ht
  obtain ⟨-, -, -, hr₀, -, hv₀⟩ := isOrbitRaisingTrajectory_iff.mp htraj
  simpa [specificAngularMomentum_apply, hr₀, hv₀] using heq

/-- Conservation of specific mechanical energy along any coasting (`T = 0`) trajectory
`IsOrbitRaisingTrajectory` on `[t₀, t_f]`. -/
theorem specificMechanicalEnergy_const_of_zero_thrust
    {μ m₀ mDot t₀ tf r₀ v₀ : ℝ} {r u v φ : ℝ → ℝ}
    (htraj : IsOrbitRaisingTrajectory μ 0 m₀ mDot t₀ tf r₀ v₀ r u v φ)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    specificMechanicalEnergy μ (r t) (u t) (v t) = specificMechanicalEnergy μ r₀ 0 v₀ := by
  have hd : ∀ s ∈ Set.Icc t₀ tf,
      HasDerivAt (fun τ ↦ specificMechanicalEnergy μ (r τ) (u τ) (v τ)) 0 s := by
    intro s hs
    simpa using (balanceLaws_of_isOrbitRaisingTrajectory htraj hs).2
  have heq := eq_on_Icc_of_hasDerivAt_zero hd t ht
  obtain ⟨-, -, -, hr₀, hu₀, hv₀⟩ := isOrbitRaisingTrajectory_iff.mp htraj
  simpa [specificMechanicalEnergy_apply, hr₀, hu₀, hv₀] using heq

end PhysicalBalanceLaws

/-! ### 4. Time-triggered orbit-raising cost functional and circular-orbit terminal residual -/

section CostFunctionalAndResidual

/-- Time-triggered Reduced Desensitization Formulation orbit-raising cost functional:
`J = -r(t_f) + \int_{t₀}^{t_f} \mu_1(t) \mu_2(t) Q \lambda_T(t)² \, dt`,
using the sign-corrected smooth window trigger `windowTrigger` from `TriggerFactors`. -/
noncomputable def orbitRaisingDesensitizedCost
    (t₁ t₂ ρ Q : ℝ) (r lamT : ℝ → ℝ) (t₀ tf : ℝ) : ℝ :=
  -r tf + ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT t) ^ 2

/-- Definitional unfolding of `orbitRaisingDesensitizedCost`. -/
lemma orbitRaisingDesensitizedCost_def
    (t₁ t₂ ρ Q : ℝ) (r lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    orbitRaisingDesensitizedCost t₁ t₂ ρ Q r lamT t₀ tf =
      -r tf + ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT t) ^ 2 := rfl

/-- Pointwise evaluation of `orbitRaisingDesensitizedCost`. -/
@[simp, grind =]
lemma orbitRaisingDesensitizedCost_apply
    (t₁ t₂ ρ Q : ℝ) (r lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    orbitRaisingDesensitizedCost t₁ t₂ ρ Q r lamT t₀ tf =
      -r tf + ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT t) ^ 2 := rfl

/-- When the desensitization weight `Q` vanishes, `orbitRaisingDesensitizedCost` reduces to the
sensitive maximum-final-radius objective `-r(t_f)`. -/
theorem orbitRaisingDesensitizedCost_zero_weight
    (t₁ t₂ ρ : ℝ) (r lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    orbitRaisingDesensitizedCost t₁ t₂ ρ 0 r lamT t₀ tf = -r tf := by
  simp [orbitRaisingDesensitizedCost_apply]

/-- For `t₀ ≤ t_f` and `0 ≤ Q`, the time-triggered desensitization penalty is nonnegative, so
`-r(t_f) ≤ J`. -/
theorem neg_radius_le_orbitRaisingDesensitizedCost
    {t₁ t₂ ρ Q : ℝ} {r lamT : ℝ → ℝ} {t₀ tf : ℝ}
    (ht : t₀ ≤ tf) (hQ : 0 ≤ Q) :
    -r tf ≤ orbitRaisingDesensitizedCost t₁ t₂ ρ Q r lamT t₀ tf := by
  rw [orbitRaisingDesensitizedCost_apply]
  have hint_nonneg : 0 ≤ ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * Q * (lamT t) ^ 2 := by
    refine intervalIntegral.integral_nonneg ht fun t _ ↦ ?_
    exact mul_nonneg (mul_nonneg (windowTrigger_pos t t₁ t₂ ρ).le hQ) (sq_nonneg (lamT t))
  linarith

/-- Sharp-smoothing limit (`\rho \to 0^+`) of the time-triggered orbit-raising cost functional:
for `t₀ ≤ t_1 < t_2 ≤ t_f`, the desensitized cost converges to
`-r(t_f) + \int_{t_1}^{t_2} Q \lambda_T(t)² \, dt`. -/
theorem tendsto_orbitRaisingDesensitizedCost
    {t₀ t₁ t₂ tf Q : ℝ} {r lamT : ℝ → ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ < t₂) (h2f : t₂ ≤ tf)
    (hint : IntervalIntegrable (fun t ↦ Q * (lamT t) ^ 2) volume t₀ tf) :
    Tendsto (fun ρ ↦ orbitRaisingDesensitizedCost t₁ t₂ ρ Q r lamT t₀ tf)
      (𝓝[>] 0) (𝓝 (-r tf + ∫ t in t₁..t₂, Q * (lamT t) ^ 2)) := by
  have hlim := tendsto_integral_windowTrigger_mul h01 h12 h2f hint
  have hfn :
      (fun ρ ↦ orbitRaisingDesensitizedCost t₁ t₂ ρ Q r lamT t₀ tf) =
        fun ρ ↦ -r tf + ∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * (Q * (lamT t) ^ 2) := by
    ext ρ
    rw [orbitRaisingDesensitizedCost_apply]
    simp_rw [mul_assoc]
  rw [hfn]
  exact tendsto_const_nhds.add hlim

/-- Six-component two-point boundary-value residual `\Psi` for the scaled circular-orbit
raising problem:
`[r(t₀) - r₀, u(t₀), v(t₀) - v₀, u(t_f), v(t_f) - \sqrt{1 / r(t_f)}, \lambda_T(t_f)]`. -/
noncomputable def orbitRaisingResidual
    (r₀ v₀ : ℝ) (r u v lamT : ℝ → ℝ) (t₀ tf : ℝ) : Fin 6 → ℝ :=
  ![r t₀ - r₀, u t₀, v t₀ - v₀, u tf, v tf - Real.sqrt (1 / r tf), lamT tf]

/-- Definitional unfolding of `orbitRaisingResidual`. -/
lemma orbitRaisingResidual_def
    (r₀ v₀ : ℝ) (r u v lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    orbitRaisingResidual r₀ v₀ r u v lamT t₀ tf =
      ![r t₀ - r₀, u t₀, v t₀ - v₀, u tf, v tf - Real.sqrt (1 / r tf), lamT tf] := rfl

/-- Pointwise evaluation of `orbitRaisingResidual`. -/
@[simp, grind =]
lemma orbitRaisingResidual_apply
    (r₀ v₀ : ℝ) (r u v lamT : ℝ → ℝ) (t₀ tf : ℝ) :
    orbitRaisingResidual r₀ v₀ r u v lamT t₀ tf =
      ![r t₀ - r₀, u t₀, v t₀ - v₀, u tf, v tf - Real.sqrt (1 / r tf), lamT tf] := rfl

/-- Equivalence between vanishing of `orbitRaisingResidual` (when `r(t_f) > 0`) and the initial
conditions, terminal circular-orbit conditions `u(t_f) = 0`, `v(t_f) ≥ 0`, `v(t_f)² r(t_f) = 1`,
and thrust costate transversality `\lambda_T(t_f) = 0`. -/
theorem orbitRaisingResidual_eq_zero_iff
    {r₀ v₀ : ℝ} {r u v lamT : ℝ → ℝ} {t₀ tf : ℝ} (hrf : 0 < r tf) :
    orbitRaisingResidual r₀ v₀ r u v lamT t₀ tf = 0 ↔
      r t₀ = r₀ ∧ u t₀ = 0 ∧ v t₀ = v₀ ∧ u tf = 0 ∧
        (0 ≤ v tf ∧ v tf ^ 2 * r tf = 1) ∧ lamT tf = 0 := by
  rw [orbitRaisingResidual_apply]
  constructor
  · intro h
    have h0 : r t₀ - r₀ = 0 := congr_fun h 0
    have h1 : u t₀ = 0 := congr_fun h 1
    have h2 : v t₀ - v₀ = 0 := congr_fun h 2
    have h3 : u tf = 0 := congr_fun h 3
    have h4 : v tf - Real.sqrt (1 / r tf) = 0 := congr_fun h 4
    have h5 : lamT tf = 0 := congr_fun h 5
    have hv_eq : v tf = Real.sqrt (1 / r tf) := sub_eq_zero.mp h4
    have hv_nonneg : 0 ≤ v tf := hv_eq ▸ Real.sqrt_nonneg _
    have hv_sq : v tf ^ 2 * r tf = 1 := by
      rw [hv_eq, Real.sq_sqrt (div_nonneg zero_le_one hrf.le), div_mul_cancel₀ _ hrf.ne']
    exact ⟨sub_eq_zero.mp h0, h1, sub_eq_zero.mp h2, h3, ⟨hv_nonneg, hv_sq⟩, h5⟩
  · rintro ⟨h0, h1, h2, h3, ⟨hv_nonneg, hv_sq⟩, h5⟩
    have hsqrt : (Real.sqrt (r tf))⁻¹ = v tf := by
      have hdiv : (r tf)⁻¹ = v tf ^ 2 := by
        field_simp [hrf.ne']
        linarith
      rw [← Real.sqrt_inv, hdiv, Real.sqrt_sq hv_nonneg]
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, hsqrt, h5]

end CostFunctionalAndResidual

/-! ### 5. Concrete non-vacuity and Picard–Lindelöf local ODE existence witnesses -/

section NonVacuityAndExistence

/-- **Stationary circular-orbit witness.** For `\mu = 1`, zero thrust `T = 0`, unit mass
`m₀ = 1`, `\dot{m} = 0`, and unit radius `r \equiv 1`, `u \equiv 0`, `v \equiv 1`,
`\lambda_T \equiv 0`, both `IsOrbitRaisingTrajectory` and `orbitRaisingResidual = 0` hold on any
`[t₀, t_f]`. -/
theorem circularOrbit_isOrbitRaisingTrajectory (t₀ tf : ℝ) :
    let r : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := fun _ ↦ 0
    let lamT : ℝ → ℝ := fun _ ↦ 0
    IsOrbitRaisingTrajectory 1 0 1 0 t₀ tf 1 1 r u v φ ∧
      orbitRaisingResidual 1 1 r u v lamT t₀ tf = 0 := by
  intro r u v φ lamT
  refine ⟨?_, ?_⟩
  · rw [isOrbitRaisingTrajectory_iff]
    refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ ?_, fun t _ ↦ ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · simp [orbitMass_apply]
    · exact hasDerivAt_const t (1 : ℝ)
    · have hrad : radialVelRhs 1 0 1 0 t₀ (r t) (v t) (φ t) t = 0 := by
        simp [radialVelRhs_apply, r, v, φ]
      rw [hrad]
      exact hasDerivAt_const t (0 : ℝ)
    · have htr : transVelRhs 0 1 0 t₀ (r t) (u t) (v t) (φ t) t = 0 := by
        simp [transVelRhs_apply, r, u, v, φ]
      rw [htr]
      exact hasDerivAt_const t (1 : ℝ)
  · rw [orbitRaisingResidual_eq_zero_iff (by norm_num : (0 : ℝ) < r tf)]
    refine ⟨rfl, rfl, rfl, rfl, ⟨zero_le_one, ?_⟩, rfl⟩
    norm_num [r, v]

/-- **Active-thrust radial-hover trajectory and thrust-costate witness.** With active benchmark
thrust `T = 0.1405 > 0`, `\mu = 1`, `m₀ = 1`, `\dot{m} = 0`, and pure radial thrust steering
`\phi \equiv \pi / 2`, the sub-Keplerian circular hover `r \equiv 1`, `u \equiv 0`,
`v \equiv \sqrt{1 - 0.1405}` is an exact active-thrust `IsOrbitRaisingTrajectory` paired with
the exact closed-form thrust costate `\lambda_T(t) = t_f - t` satisfying `\lambda_T(t_f) = 0`
and `\dot{\lambda}_T = -(\sin \phi + \cos \phi) / m`. -/
theorem radialThrustHover_isOrbitRaisingTrajectory (t₀ tf : ℝ) :
    let r : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun _ ↦ Real.sqrt (1 - 0.1405)
    let φ : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let lamT : ℝ → ℝ := fun t ↦ tf - t
    IsOrbitRaisingTrajectory 1 0.1405 1 0 t₀ tf 1 (Real.sqrt (1 - 0.1405)) r u v φ ∧
      lamT tf = 0 ∧
      ∀ t : ℝ, HasDerivAt lamT (orbitRaisingThrustCostateRhs 1 0 t₀ (φ t) t) t := by
  intro r u v φ lamT
  have hsq : Real.sqrt (1 - 0.1405) ^ 2 = 1 - 0.1405 :=
    Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [isOrbitRaisingTrajectory_iff]
    refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ ?_, fun t _ ↦ ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · simp [orbitMass_apply]
    · exact hasDerivAt_const t (1 : ℝ)
    · have hrad : radialVelRhs 1 0.1405 1 0 t₀ (r t) (v t) (φ t) t = 0 := by
        simp only [radialVelRhs_apply, orbitMass_apply, r, v, φ, Real.sin_pi_div_two]
        rw [hsq]
        norm_num
      rw [hrad]
      exact hasDerivAt_const t (0 : ℝ)
    · have htr : transVelRhs 0.1405 1 0 t₀ (r t) (u t) (v t) (φ t) t = 0 := by
        simp [transVelRhs_apply, r, u, v, φ, Real.cos_pi_div_two]
      rw [htr]
      exact hasDerivAt_const t (Real.sqrt (1 - 0.1405))
  · simp [lamT]
  · intro t
    have hd := (hasDerivAt_id t).const_sub tf
    refine hd.congr_deriv ?_
    simp [orbitRaisingThrustCostateRhs_apply, orbitMass_apply, φ, Real.sin_pi_div_two,
      Real.cos_pi_div_two]

private lemma hasDerivAt_proj_euclidean3 {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {dx : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : HasDerivAt x dx t) (j : Fin 3) :
    HasDerivAt (fun s ↦ x s j) (dx j) t := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  have hcomp := (L.hasFDerivAt.comp t hx.hasFDerivAt).hasDerivAt
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [L]
  · simp [L]

private lemma eq_of_hasDerivAt_zero_on_Ioo {g : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hg₀ : g t₀ = 0)
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Ioo a b, g t = 0 := by
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Set.Icc t t₀ ⊆ Set.Ioo a b :=
      fun s hs ↦ ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩
    have hcont : ContinuousOn g (Set.Icc t t₀) :=
      fun s hs ↦ (hd s (hsub hs)).continuousAt.continuousWithinAt
    have hd' : ∀ s ∈ Set.Ioo t t₀, HasDerivAt g ((fun _ : ℝ ↦ (0 : ℝ)) s) s :=
      fun s hs ↦ hd s (hsub (Ioo_subset_Icc_self hs))
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont hd'
    have hne : t₀ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub_eq : g t₀ - g t = 0 := by
      have hdiv : (g t₀ - g t) / (t₀ - t) = 0 := hc.symm
      exact (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith
  · exact hg₀
  · have hsub : Set.Icc t₀ t ⊆ Set.Ioo a b :=
      fun s hs ↦ ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hcont : ContinuousOn g (Set.Icc t₀ t) :=
      fun s hs ↦ (hd s (hsub hs)).continuousAt.continuousWithinAt
    have hd' : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt g ((fun _ : ℝ ↦ (0 : ℝ)) s) s :=
      fun s hs ↦ hd s (hsub (Ioo_subset_Icc_self hs))
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hgt hcont hd'
    have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hsub_eq : g t - g t₀ = 0 := by
      have hdiv : (g t - g t₀) / (t - t₀) = 0 := hc.symm
      exact (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith

/-- **Local Picard–Lindelöf existence for the planar orbit-raising ODEs.** For any gravitational
parameter `\mu`, thrust `T`, initial mass `m₀ > 0`, mass-flow rate `\dot{m}`, initial time `t₀`,
initial radius `r₀ > 0`, initial transverse speed `v₀`, and constant steering angle `\phi₀`,
there exist `t_f > t₀` and `(r, u, v)` forming a genuine `IsOrbitRaisingTrajectory` on
`[t₀, t_f]` and solving `\dot{x} = \mathrm{orbitRaisingRhs}(x, \phi₀, t)`. -/
theorem exists_local_orbitRaising_solution
    {μ T m₀ mDot t₀ r₀ v₀ φ₀ : ℝ} (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) :
    ∃ tf > t₀, ∃ r u v : ℝ → ℝ,
      IsOrbitRaisingTrajectory μ T m₀ mDot t₀ tf r₀ v₀ r u v (fun _ ↦ φ₀) ∧
        ∀ t ∈ Set.Icc t₀ tf,
          HasDerivAt (fun s ↦ orbitRaisingVec (r s) (u s) (v s))
            (orbitRaisingRhs μ T m₀ mDot t₀ (orbitRaisingVec (r t) (u t) (v t)) φ₀ t) t := by
  let E := ℝ × EuclideanSpace ℝ (Fin 3)
  let p₀ : E := (t₀, orbitRaisingVec r₀ 0 v₀)
  let F : E → E := fun p ↦ (1, orbitRaisingRhs μ T m₀ mDot t₀ p.2 φ₀ p.1)
  let timeProj : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let coord : Fin 3 → E →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
  have htime : ContDiffAt ℝ 1 timeProj p₀ := timeProj.contDiff.contDiffAt
  have hcoord : ∀ j : Fin 3, ContDiffAt ℝ 1 (coord j) p₀ :=
    fun j ↦ (coord j).contDiff.contDiffAt
  have hr₀_eq : coord 0 p₀ = r₀ := rfl
  have hr₀_ne : coord 0 p₀ ≠ 0 := hr₀_eq ▸ hr₀.ne'
  have hm₀_eq : orbitMass m₀ mDot t₀ (timeProj p₀) = m₀ := by
    change m₀ + mDot * (t₀ - t₀) = m₀
    ring
  have hm₀_ne : orbitMass m₀ mDot t₀ (timeProj p₀) ≠ 0 := by
    rw [hm₀_eq]
    exact hm₀.ne'
  have hmass : ContDiffAt ℝ 1 (fun p : E ↦ orbitMass m₀ mDot t₀ (timeProj p)) p₀ := by
    simpa [orbitMass_apply] using
      contDiffAt_const.add (contDiffAt_const.mul (htime.sub contDiffAt_const))
  have hrad : ContDiffAt ℝ 1
      (fun p : E ↦ radialVelRhs μ T m₀ mDot t₀ (coord 0 p) (coord 2 p) φ₀ (timeProj p)) p₀ := by
    simp only [radialVelRhs_apply]
    refine (((hcoord 2).pow 2).div (hcoord 0) hr₀_ne).sub
      (contDiffAt_const.div ((hcoord 0).pow 2) (pow_ne_zero 2 hr₀_ne)) |>.add
      ((contDiffAt_const.div hmass hm₀_ne).mul contDiffAt_const)
  have htr : ContDiffAt ℝ 1
      (fun p : E ↦ transVelRhs T m₀ mDot t₀ (coord 0 p) (coord 1 p) (coord 2 p) φ₀ (timeProj p))
      p₀ := by
    simp only [transVelRhs_apply]
    refine (((hcoord 1).mul (hcoord 2)).neg.div (hcoord 0) hr₀_ne).add
      ((contDiffAt_const.div hmass hm₀_ne).mul contDiffAt_const)
  have hpi : ContDiffAt ℝ 1
      (fun p : E ↦ ![coord 1 p,
        radialVelRhs μ T m₀ mDot t₀ (coord 0 p) (coord 2 p) φ₀ (timeProj p),
        transVelRhs T m₀ mDot t₀ (coord 0 p) (coord 1 p) (coord 2 p) φ₀ (timeProj p)]) p₀ := by
    refine contDiffAt_pi.mpr fun i : Fin 3 ↦ ?_
    fin_cases i
    · exact hcoord 1
    · exact hrad
    · exact htr
  have hvec : ContDiffAt ℝ 1
      (fun p : E ↦ orbitRaisingRhs μ T m₀ mDot t₀ p.2 φ₀ p.1) p₀ := by
    have hcomp :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.contDiffAt.comp p₀ hpi
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
    ext i
    fin_cases i <;> rfl
  have hF : ContDiffAt ℝ 1 F p₀ := contDiffAt_const.prodMk hvec
  obtain ⟨α, hα₀, ε, hε, hα_deriv⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  let r : ℝ → ℝ := fun s ↦ (α s).2 0
  let u : ℝ → ℝ := fun s ↦ (α s).2 1
  let v : ℝ → ℝ := fun s ↦ (α s).2 2
  have ht_eq : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), (α t).1 = t := by
    have hdiff : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (fun s ↦ (α s).1 - s) 0 t := by
      intro t ht
      have hfst := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp t
        (hα_deriv t ht).hasFDerivAt |>.hasDerivAt
      have hd := hfst.sub (hasDerivAt_id t)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [F]
    have hg₀ : (α t₀).1 - t₀ = 0 := by simp [hα₀, p₀]
    intro t ht
    have hsub := eq_of_hasDerivAt_zero_on_Ioo
      (g := fun s ↦ (α s).1 - s) ⟨by linarith, by linarith⟩ hg₀ hdiff t ht
    linarith
  have hode_Ioo : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
      HasDerivAt r (u t) t ∧
        HasDerivAt u (radialVelRhs μ T m₀ mDot t₀ (r t) (v t) φ₀ t) t ∧
        HasDerivAt v (transVelRhs T m₀ mDot t₀ (r t) (u t) (v t) φ₀ t) t := by
    intro t ht
    have hsnd : HasDerivAt (fun s ↦ (α s).2)
        (orbitRaisingRhs μ T m₀ mDot t₀ (α t).2 φ₀ (α t).1) t := by
      have hcomp := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp t
        (hα_deriv t ht).hasFDerivAt |>.hasDerivAt
      refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [F]
    rw [ht_eq t ht] at hsnd
    refine ⟨?_, ?_, ?_⟩
    · simpa [r, u, orbitRaisingRhs_apply] using hasDerivAt_proj_euclidean3 hsnd 0
    · simpa [r, u, v, orbitRaisingRhs_apply] using hasDerivAt_proj_euclidean3 hsnd 1
    · simpa [r, u, v, orbitRaisingRhs_apply] using hasDerivAt_proj_euclidean3 hsnd 2
  have hr_cont : ContinuousAt r t₀ :=
    (hode_Ioo t₀ ⟨by linarith, by linarith⟩).1.continuousAt
  have hr_ev : ∀ᶠ t in 𝓝 t₀, 0 < r t := by
    refine hr_cont.eventually (Ioi_mem_nhds ?_)
    simpa [r, hα₀, p₀] using hr₀
  have hm_cont : ContinuousAt (orbitMass m₀ mDot t₀) t₀ :=
    (hasDerivAt_orbitMass m₀ mDot t₀ t₀).continuousAt
  have hm_ev : ∀ᶠ t in 𝓝 t₀, 0 < orbitMass m₀ mDot t₀ t := by
    refine hm_cont.eventually (Ioi_mem_nhds ?_)
    simpa [orbitMass_apply] using hm₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hr_ev.and hm_ev)
  let η : ℝ := min (ε / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hδ)
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hη_lt_δ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨t₀ + η, by linarith, r, u, v, ?_, ?_⟩
  · rw [isOrbitRaisingTrajectory_iff]
    have hIcc_Ioo : Set.Icc t₀ (t₀ + η) ⊆ Set.Ioo (t₀ - ε) (t₀ + ε) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIcc_ball : Set.Icc t₀ (t₀ + η) ⊆ Metric.ball t₀ δ := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    refine ⟨fun t ht ↦ (hball t (hIcc_ball ht)).1, fun t ht ↦ (hball t (hIcc_ball ht)).2,
      fun t ht ↦ hode_Ioo t (hIcc_Ioo ht), ?_, ?_, ?_⟩
    · simp [r, hα₀, p₀]
    · simp [u, hα₀, p₀]
    · simp [v, hα₀, p₀]
  · intro t ht
    have ht_Ioo : t ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hrd, hud, hvd⟩ := hode_Ioo t ht_Ioo
    simpa [orbitRaisingRhs_apply] using hasDerivAt_orbitRaisingVec hrd hud hvd

/-- **Local ODE existence at the benchmark orbit-raising initial state.** Starting from
`(r₀ = 1, u₀ = 0, v₀ = 1)` at `t₀ = 0` with scaled gravitational parameter `\mu = 1`, active
thrust `T = 0.1405`, initial mass `m₀ = 1`, propellant depletion rate `\dot{m} = -0.0749`, and
tangential steering `\phi \equiv 0`, Picard–Lindelöf guarantees a local solution on `[0, t_f]` for
some `t_f > 0`. -/
theorem exists_local_orbitRaising_solution_at_benchmark_init :
    ∃ tf > (0 : ℝ), ∃ r u v : ℝ → ℝ,
      IsOrbitRaisingTrajectory 1 0.1405 1 (-0.0749) 0 tf 1 1 r u v (fun _ ↦ 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) tf,
          HasDerivAt (fun s ↦ orbitRaisingVec (r s) (u s) (v s))
            (orbitRaisingRhs 1 0.1405 1 (-0.0749) 0 (orbitRaisingVec (r t) (u t) (v t)) 0 t) t :=
  exists_local_orbitRaising_solution zero_lt_one zero_lt_one

end NonVacuityAndExistence

end Papers.arxiv_2409_03884
