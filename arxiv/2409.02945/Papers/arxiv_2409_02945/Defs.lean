module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abednego Orobosa Isere, "A Mathematical
   Model of The Effects of Strike On Nigerian Universities", arXiv:2409.02945 (v1),
   https://arxiv.org/abs/2409.02945v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Three-Compartment University Strike Model: Definitions and Vector Field

Core mathematical structures, differential-equation vector fields, Jacobian matrices, directed
compartmental transfer graphs, strike-regime predicates, and stability predicates for the
three-compartment ODE model of university student populations under industrial strike action
(`arXiv:2409.02945v1`).

## Main declarations

* `Papers.arxiv_2409_02945.CompartmentRates`: rate parameters for the Federal (`0`), State
  (`1`), and Private (`2`) university compartments, with `PosDeathNonnegRates`.
* `Papers.arxiv_2409_02945.CompartmentRates.vectorField` and
  `Papers.arxiv_2409_02945.CompartmentRates.coordVectorField`: the three-compartment ODE
  right-hand side on `EuclideanSpace ℝ (Fin 3)` and `Fin 3 → ℝ`, together with `initialState`
  for `(N, 0, 0)` and `admissionVec`.
* `Papers.arxiv_2409_02945.CompartmentRates.jacobianMatrix`,
  `Papers.arxiv_2409_02945.CompartmentRates.jacobianCLM`, and
  `Papers.arxiv_2409_02945.CompartmentRates.displayedJacobianMatrix`: the exact Jacobian matrix
  and continuous linear operator of the compartmental ODE, its Fréchet derivative theorem
  `hasFDerivAt_vectorField`, and the Jacobian matrix displayed in Section 2.2 of the paper.
* `Papers.arxiv_2409_02945.CompartmentRates.hasActiveDirectedTransfer`,
  `Papers.arxiv_2409_02945.CompartmentRates.transferGraph`,
  `Papers.arxiv_2409_02945.CompartmentRates.IsStrikeTransferDirectedToPrivate`,
  `Papers.arxiv_2409_02945.CompartmentRates.IsAllStateAndPrivateInSession`,
  `Papers.arxiv_2409_02945.CompartmentRates.IsSomeStatePartiallyInSession`,
  `Papers.arxiv_2409_02945.CompartmentRates.IsOnlyPrivateInSession`, and
  `Papers.arxiv_2409_02945.CompartmentRates.IsMovementRestricted`: formalizations of the
  compartmental transfer schematic and the four operational/strike regimes.
* `Papers.arxiv_2409_02945.IsLocallyAsymptoticallyStable` and
  `Papers.arxiv_2409_02945.IsGloballyAsymptoticallyStable`: Lyapunov stability and local/global
  attractivity predicates for autonomous ODE equilibria.

## Source correspondence

* Section 2 (Equations (1)--(3) and initial conditions): `CompartmentRates`, `vectorField`,
  `coordVectorField`, `initialState`.
* Figure 1: `hasActiveDirectedTransfer`, `transferGraph`,
  `IsStrikeTransferDirectedToPrivate`.
* Section 2.2 (Jacobian matrix and strike regimes): `jacobianMatrix`, `displayedJacobianMatrix`,
  `hasFDerivAt_vectorField`, `IsAllStateAndPrivateInSession`, `IsSomeStatePartiallyInSession`,
  `IsOnlyPrivateInSession`.
* Section 2.3 (Movement-restricted regime): `IsMovementRestricted`.

## Formalization Notes

* In Section 2.2 (`arXiv:2409.02945v1`, lines 233--239 of `main.tex`), the displayed Jacobian
  prints `-\alpha_{pf}` and `-\alpha_{ps}` in the first and second entries of the third column,
  whereas differentiating Equations (1)--(2) with respect to `U_p` yields `+\alpha_{pf}` and
  `+\alpha_{ps}`. Both `jacobianMatrix` (exact) and `displayedJacobianMatrix` (as printed) are
  defined here so the discrepancy and its repair can be stated formally.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2409_02945

/-- Rate parameters of the three-compartment university student population ODE model with
compartments Federal (`0`), State (`1`), and Private (`2`). -/
@[ext]
structure CompartmentRates where
  /-- Rate of student admission into Federal universities (`Λ_f`). -/
  admissionFederal : ℝ
  /-- Rate of student admission into State universities (`Λ_s`). -/
  admissionState : ℝ
  /-- Rate of student admission into Private universities (`Λ_p`). -/
  admissionPrivate : ℝ
  /-- Rate of student transfer from State to Federal universities (`α_{sf}`). -/
  transferStateToFederal : ℝ
  /-- Rate of student transfer from Private to Federal universities (`α_{pf}`). -/
  transferPrivateToFederal : ℝ
  /-- Rate of student transfer from Federal to State universities (`α_{fs}`). -/
  transferFederalToState : ℝ
  /-- Rate of student transfer from Federal to Private universities (`α_{fp}`). -/
  transferFederalToPrivate : ℝ
  /-- Rate of student transfer from Private to State universities (`α_{ps}`). -/
  transferPrivateToState : ℝ
  /-- Rate of student transfer from State to Private universities (`α_{sp}`). -/
  transferStateToPrivate : ℝ
  /-- Natural mortality rate (`d`). -/
  deathRate : ℝ
  /-- Rate of student graduation from Federal universities (`λ_f`). -/
  graduationFederal : ℝ
  /-- Rate of student graduation from State universities (`λ_s`). -/
  graduationState : ℝ
  /-- Rate of student graduation from Private universities (`λ_p`). -/
  graduationPrivate : ℝ

namespace CompartmentRates

/-- Standing compartmental parameter condition: strictly positive natural death rate and
nonnegative admission, inter-compartment transfer, and graduation rates. -/
def PosDeathNonnegRates (r : CompartmentRates) : Prop :=
  0 ≤ r.admissionFederal ∧
  0 ≤ r.admissionState ∧
  0 ≤ r.admissionPrivate ∧
  0 ≤ r.transferStateToFederal ∧
  0 ≤ r.transferPrivateToFederal ∧
  0 ≤ r.transferFederalToState ∧
  0 ≤ r.transferFederalToPrivate ∧
  0 ≤ r.transferPrivateToState ∧
  0 ≤ r.transferStateToPrivate ∧
  0 < r.deathRate ∧
  0 ≤ r.graduationFederal ∧
  0 ≤ r.graduationState ∧
  0 ≤ r.graduationPrivate

/-- Defining equality for `CompartmentRates.PosDeathNonnegRates`. -/
theorem posDeathNonnegRates_def (r : CompartmentRates) :
    r.PosDeathNonnegRates =
      (0 ≤ r.admissionFederal ∧
       0 ≤ r.admissionState ∧
       0 ≤ r.admissionPrivate ∧
       0 ≤ r.transferStateToFederal ∧
       0 ≤ r.transferPrivateToFederal ∧
       0 ≤ r.transferFederalToState ∧
       0 ≤ r.transferFederalToPrivate ∧
       0 ≤ r.transferPrivateToState ∧
       0 ≤ r.transferStateToPrivate ∧
       0 < r.deathRate ∧
       0 ≤ r.graduationFederal ∧
       0 ≤ r.graduationState ∧
       0 ≤ r.graduationPrivate) := rfl

/-- Characterization of `CompartmentRates.PosDeathNonnegRates`. -/
@[simp, grind =]
theorem posDeathNonnegRates_iff (r : CompartmentRates) :
    r.PosDeathNonnegRates ↔
      0 ≤ r.admissionFederal ∧
      0 ≤ r.admissionState ∧
      0 ≤ r.admissionPrivate ∧
      0 ≤ r.transferStateToFederal ∧
      0 ≤ r.transferPrivateToFederal ∧
      0 ≤ r.transferFederalToState ∧
      0 ≤ r.transferFederalToPrivate ∧
      0 ≤ r.transferPrivateToState ∧
      0 ≤ r.transferStateToPrivate ∧
      0 < r.deathRate ∧
      0 ≤ r.graduationFederal ∧
      0 ≤ r.graduationState ∧
      0 ≤ r.graduationPrivate := Iff.rfl

/-- Constant admission vector `(Λ_f, Λ_s, Λ_p)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def admissionVec (r : CompartmentRates) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r.admissionFederal, r.admissionState, r.admissionPrivate]

/-- Defining equality for `CompartmentRates.admissionVec`. -/
theorem admissionVec_def (r : CompartmentRates) :
    r.admissionVec =
      WithLp.toLp 2 ![r.admissionFederal, r.admissionState, r.admissionPrivate] := rfl

/-- Coordinate evaluation of `CompartmentRates.admissionVec` at Federal (`0`), State (`1`), and
Private (`2`) indices. -/
@[simp, grind =]
theorem admissionVec_apply (r : CompartmentRates) (i : Fin 3) :
    r.admissionVec i =
      ![r.admissionFederal, r.admissionState, r.admissionPrivate] i := rfl

/-- Coordinate-space right-hand side `(Fin 3 → ℝ) → (Fin 3 → ℝ)` of the three-compartment
university population ODE. -/
def coordVectorField (r : CompartmentRates) (u : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 =>
      r.admissionFederal + r.transferStateToFederal * u 1 + r.transferPrivateToFederal * u 2 -
        r.deathRate * u 0 - r.transferFederalToState * u 0 - r.transferFederalToPrivate * u 0 -
        r.graduationFederal * u 0
  | 1 =>
      r.admissionState + r.transferPrivateToState * u 2 + r.transferFederalToState * u 0 -
        r.deathRate * u 1 - r.transferStateToFederal * u 1 - r.transferStateToPrivate * u 1 -
        r.graduationState * u 1
  | 2 =>
      r.admissionPrivate + r.transferStateToPrivate * u 1 + r.transferFederalToPrivate * u 0 -
        r.deathRate * u 2 - r.transferPrivateToState * u 2 - r.transferPrivateToFederal * u 2 -
        r.graduationPrivate * u 2

/-- Defining equality for `CompartmentRates.coordVectorField`. -/
theorem coordVectorField_def (r : CompartmentRates) (u : Fin 3 → ℝ) :
    r.coordVectorField u = fun i : Fin 3 ↦
      match i with
      | 0 =>
          r.admissionFederal + r.transferStateToFederal * u 1 + r.transferPrivateToFederal * u 2 -
            r.deathRate * u 0 - r.transferFederalToState * u 0 - r.transferFederalToPrivate * u 0 -
            r.graduationFederal * u 0
      | 1 =>
          r.admissionState + r.transferPrivateToState * u 2 + r.transferFederalToState * u 0 -
            r.deathRate * u 1 - r.transferStateToFederal * u 1 - r.transferStateToPrivate * u 1 -
            r.graduationState * u 1
      | 2 =>
          r.admissionPrivate + r.transferStateToPrivate * u 1 + r.transferFederalToPrivate * u 0 -
            r.deathRate * u 2 - r.transferPrivateToState * u 2 - r.transferPrivateToFederal * u 2 -
            r.graduationPrivate * u 2 := by
  ext i; fin_cases i <;> rfl

/-- Federal (`0`) component of `CompartmentRates.coordVectorField`. -/
@[simp, grind =]
theorem coordVectorField_zero (r : CompartmentRates) (u : Fin 3 → ℝ) :
    r.coordVectorField u 0 =
      r.admissionFederal + r.transferStateToFederal * u 1 + r.transferPrivateToFederal * u 2 -
        r.deathRate * u 0 - r.transferFederalToState * u 0 - r.transferFederalToPrivate * u 0 -
        r.graduationFederal * u 0 := rfl

/-- State (`1`) component of `CompartmentRates.coordVectorField`. -/
@[simp, grind =]
theorem coordVectorField_one (r : CompartmentRates) (u : Fin 3 → ℝ) :
    r.coordVectorField u 1 =
      r.admissionState + r.transferPrivateToState * u 2 + r.transferFederalToState * u 0 -
        r.deathRate * u 1 - r.transferStateToFederal * u 1 - r.transferStateToPrivate * u 1 -
        r.graduationState * u 1 := rfl

/-- Private (`2`) component of `CompartmentRates.coordVectorField`. -/
@[simp, grind =]
theorem coordVectorField_two (r : CompartmentRates) (u : Fin 3 → ℝ) :
    r.coordVectorField u 2 =
      r.admissionPrivate + r.transferStateToPrivate * u 1 + r.transferFederalToPrivate * u 0 -
        r.deathRate * u 2 - r.transferPrivateToState * u 2 - r.transferPrivateToFederal * u 2 -
        r.graduationPrivate * u 2 := rfl

/-- Euclidean-space right-hand side `EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` of
the three-compartment university population ODE. -/
noncomputable def vectorField (r : CompartmentRates) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (r.coordVectorField u.ofLp)

/-- Defining equality for `CompartmentRates.vectorField`. -/
theorem vectorField_def (r : CompartmentRates) (u : EuclideanSpace ℝ (Fin 3)) :
    r.vectorField u = WithLp.toLp 2 (r.coordVectorField u.ofLp) := rfl

/-- Coordinate evaluation of `CompartmentRates.vectorField`. -/
@[simp, grind =]
theorem vectorField_apply (r : CompartmentRates) (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    r.vectorField u i = r.coordVectorField u.ofLp i := rfl

/-- Initial state `(N, 0, 0)` with all eligible students initially enrolled in Federal
universities. -/
noncomputable def initialState (N : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![N, 0, 0]

/-- Defining equality for `initialState`. -/
theorem initialState_def (N : ℝ) :
    initialState N = WithLp.toLp 2 ![N, 0, 0] := rfl

/-- Coordinate evaluation of `initialState N`. -/
@[simp, grind =]
theorem initialState_apply (N : ℝ) (i : Fin 3) :
    initialState N i = ![N, 0, 0] i := rfl

/-- Exact `3 × 3` Jacobian matrix of the three-compartment ODE vector field. -/
def jacobianMatrix (r : CompartmentRates) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
        -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate - r.graduationFederal
    | 0, 1 => r.transferStateToFederal
    | 0, 2 => r.transferPrivateToFederal
    | 1, 0 => r.transferFederalToState
    | 1, 1 =>
        -r.deathRate - r.transferStateToFederal - r.transferStateToPrivate - r.graduationState
    | 1, 2 => r.transferPrivateToState
    | 2, 0 => r.transferFederalToPrivate
    | 2, 1 => r.transferStateToPrivate
    | 2, 2 =>
        -r.deathRate - r.transferPrivateToState - r.transferPrivateToFederal - r.graduationPrivate

/-- Defining equality for `CompartmentRates.jacobianMatrix`. -/
theorem jacobianMatrix_def (r : CompartmentRates) :
    r.jacobianMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 =>
          -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate - r.graduationFederal
      | 0, 1 => r.transferStateToFederal
      | 0, 2 => r.transferPrivateToFederal
      | 1, 0 => r.transferFederalToState
      | 1, 1 =>
          -r.deathRate - r.transferStateToFederal - r.transferStateToPrivate - r.graduationState
      | 1, 2 => r.transferPrivateToState
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => r.transferStateToPrivate
      | 2, 2 =>
          -r.deathRate - r.transferPrivateToState - r.transferPrivateToFederal -
            r.graduationPrivate := rfl

/-- Entry `(0, 0)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_00 (r : CompartmentRates) :
    r.jacobianMatrix 0 0 =
      -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate -
        r.graduationFederal := rfl

/-- Entry `(0, 1)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_01 (r : CompartmentRates) :
    r.jacobianMatrix 0 1 = r.transferStateToFederal := rfl

/-- Entry `(0, 2)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_02 (r : CompartmentRates) :
    r.jacobianMatrix 0 2 = r.transferPrivateToFederal := rfl

/-- Entry `(1, 0)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_10 (r : CompartmentRates) :
    r.jacobianMatrix 1 0 = r.transferFederalToState := rfl

/-- Entry `(1, 1)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_11 (r : CompartmentRates) :
    r.jacobianMatrix 1 1 =
      -r.deathRate - r.transferStateToFederal - r.transferStateToPrivate - r.graduationState := rfl

/-- Entry `(1, 2)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_12 (r : CompartmentRates) :
    r.jacobianMatrix 1 2 = r.transferPrivateToState := rfl

/-- Entry `(2, 0)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_20 (r : CompartmentRates) :
    r.jacobianMatrix 2 0 = r.transferFederalToPrivate := rfl

/-- Entry `(2, 1)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_21 (r : CompartmentRates) :
    r.jacobianMatrix 2 1 = r.transferStateToPrivate := rfl

/-- Entry `(2, 2)` of `CompartmentRates.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_22 (r : CompartmentRates) :
    r.jacobianMatrix 2 2 =
      -r.deathRate - r.transferPrivateToState - r.transferPrivateToFederal -
        r.graduationPrivate := rfl

/-- Jacobian matrix as printed in Section 2.2 of the source preprint (with `-α_{pf}` and `-α_{ps}`
in entries `(0, 2)` and `(1, 2)`). -/
def displayedJacobianMatrix (r : CompartmentRates) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
        -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate - r.graduationFederal
    | 0, 1 => r.transferStateToFederal
    | 0, 2 => -r.transferPrivateToFederal
    | 1, 0 => r.transferFederalToState
    | 1, 1 =>
        -r.deathRate - r.transferStateToFederal - r.transferStateToPrivate - r.graduationState
    | 1, 2 => -r.transferPrivateToState
    | 2, 0 => r.transferFederalToPrivate
    | 2, 1 => r.transferStateToPrivate
    | 2, 2 =>
        -r.deathRate - r.transferPrivateToState - r.transferPrivateToFederal - r.graduationPrivate

/-- Defining equality for `CompartmentRates.displayedJacobianMatrix`. -/
theorem displayedJacobianMatrix_def (r : CompartmentRates) :
    r.displayedJacobianMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 =>
          -r.deathRate - r.transferFederalToState - r.transferFederalToPrivate - r.graduationFederal
      | 0, 1 => r.transferStateToFederal
      | 0, 2 => -r.transferPrivateToFederal
      | 1, 0 => r.transferFederalToState
      | 1, 1 =>
          -r.deathRate - r.transferStateToFederal - r.transferStateToPrivate - r.graduationState
      | 1, 2 => -r.transferPrivateToState
      | 2, 0 => r.transferFederalToPrivate
      | 2, 1 => r.transferStateToPrivate
      | 2, 2 =>
          -r.deathRate - r.transferPrivateToState - r.transferPrivateToFederal -
            r.graduationPrivate := rfl

/-- Entry evaluation for `CompartmentRates.displayedJacobianMatrix`. -/
@[simp, grind =]
theorem displayedJacobianMatrix_02 (r : CompartmentRates) :
    r.displayedJacobianMatrix 0 2 = -r.transferPrivateToFederal := rfl

/-- Entry `(1, 2)` of `CompartmentRates.displayedJacobianMatrix`. -/
@[simp, grind =]
theorem displayedJacobianMatrix_12 (r : CompartmentRates) :
    r.displayedJacobianMatrix 1 2 = -r.transferPrivateToState := rfl

/-- Coordinatewise affine identity `coordVectorField r u = jacobianMatrix r *ᵥ u + admission`. -/
theorem coordVectorField_eq_mulVec_add (r : CompartmentRates) (u : Fin 3 → ℝ) :
    r.coordVectorField u =
      r.jacobianMatrix *ᵥ u + ![r.admissionFederal, r.admissionState, r.admissionPrivate] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 3)` induced by `r.jacobianMatrix`. -/
noncomputable def jacobianCLM (r : CompartmentRates) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  (e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    ((LinearMap.toContinuousLinearMap r.jacobianMatrix.mulVecLin).comp
      (e.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)))

/-- Defining equality for `CompartmentRates.jacobianCLM`. -/
theorem jacobianCLM_def (r : CompartmentRates) :
    r.jacobianCLM =
      let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
      (e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((LinearMap.toContinuousLinearMap r.jacobianMatrix.mulVecLin).comp
          (e.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))) := rfl

/-- Evaluation formula for `CompartmentRates.jacobianCLM`. -/
@[simp, grind =]
theorem jacobianCLM_apply (r : CompartmentRates) (u : EuclideanSpace ℝ (Fin 3)) :
    r.jacobianCLM u = WithLp.toLp 2 (r.jacobianMatrix *ᵥ u.ofLp) := by
  rfl

/-- Affine decomposition `r.vectorField u = r.jacobianCLM u + r.admissionVec`. -/
theorem vectorField_eq_jacobianCLM_add (r : CompartmentRates) (u : EuclideanSpace ℝ (Fin 3)) :
    r.vectorField u = r.jacobianCLM u + r.admissionVec := by
  ext i
  have h := congrFun (r.coordVectorField_eq_mulVec_add u.ofLp) i
  simpa only [vectorField_apply, PiLp.add_apply, jacobianCLM_apply, admissionVec_apply,
    Pi.add_apply] using h

/-- The ODE vector field `r.vectorField` is everywhere Fréchet differentiable on
`EuclideanSpace ℝ (Fin 3)` with derivative `r.jacobianCLM`. -/
theorem hasFDerivAt_vectorField (r : CompartmentRates) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt r.vectorField r.jacobianCLM u := by
  have heq : r.vectorField = fun x ↦ r.jacobianCLM x + r.admissionVec :=
    funext r.vectorField_eq_jacobianCLM_add
  rw [heq]
  exact r.jacobianCLM.hasFDerivAt.add_const r.admissionVec

/-- The coordinate vector field `r.coordVectorField` is everywhere Fréchet differentiable on
`Fin 3 → ℝ` with derivative `LinearMap.toContinuousLinearMap r.jacobianMatrix.mulVecLin`. -/
theorem hasFDerivAt_coordVectorField (r : CompartmentRates) (u : Fin 3 → ℝ) :
    HasFDerivAt r.coordVectorField
      (LinearMap.toContinuousLinearMap r.jacobianMatrix.mulVecLin) u := by
  have heq : r.coordVectorField =
      fun x ↦ LinearMap.toContinuousLinearMap r.jacobianMatrix.mulVecLin x +
        ![r.admissionFederal, r.admissionState, r.admissionPrivate] := by
    ext x i
    exact congrFun (r.coordVectorField_eq_mulVec_add x) i
  rw [heq]
  exact (LinearMap.toContinuousLinearMap r.jacobianMatrix.mulVecLin).hasFDerivAt.add_const _

/-- Directed inter-compartment transfer relation on `{0, 1, 2}` (`Federal`, `State`, `Private`):
`r.hasActiveDirectedTransfer i j` holds when the transfer rate from `i` to `j` is positive. -/
def hasActiveDirectedTransfer (r : CompartmentRates) (i j : Fin 3) : Prop :=
  match i, j with
  | 0, 1 => 0 < r.transferFederalToState
  | 0, 2 => 0 < r.transferFederalToPrivate
  | 1, 0 => 0 < r.transferStateToFederal
  | 1, 2 => 0 < r.transferStateToPrivate
  | 2, 0 => 0 < r.transferPrivateToFederal
  | 2, 1 => 0 < r.transferPrivateToState
  | _, _ => False

/-- Defining equality for `CompartmentRates.hasActiveDirectedTransfer`. -/
theorem hasActiveDirectedTransfer_def (r : CompartmentRates) (i j : Fin 3) :
    r.hasActiveDirectedTransfer i j =
      (match i, j with
      | 0, 1 => 0 < r.transferFederalToState
      | 0, 2 => 0 < r.transferFederalToPrivate
      | 1, 0 => 0 < r.transferStateToFederal
      | 1, 2 => 0 < r.transferStateToPrivate
      | 2, 0 => 0 < r.transferPrivateToFederal
      | 2, 1 => 0 < r.transferPrivateToState
      | _, _ => False) := rfl

/-- Undirected simple graph of active inter-compartment student transfers on `Fin 3`. -/
def transferGraph (r : CompartmentRates) : SimpleGraph (Fin 3) where
  Adj i j := r.hasActiveDirectedTransfer i j ∨ r.hasActiveDirectedTransfer j i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with h | h <;> fin_cases i <;> exact h⟩

/-- Adjacency characterization for `CompartmentRates.transferGraph`. -/
@[simp, grind =]
theorem transferGraph_adj (r : CompartmentRates) (i j : Fin 3) :
    (r.transferGraph).Adj i j ↔
      r.hasActiveDirectedTransfer i j ∨ r.hasActiveDirectedTransfer j i := Iff.rfl

/-- Strike-direction transfer hypothesis: during an industrial strike at public universities, there
is no movement from Private universities to State or Federal universities (`α_{ps} = α_{pf} = 0`)
and no movement from State to Federal universities (`α_{sf} = 0`). -/
def IsStrikeTransferDirectedToPrivate (r : CompartmentRates) : Prop :=
  r.transferPrivateToState = 0 ∧
  r.transferPrivateToFederal = 0 ∧
  r.transferStateToFederal = 0

/-- Defining equality for `CompartmentRates.IsStrikeTransferDirectedToPrivate`. -/
theorem isStrikeTransferDirectedToPrivate_def (r : CompartmentRates) :
    r.IsStrikeTransferDirectedToPrivate =
      (r.transferPrivateToState = 0 ∧
       r.transferPrivateToFederal = 0 ∧
       r.transferStateToFederal = 0) := rfl

/-- Characterization of `CompartmentRates.IsStrikeTransferDirectedToPrivate`. -/
@[simp, grind =]
theorem isStrikeTransferDirectedToPrivate_iff (r : CompartmentRates) :
    r.IsStrikeTransferDirectedToPrivate ↔
      r.transferPrivateToState = 0 ∧
      r.transferPrivateToFederal = 0 ∧
      r.transferStateToFederal = 0 := Iff.rfl

/-- In the strike-directed regime, no directed transfer edge leaves the Private compartment (`2`)
or enters the Federal compartment (`0`). -/
theorem not_hasActiveDirectedTransfer_from_private_or_to_federal {r : CompartmentRates}
    (h : r.IsStrikeTransferDirectedToPrivate) :
    (∀ j, ¬ r.hasActiveDirectedTransfer 2 j) ∧ (∀ i, ¬ r.hasActiveDirectedTransfer i 0) := by
  rcases h with ⟨hps, hpf, hsf⟩
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> simp [hasActiveDirectedTransfer, hps, hpf]
  · fin_cases i <;> simp [hasActiveDirectedTransfer, hsf, hpf]

/-- Regime where all State universities are partially or fully in session together with all Private
universities during a Federal strike (`α_{ps} = α_{pf} = α_{sf} = 0` and `λ_f = 0`). -/
def IsAllStateAndPrivateInSession (r : CompartmentRates) : Prop :=
  r.IsStrikeTransferDirectedToPrivate ∧ r.graduationFederal = 0

/-- Defining equality for `CompartmentRates.IsAllStateAndPrivateInSession`. -/
theorem isAllStateAndPrivateInSession_def (r : CompartmentRates) :
    r.IsAllStateAndPrivateInSession =
      (r.IsStrikeTransferDirectedToPrivate ∧ r.graduationFederal = 0) := rfl

/-- Characterization of `CompartmentRates.IsAllStateAndPrivateInSession`. -/
@[simp, grind =]
theorem isAllStateAndPrivateInSession_iff (r : CompartmentRates) :
    r.IsAllStateAndPrivateInSession ↔
      r.transferPrivateToState = 0 ∧
      r.transferPrivateToFederal = 0 ∧
      r.transferStateToFederal = 0 ∧
      r.graduationFederal = 0 := by
  simp only [IsAllStateAndPrivateInSession, isStrikeTransferDirectedToPrivate_iff, and_assoc]

/-- Regime where some State universities are partially in session together with Private
universities during a strike (`α_{ps} = α_{pf} = α_{sf} = 0` and `λ_f = 0`). -/
def IsSomeStatePartiallyInSession (r : CompartmentRates) : Prop :=
  r.IsStrikeTransferDirectedToPrivate ∧ r.graduationFederal = 0

/-- Defining equality for `CompartmentRates.IsSomeStatePartiallyInSession`. -/
theorem isSomeStatePartiallyInSession_def (r : CompartmentRates) :
    r.IsSomeStatePartiallyInSession =
      (r.IsStrikeTransferDirectedToPrivate ∧ r.graduationFederal = 0) := rfl

/-- Characterization of `CompartmentRates.IsSomeStatePartiallyInSession`. -/
@[simp, grind =]
theorem isSomeStatePartiallyInSession_iff (r : CompartmentRates) :
    r.IsSomeStatePartiallyInSession ↔
      r.transferPrivateToState = 0 ∧
      r.transferPrivateToFederal = 0 ∧
      r.transferStateToFederal = 0 ∧
      r.graduationFederal = 0 := by
  simp only [IsSomeStatePartiallyInSession, isStrikeTransferDirectedToPrivate_iff, and_assoc]

/-- Regime where both Federal and State universities are completely on strike and only Private
universities remain in session (`α_{sf} = α_{pf} = α_{fs} = α_{ps} = 0` and `λ_f = λ_s = 0`). -/
def IsOnlyPrivateInSession (r : CompartmentRates) : Prop :=
  r.IsStrikeTransferDirectedToPrivate ∧
  r.transferFederalToState = 0 ∧
  r.graduationFederal = 0 ∧
  r.graduationState = 0

/-- Defining equality for `CompartmentRates.IsOnlyPrivateInSession`. -/
theorem isOnlyPrivateInSession_def (r : CompartmentRates) :
    r.IsOnlyPrivateInSession =
      (r.IsStrikeTransferDirectedToPrivate ∧
       r.transferFederalToState = 0 ∧
       r.graduationFederal = 0 ∧
       r.graduationState = 0) := rfl

/-- Characterization of `CompartmentRates.IsOnlyPrivateInSession`. -/
@[simp, grind =]
theorem isOnlyPrivateInSession_iff (r : CompartmentRates) :
    r.IsOnlyPrivateInSession ↔
      r.transferPrivateToState = 0 ∧
      r.transferPrivateToFederal = 0 ∧
      r.transferStateToFederal = 0 ∧
      r.transferFederalToState = 0 ∧
      r.graduationFederal = 0 ∧
      r.graduationState = 0 := by
  simp only [IsOnlyPrivateInSession, isStrikeTransferDirectedToPrivate_iff, and_assoc]

/-- Movement-restricted regime (single public university system prior to State and Private
universities): zero admissions to State and Private compartments, zero inter-compartment
transfers, and dormant Federal graduation during strike. -/
def IsMovementRestricted (r : CompartmentRates) : Prop :=
  r.admissionState = 0 ∧
  r.admissionPrivate = 0 ∧
  r.transferStateToFederal = 0 ∧
  r.transferPrivateToFederal = 0 ∧
  r.transferFederalToState = 0 ∧
  r.transferFederalToPrivate = 0 ∧
  r.transferPrivateToState = 0 ∧
  r.transferStateToPrivate = 0 ∧
  r.graduationFederal = 0

/-- Defining equality for `CompartmentRates.IsMovementRestricted`. -/
theorem isMovementRestricted_def (r : CompartmentRates) :
    r.IsMovementRestricted =
      (r.admissionState = 0 ∧
       r.admissionPrivate = 0 ∧
       r.transferStateToFederal = 0 ∧
       r.transferPrivateToFederal = 0 ∧
       r.transferFederalToState = 0 ∧
       r.transferFederalToPrivate = 0 ∧
       r.transferPrivateToState = 0 ∧
       r.transferStateToPrivate = 0 ∧
       r.graduationFederal = 0) := rfl

/-- Characterization of `CompartmentRates.IsMovementRestricted`. -/
@[simp, grind =]
theorem isMovementRestricted_iff (r : CompartmentRates) :
    r.IsMovementRestricted ↔
      r.admissionState = 0 ∧
      r.admissionPrivate = 0 ∧
      r.transferStateToFederal = 0 ∧
      r.transferPrivateToFederal = 0 ∧
      r.transferFederalToState = 0 ∧
      r.transferFederalToPrivate = 0 ∧
      r.transferPrivateToState = 0 ∧
      r.transferStateToPrivate = 0 ∧
      r.graduationFederal = 0 := Iff.rfl

end CompartmentRates

/-- Standard **local asymptotic stability** of an equilibrium `x₀` for an autonomous ODE
`x' = f(x)` on a real normed space `E`: `x₀` is a rest point (`f x₀ = 0`), `x₀` is Lyapunov
stable, and all forward trajectories starting sufficiently close to `x₀` converge to `x₀` as
`t → ∞`. -/
def IsLocallyAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
    ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < ε) ∧
  (∃ δ₀ > 0, ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
    ‖x 0 - x₀‖ < δ₀ → Tendsto x atTop (𝓝 x₀))

/-- Defining equality for `IsLocallyAsymptoticallyStable`. -/
theorem isLocallyAsymptoticallyStable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) :
    IsLocallyAsymptoticallyStable f x₀ =
      (f x₀ = 0 ∧
       (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
         (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
         ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < ε) ∧
       (∃ δ₀ > 0, ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
         (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
         ‖x 0 - x₀‖ < δ₀ → Tendsto x atTop (𝓝 x₀))) := rfl

/-- Standard **global asymptotic stability** of an equilibrium `x₀` for an autonomous ODE
`x' = f(x)` on `E`: `x₀` is locally asymptotically stable and every forward trajectory on `[0, ∞)`
converges to `x₀` as `t → ∞`. -/
def IsGloballyAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) : Prop :=
  IsLocallyAsymptoticallyStable f x₀ ∧
  ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
    Tendsto x atTop (𝓝 x₀)

/-- Defining equality for `IsGloballyAsymptoticallyStable`. -/
theorem isGloballyAsymptoticallyStable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) :
    IsGloballyAsymptoticallyStable f x₀ =
      (IsLocallyAsymptoticallyStable f x₀ ∧
       ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
         (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
         Tendsto x atTop (𝓝 x₀)) := rfl

end Papers.arxiv_2409_02945
