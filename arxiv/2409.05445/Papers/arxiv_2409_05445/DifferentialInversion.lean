module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Differential Inversion of the
   Implicit Euler Method: Symbolic Analysis", arXiv:2409.05445,
   https://arxiv.org/abs/2409.05445v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05445.ImplicitEuler
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Black-Box, Partially Symbolic, and Fully Symbolic Differential Inversion of Implicit Euler

Formalizes the three differential inversion methods for the implicit Euler time-stepping map,
the LIFO Jacobian tape reversal, adjoint AD duality, exact dense operation and memory counts,
asymptotic complexity separation, and a concrete non-commuting 2D intended-domain witness under
standard Lean axioms:

1. **Black-box differential inversion**:
   `blackBoxDiffInverse` seeds vector tangent AD (`tangentAD`) with $I_n$ and solves the resulting
   linear system $E'(x_0) w = v$ (`jacobianMatrix_mulVec_blackBoxDiffInverse`,
   `eq_blackBoxDiffInverse_iff`), coinciding unconditionally with `differentialInverse`.
2. **Partially symbolic differential inversion**:
   chain-rule inversion formula for `implicitEulerLocalMap` and any
   `IsLocalImplicitEulerRealization` (`jacobianMatrix_implicitEulerLocalMap_eq`,
   `jacobianMatrix_eq_forwardMatrixProd_inv`, `jacobianMatrix_of_contDiff_localRealization`),
   forward propagation `partiallySymbolicJacobian`, `partiallySymbolicDiffInverse`, and
   LU-factored propagation via `IsMatrixLUFactorization`.
3. **Fully symbolic differential inversion and LIFO Jacobian tape**:
   order-reversing formula $(E'(x_0))^{-1} v = F'_{x_1} \cdots F'_{x_m} v$
   (`jacobianMatrix_inv_eq_reverseMatrixProd`, `differentialInverse_eq_reverseMatrixProd_mulVec`,
   `differentialInverse_eq_reverseMulVec`, `differentialInverse_of_contDiff_localRealization`),
   LIFO stack `pushJacobian`, `jacobianTape`, `popMultiplyTape`, matrix-inversion-free evaluation
   `fullySymbolicDiffInverse_eq_reverseMulVec`, and the three-algorithm equivalence
   `differentialInversion_three_algorithms_eq`.
4. **Adjoint AD duality and asymptotic complexity analysis**:
   structural duality between reverse-mode adjoint AD (`adjointAD_compositeProgram_snd`) and
   differential inversion (`adjointAD_differentialInversion_duality`), exact tape scalar memory and
   multiplication counts (`tapeScalarCount_jacobianTape`, `tapeMulCount_jacobianTape`), dense
   cost models (`implicitEulerSolveOps`, `blackBoxInversionOps`, `partiallySymbolicInversionOps`,
   `fullySymbolicInversionOps`), `IsBigO` and `IsLittleO` separations as $n \to \infty$, and exact
   $\mathcal{O}(p \cdot n^2)$ factor reduction (`fullySymbolicInversionOps_factor_reduction`).
5. **Non-commuting 2D intended-domain witness**:
   `exists_noncommuting_differentialInversion_witness` exhibiting a smooth time-dependent 2D ODE,
   2-step implicit Euler trajectory, local realization, explicit LU factorizations, and
   non-commuting residual Jacobians.

## Main declarations
- Black-box approach: `blackBoxDiffInverse`, `blackBoxDiffInverse_def`,
  `blackBoxDiffInverse_eq_differentialInverse`, `jacobianMatrix_mulVec_blackBoxDiffInverse`,
  `eq_blackBoxDiffInverse_iff`.
- Partially symbolic approach: `jacobianMatrix_implicitEulerLocalMap_eq`,
  `isDifferentiallyInvertibleAt_implicitEulerLocalMap`, `jacobianMatrix_eq_forwardMatrixProd_inv`,
  `isDifferentiallyInvertibleAt_of_isLocalImplicitEulerRealization`,
  `jacobianMatrix_of_contDiff_localRealization`,
  `isDifferentiallyInvertibleAt_of_contDiff_localRealization`, `partiallySymbolicJacobian`,
  `partiallySymbolicJacobian_zero`, `partiallySymbolicJacobian_succ`,
  `partiallySymbolicJacobian_eq_forwardMatrixProd`, `partiallySymbolicDiffInverse`,
  `IsMatrixLUFactorization`, `isUnit_lu_of_isMatrixLUFactorization`,
  `forwardMulMat_inv_lu_eq_partiallySymbolicJacobian`,
  `partiallySymbolicJacobian_eq_jacobianMatrix`,
  `partiallySymbolicDiffInverse_eq_differentialInverse`.
- Fully symbolic approach & LIFO tape: `jacobianMatrix_implicitEulerLocalMap_inv`,
  `differentialInverse_implicitEulerLocalMap`, `jacobianMatrix_inv_eq_reverseMatrixProd`,
  `differentialInverse_eq_reverseMatrixProd_mulVec`, `differentialInverse_eq_reverseMulVec`,
  `differentialInverse_of_contDiff_localRealization`, `pushJacobian`, `jacobianTape`,
  `jacobianTape_zero`, `jacobianTape_succ`, `jacobianTape_length`, `popMultiplyTape`,
  `fullySymbolicDiffInverse`, `fullySymbolicDiffInverse_eq_reverseMulVec`,
  `fullySymbolicDiffInverse_eq_reverseMatrixProd_mulVec`,
  `fullySymbolicDiffInverse_eq_differentialInverse`, `differentialInversion_three_algorithms_eq`.
- Adjoint duality & complexity: `adjointAD_compositeProgram_invJacobian_duality`,
  `adjointAD_differentialInversion_duality`,
  `adjointAD_differentialInversion_duality_of_localRealization`, `tapeScalarCount`,
  `tapeScalarCount_jacobianTape`, `tapeMulCount`, `tapeMulCount_jacobianTape`,
  `implicitEulerSolveOps`, `blackBoxInversionOps`, `partiallySymbolicInversionOps`,
  `fullySymbolicInversionOps`, `fullySymbolicInversionOps_isBigO`,
  `partiallySymbolicInversionOps_isBigO`, `blackBoxInversionOps_isBigO`,
  `fullySymbolicInversionOps_isLittleO_partiallySymbolic`,
  `partiallySymbolicInversionOps_isLittleO_blackBox`,
  `fullySymbolicInversionOps_isLittleO_blackBox`, `fullySymbolicInversionOps_factor_reduction`.
- Witness: `exists_noncommuting_differentialInversion_witness`.

## Source correspondence
Anchored to `paper.tex` (`arXiv:2409.05445v2`):
- `\label{sec:3}`, `\label{alg3.1}` (lines 311–345): `blackBoxDiffInverse`,
  `blackBoxDiffInverse_eq_differentialInverse`, `jacobianMatrix_mulVec_blackBoxDiffInverse`,
  `eq_blackBoxDiffInverse_iff`.
- `\label{lem:2}`, `\label{alg3.2}` (lines 346–405):
  `jacobianMatrix_implicitEulerLocalMap_eq`, `isDifferentiallyInvertibleAt_implicitEulerLocalMap`,
  `jacobianMatrix_eq_forwardMatrixProd_inv`,
  `isDifferentiallyInvertibleAt_of_isLocalImplicitEulerRealization`,
  `jacobianMatrix_of_contDiff_localRealization`,
  `isDifferentiallyInvertibleAt_of_contDiff_localRealization`, `partiallySymbolicJacobian`,
  `partiallySymbolicDiffInverse`, `IsMatrixLUFactorization`,
  `isUnit_lu_of_isMatrixLUFactorization`, `forwardMulMat_inv_lu_eq_partiallySymbolicJacobian`,
  `partiallySymbolicJacobian_eq_jacobianMatrix`,
  `partiallySymbolicDiffInverse_eq_differentialInverse`.
- `\label{Einv}`, C++ tape (lines 406–462, 628–652):
  `jacobianMatrix_implicitEulerLocalMap_inv`, `differentialInverse_implicitEulerLocalMap`,
  `jacobianMatrix_inv_eq_reverseMatrixProd`, `differentialInverse_eq_reverseMatrixProd_mulVec`,
  `differentialInverse_eq_reverseMulVec`, `differentialInverse_of_contDiff_localRealization`,
  `pushJacobian`, `jacobianTape`, `popMultiplyTape`, `fullySymbolicDiffInverse`,
  `fullySymbolicDiffInverse_eq_reverseMulVec`,
  `fullySymbolicDiffInverse_eq_reverseMatrixProd_mulVec`,
  `fullySymbolicDiffInverse_eq_differentialInverse`, `differentialInversion_three_algorithms_eq`.
- Abstract,
  `\label{sec:6}` (lines 67–69, 305, 318–319, 402–404, 435–450, 731):
  `adjointAD_compositeProgram_invJacobian_duality`, `adjointAD_differentialInversion_duality`,
  `tapeScalarCount`, `tapeMulCount`, `implicitEulerSolveOps`, `blackBoxInversionOps`,
  `partiallySymbolicInversionOps`, `fullySymbolicInversionOps`,
  `fullySymbolicInversionOps_isBigO`, `partiallySymbolicInversionOps_isBigO`,
  `blackBoxInversionOps_isBigO`, `fullySymbolicInversionOps_isLittleO_partiallySymbolic`,
  `partiallySymbolicInversionOps_isLittleO_blackBox`, `fullySymbolicInversionOps_factor_reduction`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2409_05445

/-! ### 1. Black-Box Differential Inversion -/

section BlackBoxDifferentialInversion

variable {n : ℕ}

/-- Black-box differential inverse computed by seeding vector tangent AD with the identity
matrix $I_n$ and solving the linear system $\dot{X}_m w = v$ with $\dot{X}_m = E'(x_0)$. -/
noncomputable def blackBoxDiffInverse (E : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ v : Fin n → ℝ) :
    Fin n → ℝ :=
  ((tangentAD E x₀ (1 : Matrix (Fin n) (Fin n) ℝ)).2)⁻¹ *ᵥ v

theorem blackBoxDiffInverse_def (E : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ v : Fin n → ℝ) :
    blackBoxDiffInverse E x₀ v =
      ((tangentAD E x₀ (1 : Matrix (Fin n) (Fin n) ℝ)).2)⁻¹ *ᵥ v := rfl

@[grind =] theorem blackBoxDiffInverse_apply (E : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ v : Fin n → ℝ)
    (i : Fin n) :
    blackBoxDiffInverse E x₀ v i =
      (((tangentAD E x₀ (1 : Matrix (Fin n) (Fin n) ℝ)).2)⁻¹ *ᵥ v) i := rfl

/-- Black-box differential inversion equals `differentialInverse E x₀ v` unconditionally. -/
@[simp, grind =] theorem blackBoxDiffInverse_eq_differentialInverse
    (E : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ v : Fin n → ℝ) :
    blackBoxDiffInverse E x₀ v = differentialInverse E x₀ v := by
  rw [blackBoxDiffInverse_def, tangentAD_snd_one, differentialInverse_def]

/-- Linear-system correctness: $E'(x_0) \cdot \mathrm{blackBoxDiffInverse}(E, x_0, v) = v$ when
$E$ is differentially invertible at $x_0$. -/
theorem jacobianMatrix_mulVec_blackBoxDiffInverse {E : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (hInv : IsDifferentiallyInvertibleAt E x₀) (v : Fin n → ℝ) :
    NumericalAnalysis.jacobianMatrix E x₀ *ᵥ blackBoxDiffInverse E x₀ v = v := by
  rw [blackBoxDiffInverse_eq_differentialInverse, jacobianMatrix_mulVec_differentialInverse hInv]

/-- Left-inverse property of `blackBoxDiffInverse` when `E` is differentially invertible at
`x₀`. -/
theorem blackBoxDiffInverse_jacobianMatrix_mulVec {E : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (hInv : IsDifferentiallyInvertibleAt E x₀) (w : Fin n → ℝ) :
    blackBoxDiffInverse E x₀ (NumericalAnalysis.jacobianMatrix E x₀ *ᵥ w) = w := by
  rw [blackBoxDiffInverse_eq_differentialInverse, differentialInverse_jacobianMatrix_mulVec hInv]

/-- Unique characterization of `blackBoxDiffInverse` as the solution $w$ to $E'(x_0) w = v$. -/
theorem eq_blackBoxDiffInverse_iff {E : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ w v : Fin n → ℝ}
    (hInv : IsDifferentiallyInvertibleAt E x₀) :
    w = blackBoxDiffInverse E x₀ v ↔ NumericalAnalysis.jacobianMatrix E x₀ *ᵥ w = v := by
  rw [blackBoxDiffInverse_eq_differentialInverse, eq_differentialInverse_iff hInv]

end BlackBoxDifferentialInversion

/-! ### 2. Partially Symbolic Differential Inversion -/

section PartiallySymbolic

private theorem isUnit_nonsing_inv_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : IsUnit A⁻¹ :=
  IsUnit.of_mul_eq_one A (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA))

section ForwardFactorization

variable {m n : ℕ} {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}

/-- Chain-rule Jacobian formula for `implicitEulerLocalMap` along an exact trajectory `x`:
$E_{\mathrm{loc}}'(x_0) = (F'_{x_m})^{-1} \cdots (F'_{x_1})^{-1}$. -/
theorem jacobianMatrix_implicitEulerLocalMap_eq (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    NumericalAnalysis.jacobianMatrix (implicitEulerLocalMap hStrict hUnit) (x 0) =
      forwardMatrixProd
        (fun i ↦ (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹) := by
  rw [implicitEulerLocalMap_def]
  have hDiff : ∀ i : Fin m, DifferentiableAt ℝ (implicitEulerLocalStep hStrict hUnit i)
      (compositeState (implicitEulerLocalStep hStrict hUnit) (x 0) i.castSucc) := fun i ↦ by
    rw [compositeState_implicitEulerLocalStep hTraj]
    exact differentiableAt_implicitEulerLocalStep hTraj hStrict hUnit i
  rw [jacobianMatrix_compositeProgram hDiff]
  congr 1
  ext i r c : 3
  rw [elementalJacobian_def, compositeState_implicitEulerLocalStep hTraj,
    jacobianMatrix_implicitEulerLocalStep hTraj hStrict hUnit i]

/-- Differential invertibility of `implicitEulerLocalMap` at `x 0` whenever each residual step
Jacobian along `x` is invertible. -/
theorem isDifferentiallyInvertibleAt_implicitEulerLocalMap
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    IsDifferentiallyInvertibleAt (implicitEulerLocalMap hStrict hUnit) (x 0) := by
  rw [isDifferentiallyInvertibleAt_iff]
  refine ⟨differentiableAt_implicitEulerLocalMap hTraj hStrict hUnit, ?_⟩
  rw [jacobianMatrix_implicitEulerLocalMap_eq hTraj hStrict hUnit, isUnit_forwardMatrixProd_iff]
  exact fun i ↦ isUnit_nonsing_inv_of_isUnit (hUnit i)

/-- Chain-rule Jacobian formula for any local implicit Euler realization `E` around `x`. -/
theorem jacobianMatrix_eq_forwardMatrixProd_inv (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    NumericalAnalysis.jacobianMatrix E (x 0) =
      forwardMatrixProd
        (fun i ↦ (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹) := by
  rw [jacobianMatrix_of_isLocalImplicitEulerRealization hTraj hStrict hUnit hReal,
    jacobianMatrix_implicitEulerLocalMap_eq hTraj hStrict hUnit]

/-- Differential invertibility at `x 0` of any local implicit Euler realization `E` around `x`. -/
theorem isDifferentiallyInvertibleAt_of_isLocalImplicitEulerRealization
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    IsDifferentiallyInvertibleAt E (x 0) := by
  rw [isDifferentiallyInvertibleAt_iff]
  refine ⟨differentiableAt_of_isLocalImplicitEulerRealization hTraj hStrict hUnit hReal, ?_⟩
  rw [jacobianMatrix_eq_forwardMatrixProd_inv hTraj hStrict hUnit hReal,
    isUnit_forwardMatrixProd_iff]
  exact fun i ↦ isUnit_nonsing_inv_of_isUnit (hUnit i)

/-- Smooth ($C^1$) specialization of the forward Jacobian factorization for any local implicit
Euler realization `E` around `x`. -/
theorem jacobianMatrix_of_contDiff_localRealization (hG : ContDiff ℝ 1 G)
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    NumericalAnalysis.jacobianMatrix E (x 0) =
      forwardMatrixProd
        (fun i ↦ (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹) :=
  jacobianMatrix_eq_forwardMatrixProd_inv hTraj
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff hG _ _) hUnit hReal

/-- Smooth ($C^1$) specialization of differential invertibility for any local implicit Euler
realization `E` around `x`. -/
theorem isDifferentiallyInvertibleAt_of_contDiff_localRealization (hG : ContDiff ℝ 1 G)
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    IsDifferentiallyInvertibleAt E (x 0) :=
  isDifferentiallyInvertibleAt_of_isLocalImplicitEulerRealization hTraj
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff hG _ _) hUnit hReal

end ForwardFactorization

section PartiallySymbolicPropagation

variable {m n : ℕ}

private theorem uniformStepSize_mul_div_self (t : ℝ) {m : ℕ} (hm : m ≠ 0) :
    uniformStepSize ((m : ℝ) * uniformStepSize t (m + 1)) m = uniformStepSize t (m + 1) := by
  rw [uniformStepSize_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm)]

private theorem stepTime_castSucc_eq {m : ℕ} (Δt : ℝ) (i : Fin m) :
    stepTime Δt i.castSucc = stepTime Δt i := rfl

private theorem eulerResidualJacobian_castSucc_eq {m n : ℕ}
    (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m) (y : Fin n → ℝ) :
    eulerResidualJacobian G Δt i.castSucc y = eulerResidualJacobian G Δt i y := rfl

/-- Partially symbolic Jacobian accumulation $\dot{X}_m$ formed by forward multiplication of the
inverse step residual Jacobians starting from $I_n$. -/
noncomputable def partiallySymbolicJacobian (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  forwardMulMat (fun i ↦ (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹) 1

theorem partiallySymbolicJacobian_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) :
    partiallySymbolicJacobian G t x =
      forwardMulMat (fun i ↦ (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹) 1 :=
  rfl

/-- Base case ($m = 0$): `partiallySymbolicJacobian` is the identity matrix $I_n$. -/
@[simp, grind =] theorem partiallySymbolicJacobian_zero (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin 1 → (Fin n → ℝ)) :
    partiallySymbolicJacobian G t x = 1 := by
  rw [partiallySymbolicJacobian_def, forwardMulMat_zero]

/-- Step recurrence for `partiallySymbolicJacobian` peeling off the last time step. -/
theorem partiallySymbolicJacobian_succ (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 2) → (Fin n → ℝ)) :
    partiallySymbolicJacobian G t x =
      (eulerResidualJacobian G (uniformStepSize t (m + 1)) (Fin.last m)
          (x (Fin.last m).succ))⁻¹ *
        partiallySymbolicJacobian G ((m : ℝ) * uniformStepSize t (m + 1))
          (fun i : Fin (m + 1) ↦ x i.castSucc) := by
  rw [partiallySymbolicJacobian_def, forwardMulMat_succ, partiallySymbolicJacobian_def]
  congr 1
  cases m with
  | zero => simp
  | succ k =>
    congr 1
    ext i r c : 3
    rw [uniformStepSize_mul_div_self t (Nat.succ_ne_zero k), Fin.succ_castSucc,
      eulerResidualJacobian_castSucc_eq]

/-- Partially symbolic forward sweep equals `forwardMatrixProd` of inverse step residual
Jacobians. -/
theorem partiallySymbolicJacobian_eq_forwardMatrixProd (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin (m + 1) → (Fin n → ℝ)) :
    partiallySymbolicJacobian G t x =
      forwardMatrixProd
        (fun i ↦ (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹) := by
  rw [partiallySymbolicJacobian_def, forwardMulMat_eq_forwardMatrixProd_mul, Matrix.mul_one]

/-- Partially symbolic differential inverse computed by inverting the forward-accumulated
Jacobian `partiallySymbolicJacobian` and applying it to `v`. -/
noncomputable def partiallySymbolicDiffInverse (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (v : Fin n → ℝ) : Fin n → ℝ :=
  (partiallySymbolicJacobian G t x)⁻¹ *ᵥ v

theorem partiallySymbolicDiffInverse_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    partiallySymbolicDiffInverse G t x v = (partiallySymbolicJacobian G t x)⁻¹ *ᵥ v := rfl

/-- Base case ($m = 0$): `partiallySymbolicDiffInverse` returns `v`. -/
@[simp, grind =] theorem partiallySymbolicDiffInverse_zero (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin 1 → (Fin n → ℝ)) (v : Fin n → ℝ) :
    partiallySymbolicDiffInverse G t x v = v := by
  have hInvOne : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one _)
  rw [partiallySymbolicDiffInverse_def, partiallySymbolicJacobian_zero, hInvOne, Matrix.one_mulVec]

/-- Matrix LU factorization predicate: `L` is lower triangular, `U` is upper triangular, and
`L * U = A`. -/
def IsMatrixLUFactorization (A L U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L.BlockTriangular OrderDual.toDual ∧ U.BlockTriangular id ∧ L * U = A

theorem isMatrixLUFactorization_def (A L U : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixLUFactorization A L U =
      (L.BlockTriangular OrderDual.toDual ∧ U.BlockTriangular id ∧ L * U = A) := rfl

@[simp, grind =] theorem isMatrixLUFactorization_iff {A L U : Matrix (Fin n) (Fin n) ℝ} :
    IsMatrixLUFactorization A L U ↔
      L.BlockTriangular OrderDual.toDual ∧ U.BlockTriangular id ∧ L * U = A := Iff.rfl

/-- Lower triangularity extracted from `IsMatrixLUFactorization`. -/
theorem IsMatrixLUFactorization.isLowerTriangular {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) : L.BlockTriangular OrderDual.toDual := h.1

/-- Upper triangularity extracted from `IsMatrixLUFactorization`. -/
theorem IsMatrixLUFactorization.isUpperTriangular {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) : U.BlockTriangular id := h.2.1

/-- Product identity `L * U = A` extracted from `IsMatrixLUFactorization`. -/
theorem IsMatrixLUFactorization.mul_eq {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) : L * U = A := h.2.2

/-- Invertibility of `A = L * U` implies invertibility of the lower factor `L`. -/
theorem IsMatrixLUFactorization.isUnit_left {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) (hA : IsUnit A) : IsUnit L := by
  have hDetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hMul : L.det * U.det ≠ 0 := by rw [← Matrix.det_mul, h.mul_eq]; exact hDetA
  exact (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hMul))

/-- Invertibility of `A = L * U` implies invertibility of the upper factor `U`. -/
theorem IsMatrixLUFactorization.isUnit_right {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) (hA : IsUnit A) : IsUnit U := by
  have hDetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hMul : L.det * U.det ≠ 0 := by rw [← Matrix.det_mul, h.mul_eq]; exact hDetA
  exact (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hMul))

/-- Every diagonal entry of `L` in an LU factorization of an invertible matrix is nonzero. -/
theorem IsMatrixLUFactorization.diag_left_ne_zero {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) (hA : IsUnit A) (k : Fin n) : L k k ≠ 0 := by
  have hDetL : L.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det L).mp (h.isUnit_left hA))
  exact (Matrix.IsLowerTriangular.det_ne_zero_iff h.isLowerTriangular).mp hDetL k

/-- Every diagonal entry of `U` in an LU factorization of an invertible matrix is nonzero. -/
theorem IsMatrixLUFactorization.diag_right_ne_zero {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) (hA : IsUnit A) (k : Fin n) : U k k ≠ 0 := by
  have hDetU : U.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det U).mp (h.isUnit_right hA))
  exact (Matrix.IsUpperTriangular.det_ne_zero_iff h.isUpperTriangular).mp hDetU k

/-- Order-reversing inversion $A^{-1} = U^{-1} L^{-1}$ for an LU factorization of an invertible
matrix. -/
theorem IsMatrixLUFactorization.inv_eq {A L U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsMatrixLUFactorization A L U) (hA : IsUnit A) : A⁻¹ = U⁻¹ * L⁻¹ := by
  have hDetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp (h.isUnit_left hA)
  have hDetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp (h.isUnit_right hA)
  refine Matrix.inv_eq_left_inv ?_
  rw [← h.mul_eq, Matrix.mul_assoc, ← Matrix.mul_assoc L⁻¹,
    Matrix.nonsing_inv_mul L hDetL, Matrix.one_mul, Matrix.nonsing_inv_mul U hDetU]

/-- Step-wise LU factor invertibility along an implicit Euler trajectory. -/
theorem isUnit_lu_of_isMatrixLUFactorization {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ}
    {x : Fin (m + 1) → (Fin n → ℝ)} {L U : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hLU : ∀ i : Fin m,
      IsMatrixLUFactorization (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))
        (L i) (U i))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    (∀ i : Fin m, IsUnit (L i)) ∧ (∀ i : Fin m, IsUnit (U i)) :=
  ⟨fun i ↦ (hLU i).isUnit_left (hUnit i), fun i ↦ (hLU i).isUnit_right (hUnit i)⟩

/-- LU-factored forward propagation `(U i)⁻¹ * (L i)⁻¹` starting from `1` coincides with
`partiallySymbolicJacobian G t x`. -/
theorem forwardMulMat_inv_lu_eq_partiallySymbolicJacobian
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {L U : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hLU : ∀ i : Fin m,
      IsMatrixLUFactorization (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))
        (L i) (U i))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    forwardMulMat (fun i ↦ (U i)⁻¹ * (L i)⁻¹) 1 = partiallySymbolicJacobian G t x := by
  rw [partiallySymbolicJacobian_def]
  congr 1
  ext i r c : 3
  rw [(hLU i).inv_eq (hUnit i)]

/-- Correctness of partially symbolic Jacobian accumulation against any local implicit Euler
realization `E`. -/
theorem partiallySymbolicJacobian_eq_jacobianMatrix {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ}
    {x : Fin (m + 1) → (Fin n → ℝ)} {E : (Fin n → ℝ) → (Fin n → ℝ)}
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E) :
    partiallySymbolicJacobian G t x = NumericalAnalysis.jacobianMatrix E (x 0) := by
  rw [partiallySymbolicJacobian_eq_forwardMatrixProd,
    jacobianMatrix_eq_forwardMatrixProd_inv hTraj hStrict hUnit hReal]

/-- Correctness of partially symbolic differential inversion against `differentialInverse E (x 0) v`
for any local implicit Euler realization `E`. -/
theorem partiallySymbolicDiffInverse_eq_differentialInverse
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E) (v : Fin n → ℝ) :
    partiallySymbolicDiffInverse G t x v = differentialInverse E (x 0) v := by
  rw [partiallySymbolicDiffInverse_def,
    partiallySymbolicJacobian_eq_jacobianMatrix hTraj hStrict hUnit hReal,
    differentialInverse_def]

/-- Smooth ($C^1$) specialization of `partiallySymbolicDiffInverse_eq_differentialInverse`. -/
theorem partiallySymbolicDiffInverse_of_contDiff_localRealization
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hG : ContDiff ℝ 1 G)
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E) (v : Fin n → ℝ) :
    partiallySymbolicDiffInverse G t x v = differentialInverse E (x 0) v :=
  partiallySymbolicDiffInverse_eq_differentialInverse hTraj
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff hG _ _) hUnit hReal v

end PartiallySymbolicPropagation

end PartiallySymbolic

/-! ### 3. Fully Symbolic Differential Inversion and LIFO Jacobian Tape -/

section FullySymbolic

section ReverseFormula

variable {m n : ℕ} {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}

/-- Order-reversing inverse Jacobian formula for `implicitEulerLocalMap`:
$(E_{\mathrm{loc}}'(x_0))^{-1} = F'_{x_1} \cdots F'_{x_m}$. -/
theorem jacobianMatrix_implicitEulerLocalMap_inv (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    (NumericalAnalysis.jacobianMatrix (implicitEulerLocalMap hStrict hUnit) (x 0))⁻¹ =
      reverseMatrixProd
        (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) := by
  rw [jacobianMatrix_implicitEulerLocalMap_eq hTraj hStrict hUnit, forwardMatrixProd_inv_inv hUnit]

/-- Fully symbolic differential inverse formula for `implicitEulerLocalMap`. -/
theorem differentialInverse_implicitEulerLocalMap (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (v : Fin n → ℝ) :
    differentialInverse (implicitEulerLocalMap hStrict hUnit) (x 0) v =
      reverseMatrixProd
          (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) *ᵥ v := by
  rw [differentialInverse_def, jacobianMatrix_implicitEulerLocalMap_inv hTraj hStrict hUnit]

/-- Inverse Jacobian of any local implicit Euler realization `E` equals the reverse matrix
product of the step residual Jacobians without matrix inversions. -/
theorem jacobianMatrix_inv_eq_reverseMatrixProd (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    (NumericalAnalysis.jacobianMatrix E (x 0))⁻¹ =
      reverseMatrixProd
        (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) := by
  rw [jacobianMatrix_eq_forwardMatrixProd_inv hTraj hStrict hUnit hReal,
    forwardMatrixProd_inv_inv hUnit]

/-- Fully symbolic differential inverse of any local implicit Euler realization `E` as a reverse
matrix product applied to `v`. -/
theorem differentialInverse_eq_reverseMatrixProd_mulVec
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E)
    (v : Fin n → ℝ) :
    differentialInverse E (x 0) v =
      reverseMatrixProd
          (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) *ᵥ v := by
  rw [differentialInverse_def, jacobianMatrix_inv_eq_reverseMatrixProd hTraj hStrict hUnit hReal]

/-- Matrix-free right-associated sweep form of the fully symbolic differential inverse. -/
theorem differentialInverse_eq_reverseMulVec (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E)
    (v : Fin n → ℝ) :
    differentialInverse E (x 0) v =
      reverseMulVec (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) v := by
  rw [differentialInverse_eq_reverseMatrixProd_mulVec hTraj hStrict hUnit hReal,
    reverseMatrixProd_mulVec]

/-- Smooth ($C^1$) specialization of the fully symbolic differential inverse formula. -/
theorem differentialInverse_of_contDiff_localRealization (hG : ContDiff ℝ 1 G)
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E)
    (v : Fin n → ℝ) :
    differentialInverse E (x 0) v =
      reverseMatrixProd
          (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) *ᵥ v :=
  differentialInverse_eq_reverseMatrixProd_mulVec hTraj
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff hG _ _) hUnit hReal v

/-- Smooth ($C^1$) specialization in right-associated `reverseMulVec` form. -/
theorem differentialInverse_reverseMulVec_of_contDiff_localRealization (hG : ContDiff ℝ 1 G)
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E)
    (v : Fin n → ℝ) :
    differentialInverse E (x 0) v =
      reverseMulVec (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) v :=
  differentialInverse_eq_reverseMulVec hTraj
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff hG _ _) hUnit hReal v

end ReverseFormula

section LIFOTape

variable {m n : ℕ}

/-- Push a residual Jacobian matrix `A` onto the top of a LIFO Jacobian tape stack. -/
def pushJacobian (tape : List (Matrix (Fin n) (Fin n) ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) :
    List (Matrix (Fin n) (Fin n) ℝ) :=
  A :: tape

theorem pushJacobian_def (tape : List (Matrix (Fin n) (Fin n) ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) :
    pushJacobian tape A = A :: tape := rfl

@[simp, grind =] theorem pushJacobian_apply (tape : List (Matrix (Fin n) (Fin n) ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) : pushJacobian tape A = A :: tape := rfl

/-- LIFO Jacobian tape accumulated during the forward implicit Euler sweep by pushing each
step's residual Jacobian $F'_{x_i}(x_i, x_{i-1}, \Delta t)$. -/
noncomputable def jacobianTape (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) : List (Matrix (Fin n) (Fin n) ℝ) :=
  Fin.foldl m (fun tape i ↦
    pushJacobian tape (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) []

theorem jacobianTape_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) :
    jacobianTape G t x = Fin.foldl m (fun tape i ↦
      pushJacobian tape (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) [] := rfl

/-- Empty tape for $m = 0$ time steps. -/
@[simp] theorem jacobianTape_zero (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin 1 → (Fin n → ℝ)) : jacobianTape G t x = [] := by
  rw [jacobianTape_def, Fin.foldl_zero]

/-- Step recurrence for `jacobianTape` pushing the final step's residual Jacobian onto the
prefix tape. -/
@[simp] theorem jacobianTape_succ (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 2) → (Fin n → ℝ)) :
    jacobianTape G t x =
      pushJacobian
        (jacobianTape G ((m : ℝ) * uniformStepSize t (m + 1))
          (fun i : Fin (m + 1) ↦ x i.castSucc))
        (eulerResidualJacobian G (uniformStepSize t (m + 1)) (Fin.last m)
          (x (Fin.last m).succ)) := by
  rw [jacobianTape_def, Fin.foldl_succ_last, jacobianTape_def]
  congr 1
  cases m with
  | zero => simp
  | succ k =>
    congr 1
    funext tape i
    rw [uniformStepSize_mul_div_self t (Nat.succ_ne_zero k), Fin.succ_castSucc,
      eulerResidualJacobian_castSucc_eq]

private theorem length_foldl_pushJacobian {k : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (tape : List (Matrix (Fin n) (Fin n) ℝ)) :
    (Fin.foldl k (fun acc i ↦ pushJacobian acc (M i)) tape).length = tape.length + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.foldl_succ_last, pushJacobian_apply, List.length_cons, ih]; omega

/-- Exact stack length of `jacobianTape` equals the number of time steps `m`. -/
@[simp, grind =] theorem jacobianTape_length (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) : (jacobianTape G t x).length = m := by
  rw [jacobianTape_def, length_foldl_pushJacobian, List.length_nil, zero_add]

/-- Reverse LIFO sweep popping each residual Jacobian off `tape` and multiplying it onto the
accumulator vector `v`. -/
def popMultiplyTape (tape : List (Matrix (Fin n) (Fin n) ℝ)) (v : Fin n → ℝ) : Fin n → ℝ :=
  tape.foldl (fun w M ↦ M *ᵥ w) v

theorem popMultiplyTape_def (tape : List (Matrix (Fin n) (Fin n) ℝ)) (v : Fin n → ℝ) :
    popMultiplyTape tape v = tape.foldl (fun w M ↦ M *ᵥ w) v := rfl

@[simp, grind =] theorem popMultiplyTape_nil (v : Fin n → ℝ) : popMultiplyTape [] v = v := rfl

@[simp, grind =] theorem popMultiplyTape_cons (A : Matrix (Fin n) (Fin n) ℝ)
    (tape : List (Matrix (Fin n) (Fin n) ℝ)) (v : Fin n → ℝ) :
    popMultiplyTape (A :: tape) v = popMultiplyTape tape (A *ᵥ v) := rfl

/-- Fully symbolic differential inversion via LIFO tape reversal without any matrix inversions. -/
noncomputable def fullySymbolicDiffInverse (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (v : Fin n → ℝ) : Fin n → ℝ :=
  popMultiplyTape (jacobianTape G t x) v

theorem fullySymbolicDiffInverse_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    fullySymbolicDiffInverse G t x v = popMultiplyTape (jacobianTape G t x) v := rfl

@[simp, grind =] theorem fullySymbolicDiffInverse_zero (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin 1 → (Fin n → ℝ)) (v : Fin n → ℝ) :
    fullySymbolicDiffInverse G t x v = v := by
  rw [fullySymbolicDiffInverse_def, jacobianTape_zero, popMultiplyTape_nil]

private theorem popMultiplyTape_foldl_pushJacobian {k : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    popMultiplyTape (Fin.foldl k (fun tape i ↦ pushJacobian tape (M i)) []) v =
      reverseMulVec M v := by
  induction k generalizing v with
  | zero => simp [popMultiplyTape_nil, reverseMulVec_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, pushJacobian_apply, popMultiplyTape_cons, ih, reverseMulVec_succ_last]

/-- Unconditional equivalence between LIFO tape evaluation `fullySymbolicDiffInverse` and the
right-associated reverse matrix-vector sweep `reverseMulVec` (requiring no matrix inversions). -/
theorem fullySymbolicDiffInverse_eq_reverseMulVec (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    fullySymbolicDiffInverse G t x v =
      reverseMulVec (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) v := by
  rw [fullySymbolicDiffInverse_def, jacobianTape_def]
  exact popMultiplyTape_foldl_pushJacobian _ v

/-- Unconditional matrix-product representation of `fullySymbolicDiffInverse`. -/
theorem fullySymbolicDiffInverse_eq_reverseMatrixProd_mulVec
    (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (x : Fin (m + 1) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    fullySymbolicDiffInverse G t x v =
      reverseMatrixProd
          (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) *ᵥ v := by
  rw [fullySymbolicDiffInverse_eq_reverseMulVec, reverseMatrixProd_mulVec]

/-- Correctness of the LIFO tape method against `differentialInverse E (x 0) v` for any local
implicit Euler realization `E`. -/
theorem fullySymbolicDiffInverse_eq_differentialInverse
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E) (v : Fin n → ℝ) :
    fullySymbolicDiffInverse G t x v = differentialInverse E (x 0) v := by
  rw [fullySymbolicDiffInverse_eq_reverseMulVec,
    differentialInverse_eq_reverseMulVec hTraj hStrict hUnit hReal]

/-- Smooth ($C^1$) specialization of `fullySymbolicDiffInverse_eq_differentialInverse`. -/
theorem fullySymbolicDiffInverse_of_contDiff_localRealization
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hG : ContDiff ℝ 1 G)
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E) (v : Fin n → ℝ) :
    fullySymbolicDiffInverse G t x v = differentialInverse E (x 0) v :=
  fullySymbolicDiffInverse_eq_differentialInverse hTraj
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff hG _ _) hUnit hReal v

/-- Master equivalence: the black-box, partially symbolic, and fully symbolic differential
inversion algorithms all compute the exact same vector `differentialInverse E (x 0) v`. -/
theorem differentialInversion_three_algorithms_eq
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E) (v : Fin n → ℝ) :
    blackBoxDiffInverse E (x 0) v = differentialInverse E (x 0) v ∧
      partiallySymbolicDiffInverse G t x v = differentialInverse E (x 0) v ∧
      fullySymbolicDiffInverse G t x v = differentialInverse E (x 0) v :=
  ⟨blackBoxDiffInverse_eq_differentialInverse E (x 0) v,
    partiallySymbolicDiffInverse_eq_differentialInverse hTraj hStrict hUnit hReal v,
    fullySymbolicDiffInverse_eq_differentialInverse hTraj hStrict hUnit hReal v⟩

/-- Smooth ($C^1$) specialization of the three-algorithm equivalence. -/
theorem differentialInversion_three_algorithms_eq_of_contDiff
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hG : ContDiff ℝ 1 G)
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E) (v : Fin n → ℝ) :
    blackBoxDiffInverse E (x 0) v = differentialInverse E (x 0) v ∧
      partiallySymbolicDiffInverse G t x v = differentialInverse E (x 0) v ∧
      fullySymbolicDiffInverse G t x v = differentialInverse E (x 0) v :=
  differentialInversion_three_algorithms_eq hTraj
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff hG _ _) hUnit hReal v

end LIFOTape

end FullySymbolic

/-! ### 4. Adjoint AD Duality and Asymptotic Complexity Analysis -/

section AdjointDualityAndComplexity

section AdjointDuality

variable {m n k : ℕ}

/-- Transpose commutes with matrix inversion for invertible matrices over `ℝ`. -/
theorem transpose_inv_eq_inv_transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    (A⁻¹)ᵀ = (Aᵀ)⁻¹ := by
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hDet, Matrix.transpose_one]

/-- Structural duality for a general composite program whose elemental Jacobians are $A_i^{-1}$:
adjoint AD propagates $A_i^{-\mathsf{T}}$ in reverse via `reverseMulMat`, while differential
inversion propagates $(A_i^{-1})^{-1} = A_i$ in reverse via `reverseMulVec`. -/
theorem adjointAD_compositeProgram_invJacobian_duality
    {s : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hDiff : ∀ i : Fin m, DifferentiableAt ℝ (s i) (compositeState s x₀ i.castSucc))
    (hUnit : ∀ i : Fin m, IsUnit (A i))
    (hJac : ∀ i : Fin m, elementalJacobian s x₀ i = (A i)⁻¹)
    (Ybar : Matrix (Fin n) (Fin k) ℝ) (v : Fin n → ℝ) :
    (adjointAD (compositeProgram s) x₀ Ybar).2 =
        reverseMulMat (fun i ↦ ((A i)⁻¹)ᵀ) Ybar ∧
      (adjointAD (compositeProgram s) x₀ Ybar).2 =
        reverseMulMat (fun i ↦ ((A i)ᵀ)⁻¹) Ybar ∧
      IsDifferentiallyInvertibleAt (compositeProgram s) x₀ ∧
      differentialInverse (compositeProgram s) x₀ v = reverseMulVec A v := by
  have hElem : ∀ i : Fin m, IsUnit (elementalJacobian s x₀ i) := fun i ↦ by
    rw [hJac i]; exact isUnit_nonsing_inv_of_isUnit (hUnit i)
  have hInv : IsDifferentiallyInvertibleAt (compositeProgram s) x₀ :=
    (isDifferentiallyInvertibleAt_compositeProgram_iff hDiff).mpr hElem
  have hAdj : (adjointAD (compositeProgram s) x₀ Ybar).2 =
      reverseMulMat (fun i ↦ ((A i)⁻¹)ᵀ) Ybar := by
    rw [adjointAD_compositeProgram_snd hDiff Ybar]
    congr 1; ext i r c : 3; rw [hJac i]
  have hAdjT : (adjointAD (compositeProgram s) x₀ Ybar).2 =
      reverseMulMat (fun i ↦ ((A i)ᵀ)⁻¹) Ybar := by
    rw [hAdj]; congr 1; ext i r c : 3; rw [transpose_inv_eq_inv_transpose (hUnit i)]
  have hDiffInv : differentialInverse (compositeProgram s) x₀ v = reverseMulVec A v := by
    rw [differentialInverse_compositeProgram hDiff hInv v]
    congr 1; ext i r c : 3
    rw [hJac i, Matrix.inv_eq_right_inv
      (Matrix.nonsing_inv_mul (A i) ((Matrix.isUnit_iff_isUnit_det _).mp (hUnit i)))]
  exact ⟨hAdj, hAdjT, hInv, hDiffInv⟩

/-- Adjoint AD vs. fully symbolic differential inversion duality for `implicitEulerLocalMap`:
adjoint AD propagates $(F'_{x_i})^{-\mathsf{T}}$ in reverse via `reverseMulMat`, while
`fullySymbolicDiffInverse` propagates $F'_{x_i}$ in reverse via `reverseMulVec`. -/
theorem adjointAD_differentialInversion_duality {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ}
    {x : Fin (m + 1) → (Fin n → ℝ)} (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (Ybar : Matrix (Fin n) (Fin k) ℝ) (v : Fin n → ℝ) :
    (adjointAD (implicitEulerLocalMap hStrict hUnit) (x 0) Ybar).2 =
        reverseMulMat
          (fun i ↦ ((eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹)ᵀ) Ybar ∧
      fullySymbolicDiffInverse G t x v =
        reverseMulVec (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) v ∧
      fullySymbolicDiffInverse G t x v =
        differentialInverse (implicitEulerLocalMap hStrict hUnit) (x 0) v := by
  have hDiff : ∀ i : Fin m, DifferentiableAt ℝ (implicitEulerLocalStep hStrict hUnit i)
      (compositeState (implicitEulerLocalStep hStrict hUnit) (x 0) i.castSucc) := fun i ↦ by
    rw [compositeState_implicitEulerLocalStep hTraj]
    exact differentiableAt_implicitEulerLocalStep hTraj hStrict hUnit i
  have hJac : ∀ i : Fin m,
      elementalJacobian (implicitEulerLocalStep hStrict hUnit) (x 0) i =
        (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹ := fun i ↦ by
    rw [elementalJacobian_def, compositeState_implicitEulerLocalStep hTraj,
      jacobianMatrix_implicitEulerLocalStep hTraj hStrict hUnit i]
  have hDual := adjointAD_compositeProgram_invJacobian_duality hDiff hUnit hJac Ybar v
  rw [← implicitEulerLocalMap_def] at hDual
  refine ⟨hDual.1, fullySymbolicDiffInverse_eq_reverseMulVec G t x v, ?_⟩
  rw [fullySymbolicDiffInverse_eq_reverseMulVec, ← hDual.2.2.2]

/-- Adjoint AD vs. fully symbolic differential inversion duality for any local implicit Euler
realization `E`. -/
theorem adjointAD_differentialInversion_duality_of_localRealization
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization G t x E)
    (Ybar : Matrix (Fin n) (Fin k) ℝ) (v : Fin n → ℝ) :
    (adjointAD E (x 0) Ybar).2 =
        reverseMulMat
          (fun i ↦ ((eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹)ᵀ) Ybar ∧
      fullySymbolicDiffInverse G t x v =
        reverseMulVec (fun i ↦ eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)) v ∧
      fullySymbolicDiffInverse G t x v = differentialInverse E (x 0) v := by
  have hAdjEq : (adjointAD E (x 0) Ybar).2 =
      (adjointAD (implicitEulerLocalMap hStrict hUnit) (x 0) Ybar).2 := by
    rw [adjointAD_snd, adjointAD_snd,
      jacobianMatrix_of_isLocalImplicitEulerRealization hTraj hStrict hUnit hReal]
  have hDual := adjointAD_differentialInversion_duality hTraj hStrict hUnit Ybar v
  exact ⟨hAdjEq.trans hDual.1, hDual.2.1,
    fullySymbolicDiffInverse_eq_differentialInverse hTraj hStrict hUnit hReal v⟩

end AdjointDuality

section ComplexityAnalysis

/-- Number of scalar entries stored on a LIFO tape of $n \times n$ matrices. -/
def tapeScalarCount {n : ℕ} (tape : List (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  tape.length * (n * n)

theorem tapeScalarCount_def {n : ℕ} (tape : List (Matrix (Fin n) (Fin n) ℝ)) :
    tapeScalarCount tape = tape.length * (n * n) := rfl

@[simp, grind =] theorem tapeScalarCount_nil {n : ℕ} :
    tapeScalarCount (n := n) [] = 0 := by
  simp [tapeScalarCount_def]

@[simp, grind =] theorem tapeScalarCount_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (tape : List (Matrix (Fin n) (Fin n) ℝ)) :
    tapeScalarCount (A :: tape) = n * n + tapeScalarCount tape := by
  simp [tapeScalarCount_def, Nat.succ_mul, Nat.add_comm]

/-- Exact memory requirement of `jacobianTape` equals $m \cdot n^2$ scalars. -/
@[simp, grind =] theorem tapeScalarCount_jacobianTape {m n : ℕ}
    (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (x : Fin (m + 1) → (Fin n → ℝ)) :
    tapeScalarCount (jacobianTape G t x) = m * n ^ 2 := by
  rw [tapeScalarCount_def, jacobianTape_length, sq]

/-- Number of scalar multiplications performed during the dense `popMultiplyTape` sweep. -/
def tapeMulCount {n : ℕ} (tape : List (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  tape.length * (n * n)

theorem tapeMulCount_def {n : ℕ} (tape : List (Matrix (Fin n) (Fin n) ℝ)) :
    tapeMulCount tape = tape.length * (n * n) := rfl

@[simp, grind =] theorem tapeMulCount_nil {n : ℕ} :
    tapeMulCount (n := n) [] = 0 := by
  simp [tapeMulCount_def]

@[simp, grind =] theorem tapeMulCount_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (tape : List (Matrix (Fin n) (Fin n) ℝ)) :
    tapeMulCount (A :: tape) = n * n + tapeMulCount tape := by
  simp [tapeMulCount_def, Nat.succ_mul, Nat.add_comm]

/-- Exact scalar multiplication count of `popMultiplyTape` on `jacobianTape` equals $m \cdot n^2$.
-/
@[simp, grind =] theorem tapeMulCount_jacobianTape {m n : ℕ}
    (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (x : Fin (m + 1) → (Fin n → ℝ)) :
    tapeMulCount (jacobianTape G t x) = m * n ^ 2 := by
  rw [tapeMulCount_def, jacobianTape_length, sq]

/-- Dense operation cost model $m \cdot p \cdot n^3$ for primal implicit Euler integration with
$m$ outer steps and $p$ inner Newton iterations per step. -/
def implicitEulerSolveOps (m p n : ℕ) : ℝ :=
  (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 3

theorem implicitEulerSolveOps_def (m p n : ℕ) :
    implicitEulerSolveOps m p n = (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 3 := rfl

/-- Dense operation cost model $m \cdot p \cdot n^4 + n^3$ for black-box differential inversion.
-/
def blackBoxInversionOps (m p n : ℕ) : ℝ :=
  (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 4 + (n : ℝ) ^ 3

theorem blackBoxInversionOps_def (m p n : ℕ) :
    blackBoxInversionOps m p n = (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 4 + (n : ℝ) ^ 3 := rfl

/-- Dense operation cost model $m \cdot n^3 + n^3$ for partially symbolic differential inversion.
-/
def partiallySymbolicInversionOps (m n : ℕ) : ℝ :=
  (m : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 3

theorem partiallySymbolicInversionOps_def (m n : ℕ) :
    partiallySymbolicInversionOps m n = (m : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 3 := rfl

/-- Dense operation cost model $m \cdot n^2$ for fully symbolic differential inversion via the
LIFO Jacobian tape. -/
def fullySymbolicInversionOps (m n : ℕ) : ℝ :=
  (m : ℝ) * (n : ℝ) ^ 2

theorem fullySymbolicInversionOps_def (m n : ℕ) :
    fullySymbolicInversionOps m n = (m : ℝ) * (n : ℝ) ^ 2 := rfl

/-- Real-cast `tapeMulCount` on `jacobianTape` coincides with `fullySymbolicInversionOps m n`. -/
theorem fullySymbolicInversionOps_eq_cast_tapeMulCount {m n : ℕ}
    (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (x : Fin (m + 1) → (Fin n → ℝ)) :
    (tapeMulCount (jacobianTape G t x) : ℝ) = fullySymbolicInversionOps m n := by
  rw [tapeMulCount_jacobianTape, fullySymbolicInversionOps_def]
  push_cast
  rfl

/-- `fullySymbolicInversionOps m` is $\mathcal{O}(m \cdot n^2)$ as $n \to \infty$. -/
theorem fullySymbolicInversionOps_isBigO (m : ℕ) :
    (fun n : ℕ ↦ fullySymbolicInversionOps m n) =O[Filter.atTop]
      (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rw [fullySymbolicInversionOps_def, one_mul]

/-- For fixed $m \ge 1$, `partiallySymbolicInversionOps m` is $\mathcal{O}(m \cdot n^3)$ as
$n \to \infty$. -/
theorem partiallySymbolicInversionOps_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦ partiallySymbolicInversionOps m n) =O[Filter.atTop]
      (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun n ↦ ?_)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  have hNonneg1 : 0 ≤ partiallySymbolicInversionOps m n := by
    rw [partiallySymbolicInversionOps_def]; positivity
  have hNonneg2 : 0 ≤ (m : ℝ) * (n : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg hNonneg1, Real.norm_of_nonneg hNonneg2, partiallySymbolicInversionOps_def]
  nlinarith

/-- For fixed $m \ge 1$ and $p \ge 1$, `blackBoxInversionOps m p` is
$\mathcal{O}(m \cdot p \cdot n^4)$ as $n \to \infty$. -/
theorem blackBoxInversionOps_isBigO {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (fun n : ℕ ↦ blackBoxInversionOps m p n) =O[Filter.atTop]
      (fun n : ℕ ↦ (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNonneg1 : 0 ≤ blackBoxInversionOps m p n := by rw [blackBoxInversionOps_def]; positivity
  have hNonneg2 : 0 ≤ (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 4 := by positivity
  rw [Real.norm_of_nonneg hNonneg1, Real.norm_of_nonneg hNonneg2, blackBoxInversionOps_def]
  have hn3_le_n4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 3]
  have hmp : (1 : ℝ) ≤ (m : ℝ) * (p : ℝ) := by nlinarith
  have hn3_le_mpn4 : (n : ℝ) ^ 3 ≤ (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 4 := by
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 4]
  linarith

/-- Strict asymptotic speedup: fully symbolic differential inversion is $o(\cdot)$ of partially
symbolic differential inversion as $n \to \infty$ (for $m \ge 1$). -/
theorem fullySymbolicInversionOps_isLittleO_partiallySymbolic {m : ℕ} (hm : 1 ≤ m) :
    fullySymbolicInversionOps m =o[Filter.atTop] partiallySymbolicInversionOps m := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (1 / c) + 1, fun n hn ↦ ?_⟩
  have hNonneg1 : 0 ≤ fullySymbolicInversionOps m n := by
    rw [fullySymbolicInversionOps_def]; positivity
  have hNonneg2 : 0 ≤ partiallySymbolicInversionOps m n := by
    rw [partiallySymbolicInversionOps_def]; positivity
  rw [Real.norm_of_nonneg hNonneg1, Real.norm_of_nonneg hNonneg2,
    fullySymbolicInversionOps_def, partiallySymbolicInversionOps_def]
  have hceil : 1 / c ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (1 / c) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hn
    exact (Nat.le_ceil (1 / c)).trans h1
  have hcn : 1 ≤ c * (n : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hc).mp hceil
  have hmn2 : 0 ≤ (m : ℝ) * (n : ℝ) ^ 2 := by positivity
  have h1 : (m : ℝ) * (n : ℝ) ^ 2 ≤ c * ((m : ℝ) * (n : ℝ) ^ 3) := by
    calc (m : ℝ) * (n : ℝ) ^ 2 = 1 * ((m : ℝ) * (n : ℝ) ^ 2) := (one_mul _).symm
      _ ≤ (c * (n : ℝ)) * ((m : ℝ) * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcn hmn2
      _ = c * ((m : ℝ) * (n : ℝ) ^ 3) := by ring
  have h2 : c * ((m : ℝ) * (n : ℝ) ^ 3) ≤ c * ((m : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 3) := by
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 3]
  exact h1.trans h2

/-- Strict asymptotic speedup: partially symbolic differential inversion is $o(\cdot)$ of
black-box differential inversion as $n \to \infty$ (for $m \ge 1$, $p \ge 1$). -/
theorem partiallySymbolicInversionOps_isLittleO_blackBox {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    partiallySymbolicInversionOps m =o[Filter.atTop] blackBoxInversionOps m p := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (2 / c) + 1, fun n hn ↦ ?_⟩
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hNonneg1 : 0 ≤ partiallySymbolicInversionOps m n := by
    rw [partiallySymbolicInversionOps_def]; positivity
  have hNonneg2 : 0 ≤ blackBoxInversionOps m p n := by
    rw [blackBoxInversionOps_def]; positivity
  rw [Real.norm_of_nonneg hNonneg1, Real.norm_of_nonneg hNonneg2,
    partiallySymbolicInversionOps_def, blackBoxInversionOps_def]
  have hceil : 2 / c ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (2 / c) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hn
    exact (Nat.le_ceil (2 / c)).trans h1
  have hcn : 2 ≤ c * (n : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hc).mp hceil
  have hmn3 : 0 ≤ (m : ℝ) * (n : ℝ) ^ 3 := by positivity
  have h1 : (m : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 3 ≤ 2 * ((m : ℝ) * (n : ℝ) ^ 3) := by
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 3]
  have h2 : 2 * ((m : ℝ) * (n : ℝ) ^ 3) ≤ c * ((m : ℝ) * (n : ℝ) ^ 4) := by
    calc 2 * ((m : ℝ) * (n : ℝ) ^ 3) ≤ (c * (n : ℝ)) * ((m : ℝ) * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcn hmn3
      _ = c * ((m : ℝ) * (n : ℝ) ^ 4) := by ring
  have h3 : (m : ℝ) * (n : ℝ) ^ 4 ≤ (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 4 + (n : ℝ) ^ 3 := by
    have hn4 : 0 ≤ (n : ℝ) ^ 4 := by positivity
    have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpR (by positivity : 0 ≤ (m : ℝ) * (n : ℝ) ^ 4)]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hc.le))

/-- Strict asymptotic speedup: fully symbolic differential inversion is $o(\cdot)$ of black-box
differential inversion as $n \to \infty$ (for $m \ge 1$, $p \ge 1$). -/
theorem fullySymbolicInversionOps_isLittleO_blackBox {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    fullySymbolicInversionOps m =o[Filter.atTop] blackBoxInversionOps m p := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  have h1 := (fullySymbolicInversionOps_isLittleO_partiallySymbolic hm).bound zero_lt_one
  have h2 := (partiallySymbolicInversionOps_isLittleO_blackBox hm hp).bound hc
  filter_upwards [h1, h2] with n hn1 hn2
  rw [one_mul] at hn1
  exact hn1.trans hn2

/-- Exact non-asymptotic $\mathcal{O}(p \cdot n^2)$ factor reduction between fully symbolic and
black-box differential inversion. -/
theorem fullySymbolicInversionOps_factor_reduction (m p n : ℕ) :
    fullySymbolicInversionOps m n * (p : ℝ) * (n : ℝ) ^ 2 ≤ blackBoxInversionOps m p n := by
  rw [fullySymbolicInversionOps_def, blackBoxInversionOps_def]
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  linarith [show ((m : ℝ) * (n : ℝ) ^ 2) * (p : ℝ) * (n : ℝ) ^ 2 =
    (m : ℝ) * (p : ℝ) * (n : ℝ) ^ 4 by ring]

/-- Exact non-asymptotic $\mathcal{O}(n)$ factor reduction between fully symbolic and partially
symbolic differential inversion. -/
theorem fullySymbolicInversionOps_factor_reduction_partiallySymbolic (m n : ℕ) :
    fullySymbolicInversionOps m n * (n : ℝ) ≤ partiallySymbolicInversionOps m n := by
  rw [fullySymbolicInversionOps_def, partiallySymbolicInversionOps_def]
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  linarith [show ((m : ℝ) * (n : ℝ) ^ 2) * (n : ℝ) = (m : ℝ) * (n : ℝ) ^ 3 by ring]

end ComplexityAnalysis

end AdjointDualityAndComplexity

/-! ### 5. Non-Commuting 2D Intended-Domain Witness -/

section Witness

private noncomputable def witnessTimeMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 1 then 2 - 2 * τ else 0)
    else (if c = 0 then 2 * τ - 1 else 0)

private noncomputable def witnessRHS (p : ℝ × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  witnessTimeMatrix p.1 *ᵥ p.2

private theorem witnessRHS_eq (τ : ℝ) :
    (fun w ↦ witnessRHS (τ, w)) = fun w ↦ witnessTimeMatrix τ *ᵥ w := rfl

private noncomputable def witnessStepJac0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = c then 1 else if r = 0 then -(1 / 2 : ℝ) else 0

private noncomputable def witnessStepJac1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = c then 1 else if r = 1 then -(1 / 2 : ℝ) else 0

private noncomputable def witnessStepJacInv0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = c then 1 else if r = 0 then (1 / 2 : ℝ) else 0

private noncomputable def witnessStepJacInv1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = c then 1 else if r = 1 then (1 / 2 : ℝ) else 0

private theorem witnessRHS_contDiff : ContDiff ℝ 1 witnessRHS := by
  rw [contDiff_pi]
  intro k
  have hP1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.1) := contDiff_fst
  have hX0 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp
      contDiff_snd
  have hX1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff.comp
      contDiff_snd
  fin_cases k
  · change ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ witnessRHS p 0)
    have hEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ witnessRHS p 0) =
        fun p ↦ (2 - 2 * p.1) * p.2 1 := by
      ext p; simp [witnessRHS, witnessTimeMatrix, Matrix.mulVec, dotProduct]
    rw [hEq]
    exact (contDiff_const.sub (contDiff_const.mul hP1)).mul hX1
  · change ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ witnessRHS p 1)
    have hEq : (fun p : ℝ × (Fin 2 → ℝ) ↦ witnessRHS p 1) =
        fun p ↦ (2 * p.1 - 1) * p.2 0 := by
      ext p; simp [witnessRHS, witnessTimeMatrix, Matrix.mulVec, dotProduct]
    rw [hEq]
    exact ((contDiff_const.mul hP1).sub contDiff_const).mul hX0

/-- Concrete smooth time-dependent 2D ODE with $t = 1$, $m = 2$, exact trajectory `x`, local
realization `E`, explicit step LU factorizations, and non-commuting step residual Jacobians,
witnessing joint satisfiability of all hypotheses and strict necessity of order reversal. -/
theorem exists_noncommuting_differentialInversion_witness (v : Fin 2 → ℝ) :
    ∃ (G : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ)) (t : ℝ) (x : Fin 3 → (Fin 2 → ℝ))
      (E : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (L U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      ContDiff ℝ 1 G ∧
      IsImplicitEulerTrajectory G t x ∧
      (∀ i : Fin 2, IsUnit (eulerResidualJacobian G (uniformStepSize t 2) i (x i.succ))) ∧
      IsLocalImplicitEulerRealization G t x E ∧
      (∀ i : Fin 2,
        IsMatrixLUFactorization (eulerResidualJacobian G (uniformStepSize t 2) i (x i.succ))
          (L i) (U i)) ∧
      (NumericalAnalysis.jacobianMatrix E (x 0))⁻¹ ≠
        forwardMatrixProd (fun i ↦ eulerResidualJacobian G (uniformStepSize t 2) i (x i.succ)) ∧
      (blackBoxDiffInverse E (x 0) v = differentialInverse E (x 0) v ∧
        partiallySymbolicDiffInverse G t x v = differentialInverse E (x 0) v ∧
        fullySymbolicDiffInverse G t x v = differentialInverse E (x 0) v) ∧
      tapeScalarCount (jacobianTape G t x) = 8 ∧
      tapeMulCount (jacobianTape G t x) = 8 := by
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  let x₁ : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 / 2 else 1
  let x₂ : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 / 2 else 7 / 4
  let x : Fin 3 → (Fin 2 → ℝ) := fun i ↦ if i = 0 then x₀ else if i = 1 then x₁ else x₂
  let s : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i z ↦
    if i = 0 then witnessStepJacInv0 *ᵥ z else witnessStepJacInv1 *ᵥ z
  let L : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then 1 else witnessStepJac1
  let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then witnessStepJac0 else 1
  have hDt : uniformStepSize 1 2 = (1 / 2 : ℝ) := by rw [uniformStepSize_def]; norm_num
  have ht0 : stepTime (1 / 2 : ℝ) (0 : Fin 2) = 1 / 2 := by rw [stepTime_def]; norm_num
  have ht1 : stepTime (1 / 2 : ℝ) (1 : Fin 2) = 1 := by rw [stepTime_def]; norm_num
  have hStep0 : eulerResidualJacobian witnessRHS (uniformStepSize 1 2) (0 : Fin 2) (x 1) =
      witnessStepJac0 := by
    rw [eulerResidualJacobian_def, hDt, stateJacobian_def, ht0, witnessRHS_eq,
      NumericalAnalysis.jacobianMatrix_mulVec_map]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [witnessTimeMatrix, witnessStepJac0]; norm_num
  have hStep1 : eulerResidualJacobian witnessRHS (uniformStepSize 1 2) (1 : Fin 2) (x 2) =
      witnessStepJac1 := by
    rw [eulerResidualJacobian_def, hDt, stateJacobian_def, ht1, witnessRHS_eq,
      NumericalAnalysis.jacobianMatrix_mulVec_map]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [witnessTimeMatrix, witnessStepJac1]; norm_num
  have hUnit : ∀ i : Fin 2,
      IsUnit (eulerResidualJacobian witnessRHS (uniformStepSize 1 2) i (x i.succ)) := fun i ↦ by
    fin_cases i
    · change IsUnit (eulerResidualJacobian witnessRHS (uniformStepSize 1 2) (0 : Fin 2) (x 1))
      rw [hStep0, Matrix.isUnit_iff_isUnit_det]
      have hDet : witnessStepJac0.det = 1 := by simp [witnessStepJac0, Matrix.det_fin_two]
      rw [hDet]; exact isUnit_one
    · change IsUnit (eulerResidualJacobian witnessRHS (uniformStepSize 1 2) (1 : Fin 2) (x 2))
      rw [hStep1, Matrix.isUnit_iff_isUnit_det]
      have hDet : witnessStepJac1.det = 1 := by simp [witnessStepJac1, Matrix.det_fin_two]
      rw [hDet]; exact isUnit_one
  have hTraj : IsImplicitEulerTrajectory witnessRHS 1 x := fun i ↦ by
    fin_cases i
    · change eulerResidual witnessRHS (uniformStepSize 1 2) (0 : Fin 2) (x 1) (x 0) = 0
      rw [eulerResidual_def, hDt, ht0]
      ext k; fin_cases k <;>
        simp [witnessRHS, witnessTimeMatrix, x, x₀, x₁, Matrix.mulVec, dotProduct]; norm_num
    · change eulerResidual witnessRHS (uniformStepSize 1 2) (1 : Fin 2) (x 2) (x 1) = 0
      rw [eulerResidual_def, hDt, ht1]
      ext k; fin_cases k <;>
        simp [witnessRHS, witnessTimeMatrix, x, x₁, x₂, Matrix.mulVec, dotProduct]; norm_num
  have hReal : IsLocalImplicitEulerRealization witnessRHS 1 x (compositeProgram s) := by
    refine ⟨s, EventuallyEq.rfl, fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨?_, ?_, Eventually.of_forall fun z ↦ ?_⟩
      · ext k; fin_cases k <;>
          simp [s, witnessStepJacInv0, x, x₀, x₁, Matrix.mulVec, dotProduct]; norm_num
      · change ContinuousAt (fun z ↦ witnessStepJacInv0 *ᵥ z) _
        exact (NumericalAnalysis.differentiableAt_mulVec witnessStepJacInv0 _).continuousAt
      · change eulerResidual witnessRHS (uniformStepSize 1 2) (0 : Fin 2)
            (witnessStepJacInv0 *ᵥ z) z = 0
        rw [eulerResidual_def, hDt, ht0]
        ext k; fin_cases k <;>
          simp [witnessRHS, witnessTimeMatrix, witnessStepJacInv0, Matrix.mulVec, dotProduct,
            Matrix.mul_apply]; ring
    · refine ⟨?_, ?_, Eventually.of_forall fun z ↦ ?_⟩
      · ext k; fin_cases k <;>
          simp [s, witnessStepJacInv1, x, x₁, x₂, Matrix.mulVec, dotProduct]; norm_num
      · change ContinuousAt (fun z ↦ witnessStepJacInv1 *ᵥ z) _
        exact (NumericalAnalysis.differentiableAt_mulVec witnessStepJacInv1 _).continuousAt
      · change eulerResidual witnessRHS (uniformStepSize 1 2) (1 : Fin 2)
            (witnessStepJacInv1 *ᵥ z) z = 0
        rw [eulerResidual_def, hDt, ht1]
        ext k; fin_cases k <;>
          simp [witnessRHS, witnessTimeMatrix, witnessStepJacInv1, Matrix.mulVec, dotProduct,
            Matrix.mul_apply]; ring
  have hLU : ∀ i : Fin 2,
      IsMatrixLUFactorization (eulerResidualJacobian witnessRHS (uniformStepSize 1 2) i (x i.succ))
        (L i) (U i) := fun i ↦ by
    fin_cases i
    · refine ⟨Matrix.blockTriangular_one, fun r c hrc ↦ ?_, ?_⟩
      · fin_cases r <;> fin_cases c <;> simp [U, witnessStepJac0] at hrc ⊢
      · simp [L, U, hStep0]
    · refine ⟨fun r c hrc ↦ ?_, Matrix.blockTriangular_one, ?_⟩
      · rw [OrderDual.toDual_lt_toDual] at hrc
        fin_cases r <;> fin_cases c <;> simp [L, witnessStepJac1] at hrc ⊢
      · simp [L, U, hStep1]
  have hStrict : ∀ i : Fin 2, HasStrictFDerivAt
      (fun w ↦ witnessRHS (stepTime (uniformStepSize 1 2) i, w))
      (fderiv ℝ (fun w ↦ witnessRHS (stepTime (uniformStepSize 1 2) i, w)) (x i.succ))
      (x i.succ) := fun _ ↦ hasStrictFDerivAt_state_of_contDiff witnessRHS_contDiff _ _
  have hInvNe : (NumericalAnalysis.jacobianMatrix (compositeProgram s) (x 0))⁻¹ ≠
      forwardMatrixProd
        (fun i ↦ eulerResidualJacobian witnessRHS (uniformStepSize 1 2) i (x i.succ)) := by
    rw [jacobianMatrix_inv_eq_reverseMatrixProd hTraj hStrict hUnit hReal]
    intro hEq
    rw [reverseMatrixProd_two, forwardMatrixProd_two] at hEq
    have hStep0' : eulerResidualJacobian witnessRHS (uniformStepSize 1 2) 0 (x (Fin.succ 0)) =
        witnessStepJac0 := hStep0
    have hStep1' : eulerResidualJacobian witnessRHS (uniformStepSize 1 2) 1 (x (Fin.succ 1)) =
        witnessStepJac1 := hStep1
    rw [hStep0', hStep1'] at hEq
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
    norm_num [witnessStepJac0, witnessStepJac1, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨witnessRHS, 1, x, compositeProgram s, L, U, witnessRHS_contDiff, hTraj, hUnit, hReal, hLU,
    hInvNe, differentialInversion_three_algorithms_eq_of_contDiff witnessRHS_contDiff hTraj hUnit
      hReal v, by simp, by simp⟩

end Witness

end Papers.arxiv_2409_05445
