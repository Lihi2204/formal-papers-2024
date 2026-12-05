module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Differential Inversion of the
   Implicit Euler Method: Symbolic Analysis", arXiv:2409.05445,
   https://arxiv.org/abs/2409.05445v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05445.DifferentialInversion
public import Papers.arxiv_2409_05445.LotkaVolterra

/-!
# Reference Implementation Benchmark & Scalable Lotka-Volterra Differential Inversion

Connects the three differential inversion algorithms (`blackBoxDiffInverse`,
`partiallySymbolicDiffInverse`, `fullySymbolicDiffInverse`), adjoint AD duality, and exact tape
operation/memory counts from `DifferentialInversion` to the 1,000-step 2D Lotka-Volterra reference
benchmark and the scalable $n$-species Lotka-Volterra system from `LotkaVolterra` in Lean with
standard axioms:

1. **2D Lotka-Volterra reference benchmark**:
   - `lotkaVolterraRefTarget`: terminal 1,000-step implicit Euler state
     $E(\check{t}, \check{m}, x_0)$ at $\check{t} = 1$, $\check{m} = 1000$,
     $x_0 = (1, 1)^{\mathsf{T}}$.
   - `lotkaVolterraBlackBoxDiffInverse`, `lotkaVolterraPartiallySymbolicDiffInverse`, and
     `lotkaVolterraFullySymbolicDiffInverse`: instantiations of Algorithms 3.1, 3.2, and 3.3 on
     `lotkaVolterraODE` and `lotkaVolterraTrajectory`.
   - `isDifferentiallyInvertibleAt_implicitEuler_lotkaVolterra`,
     `lotkaVolterra_three_algorithms_eq`, `lotkaVolterraRefDiffInverse_three_algorithms_eq`,
     `lotkaVolterraRefDiffInverse_ne_zero`, `lotkaVolterra_adjointAD_duality`, and
     `lotkaVolterra_tape_counts`.
2. **Scalable $n$-species Lotka-Volterra symbolic differential inversion**:
   - `generalizedLotkaVolterra_three_algorithms_eq`,
     `generalizedLotkaVolterra_fullySymbolic_eq_reverseMulVec`, and
     `generalizedLotkaVolterra_tape_counts` for arbitrary dimension $n \in \mathbb{N}$ and step
     count $m \in \mathbb{N}$.

## Main declarations
- 2D reference benchmark: `lotkaVolterraRefTarget`, `lotkaVolterraRefDiffInverse`,
  `lotkaVolterraBlackBoxDiffInverse`, `lotkaVolterraPartiallySymbolicDiffInverse`,
  `lotkaVolterraFullySymbolicDiffInverse`,
  `isDifferentiallyInvertibleAt_implicitEuler_lotkaVolterra`,
  `lotkaVolterra_three_algorithms_eq`, `lotkaVolterraRefDiffInverse_three_algorithms_eq`,
  `lotkaVolterraRefDiffInverse_ne_zero`, `lotkaVolterra_adjointAD_duality`,
  `lotkaVolterra_tape_counts`.
- Scalable $n$-species Lotka-Volterra system:
  `generalizedLotkaVolterra_three_algorithms_eq`,
  `generalizedLotkaVolterra_fullySymbolic_eq_reverseMulVec`,
  `generalizedLotkaVolterra_tape_counts`.

## Source correspondence
Anchored to `paper.tex` (`arXiv:2409.05445v1`):
- `\label{sec:4}`, `\label{eqn:lv}` (lines 464–668): `lotkaVolterraRefTarget`,
  `lotkaVolterraRefDiffInverse`, `lotkaVolterraBlackBoxDiffInverse`,
  `lotkaVolterraPartiallySymbolicDiffInverse`, `lotkaVolterraFullySymbolicDiffInverse`,
  `isDifferentiallyInvertibleAt_implicitEuler_lotkaVolterra`,
  `lotkaVolterra_three_algorithms_eq`, `lotkaVolterraRefDiffInverse_three_algorithms_eq`,
  `lotkaVolterraRefDiffInverse_ne_zero`, `lotkaVolterra_adjointAD_duality`,
  `lotkaVolterra_tape_counts`.
- `\label{sec:5}` (lines 688–709): `generalizedLotkaVolterra_three_algorithms_eq`,
  `generalizedLotkaVolterra_fullySymbolic_eq_reverseMulVec`,
  `generalizedLotkaVolterra_tape_counts`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_05445

/-! ### 1. 2D Lotka-Volterra Reference Implementation Benchmark -/

section LotkaVolterraBenchmark

/-- Terminal 1,000-step implicit Euler state $E(\check{t}, \check{m}, x_0) \in \mathbb{R}^2$ of
the 2D Lotka-Volterra system at $\check{t} = 1$, $\check{m} = 1000$, and
$x_0 = (1, 1)^{\mathsf{T}}$, used as the right-hand side vector in the C++ reference
`DifferentialInverse` driver. -/
noncomputable def lotkaVolterraRefTarget : Fin 2 → ℝ :=
  implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps lotkaVolterraInit

theorem lotkaVolterraRefTarget_def :
    lotkaVolterraRefTarget =
      implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps
        lotkaVolterraInit := rfl

/-- Exact reference differential inverse
$(E'(\check{t}, \check{m}, x_0))^{-1} \cdot E(\check{t}, \check{m}, x_0) \in \mathbb{R}^2$ at
$x_0 = (1, 1)^{\mathsf{T}}$. -/
noncomputable def lotkaVolterraRefDiffInverse : Fin 2 → ℝ :=
  differentialInverse (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
    lotkaVolterraInit lotkaVolterraRefTarget

theorem lotkaVolterraRefDiffInverse_def :
    lotkaVolterraRefDiffInverse =
      differentialInverse
        (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
        lotkaVolterraInit lotkaVolterraRefTarget := rfl

/-- Algorithm 3.1 (black-box tangent AD + linear solve) applied to the 1,000-step 2D
Lotka-Volterra implicit Euler solver at $x_0 = (1, 1)^{\mathsf{T}}$ with seed `v`. -/
noncomputable def lotkaVolterraBlackBoxDiffInverse (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  blackBoxDiffInverse (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
    lotkaVolterraInit v

theorem lotkaVolterraBlackBoxDiffInverse_def (v : Fin 2 → ℝ) :
    lotkaVolterraBlackBoxDiffInverse v =
      blackBoxDiffInverse
        (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
        lotkaVolterraInit v := rfl

/-- Algorithm 3.2 (partially symbolic forward inverse-Jacobian accumulation) applied to the
1,000-step 2D Lotka-Volterra trajectory with seed `v`. -/
noncomputable def lotkaVolterraPartiallySymbolicDiffInverse (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  partiallySymbolicDiffInverse lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraTrajectory v

theorem lotkaVolterraPartiallySymbolicDiffInverse_def (v : Fin 2 → ℝ) :
    lotkaVolterraPartiallySymbolicDiffInverse v =
      partiallySymbolicDiffInverse lotkaVolterraODE lotkaVolterraTargetTime
        lotkaVolterraTrajectory v := rfl

/-- Algorithm 3.3 (fully symbolic LIFO Jacobian tape reversal) applied to the 1,000-step 2D
Lotka-Volterra trajectory with seed `v`. -/
noncomputable def lotkaVolterraFullySymbolicDiffInverse (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fullySymbolicDiffInverse lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraTrajectory v

theorem lotkaVolterraFullySymbolicDiffInverse_def (v : Fin 2 → ℝ) :
    lotkaVolterraFullySymbolicDiffInverse v =
      fullySymbolicDiffInverse lotkaVolterraODE lotkaVolterraTargetTime
        lotkaVolterraTrajectory v := rfl

/-- The 1,000-step 2D Lotka-Volterra implicit Euler map `implicitEuler lotkaVolterraODE 1 1000`
is differentially invertible at $x_0 = (1, 1)^{\mathsf{T}}$. -/
theorem isDifferentiallyInvertibleAt_implicitEuler_lotkaVolterra :
    IsDifferentiallyInvertibleAt
      (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
      lotkaVolterraInit := by
  have h0 : lotkaVolterraTrajectory 0 = lotkaVolterraInit := lotkaVolterraTrajectory_zero
  rw [← h0]
  exact isDifferentiallyInvertibleAt_of_contDiff_localRealization contDiff_one_lotkaVolterraODE
    isImplicitEulerTrajectory_lotkaVolterra isUnit_eulerResidualJacobian_lotkaVolterra
    isLocalImplicitEulerRealization_lotkaVolterra

/-- Exact agreement of Algorithms 3.1, 3.2, and 3.3 with `differentialInverse` on the 1,000-step
2D Lotka-Volterra system for every seed vector `v : Fin 2 → ℝ`. -/
theorem lotkaVolterra_three_algorithms_eq (v : Fin 2 → ℝ) :
    lotkaVolterraBlackBoxDiffInverse v =
        differentialInverse
          (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
          lotkaVolterraInit v ∧
      lotkaVolterraPartiallySymbolicDiffInverse v =
        differentialInverse
          (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
          lotkaVolterraInit v ∧
      lotkaVolterraFullySymbolicDiffInverse v =
        differentialInverse
          (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
          lotkaVolterraInit v := by
  have hEq := differentialInversion_three_algorithms_eq_of_contDiff contDiff_one_lotkaVolterraODE
    isImplicitEulerTrajectory_lotkaVolterra isUnit_eulerResidualJacobian_lotkaVolterra
    isLocalImplicitEulerRealization_lotkaVolterra v
  rw [lotkaVolterraTrajectory_zero] at hEq
  exact hEq

/-- Exact agreement of the three reference implementations when evaluating the benchmark output
$(E'(\check{t}, \check{m}, x_0))^{-1} \cdot E(\check{t}, \check{m}, x_0)$ at
$x_0 = (1, 1)^{\mathsf{T}}$. -/
theorem lotkaVolterraRefDiffInverse_three_algorithms_eq :
    lotkaVolterraBlackBoxDiffInverse lotkaVolterraRefTarget = lotkaVolterraRefDiffInverse ∧
      lotkaVolterraPartiallySymbolicDiffInverse lotkaVolterraRefTarget =
        lotkaVolterraRefDiffInverse ∧
      lotkaVolterraFullySymbolicDiffInverse lotkaVolterraRefTarget =
        lotkaVolterraRefDiffInverse :=
  lotkaVolterra_three_algorithms_eq lotkaVolterraRefTarget

/-- The reference differential inverse vector `lotkaVolterraRefDiffInverse` is nonzero. -/
theorem lotkaVolterraRefDiffInverse_ne_zero :
    lotkaVolterraRefDiffInverse ≠ 0 := by
  intro hZero
  have hMul := jacobianMatrix_mulVec_differentialInverse
    isDifferentiallyInvertibleAt_implicitEuler_lotkaVolterra lotkaVolterraRefTarget
  rw [← lotkaVolterraRefDiffInverse_def, hZero, Matrix.mulVec_zero, lotkaVolterraRefTarget_def]
    at hMul
  exact implicitEuler_lotkaVolterra_ne_zero hMul.symm

/-- Adjoint AD vs. fully symbolic differential inversion duality specialized to the 1,000-step
2D Lotka-Volterra reference trajectory. -/
theorem lotkaVolterra_adjointAD_duality {k : ℕ}
    (Ybar : Matrix (Fin 2) (Fin k) ℝ) (v : Fin 2 → ℝ) :
    (adjointAD (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
          lotkaVolterraInit Ybar).2 =
        reverseMulMat
          (fun i ↦
            ((eulerResidualJacobian lotkaVolterraODE
              (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i
              (lotkaVolterraTrajectory i.succ))⁻¹)ᵀ) Ybar ∧
      lotkaVolterraFullySymbolicDiffInverse v =
        reverseMulVec
          (fun i ↦
            eulerResidualJacobian lotkaVolterraODE
              (uniformStepSize lotkaVolterraTargetTime lotkaVolterraSteps) i
              (lotkaVolterraTrajectory i.succ)) v ∧
      lotkaVolterraFullySymbolicDiffInverse v =
        differentialInverse
          (implicitEuler lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraSteps)
          lotkaVolterraInit v := by
  have hDual := adjointAD_differentialInversion_duality_of_localRealization
    isImplicitEulerTrajectory_lotkaVolterra
    (fun _ ↦ hasStrictFDerivAt_state_of_contDiff contDiff_one_lotkaVolterraODE _ _)
    isUnit_eulerResidualJacobian_lotkaVolterra isLocalImplicitEulerRealization_lotkaVolterra
    Ybar v
  rw [lotkaVolterraTrajectory_zero] at hDual
  exact hDual

/-- Exact LIFO Jacobian tape scalar memory count (`4000`) and scalar multiplication count (`4000`)
for the 1,000-step 2D Lotka-Volterra reference trajectory. -/
theorem lotkaVolterra_tape_counts :
    tapeScalarCount
        (jacobianTape lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraTrajectory) = 4000 ∧
      tapeMulCount
        (jacobianTape lotkaVolterraODE lotkaVolterraTargetTime lotkaVolterraTrajectory) = 4000 := by
  rw [tapeScalarCount_jacobianTape, tapeMulCount_jacobianTape, lotkaVolterraSteps_def]
  norm_num

end LotkaVolterraBenchmark

/-! ### 2. Scalable $n$-Species Lotka-Volterra Differential Inversion -/

section ScalableLotkaVolterra

/-- Three-algorithm equivalence for any local implicit Euler realization of the scalable
$n$-species Lotka-Volterra system $\dot{x}_k = x_k (r_k + (A x)_k)$. -/
theorem generalizedLotkaVolterra_three_algorithms_eq {m n : ℕ}
    (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}
    {x : Fin (m + 1) → (Fin n → ℝ)} {E : (Fin n → ℝ) → (Fin n → ℝ)}
    (hTraj : IsImplicitEulerTrajectory (generalizedLotkaVolterraODE r A) t x)
    (hUnit : ∀ i : Fin m,
      IsUnit (eulerResidualJacobian (generalizedLotkaVolterraODE r A) (uniformStepSize t m) i
        (x i.succ)))
    (hReal : IsLocalImplicitEulerRealization (generalizedLotkaVolterraODE r A) t x E)
    (v : Fin n → ℝ) :
    blackBoxDiffInverse E (x 0) v = differentialInverse E (x 0) v ∧
      partiallySymbolicDiffInverse (generalizedLotkaVolterraODE r A) t x v =
        differentialInverse E (x 0) v ∧
      fullySymbolicDiffInverse (generalizedLotkaVolterraODE r A) t x v =
        differentialInverse E (x 0) v :=
  differentialInversion_three_algorithms_eq_of_contDiff
    (contDiff_one_generalizedLotkaVolterraODE r A) hTraj hUnit hReal v

/-- Closed-form reverse matrix-vector product formula for fully symbolic differential inversion of
the $n$-species Lotka-Volterra system in terms of the explicit analytical Jacobian
`generalizedLotkaVolterraJacobian r A`. -/
theorem generalizedLotkaVolterra_fullySymbolic_eq_reverseMulVec {m n : ℕ}
    (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    fullySymbolicDiffInverse (generalizedLotkaVolterraODE r A) t x v =
      reverseMulVec
        (fun i ↦
          (1 : Matrix (Fin n) (Fin n) ℝ) -
            uniformStepSize t m • generalizedLotkaVolterraJacobian r A (x i.succ)) v := by
  rw [fullySymbolicDiffInverse_eq_reverseMulVec]
  congr 1
  ext i a b
  rw [eulerResidualJacobian_def, stateJacobian_generalizedLotkaVolterraODE]

/-- Exact LIFO Jacobian tape scalar memory and multiplication counts $m \cdot n^2$ for the
scalable $n$-species Lotka-Volterra system over $m$ time steps. -/
theorem generalizedLotkaVolterra_tape_counts {m n : ℕ}
    (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) :
    tapeScalarCount (jacobianTape (generalizedLotkaVolterraODE r A) t x) = m * n ^ 2 ∧
      tapeMulCount (jacobianTape (generalizedLotkaVolterraODE r A) t x) = m * n ^ 2 :=
  ⟨tapeScalarCount_jacobianTape _ _ _, tapeMulCount_jacobianTape _ _ _⟩

end ScalableLotkaVolterra

end Papers.arxiv_2409_05445
