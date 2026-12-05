module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_03672.AdjointRecursion
public import Papers.arxiv_2412_03672.AdjointState
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteLagrangian
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.PropagatorSensitivity
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Density-Dependent Hartree-Fock Adjoint Counterexample

This module provides an explicit `2 × 2` density-dependent Hartree-Fock counterexample on
canonical matrix carriers demonstrating that omitting `∂H₀ / ∂P` in the discrete-time backward
adjoint recursion (Bhat, Bassi, and Isborn, 2024, Section 3.3) violates Lagrangian state
stationarity even over Hermitian variations, whereas including `∂H₀ / ∂P` (`repairedAdjointSeq`)
restores exact stationarity.

## Main declarations

* `Papers.arxiv_2412_03672.errataHartreeFockH0`,
  `Papers.arxiv_2412_03672.errataHartreeFockH0Jac`: `2 × 2` population-difference Fock
  Hamiltonian `H₀(Q) = (Q₀₀.re - Q₁₁.re) • B₁` and its four-index Jacobian tensor.
* `Papers.arxiv_2412_03672.errataHartreeFockP0`,
  `Papers.arxiv_2412_03672.errataHartreeFockTraj`: coherent `2 × 2` idempotent Hermitian
  initial density matrix `P₀ = (1/2) [[1, -i], [i, 1]]` and its exact `2`-step MMUT trajectory.
* `Papers.arxiv_2412_03672.errata_paperAdjointSeq_zero_entry`,
  `Papers.arxiv_2412_03672.errata_repairedAdjointSeq_zero_entry`,
  `Papers.arxiv_2412_03672.errata_paperAdjointSeq_ne_repairedAdjointSeq`: explicit separation of
  `paperAdjointSeq` (`(λ¹)₀₀ = 0`) from `repairedAdjointSeq` (`(λ¹)₀₀ = -1`).
* `Papers.arxiv_2412_03672.errata_paperAdjointSeq_not_hermitian_stationary`,
  `Papers.arxiv_2412_03672.errata_repairedAdjointSeq_stationary`: proof that `paperAdjointSeq`
  fails Hermitian Lagrangian stationarity while `repairedAdjointSeq` satisfies full state
  stationarity.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section HartreeFockAdjointCounterexample

private def errataHartreeFockH0CLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun Q := ((Q 0 0).re - (Q 1 1).re : ℝ) • hermitianBasisMatrix 2 1
  map_add' P Q := by
    simp only [Matrix.add_apply, Complex.add_re]
    rw [← add_smul]
    congr 1
    ring
  map_smul' r Q := by
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_smul]
    congr 1
    ring
  cont := by
    exact Continuous.smul
      ((Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_apply 0))).sub
        (Complex.continuous_re.comp ((continuous_apply 1).comp (continuous_apply 1))))
      continuous_const

/-- Density-dependent `2 × 2` field-free Hartree-Fock Hamiltonian
`H₀(Q) = (Q₀₀.re - Q₁₁.re) • B₁` coupling off-diagonal matrix elements to population difference. -/
def errataHartreeFockH0 (Q : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Q 0 0).re - (Q 1 1).re : ℝ) • hermitianBasisMatrix 2 1

/-- Unfolding lemma for `errataHartreeFockH0`. -/
theorem errataHartreeFockH0_def (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    errataHartreeFockH0 Q = ((Q 0 0).re - (Q 1 1).re : ℝ) • hermitianBasisMatrix 2 1 := by
  unfold errataHartreeFockH0
  rfl

/-- `errataHartreeFockH0 Q` is Hermitian for every `2 × 2` complex matrix `Q`. -/
theorem isHermitian_errataHartreeFockH0 (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (errataHartreeFockH0 Q).IsHermitian := by
  rw [errataHartreeFockH0_def]
  exact (isHermitian_hermitianBasisMatrix 2 1).smul (by simp [IsSelfAdjoint])

/-- `errataHartreeFockH0` is everywhere `ℝ`-differentiable. -/
theorem differentiableAt_errataHartreeFockH0 (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    DifferentiableAt ℝ errataHartreeFockH0 Q :=
  errataHartreeFockH0CLM.differentiableAt

/-- Exact four-index Jacobian tensor `∂(errataHartreeFockH0) / ∂P`. -/
def errataHartreeFockH0Jac (_Q : Matrix (Fin 2) (Fin 2) ℂ) : Tensor4 (Fin 2) :=
  fun j l r s ↦
    hermitianBasisMatrix 2 1 j l *
      ((if r = 0 ∧ s = 0 then (1 : ℂ) else 0) - if r = 1 ∧ s = 1 then (1 : ℂ) else 0)

/-- Unfolding lemma for `errataHartreeFockH0Jac`. -/
theorem errataHartreeFockH0Jac_def (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    errataHartreeFockH0Jac Q = fun j l r s ↦
      hermitianBasisMatrix 2 1 j l *
        ((if r = 0 ∧ s = 0 then (1 : ℂ) else 0) - if r = 1 ∧ s = 1 then (1 : ℂ) else 0) := by
  unfold errataHartreeFockH0Jac
  rfl

private theorem leftContract_errataHartreeFockH0Jac
    (Q Y : Matrix (Fin 2) (Fin 2) ℂ) :
    leftContract (errataHartreeFockH0Jac Q) Y =
      (Y 0 0 - Y 1 1) • hermitianBasisMatrix 2 1 := by
  ext j l
  rw [leftContract_apply, errataHartreeFockH0Jac_def, Matrix.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

/-- `errataHartreeFockH0Jac` matches `fderiv ℝ errataHartreeFockH0` on all Hermitian directions. -/
theorem fderiv_errataHartreeFockH0_hermitian (Q Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hY : Y.IsHermitian) :
    fderiv ℝ errataHartreeFockH0 Q Y = leftContract (errataHartreeFockH0Jac Q) Y := by
  have hf : fderiv ℝ errataHartreeFockH0 Q Y = errataHartreeFockH0 Y :=
    congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L Y)
      errataHartreeFockH0CLM.fderiv
  rw [hf, errataHartreeFockH0_def, leftContract_errataHartreeFockH0Jac, ← Complex.coe_smul]
  have him0 : (Y 0 0).im = 0 := by
    have h00 := congrFun (congrFun hY.eq 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h00
    exact Complex.conj_eq_iff_im.mp h00
  have him1 : (Y 1 1).im = 0 := by
    have h11 := congrFun (congrFun hY.eq 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h11
    exact Complex.conj_eq_iff_im.mp h11
  congr 1
  apply Complex.ext
  · simp
  · simp [him0, him1]

/-- `errataHartreeFockH0Jac` matches `fderiv ℝ errataHartreeFockH0` under `Re ⟨A, ·⟩` for every
Hermitian `A` and every complex matrix direction `Y`. -/
theorem re_frobeniusInner_fderiv_errataHartreeFockH0 (Q A Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) :
    (frobeniusInner A (fderiv ℝ errataHartreeFockH0 Q Y)).re =
      (frobeniusInner A (leftContract (errataHartreeFockH0Jac Q) Y)).re := by
  have hf : fderiv ℝ errataHartreeFockH0 Q Y = errataHartreeFockH0 Y :=
    congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L Y)
      errataHartreeFockH0CLM.fderiv
  have h10 : A 1 0 = star (A 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq 1) 0).symm
  rw [hf, errataHartreeFockH0_def, leftContract_errataHartreeFockH0Jac, ← Complex.coe_smul,
    frobeniusInner_eq_sum, frobeniusInner_eq_sum]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
    hermitianBasisMatrix_fin_two_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h10]
  simp [Complex.mul_re, Complex.add_re, Complex.sub_re]

/-- Coherent `2 × 2` idempotent Hermitian density matrix `P₀ = (1/2) [[1, -i], [i, 1]]` with
trace `1` (`Nₑ = 2`). -/
def errataHartreeFockP0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), -Complex.I / 2], ![Complex.I / 2, (1 / 2 : ℂ)]]

/-- Unfolding lemma for `errataHartreeFockP0`. -/
theorem errataHartreeFockP0_def :
    errataHartreeFockP0 =
      Matrix.of ![![(1 / 2 : ℂ), -Complex.I / 2], ![Complex.I / 2, (1 / 2 : ℂ)]] := by
  unfold errataHartreeFockP0
  rfl

/-- `errataHartreeFockP0` is Hermitian. -/
theorem isHermitian_errataHartreeFockP0 : errataHartreeFockP0.IsHermitian := by
  rw [errataHartreeFockP0_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.conj_I]

/-- `errataHartreeFockP0` is idempotent. -/
theorem errataHartreeFockP0_mul_self :
    errataHartreeFockP0 * errataHartreeFockP0 = errataHartreeFockP0 := by
  rw [errataHartreeFockP0_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `errataHartreeFockP0` has real trace `1` (`Nₑ / 2 = 1`). -/
theorem trace_re_errataHartreeFockP0 : errataHartreeFockP0.trace.re = (2 : ℝ) / 2 := by
  rw [errataHartreeFockP0_def, Matrix.trace]
  simp [Fin.sum_univ_two]
  norm_num

private theorem errataHartreeFockH0_P0 : errataHartreeFockH0 errataHartreeFockP0 = 0 := by
  rw [errataHartreeFockH0_def, errataHartreeFockP0_def]
  norm_num

private theorem externalPotential_twoLevelModel_zero (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    externalPotential twoLevelModel Q 0 = 0 := by
  rw [externalPotential_def, twoLevelModel_def]
  simp

private theorem externalPotentialJac_twoLevelModel_zero (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    externalPotentialJac twoLevelModel Q 0 = 0 := by
  ext i j r s
  rw [externalPotentialJac_apply, twoLevelModel_def]
  dsimp only
  have hzero :
      (fun p : EuclideanSpace ℝ (Fin 4) ↦
        (![0, 0, (0 : EuclideanSpace ℝ (Fin 1)) 0 * p 1] : Fin 3 → ℝ)) =
      fun _ ↦ 0 := by
    ext p k
    fin_cases k <;> simp
  rw [hzero, fderiv_const_apply]
  simp

private theorem mmutTrajectory_errata_eq (k : ℕ) :
    mmutTrajectory (totalHamiltonian errataHartreeFockH0 twoLevelModel 0) 1
      errataHartreeFockP0 k = errataHartreeFockP0 := by
  have hH0 :
      ∀ t : ℝ, totalHamiltonian errataHartreeFockH0 twoLevelModel 0 errataHartreeFockP0 t = 0 := by
    intro t
    rw [totalHamiltonian_def, errataHartreeFockH0_P0, externalPotential_twoLevelModel_zero,
      add_zero]
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | j
      · exact mmutTrajectory_zero _ _ _
      · rw [mmutTrajectory_one, hH0]
        simp
      · rw [mmutTrajectory_add_two, ih (j + 1) (by omega), ih j (by omega), hH0]
        simp

/-- Feasible `2`-step MMUT trajectory `P` for the Hartree-Fock counterexample at `θ = 0`. -/
def errataHartreeFockTraj : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  feasibleStateSeq errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0 2 0

/-- Every entry `errataHartreeFockTraj k` equals `errataHartreeFockP0`. -/
theorem errataHartreeFockTraj_eq (k : Fin 2) :
    errataHartreeFockTraj k = errataHartreeFockP0 :=
  mmutTrajectory_errata_eq (k.1 + 1)

/-- At `k = 0` (`λ¹`), the omitted-`∂H₀/∂P` adjoint sequence evaluates to `0` at `(0, 0)`. -/
theorem errata_paperAdjointSeq_zero_entry :
    paperAdjointSeq errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0 twoLevelPT 1
      errataHartreeFockTraj 0 ⟨0, by decide⟩ 0 0 = 0 := by
  rw [paperAdjointSeq_def, repairedAdjointSeq_def]
  dsimp only
  rw [repairedAdjointSeqVal_lt errataHartreeFockH0 0 twoLevelModel 1 errataHartreeFockP0 twoLevelPT
      1 errataHartreeFockTraj 0 (by decide : 0 + 1 < 2),
    repairedAdjointSeqVal_of_ge errataHartreeFockH0 0 twoLevelModel 1 errataHartreeFockP0 twoLevelPT
      1 errataHartreeFockTraj 0 (by decide : 2 ≤ 0 + 2),
    adjointStep_def]
  dsimp only
  have hP1 : stateSeq errataHartreeFockP0 errataHartreeFockTraj (0 + 1) = errataHartreeFockP0 := by
    rw [stateSeq_succ_of_lt _ _ (by decide : 0 < 2), errataHartreeFockTraj_eq]
  have hzm : zetaMinus errataHartreeFockH0 0 twoLevelModel 1 errataHartreeFockP0 0 = 0 := by
    ext a b r s
    rw [zetaMinus_apply]
    simp [totalHamiltonianJac_apply, externalPotentialJac_twoLevelModel_zero]
  have hzp : zetaPlus errataHartreeFockH0 0 twoLevelModel 1 errataHartreeFockP0 0 = 0 := by
    ext a b r s
    rw [zetaPlus_apply]
    simp [totalHamiltonianJac_apply, externalPotentialJac_twoLevelModel_zero]
  rw [hP1, externalPotential_twoLevelModel_zero, externalPotentialJac_twoLevelModel_zero, hzm, hzp]
  simp

private theorem rightContract_errataH0Jac_zero_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    rightContract M (conjTensor4 (errataHartreeFockH0Jac errataHartreeFockP0)) 0 0 =
      M 0 1 + M 1 0 := by
  rw [rightContract_apply]
  simp only [conjTensor4_apply, errataHartreeFockH0Jac_def, hermitianBasisMatrix_fin_two_one,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- At `k = 0` (`λ¹`), the repaired adjoint sequence evaluates to `-1` at `(0, 0)`. -/
theorem errata_repairedAdjointSeq_zero_entry :
    repairedAdjointSeq errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1
      errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj 0 ⟨0, by decide⟩ 0 0 = -1 := by
  rw [repairedAdjointSeq_def]
  dsimp only
  rw [repairedAdjointSeqVal_lt errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1
      errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj 0 (by decide : 0 + 1 < 2),
    repairedAdjointSeqVal_last errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1
      errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj 0 (by decide : 0 < 2),
    repairedAdjointSeqVal_of_ge errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1
      errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj 0 (by decide : 2 ≤ 0 + 2),
    adjointStep_def]
  dsimp only
  have hP0 : stateSeq errataHartreeFockP0 errataHartreeFockTraj 0 = errataHartreeFockP0 :=
    stateSeq_zero _ _
  have hP1 : stateSeq errataHartreeFockP0 errataHartreeFockTraj 1 = errataHartreeFockP0 := by
    rw [stateSeq_succ_of_lt _ _ (by decide : 0 < 2), errataHartreeFockTraj_eq]
  have hP2 : stateSeq errataHartreeFockP0 errataHartreeFockTraj 2 = errataHartreeFockP0 := by
    rw [stateSeq_succ_of_lt _ _ (by decide : 1 < 2), errataHartreeFockTraj_eq]
  have hH1 : totalHamiltonian errataHartreeFockH0 twoLevelModel 0 errataHartreeFockP0 0 = 0 := by
    rw [totalHamiltonian_def, errataHartreeFockH0_P0, externalPotential_twoLevelModel_zero,
      add_zero]
  have hU1 : mmutPropagator (totalHamiltonian errataHartreeFockH0 twoLevelModel 0) 1
      (stateSeq errataHartreeFockP0 errataHartreeFockTraj) 1 = 1 := by
    rw [mmutPropagator_succ, hP1, show totalHamiltonian errataHartreeFockH0 twoLevelModel 0
      errataHartreeFockP0 (((0 + 1 : ℕ) : ℝ) * 1) = 0 by
        rw [totalHamiltonian_def, errataHartreeFockH0_P0, externalPotential_twoLevelModel_zero,
          add_zero],
      smul_zero, NormedSpace.exp_zero]
  have hexp0 : ∀ j l a b : Fin 2,
      expDerivTensor (0 : Matrix (Fin 2) (Fin 2) ℂ) a b j l =
        Matrix.single j l (1 : ℂ) a b := by
    intro j l a b
    rw [expDerivTensor_apply, TauCeti.expFDeriv_zero, one_apply_eq_self]
  have hzm :
      zetaMinus errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1 errataHartreeFockP0 0 =
        errataHartreeFockH0Jac errataHartreeFockP0 := by
    ext a b r s
    rw [zetaMinus_apply, hH1, smul_zero]
    simp only [hexp0, totalHamiltonianJac_apply, externalPotentialJac_twoLevelModel_zero]
    rw [Finset.sum_eq_single a (fun j _ hj ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [hj]) (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun l _ hl ↦ by simp [hl])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp
  have hzp :
      zetaPlus errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1 errataHartreeFockP0 0 =
        errataHartreeFockH0Jac errataHartreeFockP0 := by
    ext a b r s
    rw [zetaPlus_apply, hH1, smul_zero]
    simp only [hexp0, totalHamiltonianJac_apply, externalPotentialJac_twoLevelModel_zero]
    rw [Finset.sum_eq_single a (fun j _ hj ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [hj]) (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun l _ hl ↦ by simp [hl])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp
  rw [hP0, hP1, hP2, hU1, externalPotential_twoLevelModel_zero,
    externalPotentialJac_twoLevelModel_zero, hzm, hzp]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_one, Matrix.mul_one, zero_add]
  rw [rightContract_errataH0Jac_zero_zero, rightContract_errataH0Jac_zero_zero]
  simp only [fidelityGrad_def, fidelity_def, errataHartreeFockP0_def, twoLevelPT_def]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]

/-- The omitted-`∂H₀/∂P` adjoint sequence differs from `repairedAdjointSeq` on the Hartree-Fock
counterexample. -/
theorem errata_paperAdjointSeq_ne_repairedAdjointSeq :
    paperAdjointSeq errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0 twoLevelPT 1
        errataHartreeFockTraj 0 ≠
      repairedAdjointSeq errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1
        errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj 0 := by
  intro h
  have h00 := congrArg (fun Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ ↦ Λ ⟨0, by decide⟩ 0 0) h
  rw [errata_paperAdjointSeq_zero_entry, errata_repairedAdjointSeq_zero_entry] at h00
  norm_num at h00

/-- On the Hartree-Fock counterexample, `paperAdjointSeq` fails to be a stationary point of the
Lagrangian even when variations `δP` are restricted to Hermitian matrices. -/
theorem errata_paperAdjointSeq_not_hermitian_stationary :
    ¬ (∀ δP : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, (∀ k : Fin 2, (δP k).IsHermitian) →
        HasDerivAt (fun ε : ℝ ↦ lagrangian errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0
          twoLevelPT 2 1 (errataHartreeFockTraj + ε • δP)
          (paperAdjointSeq errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0 twoLevelPT 1
            errataHartreeFockTraj 0) 0) 0 0) := by
  intro hstat
  have hP : ∀ k : Fin 2, (errataHartreeFockTraj k).IsHermitian := fun k ↦ by
    rw [errataHartreeFockTraj_eq]
    exact isHermitian_errataHartreeFockP0
  have hΛ : ∀ k : Fin 2, (paperAdjointSeq errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0
      twoLevelPT 1 errataHartreeFockTraj 0 k).IsHermitian :=
    isHermitian_paperAdjointSeq twoLevelModel 1 errataHartreeFockP0 twoLevelPT 1
      errataHartreeFockTraj 0 isHermitian_errataHartreeFockP0 hP isHermitian_twoLevelPT
      fun Q _ ↦ isHermitian_errataHartreeFockH0 Q
  have heq := (hermitian_state_stationarity_iff_repairedAdjointSeq errataHartreeFockH0Jac
    twoLevelModel 1 errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj
    (paperAdjointSeq errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0 twoLevelPT 1
      errataHartreeFockTraj 0) 0 isHermitian_errataHartreeFockP0 hP isHermitian_twoLevelPT hΛ
    (fun Q _ ↦ isHermitian_errataHartreeFockH0 Q)
    (fun k ↦ differentiableAt_errataHartreeFockH0 _)
    (fun k Y hY ↦ fderiv_errataHartreeFockH0_hermitian _ Y hY)
    (fun k ↦ differentiableAt_twoLevelModel_control _ 0)).mp hstat
  exact errata_paperAdjointSeq_ne_repairedAdjointSeq heq

/-- On the same Hartree-Fock counterexample, `repairedAdjointSeq` (which includes `∂H₀ / ∂P`)
satisfies exact state stationarity `∇_P L = 0` over all complex matrix variations `δP`. -/
theorem errata_repairedAdjointSeq_stationary :
    ∀ δP : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      HasDerivAt (fun ε : ℝ ↦ lagrangian errataHartreeFockH0 twoLevelModel 1 errataHartreeFockP0
        twoLevelPT 2 1 (errataHartreeFockTraj + ε • δP)
        (repairedAdjointSeq errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1
          errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj 0) 0) 0 0 := by
  have hP : ∀ k : Fin 2, (errataHartreeFockTraj k).IsHermitian := fun k ↦ by
    rw [errataHartreeFockTraj_eq]
    exact isHermitian_errataHartreeFockP0
  exact (state_stationarity_iff_repairedAdjointSeq errataHartreeFockH0Jac
    twoLevelModel 1 errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj
    (repairedAdjointSeq errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel 1
      errataHartreeFockP0 twoLevelPT 1 errataHartreeFockTraj 0) 0 isHermitian_errataHartreeFockP0
    hP isHermitian_twoLevelPT isHermitian_errataHartreeFockH0
    (fun k ↦ differentiableAt_errataHartreeFockH0 _)
    (fun k Y hY ↦ fderiv_errataHartreeFockH0_hermitian _ Y hY)
    (fun k A Y hA ↦ re_frobeniusInner_fderiv_errataHartreeFockH0 _ A Y hA)
    (fun k ↦ differentiableAt_twoLevelModel_control _ 0)).mpr rfl

end HartreeFockAdjointCounterexample

end Papers.arxiv_2412_03672
