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

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Discrete-Time MMUT Dynamics for Time-Dependent Hartree-Fock Control

This module formalizes the discrete-time Modified Midpoint Unitary Transform (MMUT) propagation
scheme and its exact discrete-time conservation laws for time-dependent Hartree-Fock (TDHF)
dynamics (Bhat, Bassi, and Isborn, 2024, Section 2.2).

## Main declarations

* `Papers.arxiv_2412_03672.mmutPropagator`, `Papers.arxiv_2412_03672.mmutPair`,
  `Papers.arxiv_2412_03672.mmutTrajectory`: the one-step initial propagator
  `U^0 = exp(-i \Delta t H(P^0, 0))`, the two-step midpoint propagators
  `U^k = exp(-2i \Delta t H(P^k, k \Delta t))`, and the leapfrog unitary trajectory
  `P^{k+1} = U^k P^{k-1} (U^k)^\dagger`.
* `Papers.arxiv_2412_03672.conjTranspose_exp_neg_I_smul`,
  `Papers.arxiv_2412_03672.exp_neg_I_smul_mem_unitaryGroup`,
  `Papers.arxiv_2412_03672.mmutPropagator_mem_unitaryGroup`: unitarity of matrix exponentials
  of anti-Hermitian generators.
* `Papers.arxiv_2412_03672.mmutTrajectory_isHermitian`,
  `Papers.arxiv_2412_03672.mmutTrajectory_idempotent`,
  `Papers.arxiv_2412_03672.mmutTrajectory_trace`,
  `Papers.arxiv_2412_03672.mmutTrajectory_fidelity_bounds`: exact discrete-time conservation of
  Hermiticity, idempotency, trace, and quantum state fidelity bounds `[0, N_e / 2]`.
* `Papers.arxiv_2412_03672.totalHamiltonian`,
  `Papers.arxiv_2412_03672.isHermitian_totalHamiltonian`,
  `Papers.arxiv_2412_03672.mmutTrajectory_totalHamiltonian_invariants`: full density-dependent
  Hartree-Fock Hamiltonian under parametric dipole feedback control and discrete conservation laws.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section MMUT

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One-step (`k = 0`) and two-step (`k + 1`) MMUT unitary propagators for a density-dependent
Hamiltonian `H` and step size `dt`:
`U^0 = exp(-i dt H(P^0, 0))` and `U^{k+1} = exp(-2i dt H(P^{k+1}, (k + 1) dt))`. -/
@[expose]
def mmutPropagator (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H (P 0) 0)
  | k + 1 =>
      NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) • H (P (k + 1)) (((k + 1 : ℕ) : ℝ) * dt))

/-- Unfolding lemma for `mmutPropagator`. -/
theorem mmutPropagator_def (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P : ℕ → Matrix n n ℂ) :
    mmutPropagator H dt P = fun
      | 0 => NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H (P 0) 0)
      | k + 1 =>
          NormedSpace.exp
            ((-2 * Complex.I * (dt : ℂ)) • H (P (k + 1)) (((k + 1 : ℕ) : ℝ) * dt)) :=
  rfl

/-- Evaluation of `mmutPropagator` at step `0`. -/
@[simp, grind =]
theorem mmutPropagator_zero (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P : ℕ → Matrix n n ℂ) :
    mmutPropagator H dt P 0 = NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H (P 0) 0) :=
  rfl

/-- Evaluation of `mmutPropagator` at step `k + 1`. -/
@[simp, grind =]
theorem mmutPropagator_succ (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P : ℕ → Matrix n n ℂ) (k : ℕ) :
    mmutPropagator H dt P (k + 1) =
      NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) • H (P (k + 1)) (((k + 1 : ℕ) : ℝ) * dt)) :=
  rfl

/-- The conjugate transpose of `exp((-i c) • H)` for a Hermitian matrix `H` and real `c` is
`exp((i c) • H)`. -/
theorem conjTranspose_exp_neg_I_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ) :
    (NormedSpace.exp ((-Complex.I * (c : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (c : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp [mul_comm]

/-- For a Hermitian matrix `H` and real scalar `c`, `exp((-i c) • H)` belongs to the unitary
group `Matrix.unitaryGroup n ℂ`. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ) :
    NormedSpace.exp ((-Complex.I * (c : ℂ)) • H) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    conjTranspose_exp_neg_I_smul hH c]
  have hneg : (-Complex.I * (c : ℂ)) • H = -((Complex.I * (c : ℂ)) • H) := by
    rw [← neg_smul, neg_mul]
  rw [hneg]
  exact Matrix.exp_neg_mul_exp ((Complex.I * (c : ℂ)) • H)

/-- Every MMUT propagator `mmutPropagator H dt P k` is unitary whenever `H` takes Hermitian
values. -/
theorem mmutPropagator_mem_unitaryGroup {H : Matrix n n ℂ → ℝ → Matrix n n ℂ}
    (hH : ∀ Q t, (H Q t).IsHermitian) (dt : ℝ) (P : ℕ → Matrix n n ℂ) (k : ℕ) :
    mmutPropagator H dt P k ∈ Matrix.unitaryGroup n ℂ := by
  cases k with
  | zero =>
      rw [mmutPropagator_zero]
      exact exp_neg_I_smul_mem_unitaryGroup (hH (P 0) 0) dt
  | succ k =>
      rw [mmutPropagator_succ]
      have hsc :
          (-2 * Complex.I * (dt : ℂ)) • H (P (k + 1)) (((k + 1 : ℕ) : ℝ) * dt) =
            (-Complex.I * ((2 * dt : ℝ) : ℂ)) • H (P (k + 1)) (((k + 1 : ℕ) : ℝ) * dt) := by
        congr 1
        push_cast
        ring
      rw [hsc]
      exact exp_neg_I_smul_mem_unitaryGroup (hH (P (k + 1)) (((k + 1 : ℕ) : ℝ) * dt)) (2 * dt)

/-- Auxiliary two-step state pair `(P^k, P^{k-1})` (with `(P^0, P^0)` at `k = 0`) generating the
MMUT trajectory by primitive recursion. -/
@[expose]
def mmutPair (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ) (P0 : Matrix n n ℂ) :
    ℕ → Matrix n n ℂ × Matrix n n ℂ
  | 0 => (P0, P0)
  | 1 =>
      let U0 := NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H P0 0)
      (U0 * P0 * U0ᴴ, P0)
  | k + 2 =>
      let prev := mmutPair H dt P0 (k + 1)
      let Uk := NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) • H prev.1 (((k + 1 : ℕ) : ℝ) * dt))
      (Uk * prev.2 * Ukᴴ, prev.1)

/-- Unfolding lemma for `mmutPair`. -/
theorem mmutPair_def (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ) (P0 : Matrix n n ℂ) :
    mmutPair H dt P0 = fun
      | 0 => (P0, P0)
      | 1 =>
          let U0 := NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H P0 0)
          (U0 * P0 * U0ᴴ, P0)
      | k + 2 =>
          let prev := mmutPair H dt P0 (k + 1)
          let Uk := NormedSpace.exp
            ((-2 * Complex.I * (dt : ℂ)) • H prev.1 (((k + 1 : ℕ) : ℝ) * dt))
          (Uk * prev.2 * Ukᴴ, prev.1) := by
  funext k
  rcases k with _ | _ | k <;> rfl

private theorem mmutPair_snd (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P0 : Matrix n n ℂ) (k : ℕ) :
    (mmutPair H dt P0 (k + 1)).2 = (mmutPair H dt P0 k).1 := by
  cases k <;> rfl

/-- The discrete-time MMUT density matrix trajectory `P^k` starting from `P^0 = P0`. -/
@[expose]
def mmutTrajectory (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ) (P0 : Matrix n n ℂ)
    (k : ℕ) : Matrix n n ℂ :=
  (mmutPair H dt P0 k).1

/-- Unfolding lemma for `mmutTrajectory`. -/
theorem mmutTrajectory_def (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P0 : Matrix n n ℂ) (k : ℕ) :
    mmutTrajectory H dt P0 k = (mmutPair H dt P0 k).1 :=
  rfl

/-- Initial value `mmutTrajectory H dt P0 0 = P0`. -/
@[simp, grind =]
theorem mmutTrajectory_zero (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P0 : Matrix n n ℂ) :
    mmutTrajectory H dt P0 0 = P0 :=
  rfl

/-- First MMUT step `P^1 = U^0 P^0 (U^0)ᴴ`. -/
theorem mmutTrajectory_one (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P0 : Matrix n n ℂ) :
    mmutTrajectory H dt P0 1 =
      let U0 := NormedSpace.exp ((-Complex.I * (dt : ℂ)) • H P0 0)
      U0 * P0 * U0ᴴ :=
  rfl

/-- Leapfrog MMUT step `P^{k+2} = U^{k+1} P^k (U^{k+1})ᴴ`. -/
theorem mmutTrajectory_add_two (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P0 : Matrix n n ℂ) (k : ℕ) :
    mmutTrajectory H dt P0 (k + 2) =
      let Uk := NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) •
          H (mmutTrajectory H dt P0 (k + 1)) (((k + 1 : ℕ) : ℝ) * dt))
      Uk * mmutTrajectory H dt P0 k * Ukᴴ := by
  dsimp only [mmutTrajectory, mmutPair]
  rw [mmutPair_snd]

/-- First MMUT step written in terms of `mmutPropagator`. -/
theorem mmutTrajectory_step_one (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P0 : Matrix n n ℂ) :
    mmutTrajectory H dt P0 1 =
      mmutPropagator H dt (mmutTrajectory H dt P0) 0 * P0 *
        (mmutPropagator H dt (mmutTrajectory H dt P0) 0)ᴴ := by
  rw [mmutTrajectory_one, mmutPropagator_zero, mmutTrajectory_zero]

/-- Leapfrog MMUT step `k + 2` written in terms of `mmutPropagator`. -/
theorem mmutTrajectory_step_succ (H : Matrix n n ℂ → ℝ → Matrix n n ℂ) (dt : ℝ)
    (P0 : Matrix n n ℂ) (k : ℕ) :
    mmutTrajectory H dt P0 (k + 2) =
      mmutPropagator H dt (mmutTrajectory H dt P0) (k + 1) * mmutTrajectory H dt P0 k *
        (mmutPropagator H dt (mmutTrajectory H dt P0) (k + 1))ᴴ := by
  rw [mmutTrajectory_add_two, mmutPropagator_succ]

private theorem isHermitian_conj_unitary {U Q : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hQ : Q.IsHermitian) :
    (U * Q * Uᴴ).IsHermitian := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hQ.eq]
  calc
    U * (Q * Uᴴ) = U * Q * Uᴴ * 1 := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = U * Q * Uᴴ * (U * Uᴴ) := by rw [hUU]
    _ = U * Q * Uᴴ := by rw [hUU, Matrix.mul_one]

private theorem idempotent_conj_unitary {U Q : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hQ : Q * Q = Q) :
    (U * Q * Uᴴ) * (U * Q * Uᴴ) = U * Q * Uᴴ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  calc
    (U * Q * Uᴴ) * (U * Q * Uᴴ) = U * Q * (Uᴴ * U) * Q * Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = U * (Q * Q) * Uᴴ := by
      rw [hUU, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = U * Q * Uᴴ := by
      rw [hQ]

private theorem trace_conj_unitary {U Q : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    (U * Q * Uᴴ).trace = Q.trace := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

/-- Hermiticity is preserved at every step of the MMUT trajectory when `P0` and `H` are
Hermitian. -/
theorem mmutTrajectory_isHermitian {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {dt : ℝ}
    {P0 : Matrix n n ℂ} (hP0 : P0.IsHermitian) (hH : ∀ Q t, (H Q t).IsHermitian) :
    ∀ k : ℕ, (mmutTrajectory H dt P0 k).IsHermitian := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hP0
      · rw [mmutTrajectory_step_one]
        exact isHermitian_conj_unitary (mmutPropagator_mem_unitaryGroup hH dt _ 0) hP0
      · rw [mmutTrajectory_step_succ]
        exact isHermitian_conj_unitary
          (mmutPropagator_mem_unitaryGroup hH dt _ (k + 1)) (ih k (by omega))

/-- Idempotency `P^k * P^k = P^k` is preserved at every step of the MMUT trajectory when `P0` is
idempotent and `H` is Hermitian. -/
theorem mmutTrajectory_idempotent {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {dt : ℝ}
    {P0 : Matrix n n ℂ} (hP0 : P0 * P0 = P0) (hH : ∀ Q t, (H Q t).IsHermitian) :
    ∀ k : ℕ, mmutTrajectory H dt P0 k * mmutTrajectory H dt P0 k = mmutTrajectory H dt P0 k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hP0
      · rw [mmutTrajectory_step_one]
        exact idempotent_conj_unitary (mmutPropagator_mem_unitaryGroup hH dt _ 0) hP0
      · rw [mmutTrajectory_step_succ]
        exact idempotent_conj_unitary
          (mmutPropagator_mem_unitaryGroup hH dt _ (k + 1)) (ih k (by omega))

/-- Trace is preserved at every step of the MMUT trajectory when `H` is Hermitian. -/
theorem mmutTrajectory_trace {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {dt : ℝ}
    {P0 : Matrix n n ℂ} (hH : ∀ Q t, (H Q t).IsHermitian) :
    ∀ k : ℕ, (mmutTrajectory H dt P0 k).trace = P0.trace := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · rw [mmutTrajectory_step_one]
        exact trace_conj_unitary (mmutPropagator_mem_unitaryGroup hH dt _ 0)
      · rw [mmutTrajectory_step_succ,
          trace_conj_unitary (mmutPropagator_mem_unitaryGroup hH dt _ (k + 1))]
        exact ih k (by omega)

/-- Sharp two-sided bounds `0 ≤ fidelity (P^k) PT ≤ Ne / 2` along any MMUT trajectory starting
from an `Ne`-electron Hermitian idempotent density matrix `P0` toward a Hermitian idempotent
target `PT`. -/
theorem mmutTrajectory_fidelity_bounds {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {dt : ℝ}
    {P0 PT : Matrix n n ℂ} (Ne : ℕ)
    (hP0_herm : P0.IsHermitian) (hP0_idem : P0 * P0 = P0)
    (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT)
    (hH : ∀ Q t, (H Q t).IsHermitian) :
    ∀ k : ℕ,
      0 ≤ fidelity (mmutTrajectory H dt P0 k) PT ∧
        fidelity (mmutTrajectory H dt P0 k) PT ≤ (Ne : ℝ) / 2 := by
  intro k
  refine fidelity_bounds Ne (mmutTrajectory_isHermitian hP0_herm hH k)
    (mmutTrajectory_idempotent hP0_idem hH k) ?_ hPT_herm hPT_idem
  rw [mmutTrajectory_trace hH k, hP0_tr]

end MMUT

section OptimalControl

variable {N M : ℕ}

/-- Full density-dependent Hartree-Fock Hamiltonian `H(P, t; θ) = H_0(P) + V^{ext}(P; θ)` under
parametric dipole feedback control. -/
@[expose]
def totalHamiltonian (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (θ : EuclideanSpace ℝ (Fin M))
    (P : Matrix (Fin N) (Fin N) ℂ) (_t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  H0 P + externalPotential model P θ

/-- Unfolding lemma for `totalHamiltonian`. -/
theorem totalHamiltonian_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (θ : EuclideanSpace ℝ (Fin M))
    (P : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    totalHamiltonian H0 model θ P t = H0 P + externalPotential model P θ :=
  rfl

/-- `totalHamiltonian H0 model θ P t` is Hermitian whenever `P` is Hermitian and `H0` preserves
Hermiticity. -/
theorem isHermitian_totalHamiltonian
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (θ : EuclideanSpace ℝ (Fin M))
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) (t : ℝ) :
    (totalHamiltonian H0 model θ P t).IsHermitian :=
  (hH0 P hP).add (isHermitian_externalPotential model P θ)

/-- Hermiticity is preserved along `mmutTrajectory` driven by `totalHamiltonian H0 model θ`
when `P0` is Hermitian and `H0` preserves Hermiticity on Hermitian matrices. -/
theorem mmutTrajectory_totalHamiltonian_isHermitian
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (θ : EuclideanSpace ℝ (Fin M))
    (dt : ℝ) {P0 : Matrix (Fin N) (Fin N) ℂ} (hP0 : P0.IsHermitian) :
    ∀ k : ℕ, (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k).IsHermitian := by
  let H := totalHamiltonian H0 model θ
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hP0
      · have hU0 : mmutPropagator H dt (mmutTrajectory H dt P0) 0 ∈
            Matrix.unitaryGroup (Fin N) ℂ := by
          rw [mmutPropagator_zero, mmutTrajectory_zero]
          exact exp_neg_I_smul_mem_unitaryGroup
            (isHermitian_totalHamiltonian hH0 model θ hP0 0) dt
        rw [mmutTrajectory_step_one]
        exact isHermitian_conj_unitary hU0 hP0
      · have hk_herm := ih k (by omega)
        have hk1_herm := ih (k + 1) (by omega)
        have hUk : mmutPropagator H dt (mmutTrajectory H dt P0) (k + 1) ∈
            Matrix.unitaryGroup (Fin N) ℂ := by
          rw [mmutPropagator_succ]
          have hsc :
              (-2 * Complex.I * (dt : ℂ)) •
                  H (mmutTrajectory H dt P0 (k + 1)) (((k + 1 : ℕ) : ℝ) * dt) =
                (-Complex.I * ((2 * dt : ℝ) : ℂ)) •
                  H (mmutTrajectory H dt P0 (k + 1)) (((k + 1 : ℕ) : ℝ) * dt) := by
            congr 1
            push_cast
            ring
          rw [hsc]
          exact exp_neg_I_smul_mem_unitaryGroup
            (isHermitian_totalHamiltonian hH0 model θ hk1_herm _) (2 * dt)
        rw [mmutTrajectory_step_succ]
        exact isHermitian_conj_unitary hUk hk_herm

/-- Conservation of Hermiticity, idempotency, and trace along `mmutTrajectory` driven by
`totalHamiltonian H0 model θ` when `H0` preserves Hermiticity on Hermitian matrices. -/
theorem mmutTrajectory_totalHamiltonian_invariants
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q, Q.IsHermitian → (H0 Q).IsHermitian)
    (model : DipoleControlModel N M) (θ : EuclideanSpace ℝ (Fin M))
    (dt : ℝ) {P0 : Matrix (Fin N) (Fin N) ℂ}
    (hP0_herm : P0.IsHermitian) (hP0_idem : P0 * P0 = P0) :
    ∀ k : ℕ,
      let Pk := mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k
      Pk.IsHermitian ∧ Pk * Pk = Pk ∧ Pk.trace = P0.trace := by
  let H := totalHamiltonian H0 model θ
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | k
      · refine ⟨?_, ?_, ?_⟩
        · simpa using hP0_herm
        · simpa using hP0_idem
        · rfl
      · have hU0 : mmutPropagator H dt (mmutTrajectory H dt P0) 0 ∈
            Matrix.unitaryGroup (Fin N) ℂ := by
          rw [mmutPropagator_zero, mmutTrajectory_zero]
          exact exp_neg_I_smul_mem_unitaryGroup
            (isHermitian_totalHamiltonian hH0 model θ hP0_herm 0) dt
        refine ⟨?_, ?_, ?_⟩
        · rw [mmutTrajectory_step_one]
          exact isHermitian_conj_unitary hU0 hP0_herm
        · rw [mmutTrajectory_step_one]
          exact idempotent_conj_unitary hU0 hP0_idem
        · rw [mmutTrajectory_step_one]
          exact trace_conj_unitary hU0
      · obtain ⟨hk_herm, hk_idem, hk_tr⟩ := ih k (by omega)
        obtain ⟨hk1_herm, _, _⟩ := ih (k + 1) (by omega)
        have hUk : mmutPropagator H dt (mmutTrajectory H dt P0) (k + 1) ∈
            Matrix.unitaryGroup (Fin N) ℂ := by
          rw [mmutPropagator_succ]
          have hsc :
              (-2 * Complex.I * (dt : ℂ)) •
                  H (mmutTrajectory H dt P0 (k + 1)) (((k + 1 : ℕ) : ℝ) * dt) =
                (-Complex.I * ((2 * dt : ℝ) : ℂ)) •
                  H (mmutTrajectory H dt P0 (k + 1)) (((k + 1 : ℕ) : ℝ) * dt) := by
            congr 1
            push_cast
            ring
          rw [hsc]
          exact exp_neg_I_smul_mem_unitaryGroup
            (isHermitian_totalHamiltonian hH0 model θ hk1_herm _) (2 * dt)
        refine ⟨?_, ?_, ?_⟩
        · rw [mmutTrajectory_step_succ]
          exact isHermitian_conj_unitary hUk hk_herm
        · rw [mmutTrajectory_step_succ]
          exact idempotent_conj_unitary hUk hk_idem
        · rw [mmutTrajectory_step_succ, trace_conj_unitary hUk]
          exact hk_tr

end OptimalControl

end Papers.arxiv_2412_03672

