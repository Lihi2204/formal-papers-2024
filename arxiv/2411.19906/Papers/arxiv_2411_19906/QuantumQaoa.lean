module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Lotfi, Ian McQuillan, Steven Rayan, "A
   Graph-Based Classical and Quantum Approach to Deterministic L-System Inference",
   arXiv:2411.19906, https://arxiv.org/abs/2411.19906. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2411_19906.QuboMis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum QAOA Hamiltonians, Unitary Circuits, and Measurement Expectations

This module formalizes the quantum QAOA construction in Sections 2.3 and 4
(`main.tex:213–225, 483–546`) of Lotfi, McQuillan, and Rayan, *"A Graph-Based Classical and
Quantum Approach to Deterministic L-System Inference"* (`arXiv:2411.19906`), building directly on
`Cslib.Quantum.pauliXPow` and `Cslib.Quantum.pauliZPow` from `CslibFrontier` and Mathlib's matrix
exponential `NormedSpace.exp`.

## Main definitions

* `Papers.arxiv_2411_19906.pauliZAt`, `Papers.arxiv_2411_19906.pauliXAt`: single-qubit Pauli
  operators `Z_i`, `X_i` on `n = |V|` qubits via `Cslib.Quantum.pauliZPow`/`pauliXPow`.
* `Papers.arxiv_2411_19906.numOp`: projector `(I - Z_i) / 2` encoding binary variable `x_i`.
* `Papers.arxiv_2411_19906.quboHamiltonian`, `Papers.arxiv_2411_19906.isingHamiltonian`:
  classical-to-quantum QUBO Hamiltonian and its Ising expansion (`main.tex:484, 491`).
* `Papers.arxiv_2411_19906.mixingHamiltonian`: QAOA mixing Hamiltonian `H_M = ∑_i X_i`
  (`main.tex:494`).
* `Papers.arxiv_2411_19906.rotX`, `Papers.arxiv_2411_19906.rotZ`,
  `Papers.arxiv_2411_19906.rotZZ`: Pauli rotation gates `R_{X_i}`, `R_{Z_i}`, `R_{Z_i Z_j}`.
* `Papers.arxiv_2411_19906.plusState`, `Papers.arxiv_2411_19906.qaoaCircuit`: initial state
  `|+⟩^{⊗ n}` and `p`-layer QAOA unitary (`main.tex:221, 502`).

## Main results

* `Papers.arxiv_2411_19906.quboHamiltonian_apply`: diagonal evaluation of the QUBO Hamiltonian
  on computational basis states `|z⟩`.
* `Papers.arxiv_2411_19906.quboHamiltonian_eq_const_add_isingHamiltonian`: exact equivalence
  of the QUBO Hamiltonian and the Ising Hamiltonian up to a scalar multiple of `I`
  (`main.tex:484–491`).
* `Papers.arxiv_2411_19906.exp_mixingHamiltonian_eq_prod_rotX`: exact mixing unitary
  factorization `exp(-i β H_M) = ∏_i R_{X_i}(2 β)` (`main.tex:499`).
* `Papers.arxiv_2411_19906.exp_isingHamiltonian_eq_prod_rotZZ_mul_rotZ`: exact cost unitary
  factorization into `R_{Z_i Z_j}` and `R_{Z_i}` gates (correcting the missing `γ`, sign, and
  factor of `2` in `main.tex:498`).
* `Papers.arxiv_2411_19906.qaoaCircuit_mem_unitaryGroup`,
  `Papers.arxiv_2411_19906.qaoaState_norm_sq`,
  `Papers.arxiv_2411_19906.expectation_quboHamiltonian`: unitarity, state normalization, and
  exact measurement expectation identity.
* `Papers.arxiv_2411_19906.cost_unitary_formula_counterexample`,
  `Papers.arxiv_2411_19906.qaoaCircuit_reversed_trivial_one`,
  `Papers.arxiv_2411_19906.qaoaCircuit_one_nontrivial`: witnesses for the `main.tex:498` and
  `main.tex:502` discrepancies and non-collapse of the Algorithm 1 QAOA circuit.
-/

public section

namespace Papers.arxiv_2411_19906

open Matrix Complex Cslib.Quantum Cslib.BitString

universe u

section BitEncoding

variable {V : Type u}

/-- Binary real value of a qubit bit (`false ↦ 0`, `true ↦ 1`). -/
def bitReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Binary indicator vector `x(z) ∈ {0, 1}^V` of a computational basis state `z : V → Bool`. -/
def bitVec (z : V → Bool) : V → ℝ :=
  fun i ↦ bitReal (z i)

theorem bitVec_apply (z : V → Bool) (i : V) : bitVec z i = if z i then 1 else 0 := by
  rfl

theorem bitVec_zero_or_one (z : V → Bool) (i : V) : bitVec z i = 0 ∨ bitVec z i = 1 := by
  cases h : z i <;> simp [bitVec, bitReal, h]

end BitEncoding

section PauliOperators

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Single-qubit Pauli-Z operator `Z_i` on qubit `i` (`main.tex:217`), defined via
`Cslib.Quantum.pauliZPow`. -/
noncomputable def pauliZAt (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliZPow (Pi.single i true)

/-- Single-qubit Pauli-X operator `X_i` on qubit `i` (`main.tex:218`), defined via
`Cslib.Quantum.pauliXPow`. -/
def pauliXAt (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliXPow (Pi.single i true)

private theorem pi_single_true_dotProduct (i : V) (z : V → Bool) :
    (Pi.single i true : V → Bool) ⬝ᵥ z = z i := by
  change ∑ j : V, (Pi.single i true : V → Bool) j * z j = z i
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    cases z i <;> rfl
  · intro j _ hji
    simp only [Pi.single_eq_of_ne hji]
    rfl
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem pauliZAt_apply (i : V) (y z : V → Bool) :
    pauliZAt i y z = if y = z then (if z i then (-1 : ℂ) else 1) else 0 := by
  rw [pauliZAt, pauliZPow_apply, pi_single_true_dotProduct]
  split_ifs with hyz hz
  · simp [hz, signVal_true]
  · simp [hz, signVal_false]
  · rfl

theorem pauliZAt_eq_diagonal (i : V) :
    pauliZAt i = Matrix.diagonal fun z : V → Bool ↦ if z i then (-1 : ℂ) else 1 := by
  ext y z
  rw [pauliZAt_apply, Matrix.diagonal_apply]
  rcases eq_or_ne y z with rfl | h
  · simp
  · simp [h]

theorem pauliZAt_isHermitian (i : V) : (pauliZAt i).IsHermitian :=
  pauliZPow_isHermitian (Pi.single i true)

theorem pauliXAt_isHermitian (i : V) : (pauliXAt i).IsHermitian :=
  pauliXPow_isHermitian (Pi.single i true)

theorem pauliZAt_comm (i j : V) : Commute (pauliZAt i) (pauliZAt j) := by
  change pauliZAt i * pauliZAt j = pauliZAt j * pauliZAt i
  rw [pauliZAt, pauliZAt, pauliZPow_mul, pauliZPow_mul, add_comm]

theorem pauliXAt_comm (i j : V) : Commute (pauliXAt i) (pauliXAt j) := by
  change pauliXAt i * pauliXAt j = pauliXAt j * pauliXAt i
  rw [pauliXAt, pauliXAt, pauliXPow_mul, pauliXPow_mul, add_comm]

theorem pauliZAt_mul_self (i : V) : pauliZAt i * pauliZAt i = 1 :=
  pauliZPow_mul_self (Pi.single i true)

theorem pauliXAt_mul_self (i : V) : pauliXAt i * pauliXAt i = 1 :=
  pauliXPow_mul_self (Pi.single i true)

/-- The number/projector operator `(I - Z_i) / 2` encoding binary variable `x_i`
(`main.tex:483`). -/
noncomputable def numOp (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  ((1 : ℂ) / 2) • ((1 : Matrix (V → Bool) (V → Bool) ℂ) - pauliZAt i)

theorem numOp_eq_diagonal (i : V) :
    numOp i = Matrix.diagonal fun z : V → Bool ↦ (bitVec z i : ℂ) := by
  ext y z
  simp only [numOp, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, pauliZAt_apply,
    Matrix.diagonal_apply, smul_eq_mul, bitVec, bitReal]
  rcases eq_or_ne y z with rfl | hyz
  · cases h : y i <;> norm_num
  · simp [hyz]

theorem numOp_apply (i : V) (y z : V → Bool) :
    numOp i y z = if y = z then (bitVec z i : ℂ) else 0 := by
  rw [numOp_eq_diagonal, Matrix.diagonal_apply]
  rcases eq_or_ne y z with rfl | h
  · simp
  · simp [h]

/-! ### QUBO and Ising Hamiltonians (`main.tex:483–495`) -/

/-- The quantum QUBO Hamiltonian obtained by substituting `x_i ↦ (I - Z_i) / 2` into
`∑_{i,j} A_{ij} x_i x_j - ∑_i b_i x_i` (`main.tex:483–484`). -/
noncomputable def quboHamiltonian (A : Matrix V V ℝ) (b : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ i : V, ∑ j : V, (A i j : ℂ) • (numOp i * numOp j) -
    ∑ i : V, (b i : ℂ) • numOp i

/-- The expanded Ising Hamiltonian (`main.tex:486, 491`):
`H_C = ∑_{i,j} (A_{ij} / 4) Z_i Z_j - ∑_i ((1/2) ∑_j A_{ij} - b_i / 2) Z_i`. -/
noncomputable def isingHamiltonian (A : Matrix V V ℝ) (b : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) • (pauliZAt i * pauliZAt j) -
    ∑ i : V, ((((1 : ℝ) / 2 * (∑ j : V, A i j) - b i / 2 : ℝ)) : ℂ) • pauliZAt i

/-- Constant scalar shift between `quboHamiltonian A b` and `isingHamiltonian A b`. -/
noncomputable def isingConstOffset (A : Matrix V V ℝ) (b : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (∑ i : V, ∑ j : V, A i j) - (1 / 2 : ℝ) * (∑ i : V, b i)

/-- The QUBO Hamiltonian is diagonal in the computational basis with diagonal entry
`x(z)ᵀ A x(z) - ∑_i b_i x_i(z)`. -/
theorem quboHamiltonian_eq_diagonal (A : Matrix V V ℝ) (b : V → ℝ) :
    quboHamiltonian A b = Matrix.diagonal fun z : V → Bool ↦
      ((bitVec z ⬝ᵥ (A *ᵥ bitVec z) - ∑ i : V, b i * bitVec z i : ℝ) : ℂ) := by
  ext y z
  have hmul : ∀ i j : V,
      (numOp i * numOp j) y z = if y = z then (bitVec z i : ℂ) * (bitVec z j : ℂ) else 0 := by
    intro i j
    rw [numOp_eq_diagonal, numOp_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h]
  simp only [quboHamiltonian, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, hmul, numOp_apply, Matrix.diagonal_apply]
  split_ifs with hyz
  · subst hyz
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp

theorem quboHamiltonian_apply (A : Matrix V V ℝ) (b : V → ℝ) (y z : V → Bool) :
    quboHamiltonian A b y z =
      if y = z then
        ((bitVec z ⬝ᵥ (A *ᵥ bitVec z) - ∑ i : V, b i * bitVec z i : ℝ) : ℂ)
      else 0 := by
  rw [quboHamiltonian_eq_diagonal, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

/-- The Ising Hamiltonian is diagonal in the computational basis. -/
theorem isingHamiltonian_eq_diagonal (A : Matrix V V ℝ) (b : V → ℝ) :
    isingHamiltonian A b = Matrix.diagonal fun z : V → Bool ↦
      ∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) *
          ((if z i then (-1 : ℂ) else 1) * (if z j then (-1 : ℂ) else 1)) -
        ∑ i : V, ((((1 : ℝ) / 2 * (∑ j : V, A i j) - b i / 2 : ℝ)) : ℂ) *
          (if z i then (-1 : ℂ) else 1) := by
  ext y z
  have hmul : ∀ i j : V,
      (pauliZAt i * pauliZAt j) y z =
        if y = z then (if z i then (-1 : ℂ) else 1) * (if z j then (-1 : ℂ) else 1) else 0 := by
    intro i j
    rw [pauliZAt_eq_diagonal, pauliZAt_eq_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases h : y = z
    · subst h; simp
    · simp [h]
  simp only [isingHamiltonian, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, hmul, pauliZAt_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · simp [hyz]

/-- Exact Ising expansion (`main.tex:484–491`): for any symmetric real matrix `A`,
`quboHamiltonian A b = isingConstOffset A b • I + isingHamiltonian A b`. -/
theorem quboHamiltonian_eq_const_add_isingHamiltonian {A : Matrix V V ℝ} (hA : A.IsSymm)
    (b : V → ℝ) :
    quboHamiltonian A b =
      (isingConstOffset A b : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        isingHamiltonian A b := by
  have hsym : ∀ i j : V, A j i = A i j := fun i j ↦ by
    have h := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using h
  have hterm : ∀ i j : V,
      numOp i * numOp j =
        ((1 : ℂ) / 4) • (1 - pauliZAt i - pauliZAt j + pauliZAt i * pauliZAt j) := by
    intro i j
    simp only [numOp, smul_mul_smul_comm]
    have h14 : ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = (1 : ℂ) / 4 := by ring
    rw [h14]
    congr 1
    noncomm_ring
  have hquad : ∑ i : V, ∑ j : V, (A i j : ℂ) • (numOp i * numOp j) =
      (((1 / 4 : ℝ) * (∑ i : V, ∑ j : V, A i j) : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        ∑ i : V, (((1 : ℝ) / 2 * (∑ j : V, A i j) : ℝ) : ℂ) • pauliZAt i +
        ∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) • (pauliZAt i * pauliZAt j) := by
    have hexpand : ∀ i j : V,
        (A i j : ℂ) • (numOp i * numOp j) =
          ((A i j / 4 : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
            ((A i j / 4 : ℝ) : ℂ) • pauliZAt i -
            ((A i j / 4 : ℝ) : ℂ) • pauliZAt j +
            ((A i j / 4 : ℝ) : ℂ) • (pauliZAt i * pauliZAt j) := by
      intro i j
      rw [hterm i j, smul_smul]
      have hc : (A i j : ℂ) * ((1 : ℂ) / 4) = ((A i j / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, smul_add, smul_sub, smul_sub]
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) =
        (((1 / 4 : ℝ) * (∑ i : V, ∑ j : V, A i j) : ℝ) : ℂ) •
          (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
      simp_rw [← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hZ2 : (∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) • pauliZAt j) =
        ∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) • pauliZAt i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym i j]
    have hZcomb : (∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) • pauliZAt i) +
        (∑ i : V, ∑ j : V, ((A i j / 4 : ℝ) : ℂ) • pauliZAt i) =
        ∑ i : V, (((1 : ℝ) / 2 * (∑ j : V, A i j) : ℝ) : ℂ) • pauliZAt i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, ← add_smul]
      congr 1
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, hZ2, sub_sub, hZcomb]
  have hlin : ∑ i : V, (b i : ℂ) • numOp i =
      (((1 / 2 : ℝ) * (∑ i : V, b i) : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        ∑ i : V, ((b i / 2 : ℝ) : ℂ) • pauliZAt i := by
    have hexp : ∀ i : V, (b i : ℂ) • numOp i =
        ((b i / 2 : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
          ((b i / 2 : ℝ) : ℂ) • pauliZAt i := by
      intro i
      rw [numOp, smul_smul]
      have hc : (b i : ℂ) * ((1 : ℂ) / 2) = ((b i / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, smul_sub]
    simp_rw [hexp, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [quboHamiltonian, hquad, hlin, isingHamiltonian, isingConstOffset]
  have hconst_split : (((1 / 4 : ℝ) * (∑ i : V, ∑ j : V, A i j) -
        (1 / 2 : ℝ) * (∑ i : V, b i) : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) =
      (((1 / 4 : ℝ) * (∑ i : V, ∑ j : V, A i j) : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        (((1 / 2 : ℝ) * (∑ i : V, b i) : ℝ) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
    rw [Complex.ofReal_sub, sub_smul]
  have hZsplit : ∑ i : V, ((((1 : ℝ) / 2 * (∑ j : V, A i j) - b i / 2 : ℝ)) : ℂ) • pauliZAt i =
      (∑ i : V, (((1 : ℝ) / 2 * (∑ j : V, A i j) : ℝ) : ℂ) • pauliZAt i) -
        ∑ i : V, ((b i / 2 : ℝ) : ℂ) • pauliZAt i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_sub, sub_smul]
  rw [hconst_split, hZsplit]
  abel

/-- The Ising cost Hamiltonian corresponding to the corrected cardinality-penalized QUBO
`cost(x) = xᵀ Q x + λ (∑_i x_i - k)²`. -/
noncomputable def penalizedCostHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (k : ℕ) : Matrix (V → Bool) (V → Bool) ℂ :=
  isingHamiltonian (penalizedQuboMatrix G lam) (fun _ ↦ 2 * lam * (k : ℝ))

/-- Diagonal eigenvalues of `penalizedCostHamiltonian` match `penalizedQuboCost` up to an explicit
state-independent scalar constant. -/
theorem penalizedCostHamiltonian_eigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (k : ℕ) (z : V → Bool) :
    (penalizedCostHamiltonian G lam k) z z +
      ((isingConstOffset (penalizedQuboMatrix G lam) (fun _ ↦ 2 * lam * (k : ℝ)) +
        lam * (k : ℝ) ^ 2 : ℝ) : ℂ) =
      (penalizedQuboCost G lam k (bitVec z) : ℂ) := by
  have hEq := quboHamiltonian_eq_const_add_isingHamiltonian
    (penalizedQuboMatrix_isSymm G lam) (fun _ ↦ 2 * lam * (k : ℝ))
  have hzz := congrFun (congrFun hEq z) z
  rw [quboHamiltonian_apply] at hzz
  simp only [↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at hzz
  rw [penalizedCostHamiltonian, penalizedQuboCost_eq_quad_sub_linear]
  have hsum : (∑ i : V, (2 * lam * (k : ℝ)) * bitVec z i) =
      2 * lam * (k : ℝ) * (∑ i : V, bitVec z i) := by
    rw [← Finset.mul_sum]
  rw [hsum] at hzz
  push_cast at hzz ⊢
  linear_combination -hzz

/-- The QAOA mixing Hamiltonian `H_M = ∑_i X_i` (Eq. (4.4), `main.tex:494`). -/
def mixingHamiltonian : Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ i : V, pauliXAt i

theorem isingHamiltonian_isHermitian (A : Matrix V V ℝ) (b : V → ℝ) :
    (isingHamiltonian A b).IsHermitian := by
  rw [Matrix.IsHermitian, isingHamiltonian, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, (pauliZAt_isHermitian i).eq, (pauliZAt_isHermitian j).eq,
      (pauliZAt_comm j i).eq]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (pauliZAt_isHermitian i).eq]

theorem mixingHamiltonian_isHermitian : (mixingHamiltonian (V := V)).IsHermitian := by
  rw [Matrix.IsHermitian, mixingHamiltonian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (pauliXAt_isHermitian i).eq

/-! ### Pauli rotation gates and QAOA unitary factorizations (`main.tex:496–503`) -/

/-- Single-qubit X-rotation `R_{X_i}(θ) = exp(-i (θ / 2) X_i)` (`main.tex:220`). -/
noncomputable def rotX (i : V) (θ : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliXAt i)

/-- Single-qubit Z-rotation `R_{Z_i}(θ) = exp(-i (θ / 2) Z_i)` (`main.tex:219`). -/
noncomputable def rotZ (i : V) (θ : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZAt i)

/-- Two-qubit ZZ-rotation `R_{Z_i Z_j}(θ) = exp(-i (θ / 2) Z_i Z_j)` (`main.tex:498`). -/
noncomputable def rotZZ (i j : V) (θ : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • (pauliZAt i * pauliZAt j))

/-- For any Hermitian matrix `H` and real angle `t`, `exp(-i t H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix (V → Bool) (V → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  set A : Matrix (V → Bool) (V → Bool) ℂ := -(Complex.I * (t : ℂ)) • H
  have hA : Aᴴ = -A := by
    simp only [A, neg_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, hH.eq,
      Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute (-A) A (Commute.neg_left rfl), neg_add_cancel,
    NormedSpace.exp_zero]

theorem rotX_comm (i j : V) (θ φ : ℝ) : Commute (rotX i θ) (rotX j φ) := by
  have hc : Commute (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliXAt i)
      (-(Complex.I * ((φ / 2 : ℝ) : ℂ)) • pauliXAt j) :=
    ((pauliXAt_comm i j).smul_left _).smul_right _
  have h1 := Matrix.exp_add_of_commute _ _ hc
  have h2 := Matrix.exp_add_of_commute _ _ hc.symm
  rw [add_comm] at h2
  exact h1.symm.trans h2

theorem rotZ_comm (i j : V) (θ φ : ℝ) : Commute (rotZ i θ) (rotZ j φ) := by
  have hc : Commute (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZAt i)
      (-(Complex.I * ((φ / 2 : ℝ) : ℂ)) • pauliZAt j) :=
    ((pauliZAt_comm i j).smul_left _).smul_right _
  have h1 := Matrix.exp_add_of_commute _ _ hc
  have h2 := Matrix.exp_add_of_commute _ _ hc.symm
  rw [add_comm] at h2
  exact h1.symm.trans h2

theorem rotZZ_comm (i₁ j₁ i₂ j₂ : V) (θ φ : ℝ) :
    Commute (rotZZ i₁ j₁ θ) (rotZZ i₂ j₂ φ) := by
  have hbase : Commute (pauliZAt i₁ * pauliZAt j₁) (pauliZAt i₂ * pauliZAt j₂) :=
    ((pauliZAt_comm i₁ i₂).mul_right (pauliZAt_comm i₁ j₂)).mul_left
      ((pauliZAt_comm j₁ i₂).mul_right (pauliZAt_comm j₁ j₂))
  have hc : Commute (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • (pauliZAt i₁ * pauliZAt j₁))
      (-(Complex.I * ((φ / 2 : ℝ) : ℂ)) • (pauliZAt i₂ * pauliZAt j₂)) :=
    (hbase.smul_left _).smul_right _
  have h1 := Matrix.exp_add_of_commute _ _ hc
  have h2 := Matrix.exp_add_of_commute _ _ hc.symm
  rw [add_comm] at h2
  exact h1.symm.trans h2

/-- **Mixing unitary factorization (`main.tex:499`)**:
`exp(-i β H_M) = ∏_{i ∈ V} R_{X_i}(2 β)`. -/
theorem exp_mixingHamiltonian_eq_prod_rotX (β : ℝ) :
    NormedSpace.exp (-(Complex.I * (β : ℂ)) • mixingHamiltonian (V := V)) =
      Finset.univ.noncommProd (fun i : V ↦ rotX i (2 * β))
        (fun i _ j _ _ ↦ rotX_comm i j (2 * β) (2 * β)) := by
  rw [mixingHamiltonian, Finset.smul_sum]
  have hcomm : ((Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun Commute fun i : V ↦ -(Complex.I * (β : ℂ)) • pauliXAt i) := by
    intro i _ j _ _
    exact ((pauliXAt_comm i j).smul_left _).smul_right _
  rw [Matrix.exp_sum_of_commute Finset.univ _ hcomm]
  refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
  rw [rotX]
  congr 2
  have h2 : ((2 * β / 2 : ℝ) : ℂ) = (β : ℂ) := by norm_num
  rw [h2]

/-- **Cost unitary factorization (repaired `main.tex:498`)**:
`exp(-i γ H_C) = (∏_{i,j} R_{Z_i Z_j}(γ A_{ij} / 2)) · (∏_i R_{Z_i}(-γ (∑_j A_{ij} - b_i)))`. -/
theorem exp_isingHamiltonian_eq_prod_rotZZ_mul_rotZ (A : Matrix V V ℝ) (b : V → ℝ) (γ : ℝ) :
    NormedSpace.exp (-(Complex.I * (γ : ℂ)) • isingHamiltonian A b) =
      Finset.univ.noncommProd (fun p : V × V ↦ rotZZ p.1 p.2 (γ * A p.1 p.2 / 2))
        (fun p _ q _ _ ↦ rotZZ_comm p.1 p.2 q.1 q.2 _ _) *
      Finset.univ.noncommProd (fun i : V ↦ rotZ i (-(γ * (∑ j : V, A i j - b i))))
        (fun i _ j _ _ ↦ rotZ_comm i j _ _) := by
  let S₁ : Matrix (V → Bool) (V → Bool) ℂ :=
    ∑ p : V × V, -(Complex.I * (((γ * A p.1 p.2 / 2) / 2 : ℝ) : ℂ)) •
      (pauliZAt p.1 * pauliZAt p.2)
  let S₂ : Matrix (V → Bool) (V → Bool) ℂ :=
    ∑ i : V, -(Complex.I * (((-(γ * (∑ j : V, A i j - b i))) / 2 : ℝ) : ℂ)) • pauliZAt i
  have hdecomp : -(Complex.I * (γ : ℂ)) • isingHamiltonian A b = S₁ + S₂ := by
    rw [isingHamiltonian, smul_sub, sub_eq_add_neg, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    · dsimp only [S₁]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
      congr 1
      push_cast
      ring
    · dsimp only [S₂]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← neg_smul]
      congr 1
      push_cast
      ring
  have hcomm_S : Commute S₁ S₂ := by
    refine Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun i _ ↦ ?_
    have hbase : Commute (pauliZAt p.1 * pauliZAt p.2) (pauliZAt i) :=
      (pauliZAt_comm p.1 i).mul_left (pauliZAt_comm p.2 i)
    exact (hbase.smul_left _).smul_right _
  have hcomm₁ : ((Finset.univ : Finset (V × V)) : Set (V × V)).Pairwise
      (Function.onFun Commute fun p : V × V ↦
        -(Complex.I * (((γ * A p.1 p.2 / 2) / 2 : ℝ) : ℂ)) • (pauliZAt p.1 * pauliZAt p.2)) := by
    intro p _ q _ _
    have hbase : Commute (pauliZAt p.1 * pauliZAt p.2) (pauliZAt q.1 * pauliZAt q.2) :=
      ((pauliZAt_comm p.1 q.1).mul_right (pauliZAt_comm p.1 q.2)).mul_left
        ((pauliZAt_comm p.2 q.1).mul_right (pauliZAt_comm p.2 q.2))
    exact (hbase.smul_left _).smul_right _
  have hcomm₂ : ((Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun Commute fun i : V ↦
        -(Complex.I * (((-(γ * (∑ j : V, A i j - b i))) / 2 : ℝ) : ℂ)) • pauliZAt i) := by
    intro i _ j _ _
    exact ((pauliZAt_comm i j).smul_left _).smul_right _
  rw [hdecomp, Matrix.exp_add_of_commute S₁ S₂ hcomm_S,
    Matrix.exp_sum_of_commute Finset.univ _ hcomm₁,
    Matrix.exp_sum_of_commute Finset.univ _ hcomm₂]
  rfl

/-! ### Initial state `|+⟩^{⊗ n}`, `p`-layer QAOA circuit, and measurement expectation -/

/-- The uniform superposition state `|+⟩^{⊗ n}` (`main.tex:221, 525`). -/
noncomputable def plusState : (V → Bool) → ℂ :=
  fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card V

/-- Normalization of `|+⟩^{⊗ n}`: `∑_z |⟨z | +⟩^{⊗ n}|² = 1`. -/
theorem plusState_norm_sq : ∑ z : V → Bool, ‖plusState z‖ ^ 2 = 1 := by
  simp only [plusState, norm_pow, Complex.norm_real, Real.norm_eq_abs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  have hpos : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
  rw [abs_of_nonneg hpos, ← pow_mul, mul_comm (Fintype.card V) 2, pow_mul, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_pow]
  have hne : ((2 : ℝ) ^ Fintype.card V) ≠ 0 := by positivity
  push_cast
  exact mul_inv_cancel₀ hne

/-- The `p`-layer QAOA circuit unitary applying layer `l = 0, …, p - 1` sequentially to a
column state vector: first `e^{-i γ_l H_C}`, then `e^{-i β_l H_M}` (`main.tex:525–529`),
i.e., `∏_{l = p - 1}^0 (e^{-i β_l H_M} e^{-i γ_l H_C})` (correcting the reversed matrix
multiplication order written in `main.tex:502`). -/
noncomputable def qaoaCircuit (A : Matrix V V ℝ) (b : V → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  (List.ofFn fun l : Fin p ↦
    NormedSpace.exp (-(Complex.I * (β l : ℂ)) • mixingHamiltonian (V := V)) *
      NormedSpace.exp (-(Complex.I * (γ l : ℂ)) • isingHamiltonian A b)).reverse.prod

theorem qaoaCircuit_eq (A : Matrix V V ℝ) (b : V → ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    qaoaCircuit A b γ β =
      (List.ofFn fun l : Fin p ↦
        NormedSpace.exp (-(Complex.I * (β l : ℂ)) • mixingHamiltonian (V := V)) *
          NormedSpace.exp (-(Complex.I * (γ l : ℂ)) • isingHamiltonian A b)).reverse.prod := by
  rw [qaoaCircuit]

theorem qaoaCircuit_zero (A : Matrix V V ℝ) (b : V → ℝ) (γ β : Fin 0 → ℝ) :
    qaoaCircuit A b γ β = 1 := by
  simp [qaoaCircuit]

theorem qaoaCircuit_succ (A : Matrix V V ℝ) (b : V → ℝ) {p : ℕ} (γ β : Fin (p + 1) → ℝ) :
    qaoaCircuit A b γ β =
      (NormedSpace.exp (-(Complex.I * (β (Fin.last p) : ℂ)) • mixingHamiltonian (V := V)) *
        NormedSpace.exp (-(Complex.I * (γ (Fin.last p) : ℂ)) • isingHamiltonian A b)) *
        qaoaCircuit A b (fun l ↦ γ l.castSucc) (fun l ↦ β l.castSucc) := by
  rw [qaoaCircuit, List.ofFn_succ']
  simp [qaoaCircuit]

theorem qaoaCircuit_one (A : Matrix V V ℝ) (b : V → ℝ) (γ β : Fin 1 → ℝ) :
    qaoaCircuit A b γ β =
      NormedSpace.exp (-(Complex.I * (β 0 : ℂ)) • mixingHamiltonian (V := V)) *
        NormedSpace.exp (-(Complex.I * (γ 0 : ℂ)) • isingHamiltonian A b) := by
  rw [qaoaCircuit_succ, qaoaCircuit_zero, mul_one]
  rfl

/-- Every `p`-layer QAOA circuit is unitary. -/
theorem qaoaCircuit_mem_unitaryGroup (A : Matrix V V ℝ) (b : V → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) :
    qaoaCircuit A b γ β ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  unfold qaoaCircuit
  refine Submonoid.list_prod_mem _ fun U hU ↦ ?_
  rw [List.mem_reverse, List.mem_ofFn] at hU
  obtain ⟨l, rfl⟩ := hU
  exact (Matrix.unitaryGroup (V → Bool) ℂ).mul_mem
    (exp_neg_I_smul_mem_unitaryGroup mixingHamiltonian_isHermitian (β l))
    (exp_neg_I_smul_mem_unitaryGroup (isingHamiltonian_isHermitian A b) (γ l))

/-- A unitary matrix preserves the `ℓ²`-norm squared of any state vector. -/
theorem norm_sq_mulVec_of_mem_unitaryGroup {U : Matrix (V → Bool) (V → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (V → Bool) ℂ) (ψ : (V → Bool) → ℂ) :
    ∑ z : V → Bool, ‖(U *ᵥ ψ) z‖ ^ 2 = ∑ z : V → Bool, ‖ψ z‖ ^ 2 := by
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  have hC : (∑ z : V → Bool, (‖(U *ᵥ ψ) z‖ ^ 2 : ℂ)) =
      ∑ z : V → Bool, (‖ψ z‖ ^ 2 : ℂ) := by
    have hnorm : ∀ w : (V → Bool) → ℂ,
        (∑ z : V → Bool, ((‖w z‖ ^ 2 : ℝ) : ℂ)) = star w ⬝ᵥ w := fun w ↦ by
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcast : ∀ w : (V → Bool) → ℂ,
        (∑ z : V → Bool, (‖w z‖ ^ 2 : ℂ)) = ∑ z : V → Bool, ((‖w z‖ ^ 2 : ℝ) : ℂ) := fun w ↦
      Finset.sum_congr rfl fun z _ ↦ by push_cast; rfl
    rw [hcast, hcast, hnorm, hnorm]
    have hstar : star (U *ᵥ ψ) = (star ψ) ᵥ* Uᴴ := by
      ext z
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU', Matrix.vecMul_one]
  exact_mod_cast hC

/-- The output state of the `p`-layer QAOA circuit on `|+⟩^{⊗ n}` defines a normalized quantum
state (`∑_z |ψ(z)|² = 1`). -/
theorem qaoaState_norm_sq (A : Matrix V V ℝ) (b : V → ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    ∑ z : V → Bool, ‖(qaoaCircuit A b γ β *ᵥ plusState) z‖ ^ 2 = 1 := by
  rw [norm_sq_mulVec_of_mem_unitaryGroup (qaoaCircuit_mem_unitaryGroup A b γ β),
    plusState_norm_sq]

/-- Measurement expectation identity: the quantum expectation `⟨ψ | H_qubo | ψ⟩` equals the
Born-rule weighted average `∑_z |ψ(z)|² · (x(z)ᵀ A x(z) - ∑_i b_i x_i(z))`. -/
theorem expectation_quboHamiltonian (A : Matrix V V ℝ) (b : V → ℝ) (ψ : (V → Bool) → ℂ) :
    star ψ ⬝ᵥ (quboHamiltonian A b *ᵥ ψ) =
      ∑ z : V → Bool, (‖ψ z‖ ^ 2 : ℂ) *
        ((bitVec z ⬝ᵥ (A *ᵥ bitVec z) - ∑ i : V, b i * bitVec z i : ℝ) : ℂ) := by
  rw [quboHamiltonian_eq_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsq : starRingEnd ℂ (ψ z) * ψ z = (‖ψ z‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [← mul_assoc, mul_comm (starRingEnd ℂ (ψ z)), mul_assoc, hsq, mul_comm]

/-! ### Source-note counterexample for `main.tex:498` -/

/-- Counterexample to the literal cost-unitary formula in `main.tex:498`: on a 1-vertex graph
`G = ⊥` with `λ = 0`, `k = 0`, and `γ = 0`, the exact unitary `exp(-i γ H_C)` is the identity `I`,
whereas the formula `∏_{i,j} R_{Z_i Z_j}(γ/4 · A_{ij}) · ∏_i R_{Z_i}(∑_j A_{ij} - λ k)` omits
the angle factor `γ` in `R_{Z_i}` and evaluates to `R_{Z_0}(-1) ≠ I`. -/
theorem cost_unitary_formula_counterexample :
    let G : SimpleGraph Unit := ⊥
    let A := quboMatrix G + (0 : ℝ) • (1 : Matrix Unit Unit ℝ)
    let lhs : Matrix (Unit → Bool) (Unit → Bool) ℂ :=
      NormedSpace.exp (-(Complex.I * ((0 : ℝ) : ℂ)) • isingHamiltonian A (fun _ ↦ 0))
    let paperRhs : Matrix (Unit → Bool) (Unit → Bool) ℂ :=
      rotZZ () () (0 / 4 * A () ()) * rotZ () ((∑ j : Unit, A () j) - 0 * 0)
    lhs ≠ paperRhs := by
  intro G A lhs paperRhs hEq
  have hlhs : lhs = 1 := by
    simp [lhs]
  have hA : A () () = -1 := by
    simp [A, quboMatrix_diag]
  have hrotZZ : rotZZ () () 0 = 1 := by
    simp [rotZZ]
  have hrhs : paperRhs = rotZ () (-1) := by
    simp only [paperRhs, zero_div, zero_mul, Fintype.sum_unique, sub_zero, hA, hrotZZ, one_mul]
  rw [hlhs, hrhs] at hEq
  have hdiag : rotZ () (-1) = Matrix.diagonal fun z : Unit → Bool ↦
      Complex.exp (-(Complex.I * ((-1 / 2 : ℝ) : ℂ)) * (if z () then (-1 : ℂ) else 1)) := by
    rw [rotZ, pauliZAt_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext z
    rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
  rw [hdiag] at hEq
  have h0 := congrFun (congrFun hEq (fun _ ↦ false)) (fun _ ↦ false)
  simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Bool.false_eq_true, ↓reduceIte,
    mul_one] at h0
  have hre := congrArg Complex.re h0
  have hexp : (-(Complex.I * ((-1 / 2 : ℝ) : ℂ))) = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I] at hre
  simp only [Complex.one_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero] at hre
  have hlt : Real.cos (1 / 2) < 1 := by
    have hne : Real.cos (1 / 2) ≠ 1 := by
      intro hcos
      have hsq := Real.sin_sq_add_cos_sq (1 / 2)
      rw [hcos] at hsq
      have hsin : Real.sin (1 / 2) = 0 := by nlinarith
      have hpos : 0 < Real.sin (1 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      linarith
    exact lt_of_le_of_ne (Real.cos_le_one _) hne
  linarith

private theorem pauliXAt_mulVec_const (i : V) (c : ℂ) :
    pauliXAt i *ᵥ (fun _ : V → Bool ↦ c) = fun _ ↦ c := by
  ext y
  simp only [Matrix.mulVec, dotProduct, pauliXAt, pauliXPow_apply]
  rw [Finset.sum_eq_single (y + Pi.single i true)]
  · simp
  · intro z _ hz
    simp [hz]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private theorem mixingHamiltonian_mulVec_plusState :
    mixingHamiltonian (V := V) *ᵥ plusState = (Fintype.card V : ℂ) • plusState := by
  rw [mixingHamiltonian, Matrix.sum_mulVec]
  have hterm : ∀ i : V, pauliXAt i *ᵥ (plusState (V := V)) = plusState := fun i ↦
    pauliXAt_mulVec_const i _
  ext z
  simp [hterm, Finset.sum_const, Finset.card_univ]

private theorem exp_mulVec_of_mulVec_eq {B : Matrix (V → Bool) (V → Bool) ℂ}
    {v : (V → Bool) → ℂ} {μ : ℂ} (hBv : B *ᵥ v = μ • v) :
    NormedSpace.exp B *ᵥ v = Complex.exp μ • v := by
  have hpow : ∀ n : ℕ, (B ^ n) *ᵥ v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, mul_comm,
        ← pow_succ']
  let C : ℝ := 1 + ∑ i : V → Bool, ∑ j : V → Bool, ‖B i j‖
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ (n : ℕ) (y z : V → Bool), ‖(B ^ n) y z‖ ≤ C ^ n := by
    intro n
    induction n with
    | zero =>
      intro y z
      simp only [pow_zero, Matrix.one_apply, pow_zero]
      split_ifs <;> norm_num
    | succ n ih =>
      intro y z
      rw [pow_succ, Matrix.mul_apply]
      calc ‖∑ k : V → Bool, (B ^ n) y k * B k z‖
          ≤ ∑ k : V → Bool, ‖(B ^ n) y k * B k z‖ := norm_sum_le _ _
        _ = ∑ k : V → Bool, ‖(B ^ n) y k‖ * ‖B k z‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
        _ ≤ ∑ k : V → Bool, C ^ n * ‖B k z‖ := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ih y k) (norm_nonneg _)
        _ = C ^ n * ∑ k : V → Bool, ‖B k z‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ C ^ n * C := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC n)
            have h1 : ∑ k : V → Bool, ‖B k z‖ ≤ ∑ k : V → Bool, ∑ j : V → Bool, ‖B k j‖ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (B k j)) (Finset.mem_univ z)
            linarith
        _ = C ^ (n + 1) := (pow_succ C n).symm
  have hsummable : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • B ^ n) := by
    refine Pi.summable.2 fun y ↦ Pi.summable.2 fun z ↦ ?_
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial C) fun n ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbound n y z) (Nat.cast_nonneg _)
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • B ^ n) (NormedSpace.exp B) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact hsummable.hasSum
  let L : Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] ((V → Bool) → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  have hL : HasSum (fun n : ℕ ↦ L ((n.factorial : ℂ)⁻¹ • B ^ n)) (L (NormedSpace.exp B)) :=
    hsum.map L.toAddMonoidHom hcont
  have hL' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * μ ^ n) • v) (NormedSpace.exp B *ᵥ v) := by
    refine hL.congr_fun fun n ↦ ?_
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mulVec, hpow n, smul_smul]
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * μ ^ n) • v) (Complex.exp μ • v) := by
    have hs : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * μ ^ n) (Complex.exp μ) := by
      rw [congrFun Complex.exp_eq_exp_ℂ μ, NormedSpace.exp_eq_tsum ℂ]
      have hts : Summable fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * μ ^ n := by
        refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖μ‖) fun n ↦ ?_
        simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
        rw [inv_mul_eq_div]
      simpa [smul_eq_mul] using hts.hasSum
    exact hs.smul_const v
  exact hL'.unique hexp

/-- Why `main.tex:502` cannot be taken literally as left-to-right matrix multiplication: applying
`e^{-i γ H_C} e^{-i β H_M}` (mixer first, cost second) to `|+⟩^{⊗ n}` leaves the state with
uniform computational-basis probabilities `2^{-n}` for all `A, b, γ, β`. -/
theorem qaoaCircuit_reversed_trivial_one (A : Matrix V V ℝ) (b : V → ℝ) (γ β : ℝ)
    (z : V → Bool) :
    ‖((NormedSpace.exp (-(Complex.I * (γ : ℂ)) • isingHamiltonian A b) *
        NormedSpace.exp (-(Complex.I * (β : ℂ)) • mixingHamiltonian (V := V))) *ᵥ
      plusState) z‖ ^ 2 = (1 / 2 : ℝ) ^ Fintype.card V := by
  rw [← Matrix.mulVec_mulVec]
  have hM : (-(Complex.I * (β : ℂ)) • mixingHamiltonian (V := V)) *ᵥ plusState =
      (-(Complex.I * (β : ℂ) * (Fintype.card V : ℂ))) • plusState := by
    rw [Matrix.smul_mulVec, mixingHamiltonian_mulVec_plusState, smul_smul]
    congr 1; ring
  rw [exp_mulVec_of_mulVec_eq hM]
  set diagFn : (V → Bool) → ℝ := fun w ↦
    ∑ i : V, ∑ j : V, (A i j / 4) *
        ((if w i then (-1 : ℝ) else 1) * (if w j then (-1 : ℝ) else 1)) -
      ∑ i : V, ((1 : ℝ) / 2 * (∑ j : V, A i j) - b i / 2) *
        (if w i then (-1 : ℝ) else 1)
  have hising : isingHamiltonian A b = Matrix.diagonal (fun w ↦ (diagFn w : ℂ)) := by
    rw [isingHamiltonian_eq_diagonal]
    congr 1
    funext w
    simp only [diagFn]
    push_cast
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases w i <;> cases w j <;> simp
    · cases w i <;> simp
  rw [hising, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.coe_exp]
  rw [← congrFun Complex.exp_eq_exp_ℂ _]
  have hnorm_diag : ‖Complex.exp (-(Complex.I * (γ : ℂ)) * (diagFn z : ℂ))‖ = 1 := by
    have hmul : -(Complex.I * (γ : ℂ)) * (diagFn z : ℂ) =
        ((-(γ * diagFn z) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hnorm_M : ‖Complex.exp (-(Complex.I * (β : ℂ) * (Fintype.card V : ℂ)))‖ = 1 := by
    have hmul : -(Complex.I * (β : ℂ) * (Fintype.card V : ℂ)) =
        ((-(β * (Fintype.card V : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hnorm_diag, hnorm_M, one_mul, one_mul]
  simp only [plusState, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
  rw [abs_of_nonneg hpos, ← pow_mul, mul_comm (Fintype.card V) 2, pow_mul, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Non-collapse witness for the Algorithm 1 QAOA circuit `qaoaCircuit`: on a 1-vertex empty
graph (`Unit`) at `p = 1` with `γ = ![π / 2]` and `β = ![π / 4]`, `qaoaCircuit` concentrates the
output probability completely on `|0⟩` (`1` vs `0`), unlike the uniform `1/2` distribution. -/
theorem qaoaCircuit_one_nontrivial :
    let G : SimpleGraph Unit := ⊥
    let A := quboMatrix G
    let b : Unit → ℝ := fun _ ↦ 0
    let γ : Fin 1 → ℝ := fun _ ↦ Real.pi / 2
    let β : Fin 1 → ℝ := fun _ ↦ Real.pi / 4
    ‖(qaoaCircuit A b γ β *ᵥ plusState) (fun _ ↦ false)‖ ^ 2 = 1 ∧
      ‖(qaoaCircuit A b γ β *ᵥ plusState) (fun _ ↦ true)‖ ^ 2 = 0 := by
  intro G A b γ β
  rw [qaoaCircuit_one, ← Matrix.mulVec_mulVec]
  have hA : A () () = -1 := quboMatrix_diag G ()
  have hising : isingHamiltonian A b =
      Matrix.diagonal fun z : Unit → Bool ↦
        if z () then ((-3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ) := by
    rw [isingHamiltonian_eq_diagonal]
    congr 1
    funext z
    simp only [Fintype.sum_unique, b, hA]
    cases z () <;> norm_num
  have hcost :
      (NormedSpace.exp (-(Complex.I * (γ 0 : ℂ)) • isingHamiltonian A b) *ᵥ plusState) =
        fun z : Unit → Bool ↦
          if z () then
            Complex.exp (((3 * Real.pi / 8 : ℝ) : ℂ) * Complex.I) *
              ((1 / Real.sqrt 2 : ℝ) : ℂ)
          else
            Complex.exp (((-Real.pi / 8 : ℝ) : ℂ) * Complex.I) *
              ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [hising, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    ext z
    rw [Matrix.mulVec_diagonal]
    simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ, plusState,
      Fintype.card_unit, pow_one, γ]
    cases z () <;> simp <;> congr 1 <;> ring
  set ePlus : (Unit → Bool) → ℂ := fun _ ↦ 1
  set eMinus : (Unit → Bool) → ℂ := fun z ↦ if z () then -1 else 1
  have hm_plus :
      (-(Complex.I * (β 0 : ℂ)) • mixingHamiltonian (V := Unit)) *ᵥ ePlus =
        (-(Complex.I * (β 0 : ℂ))) • ePlus := by
    rw [Matrix.smul_mulVec, mixingHamiltonian, Fintype.sum_unique, pauliXAt_mulVec_const]
  have hm_minus :
      (-(Complex.I * (β 0 : ℂ)) • mixingHamiltonian (V := Unit)) *ᵥ eMinus =
        (Complex.I * (β 0 : ℂ)) • eMinus := by
    rw [Matrix.smul_mulVec, mixingHamiltonian, Fintype.sum_unique]
    ext z
    simp only [Matrix.mulVec, dotProduct, pauliXAt, pauliXPow_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (z + (Pi.single () true : Unit → Bool))]
    · have hadd : (z + (Pi.single () true : Unit → Bool)) () = !(z ()) := by
        simp only [Pi.add_apply, Pi.single_eq_same]
        cases z () <;> rfl
      cases hz : z () <;> simp [eMinus, hadd, hz]
    · intro w _ hw
      simp [hw]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hcost_decomp :
      (NormedSpace.exp (-(Complex.I * (γ 0 : ℂ)) • isingHamiltonian A b) *ᵥ plusState) =
        let c0 := Complex.exp (((-Real.pi / 8 : ℝ) : ℂ) * Complex.I) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
        let c1 := Complex.exp (((3 * Real.pi / 8 : ℝ) : ℂ) * Complex.I) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
        ((c0 + c1) / 2) • ePlus + ((c0 - c1) / 2) • eMinus := by
    ext z
    rw [hcost]
    cases hz : z () <;> simp [ePlus, eMinus, hz] <;> ring
  rw [hcost_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    exp_mulVec_of_mulVec_eq hm_plus, exp_mulVec_of_mulVec_eq hm_minus]
  set phi : ℂ := Complex.exp (((-Real.pi / 8 : ℝ) : ℂ) * Complex.I)
  have hci : Complex.exp (((3 * Real.pi / 8 : ℝ) : ℂ) * Complex.I) = Complex.I * phi := by
    have hexp_add : (((3 * Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (((-Real.pi / 8 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp_add, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [phi]
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    congr 1
    rw [div_eq_div_iff (by norm_num) (Real.sqrt_ne_zero'.2 (by norm_num)),
      Real.mul_self_sqrt (by norm_num), one_mul]
  have hhalf_neg : ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, hhalf]
  have hbm : Complex.exp (-(Complex.I * (β 0 : ℂ))) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    have h1 : -(Complex.I * (β 0 : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      simp only [β]; push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg, Real.sin_pi_div_four, hhalf, hhalf_neg]
    ring
  have hbp : Complex.exp (Complex.I * (β 0 : ℂ)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    have h1 : Complex.I * (β 0 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      simp only [β]; push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, hhalf]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hci, hbm, hbp]
  have hnorm_phi : ‖phi‖ = 1 := Complex.norm_exp_ofReal_mul_I (-Real.pi / 8)
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    push_cast
    rw [one_div, ← mul_inv, hs, one_div]
  constructor
  · have hfalse : ePlus (fun _ ↦ false) = 1 ∧ eMinus (fun _ ↦ false) = 1 := ⟨rfl, rfl⟩
    rw [hfalse.1, hfalse.2]
    have hval :
        ((phi * ((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * phi * ((1 / Real.sqrt 2 : ℝ) : ℂ)) / 2 *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I) * 1) +
        (phi * ((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * phi * ((1 / Real.sqrt 2 : ℝ) : ℂ)) / 2 *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * 1)) = phi := by
      calc _
          = phi * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (((1 + Complex.I) * (1 - Complex.I) + (1 - Complex.I) * (1 + Complex.I)) / 2) := by
              ring
        _ = phi * (1 / 2 : ℂ) * 2 := by
              rw [hsq2]
              congr 1
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              linear_combination -hI2
        _ = phi := by ring
    rw [hval, hnorm_phi, one_pow]
  · have htrue : ePlus (fun _ ↦ true) = 1 ∧ eMinus (fun _ ↦ true) = -1 := ⟨rfl, rfl⟩
    rw [htrue.1, htrue.2]
    have hval :
        ((phi * ((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * phi * ((1 / Real.sqrt 2 : ℝ) : ℂ)) / 2 *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I) * 1) +
        (phi * ((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * phi * ((1 / Real.sqrt 2 : ℝ) : ℂ)) / 2 *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) * -1)) = 0 := by
      ring
    rw [hval, norm_zero, sq, mul_zero]

end PauliOperators

attribute [nolint defsWithUnderscore]
  bitReal bitVec pauliZAt pauliXAt numOp quboHamiltonian isingHamiltonian isingConstOffset
  penalizedCostHamiltonian mixingHamiltonian rotX rotZ rotZZ plusState qaoaCircuit

end Papers.arxiv_2411_19906
