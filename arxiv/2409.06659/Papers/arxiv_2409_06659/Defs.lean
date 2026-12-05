module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit States, Hermitian Pauli Algebra, and the Clifford Group

Foundational definitions and algebraic APIs for `arXiv:2409.06659` ("Amortized Stabilizer Rényi
Entropy of Quantum Dynamics"), built directly on `Cslib.Quantum` (`Qubits`, `Gate`, `unitaryEquiv`,
`pauliString`, `pureState`, `maxEntangled`, `Gate.hadamard`, `Gate.cnot`, `Gate.phaseT`).

## Main definitions

* `Papers.arxiv_2409_06659.PureState`: normalized pure states in `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2409_06659.tensorMat`, `Papers.arxiv_2409_06659.tensorGate`,
  `Papers.arxiv_2409_06659.tensorState`: tensor products of multi-qubit matrices, gates, and
  pure states via `Fin.appendEquiv`.
* `Papers.arxiv_2409_06659.hermPauli`: the `4 ^ n` Hermitian multi-qubit Pauli strings
  `i^{|a ∧ b|} X^a Z^b` modulo global phases.
* `Papers.arxiv_2409_06659.pauliExpect`: the real Pauli expectation `⟨ψ| P_{a,b} |ψ⟩`.
* `Papers.arxiv_2409_06659.CliffordGroup`: the `n`-qubit Clifford subgroup of `Gate n`.
* `Papers.arxiv_2409_06659.IsStabilizerState`: pure stabilizer states `e^{iθ} C |0^n⟩`.
* `Papers.arxiv_2409_06659.choiState`: the Choi state `(U ⊗ I_{2^n}) |Φ⁺⟩` of a gate `U`.
* Concrete gates: `phaseS`, `phaseGate`, `sqrtTGate`, `cczGate`, `ccRzGate`.

## Main results

* Hermitian, involutive, unitary, trace, orthogonality, commutation, transpose, and tensor-product
  laws for `hermPauli`, plus Pauli matrix expansion and Parseval's identity.
* Closure of `CliffordGroup` under tensor products, qubit permutations, `hadamard`, `phaseS`,
  `cnot`, `place`, and Pauli gates.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker BigOperators ComplexConjugate ComplexOrder

private theorem bool_zero_eq : (0 : Bool) = false := rfl
private theorem bool_add_eq (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq (a b : Bool) : a * b = (a && b) := rfl

/-! ### Normalized pure states and tensor products -/

/-- A normalized pure quantum state on `n` qubits, represented as a unit vector in
`Cslib.Quantum.Qubits n = EuclideanSpace ℂ (Fin n → Bool)`. -/
@[ext]
structure PureState (n : ℕ) where
  /-- The underlying state vector in `ℂ^{{0,1}^n}`. -/
  vec : Qubits n
  /-- Normalization condition `‖vec‖ = 1`. -/
  norm_eq_one : ‖vec‖ = 1

/-- Computational basis pure state `|x⟩` on `n` qubits. -/
noncomputable def ketState {n : ℕ} (x : Fin n → Bool) : PureState n :=
  ⟨ket x, norm_ket x⟩

@[simp] theorem ketState_vec {n : ℕ} (x : Fin n → Bool) : (ketState x).vec = ket x := by rfl

/-- The all-zero computational basis state `|0^n⟩`. -/
noncomputable def zeroState (n : ℕ) : PureState n :=
  ketState (fun _ => false)

@[simp] theorem zeroState_vec (n : ℕ) : (zeroState n).vec = ket (fun _ => false) := by rfl

/-- Action of an `n`-qubit unitary gate on a pure state. -/
noncomputable def actGate {n : ℕ} (U : Gate n) (ψ : PureState n) : PureState n :=
  ⟨unitaryEquiv U ψ.vec, by rw [(unitaryEquiv U).norm_map, ψ.norm_eq_one]⟩

@[simp] theorem actGate_vec {n : ℕ} (U : Gate n) (ψ : PureState n) :
    (actGate U ψ).vec = unitaryEquiv U ψ.vec := by rfl

@[simp] theorem actGate_one {n : ℕ} (ψ : PureState n) : actGate 1 ψ = ψ := by
  ext y; simp [actGate]

theorem actGate_mul {n : ℕ} (U V : Gate n) (ψ : PureState n) :
    actGate (U * V) ψ = actGate U (actGate V ψ) := by
  ext y; simp [actGate, unitaryEquiv_mul]

/-- Global-phase multiplication of a pure state by a unit complex scalar. -/
noncomputable def smulPhase {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (ψ : PureState n) : PureState n :=
  ⟨c • ψ.vec, by rw [norm_smul, hc, one_mul, ψ.norm_eq_one]⟩

@[simp] theorem smulPhase_vec {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (ψ : PureState n) :
    (smulPhase c hc ψ).vec = c • ψ.vec := by rfl

/-- Tensor product of two multi-qubit matrices along `Fin.appendEquiv n m`. -/
noncomputable def tensorMat {n m : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
  (A ⊗ₖ B).submatrix (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm

@[simp] theorem tensorMat_apply {n m : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (y x : Fin (n + m) → Bool) :
    tensorMat A B y x = A (fstBits y) (fstBits x) * B (sndBits y) (sndBits x) := by
  rfl

theorem tensorMat_mul {n m : ℕ}
    (A₁ A₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B₁ B₂ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    tensorMat A₁ B₁ * tensorMat A₂ B₂ = tensorMat (A₁ * A₂) (B₁ * B₂) := by
  simp only [tensorMat, submatrix_mul_equiv, ← mul_kronecker_mul]

theorem tensorMat_one {n m : ℕ} :
    tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
  simp only [tensorMat, one_kronecker_one, submatrix_one_equiv]

theorem tensorMat_conjTranspose {n m : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (tensorMat A B)ᴴ = tensorMat Aᴴ Bᴴ := by
  ext y x
  simp only [conjTranspose_apply, tensorMat_apply, star_mul']

theorem tensorMat_smul_left {n m : ℕ} (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    tensorMat (c • A) B = c • tensorMat A B := by
  ext y x; simp [mul_assoc]

theorem tensorMat_smul_right {n m : ℕ} (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    tensorMat A (c • B) = c • tensorMat A B := by
  ext y x; simp [mul_left_comm]

theorem tensorMat_trace {n m : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (tensorMat A B).trace = A.trace * B.trace := by
  rw [Matrix.trace, Matrix.trace, Matrix.trace, sum_mul_sum]
  exact (Fintype.sum_equiv (Fin.appendEquiv n m).symm
    (fun x : Fin (n + m) → Bool => (tensorMat A B).diag x)
    (fun p : (Fin n → Bool) × (Fin m → Bool) => A.diag p.1 * B.diag p.2)
    fun _ => rfl).trans (Fintype.sum_prod_type _)

/-- Tensor product of two multi-qubit unitary gates `U ⊗ V`. -/
noncomputable def tensorGate {n m : ℕ} (U : Gate n) (V : Gate m) : Gate (n + m) :=
  ⟨tensorMat U.1 V.1,
    submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary U.2 V.2)⟩

@[simp] theorem tensorGate_coe {n m : ℕ} (U : Gate n) (V : Gate m) :
    (tensorGate U V : Matrix _ _ ℂ) = tensorMat U.1 V.1 := by
  rfl

theorem tensorGate_mul {n m : ℕ} (U₁ U₂ : Gate n) (V₁ V₂ : Gate m) :
    tensorGate U₁ V₁ * tensorGate U₂ V₂ = tensorGate (U₁ * U₂) (V₁ * V₂) :=
  Subtype.ext (tensorMat_mul _ _ _ _)

theorem tensorGate_one {n m : ℕ} : tensorGate (1 : Gate n) (1 : Gate m) = 1 :=
  Subtype.ext tensorMat_one

/-- Tensor product of two state vectors `|ψ⟩ ⊗ |φ⟩`. -/
noncomputable def tensorVec {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) : Qubits (n + m) :=
  WithLp.toLp 2 fun x => ψ.ofLp (fstBits x) * φ.ofLp (sndBits x)

@[simp] theorem tensorVec_apply {n m : ℕ} (ψ : Qubits n) (φ : Qubits m)
    (x : Fin (n + m) → Bool) :
    (tensorVec ψ φ).ofLp x = ψ.ofLp (fstBits x) * φ.ofLp (sndBits x) := by
  rfl

theorem norm_tensorVec {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) :
    ‖tensorVec ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorVec ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_mul_sum]
    exact (Fintype.sum_equiv (Fin.appendEquiv n m).symm
      (fun x : Fin (n + m) → Bool => ‖(tensorVec ψ φ).ofLp x‖ ^ 2)
      (fun p : (Fin n → Bool) × (Fin m → Bool) => ‖ψ.ofLp p.1‖ ^ 2 * ‖φ.ofLp p.2‖ ^ 2)
      fun x => by
        change ‖ψ.ofLp (fstBits x) * φ.ofLp (sndBits x)‖ ^ 2 =
          ‖ψ.ofLp (fstBits x)‖ ^ 2 * ‖φ.ofLp (sndBits x)‖ ^ 2
        rw [norm_mul, mul_pow]).trans (Fintype.sum_prod_type _)
  have h1 : 0 ≤ ‖tensorVec ψ φ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ * ‖φ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Tensor product of two normalized pure states `|ψ⟩ ⊗ |φ⟩`. -/
noncomputable def tensorState {n m : ℕ} (ψ : PureState n) (φ : PureState m) : PureState (n + m) :=
  ⟨tensorVec ψ.vec φ.vec, by rw [norm_tensorVec, ψ.norm_eq_one, φ.norm_eq_one, mul_one]⟩

@[simp] theorem tensorState_vec {n m : ℕ} (ψ : PureState n) (φ : PureState m) :
    (tensorState ψ φ).vec = tensorVec ψ.vec φ.vec := by rfl

theorem tensorMat_mulVec_tensorVec {n m : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (ψ : Qubits n) (φ : Qubits m) :
    tensorMat A B *ᵥ (tensorVec ψ φ).ofLp =
      (tensorVec (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) (WithLp.toLp 2 (B *ᵥ φ.ofLp))).ofLp := by
  ext y
  simp only [mulVec, dotProduct, tensorMat_apply, tensorVec_apply]
  rw [sum_mul_sum]
  refine (Fintype.sum_equiv (Fin.appendEquiv n m).symm
    (fun x : Fin (n + m) → Bool =>
      A (fstBits y) (fstBits x) * B (sndBits y) (sndBits x) *
        (ψ.ofLp (fstBits x) * φ.ofLp (sndBits x)))
    (fun p : (Fin n → Bool) × (Fin m → Bool) =>
      A (fstBits y) p.1 * ψ.ofLp p.1 * (B (sndBits y) p.2 * φ.ofLp p.2))
    fun x => ?_).trans (Fintype.sum_prod_type _)
  change A (fstBits y) (fstBits x) * B (sndBits y) (sndBits x) *
      (ψ.ofLp (fstBits x) * φ.ofLp (sndBits x)) =
    A (fstBits y) (fstBits x) * ψ.ofLp (fstBits x) *
      (B (sndBits y) (sndBits x) * φ.ofLp (sndBits x))
  ring

theorem actGate_tensor {n m : ℕ} (U : Gate n) (V : Gate m)
    (ψ : PureState n) (φ : PureState m) :
    actGate (tensorGate U V) (tensorState ψ φ) = tensorState (actGate U ψ) (actGate V φ) := by
  ext y
  have h := congrFun (tensorMat_mulVec_tensorVec U.1 V.1 ψ.vec φ.vec) y
  simpa [actGate, tensorState, tensorGate_coe, unitaryEquiv_apply] using h

theorem pureState_tensorVec {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) :
    pureState (tensorVec ψ φ) = tensorMat (pureState ψ) (pureState φ) := by
  ext y x
  simp only [pureState_apply, tensorVec_apply, tensorMat_apply, star_mul']
  ring

/-- Reindexing a matrix along an equality of qubit counts. -/
def castMat {n m : ℕ} (h : n = m)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  A.submatrix (fun x => x ∘ Fin.cast h) (fun x => x ∘ Fin.cast h)

@[simp] theorem castMat_apply {n m : ℕ} (h : n = m)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y x : Fin m → Bool) :
    castMat h A y x = A (y ∘ Fin.cast h) (x ∘ Fin.cast h) := by rfl

/-- Reindexing a unitary gate along an equality of qubit counts. -/
noncomputable def castGate {n m : ℕ} (h : n = m) (U : Gate n) : Gate m :=
  ⟨castMat h U.1, by
    subst h
    have hsub : castMat rfl U.1 = U.1 := by ext y x; rfl
    rw [hsub]
    exact U.2⟩

@[simp] theorem castGate_coe {n m : ℕ} (h : n = m) (U : Gate n) :
    (castGate h U : Matrix _ _ ℂ) = castMat h U.1 := by rfl

/-- Reindexing a pure state along an equality of qubit counts. -/
noncomputable def castState {n m : ℕ} (h : n = m) (ψ : PureState n) : PureState m :=
  ⟨WithLp.toLp 2 fun x => ψ.vec.ofLp (x ∘ Fin.cast h), by
    subst h
    simpa using ψ.norm_eq_one⟩

@[simp] theorem castState_apply {n m : ℕ} (h : n = m) (ψ : PureState n) (x : Fin m → Bool) :
    (castState h ψ).vec.ofLp x = ψ.vec.ofLp (x ∘ Fin.cast h) := by rfl

/-- The unitary permutation gate `|x⟩ ↦ |x ∘ σ⁻¹⟩` permuting the `n` qubit wires by `σ`. -/
noncomputable def wirePermGate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Gate n :=
  Gate.ofPerm (Equiv.arrowCongr σ (Equiv.refl Bool))

theorem wirePermGate_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n → Bool) :
    (wirePermGate σ).1 u v = if u = v ∘ σ.symm then 1 else 0 := by
  rw [wirePermGate, Gate.ofPerm_apply]; rfl

/-- The qubit-register swap gate exchanging an `n`-qubit block and an `m`-qubit block. -/
noncomputable def blockSwapGate (n m : ℕ) : Gate (n + m) :=
  wirePermGate
    ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin m))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm m n))))

/-! ### Hermitian Pauli strings and their algebraic properties -/

/-- Number of qubit positions where both `a` and `b` are `true` (the `Y`-weight of `X^a Z^b`). -/
def bitOverlapCount {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => a i && b i).card

theorem bitOverlapCount_eq_card {n : ℕ} (a b : Fin n → Bool) :
    bitOverlapCount a b = (Finset.univ.filter fun i => a i && b i).card := by rfl

@[simp] theorem bitOverlapCount_zero_left {n : ℕ} (b : Fin n → Bool) :
    bitOverlapCount (0 : Fin n → Bool) b = 0 := by
  simp [bitOverlapCount]

theorem pi_single_dotProduct {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    Pi.single j true ⬝ᵥ x = x j := by
  rw [dotProduct, Finset.sum_eq_single j (fun k _ hk => by
    rw [Pi.single_eq_of_ne hk, bool_mul_eq, bool_zero_eq, Bool.false_and]) (by simp)]
  rw [Pi.single_eq_same, bool_mul_eq, Bool.true_and]

theorem neg_one_pow_bitOverlapCount {n : ℕ} (a b : Fin n → Bool) :
    ((-1 : ℂ) ^ bitOverlapCount a b) = (signVal (a ⬝ᵥ b) : ℂ) := by
  have h1 : ∀ (s : Finset (Fin n)),
      ((-1 : ℂ) ^ (s.filter fun i => a i && b i).card) =
        (signVal (∑ i ∈ s, a i * b i) : ℂ) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.filter_empty, Finset.card_empty, pow_zero, Finset.sum_empty,
        bool_zero_eq, signVal_false, Complex.ofReal_one]
    | insert i s hi ih =>
      rw [Finset.filter_insert, Finset.sum_insert hi]
      have hxor : (signVal (a i * b i + ∑ j ∈ s, a j * b j) : ℂ) =
          (signVal (a i * b i) : ℂ) * (signVal (∑ j ∈ s, a j * b j) : ℂ) := by
        exact_mod_cast signVal_xor (a i * b i) (∑ j ∈ s, a j * b j)
      rw [hxor, ← ih, bool_mul_eq]
      cases hai : a i <;> cases hbi : b i <;>
        simp [Finset.card_insert_of_notMem, hi, pow_succ, mul_comm]
  exact h1 Finset.univ

/-- The `n`-qubit Hermitian Pauli string `P_{a,b} = i^{|a ∧ b|} X^a Z^b = ⨂_k σ_{a_k, b_k}`,
built directly from `Cslib.Quantum.pauliString`. -/
noncomputable def hermPauli {n : ℕ} (a b : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ bitOverlapCount a b) • pauliString a b

theorem hermPauli_apply {n : ℕ} (a b y z : Fin n → Bool) :
    hermPauli a b y z =
      if z = y + a then Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ z) : ℂ) else 0 := by
  simp [hermPauli, pauliString_apply]

theorem hermPauli_zero_zero (n : ℕ) :
    hermPauli (0 : Fin n → Bool) 0 = 1 := by
  simp [hermPauli, bitOverlapCount, pauliString, pauliXPow_zero, pauliZPow_zero]

theorem hermPauli_isHermitian {n : ℕ} (a b : Fin n → Bool) :
    (hermPauli a b).IsHermitian := by
  change (hermPauli a b)ᴴ = hermPauli a b
  have hps : (pauliString a b)ᴴ = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b := by
    rw [pauliString, conjTranspose_mul, (pauliZPow_isHermitian b).eq,
      (pauliXPow_isHermitian a).eq, pauliZPow_mul_pauliXPow]
  rw [hermPauli, conjTranspose_smul, hps, smul_smul]
  congr 1
  rw [← neg_one_pow_bitOverlapCount]
  change (starRingEnd ℂ) (Complex.I ^ bitOverlapCount a b) *
      ((-1 : ℂ) ^ bitOverlapCount a b) = Complex.I ^ bitOverlapCount a b
  rw [map_pow, Complex.conj_I, ← mul_pow]
  norm_num

theorem hermPauli_mul_self {n : ℕ} (a b : Fin n → Bool) :
    hermPauli a b * hermPauli a b = 1 := by
  have hps : pauliString a b * pauliString a b = (signVal (a ⬝ᵥ b) : ℂ) • 1 := by
    calc pauliString a b * pauliString a b
        = pauliXPow a * (pauliZPow b * pauliXPow a) * pauliZPow b := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow a * ((signVal (a ⬝ᵥ b) : ℂ) • (pauliXPow a * pauliZPow b)) * pauliZPow b := by
            rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (a ⬝ᵥ b) : ℂ) •
            ((pauliXPow a * pauliXPow a) * (pauliZPow b * pauliZPow b)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (a ⬝ᵥ b) : ℂ) • 1 := by
            rw [pauliXPow_mul_self, pauliZPow_mul_self, Matrix.mul_one]
  rw [hermPauli, Matrix.smul_mul, Matrix.mul_smul, hps, smul_smul, smul_smul]
  have hcoeff : Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount a b *
      (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
    rw [← neg_one_pow_bitOverlapCount, ← mul_pow, Complex.I_mul_I, ← mul_pow]
    norm_num
  rw [hcoeff, one_smul]

theorem hermPauli_mem_unitaryGroup {n : ℕ} (a b : Fin n → Bool) :
    hermPauli a b ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (hermPauli_isHermitian a b).mem_unitaryGroup_of_mul_self (hermPauli_mul_self a b)

/-- A Hermitian Pauli string packaged as a `Gate n`. -/
noncomputable def hermPauliGate {n : ℕ} (a b : Fin n → Bool) : Gate n :=
  ⟨hermPauli a b, hermPauli_mem_unitaryGroup a b⟩

@[simp] theorem hermPauliGate_coe {n : ℕ} (a b : Fin n → Bool) :
    (hermPauliGate a b : Matrix _ _ ℂ) = hermPauli a b := by rfl

/-- The complex phase `c` with `‖c‖ = 1` in `P_{a,b} P_{c,d} = c P_{a+c, b+d}`. -/
noncomputable def pauliMulPhase {n : ℕ} (a b c d : Fin n → Bool) : ℂ :=
  Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d *
    (signVal (c ⬝ᵥ b) : ℂ) * (-Complex.I) ^ bitOverlapCount (a + c) (b + d)

theorem norm_pauliMulPhase {n : ℕ} (a b c d : Fin n → Bool) :
    ‖pauliMulPhase a b c d‖ = 1 := by
  simp only [pauliMulPhase, norm_mul, norm_pow, Complex.norm_I, norm_neg, one_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_signVal, mul_one]

theorem pauliMulPhase_pow_four {n : ℕ} (a b c d : Fin n → Bool) :
    pauliMulPhase a b c d ^ 4 = 1 := by
  have hI4 : Complex.I ^ 4 = 1 := by simp [pow_succ]
  have hI4' : (-Complex.I) ^ 4 = 1 := by simp [pow_succ]
  have hs : (signVal (c ⬝ᵥ b) : ℂ) ^ 4 = 1 := by
    cases c ⬝ᵥ b <;> norm_num
  simp only [pauliMulPhase, mul_pow, ← pow_mul]
  rw [mul_comm (bitOverlapCount a b) 4, pow_mul, hI4, one_pow,
    mul_comm (bitOverlapCount c d) 4, pow_mul, hI4, one_pow, hs,
    mul_comm (bitOverlapCount (a + c) (b + d)) 4, pow_mul, hI4', one_pow]
  ring

theorem hermPauli_mul {n : ℕ} (a b c d : Fin n → Bool) :
    hermPauli a b * hermPauli c d = pauliMulPhase a b c d • hermPauli (a + c) (b + d) := by
  have hps : pauliString a b * pauliString c d =
      (signVal (c ⬝ᵥ b) : ℂ) • pauliString (a + c) (b + d) := by
    calc pauliString a b * pauliString c d
        = pauliXPow a * (pauliZPow b * pauliXPow c) * pauliZPow d := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow a * ((signVal (c ⬝ᵥ b) : ℂ) • (pauliXPow c * pauliZPow b)) * pauliZPow d := by
            rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (c ⬝ᵥ b) : ℂ) •
            ((pauliXPow a * pauliXPow c) * (pauliZPow b * pauliZPow d)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (c ⬝ᵥ b) : ℂ) • pauliString (a + c) (b + d) := by
            rw [pauliXPow_mul, pauliZPow_mul, pauliString]
  rw [hermPauli, hermPauli, hermPauli, Matrix.smul_mul, Matrix.mul_smul, hps,
    smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [pauliMulPhase]
  have hcancel : (-Complex.I) ^ bitOverlapCount (a + c) (b + d) *
      Complex.I ^ bitOverlapCount (a + c) (b + d) = 1 := by
    rw [← mul_pow]
    have : (-Complex.I) * Complex.I = 1 := by simp
    rw [this, one_pow]
  calc Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d *
          (signVal (c ⬝ᵥ b) : ℂ)
      = Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d *
          (signVal (c ⬝ᵥ b) : ℂ) * 1 := by ring
    _ = Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d *
          (signVal (c ⬝ᵥ b) : ℂ) *
          ((-Complex.I) ^ bitOverlapCount (a + c) (b + d) *
            Complex.I ^ bitOverlapCount (a + c) (b + d)) := by rw [hcancel]
    _ = _ := by ring

theorem hermPauli_comm {n : ℕ} (a b c d : Fin n → Bool) :
    hermPauli a b * hermPauli c d =
      (signVal (a ⬝ᵥ d + b ⬝ᵥ c) : ℂ) • (hermPauli c d * hermPauli a b) := by
  rw [hermPauli_mul, hermPauli_mul, smul_smul, add_comm c a, add_comm d b]
  congr 1
  simp only [pauliMulPhase, add_comm c a, add_comm d b]
  have hsym1 : c ⬝ᵥ b = b ⬝ᵥ c := dotProduct_comm c b
  have hxor : (signVal (a ⬝ᵥ d + b ⬝ᵥ c) : ℂ) =
      (signVal (a ⬝ᵥ d) : ℂ) * (signVal (b ⬝ᵥ c) : ℂ) := by
    exact_mod_cast signVal_xor (a ⬝ᵥ d) (b ⬝ᵥ c)
  have hsq : (signVal (a ⬝ᵥ d) : ℂ) * (signVal (a ⬝ᵥ d) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ d)
  rw [hsym1, hxor]
  linear_combination
    -(Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount c d *
      (signVal (b ⬝ᵥ c) : ℂ) * (-Complex.I) ^ bitOverlapCount (a + c) (b + d)) * hsq

theorem hermPauli_commute_iff {n : ℕ} (a b c d : Fin n → Bool) :
    Commute (hermPauli a b) (hermPauli c d) ↔ a ⬝ᵥ d + b ⬝ᵥ c = false := by
  constructor
  · intro hcomm
    have h := hermPauli_comm a b c d
    rw [hcomm.eq] at h
    have hne : hermPauli c d * hermPauli a b ≠ 0 := by
      intro h0
      have h1 : (hermPauli a b * hermPauli c d) * (hermPauli c d * hermPauli a b) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (hermPauli c d), hermPauli_mul_self,
          Matrix.one_mul, hermPauli_mul_self]
      rw [h0, Matrix.mul_zero] at h1
      exact zero_ne_one h1
    cases hval : a ⬝ᵥ d + b ⬝ᵥ c
    · rfl
    · rw [hval] at h
      simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at h
      have h2 : (2 : ℂ) • (hermPauli c d * hermPauli a b) = 0 := by
        have := congrArg (· + hermPauli c d * hermPauli a b) h
        simpa [two_smul] using this
      exact False.elim (hne ((smul_eq_zero.mp h2).resolve_left (by norm_num)))
  · intro hfalse
    rw [Commute, SemiconjBy, hermPauli_comm, hfalse]
    simp

theorem hermPauli_transpose {n : ℕ} (a b : Fin n → Bool) :
    (hermPauli a b)ᵀ = (signVal (a ⬝ᵥ b) : ℂ) • hermPauli a b := by
  have hps : (pauliString a b)ᵀ = (pauliString a b)ᴴ := by
    ext y z
    rw [transpose_apply, conjTranspose_apply, pauliString_apply]
    split_ifs <;> simp [Complex.conj_ofReal]
  have hps' : (pauliString a b)ᴴ = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b := by
    rw [pauliString, conjTranspose_mul, (pauliZPow_isHermitian b).eq,
      (pauliXPow_isHermitian a).eq, pauliZPow_mul_pauliXPow]
  rw [hermPauli, transpose_smul, hps, hps', smul_comm]

theorem sum_signVal_dotProduct_eq {n : ℕ} (b : Fin n → Bool) :
    (∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ)) = if b = 0 then (2 ^ n : ℂ) else 0 := by
  have h := sum_signVal_dotProduct_mul_signVal_dotProduct b (0 : Fin n → Bool)
  have h' : (∑ y : Fin n → Bool, signVal (b ⬝ᵥ y)) = if b = 0 then (2 ^ n : ℝ) else 0 := by
    simpa [Fintype.card_fin, bool_zero_eq] using h
  rw [← Complex.ofReal_sum, h']
  split_ifs <;> simp

theorem hermPauli_trace {n : ℕ} (a b : Fin n → Bool) :
    (hermPauli a b).trace = if a = 0 ∧ b = 0 then (2 ^ n : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    have hcnt : bitOverlapCount (0 : Fin n → Bool) b = 0 := by simp [bitOverlapCount]
    simp only [hermPauli, hcnt, pow_zero, one_smul, Matrix.trace, Matrix.diag_apply,
      pauliString_apply, add_zero, ↓reduceIte, true_and]
    exact sum_signVal_dotProduct_eq b
  · have hne : ∀ y : Fin n → Bool, y ≠ y + a := fun y h =>
      ha (by simpa using congrArg (y + ·) h.symm)
    simp only [hermPauli, Matrix.trace, Matrix.diag_apply, ha, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun y _ => by
      simp [Matrix.smul_apply, pauliString_apply, hne y]

theorem hermPauli_trace_mul {n : ℕ} (a b c d : Fin n → Bool) :
    (hermPauli a b * hermPauli c d).trace = if a = c ∧ b = d then (2 ^ n : ℂ) else 0 := by
  by_cases h : a = c ∧ b = d
  · rcases h with ⟨rfl, rfl⟩
    rw [hermPauli_mul_self, Matrix.trace_one]
    simp
  · rw [hermPauli_mul, Matrix.trace_smul, hermPauli_trace]
    have hne : ¬ (a + c = 0 ∧ b + d = 0) := by
      rintro ⟨hac, hbd⟩
      apply h
      refine ⟨?_, ?_⟩
      · simpa using congrArg (· + c) hac
      · simpa using congrArg (· + d) hbd
    simp [h, hne]

theorem hermPauli_append {n m : ℕ} (a₁ b₁ : Fin n → Bool) (a₂ b₂ : Fin m → Bool) :
    hermPauli (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      tensorMat (hermPauli a₁ b₁) (hermPauli a₂ b₂) := by
  have hcnt : bitOverlapCount (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      bitOverlapCount a₁ b₁ + bitOverlapCount a₂ b₂ := by
    simp only [bitOverlapCount, Finset.card_filter]
    rw [← Fintype.sum_equiv finSumFinEquiv
      (fun i => if (Fin.append a₁ a₂) (finSumFinEquiv i) && (Fin.append b₁ b₂) (finSumFinEquiv i)
        then 1 else 0)
      (fun i => if Fin.append a₁ a₂ i && Fin.append b₁ b₂ i then 1 else 0) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [finSumFinEquiv_apply_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [finSumFinEquiv_apply_right]
  ext y x
  simp only [hermPauli_apply, tensorMat_apply, hcnt, pow_add]
  have hadd : (x = y + Fin.append a₁ a₂) ↔
      (fstBits x = fstBits y + a₁ ∧ sndBits x = sndBits y + a₂) := by
    constructor
    · intro hx
      refine ⟨funext fun i => ?_, funext fun j => ?_⟩
      · simpa using congrFun hx (Fin.castAdd m i)
      · simpa using congrFun hx (Fin.natAdd n j)
    · rintro ⟨h1, h2⟩
      rw [← append_fstBits_sndBits x, ← append_fstBits_sndBits y, h1, h2]
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  have hdot : (Fin.append b₁ b₂) ⬝ᵥ x = (b₁ ⬝ᵥ fstBits x) + (b₂ ⬝ᵥ sndBits x) := by
    simp only [dotProduct]
    rw [← Fintype.sum_equiv finSumFinEquiv
      (fun i => Fin.append b₁ b₂ (finSumFinEquiv i) * x (finSumFinEquiv i))
      (fun i => Fin.append b₁ b₂ i * x i) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; simp [finSumFinEquiv_apply_left]
    · refine Finset.sum_congr rfl fun j _ => ?_; simp [finSumFinEquiv_apply_right]
  rw [if_congr hadd rfl rfl]
  by_cases h1 : fstBits x = fstBits y + a₁ <;> by_cases h2 : sndBits x = sndBits y + a₂
  · have hs : (signVal (b₁ ⬝ᵥ fstBits x + b₂ ⬝ᵥ sndBits x) : ℂ) =
        (signVal (b₁ ⬝ᵥ fstBits x) : ℂ) * (signVal (b₂ ⬝ᵥ sndBits x) : ℂ) := by
      exact_mod_cast signVal_xor _ _
    rw [hdot, hs]
    simp only [h1, h2, and_self, ↓reduceIte]
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Pauli basis expansion of any `2^n × 2^n` complex matrix:
`M = 2^{-n} ∑_{a, b} Tr(M P_{a, b}) P_{a, b}`. -/
theorem matrix_eq_pauli_expansion {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    M = ((2 ^ n : ℂ)⁻¹) •
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (M * hermPauli a b).trace • hermPauli a b := by
  ext y z
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm : ∀ a b : Fin n → Bool,
      (M * hermPauli a b).trace * hermPauli a b y z =
        if z = y + a then
          ∑ u : Fin n → Bool, M u (u + a) * (signVal (b ⬝ᵥ (u + y)) : ℂ)
        else 0 := by
    intro a b
    by_cases hz : z = y + a
    · rw [ite_eq_left hz]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (u + a) (fun w _ hw => by
        have hne : u ≠ w + a := fun heq => hw (by
          have := congrArg (· + a) heq
          simp only [Cslib.BitString.add_cancel_right] at this
          exact this.symm)
        rw [hermPauli_apply, ite_eq_right hne, mul_zero, zero_mul]) (by simp)]
      have hequ : u = u + a + a := by simp
      rw [hermPauli_apply, ite_eq_left hequ, hermPauli_apply, ite_eq_left hz, hz]
      have hI2 : Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount a b =
          (signVal (a ⬝ᵥ b) : ℂ) := by
        rw [← mul_pow, Complex.I_mul_I, neg_one_pow_bitOverlapCount]
      have hdot : b ⬝ᵥ u + b ⬝ᵥ (y + a) = b ⬝ᵥ (u + y) + a ⬝ᵥ b := by
        rw [dotProduct_comm a b, ← dotProduct_add, ← dotProduct_add, add_assoc]
      have hs : (signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ (y + a)) : ℂ) =
          (signVal (b ⬝ᵥ (u + y)) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) := by
        have hx1 : (signVal (b ⬝ᵥ u + b ⬝ᵥ (y + a)) : ℂ) =
            (signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ (y + a)) : ℂ) := by
          exact_mod_cast signVal_xor _ _
        have hx2 : (signVal (b ⬝ᵥ (u + y) + a ⬝ᵥ b) : ℂ) =
            (signVal (b ⬝ᵥ (u + y)) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) := by
          exact_mod_cast signVal_xor _ _
        rw [← hx1, ← hx2, hdot]
      have hsq : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
      calc M u (u + a) * (Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ u) : ℂ)) *
            (Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ (y + a)) : ℂ))
          = M u (u + a) * (Complex.I ^ bitOverlapCount a b * Complex.I ^ bitOverlapCount a b) *
              ((signVal (b ⬝ᵥ u) : ℂ) * (signVal (b ⬝ᵥ (y + a)) : ℂ)) := by ring
        _ = M u (u + a) * (signVal (a ⬝ᵥ b) : ℂ) *
              ((signVal (b ⬝ᵥ (u + y)) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ)) := by rw [hI2, hs]
        _ = M u (u + a) * ((signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ)) *
              (signVal (b ⬝ᵥ (u + y)) : ℂ) := by ring
        _ = M u (u + a) * (signVal (b ⬝ᵥ (u + y)) : ℂ) := by rw [hsq, mul_one]
    · rw [ite_eq_right hz, hermPauli_apply, ite_eq_right hz, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (y + z) (fun a _ ha => by
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : z ≠ y + a := fun heq => ha (by
      have := congrArg (y + ·) heq
      simpa using this.symm)
    rw [ite_eq_right hne]) (by simp)]
  have hyz : z = y + (y + z) := by simp
  simp_rw [ite_eq_left hyz]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin n → Bool,
      (∑ b : Fin n → Bool, M u (u + (y + z)) * (signVal (b ⬝ᵥ (u + y)) : ℂ)) =
        if u = y then (2 ^ n : ℂ) * M y z else 0 := by
    intro u
    rw [← Finset.mul_sum]
    have hdot : ∀ b : Fin n → Bool, b ⬝ᵥ (u + y) = (u + y) ⬝ᵥ b := fun b => dotProduct_comm b _
    simp_rw [hdot]
    rw [sum_signVal_dotProduct_eq (u + y)]
    by_cases huy : u = y
    · subst huy
      simp [Cslib.BitString.add_self, mul_comm]
    · have hne : u + y ≠ 0 := fun h0 => huy (by simpa using congrArg (· + y) h0)
      simp [huy, hne]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Pauli Parseval identity for matrices:
`∑_{a, b} ‖Tr(M P_{a, b})‖² = 2^n · Re(Tr(Mᴴ M))`. -/
theorem sum_norm_sq_trace_mul_hermPauli {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ‖(M * hermPauli a b).trace‖ ^ 2) =
      (2 ^ n : ℝ) * (Mᴴ * M).trace.re := by
  have hC : (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      star (M * hermPauli a b).trace * (M * hermPauli a b).trace) =
      (2 ^ n : ℂ) * (Mᴴ * M).trace := by
    have hmul : Mᴴ * M = ((2 ^ n : ℂ)⁻¹) •
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (M * hermPauli a b).trace • (Mᴴ * hermPauli a b) := by
      have hexp := matrix_eq_pauli_expansion M
      calc Mᴴ * M
          = Mᴴ * (((2 ^ n : ℂ)⁻¹) •
              ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
                (M * hermPauli a b).trace • hermPauli a b) := by rw [← hexp]
        _ = ((2 ^ n : ℂ)⁻¹) •
              ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
                (M * hermPauli a b).trace • (Mᴴ * hermPauli a b) := by
              simp only [Matrix.mul_smul, Finset.mul_sum]
    have htr := congrArg Matrix.trace hmul
    simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul] at htr
    have hconj : ∀ a b : Fin n → Bool,
        (Mᴴ * hermPauli a b).trace = star (M * hermPauli a b).trace := by
      intro a b
      have h1 : (M * hermPauli a b)ᴴ = hermPauli a b * Mᴴ := by
        rw [conjTranspose_mul, (hermPauli_isHermitian a b).eq]
      rw [← Matrix.trace_conjTranspose, h1, Matrix.trace_mul_comm]
    simp_rw [hconj] at htr
    have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    have htr2 := congrArg ((2 ^ n : ℂ) * ·) htr
    simp only [← mul_assoc, mul_inv_cancel₀ h2, one_mul] at htr2
    rw [htr2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum] at hre
  have h2re : ((2 ^ n : ℂ) * (Mᴴ * M).trace).re = (2 ^ n : ℝ) * (Mᴴ * M).trace.re := by
    rw [Complex.mul_re]
    have hr : ((2 ^ n : ℂ)).re = (2 ^ n : ℝ) := by norm_cast
    have hi : ((2 ^ n : ℂ)).im = 0 := by norm_cast
    rw [hr, hi, zero_mul, sub_zero]
  rw [h2re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hc : (star (M * hermPauli a b).trace * (M * hermPauli a b).trace).re =
      ‖(M * hermPauli a b).trace‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hc.symm

/-! ### Pauli expectation values of pure states -/

/-- The real expectation value `⟨ψ| P_{a, b} |ψ⟩ = Re(Tr(|ψ⟩⟨ψ| P_{a, b}))`. -/
noncomputable def pauliExpect {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) : ℝ :=
  ((pureState ψ.vec * hermPauli a b).trace).re

theorem pauliExpect_eq_re_trace {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    pauliExpect ψ a b = ((pureState ψ.vec * hermPauli a b).trace).re := by rfl

theorem trace_pureState_mul_eq_inner {n : ℕ} (ψ : Qubits n)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (pureState ψ * A).trace = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem trace_pureState_mul_hermPauli_eq_ofReal {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    (pureState ψ.vec * hermPauli a b).trace = (pauliExpect ψ a b : ℂ) := by
  have hconj : star (pureState ψ.vec * hermPauli a b).trace =
      (pureState ψ.vec * hermPauli a b).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, (hermPauli_isHermitian a b).eq,
      (posSemidef_pureState ψ.vec).isHermitian.eq, Matrix.trace_mul_comm]
  rw [pauliExpect, Complex.ext_iff]
  refine ⟨rfl, ?_⟩
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  simp only [Complex.ofReal_im]
  linarith

theorem norm_trace_pureState_mul_hermPauli {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    ‖(pureState ψ.vec * hermPauli a b).trace‖ = |pauliExpect ψ a b| := by
  rw [trace_pureState_mul_hermPauli_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]

theorem pauliExpect_zero_zero {n : ℕ} (ψ : PureState n) :
    pauliExpect ψ 0 0 = 1 := by
  rw [pauliExpect, hermPauli_zero_zero, Matrix.mul_one, trace_pureState, ψ.norm_eq_one]
  norm_num

theorem abs_pauliExpect_le_one {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    |pauliExpect ψ a b| ≤ 1 := by
  rw [← norm_trace_pureState_mul_hermPauli, trace_pureState_mul_eq_inner]
  have hinner : star ψ.vec.ofLp ⬝ᵥ (hermPauli a b *ᵥ ψ.vec.ofLp) =
      @inner ℂ _ _ ψ.vec (unitaryEquiv (hermPauliGate a b) ψ.vec) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, unitaryEquiv_apply,
      hermPauliGate_coe, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hinner]
  calc ‖@inner ℂ _ _ ψ.vec (unitaryEquiv (hermPauliGate a b) ψ.vec)‖
      ≤ ‖ψ.vec‖ * ‖unitaryEquiv (hermPauliGate a b) ψ.vec‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [(unitaryEquiv _).norm_map, ψ.norm_eq_one, mul_one]

theorem sum_sq_pauliExpect {n : ℕ} (ψ : PureState n) :
    (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliExpect ψ a b) ^ 2) = (2 ^ n : ℝ) := by
  have h := sum_norm_sq_trace_mul_hermPauli (pureState ψ.vec)
  simp_rw [norm_trace_pureState_mul_hermPauli, sq_abs] at h
  rw [h, (posSemidef_pureState ψ.vec).isHermitian.eq,
    pureState_mul_self_of_norm_eq_one ψ.vec ψ.norm_eq_one,
    trace_pureState, ψ.norm_eq_one]
  norm_num

theorem pauliExpect_smulPhase {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (ψ : PureState n)
    (a b : Fin n → Bool) :
    pauliExpect (smulPhase c hc ψ) a b = pauliExpect ψ a b := by
  simp only [pauliExpect, smulPhase_vec, pureState_smul_of_norm_eq_one c hc]

theorem pauliExpect_tensorState {n m : ℕ} (ψ : PureState n) (φ : PureState m)
    (a₁ b₁ : Fin n → Bool) (a₂ b₂ : Fin m → Bool) :
    pauliExpect (tensorState ψ φ) (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      pauliExpect ψ a₁ b₁ * pauliExpect φ a₂ b₂ := by
  have hC : (pureState (tensorState ψ φ).vec *
      hermPauli (Fin.append a₁ a₂) (Fin.append b₁ b₂)).trace =
      (pureState ψ.vec * hermPauli a₁ b₁).trace *
        (pureState φ.vec * hermPauli a₂ b₂).trace := by
    rw [tensorState_vec, pureState_tensorVec, hermPauli_append, tensorMat_mul, tensorMat_trace]
  rw [trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal,
    trace_pureState_mul_hermPauli_eq_ofReal] at hC
  exact_mod_cast hC

theorem pauliExpect_actGate {n : ℕ} (U : Gate n) (ψ : PureState n) (a b : Fin n → Bool) :
    pauliExpect (actGate U ψ) a b =
      ((pureState ψ.vec * (U.1ᴴ * hermPauli a b * U.1)).trace).re := by
  have hpure : pureState (actGate U ψ).vec = U.1 * pureState ψ.vec * U.1ᴴ := by
    ext y x
    simp only [pureState_apply, actGate_vec, unitaryEquiv_apply, Matrix.mul_apply,
      conjTranspose_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum,
      star_mul']
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [pauliExpect, hpure]
  congr 1
  rw [Matrix.mul_assoc U.1, Matrix.mul_assoc U.1, Matrix.trace_mul_comm U.1]
  simp only [Matrix.mul_assoc]

/-! ### The `n`-qubit Clifford group and pure stabilizer states -/

/-- A unitary `U : Gate n` is in the `n`-qubit Clifford group iff conjugation by `U` maps every
Hermitian Pauli string `P_{a,b}` to `± P_{a',b'}` (equivalently, normalizes the Pauli group
`{i^k P_{a,b}}`). -/
def IsClifford {n : ℕ} (U : Gate n) : Prop :=
  ∀ a b : Fin n → Bool, ∃ (s : Bool) (a' b' : Fin n → Bool),
    U.1 * hermPauli a b * U.1ᴴ = (signVal s : ℂ) • hermPauli a' b'

theorem hermPauli_conj_injective {n : ℕ} (U : Gate n)
    {s₁ s₂ : Bool} {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : Fin n → Bool}
    (h1 : U.1 * hermPauli a₁ b₁ * U.1ᴴ = (signVal s₁ : ℂ) • hermPauli c₁ d₁)
    (h2 : U.1 * hermPauli a₂ b₂ * U.1ᴴ = (signVal s₂ : ℂ) • hermPauli c₂ d₂)
    (heq : c₁ = c₂ ∧ d₁ = d₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases heq with ⟨rfl, rfl⟩
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr : (hermPauli a₁ b₁ * hermPauli a₂ b₂).trace =
      ((signVal s₁ : ℂ) * (signVal s₂ : ℂ)) * (2 ^ n : ℂ) := by
    have hmul : (U.1 * hermPauli a₁ b₁ * U.1ᴴ) * (U.1 * hermPauli a₂ b₂ * U.1ᴴ) =
        U.1 * (hermPauli a₁ b₁ * hermPauli a₂ b₂) * U.1ᴴ := by
      calc (U.1 * hermPauli a₁ b₁ * U.1ᴴ) * (U.1 * hermPauli a₂ b₂ * U.1ᴴ)
          = U.1 * hermPauli a₁ b₁ * (U.1ᴴ * U.1) * hermPauli a₂ b₂ * U.1ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U.1 * (hermPauli a₁ b₁ * hermPauli a₂ b₂) * U.1ᴴ := by
              rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have ht1 : (U.1 * (hermPauli a₁ b₁ * hermPauli a₂ b₂) * U.1ᴴ).trace =
        (hermPauli a₁ b₁ * hermPauli a₂ b₂).trace := by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    rw [← ht1, ← hmul, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hermPauli_mul_self, Matrix.trace_smul, Matrix.trace_one]
    simp
  rw [hermPauli_trace_mul] at htr
  by_contra hne
  rw [ite_eq_right hne] at htr
  have hnz : ((signVal s₁ : ℂ) * (signVal s₂ : ℂ)) * (2 ^ n : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero n (by norm_num))
    · cases s₁ <;> norm_num
    · cases s₂ <;> norm_num
  exact hnz htr.symm

/-- The `n`-qubit Clifford subgroup `Clif_n ≤ Gate n`. -/
noncomputable def CliffordGroup (n : ℕ) : Subgroup (Gate n) where
  carrier := { U | IsClifford U }
  one_mem' a b := ⟨false, a, b, by simp⟩
  mul_mem' {U V} hU hV a b := by
    rcases hV a b with ⟨s₁, a₁, b₁, h1⟩
    rcases hU a₁ b₁ with ⟨s₂, a₂, b₂, h2⟩
    refine ⟨s₁ ^^ s₂, a₂, b₂, ?_⟩
    have hmul : (U * V : Gate n).1 * hermPauli a b * (U * V : Gate n).1ᴴ =
        U.1 * (V.1 * hermPauli a b * V.1ᴴ) * U.1ᴴ := by
      simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, h1, Matrix.mul_smul, Matrix.smul_mul, h2, smul_smul]
    congr 1
    exact_mod_cast (signVal_xor s₁ s₂).symm
  inv_mem' {U} hU := by
    classical
    let f : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun p =>
      ((hU p.1 p.2).choose_spec.choose, (hU p.1 p.2).choose_spec.choose_spec.choose)
    have hf_spec : ∀ p, U.1 * hermPauli p.1 p.2 * U.1ᴴ =
        (signVal (hU p.1 p.2).choose : ℂ) • hermPauli (f p).1 (f p).2 :=
      fun p => (hU p.1 p.2).choose_spec.choose_spec.choose_spec
    have hfinj : Function.Injective f := by
      intro p q hpq
      have h := hermPauli_conj_injective U (hf_spec p) (hf_spec q) (Prod.ext_iff.mp hpq)
      exact Prod.ext h.1 h.2
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    intro a b
    rcases hfsurj (a, b) with ⟨⟨a₀, b₀⟩, hab⟩
    have hspec := hf_spec (a₀, b₀)
    have ha' : (f (a₀, b₀)).1 = a := congrArg Prod.fst hab
    have hb' : (f (a₀, b₀)).2 = b := congrArg Prod.snd hab
    rw [ha', hb'] at hspec
    refine ⟨(hU a₀ b₀).choose, a₀, b₀, ?_⟩
    have hU1 : U.1ᴴ * U.1 = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hUinv : (U⁻¹ : Gate n).1 = U.1ᴴ := rfl
    have hs2 : (signVal (hU a₀ b₀).choose : ℂ) * (signVal (hU a₀ b₀).choose : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self _
    rw [hUinv, conjTranspose_conjTranspose]
    have hstep := congrArg (fun M => (signVal (hU a₀ b₀).choose : ℂ) • (U.1ᴴ * M * U.1)) hspec
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, one_smul] at hstep
    have hcancel : U.1ᴴ * (U.1 * hermPauli a₀ b₀ * U.1ᴴ) * U.1 = hermPauli a₀ b₀ := by
      calc U.1ᴴ * (U.1 * hermPauli a₀ b₀ * U.1ᴴ) * U.1
          = (U.1ᴴ * U.1) * hermPauli a₀ b₀ * (U.1ᴴ * U.1) := by simp only [Matrix.mul_assoc]
        _ = hermPauli a₀ b₀ := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel] at hstep
    exact hstep.symm

theorem mem_cliffordGroup_iff {n : ℕ} (U : Gate n) :
    U ∈ CliffordGroup n ↔ IsClifford U := Iff.rfl

theorem mem_cliffordGroup_iff_conj {n : ℕ} (U : Gate n) :
    U ∈ CliffordGroup n ↔
      ∀ a b : Fin n → Bool, ∃ (s : Bool) (a' b' : Fin n → Bool),
        U.1 * hermPauli a b * U.1ᴴ = (signVal s : ℂ) • hermPauli a' b' := Iff.rfl

theorem tensorGate_mem_cliffordGroup {n m : ℕ} {U : Gate n} {V : Gate m}
    (hU : U ∈ CliffordGroup n) (hV : V ∈ CliffordGroup m) :
    tensorGate U V ∈ CliffordGroup (n + m) := by
  intro a b
  rcases hU (fstBits a) (fstBits b) with ⟨s₁, a₁, b₁, h1⟩
  rcases hV (sndBits a) (sndBits b) with ⟨s₂, a₂, b₂, h2⟩
  refine ⟨s₁ ^^ s₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
  rw [← append_fstBits_sndBits a, ← append_fstBits_sndBits b, hermPauli_append,
    tensorGate_coe, tensorMat_conjTranspose, tensorMat_mul, tensorMat_mul,
    h1, h2, tensorMat_smul_left, tensorMat_smul_right, smul_smul, hermPauli_append]
  congr 1
  exact_mod_cast (signVal_xor s₁ s₂).symm

theorem hermPauliGate_mem_cliffordGroup {n : ℕ} (a b : Fin n → Bool) :
    hermPauliGate a b ∈ CliffordGroup n := by
  intro c d
  refine ⟨a ⬝ᵥ d + b ⬝ᵥ c, c, d, ?_⟩
  change hermPauli a b * hermPauli c d * (hermPauli a b)ᴴ = _
  rw [(hermPauli_isHermitian a b).eq, hermPauli_comm a b c d, Matrix.smul_mul,
    Matrix.mul_assoc, hermPauli_mul_self, Matrix.mul_one]

theorem wirePermGate_mem_cliffordGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    wirePermGate σ ∈ CliffordGroup n := by
  intro a b
  refine ⟨false, a ∘ σ.symm, b ∘ σ.symm, ?_⟩
  simp only [signVal_false, Complex.ofReal_one, one_smul]
  have hcnt : bitOverlapCount (a ∘ σ.symm) (b ∘ σ.symm) = bitOverlapCount a b := by
    simp only [bitOverlapCount]
    refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i _ j _ hij; exact σ.symm.injective hij
    · intro i hi
      refine ⟨σ i, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      simpa using hi
  ext y x
  have hW : ∀ u v : Fin n → Bool,
      (wirePermGate σ).1 u v = if u = v ∘ σ.symm then 1 else 0 := by
    intro u v
    rw [wirePermGate, Gate.ofPerm_apply]
    rfl
  have hWh : ∀ u v : Fin n → Bool,
      (wirePermGate σ).1ᴴ u v = if v = u ∘ σ.symm then 1 else 0 := by
    intro u v
    rw [conjTranspose_apply, hW]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (x ∘ σ) (fun w _ hw => by
    rw [hWh, ite_eq_right (fun heq => hw (by rw [heq]; ext i; simp)), mul_zero]) (by simp)]
  rw [hWh, ite_eq_left (by ext i; simp), mul_one, Matrix.mul_apply]
  rw [Finset.sum_eq_single (y ∘ σ) (fun w _ hw => by
    rw [hW, ite_eq_right (fun heq => hw (by rw [heq]; ext i; simp)), zero_mul]) (by simp)]
  rw [hW, ite_eq_left (by ext i; simp), one_mul, hermPauli_apply, hermPauli_apply, hcnt]
  have hadd : (x ∘ σ = y ∘ σ + a) ↔ (x = y + a ∘ σ.symm) := by
    constructor
    · intro h; ext i; simpa using congrFun h (σ.symm i)
    · intro h; ext i; simpa using congrFun h (σ i)
  have hdot : b ⬝ᵥ (x ∘ σ) = (b ∘ σ.symm) ⬝ᵥ x := by
    simp only [dotProduct]
    exact Fintype.sum_equiv σ (fun i => b i * x (σ i)) (fun j => b (σ.symm j) * x j)
      fun i => by simp
  rw [if_congr hadd rfl rfl, hdot]

theorem blockSwapGate_mem_cliffordGroup (n m : ℕ) :
    blockSwapGate n m ∈ CliffordGroup (n + m) :=
  wirePermGate_mem_cliffordGroup _

/-- Conjugation by a Clifford unitary induces an equivalence on Pauli string indices `(a, b)`. -/
noncomputable def cliffordPauliEquiv {n : ℕ} {U : Gate n} (hU : U ∈ CliffordGroup n) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin n → Bool)) := by
  classical
  let f : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun p =>
    ((hU p.1 p.2).choose_spec.choose, (hU p.1 p.2).choose_spec.choose_spec.choose)
  have hf_spec : ∀ p, U.1 * hermPauli p.1 p.2 * U.1ᴴ =
      (signVal (hU p.1 p.2).choose : ℂ) • hermPauli (f p).1 (f p).2 :=
    fun p => (hU p.1 p.2).choose_spec.choose_spec.choose_spec
  have hfinj : Function.Injective f := fun p q hpq =>
    Prod.ext (hermPauli_conj_injective U (hf_spec p) (hf_spec q) (Prod.ext_iff.mp hpq)).1
      (hermPauli_conj_injective U (hf_spec p) (hf_spec q) (Prod.ext_iff.mp hpq)).2
  exact Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩

theorem pauliExpect_actGate_clifford {n : ℕ} {U : Gate n} (hU : U ∈ CliffordGroup n)
    (ψ : PureState n) (a b : Fin n → Bool) :
    |pauliExpect (actGate U ψ) a b| =
      |pauliExpect ψ (cliffordPauliEquiv (inv_mem hU) (a, b)).1
        (cliffordPauliEquiv (inv_mem hU) (a, b)).2| := by
  classical
  have hspec : (U⁻¹ : Gate n).1 * hermPauli a b * (U⁻¹ : Gate n).1ᴴ =
      (signVal ((inv_mem hU) a b).choose : ℂ) •
        hermPauli (cliffordPauliEquiv (inv_mem hU) (a, b)).1
          (cliffordPauliEquiv (inv_mem hU) (a, b)).2 :=
    ((inv_mem hU) a b).choose_spec.choose_spec.choose_spec
  have hspec' : U.1ᴴ * hermPauli a b * U.1 =
      (signVal ((inv_mem hU) a b).choose : ℂ) •
        hermPauli (cliffordPauliEquiv (inv_mem hU) (a, b)).1
          (cliffordPauliEquiv (inv_mem hU) (a, b)).2 := by
    have hUinv : (U⁻¹ : Gate n).1 = U.1ᴴ := rfl
    simpa only [hUinv, conjTranspose_conjTranspose] using hspec
  rw [pauliExpect_actGate, hspec', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_pureState_mul_hermPauli_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    abs_mul, abs_signVal, one_mul]

/-! ### Pure stabilizer states and Choi states -/

/-- A normalized `n`-qubit pure state is a **stabilizer state** (`|ψ⟩ ∈ Stab_n`) iff it equals
`e^{iθ} C |0^n⟩` for some Clifford unitary `C ∈ CliffordGroup n` and global phase `‖c‖ = 1`. -/
def IsStabilizerState {n : ℕ} (ψ : PureState n) : Prop :=
  ∃ C ∈ CliffordGroup n, ∃ c : ℂ, ‖c‖ = 1 ∧ ψ.vec = c • unitaryEquiv C (ket (fun _ => false))

theorem isStabilizerState_iff {n : ℕ} (ψ : PureState n) :
    IsStabilizerState ψ ↔
      ∃ C ∈ CliffordGroup n, ∃ c : ℂ, ‖c‖ = 1 ∧
        ψ.vec = c • unitaryEquiv C (ket (fun _ => false)) := Iff.rfl

theorem isStabilizerState_zeroState (n : ℕ) : IsStabilizerState (zeroState n) :=
  ⟨1, one_mem _, 1, norm_one, by simp [zeroState, ketState]⟩

theorem isStabilizerState_actGate_clifford {n : ℕ} {C : Gate n} (hC : C ∈ CliffordGroup n)
    {ψ : PureState n} (hψ : IsStabilizerState ψ) :
    IsStabilizerState (actGate C ψ) := by
  rcases hψ with ⟨D, hD, c, hc, hvec⟩
  refine ⟨C * D, mul_mem hC hD, c, hc, ?_⟩
  rw [actGate_vec, hvec, map_smul, unitaryEquiv_mul]

theorem isStabilizerState_actGate_clifford_iff {n : ℕ} {C : Gate n} (hC : C ∈ CliffordGroup n)
    (ψ : PureState n) :
    IsStabilizerState (actGate C ψ) ↔ IsStabilizerState ψ := by
  refine ⟨fun h => ?_, isStabilizerState_actGate_clifford hC⟩
  have h' := isStabilizerState_actGate_clifford (inv_mem hC) h
  rwa [← actGate_mul, inv_mul_cancel, actGate_one] at h'

theorem isStabilizerState_tensorState {n m : ℕ} {ψ : PureState n} {φ : PureState m}
    (hψ : IsStabilizerState ψ) (hφ : IsStabilizerState φ) :
    IsStabilizerState (tensorState ψ φ) := by
  rcases hψ with ⟨C₁, hC₁, c₁, hc₁, hv₁⟩
  rcases hφ with ⟨C₂, hC₂, c₂, hc₂, hv₂⟩
  refine ⟨tensorGate C₁ C₂, tensorGate_mem_cliffordGroup hC₁ hC₂, c₁ * c₂, by
    rw [norm_mul, hc₁, hc₂, mul_one], ?_⟩
  have hket : tensorVec (ket (fun _ : Fin n => false)) (ket (fun _ : Fin m => false)) =
      ket (fun _ : Fin (n + m) => false) := by
    ext x
    simp only [tensorVec_apply, ket_apply]
    have hiff : (x = fun _ => false) ↔
        (fstBits x = (fun _ => false) ∧ sndBits x = (fun _ => false)) := by
      constructor
      · intro hx; subst hx; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [← append_fstBits_sndBits x, h1, h2]
        funext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
    rw [if_congr hiff rfl rfl]
    by_cases h1 : fstBits x = fun _ => false <;> by_cases h2 : sndBits x = fun _ => false <;>
      simp [h1, h2]
  ext y
  have hact := congrArg (fun v : Qubits (n + m) => v.ofLp y)
    (congrArg PureState.vec (actGate_tensor C₁ C₂ (zeroState n) (zeroState m)))
  simp only [tensorState_vec, tensorVec_apply, hv₁, hv₂, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  simp only [actGate_vec, tensorState_vec, zeroState, ketState] at hact
  rw [hket] at hact
  rw [hact]
  simp only [tensorVec_apply]
  ring

theorem isStabilizerState_smulPhase {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1) {ψ : PureState n}
    (hψ : IsStabilizerState ψ) :
    IsStabilizerState (smulPhase c hc ψ) := by
  rcases hψ with ⟨C, hC, d, hd, hvec⟩
  refine ⟨C, hC, c * d, by rw [norm_mul, hc, hd, mul_one], ?_⟩
  simp [smulPhase_vec, hvec, smul_smul]

/-- The maximally entangled state `|Φ⁺⟩ = 2^{-n/2} ∑_x |x⟩ ⊗ |x⟩` on `n + n` qubits, built from
`Cslib.Quantum.maxEntangled`. -/
noncomputable def maxEntangledState (n : ℕ) : PureState (n + n) :=
  ⟨WithLp.toLp 2 fun x => (maxEntangled (Fin n → Bool)).ofLp (fstBits x, sndBits x), by
    have hnorm : ‖(WithLp.toLp 2 fun x : Fin (n + n) → Bool =>
        (maxEntangled (Fin n → Bool)).ofLp (fstBits x, sndBits x))‖ ^ 2 =
        ‖maxEntangled (Fin n → Bool)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (Fin.appendEquiv n n).symm
        (fun x : Fin (n + n) → Bool =>
          ‖(maxEntangled (Fin n → Bool)).ofLp (fstBits x, sndBits x)‖ ^ 2)
        (fun p : (Fin n → Bool) × (Fin n → Bool) =>
          ‖(maxEntangled (Fin n → Bool)).ofLp p‖ ^ 2)
        fun _ => rfl
    rw [norm_maxEntangled, one_pow] at hnorm
    have hnn : 0 ≤ ‖(WithLp.toLp 2 fun x : Fin (n + n) → Bool =>
        (maxEntangled (Fin n → Bool)).ofLp (fstBits x, sndBits x))‖ := norm_nonneg _
    nlinarith⟩

theorem maxEntangledState_apply (n : ℕ) (x : Fin (n + n) → Bool) :
    (maxEntangledState n).vec.ofLp x =
      (maxEntangled (Fin n → Bool)).ofLp (fstBits x, sndBits x) := by rfl

/-- The Choi state `|Φ_U⟩ = (U ⊗ I_{2^n}) |Φ⁺⟩` of an `n`-qubit unitary `U`. -/
noncomputable def choiState {n : ℕ} (U : Gate n) : PureState (n + n) :=
  actGate (tensorGate U (1 : Gate n)) (maxEntangledState n)

theorem choiState_eq_actGate {n : ℕ} (U : Gate n) :
    choiState U = actGate (tensorGate U (1 : Gate n)) (maxEntangledState n) := by rfl

theorem pauliExpect_maxEntangled_tensor_mul {n : ℕ} (U : Gate n) (a b c d : Fin n → Bool) :
    (pureState (choiState U).vec * hermPauli (Fin.append a c) (Fin.append b d)).trace =
      (signVal (c ⬝ᵥ d) : ℂ) *
        (U.1ᴴ * hermPauli a b * U.1 * hermPauli c d).trace / (2 ^ n : ℂ) := by
  let A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1ᴴ * hermPauli a b * U.1
  let B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hermPauli c d
  have h1 : (pureState (choiState U).vec * hermPauli (Fin.append a c) (Fin.append b d)).trace =
      star (maxEntangled (Fin n → Bool)).ofLp ⬝ᵥ
        ((A ⊗ₖ B) *ᵥ (maxEntangled (Fin n → Bool)).ofLp) := by
    rw [choiState, trace_pureState_mul_eq_inner]
    have hact : (actGate (tensorGate U 1) (maxEntangledState n)).vec.ofLp =
        (tensorGate U (1 : Gate n)).1 *ᵥ (maxEntangledState n).vec.ofLp := rfl
    rw [hact, mulVec_mulVec, dotProduct_mulVec]
    have hvec : star ((tensorGate U (1 : Gate n)).1 *ᵥ (maxEntangledState n).vec.ofLp) =
        star (maxEntangledState n).vec.ofLp ᵥ* (tensorGate U (1 : Gate n)).1ᴴ := by
      ext x
      simp only [Pi.star_apply, mulVec, vecMul, dotProduct, conjTranspose_apply, star_sum,
        star_mul']
      refine Finset.sum_congr rfl fun y _ => mul_comm _ _
    have hM : (tensorGate U (1 : Gate n)).1ᴴ * hermPauli (Fin.append a c) (Fin.append b d) *
        (tensorGate U (1 : Gate n)).1 = tensorMat A B := by
      rw [tensorGate_coe, tensorMat_conjTranspose, hermPauli_append, tensorMat_mul, tensorMat_mul,
        OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hvec, vecMul_vecMul, ← dotProduct_mulVec, ← Matrix.mul_assoc, hM]
    simp only [dotProduct, mulVec, Pi.star_apply, tensorMat_apply, maxEntangledState,
      WithLp.ofLp_toLp]
    refine Fintype.sum_equiv (Fin.appendEquiv n n).symm
      (fun y : Fin (n + n) → Bool =>
        star ((maxEntangled (Fin n → Bool)).ofLp (fstBits y, sndBits y)) *
          ∑ x : Fin (n + n) → Bool,
            A (fstBits y) (fstBits x) * B (sndBits y) (sndBits x) *
              (maxEntangled (Fin n → Bool)).ofLp (fstBits x, sndBits x))
      (fun p : (Fin n → Bool) × (Fin n → Bool) =>
        star ((maxEntangled (Fin n → Bool)).ofLp p) *
          ∑ q : (Fin n → Bool) × (Fin n → Bool),
            (A ⊗ₖ B) p q * (maxEntangled (Fin n → Bool)).ofLp q)
      fun y => ?_
    congr 1
    exact Fintype.sum_equiv (Fin.appendEquiv n n).symm
      (fun x : Fin (n + n) → Bool =>
        A (fstBits y) (fstBits x) * B (sndBits y) (sndBits x) *
          (maxEntangled (Fin n → Bool)).ofLp (fstBits x, sndBits x))
      (fun q : (Fin n → Bool) × (Fin n → Bool) =>
        (A ⊗ₖ B) (fstBits y, sndBits y) q * (maxEntangled (Fin n → Bool)).ofLp q)
      fun _ => rfl
  rw [h1, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace]
  have htr : (Aᵀ * B).trace = (signVal (c ⬝ᵥ d) : ℂ) * (A * B).trace := by
    rw [← Matrix.trace_transpose, transpose_mul, transpose_transpose, hermPauli_transpose,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]
  rw [htr]
  simp [A, B]

/-! ### Standard Clifford and non-Clifford gates -/

/-- Single-qubit phase gate `S = diag(1, i)`. -/
noncomputable def phaseS : Gate 1 :=
  ⟨Matrix.of fun y x => if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.I else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.I else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.I else 1) else 0) *
            star (if x 0 = b then (if b then Complex.I else 1) else 0) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp⟩

@[simp] theorem phaseS_apply (y x : Fin 1 → Bool) :
    (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by rfl

/-- Single-qubit diagonal phase gate `diag(1, e^{i θ})`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0, by
    have hnorm : Complex.exp (Complex.I * θ) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.exp (Complex.I * θ) else 1) else 0) *
            star (if x 0 = b then (if b then Complex.exp (Complex.I * θ) else 1) else 0) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [hnorm]⟩

@[simp] theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by rfl

/-- Single-qubit `√T = diag(1, e^{i π / 8})` gate from `main.tex:519`. -/
noncomputable def sqrtTGate : Gate 1 := phaseGate (Real.pi / 8)

theorem sqrtTGate_eq_phaseGate : sqrtTGate = phaseGate (Real.pi / 8) := by rfl

theorem phaseGate_pi_div_four : phaseGate (Real.pi / 4) = Gate.phaseT := by
  apply Subtype.ext; ext y x; simp [phaseGate_apply, Gate.phaseT_apply]

/-- Single-qubit state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def plusState : PureState 1 :=
  actGate Gate.hadamard (zeroState 1)

theorem plusState_eq_actGate : plusState = actGate Gate.hadamard (zeroState 1) := by rfl

/-- Single-qubit equatorial phase state `|φ_θ⟩ = (|0⟩ + e^{i θ} |1⟩) / √2`. -/
noncomputable def equatorialState (θ : ℝ) : PureState 1 :=
  actGate (phaseGate θ) plusState

theorem equatorialState_eq_actGate (θ : ℝ) :
    equatorialState θ = actGate (phaseGate θ) plusState := by rfl

/-- Three-qubit double-controlled-`Z` gate `CCZ = diag(1, 1, 1, 1, 1, 1, 1, -1)`. -/
noncomputable def cczGate : Gate 3 :=
  ⟨Matrix.diagonal fun x : Fin 3 → Bool => if x 0 && x 1 && x 2 then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y (fun z _ hz => by rw [ite_eq_right hz.symm, zero_mul]) (by simp)]
    rw [ite_eq_left rfl]
    by_cases h : y = x
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases y 0 <;> cases y 1 <;> cases y 2 <;> simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero, mul_zero]⟩

@[simp] theorem cczGate_apply (y x : Fin 3 → Bool) :
    (cczGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = x
  · subst h; simp [cczGate]
  · simp [cczGate, h]

/-- Three-qubit double-controlled phase gate `CCR_z(θ) = diag(1, …, 1, e^{i θ})`. -/
noncomputable def ccRzGate (θ : ℝ) : Gate 3 :=
  ⟨Matrix.diagonal fun x : Fin 3 → Bool =>
      if x 0 && x 1 && x 2 then Complex.exp (Complex.I * θ) else 1, by
    have hnorm : Complex.exp (Complex.I * θ) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y (fun z _ hz => by rw [ite_eq_right hz.symm, zero_mul]) (by simp)]
    rw [ite_eq_left rfl]
    by_cases h : y = x
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [hnorm]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero, mul_zero]⟩

@[simp] theorem ccRzGate_apply (θ : ℝ) (y x : Fin 3 → Bool) :
    (ccRzGate θ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  by_cases h : y = x
  · subst h; simp [ccRzGate]
  · simp [ccRzGate, h]

theorem ccRzGate_pi : ccRzGate Real.pi = cczGate := by
  apply Subtype.ext; ext y x
  simp only [ccRzGate_apply, cczGate_apply]
  have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [hpi]

/-! ### Elementary Clifford generators: `H`, `S`, `CNOT`, and `place` -/

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) (fun z => by
    congr 1; funext i; rw [Fin.eq_zero i]; rfl), Fintype.sum_bool, add_comm]

private theorem hermPauli_fin1_apply (a b y x : Fin 1 → Bool) :
    hermPauli a b y x =
      if x 0 = (y 0 ^^ a 0) then
        Complex.I ^ (if a 0 && b 0 then 1 else 0) * (signVal (b 0 && x 0) : ℂ)
      else 0 := by
  rw [hermPauli_apply]
  have hiff : (x = y + a) ↔ x 0 = (y 0 ^^ a 0) :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
  have hcnt : bitOverlapCount a b = if a 0 && b 0 then 1 else 0 := by
    rw [bitOverlapCount, Finset.card_filter, Fin.sum_univ_one]
  have hdot : b ⬝ᵥ x = (b 0 && x 0) := by
    simp [dotProduct, bool_mul_eq]
  rw [if_congr hiff rfl rfl, hcnt, hdot]

theorem hadamard_mem_cliffordGroup : Gate.hadamard ∈ CliffordGroup 1 := by
  intro a b
  refine ⟨a 0 && b 0, b, a, ?_⟩
  ext y x
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hH : ∀ u v : Fin 1 → Bool,
      Gate.hadamard.1 u v = (if u 0 && v 0 then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) :=
    Gate.hadamard_apply
  have hHh : ∀ u v : Fin 1 → Bool,
      Gate.hadamard.1ᴴ u v = (if v 0 && u 0 then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
    intro u v; rw [conjTranspose_apply, hH]
    cases u 0 <;> cases v 0 <;> simp [Complex.conj_ofReal]
  simp only [Matrix.mul_apply, sum_fin1_bool, hH, hHh, hermPauli_fin1_apply, Matrix.smul_apply,
    smul_eq_mul]
  cases ha : a 0 <;> cases hb : b 0 <;> cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [Bool.and_false, Bool.and_true,
      Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg, pow_zero, pow_one,
      mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
      Complex.ofReal_inv] <;>
    ring_nf <;> norm_num [inv_pow, h2] <;> ring

theorem phaseS_mem_cliffordGroup : phaseS ∈ CliffordGroup 1 := by
  intro a b
  refine ⟨a 0 && b 0, a, a + b, ?_⟩
  ext y x
  have hS : ∀ u v : Fin 1 → Bool,
      phaseS.1 u v = if u 0 = v 0 then (if v 0 then Complex.I else 1) else 0 := phaseS_apply
  have hSh : ∀ u v : Fin 1 → Bool,
      phaseS.1ᴴ u v = if v 0 = u 0 then (if u 0 then -Complex.I else 1) else 0 := by
    intro u v; rw [conjTranspose_apply, hS]
    cases u 0 <;> cases v 0 <;> simp
  simp only [Matrix.mul_apply, sum_fin1_bool, hS, hSh, hermPauli_fin1_apply, Matrix.smul_apply,
    smul_eq_mul, Pi.add_apply, bool_add_eq]
  rcases Bool.eq_false_or_eq_true (a 0) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (b 0) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (y 0) with hy | hy <;>
    rcases Bool.eq_false_or_eq_true (x 0) with hx | hx <;>
    simp [ha, hb, hy, hx, Complex.I_mul_I]

theorem cnot_mem_cliffordGroup : Gate.cnot ∈ CliffordGroup 2 := by
  intro a b
  let a' : Fin 2 → Bool := fun i => if i = 0 then a 0 else a 1 ^^ a 0
  let b' : Fin 2 → Bool := fun i => if i = 0 then b 0 ^^ b 1 else b 1
  refine ⟨a 0 && b 1 && (a 1 ^^ !b 0), a', b', ?_⟩
  ext y x
  have hC : ∀ u v : Fin 2 → Bool,
      Gate.cnot.1 u v = if u = Function.update v 1 (v 1 ^^ v 0) then 1 else 0 :=
    Gate.cnot_apply
  have hCh : ∀ u v : Fin 2 → Bool,
      Gate.cnot.1ᴴ u v = if v = Function.update u 1 (u 1 ^^ u 0) then 1 else 0 := by
    intro u v; rw [conjTranspose_apply, hC]; split_ifs <;> simp
  let fx : Fin 2 → Bool := Function.update x 1 (x 1 ^^ x 0)
  let fy : Fin 2 → Bool := Function.update y 1 (y 1 ^^ y 0)
  have hfinv : ∀ u : Fin 2 → Bool, Function.update (Function.update u 1 (u 1 ^^ u 0)) 1
      ((Function.update u 1 (u 1 ^^ u 0)) 1 ^^ (Function.update u 1 (u 1 ^^ u 0)) 0) = u := by
    intro u; funext i; fin_cases i <;> simp [Function.update]
  rw [Matrix.mul_apply, Finset.sum_eq_single fx (fun w _ hw => by
    rw [hCh, ite_eq_right (fun heq => hw (by rw [← hfinv w, ← heq])), mul_zero]) (by simp)]
  rw [hCh, ite_eq_left (hfinv x).symm, mul_one, Matrix.mul_apply,
    Finset.sum_eq_single fy (fun w _ hw => by
      rw [hC, ite_eq_right (fun heq => hw (by
        have hfy : fy = Function.update y 1 (y 1 ^^ y 0) := rfl
        rw [hfy, heq, hfinv])), zero_mul]) (by simp)]
  rw [hC, ite_eq_left (hfinv y).symm, one_mul, Matrix.smul_apply, smul_eq_mul,
    hermPauli_apply, hermPauli_apply]
  have heq2 : ∀ u v : Fin 2 → Bool, (u = v) ↔ u 0 = v 0 ∧ u 1 = v 1 := fun u v =>
    ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => by
      funext i; fin_cases i <;> assumption⟩
  rw [if_congr (heq2 _ _) rfl rfl, if_congr (heq2 _ _) rfl rfl]
  simp only [Pi.add_apply, bool_add_eq, fx, fy, a', b', Function.update, bitOverlapCount,
    Finset.card_filter, Fin.sum_univ_two, dotProduct, bool_mul_eq, Fin.isValue]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;>
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [pow_succ, Complex.I_mul_I]

theorem castGate_mem_cliffordGroup {n m : ℕ} (h : n = m) {U : Gate n}
    (hU : U ∈ CliffordGroup n) :
    castGate h U ∈ CliffordGroup m := by
  subst h
  have hcg : castGate rfl U = U := by apply Subtype.ext; ext y x; rfl
  rwa [hcg]

/-- Placing a `k`-qubit Clifford gate on wires `A : Fin k ↪ Fin n` yields an `n`-qubit Clifford
gate. -/
theorem place_mem_cliffordGroup {k n : ℕ} (A : Fin k ↪ Fin n) {U : Gate k}
    (hU : U ∈ CliffordGroup k) :
    place A U ∈ CliffordGroup n := by
  have hle : k ≤ n := by
    have := Fintype.card_le_of_injective A A.injective
    simpa using this
  let eCompl : {j : Fin n // ¬∃ i, A i = j} ≃ Fin (n - k) := by
    classical
    have hcard : Fintype.card {j : Fin n // ¬∃ i, A i = j} = n - k := by
      have hsum : Fintype.card {j : Fin n // ∃ i, A i = j} +
          Fintype.card {j : Fin n // ¬∃ i, A i = j} = Fintype.card (Fin n) := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.sumCompl _)
      have h1 : Fintype.card {j : Fin n // ∃ i, A i = j} = k := by
        convert (Fintype.card_congr (Equiv.ofInjective A A.injective).symm).trans
          (Fintype.card_fin k)
        exact Iff.rfl
      rw [h1, Fintype.card_fin] at hsum
      omega
    exact Fintype.equivFinOfCardEq hcard
  let hkn : k + (n - k) = n := Nat.add_sub_of_le hle
  let σ : Equiv.Perm (Fin n) :=
    ((Equiv.sumCompl (fun j : Fin n => ∃ i, A i = j)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective A A.injective).symm eCompl)).trans
      (finSumFinEquiv.trans (finCongr hkn))
  have hconj : place A U =
      (wirePermGate σ)⁻¹ * castGate hkn (tensorGate U (1 : Gate (n - k))) * wirePermGate σ := by
    apply Subtype.ext
    ext y x
    have hW : ∀ u v : Fin n → Bool,
        (wirePermGate σ).1 u v = if u = v ∘ σ.symm then 1 else 0 := fun u v => by
      rw [wirePermGate, Gate.ofPerm_apply]; rfl
    have hWinv : ∀ u v : Fin n → Bool,
        (wirePermGate σ)⁻¹.1 u v = if v = u ∘ σ.symm then 1 else 0 := fun u v => by
      change (wirePermGate σ).1ᴴ u v = _
      rw [conjTranspose_apply, hW]; split_ifs <;> simp
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (x ∘ σ.symm) (fun w _ hw => by
      rw [hW, ite_eq_right (fun heq => hw heq), mul_zero]) (by simp)]
    rw [hW, ite_eq_left rfl, mul_one]
    rw [Finset.sum_eq_single (y ∘ σ.symm) (fun w _ hw => by
      rw [hWinv, ite_eq_right (fun heq => hw heq), zero_mul]) (by simp)]
    rw [hWinv, ite_eq_left rfl, one_mul, place_apply]
    change _ = (tensorGate U (1 : Gate (n - k))).1
        ((y ∘ σ.symm) ∘ Fin.cast hkn) ((x ∘ σ.symm) ∘ Fin.cast hkn)
    rw [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply]
    have hσ_left : ∀ i : Fin k, σ.symm (Fin.cast hkn (Fin.castAdd (n - k) i)) = A i := by
      intro i
      change (Equiv.sumCompl (fun j : Fin n => ∃ i, A i = j))
        (((Equiv.ofInjective A A.injective).symm.sumCongr eCompl).symm
          (finSumFinEquiv.symm (Fin.castAdd (n - k) i))) = A i
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    have hσ_right : ∀ t : Fin (n - k),
        σ.symm (Fin.cast hkn (Fin.natAdd k t)) = (eCompl.symm t).1 := by
      intro t
      change (Equiv.sumCompl (fun j : Fin n => ∃ i, A i = j))
        (((Equiv.ofInjective A A.injective).symm.sumCongr eCompl).symm
          (finSumFinEquiv.symm (Fin.natAdd k t))) = (eCompl.symm t).1
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    have hfst : ∀ u : Fin n → Bool, fstBits ((u ∘ σ.symm) ∘ Fin.cast hkn) = u ∘ A := by
      intro u; funext i
      simp only [fstBits_apply, Function.comp_apply, hσ_left]
    have hsnd : (sndBits ((y ∘ σ.symm) ∘ Fin.cast hkn) = sndBits ((x ∘ σ.symm) ∘ Fin.cast hkn)) ↔
        (∀ j, (¬∃ i, A i = j) → y j = x j) := by
      constructor
      · intro h j hj
        have hi := congrFun h (eCompl ⟨j, hj⟩)
        simp only [sndBits_apply, Function.comp_apply, hσ_right, Equiv.symm_apply_apply] at hi
        exact hi
      · intro h; funext t
        simp only [sndBits_apply, Function.comp_apply, hσ_right]
        exact h (eCompl.symm t).1 (eCompl.symm t).2
    rw [hfst y, hfst x, if_congr hsnd rfl rfl]
    split_ifs <;> simp
  rw [hconj]
  exact mul_mem
    (mul_mem (inv_mem (wirePermGate_mem_cliffordGroup σ))
      (castGate_mem_cliffordGroup hkn (tensorGate_mem_cliffordGroup hU (one_mem _))))
    (wirePermGate_mem_cliffordGroup σ)

end Papers.arxiv_2409_06659
