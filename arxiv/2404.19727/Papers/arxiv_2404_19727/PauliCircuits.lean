module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2404_19727.Asymptotics

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Commutative Circuits with Pauli-Z Rotations (Section 3.1 and Section 4 `t = 1`)

Formalization of Section 3 (`sec_CommC`), Section 3.1 (`sec:ProbRepCC`), Proposition 3
(`prop:FEapproxComm`), and the `t = 1` exact formulas of Section 4 (`sec:calculations`) in
*Expressiveness of Commutative Quantum Circuits: A Probabilistic Approach* (`arXiv:2404.19727`):

- Equal-superposition initial state `|+⟩^{⊗ n}` (`plusState`) and Pauli-`Z` tensor-product
  Hamiltonians (`pauliZHamiltonian`, built directly from `Cslib.Quantum.pauliZ`).
- Commutative Pauli-`Z` circuit structure (`PauliZCircuit`), binary architecture matrix `A`
  (`PauliZCircuit.archMatrix`), and Sylvester Hadamard matrix `H_{2^n}` (`sylvesterHadamard`,
  verified to satisfy `Matrix.IsHadamard`).
- **Proposition 1** (`prop_KUA`): columns of `K` are orthogonal columns of `H_{2^n}`, `rank(K) = N`,
  and `K = 1 - 2 (U A)_{mod 2}`.
- **Theorem 3** (`thm_distK`): `K` is uniformly distributed on `Ω = 1 - 2 row_{ℤ₂}(A)` of size
  `2^r`, with marginals `P(K^{(j)} = ±1) = 1/2`, `𝔼[K] = 0`, and `Var(K) = I_N`.
- **Proposition 2** (`prop_relate2A`): `lat(W) = span_ℤ(Ω - 1) = span_ℤ(2 row_{ℤ₂}(A))`.
- **Proposition 3** (`prop:FEapproxComm`): `ℱ̃_U(t) = V_U / (4πt)^{N/2}`,
  `ℰ̃_U(t) = (4πt)^{N/2} ℱ_Haar(t) / V_U`, and unconditional asymptotic error bounds.
- Section 4 `t = 1` identities: `ℱ_U(1) = 2^{-r}` and `ℰ_U(1) = 2^{r - n}`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix

/-! ### 1. Initial State `|+⟩^{⊗ n}`, Pauli-`Z` Hamiltonians, and Sylvester Hadamard Matrix -/

/-- The equal-superposition `n`-qubit state `|+⟩^{⊗ n}` with amplitude `2^{-n/2}` on every
computational basis vector `x ∈ {0, 1}^n` (Section 3 of `arXiv:2404.19727`). -/
noncomputable def plusState (n : ℕ) : EuclideanSpace ℂ (QubitBasis n) :=
  WithLp.toLp 2 (fun _ : QubitBasis n ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ))

/-- Point evaluation of `plusState n`. -/
theorem plusState_apply (n : ℕ) (x : QubitBasis n) :
    (plusState n).ofLp x = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- Unit-norm property `‖|+⟩^{⊗ n}‖ = 1`. -/
theorem plusState_norm (n : ℕ) : ‖plusState n‖ = 1 := by
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : QubitBasis n, ‖(plusState n).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
      rw [plusState_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (plusState n)]

/-- Uniform basis-state probability weight `|⟨+^{⊗ n} | x⟩|^2 = 2^{-n}`. -/
theorem plusState_basisWeight (n : ℕ) (x : QubitBasis n) :
    ‖(plusState n).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [plusState_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]

/-- Single-qubit operator `O_m` acting as `Cslib.Quantum.pauliZ` if `m ∈ Q` and `I_2` otherwise
(Equation `def_Ojm` of `arXiv:2404.19727`). -/
noncomputable def singleQubitOp {n : ℕ} (Q : Finset (Fin n)) (m : Fin n) : Matrix Bool Bool ℂ :=
  if m ∈ Q then Cslib.Quantum.pauliZ else 1

/-- Matrix characterization of `singleQubitOp`. -/
theorem singleQubitOp_eq {n : ℕ} (Q : Finset (Fin n)) (m : Fin n) :
    singleQubitOp Q m = if m ∈ Q then Cslib.Quantum.pauliZ else 1 := by rfl

/-- Multi-qubit Pauli-`Z` tensor-product Hamiltonian `H_Q = ⨂_{m=1}^n O_m` acting on qubit subset
`Q ⊆ Fin n` (Equation `def_HPauli` of `arXiv:2404.19727`), built from `Cslib.Quantum.pauliZ`. -/
noncomputable def pauliZHamiltonian {n : ℕ} (Q : Finset (Fin n)) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.of fun x y ↦ ∏ m : Fin n, singleQubitOp Q m (x m) (y m)

/-- Diagonalization identity showing `pauliZHamiltonian Q` is diagonal in the computational basis
with integer eigenvalues `∏_{m ∈ Q} (-1)^{x_m} ∈ {-1, 1}`. -/
theorem pauliZHamiltonian_eq_diagonal {n : ℕ} (Q : Finset (Fin n)) :
    pauliZHamiltonian Q =
      Matrix.diagonal fun x : QubitBasis n ↦
        ((∏ m ∈ Q, if x m then (-1 : ℤ) else 1 : ℤ) : ℂ) := by
  ext x y
  simp only [pauliZHamiltonian, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Int.cast_prod]
    rw [← Finset.prod_subset (Finset.subset_univ Q)]
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      simp only [singleQubitOp, hm, ↓reduceIte, Cslib.Quantum.pauliZ_apply]
      cases x m <;> simp
    · intro m _ hm
      simp [singleQubitOp, hm]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ m : Fin n, x m ≠ y m := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨m₀, hm₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    simp only [singleQubitOp]
    split_ifs
    · rw [Cslib.Quantum.pauliZ_apply]
      simp [hm₀]
    · simp [hm₀]

/-- The `2^n × n` binary matrix `U` whose rows enumerate all binary `n`-tuples in `(ZMod 2)^n`
(Proposition 1, `prop_KUA` of `arXiv:2404.19727`). -/
def binaryTupleMatrix (n : ℕ) : Matrix (QubitBasis n) (Fin n) (ZMod 2) :=
  Matrix.of fun x m ↦ if x m then 1 else 0

/-- Entrywise formula for `binaryTupleMatrix`. -/
theorem binaryTupleMatrix_apply (n : ℕ) (x : QubitBasis n) (m : Fin n) :
    binaryTupleMatrix n x m = if x m then 1 else 0 := by
  rfl

/-- The Sylvester Hadamard matrix `H_{2^n} = H_2^{⊗ n}` of order `2^n` indexed by `QubitBasis n`,
with entry `(H_{2^n})_{x, y} = ∏_m (-1)^{x_m ∧ y_m}` (Proposition 1 of `arXiv:2404.19727`). -/
def sylvesterHadamard (n : ℕ) : Matrix (QubitBasis n) (QubitBasis n) ℤ :=
  Matrix.of fun x y ↦ ∏ m : Fin n, if x m && y m then (-1 : ℤ) else 1

/-- Entrywise formula for `sylvesterHadamard`. -/
theorem sylvesterHadamard_apply (n : ℕ) (x y : QubitBasis n) :
    sylvesterHadamard n x y = ∏ m : Fin n, if x m && y m then (-1 : ℤ) else 1 := by
  rfl

/-- The all-`false` row of `H_{2^n}` consists exclusively of `1`s. -/
theorem sylvesterHadamard_first_row (n : ℕ) (y : QubitBasis n) :
    sylvesterHadamard n (fun _ ↦ false) y = 1 := by
  simp [sylvesterHadamard]

/-- The all-`false` column of `H_{2^n}` consists exclusively of `1`s. -/
theorem sylvesterHadamard_first_col (n : ℕ) (x : QubitBasis n) :
    sylvesterHadamard n x (fun _ ↦ false) = 1 := by
  simp [sylvesterHadamard]

/-- Every entry of `sylvesterHadamard n` lies in `{-1, 1}`. -/
theorem sylvesterHadamard_entry_eq_one_or_neg_one (n : ℕ) (x y : QubitBasis n) :
    sylvesterHadamard n x y = 1 ∨ sylvesterHadamard n x y = -1 := by
  rw [sylvesterHadamard_apply]
  have hprod : ∀ s : Finset (Fin n),
      (∏ m ∈ s, if x m && y m then (-1 : ℤ) else 1) = 1 ∨
      (∏ m ∈ s, if x m && y m then (-1 : ℤ) else 1) = -1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => left; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with h | h <;> rw [h] <;> cases x a && y a <;> simp
  exact hprod Finset.univ

/-- Symmetry of the Sylvester Hadamard matrix: `H_{2^n}ᵀ = H_{2^n}`. -/
theorem sylvesterHadamard_transpose (n : ℕ) :
    (sylvesterHadamard n)ᵀ = sylvesterHadamard n := by
  ext x y
  simp only [Matrix.transpose_apply, sylvesterHadamard_apply, Bool.and_comm]

/-- Orthogonality of the rows (and columns) of `sylvesterHadamard n`:
`H_{2^n} * H_{2^n}ᵀ = 2^n • I_{2^n}`. -/
theorem sylvesterHadamard_mul_transpose (n : ℕ) :
    sylvesterHadamard n * (sylvesterHadamard n)ᵀ = ((2 ^ n : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sylvesterHadamard_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hterm : ∀ y : QubitBasis n,
      (∏ m : Fin n, if x m && y m then (-1 : ℤ) else 1) *
        (∏ m : Fin n, if z m && y m then (-1 : ℤ) else 1) =
      ∏ m : Fin n, if (xor (x m) (z m)) && y m then (-1 : ℤ) else 1 := by
    intro y
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    cases x m <;> cases z m <;> cases y m <;> decide
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (m : Fin n) (b : Bool) ↦
    if (xor (x m) (z m)) && b then (-1 : ℤ) else 1]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, Bool.xor_self, Bool.false_and, Finset.sum_const,
      Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Finset.prod_const,
      Fintype.card_fin]
    norm_cast
  · simp only [hxz, ↓reduceIte]
    have hex : ∃ m : Fin n, x m ≠ z m := by
      by_contra hall
      push Not at hall
      exact hxz (funext hall)
    obtain ⟨m₀, hm₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    have hxor : xor (x m₀) (z m₀) = true := by
      cases hx : x m₀ <;> cases hz : z m₀ <;> simp_all
    rw [hxor]
    decide

/-- `sylvesterHadamard n` is a Hadamard matrix in the sense of Mathlib's `Matrix.IsHadamard`. -/
theorem sylvesterHadamard_isHadamard (n : ℕ) : (sylvesterHadamard n).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_ ?_
  · rw [Unitary.mem_iff]
    rcases sylvesterHadamard_entry_eq_one_or_neg_one n i j with h | h <;> simp [h]
  · rw [Matrix.conjTranspose_eq_transpose_of_trivial, sylvesterHadamard_mul_transpose]
    congr 1
    simp
  · rw [isRegular_iff_ne_zero]
    simp

/-- Exact determinant magnitude `|det(H_{2^n})| = (2^n)^(2^(n - 1))` of the Sylvester Hadamard
matrix (Section 3.2 of `arXiv:2404.19727`). -/
theorem sylvesterHadamard_abs_det (n : ℕ) :
    (sylvesterHadamard n).det.natAbs = (2 ^ n) ^ (2 ^ (n - 1)) := by
  by_cases hn : n = 0
  · subst hn
    have hdet : (sylvesterHadamard 0).det = 1 := by
      have h1 : sylvesterHadamard 0 = 1 := by
        ext x y
        have hxy : x = y := funext fun i ↦ Fin.elim0 i
        subst hxy
        simp [sylvesterHadamard]
      rw [h1, Matrix.det_one]
    rw [hdet]
    simp
  · have hmul := (sylvesterHadamard_isHadamard n).det_mul_star_det
    simp only [star_trivial, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hmul
    have hsq_int : (sylvesterHadamard n).det ^ 2 = ((2 ^ n : ℤ) ^ (2 ^ (n - 1))) ^ 2 := by
      rw [sq, hmul, ← pow_mul]
      congr 1
      have h2 : 2 ^ (n - 1) * 2 = 2 ^ n := by
        cases n with
        | zero => exact absurd rfl hn
        | succ m => simp [pow_succ]
      rw [h2]
    have hnat : ((sylvesterHadamard n).det.natAbs) ^ 2 = ((2 ^ n) ^ (2 ^ (n - 1))) ^ 2 := by
      have h1 : (((sylvesterHadamard n).det.natAbs : ℤ) ^ 2) = (sylvesterHadamard n).det ^ 2 :=
        Int.natAbs_sq _
      have h2 : (((2 ^ n) ^ (2 ^ (n - 1)) : ℕ) : ℤ) ^ 2 = ((2 ^ n : ℤ) ^ (2 ^ (n - 1))) ^ 2 := by
        push_cast; rfl
      exact_mod_cast (h1.trans hsq_int).trans h2.symm
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hnat

/-! ### 2. Pauli-`Z` Commutative Circuit Structure and Proposition 1 (`prop_KUA`) -/

/-- A commutative `n`-qubit quantum circuit composed of `N` distinct non-trivial multi-qubit
Pauli-`Z` rotations `H_j = ⨂_{m ∈ Q_j} Z_m` with initial state `|+⟩^{⊗ n}`
(Section 3, `def_HPauli`, `def_A` of `arXiv:2404.19727`). -/
@[ext]
structure PauliZCircuit (n N : ℕ) where
  /-- Non-empty subset of qubits `Q_j ⊆ Fin n` acted upon by the `j`-th Pauli-`Z` rotation. -/
  qubits : Fin N → Finset (Fin n)
  /-- Every rotation acts on at least one qubit (`Q_j ≠ ∅`). -/
  nonempty : ∀ j : Fin N, (qubits j).Nonempty
  /-- All `N` Hamiltonians (equivalently qubit subsets `Q_j`) are distinct. -/
  injective : Function.Injective qubits

namespace PauliZCircuit

variable {n N : ℕ}

/-- The maximum number of distinct non-empty Pauli-`Z` rotations on `n` qubits is `2^n - 1`. -/
theorem card_le (P : PauliZCircuit n N) : N ≤ 2 ^ n - 1 := by
  let S : Finset (Finset (Fin n)) := Finset.univ.erase ∅
  have hsub : Finset.univ.image P.qubits ⊆ S := by
    intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨j, _, rfl⟩ := hQ
    exact Finset.mem_erase.mpr ⟨(P.nonempty j).ne_empty, Finset.mem_univ _⟩
  have hcard_img : (Finset.univ.image P.qubits).card = N := by
    rw [Finset.card_image_of_injective _ P.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_S : S.card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  calc
    N = (Finset.univ.image P.qubits).card := hcard_img.symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ = 2 ^ n - 1 := hcard_S

/-- Underlying `CommCircuit n N` with Pauli-`Z` eigenvalues `k_x^(j) = ∏_{m ∈ Q_j} (-1)^{x_m}`
and initial state `|+⟩^{⊗ n}`. -/
noncomputable def toCommCircuit (P : PauliZCircuit n N) : CommCircuit n N where
  eigval := fun x j ↦ ∏ m ∈ P.qubits j, if x m then (-1 : ℤ) else 1
  psi0 := plusState n
  psi0_norm := plusState_norm n

/-- Eigenvalue formula for `P.toCommCircuit`. -/
theorem toCommCircuit_eigval (P : PauliZCircuit n N) (x : QubitBasis n) (j : Fin N) :
    P.toCommCircuit.eigval x j = ∏ m ∈ P.qubits j, if x m then (-1 : ℤ) else 1 := by rfl

/-- Record characterization of `P.toCommCircuit`. -/
theorem toCommCircuit_eq (P : PauliZCircuit n N) :
    P.toCommCircuit =
      ⟨fun x j ↦ ∏ m ∈ P.qubits j, if x m then (-1 : ℤ) else 1,
        plusState n, plusState_norm n⟩ := by rfl

/-- Every basis state has uniform probability weight `2^{-n}` in `P.toCommCircuit`. -/
theorem toCommCircuit_basisWeight (P : PauliZCircuit n N) (x : QubitBasis n) :
    P.toCommCircuit.basisWeight x = ((2 : ℝ) ^ n)⁻¹ := by
  rw [P.toCommCircuit.basisWeight_eq]
  exact plusState_basisWeight n x

/-- The `j`-th Hamiltonian of `P.toCommCircuit` equals the tensor-product Pauli-`Z` Hamiltonian
`pauliZHamiltonian (P.qubits j)`. -/
theorem toCommCircuit_hamiltonian (P : PauliZCircuit n N) (j : Fin N) :
    P.toCommCircuit.hamiltonian j = pauliZHamiltonian (P.qubits j) := by
  rw [pauliZHamiltonian_eq_diagonal]
  ext x y
  rw [P.toCommCircuit.hamiltonian_apply, Matrix.diagonal_apply, P.toCommCircuit_eigval]

/-- The `n × N` binary architecture matrix `A ∈ (ZMod 2)^{n × N}` with `A_{m, j} = 1` iff
`m ∈ Q_j` (Equation `def_A` of `arXiv:2404.19727`). -/
def archMatrix (P : PauliZCircuit n N) : Matrix (Fin n) (Fin N) (ZMod 2) :=
  Matrix.of fun m j ↦ if m ∈ P.qubits j then 1 else 0

/-- Entrywise formula for `archMatrix`. -/
theorem archMatrix_apply (P : PauliZCircuit n N) (m : Fin n) (j : Fin N) :
    P.archMatrix m j = if m ∈ P.qubits j then 1 else 0 := by rfl

/-- The `2^n × N` integer eigenvalue matrix `K` with `K_{x, j} = k_x^(j) ∈ {-1, 1}`. -/
noncomputable def eigvalMatrix (P : PauliZCircuit n N) : Matrix (QubitBasis n) (Fin N) ℤ :=
  Matrix.of P.toCommCircuit.eigval

/-- Entrywise formula for `eigvalMatrix`. -/
theorem eigvalMatrix_apply (P : PauliZCircuit n N) (x : QubitBasis n) (j : Fin N) :
    P.eigvalMatrix x j = ∏ m ∈ P.qubits j, if x m then (-1 : ℤ) else 1 := by rfl

/-- The Hadamard column index `y_j ∈ QubitBasis n` corresponding to the qubit subset `Q_j`. -/
def colIndex (P : PauliZCircuit n N) (j : Fin N) : QubitBasis n :=
  fun m ↦ decide (m ∈ P.qubits j)

/-- Entrywise formula for `P.colIndex`. -/
theorem colIndex_apply (P : PauliZCircuit n N) (j : Fin N) (m : Fin n) :
    P.colIndex j m = decide (m ∈ P.qubits j) := by rfl

/-- Distinct rotations map to distinct non-zero Hadamard column indices. -/
theorem colIndex_injective (P : PauliZCircuit n N) : Function.Injective P.colIndex := by
  intro i j hij
  apply P.injective
  ext m
  have hm := congr_fun hij m
  simpa [colIndex] using hm

/-- Every rotation maps to a non-constant Hadamard column index (`colIndex j ≠ fun _ ↦ false`). -/
theorem colIndex_ne_false (P : PauliZCircuit n N) (j : Fin N) :
    P.colIndex j ≠ fun _ ↦ false := by
  obtain ⟨m, hm⟩ := P.nonempty j
  intro h
  have := congr_fun h m
  simp [colIndex, hm] at this

/-- **Proposition 1 (`prop_KUA`, part 1)**: each column `j` of `K` is column `P.colIndex j` of the
Sylvester Hadamard matrix `H_{2^n}`. -/
theorem eigvalMatrix_col_eq_sylvesterHadamard (P : PauliZCircuit n N) (x : QubitBasis n)
    (j : Fin N) :
    P.eigvalMatrix x j = sylvesterHadamard n x (P.colIndex j) := by
  rw [eigvalMatrix_apply, sylvesterHadamard_apply]
  rw [← Finset.prod_subset (Finset.subset_univ (P.qubits j))]
  · refine Finset.prod_congr rfl fun m hm ↦ ?_
    simp [colIndex, hm]
  · intro m _ hm
    simp [colIndex, hm]

/-- Orthogonality of the columns of `K`: `Kᵀ * K = 2^n • I_N`. -/
theorem eigvalMatrix_transpose_mul_self (P : PauliZCircuit n N) :
    P.eigvalMatrixᵀ * P.eigvalMatrix = ((2 ^ n : ℕ) : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eigvalMatrix_col_eq_sylvesterHadamard,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsym := congr_fun (congr_fun (sylvesterHadamard_mul_transpose n) (P.colIndex i))
    (P.colIndex j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at hsym
  have hrew : ∑ x : QubitBasis n,
        sylvesterHadamard n x (P.colIndex i) * sylvesterHadamard n x (P.colIndex j) =
      ∑ x : QubitBasis n,
        sylvesterHadamard n (P.colIndex i) x * sylvesterHadamard n (P.colIndex j) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 := congr_fun (congr_fun (sylvesterHadamard_transpose n) x) (P.colIndex i)
    have h2 := congr_fun (congr_fun (sylvesterHadamard_transpose n) x) (P.colIndex j)
    simp only [Matrix.transpose_apply] at h1 h2
    rw [h1, h2]
  rw [hrew, hsym]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : P.colIndex i ≠ P.colIndex j := fun h ↦ hij (P.colIndex_injective h)
    simp [hij, hne]

/-- **Proposition 1 (`prop_KUA`, part 2)**: the columns of `K` are linearly independent and
`rank(K) = N` over `ℝ`. -/
theorem eigvalMatrix_rank (P : PauliZCircuit n N) :
    (P.eigvalMatrix.map (Int.castRingHom ℝ)).rank = N := by
  let KR : Matrix (QubitBasis n) (Fin N) ℝ := P.eigvalMatrix.map (Int.castRingHom ℝ)
  have horth : KRᵀ * KR = ((2 : ℝ) ^ n) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    have hij := congr_fun (congr_fun P.eigvalMatrix_transpose_mul_self i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hij
    have hcast := congr_arg (Int.cast (R := ℝ)) hij
    simpa [KR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul] using hcast
  have hinj : Function.Injective (Matrix.mulVecLin KR) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hmul : (KRᵀ * KR).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [horth, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left (by positivity)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

private lemma prod_neg_one_eq_one_sub_two_zmod2 {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ m ∈ s, if f m = 1 then (-1 : ℤ) else 1) = 1 - 2 * (((∑ m ∈ s, f m).val : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    generalize f a = fa
    generalize ∑ m ∈ s, f m = fs
    fin_cases fa <;> fin_cases fs <;> decide

/-- **Proposition 1 (`prop_KUA`, Equation `eq_2KUA`)**:
`K = 1 - 2 * (U * A)_{mod 2}`, where `(U * A)_{mod 2}` is lifted entrywise to `{0, 1} ⊆ ℤ`. -/
theorem eigvalMatrix_eq_one_sub_two_mul_arch (P : PauliZCircuit n N) (x : QubitBasis n)
    (j : Fin N) :
    P.eigvalMatrix x j = 1 - 2 * ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ) := by
  rw [eigvalMatrix_apply]
  have hmul : (binaryTupleMatrix n * P.archMatrix) x j =
      ∑ m : Fin n, if m ∈ P.qubits j ∧ x m = true then (1 : ZMod 2) else 0 := by
    simp only [Matrix.mul_apply, binaryTupleMatrix_apply, archMatrix_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m ∈ P.qubits j <;> cases x m <;> simp [hm]
  rw [hmul, ← prod_neg_one_eq_one_sub_two_zmod2 Finset.univ
    (fun m : Fin n ↦ if m ∈ P.qubits j ∧ x m = true then (1 : ZMod 2) else 0)]
  rw [← Finset.prod_subset (Finset.subset_univ (P.qubits j))]
  · refine Finset.prod_congr rfl fun m hm ↦ ?_
    cases x m <;> simp [hm]
  · intro m _ hm
    simp [hm]

/-! ### 3. Theorem 3 (`thm_distK`) and Proposition 2 (`prop_relate2A`) -/

/-- Canonical `{0, 1}`-lift of a binary vector `v ∈ (ZMod 2)^N` into `ℤ^N`. -/
def zmod2Lift {N : ℕ} (v : Fin N → ZMod 2) : Fin N → ℤ :=
  fun j ↦ ((v j).val : ℤ)

/-- Coordinate evaluation of `zmod2Lift`. -/
theorem zmod2Lift_apply {N : ℕ} (v : Fin N → ZMod 2) (j : Fin N) :
    zmod2Lift v j = ((v j).val : ℤ) := by
  rfl

/-- Affine map `v ↦ 1 - 2 v` from `(ZMod 2)^N` into `{-1, 1}^N ⊆ ℤ^N`. -/
def zmod2ToPmOne {N : ℕ} (v : Fin N → ZMod 2) : Fin N → ℤ :=
  fun j ↦ 1 - 2 * ((v j).val : ℤ)

/-- Coordinate evaluation of `zmod2ToPmOne`. -/
theorem zmod2ToPmOne_apply {N : ℕ} (v : Fin N → ZMod 2) (j : Fin N) :
    zmod2ToPmOne v j = 1 - 2 * ((v j).val : ℤ) := by
  rfl

/-- Injectivity of `zmod2ToPmOne : (Fin N → ZMod 2) → (Fin N → ℤ)`. -/
theorem zmod2ToPmOne_injective {N : ℕ} : Function.Injective (zmod2ToPmOne (N := N)) := by
  intro u v huv
  funext j
  have hj := congr_fun huv j
  dsimp only [zmod2ToPmOne] at hj
  have hval : (u j).val = (v j).val := by omega
  exact ZMod.val_injective 2 hval

/-- Row space `row_{ℤ₂^N}(A)` of the binary architecture matrix `A` in `(ZMod 2)^N`
(Theorem 3, `thm_distK` of `arXiv:2404.19727`). -/
def rowSpace (P : PauliZCircuit n N) : Submodule (ZMod 2) (Fin N → ZMod 2) :=
  LinearMap.range (Matrix.vecMulLinear P.archMatrix)

/-- Membership in `P.rowSpace`: `v ∈ row_{ℤ₂}(A)` iff `v = u ᵥ* A` for some `u : Fin n → ZMod 2`. -/
theorem mem_rowSpace_iff (P : PauliZCircuit n N) (v : Fin N → ZMod 2) :
    v ∈ P.rowSpace ↔ ∃ u : Fin n → ZMod 2, Matrix.vecMul u P.archMatrix = v := by
  change v ∈ LinearMap.range (Matrix.vecMulLinear P.archMatrix) ↔ _
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply]

/-- Identification of `rowSpace` with the `ℤ₂`-span of the rows of `A`. -/
theorem rowSpace_eq_span_rows (P : PauliZCircuit n N) :
    P.rowSpace = Submodule.span (ZMod 2) (Set.range P.archMatrix.row) :=
  range_vecMulLinear P.archMatrix

/-- The `ℤ₂`-rank `r = rank_{ℤ₂}(A) = dim_{ℤ₂} row_{ℤ₂}(A)`. -/
noncomputable def rowSpaceRank (P : PauliZCircuit n N) : ℕ :=
  Module.finrank (ZMod 2) P.rowSpace

/-- Dimension characterization `P.rowSpaceRank = finrank (ZMod 2) P.rowSpace`. -/
theorem rowSpaceRank_eq_finrank (P : PauliZCircuit n N) :
    P.rowSpaceRank = Module.finrank (ZMod 2) P.rowSpace := by rfl

/-- The row space `row_{ℤ₂}(A)` is the full space `(ZMod 2)^N` iff `rank_{ℤ₂}(A) = N`. -/
theorem rowSpace_eq_top_iff (P : PauliZCircuit n N) :
    P.rowSpace = ⊤ ↔ P.rowSpaceRank = N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro htop
    rw [rowSpaceRank, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  · intro hrank
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hrank

/-- Upper bound `r ≤ n` on the `ℤ₂`-rank of the `n × N` matrix `A`. -/
theorem rowSpaceRank_le_qubits (P : PauliZCircuit n N) : P.rowSpaceRank ≤ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrt := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear P.archMatrix)
  rw [Module.finrank_pi, Fintype.card_fin] at hrt
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.vecMulLinear P.archMatrix)) ≤ n
  omega

/-- Upper bound `r ≤ N` on the `ℤ₂`-rank of the `n × N` matrix `A`. -/
theorem rowSpaceRank_le_rotations (P : PauliZCircuit n N) : P.rowSpaceRank ≤ N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := Submodule.finrank_le P.rowSpace
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  exact hle

/-- The state space `Ω = 1 - 2 row_{ℤ₂^N}(A) ⊆ {-1, 1}^N` of the wave vector `K`
(Equation `eq_Omrow` of `arXiv:2404.19727`). -/
noncomputable def omega (P : PauliZCircuit n N) : Finset (Fin N → ℤ) := by
  classical
  exact (Finset.univ.filter fun v : Fin N → ZMod 2 ↦ v ∈ P.rowSpace).image zmod2ToPmOne

/-- Membership characterization for `P.omega`: `k ∈ Ω ↔ ∃ v ∈ row_{ℤ₂}(A), k = 1 - 2 v`. -/
theorem mem_omega_iff (P : PauliZCircuit n N) (k : Fin N → ℤ) :
    k ∈ P.omega ↔ ∃ v ∈ P.rowSpace, zmod2ToPmOne v = k := by
  classical
  change k ∈ (Finset.univ.filter fun v : Fin N → ZMod 2 ↦ v ∈ P.rowSpace).image zmod2ToPmOne ↔ _
  simp

/-- Cardinality `#(Ω) = 2^r` where `r = rank_{ℤ₂}(A)` (Theorem 3 of `arXiv:2404.19727`). -/
theorem card_omega (P : PauliZCircuit n N) : P.omega.card = 2 ^ P.rowSpaceRank := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [omega, Finset.card_image_of_injective _ zmod2ToPmOne_injective]
  have hcard_sub : (Finset.univ.filter fun v : Fin N → ZMod 2 ↦ v ∈ P.rowSpace).card =
      Fintype.card P.rowSpace := by
    rw [Fintype.card_subtype]
  rw [hcard_sub, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rfl

/-- Bijection between `QubitBasis n` and `Fin n → ZMod 2` identifying `binaryTupleMatrix n x`
with `x`. -/
private def qubitToZMod2Equiv (n : ℕ) : QubitBasis n ≃ (Fin n → ZMod 2) where
  toFun := fun x m ↦ if x m then 1 else 0
  invFun := fun u m ↦ decide (u m = 1)
  left_inv := fun x ↦ by funext m; cases h : x m <;> simp [h]
  right_inv := fun u ↦ by
    funext m
    have h : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
    exact h (u m)

private lemma eigval_eq_zmod2ToPmOne_vecMul (P : PauliZCircuit n N) (x : QubitBasis n) :
    P.toCommCircuit.eigval x =
      zmod2ToPmOne (Matrix.vecMulLinear P.archMatrix (qubitToZMod2Equiv n x)) := by
  funext j
  have h := P.eigvalMatrix_eq_one_sub_two_mul_arch x j
  simpa [eigvalMatrix, zmod2ToPmOne, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    Matrix.mul_apply, binaryTupleMatrix_apply, qubitToZMod2Equiv] using h

/-- **Theorem 3 (`thm_distK`, part 1 — uniform distribution on `Ω`)**:
for every `k ∈ Ω`, `P(K = k) = 2^{-r}` where `r = rank_{ℤ₂}(A)`. -/
theorem wavePMF_toReal_of_mem_omega (P : PauliZCircuit n N) {k : Fin N → ℤ} (hk : k ∈ P.omega) :
    (P.toCommCircuit.wavePMF k).toReal = ((2 : ℝ) ^ P.rowSpaceRank)⁻¹ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [P.mem_omega_iff] at hk
  obtain ⟨v, hv, rfl⟩ := hk
  rw [P.toCommCircuit.wavePMF_toReal_eq_sum]
  simp_rw [P.toCommCircuit_basisWeight]
  have hsum_card :
      (∑ x : QubitBasis n,
        if zmod2ToPmOne v = P.toCommCircuit.eigval x then ((2 : ℝ) ^ n)⁻¹ else 0) =
      (((Finset.univ.filter fun x : QubitBasis n ↦
        zmod2ToPmOne v = P.toCommCircuit.eigval x).card : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_card]
  -- Count preimages via the affine fiber of `Matrix.vecMulLinear P.archMatrix` over `v`.
  obtain ⟨u₀, hu₀⟩ := LinearMap.mem_range.mp hv
  let f := Matrix.vecMulLinear P.archMatrix
  have hfiber_card :
      (Finset.univ.filter fun x : QubitBasis n ↦ zmod2ToPmOne v = P.toCommCircuit.eigval x).card =
      2 ^ (n - P.rowSpaceRank) := by
    have hbij :
        (Finset.univ.filter fun x : QubitBasis n ↦ zmod2ToPmOne v = P.toCommCircuit.eigval x).card =
        (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ f u = v).card := by
      refine Finset.card_bij (fun x _ ↦ qubitToZMod2Equiv n x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [P.eigval_eq_zmod2ToPmOne_vecMul] at hx
        exact (zmod2ToPmOne_injective hx.2).symm
      · intro x₁ _ x₂ _ h
        exact (qubitToZMod2Equiv n).injective h
      · intro u hu
        rw [Finset.mem_filter] at hu
        refine ⟨(qubitToZMod2Equiv n).symm u, ?_, (qubitToZMod2Equiv n).apply_symm_apply u⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [P.eigval_eq_zmod2ToPmOne_vecMul, (qubitToZMod2Equiv n).apply_symm_apply u, hu.2]
    rw [hbij]
    have hker_bij :
        (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ f u = v).card =
        Fintype.card (LinearMap.ker f) := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun u _ ↦ u - u₀) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [LinearMap.mem_ker, map_sub, hu.2, hu₀, sub_self]
      · intro u₁ _ u₂ _ h
        exact sub_left_injective h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨w + u₀, ?_, add_sub_cancel_right w u₀⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, LinearMap.mem_ker.mp hw.2, zero_add, hu₀]
    rw [hker_bij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    congr 1
    have hrt := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_pi, Fintype.card_fin] at hrt
    change Module.finrank (ZMod 2) (LinearMap.ker f) = n - P.rowSpaceRank
    have hr : Module.finrank (ZMod 2) (LinearMap.range f) = P.rowSpaceRank := rfl
    omega
  rw [hfiber_card]
  have hr_le : P.rowSpaceRank ≤ n := P.rowSpaceRank_le_qubits
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - P.rowSpaceRank) * (2 : ℝ) ^ P.rowSpaceRank := by
    rw [← pow_add, Nat.sub_add_cancel hr_le]
  push_cast
  rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Theorem 3 (`thm_distK`, part 2 — exact support `Ω`)**:
the support of `wavePMF` is `Ω = 1 - 2 row_{ℤ₂}(A)`. -/
theorem wavePMF_support_eq_omega (P : PauliZCircuit n N) :
    P.toCommCircuit.wavePMF.support = (P.omega : Set (Fin N → ℤ)) := by
  ext k
  constructor
  · intro hk
    rw [PMF.mem_support_iff, P.toCommCircuit.wavePMF_apply] at hk
    have hex : ∃ x : QubitBasis n, k = P.toCommCircuit.eigval x := by
      by_contra h
      push Not at h
      apply hk
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [h x]
    obtain ⟨x, rfl⟩ := hex
    rw [Finset.mem_coe, P.mem_omega_iff]
    refine ⟨Matrix.vecMulLinear P.archMatrix (qubitToZMod2Equiv n x),
      LinearMap.mem_range_self _ _, (P.eigval_eq_zmod2ToPmOne_vecMul x).symm⟩
  · intro hk
    rw [Finset.mem_coe] at hk
    rw [PMF.mem_support_iff]
    intro h0
    have hpos := P.wavePMF_toReal_of_mem_omega hk
    rw [h0, ENNReal.toReal_zero] at hpos
    have hgt : (0 : ℝ) < ((2 : ℝ) ^ P.rowSpaceRank)⁻¹ := by positivity
    linarith

/-- Every column of `K` sums to `0` (orthogonality to the all-`1` first column of `H_{2^n}`). -/
theorem sum_eigval_eq_zero (P : PauliZCircuit n N) (j : Fin N) :
    ∑ x : QubitBasis n, P.toCommCircuit.eigval x j = 0 := by
  have h1 := congr_fun (congr_fun (sylvesterHadamard_mul_transpose n) (P.colIndex j))
    (fun _ : Fin n ↦ false)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sylvesterHadamard_first_row, mul_one,
    Matrix.smul_apply, Matrix.one_apply, P.colIndex_ne_false j, ↓reduceIte, smul_zero] at h1
  have hrew : ∑ x : QubitBasis n, P.toCommCircuit.eigval x j =
      ∑ x : QubitBasis n, sylvesterHadamard n (P.colIndex j) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcol : P.toCommCircuit.eigval x j = sylvesterHadamard n x (P.colIndex j) :=
      P.eigvalMatrix_col_eq_sylvesterHadamard x j
    have htr := congr_fun (congr_fun (sylvesterHadamard_transpose n) x) (P.colIndex j)
    simp only [Matrix.transpose_apply] at htr
    rw [hcol, htr]
  rw [hrew, h1]

/-- **Theorem 3 (`thm_distK`, Equation `eq_distKj`)**:
every component `K^(j)` is uniformly distributed on `{-1, 1}`, i.e.
`P(K^(j) = 1) = P(K^(j) = -1) = 1 / 2`. -/
theorem marginal_eq_half (P : PauliZCircuit n N) (j : Fin N) :
    ((P.toCommCircuit.wavePMF.map fun k ↦ k j) 1).toReal = 1 / 2 ∧
    ((P.toCommCircuit.wavePMF.map fun k ↦ k j) (-1)).toReal = 1 / 2 := by
  have hpm : ∀ x : QubitBasis n,
      P.toCommCircuit.eigval x j = 1 ∨ P.toCommCircuit.eigval x j = -1 := fun x ↦ by
    rw [P.toCommCircuit_eigval, ← P.eigvalMatrix_apply, P.eigvalMatrix_col_eq_sylvesterHadamard]
    exact sylvesterHadamard_entry_eq_one_or_neg_one n x (P.colIndex j)
  have hmap_val : ∀ b : ℤ,
      ((P.toCommCircuit.wavePMF.map fun k ↦ k j) b).toReal =
        (((Finset.univ.filter fun x : QubitBasis n ↦ P.toCommCircuit.eigval x j = b).card : ℕ) :
          ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    intro b
    have hcomp : P.toCommCircuit.wavePMF.map (fun k ↦ k j) =
        P.toCommCircuit.basisPMF.map (fun x ↦ P.toCommCircuit.eigval x j) := by
      rw [P.toCommCircuit.wavePMF_eq_map, PMF.map_comp]
      rfl
    rw [hcomp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · have hterm : ∀ x : QubitBasis n,
          (if b = P.toCommCircuit.eigval x j then P.toCommCircuit.basisPMF x else 0).toReal =
          if P.toCommCircuit.eigval x j = b then ((2 : ℝ) ^ n)⁻¹ else 0 := fun x ↦ by
        by_cases hx : P.toCommCircuit.eigval x j = b
        · have h1 : b = P.toCommCircuit.eigval x j := hx.symm
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
            P.toCommCircuit.basisPMF_toReal, P.toCommCircuit_basisWeight]
        · have hne : b ≠ P.toCommCircuit.eigval x j := fun h ↦ hx h.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hx), ENNReal.toReal_zero]
      have hsum :
          ∑ x : QubitBasis n,
              (@ite ENNReal (b = P.toCommCircuit.eigval x j) (Classical.propDecidable _)
                (P.toCommCircuit.basisPMF x) 0).toReal =
            ∑ x : QubitBasis n, if P.toCommCircuit.eigval x j = b then ((2 : ℝ) ^ n)⁻¹ else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by convert hterm x
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    · intro x _
      split_ifs
      · exact P.toCommCircuit.basisPMF.apply_ne_top x
      · exact ENNReal.zero_ne_top
  let S1 := Finset.univ.filter fun x : QubitBasis n ↦ P.toCommCircuit.eigval x j = 1
  let Sm1 := Finset.univ.filter fun x : QubitBasis n ↦ P.toCommCircuit.eigval x j = -1
  have hdisj : Disjoint S1 Sm1 := by
    rw [Finset.disjoint_filter]
    intro x _ h1 hm1
    omega
  have hunion : S1 ∪ Sm1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S1, Sm1]
    exact hpm x
  have hsum_cards : S1.card + Sm1.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hdiff_cards : (S1.card : ℤ) - (Sm1.card : ℤ) = 0 := by
    have h0 := P.sum_eigval_eq_zero j
    rw [← hunion, Finset.sum_union hdisj] at h0
    have h1 : ∑ x ∈ S1, P.toCommCircuit.eigval x j = (S1.card : ℤ) := by
      have : ∀ x ∈ S1, P.toCommCircuit.eigval x j = 1 := fun x hx ↦ (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ x ∈ Sm1, P.toCommCircuit.eigval x j = -(Sm1.card : ℤ) := by
      have : ∀ x ∈ Sm1, P.toCommCircuit.eigval x j = -1 := fun x hx ↦ (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    omega
  have hcard1 : (S1.card : ℝ) = (2 : ℝ) ^ n / 2 := by
    have : 2 * S1.card = 2 ^ n := by omega
    have hR : (2 : ℝ) * (S1.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast this
    linarith
  have hcardm1 : (Sm1.card : ℝ) = (2 : ℝ) ^ n / 2 := by
    have : 2 * Sm1.card = 2 ^ n := by omega
    have hR : (2 : ℝ) * (Sm1.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast this
    linarith
  rw [hmap_val 1, hmap_val (-1)]
  change (S1.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ = 1 / 2 ∧ (Sm1.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ = 1 / 2
  rw [hcard1, hcardm1]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  constructor <;> field_simp [hpos]

/-- **Theorem 3 (`thm_distK`, Equation `eq_momsK`, mean)**: `𝔼[K] = 0`. -/
theorem meanK_eq_zero (P : PauliZCircuit n N) (j : Fin N) : P.toCommCircuit.meanK j = 0 := by
  rw [P.toCommCircuit.meanK_eq]
  simp_rw [P.toCommCircuit_basisWeight, ← Finset.mul_sum]
  have hsum : ∑ x : QubitBasis n, (P.toCommCircuit.eigval x j : ℝ) = 0 := by
    have := congr_arg (Int.cast (R := ℝ)) (P.sum_eigval_eq_zero j)
    simpa using this
  rw [hsum, mul_zero]

/-- **Theorem 3 (`thm_distK`, Equation `eq_momsK`, covariance)**: `Var(K) = I_N`. -/
theorem covMatrixK_eq_one (P : PauliZCircuit n N) : P.toCommCircuit.covMatrixK = 1 := by
  ext i j
  rw [P.toCommCircuit.covMatrixK_apply, P.meanK_eq_zero i, P.meanK_eq_zero j, mul_zero, sub_zero]
  simp_rw [P.toCommCircuit_basisWeight, mul_assoc, ← Finset.mul_sum]
  have horth := congr_fun (congr_fun P.eigvalMatrix_transpose_mul_self i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at horth
  have hsum : ∑ x : QubitBasis n,
      (P.toCommCircuit.eigval x i : ℝ) * (P.toCommCircuit.eigval x j : ℝ) =
      if i = j then (2 : ℝ) ^ n else 0 := by
    have hcast := congr_arg (Int.cast (R := ℝ)) horth
    simpa [eigvalMatrix] using hcast
  rw [hsum, Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀ (by positivity)
  · simp

/-- Unconditional positive definiteness of `Var(K) = I_N` for every Pauli-`Z` circuit. -/
theorem covMatrixK_posDef (P : PauliZCircuit n N) : P.toCommCircuit.covMatrixK.PosDef := by
  rw [P.covMatrixK_eq_one, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun {v} hne ↦ ?_⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  have hex : ∃ j : Fin N, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hj₀)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ j₀))

/-- **Proposition 2 (`prop_relate2A`)**:
`lat(W) = span_ℤ(Ω - 1) = span_ℤ(2 row_{ℤ₂^N}(A))`. -/
theorem walkLattice_eq_omega_sub_one (P : PauliZCircuit n N) :
    P.toCommCircuit.walkLattice =
      AddSubgroup.closure ((fun k : Fin N → ℤ ↦ k - fun _ ↦ 1) '' (P.omega : Set (Fin N → ℤ))) := by
  have h1_mem : (fun _ : Fin N ↦ (1 : ℤ)) ∈ P.omega := by
    rw [P.mem_omega_iff]
    exact ⟨0, Submodule.zero_mem _, by funext j; simp [zmod2ToPmOne]⟩
  have hsupp_eq : P.toCommCircuit.supportDiff =
      { d : Fin N → ℤ | ∃ k ∈ P.omega, ∃ k' ∈ P.omega, d = k - k' } := by
    ext d
    rw [P.toCommCircuit.mem_supportDiff_iff]
    constructor
    · intro hd
      rw [P.toCommCircuit.diffPMF_apply] at hd
      have hex : ∃ x y : QubitBasis n, d = P.toCommCircuit.eigval x - P.toCommCircuit.eigval y := by
        by_contra hall
        push Not at hall
        apply hd
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hall x y]
      obtain ⟨x, y, rfl⟩ := hex
      have hx : P.toCommCircuit.eigval x ∈ P.omega := by
        rw [P.mem_omega_iff]
        exact ⟨Matrix.vecMulLinear P.archMatrix (qubitToZMod2Equiv n x),
          LinearMap.mem_range_self _ _, (P.eigval_eq_zmod2ToPmOne_vecMul x).symm⟩
      have hy : P.toCommCircuit.eigval y ∈ P.omega := by
        rw [P.mem_omega_iff]
        exact ⟨Matrix.vecMulLinear P.archMatrix (qubitToZMod2Equiv n y),
          LinearMap.mem_range_self _ _, (P.eigval_eq_zmod2ToPmOne_vecMul y).symm⟩
      exact ⟨_, hx, _, hy, rfl⟩
    · rintro ⟨k, hk, k', hk', rfl⟩
      have hk_supp : k ∈ P.toCommCircuit.wavePMF.support := by
        rw [P.wavePMF_support_eq_omega]; exact hk
      have hk'_supp : k' ∈ P.toCommCircuit.wavePMF.support := by
        rw [P.wavePMF_support_eq_omega]; exact hk'
      rw [P.toCommCircuit.wavePMF_eq_map, PMF.support_map] at hk_supp hk'_supp
      obtain ⟨x, _, rfl⟩ := hk_supp
      obtain ⟨y, _, rfl⟩ := hk'_supp
      have hmem := P.toCommCircuit.mem_supportDiff_of_basisWeight_pos
        (by rw [P.toCommCircuit_basisWeight]; positivity : 0 < P.toCommCircuit.basisWeight x)
        (by rw [P.toCommCircuit_basisWeight]; positivity : 0 < P.toCommCircuit.basisWeight y)
      exact (P.toCommCircuit.mem_supportDiff_iff _).mp hmem
  rw [P.toCommCircuit.walkLattice_eq_closure]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro d hd
    rw [hsupp_eq] at hd
    obtain ⟨k, hk, k', hk', rfl⟩ := hd
    have hrew : k - k' = (k - fun _ ↦ 1) - (k' - fun _ ↦ 1) := by
      funext j; simp
    rw [hrew]
    exact AddSubgroup.sub_mem _
      (AddSubgroup.subset_closure ⟨k, hk, rfl⟩)
      (AddSubgroup.subset_closure ⟨k', hk', rfl⟩)
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    exact AddSubgroup.subset_closure (by rw [hsupp_eq]; exact ⟨k, hk, _, h1_mem, rfl⟩)

/-- **Proposition 2 (`prop_relate2A`, binary row-space form)**:
`lat(W) = span_ℤ(2 row_{ℤ₂^N}(A))`. -/
theorem walkLattice_eq_two_smul_rowSpace (P : PauliZCircuit n N) :
    P.toCommCircuit.walkLattice =
      AddSubgroup.closure
        ((fun v : Fin N → ZMod 2 ↦ (2 : ℤ) • zmod2Lift v) ''
          (P.rowSpace : Set (Fin N → ZMod 2))) := by
  rw [P.walkLattice_eq_omega_sub_one]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    dsimp only
    rw [Finset.mem_coe, P.mem_omega_iff] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    have hneg : (zmod2ToPmOne v - fun _ ↦ 1) = -((2 : ℤ) • zmod2Lift v) := by
      funext j
      simp [zmod2ToPmOne, zmod2Lift]
    rw [hneg]
    exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨v, hv, rfl⟩)
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have hmem : zmod2ToPmOne v ∈ P.omega := (P.mem_omega_iff _).mpr ⟨v, hv, rfl⟩
    have hneg : (2 : ℤ) • zmod2Lift v = -(zmod2ToPmOne v - fun _ ↦ 1) := by
      funext j
      simp [zmod2ToPmOne, zmod2Lift]
    rw [hneg]
    exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨zmod2ToPmOne v, hmem, rfl⟩)

/-! ### 4. Proposition 3 (`prop:FEapproxComm`) and Section 4 `t = 1` Exact Formulas -/

/-- **Proposition 3 (`prop:FEapproxComm`, approximate frame potential)**:
`ℱ̃_U(t) = V_U / (4πt)^{N/2}`. -/
theorem approxFramePotential_eq (P : PauliZCircuit n N) (t : ℕ) :
    P.toCommCircuit.approxFramePotential t =
      (P.toCommCircuit.latticeVolume : ℝ) / (4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) := by
  rw [P.toCommCircuit.approxFramePotential_eq, P.covMatrixK_eq_one, Matrix.det_one,
    Real.sqrt_one, mul_one]

/-- **Proposition 3 (`prop:FEapproxComm`, approximate expressiveness)**:
`ℰ̃_U(t) = (4πt)^{N/2} ℱ_Haar(t) / V_U`. -/
theorem approxExpressiveness_eq (P : PauliZCircuit n N) (t : ℕ) :
    P.toCommCircuit.approxExpressiveness t =
      (4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * haarFramePotential n t /
        (P.toCommCircuit.latticeVolume : ℝ) := by
  rw [P.toCommCircuit.approxExpressiveness_eq, P.covMatrixK_eq_one, Matrix.det_one,
    Real.sqrt_one]
  ring

/-- Unconditional CLT approximation bound (Theorem 2 specialized via Proposition 3) for any
Pauli-`Z` commutative circuit. -/
theorem framePotential_approx_bound (P : PauliZCircuit n N) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t →
      |framePotential P.toCommCircuit.unitary P.toCommCircuit.psi0 t -
        (P.toCommCircuit.latticeVolume : ℝ) / (4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2)| <
        c * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
  simpa only [P.approxFramePotential_eq] using
    P.toCommCircuit.framePotential_approx_bound P.covMatrixK_posDef

/-- Unconditional expressiveness approximation bound (Corollary 2 specialized via Proposition 3)
for any Pauli-`Z` commutative circuit. -/
theorem expressiveness_approx_bound (P : PauliZCircuit n N) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t →
      |(4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * haarFramePotential n t /
          (P.toCommCircuit.latticeVolume : ℝ) -
        expressiveness P.toCommCircuit.unitary P.toCommCircuit.psi0 t| <
        c * (t : ℝ) ^ ((N : ℝ) / 2 - (2 ^ n : ℝ)) := by
  simpa only [P.approxExpressiveness_eq] using
    P.toCommCircuit.expressiveness_approx_bound P.covMatrixK_posDef

/-- **Section 4 (`sec:calculations`) exact `t = 1` frame potential**:
`ℱ_U(1) = P(W_1 = 0) = 2^{-rank_{ℤ₂}(A)}`. -/
theorem framePotential_one (P : PauliZCircuit n N) :
    framePotential P.toCommCircuit.unitary P.toCommCircuit.psi0 1 =
      ((2 : ℝ) ^ P.rowSpaceRank)⁻¹ := by
  rw [P.toCommCircuit.framePotential_eq_tsum_sumPMF_sq]
  have hsum1 : P.toCommCircuit.sumPMF 1 = P.toCommCircuit.wavePMF := by
    rw [P.toCommCircuit.sumPMF_succ, P.toCommCircuit.sumPMF_zero, PMF.pure_bind]
    have hid : (fun k : Fin N → ℤ ↦ 0 + k) = id := by funext k; simp
    rw [hid, PMF.map_id]
  rw [hsum1]
  have htsum : ∑' k : Fin N → ℤ, ((P.toCommCircuit.wavePMF k).toReal) ^ 2 =
      ∑ k ∈ P.omega, ((P.toCommCircuit.wavePMF k).toReal) ^ 2 := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have h0 : P.toCommCircuit.wavePMF k = 0 := by
      by_contra hne
      have hmem : k ∈ P.toCommCircuit.wavePMF.support := (PMF.mem_support_iff _ _).mpr hne
      rw [P.wavePMF_support_eq_omega] at hmem
      exact hk hmem
    simp [h0]
  rw [htsum]
  have hconst : ∀ k ∈ P.omega,
      ((P.toCommCircuit.wavePMF k).toReal) ^ 2 = (((2 : ℝ) ^ P.rowSpaceRank)⁻¹) ^ 2 :=
    fun k hk ↦ by rw [P.wavePMF_toReal_of_mem_omega hk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, P.card_omega]
  push_cast
  have hpos : (2 : ℝ) ^ P.rowSpaceRank ≠ 0 := by positivity
  field_simp [hpos]

/-- **Section 4 (`sec:calculations`) exact `t = 1` expressiveness**:
`ℰ_U(1) = 2^{rank_{ℤ₂}(A) - n}`. -/
theorem expressiveness_one (P : PauliZCircuit n N) :
    expressiveness P.toCommCircuit.unitary P.toCommCircuit.psi0 1 =
      (2 : ℝ) ^ ((P.rowSpaceRank : ℤ) - (n : ℤ)) := by
  rw [expressiveness_eq, P.framePotential_one, haarFramePotential_eq]
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hchoose : Nat.choose (2 ^ n + 1 - 1) (2 ^ n - 1) = 2 ^ n := by
    have hsub : 2 ^ n + 1 - 1 = 2 ^ n := by omega
    rw [hsub]
    have hsym := Nat.choose_symm (by omega : 2 ^ n - 1 ≤ 2 ^ n)
    have hdiff : 2 ^ n - (2 ^ n - 1) = 1 := by omega
    rw [hdiff, Nat.choose_one_right] at hsym
    exact hsym.symm
  rw [hchoose]
  push_cast
  rw [div_inv_eq_mul, inv_mul_eq_div, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
    zpow_natCast]

end PauliZCircuit

end Papers.arxiv_2404_19727
