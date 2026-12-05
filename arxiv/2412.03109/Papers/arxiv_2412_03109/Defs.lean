module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.PauliTwirl
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Pauli Quantum Computing: Core Formalism

This module formalizes Sections 2.1–2.4 of Zhong-Xia Shang, *"Pauli quantum computing: $I$ as
$|0\rangle$ and $X$ as $|1\rangle$"* (`arXiv:2412.03109`), reusing canonical quantum carriers from
`CslibFrontier.Foundations.Quantum` and `CslibFrontier.Computability.Circuit.Quantum`.

## Main definitions

* `vectorize`, `matrixize`: vectorization $\mathcal{V}[O]$ and matrixization $\mathcal{M}$
  (Definition 1, `main.tex:69-73`).
* `bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus`: the four two-qubit Bell states
  for the Pauli-Bell correspondence (`main.tex:75-80`).
* `upperRightBlock`, `IsNDME`: $\gamma$-non-diagonal density matrix encoding (Definition 2,
  `main.tex:90-93`).
* `BlockDiagChannel`, `IsCBE`: block-diagonal quantum channels and $\eta$-channel block encoding
  (Eq. `\label{channel}`, Definition 3, `main.tex:103-127`).
* `hadamardN`, `cnotN`, `bellCircuit1`, `bellCircuit`, `pqcMap`, `pauliEncode`: the Bell circuit
  $U_B^{\otimes n}$, the $\mathcal{PQC}[\cdot]$ mapping, and the $\{I, X\}^{\otimes n}$ encoding
  $S = 2^{-n/2}\sum_\alpha c_\alpha Q_\alpha$ (`main.tex:129-151`).
* `pqcTargetOp`, `IsPQCOp`: PQC operation channel specification (Eq. `\label{po}`,
  `main.tex:153-164`).

## Main results

* `matrixize_vectorize`, `vectorize_matrixize`: mutual inversion of $\mathcal{V}$ and
  $\mathcal{M}$.
* `vectorize_one_eq_sqrt_two_bellPhiPlus`, `vectorize_pauliZ_eq_sqrt_two_bellPhiMinus`,
  `vectorize_pauliX_eq_sqrt_two_bellPsiPlus`, `vectorize_pauliY_eq_neg_I_sqrt_two_bellPsiMinus`,
  `vectorize_pauliY_ne_ket01_sub_ket10`: Pauli-Bell correspondence and formalization note on
  `main.tex:79`.
* `BlockDiagChannel.isDensityMatrix_apply`, `vectorize_sum_kraus_mul`: CPTP preservation and the
  vectorized Kraus identity (`main.tex:112-122`).
* `pqcMap_pauliEncode`, `bellCircuit_vectorize_pauliEncode`, `isNDME_pureState_plusState`:
  justification of treating $I$ as $|0\rangle$ and $X$ as $|1\rangle$.
* `IsPQCOp.apply_pauliEncode`, `IsPQCOp.comp`: evolution of encoded states under PQC channels and
  channel composition.
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Helper arithmetic for `entryConj`, `√2`, and `√(2^n)` -/

/-- Entrywise complex conjugate `L*` of a complex matrix `L`. -/
def entryConj {ι κ : Type*} (L : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  L.map star

theorem entryConj_apply {ι κ : Type*} (L : Matrix ι κ ℂ) (i : ι) (j : κ) :
    entryConj L i j = star (L i j) := by
  rfl

theorem entryConj_conjTranspose {ι κ : Type*} (L : Matrix ι κ ℂ) :
    entryConj Lᴴ = Lᵀ := by
  ext i j
  simp [entryConj_apply, conjTranspose_apply]

theorem entryConj_entryConj {ι κ : Type*} (L : Matrix ι κ ℂ) :
    entryConj (entryConj L) = L := by
  ext i j
  simp [entryConj_apply]

theorem entryConj_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    entryConj (A * B) = entryConj A * entryConj B := by
  ext i j
  simp [entryConj_apply, Matrix.mul_apply]

theorem entryConj_smul {ι κ : Type*} (c : ℂ) (L : Matrix ι κ ℂ) :
    entryConj (c • L) = star c • entryConj L := by
  ext i j
  simp [entryConj_apply]

theorem entryConj_one {ι : Type*} [DecidableEq ι] :
    entryConj (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [entryConj_apply, Matrix.one_apply, h]

theorem entryConj_pauliX : entryConj pauliX = pauliX := by
  ext b c; cases b <;> cases c <;> simp [entryConj_apply]

theorem entryConj_pauliZ : entryConj pauliZ = pauliZ := by
  ext b c; cases b <;> cases c <;> simp [entryConj_apply]

theorem entryConj_pauliY : entryConj pauliY = -pauliY := by
  ext b c; cases b <;> cases c <;> simp [entryConj_apply]

theorem entryConj_pauliXPow {ι : Type*} [Fintype ι] (a : ι → Bool) :
    entryConj (pauliXPow a) = pauliXPow a := by
  classical
  ext y z
  by_cases h : z = y + a <;> simp [entryConj_apply, pauliXPow_apply, h]

theorem entryConj_pauliZPow {ι : Type*} [Fintype ι] (b : ι → Bool) :
    entryConj (pauliZPow b) = pauliZPow b := by
  classical
  ext y z
  by_cases h : y = z <;> simp [entryConj_apply, pauliZPow_apply, h, Complex.conj_ofReal]

theorem inv_sqrt_two_pow_mul_self (n : ℕ) :
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      ((2 ^ n : ℝ)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

theorem sqrt_two_pow_mul_inv (n : ℕ) :
    ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) = 1 := by
  have hpos : (Real.sqrt (2 ^ n) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one]

private theorem signVal_zero_bool : signVal (0 : Bool) = 1 :=
  signVal_false

/-! ### Section 2.1: Vectorization and Matrixization -/

/-- **Vectorization mapping** $\mathcal{V}[O] = \sum_{i,j} O_{ij} |i\rangle |j\rangle$
(Definition 1, `main.tex:69-73`). -/
noncomputable def vectorize {ι : Type*} (O : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p => O p.1 p.2

/-- **Matrixization mapping** $\mathcal{M}[v]_{ij} = v_{(i,j)}$, the inverse of `vectorize`
(Definition 1, `main.tex:69-73`). -/
noncomputable def matrixize {ι : Type*} (v : EuclideanSpace ℂ (ι × ι)) : Matrix ι ι ℂ :=
  fun i j => v.ofLp (i, j)

theorem vectorize_apply {ι : Type*} (O : Matrix ι ι ℂ) (p : ι × ι) :
    (vectorize O).ofLp p = O p.1 p.2 := by
  rfl

theorem matrixize_apply {ι : Type*} (v : EuclideanSpace ℂ (ι × ι)) (i j : ι) :
    matrixize v i j = v.ofLp (i, j) := by
  rfl

@[simp] theorem matrixize_vectorize {ι : Type*} (O : Matrix ι ι ℂ) :
    matrixize (vectorize O) = O := by
  rfl

@[simp] theorem vectorize_matrixize {ι : Type*} (v : EuclideanSpace ℂ (ι × ι)) :
    vectorize (matrixize v) = v := by
  rfl

theorem vectorize_add {ι : Type*} (A B : Matrix ι ι ℂ) :
    vectorize (A + B) = vectorize A + vectorize B := by
  rfl

theorem vectorize_smul {ι : Type*} (c : ℂ) (A : Matrix ι ι ℂ) :
    vectorize (c • A) = c • vectorize A := by
  rfl

theorem vectorize_sum {ι α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    vectorize (∑ a ∈ s, f a) = ∑ a ∈ s, vectorize (f a) := by
  ext ⟨i, j⟩
  simp [vectorize_apply, Matrix.sum_apply, Finset.sum_apply]

/-- Relation between unnormalized vectorization $\mathcal{V}[O] = \sum_{ij} O_{ij}|i\rangle
|j\rangle$ and $|\Omega\rangle = |\iota|^{-1/2}\sum_i |i\rangle|i\rangle$ (`main.tex:70-71`):
$\mathcal{V}[O] = \sqrt{|\iota|} (O \otimes I) |\Omega\rangle$. -/
theorem vectorize_eq_sqrt_card_mul_kronecker_maxEntangled {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (O : Matrix ι ι ℂ) :
    (vectorize O).ofLp =
      ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) •
        ((O ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) := by
  funext ⟨i, j⟩
  have hpos : (Real.sqrt (Fintype.card ι) : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  simp only [vectorize_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, maxEntangled_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun k _ hk => by
    rw [Finset.sum_eq_zero fun l _ => by
      by_cases h1 : j = l
      · subst h1; simp [hk]
      · simp [h1]]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
  simp only [↓reduceIte]
  rw [← mul_assoc, mul_comm ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) (O i j), mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one, mul_one]

/-- The Bell state $|\Phi^+\rangle = (|00\rangle + |11\rangle)/\sqrt{2}$, reusing
`Cslib.Quantum.bell`. -/
noncomputable abbrev bellPhiPlus : EuclideanSpace ℂ (Bool × Bool) := Cslib.Quantum.bell

/-- The Bell state $|\Phi^-\rangle = (|00\rangle - |11\rangle)/\sqrt{2}$. -/
noncomputable def bellPhiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, false) - ket (true, true))

/-- The Bell state $|\Psi^+\rangle = (|01\rangle + |10\rangle)/\sqrt{2}$. -/
noncomputable def bellPsiPlus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))

/-- The Bell state $|\Psi^-\rangle = (|01\rangle - |10\rangle)/\sqrt{2}$. -/
noncomputable def bellPsiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) - ket (true, false))

/-- Pauli-Bell correspondence for $I$: $\mathcal{V}[I] = \sqrt{2}|\Phi^+\rangle = |00\rangle +
|11\rangle$ (Eq. `\label{PBC}`, `main.tex:76`). -/
theorem vectorize_one_eq_sqrt_two_bellPhiPlus :
    vectorize (1 : Matrix Bool Bool ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) • bellPhiPlus ∧
      vectorize (1 : Matrix Bool Bool ℂ) = ket (false, false) + ket (true, true) := by
  constructor
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply, bellPhiPlus, bell_apply]
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply]

/-- Pauli-Bell correspondence for $Z$: $\mathcal{V}[Z] = \sqrt{2}|\Phi^-\rangle = |00\rangle -
|11\rangle$ (Eq. `\label{PBC}`, `main.tex:77`). -/
theorem vectorize_pauliZ_eq_sqrt_two_bellPhiMinus :
    vectorize pauliZ = ((Real.sqrt 2 : ℝ) : ℂ) • bellPhiMinus ∧
      vectorize pauliZ = ket (false, false) - ket (true, true) := by
  constructor
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply, bellPhiMinus]
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply]

/-- Pauli-Bell correspondence for $X$: $\mathcal{V}[X] = \sqrt{2}|\Psi^+\rangle = |01\rangle +
|10\rangle$ (Eq. `\label{PBC}`, `main.tex:77-78`). -/
theorem vectorize_pauliX_eq_sqrt_two_bellPsiPlus :
    vectorize pauliX = ((Real.sqrt 2 : ℝ) : ℂ) • bellPsiPlus ∧
      vectorize pauliX = ket (false, true) + ket (true, false) := by
  constructor
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply, bellPsiPlus]
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply]

/-- Pauli-Bell correspondence for $Y$: $\mathcal{V}[Y] = -i\sqrt{2}|\Psi^-\rangle =
-i(|01\rangle - |10\rangle)$ (Eq. `\label{PBC}`, `main.tex:79`). -/
theorem vectorize_pauliY_eq_neg_I_sqrt_two_bellPsiMinus :
    vectorize pauliY = (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)) • bellPsiMinus ∧
      vectorize pauliY = (-Complex.I) • (ket (false, true) - ket (true, false)) := by
  constructor
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply, bellPsiMinus]
  · ext ⟨a, b⟩; cases a <;> cases b <;> simp [vectorize_apply]

/-- Formalization note (`main.tex:79`): $\mathcal{V}[Y] = -i\sqrt{2}|\Psi^-\rangle$ differs from
$|01\rangle - |10\rangle$ by the omitted factor $-i$. -/
theorem vectorize_pauliY_ne_ket01_sub_ket10 :
    vectorize pauliY ≠ ket (false, true) - ket (true, false) := by
  intro h
  have h01 := congrArg (fun v : EuclideanSpace ℂ (Bool × Bool) => v.ofLp (false, true)) h
  simp only [vectorize_apply, pauliY_apply, WithLp.ofLp_sub, Pi.sub_apply, ket_apply,
    Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h01
  have him := congrArg Complex.im h01
  norm_num at him

/-! ### Section 2.2: Non-diagonal density matrix encoding (NDME) and channel block encoding (CBE) -/

/-- Upper-left block $(\langle 0| \otimes I)\,\rho\,(|0\rangle \otimes I)$ of a $(1+n)$-qubit
matrix. -/
def upperLeftBlock {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) : Matrix ι ι ℂ :=
  fun i j => ρ (false, i) (false, j)

/-- Upper-right block $(\langle 0| \otimes I)\,\rho\,(|1\rangle \otimes I)$ of a $(1+n)$-qubit
matrix (Definition 2, `main.tex:92`). -/
def upperRightBlock {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) : Matrix ι ι ℂ :=
  fun i j => ρ (false, i) (true, j)

/-- Lower-left block $(\langle 1| \otimes I)\,\rho\,(|0\rangle \otimes I)$ of a $(1+n)$-qubit
matrix. -/
def lowerLeftBlock {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) : Matrix ι ι ℂ :=
  fun i j => ρ (true, i) (false, j)

/-- Lower-right block $(\langle 1| \otimes I)\,\rho\,(|1\rangle \otimes I)$ of a $(1+n)$-qubit
matrix. -/
def lowerRightBlock {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) : Matrix ι ι ℂ :=
  fun i j => ρ (true, i) (true, j)

theorem upperLeftBlock_apply {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) (i j : ι) :
    upperLeftBlock ρ i j = ρ (false, i) (false, j) := by
  rfl

theorem upperRightBlock_apply {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) (i j : ι) :
    upperRightBlock ρ i j = ρ (false, i) (true, j) := by
  rfl

theorem lowerLeftBlock_apply {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) (i j : ι) :
    lowerLeftBlock ρ i j = ρ (true, i) (false, j) := by
  rfl

theorem lowerRightBlock_apply {ι : Type*} (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) (i j : ι) :
    lowerRightBlock ρ i j = ρ (true, i) (true, j) := by
  rfl

/-- Assemble a block-diagonal $(1+n)$-qubit matrix $\mathrm{diag}(K, L)$ (Eq. `\label{channel}`,
`main.tex:104-110`). -/
def blockDiag {ι : Type*} (K L : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  fun p q => if p.1 = q.1 then (if p.1 then L p.2 q.2 else K p.2 q.2) else 0

theorem blockDiag_apply {ι : Type*} (K L : Matrix ι ι ℂ) (p q : Bool × ι) :
    blockDiag K L p q = if p.1 = q.1 then (if p.1 then L p.2 q.2 else K p.2 q.2) else 0 := by
  rfl

theorem blockDiag_conjTranspose {ι : Type*} (K L : Matrix ι ι ℂ) :
    (blockDiag K L)ᴴ = blockDiag Kᴴ Lᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [blockDiag_apply, conjTranspose_apply]

theorem blockDiag_mul_blockDiag {ι : Type*} [Fintype ι] (K₁ L₁ K₂ L₂ : Matrix ι ι ℂ) :
    blockDiag K₁ L₁ * blockDiag K₂ L₂ = blockDiag (K₁ * K₂) (L₁ * L₂) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [blockDiag_apply, Matrix.mul_apply, Fintype.sum_prod_type]

theorem blockDiag_one {ι : Type*} [DecidableEq ι] :
    blockDiag (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [blockDiag_apply, Matrix.one_apply]

theorem blockDiag_add {ι : Type*} (K₁ L₁ K₂ L₂ : Matrix ι ι ℂ) :
    blockDiag K₁ L₁ + blockDiag K₂ L₂ = blockDiag (K₁ + K₂) (L₁ + L₂) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [blockDiag_apply]

theorem blockDiag_sum {ι α : Type*} (s : Finset α) (K L : α → Matrix ι ι ℂ) :
    ∑ a ∈ s, blockDiag (K a) (L a) = blockDiag (∑ a ∈ s, K a) (∑ a ∈ s, L a) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [blockDiag_apply, Matrix.sum_apply]

theorem upperRightBlock_blockDiag_mul_conjTranspose {ι : Type*} [Fintype ι]
    (K L : Matrix ι ι ℂ) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    upperRightBlock (blockDiag K L * ρ * (blockDiag K L)ᴴ) = K * upperRightBlock ρ * Lᴴ := by
  ext i j
  simp only [upperRightBlock_apply, blockDiag_conjTranspose, Matrix.mul_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, blockDiag_apply, Bool.false_eq_true, ↓reduceIte,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_zero]

theorem upperLeftBlock_blockDiag_mul_conjTranspose {ι : Type*} [Fintype ι]
    (K L : Matrix ι ι ℂ) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    upperLeftBlock (blockDiag K L * ρ * (blockDiag K L)ᴴ) = K * upperLeftBlock ρ * Kᴴ := by
  ext i j
  simp only [upperLeftBlock_apply, blockDiag_conjTranspose, Matrix.mul_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, blockDiag_apply, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, mul_zero]

theorem lowerRightBlock_blockDiag_mul_conjTranspose {ι : Type*} [Fintype ι]
    (K L : Matrix ι ι ℂ) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    lowerRightBlock (blockDiag K L * ρ * (blockDiag K L)ᴴ) = L * lowerRightBlock ρ * Lᴴ := by
  ext i j
  simp only [lowerRightBlock_apply, blockDiag_conjTranspose, Matrix.mul_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, blockDiag_apply, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, mul_zero]

/-- **Non-diagonal density matrix encoding ($\gamma$-NDME)** (Definition 2, `main.tex:90-93`):
a $(1+n)$-qubit density matrix $\rho_O$ satisfies $(\langle 0| \otimes I)\rho_O(|1\rangle \otimes I)
= \gamma O$ with $\gamma > 0$. -/
structure IsNDME {ι : Type*} [Fintype ι] (ρ : Matrix (Bool × ι) (Bool × ι) ℂ)
    (O : Matrix ι ι ℂ) (γ : ℝ) : Prop where
  /-- $\rho$ is a valid $(1+n)$-qubit density matrix. -/
  density : IsDensityMatrix ρ
  /-- The encoding factor $\gamma$ is strictly positive. -/
  gamma_pos : 0 < γ
  /-- The upper-right block equals $\gamma O$. -/
  upperRight_eq : upperRightBlock ρ = (γ : ℂ) • O

/-- For any $\gamma$-NDME of $O$, Hermiticity forces the lower-left block to equal
$\gamma O^\dagger$ (Eq. `main.tex:96-99`). -/
theorem lowerLeftBlock_of_isNDME {ι : Type*} [Fintype ι] {ρ : Matrix (Bool × ι) (Bool × ι) ℂ}
    {O : Matrix ι ι ℂ} {γ : ℝ} (h : IsNDME ρ O γ) :
    lowerLeftBlock ρ = (γ : ℂ) • Oᴴ := by
  ext i j
  have hH := h.density.posSemidef.isHermitian
  have hij : ρ (true, i) (false, j) = star (ρ (false, j) (true, i)) := by
    have := congrFun (congrFun hH.eq (true, i)) (false, j)
    simpa [conjTranspose_apply] using this.symm
  have hur := congrFun (congrFun h.upperRight_eq j) i
  simp only [upperRightBlock_apply, Matrix.smul_apply, smul_eq_mul] at hur
  simp only [lowerLeftBlock_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply, hij, hur,
    star_mul', Complex.star_def, Complex.conj_ofReal]

/-- A **block-diagonal quantum channel** of the form Eq. `\label{channel}` (`main.tex:103-112`):
$\mathcal{C}[\rho] = \sum_i \mathrm{diag}(K_i, L_i)\,\rho\,\mathrm{diag}(K_i^\dagger, L_i^\dagger)$
with Kraus completeness $\sum_i K_i^\dagger K_i = \sum_i L_i^\dagger L_i = I$. -/
structure BlockDiagChannel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Number of Kraus operators in the channel. -/
  numKraus : ℕ
  /-- Upper-block Kraus operators $K_i$. -/
  K : Fin numKraus → Matrix ι ι ℂ
  /-- Lower-block Kraus operators $L_i$. -/
  L : Fin numKraus → Matrix ι ι ℂ
  /-- Trace-preservation condition $\sum_i K_i^\dagger K_i = I$. -/
  sum_K_mul : ∑ i, (K i)ᴴ * K i = 1
  /-- Trace-preservation condition $\sum_i L_i^\dagger L_i = I$. -/
  sum_L_mul : ∑ i, (L i)ᴴ * L i = 1

namespace BlockDiagChannel

/-- Identity block-diagonal channel with 1 Kraus operator $(I, I)$. -/
def id (ι : Type*) [Fintype ι] [DecidableEq ι] : BlockDiagChannel ι where
  numKraus := 1
  K := fun _ => 1
  L := fun _ => 1
  sum_K_mul := by simp
  sum_L_mul := by simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $i$-th block-diagonal Kraus operator $\mathrm{diag}(K_i, L_i)$. -/
def kraus (C : BlockDiagChannel ι) (i : Fin C.numKraus) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  blockDiag (C.K i) (C.L i)

/-- The block-diagonal Kraus operators satisfy the CPTP completeness relation
$\sum_i M_i^\dagger M_i = I$. -/
theorem sum_kraus_conjTranspose_mul (C : BlockDiagChannel ι) :
    ∑ i, (C.kraus i)ᴴ * C.kraus i = 1 := by
  simp only [kraus, blockDiag_conjTranspose, blockDiag_mul_blockDiag, blockDiag_sum,
    C.sum_K_mul, C.sum_L_mul, blockDiag_one]

/-- Apply a block-diagonal quantum channel $\mathcal{C}[\rho]$ (Eq. `\label{channel}`,
`main.tex:104-110`). -/
def apply (C : BlockDiagChannel ι) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  ∑ i, C.kraus i * ρ * (C.kraus i)ᴴ

theorem kraus_eq_blockDiag (C : BlockDiagChannel ι) (i : Fin C.numKraus) :
    C.kraus i = blockDiag (C.K i) (C.L i) := by
  rfl

theorem apply_eq_sum (C : BlockDiagChannel ι) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    C.apply ρ = ∑ i, C.kraus i * ρ * (C.kraus i)ᴴ := by
  rfl

theorem apply_add (C : BlockDiagChannel ι) (ρ σ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    C.apply (ρ + σ) = C.apply ρ + C.apply σ := by
  simp [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem apply_smul (C : BlockDiagChannel ι) (c : ℂ) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    C.apply (c • ρ) = c • C.apply ρ := by
  simp [apply, Finset.smul_sum]

/-- Every block-diagonal quantum channel is positive and trace-preserving, hence maps density
matrices to density matrices (`main.tex:112`). -/
theorem isDensityMatrix_apply (C : BlockDiagChannel ι) {ρ : Matrix (Bool × ι) (Bool × ι) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (C.apply ρ) := by
  refine ⟨?_, ?_⟩
  · exact Matrix.posSemidef_sum _ fun i _ => hρ.posSemidef.mul_mul_conjTranspose_same (C.kraus i)
  · calc
      (C.apply ρ).trace = ∑ i, (C.kraus i * ρ * (C.kraus i)ᴴ).trace := by
        simp [apply, Matrix.trace_sum]
      _ = ∑ i, ((C.kraus i)ᴴ * C.kraus i * ρ).trace := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.trace_mul_cycle]
      _ = ((∑ i, (C.kraus i)ᴴ * C.kraus i) * ρ).trace := by
        rw [← Matrix.trace_sum, ← Finset.sum_mul]
      _ = 1 := by
        rw [C.sum_kraus_conjTranspose_mul, Matrix.one_mul, hρ.trace_eq_one]

/-- Action of $\mathcal{C}$ on the upper-right block: $(\mathcal{C}[\rho])_{01} = \sum_i K_i
\rho_{01} L_i^\dagger$ (`main.tex:114-117`). -/
theorem upperRightBlock_apply (C : BlockDiagChannel ι) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    upperRightBlock (C.apply ρ) = ∑ i, C.K i * upperRightBlock ρ * (C.L i)ᴴ := by
  ext a b
  change (∑ i, C.kraus i * ρ * (C.kraus i)ᴴ) (false, a) (true, b) = _
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change upperRightBlock (blockDiag (C.K i) (C.L i) * ρ * (blockDiag (C.K i) (C.L i))ᴴ) a b = _
  exact congrFun (congrFun (upperRightBlock_blockDiag_mul_conjTranspose (C.K i) (C.L i) ρ) a) b

/-- The vectorized Kraus operator $\sum_i K_i \otimes L_i^*$ associated with $\mathcal{C}$
(`main.tex:121-126`). -/
def kroneckerOp (C : BlockDiagChannel ι) : Matrix (ι × ι) (ι × ι) ℂ :=
  ∑ i, C.K i ⊗ₖ entryConj (C.L i)

theorem kroneckerOp_eq_sum (C : BlockDiagChannel ι) :
    C.kroneckerOp = ∑ i, C.K i ⊗ₖ entryConj (C.L i) := by
  rfl

theorem id_apply (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) : (BlockDiagChannel.id ι).apply ρ = ρ := by
  rw [apply]
  change ∑ _ : Fin 1, blockDiag (1 : Matrix ι ι ℂ) 1 * ρ * (blockDiag 1 1)ᴴ = ρ
  simp [blockDiag_one]

theorem id_kroneckerOp : (BlockDiagChannel.id ι).kroneckerOp = 1 := by
  rw [kroneckerOp]
  change ∑ _ : Fin 1, (1 : Matrix ι ι ℂ) ⊗ₖ entryConj (1 : Matrix ι ι ℂ) = 1
  simp [entryConj_one]

/-- Sequential composition `C₂.comp C₁` applying `C₁` first and then `C₂`. -/
def comp (C₂ C₁ : BlockDiagChannel ι) : BlockDiagChannel ι where
  numKraus := C₂.numKraus * C₁.numKraus
  K := fun idx =>
    let p := finProdFinEquiv.symm idx
    C₂.K p.1 * C₁.K p.2
  L := fun idx =>
    let p := finProdFinEquiv.symm idx
    C₂.L p.1 * C₁.L p.2
  sum_K_mul := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin C₂.numKraus × Fin C₁.numKraus =>
        (C₂.K p.1 * C₁.K p.2)ᴴ * (C₂.K p.1 * C₁.K p.2)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    have hstep (j : Fin C₁.numKraus) :
        ∑ i : Fin C₂.numKraus, (C₂.K i * C₁.K j)ᴴ * (C₂.K i * C₁.K j) = (C₁.K j)ᴴ * C₁.K j := by
      have hterm (i : Fin C₂.numKraus) :
          (C₂.K i * C₁.K j)ᴴ * (C₂.K i * C₁.K j) = (C₁.K j)ᴴ * ((C₂.K i)ᴴ * C₂.K i) * C₁.K j := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, C₂.sum_K_mul, Matrix.mul_one]
    simp_rw [hstep, C₁.sum_K_mul]
  sum_L_mul := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin C₂.numKraus × Fin C₁.numKraus =>
        (C₂.L p.1 * C₁.L p.2)ᴴ * (C₂.L p.1 * C₁.L p.2)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    have hstep (j : Fin C₁.numKraus) :
        ∑ i : Fin C₂.numKraus, (C₂.L i * C₁.L j)ᴴ * (C₂.L i * C₁.L j) = (C₁.L j)ᴴ * C₁.L j := by
      have hterm (i : Fin C₂.numKraus) :
          (C₂.L i * C₁.L j)ᴴ * (C₂.L i * C₁.L j) = (C₁.L j)ᴴ * ((C₂.L i)ᴴ * C₂.L i) * C₁.L j := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, C₂.sum_L_mul, Matrix.mul_one]
    simp_rw [hstep, C₁.sum_L_mul]

theorem comp_apply (C₂ C₁ : BlockDiagChannel ι) (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    (C₂.comp C₁).apply ρ = C₂.apply (C₁.apply ρ) := by
  change ∑ idx : Fin (C₂.numKraus * C₁.numKraus),
      blockDiag (C₂.K (finProdFinEquiv.symm idx).1 * C₁.K (finProdFinEquiv.symm idx).2)
        (C₂.L (finProdFinEquiv.symm idx).1 * C₁.L (finProdFinEquiv.symm idx).2) * ρ *
      (blockDiag (C₂.K (finProdFinEquiv.symm idx).1 * C₁.K (finProdFinEquiv.symm idx).2)
        (C₂.L (finProdFinEquiv.symm idx).1 * C₁.L (finProdFinEquiv.symm idx).2))ᴴ =
    C₂.apply (C₁.apply ρ)
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin C₂.numKraus × Fin C₁.numKraus =>
      blockDiag (C₂.K p.1 * C₁.K p.2) (C₂.L p.1 * C₁.L p.2) * ρ *
        (blockDiag (C₂.K p.1 * C₁.K p.2) (C₂.L p.1 * C₁.L p.2))ᴴ) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, apply, apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kraus, ← blockDiag_mul_blockDiag, conjTranspose_mul, Matrix.mul_assoc]

theorem kroneckerOp_comp (C₂ C₁ : BlockDiagChannel ι) :
    (C₂.comp C₁).kroneckerOp = C₂.kroneckerOp * C₁.kroneckerOp := by
  change ∑ idx : Fin (C₂.numKraus * C₁.numKraus),
      (C₂.K (finProdFinEquiv.symm idx).1 * C₁.K (finProdFinEquiv.symm idx).2) ⊗ₖ
        entryConj (C₂.L (finProdFinEquiv.symm idx).1 * C₁.L (finProdFinEquiv.symm idx).2) =
    C₂.kroneckerOp * C₁.kroneckerOp
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin C₂.numKraus × Fin C₁.numKraus =>
      (C₂.K p.1 * C₁.K p.2) ⊗ₖ entryConj (C₂.L p.1 * C₁.L p.2)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, kroneckerOp, kroneckerOp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entryConj_mul, mul_kronecker_mul]

/-- Convex combination $p \mathcal{C}_1 + (1 - p) \mathcal{C}_2$ of two block-diagonal quantum
channels for $p \in [0, 1]$. -/
noncomputable def mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C₁ C₂ : BlockDiagChannel ι) : BlockDiagChannel ι where
  numKraus := C₁.numKraus + C₂.numKraus
  K := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
    | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j
  L := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
    | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j
  sum_K_mul := by
    have hrew := Fintype.sum_equiv finSumFinEquiv.symm
      (fun idx : Fin (C₁.numKraus + C₂.numKraus) =>
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)ᴴ *
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j))
      (fun s : Fin C₁.numKraus ⊕ Fin C₂.numKraus =>
        match s with
        | Sum.inl i => (((Real.sqrt p : ℝ) : ℂ) • C₁.K i)ᴴ * (((Real.sqrt p : ℝ) : ℂ) • C₁.K i)
        | Sum.inr j =>
          (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)ᴴ *
            (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j))
      (fun idx => by cases finSumFinEquiv.symm idx <;> rfl)
    rw [hrew, Fintype.sum_sum_type]
    have h1 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have h2 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
        ((1 - p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Finset.smul_sum, C₁.sum_K_mul, C₂.sum_K_mul, h1, h2,
      ← add_smul]
    push_cast
    simp
  sum_L_mul := by
    have hrew := Fintype.sum_equiv finSumFinEquiv.symm
      (fun idx : Fin (C₁.numKraus + C₂.numKraus) =>
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j)ᴴ *
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j))
      (fun s : Fin C₁.numKraus ⊕ Fin C₂.numKraus =>
        match s with
        | Sum.inl i => (((Real.sqrt p : ℝ) : ℂ) • C₁.L i)ᴴ * (((Real.sqrt p : ℝ) : ℂ) • C₁.L i)
        | Sum.inr j =>
          (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j)ᴴ *
            (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j))
      (fun idx => by cases finSumFinEquiv.symm idx <;> rfl)
    rw [hrew, Fintype.sum_sum_type]
    have h1 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have h2 : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
        ((1 - p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Finset.smul_sum, C₁.sum_L_mul, C₂.sum_L_mul, h1, h2,
      ← add_smul]
    push_cast
    simp

theorem mix_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C₁ C₂ : BlockDiagChannel ι)
    (ρ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    (mix p hp0 hp1 C₁ C₂).apply ρ = (p : ℂ) • C₁.apply ρ + ((1 - p : ℝ) : ℂ) • C₂.apply ρ := by
  have hbd (c : ℂ) (K L : Matrix ι ι ℂ) : blockDiag (c • K) (c • L) = c • blockDiag K L := by
    ext ⟨a, x⟩ ⟨b, y⟩; cases a <;> cases b <;> simp [blockDiag_apply]
  have hp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have h1p : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
      ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  change ∑ idx : Fin (C₁.numKraus + C₂.numKraus),
      blockDiag
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j) * ρ *
      (blockDiag
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j))ᴴ =
    (p : ℂ) • C₁.apply ρ + ((1 - p : ℝ) : ℂ) • C₂.apply ρ
  have hrew := Fintype.sum_equiv finSumFinEquiv.symm
    (fun idx : Fin (C₁.numKraus + C₂.numKraus) =>
      blockDiag
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j) * ρ *
      (blockDiag
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)
        (match finSumFinEquiv.symm idx with
          | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
          | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j))ᴴ)
    (fun s : Fin C₁.numKraus ⊕ Fin C₂.numKraus =>
      match s with
      | Sum.inl i =>
        blockDiag (((Real.sqrt p : ℝ) : ℂ) • C₁.K i) (((Real.sqrt p : ℝ) : ℂ) • C₁.L i) * ρ *
          (blockDiag (((Real.sqrt p : ℝ) : ℂ) • C₁.K i) (((Real.sqrt p : ℝ) : ℂ) • C₁.L i))ᴴ
      | Sum.inr j =>
        blockDiag (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)
            (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j) * ρ *
          (blockDiag (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j)
            (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j))ᴴ)
    (fun idx => by cases finSumFinEquiv.symm idx <;> rfl)
  rw [hrew, Fintype.sum_sum_type, apply, apply]
  congr 1
  · simp only [kraus, hbd, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum, hp]
  · simp only [kraus, hbd, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum, h1p]

theorem kroneckerOp_mix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C₁ C₂ : BlockDiagChannel ι) :
    (mix p hp0 hp1 C₁ C₂).kroneckerOp =
      (p : ℂ) • C₁.kroneckerOp + ((1 - p : ℝ) : ℂ) • C₂.kroneckerOp := by
  have hp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have h1p : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
      ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  change ∑ idx : Fin (C₁.numKraus + C₂.numKraus),
      (match finSumFinEquiv.symm idx with
        | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
        | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j) ⊗ₖ
      entryConj (match finSumFinEquiv.symm idx with
        | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
        | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j) =
    (p : ℂ) • C₁.kroneckerOp + ((1 - p : ℝ) : ℂ) • C₂.kroneckerOp
  have hrew := Fintype.sum_equiv finSumFinEquiv.symm
    (fun idx : Fin (C₁.numKraus + C₂.numKraus) =>
      (match finSumFinEquiv.symm idx with
        | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.K i
        | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j) ⊗ₖ
      entryConj (match finSumFinEquiv.symm idx with
        | Sum.inl i => ((Real.sqrt p : ℝ) : ℂ) • C₁.L i
        | Sum.inr j => ((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j))
    (fun s : Fin C₁.numKraus ⊕ Fin C₂.numKraus =>
      match s with
      | Sum.inl i => (((Real.sqrt p : ℝ) : ℂ) • C₁.K i) ⊗ₖ
          entryConj (((Real.sqrt p : ℝ) : ℂ) • C₁.L i)
      | Sum.inr j => (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.K j) ⊗ₖ
          entryConj (((Real.sqrt (1 - p) : ℝ) : ℂ) • C₂.L j))
    (fun idx => by cases finSumFinEquiv.symm idx <;> rfl)
  rw [hrew, Fintype.sum_sum_type, kroneckerOp, kroneckerOp]
  congr 1
  · simp only [entryConj_smul, Complex.star_def, Complex.conj_ofReal, smul_kronecker,
      kronecker_smul, smul_smul, ← Finset.smul_sum, hp]
  · simp only [entryConj_smul, Complex.star_def, Complex.conj_ofReal, smul_kronecker,
      kronecker_smul, smul_smul, ← Finset.smul_sum, h1p]

end BlockDiagChannel

/-- Vectorization identity for a single Kraus pair: $\mathcal{V}[K O L^\dagger] = (K \otimes L^*)
\mathcal{V}[O]$. -/
theorem vectorize_mul_conjTranspose {ι : Type*} [Fintype ι] (K O L : Matrix ι ι ℂ) :
    (vectorize (K * O * Lᴴ)).ofLp = (K ⊗ₖ entryConj L) *ᵥ (vectorize O).ofLp := by
  funext ⟨a, b⟩
  simp only [vectorize_apply, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, entryConj_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Vectorized action of a block-diagonal channel on the upper-right block (Eq. `main.tex:121`):
$\mathcal{V}[\gamma \sum_i K_i O L_i^\dagger] =
\gamma (\sum_i K_i \otimes L_i^*) \mathcal{V}[O]$. -/
theorem vectorize_sum_kraus_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : BlockDiagChannel ι) (γ : ℂ) (O : Matrix ι ι ℂ) :
    (vectorize (γ • ∑ i, C.K i * O * (C.L i)ᴴ)).ofLp =
      γ • (C.kroneckerOp *ᵥ (vectorize O).ofLp) := by
  rw [vectorize_smul, vectorize_sum]
  funext p
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    BlockDiagChannel.kroneckerOp, sum_mulVec, vectorize_mul_conjTranspose]

/-- **Channel block encoding ($\eta$-CBE)** (Definition 3, `main.tex:124-127`):
a block-diagonal channel $\mathcal{C}$ satisfies $\sum_i K_i \otimes L_i^* = \eta Q$ with
$\eta > 0$. -/
structure IsCBE {ι : Type*} [Fintype ι] [DecidableEq ι] (C : BlockDiagChannel ι)
    (Q : Matrix (ι × ι) (ι × ι) ℂ) (η : ℝ) : Prop where
  /-- The block-encoding scaling factor $\eta$ is strictly positive. -/
  eta_pos : 0 < η
  /-- The vectorized Kraus sum equals $\eta Q$. -/
  kronecker_eq : C.kroneckerOp = (η : ℂ) • Q

theorem IsCBE.comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₁ C₂ : BlockDiagChannel ι} {Q₁ Q₂ : Matrix (ι × ι) (ι × ι) ℂ} {η₁ η₂ : ℝ}
    (h₂ : IsCBE C₂ Q₂ η₂) (h₁ : IsCBE C₁ Q₁ η₁) :
    IsCBE (C₂.comp C₁) (Q₂ * Q₁) (η₂ * η₁) where
  eta_pos := mul_pos h₂.eta_pos h₁.eta_pos
  kronecker_eq := by
    rw [BlockDiagChannel.kroneckerOp_comp, h₂.kronecker_eq, h₁.kronecker_eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

/-! ### Section 2.3: $I$ as $|0\rangle$ and $X$ as $|1\rangle$ -/

/-- The $n$-qubit Hadamard matrix $H^{\otimes n}$, with entries $2^{-n/2} (-1)^{x \cdot y}$. -/
noncomputable def hadamardN (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (x ⬝ᵥ y) : ℂ)

theorem hadamardN_apply (n : ℕ) (y x : Fin n → Bool) :
    hadamardN n y x = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (x ⬝ᵥ y) : ℂ) := by
  rfl

theorem hadamardN_isHermitian (n : ℕ) : (hadamardN n).IsHermitian := by
  ext y x
  simp [conjTranspose_apply, hadamardN_apply, dotProduct_comm, Complex.conj_ofReal]

theorem hadamardN_mul_self (n : ℕ) : hadamardN n * hadamardN n = 1 := by
  ext y z
  simp only [Matrix.mul_apply, hadamardN_apply, Matrix.one_apply]
  have hsum :
      ∑ x : Fin n → Bool,
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (x ⬝ᵥ y) : ℂ)) *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (z ⬝ᵥ x) : ℂ)) =
        (((2 ^ n : ℝ)⁻¹ : ℂ)) *
          ((∑ x : Fin n → Bool, signVal (y ⬝ᵥ x) * signVal (z ⬝ᵥ x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul, dotProduct_comm x y, ← inv_sqrt_two_pow_mul_self n]
    ring
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct y z, Fintype.card_fin]
  split_ifs with h
  · push_cast
    have h2 : ((2 : ℂ) ^ n) ≠ 0 := by positivity
    exact inv_mul_cancel₀ h2
  · simp

theorem hadamardN_mem_unitaryGroup (n : ℕ) :
    hadamardN n ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (hadamardN_isHermitian n).mem_unitaryGroup_of_mul_self (hadamardN_mul_self n)

/-- `hadamardN n` agrees with `Cslib.Quantum.hadamardTransform` on `Qubits n`. -/
theorem hadamardN_mulVec_eq_hadamardTransform (n : ℕ) (ψ : Qubits n) :
    hadamardN n *ᵥ ψ.ofLp =
      (hadamardTransform (Equiv.prodPUnit (Fin n → Bool)).symm ψ).ofLp := by
  funext y
  simp only [mulVec, dotProduct, hadamardN_apply, hadamardTransform_apply, Fintype.card_fin,
    Equiv.symm_symm, Equiv.prodPUnit_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.prodPUnit_symm_apply]
  ring

/-- The single-qubit Bell circuit $U_B = (H \otimes I)\,\mathrm{CNOT}$ (`main.tex:134`). -/
noncomputable def bellCircuit1 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) * Gate.cnotMatrix

theorem bellCircuit1_mem_unitaryGroup : bellCircuit1 ∈ unitaryGroup (Bool × Bool) ℂ :=
  (unitaryGroup (Bool × Bool) ℂ).mul_mem
    (kronecker_mem_unitary Gate.hadamardMatrix_mem_unitaryGroup (one_mem _))
    Gate.cnotMatrix_mem_unitaryGroup

/-- $U_B |\Phi^+\rangle = |00\rangle$ (`main.tex:136`). -/
theorem bellCircuit1_bellPhiPlus :
    bellCircuit1 *ᵥ bellPhiPlus.ofLp = (ket (false, false)).ofLp := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  funext ⟨a, b⟩
  cases a <;> cases b
  · simp only [bellCircuit1, bellPhiPlus, bell_apply, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.mul_apply,
      kroneckerMap_apply, Matrix.one_apply, ket_apply]
    simp only [Bool.false_and, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_true, Bool.not_false, and_self, and_false, false_and,
      ↓reduceIte, mul_one, mul_zero, one_mul, add_zero, zero_add, Complex.ofReal_inv]
    rw [h2]
    norm_num
  · simp [bellCircuit1, bellPhiPlus, bell_apply, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]
  · simp [bellCircuit1, bellPhiPlus, bell_apply, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]
  · simp [bellCircuit1, bellPhiPlus, bell_apply, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]

/-- $U_B |\Psi^+\rangle = |01\rangle$ (`main.tex:136`). -/
theorem bellCircuit1_bellPsiPlus :
    bellCircuit1 *ᵥ bellPsiPlus.ofLp = (ket (false, true)).ofLp := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  funext ⟨a, b⟩
  cases a <;> cases b
  · simp [bellCircuit1, bellPsiPlus, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]
  · simp only [bellCircuit1, bellPsiPlus, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.mul_apply,
      kroneckerMap_apply, Matrix.one_apply, ket_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    simp only [Bool.false_and, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
      Bool.true_eq_false, Bool.not_true, Bool.not_false, Prod.mk.injEq, and_self,
      and_false, false_and, ↓reduceIte, mul_one, mul_zero, one_mul, add_zero, zero_add,
      Complex.ofReal_inv]
    rw [h2]
    norm_num
  · simp [bellCircuit1, bellPsiPlus, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]
  · simp [bellCircuit1, bellPsiPlus, Gate.hadamardMatrix, Gate.cnotMatrix_apply,
      mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]

/-- Transversal CNOT gate $\mathrm{CNOT}_{2n} = \mathrm{CNOT}_{1,n+1} \otimes \cdots \otimes
\mathrm{CNOT}_{n,2n}$ acting on `(a, b) ↦ (a, b + a)` (`main.tex:141, 498-500`). -/
def cnotN (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

theorem cnotN_apply (n : ℕ) (p q : (Fin n → Bool) × (Fin n → Bool)) :
    cnotN n p q = if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0 := by
  rfl

theorem cnotN_isHermitian (n : ℕ) : (cnotN n).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have hiff : (c = a ∧ d = b + a) ↔ (a = c ∧ b = d + c) := by
    constructor <;> rintro ⟨rfl, rfl⟩ <;> simp [Cslib.BitString.add_cancel_right]
  by_cases h : a = c ∧ b = d + c <;> simp [conjTranspose_apply, cnotN_apply, h, hiff]

theorem cnotN_mul_self (n : ℕ) : cnotN n * cnotN n = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, cnotN_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun u _ hu => by
    rw [Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]]) (by simp)]
  rw [Finset.sum_eq_single (b + a) (fun v _ hv => by
    have : ¬(b = v + a) := fun h => hv (by rw [h, Cslib.BitString.add_cancel_right])
    simp [this]) (by simp)]
  have h1 : b = b + a + a := (Cslib.BitString.add_cancel_right b a).symm
  rw [ite_eq_left ⟨rfl, h1⟩]
  by_cases hac : a = c
  · subst hac
    have hbd : (b + a = d + a) ↔ (b = d) := by
      constructor
      · intro h; have := congrArg (· + a) h; simpa [Cslib.BitString.add_cancel_right] using this
      · intro h; rw [h]
    simp [hbd]
  · simp [hac]

theorem cnotN_mem_unitaryGroup (n : ℕ) :
    cnotN n ∈ unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  (cnotN_isHermitian n).mem_unitaryGroup_of_mul_self (cnotN_mul_self n)

theorem cnotN_mulVec (n : ℕ) (v : (Fin n → Bool) × (Fin n → Bool) → ℂ)
    (a b : Fin n → Bool) :
    (cnotN n *ᵥ v) (a, b) = v (a, b + a) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, cnotN_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun u _ hu => by
    rw [Finset.sum_eq_zero fun w _ => by simp [Ne.symm hu]]) (by simp)]
  rw [Finset.sum_eq_single (b + a) (fun w _ hw => by
    have : ¬(b = w + a) := fun h => hw (by rw [h, Cslib.BitString.add_cancel_right])
    simp [this]) (by simp)]
  simp [Cslib.BitString.add_cancel_right]

/-- The $n$-copy Bell circuit $U_B^{\otimes n} = (H^{\otimes n} \otimes I_n)\,\mathrm{CNOT}_{2n}$
with the Hadamard register first and the target register second (`main.tex:141`). -/
noncomputable def bellCircuit (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  (hadamardN n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * cnotN n

theorem bellCircuit_mem_unitaryGroup (n : ℕ) :
    bellCircuit n ∈ unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  (unitaryGroup _ ℂ).mul_mem
    (kronecker_mem_unitary (hadamardN_mem_unitaryGroup n) (one_mem _))
    (cnotN_mem_unitaryGroup n)

theorem bellCircuit_mul_conjTranspose (n : ℕ) :
    bellCircuit n * (bellCircuit n)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff.mp (bellCircuit_mem_unitaryGroup n))

theorem bellCircuit_conjTranspose_mul (n : ℕ) :
    (bellCircuit n)ᴴ * bellCircuit n = 1 := by
  simpa [star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp (bellCircuit_mem_unitaryGroup n))

theorem bellCircuit_apply (n : ℕ) (a b c d : Fin n → Bool) :
    bellCircuit n (a, b) (c, d) =
      if b = d + c then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (c ⬝ᵥ a) : ℂ) else 0 := by
  simp only [bellCircuit, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    hadamardN_apply, Matrix.one_apply, cnotN_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single c (fun u _ hu => by
    rw [Finset.sum_eq_zero fun v _ => by simp [hu]]) (by simp)]
  rw [Finset.sum_eq_single b (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
  simp

theorem bellCircuit_mulVec (n : ℕ) (v : (Fin n → Bool) × (Fin n → Bool) → ℂ)
    (a b : Fin n → Bool) :
    (bellCircuit n *ᵥ v) (a, b) =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ∑ c : Fin n → Bool, (signVal (c ⬝ᵥ a) : ℂ) * v (c, b + c) := by
  rw [bellCircuit, ← mulVec_mulVec, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single b (fun d _ hd => by simp [kroneckerMap_apply, Ne.symm hd]) (by simp)]
  simp only [kroneckerMap_apply, hadamardN_apply, Matrix.one_apply_eq, mul_one, cnotN_mulVec]
  ring

/-- The **PQC mapping** $\mathcal{PQC}[O] = (\langle 0|^{\otimes n} \otimes I_n)\,U_B^{\otimes n}\,
\mathcal{V}[O]$ (`main.tex:138-141`). -/
noncomputable def pqcMap {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Qubits n :=
  WithLp.toLp 2 fun b => (bellCircuit n *ᵥ (vectorize O).ofLp) (0, b)

theorem pqcMap_apply {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (b : Fin n → Bool) :
    (pqcMap O).ofLp b =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ∑ c : Fin n → Bool, O c (b + c) := by
  simp only [pqcMap, bellCircuit_mulVec, vectorize_apply, dotProduct_zero, signVal_zero_bool,
    Complex.ofReal_one, one_mul]

theorem pqcMap_add {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pqcMap (A + B) = pqcMap A + pqcMap B := by
  ext b
  simp [pqcMap_apply, Finset.sum_add_distrib, mul_add]

theorem pqcMap_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pqcMap (c • A) = c • pqcMap A := by
  ext b
  simp only [pqcMap_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply, ← Finset.mul_sum]
  ring

theorem pqcMap_sum {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pqcMap (∑ a ∈ s, f a) = ∑ a ∈ s, pqcMap (f a) := by
  ext b
  simp only [pqcMap_apply, Matrix.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Action of $U_B^{\otimes n}$ on $\mathcal{V}[Q_\alpha]$:
$U_B^{\otimes n} \mathcal{V}[Q_\alpha] = 2^{n/2} |0\rangle^{\otimes n} |\alpha\rangle$. -/
theorem bellCircuit_vectorize_pauliXPow {n : ℕ} (α : Fin n → Bool) :
    bellCircuit n *ᵥ (vectorize (pauliXPow α)).ofLp =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ) • (ket ((0 : Fin n → Bool), α)).ofLp := by
  funext ⟨a, b⟩
  rw [bellCircuit_mulVec]
  simp only [vectorize_apply, pauliXPow_apply, Pi.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq]
  have hcond (c : Fin n → Bool) : (b + c = c + α) ↔ (b = α) := by
    rw [add_comm c α, add_left_inj]
  simp_rw [hcond]
  by_cases hb : b = α
  · subst hb
    simp only [↓reduceIte, mul_one, and_true]
    have hsum : ∑ c : Fin n → Bool, (signVal (c ⬝ᵥ a) : ℂ) =
        if a = 0 then (2 ^ n : ℂ) else 0 := by
      have h0 := sum_signVal_dotProduct_mul_signVal_dotProduct (0 : Fin n → Bool) a
      simp only [zero_dotProduct, signVal_zero_bool, one_mul, Fintype.card_fin] at h0
      have hcast : ∑ c : Fin n → Bool, (signVal (c ⬝ᵥ a) : ℂ) =
          ((∑ c : Fin n → Bool, signVal (a ⬝ᵥ c) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [dotProduct_comm]
      rw [hcast, show (∑ c : Fin n → Bool, signVal (a ⬝ᵥ c)) =
          if 0 = a then (2 : ℝ) ^ n else 0 from h0]
      by_cases ha : a = 0 <;> simp [ha, eq_comm]
    rw [hsum]
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, mul_one]
      have hpos : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
      have hsq : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) = (2 ^ n : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast; rfl
      rw [← hsq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos),
        Complex.ofReal_one, one_mul]
    · simp [ha]
  · simp [hb]

/-- $\mathcal{PQC}[Q_\alpha] = 2^{n/2} |\alpha\rangle$ (`main.tex:138-141`). -/
theorem pqcMap_pauliXPow {n : ℕ} (α : Fin n → Bool) :
    pqcMap (pauliXPow α) = ((Real.sqrt (2 ^ n) : ℝ) : ℂ) • ket α := by
  ext b
  change (bellCircuit n *ᵥ (vectorize (pauliXPow α)).ofLp) (0, b) = _
  rw [bellCircuit_vectorize_pauliXPow]
  simp [ket_apply]

/-- Single-qubit PQC mapping on $I$: $\mathcal{PQC}[I] = \sqrt{2}|0\rangle$
(Eq. `\label{ix01}`, `main.tex:138`). -/
theorem pqcMap_one_qubit :
    pqcMap (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) • ket (0 : Fin 1 → Bool) := by
  simpa [pauliXPow_zero] using pqcMap_pauliXPow (n := 1) 0

/-- Single-qubit PQC mapping on $X$: $\mathcal{PQC}[X] = \sqrt{2}|1\rangle$
(Eq. `\label{ix01}`, `main.tex:139`). -/
theorem pqcMap_pauliX_qubit :
    pqcMap (pauliXPow (fun _ : Fin 1 => true)) =
      ((Real.sqrt 2 : ℝ) : ℂ) • ket (fun _ : Fin 1 => true) := by
  simpa using pqcMap_pauliXPow (n := 1) (fun _ => true)

/-- **Pauli encoding of an $n$-qubit state** (Eq. `\label{s}`, `main.tex:145`):
$S(\psi) = 2^{-n/2} \sum_\alpha \psi_\alpha Q_\alpha$. -/
noncomputable def pauliEncode {n : ℕ} (ψ : Qubits n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • ∑ α : Fin n → Bool, ψ.ofLp α • pauliXPow α

theorem pauliEncode_eq_sum {n : ℕ} (ψ : Qubits n) :
    pauliEncode ψ =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • ∑ α : Fin n → Bool, ψ.ofLp α • pauliXPow α := by
  rfl

theorem pauliEncode_apply {n : ℕ} (ψ : Qubits n) (y z : Fin n → Bool) :
    pauliEncode ψ y z = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ψ.ofLp (y + z) := by
  simp only [pauliEncode, Matrix.smul_apply, Matrix.sum_apply, pauliXPow_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (y + z) (fun α _ hα => by
    have : ¬(z = y + α) := fun h => hα (by rw [h, Cslib.BitString.add_cancel_left])
    simp [this]) (by simp)]
  simp [Cslib.BitString.add_cancel_left]

theorem pauliEncode_add {n : ℕ} (ψ φ : Qubits n) :
    pauliEncode (ψ + φ) = pauliEncode ψ + pauliEncode φ := by
  ext y z
  simp [pauliEncode_apply, mul_add]

theorem pauliEncode_smul {n : ℕ} (c : ℂ) (ψ : Qubits n) :
    pauliEncode (c • ψ) = c • pauliEncode ψ := by
  ext y z
  simp only [pauliEncode_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem pauliEncode_ket {n : ℕ} (α : Fin n → Bool) :
    pauliEncode (ket α) = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α := by
  ext y z
  simp only [pauliEncode_apply, ket_apply, Matrix.smul_apply, pauliXPow_apply, smul_eq_mul]
  have hiff : (y + z = α) ↔ (z = y + α) := by
    constructor <;> intro h
    · rw [← h, Cslib.BitString.add_cancel_left]
    · rw [h, Cslib.BitString.add_cancel_left]
  simp [hiff]

theorem pauliEncode_injective {n : ℕ} : Function.Injective (pauliEncode (n := n)) := by
  intro ψ φ h
  ext α
  have h0 := congrFun (congrFun h 0) α
  simp only [pauliEncode_apply, zero_add] at h0
  have hne : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  exact mul_left_cancel₀ hne h0

/-- The PQC mapping inverts `pauliEncode`: $\mathcal{PQC}[S(\psi)] = |\psi\rangle$
(`main.tex:149`). -/
theorem pqcMap_pauliEncode {n : ℕ} (ψ : Qubits n) : pqcMap (pauliEncode ψ) = ψ := by
  rw [pauliEncode, pqcMap_smul, pqcMap_sum]
  simp_rw [pqcMap_smul, pqcMap_pauliXPow, smul_smul]
  have hfactor : ∀ α : Fin n → Bool,
      (ψ.ofLp α * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)) • ket α =
        ((Real.sqrt (2 ^ n) : ℝ) : ℂ) • (ψ.ofLp α • ket α) := fun α => by
    rw [smul_smul, mul_comm]
  simp_rw [hfactor, ← Finset.smul_sum, smul_smul, mul_comm (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ),
    sqrt_two_pow_mul_inv, one_smul, sum_smul_ket]

/-- Vectorized Bell-basis form of $S(\psi)$ (`main.tex:157`):
$U_B^{\otimes n} \mathcal{V}[S(\psi)] = |0\rangle^{\otimes n} \otimes |\psi\rangle$. -/
theorem bellCircuit_vectorize_pauliEncode {n : ℕ} (ψ : Qubits n) :
    bellCircuit n *ᵥ (vectorize (pauliEncode ψ)).ofLp =
      fun p => if p.1 = 0 then ψ.ofLp p.2 else 0 := by
  funext ⟨a, b⟩
  rw [pauliEncode, vectorize_smul, vectorize_sum]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, mulVec_smul, mulVec_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  have hterm (α : Fin n → Bool) :
      (bellCircuit n *ᵥ (vectorize (ψ.ofLp α • pauliXPow α)).ofLp) (a, b) =
        ψ.ofLp α * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) *
          (if a = 0 ∧ b = α then 1 else 0) := by
    rw [vectorize_smul, WithLp.ofLp_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      bellCircuit_vectorize_pauliXPow]
    simp [ket_apply]
  simp_rw [hterm]
  by_cases ha : a = 0
  · subst ha
    simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b (fun α _ hα => by simp [Ne.symm hα]) (by simp)]
    simp only [↓reduceIte]
    rw [← mul_assoc, mul_comm (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) (ψ.ofLp b), mul_assoc,
      mul_comm (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ), sqrt_two_pow_mul_inv, mul_one]
  · simp [ha]

/-- The uniform superposition state $|+\rangle^{\otimes n} = 2^{-n/2}\sum_\alpha |\alpha\rangle$. -/
noncomputable def plusState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun _ => (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)

theorem plusState_apply (n : ℕ) (x : Fin n → Bool) :
    (plusState n).ofLp x = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  rfl

theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [plusState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

theorem hadamardN_mulVec_ket_zero (n : ℕ) :
    hadamardN n *ᵥ (ket (0 : Fin n → Bool)).ofLp = (plusState n).ofLp := by
  funext y
  simp [mulVec, dotProduct, hadamardN_apply, ket_apply, plusState_apply, signVal_zero_bool]

theorem hadamardN_mulVec_plusState (n : ℕ) :
    hadamardN n *ᵥ (plusState n).ofLp = (ket (0 : Fin n → Bool)).ofLp := by
  rw [← hadamardN_mulVec_ket_zero n, mulVec_mulVec, hadamardN_mul_self, one_mulVec]

/-- The Pauli encoding of $|+\rangle^{\otimes n}$ is $|+\rangle\langle +|^{\otimes n}$. -/
theorem pauliEncode_plusState (n : ℕ) :
    pauliEncode (plusState n) = pureState (plusState n) := by
  ext y z
  simp only [pauliEncode_apply, plusState_apply, pureState_apply, Complex.star_def,
    Complex.conj_ofReal]

/-- The single-qubit $|+\rangle$ state on `Bool`. -/
noncomputable def plusQubit : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem plusQubit_apply (b : Bool) : plusQubit.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

theorem norm_plusQubit : ‖plusQubit‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [plusQubit, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, nsmul_eq_mul]
  norm_num

/-- The $(1+n)$-qubit product state $|+\rangle^{\otimes (n+1)}$ on `Bool × (Fin n → Bool)`. -/
noncomputable def plusStateAnc (n : ℕ) : EuclideanSpace ℂ (Bool × (Fin n → Bool)) :=
  WithLp.toLp 2 fun p => plusQubit.ofLp p.1 * (plusState n).ofLp p.2

theorem plusStateAnc_apply (n : ℕ) (p : Bool × (Fin n → Bool)) :
    (plusStateAnc n).ofLp p =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  rfl

theorem norm_plusStateAnc (n : ℕ) : ‖plusStateAnc n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  have hsum : ∑ b : Bool, ∑ x : Fin n → Bool, ‖plusQubit.ofLp b * (plusState n).ofLp x‖ ^ 2 =
      (∑ b : Bool, ‖plusQubit.ofLp b‖ ^ 2) * ∑ x : Fin n → Bool, ‖(plusState n).ofLp x‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (∑ b : Bool, ∑ x : Fin n → Bool, ‖(plusStateAnc n).ofLp (b, x)‖ ^ 2) =
      (∑ b : Bool, ‖plusQubit.ofLp b‖ ^ 2) * ∑ x : Fin n → Bool, ‖(plusState n).ofLp x‖ ^ 2
    from hsum, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
    norm_plusQubit, norm_plusState]
  norm_num

theorem pureState_plusStateAnc_eq_kronecker (n : ℕ) :
    pureState (plusStateAnc n) = pureState plusQubit ⊗ₖ pureState (plusState n) := by
  ext ⟨a, y⟩ ⟨b, z⟩
  simp only [pureState_apply, plusStateAnc, kroneckerMap_apply, star_mul']
  ring

/-- Example (`main.tex:151`): $\rho_S = |+\rangle\langle +|^{\otimes (n+1)}$ is a
$\frac{1}{2}$-NDME of `pauliEncode (plusState n)`. -/
theorem isNDME_pureState_plusState (n : ℕ) :
    IsNDME (pureState (plusStateAnc n)) (pauliEncode (plusState n)) (1 / 2) where
  density := isDensityMatrix_pureState (norm_plusStateAnc n)
  gamma_pos := by norm_num
  upperRight_eq := by
    ext y z
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [pauliEncode_plusState]
    simp only [upperRightBlock_apply, pureState_plusStateAnc_eq_kronecker, kroneckerMap_apply,
      pureState_apply, plusQubit, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, h2]
    push_cast
    rfl

/-! ### Section 2.4: Operations -/

/-- Target operator $U_B^{\dagger \otimes n} (F_0 \otimes V) U_B^{\otimes n}$ in Eq. `\label{po}`
(`main.tex:161`). -/
noncomputable def pqcTargetOp {n : ℕ} (F₀ V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  (bellCircuit n)ᴴ * (F₀ ⊗ₖ V) * bellCircuit n

theorem pqcTargetOp_eq_mul {n : ℕ} (F₀ V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pqcTargetOp F₀ V = (bellCircuit n)ᴴ * (F₀ ⊗ₖ V) * bellCircuit n := by
  rfl

/-- **PQC operation specification** (Eq. `\label{po}`, `main.tex:161-163`):
a block-diagonal channel $\mathcal{C}$ implements $\eta V$ in PQC if there exists an auxiliary
operator $F_0$ fixing $|0\rangle^{\otimes n}$ such that $\mathcal{C}$ is an $\eta$-CBE of
$U_B^{\dagger \otimes n} (F_0 \otimes V) U_B^{\otimes n}$. -/
def IsPQCOp {n : ℕ} (C : BlockDiagChannel (Fin n → Bool))
    (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (η : ℝ) : Prop :=
  ∃ F₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
    F₀ *ᵥ (ket (0 : Fin n → Bool)).ofLp = (ket (0 : Fin n → Bool)).ofLp ∧
    IsCBE C (pqcTargetOp F₀ V) η

theorem isPQCOp_iff {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η : ℝ} :
    IsPQCOp C V η ↔
      ∃ F₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        F₀ *ᵥ (ket (0 : Fin n → Bool)).ofLp = (ket (0 : Fin n → Bool)).ofLp ∧
        IsCBE C (pqcTargetOp F₀ V) η := by
  rfl

theorem IsPQCOp.eta_pos {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η : ℝ} (h : IsPQCOp C V η) : 0 < η := by
  obtain ⟨_, _, hcbe⟩ := h
  exact hcbe.eta_pos

/-- Action of a PQC operation on the encoded matrix $S(\psi)$ (`main.tex:157`):
$\sum_i K_i S(\psi) L_i^\dagger = \eta\, S(V \psi)$. -/
theorem IsPQCOp.sum_kraus_pauliEncode {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η : ℝ} (h : IsPQCOp C V η) (ψ : Qubits n) :
    ∑ i, C.K i * pauliEncode ψ * (C.L i)ᴴ =
      (η : ℂ) • pauliEncode (WithLp.toLp 2 (V *ᵥ ψ.ofLp)) := by
  obtain ⟨F₀, hfixes, hcbe⟩ := h
  have hvec :
      bellCircuit n *ᵥ (vectorize (∑ i, C.K i * pauliEncode ψ * (C.L i)ᴴ)).ofLp =
        bellCircuit n *ᵥ
          (vectorize ((η : ℂ) • pauliEncode (WithLp.toLp 2 (V *ᵥ ψ.ofLp)))).ofLp := by
    have hlhs := vectorize_sum_kraus_mul C 1 (pauliEncode ψ)
    simp only [one_smul] at hlhs
    rw [hlhs, hcbe.kronecker_eq, smul_mulVec, mulVec_smul, pqcTargetOp, mulVec_mulVec,
      Matrix.mul_assoc, ← Matrix.mul_assoc (bellCircuit n), bellCircuit_mul_conjTranspose,
      Matrix.one_mul, ← mulVec_mulVec, bellCircuit_vectorize_pauliEncode]
    rw [vectorize_smul, WithLp.ofLp_smul, mulVec_smul, bellCircuit_vectorize_pauliEncode]
    congr 1
    funext ⟨a, b⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_ite, mul_zero]
    have hsplit :
        ∑ c : Fin n → Bool, ∑ d : Fin n → Bool,
            (if c = 0 then F₀ a c * V b d * ψ.ofLp d else 0) =
          F₀ a 0 * ∑ d : Fin n → Bool, V b d * ψ.ofLp d := by
      rw [Finset.sum_eq_single (0 : Fin n → Bool) (fun c _ hc => by simp [hc]) (by simp)]
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hF0 : F₀ a 0 = if a = 0 then 1 else 0 := by
      have := congrFun hfixes a
      simpa [mulVec, dotProduct, ket_apply] using this
    rw [hsplit, hF0]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte, one_mul]
    · simp only [ha, ↓reduceIte, zero_mul]
  have hvec' :
      (vectorize (∑ i, C.K i * pauliEncode ψ * (C.L i)ᴴ)).ofLp =
        (vectorize ((η : ℂ) • pauliEncode (WithLp.toLp 2 (V *ᵥ ψ.ofLp)))).ofLp := by
    have := congrArg ((bellCircuit n)ᴴ *ᵥ ·) hvec
    simpa only [mulVec_mulVec, bellCircuit_conjTranspose_mul, one_mulVec] using this
  ext y z
  exact congrFun hvec' (y, z)

/-- A PQC operation transforms a $\gamma$-NDME of `pauliEncode ψ` into a $(\gamma \eta)$-NDME of
`pauliEncode (V *ᵥ ψ)` (`main.tex:157, 186`). -/
theorem IsPQCOp.apply_pauliEncode {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η γ : ℝ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n}
    (hC : IsPQCOp C V η) (hρ : IsNDME ρ (pauliEncode ψ) γ) :
    IsNDME (C.apply ρ) (pauliEncode (WithLp.toLp 2 (V *ᵥ ψ.ofLp))) (γ * η) where
  density := C.isDensityMatrix_apply hρ.density
  gamma_pos := mul_pos hρ.gamma_pos hC.eta_pos
  upperRight_eq := by
    rw [C.upperRightBlock_apply, hρ.upperRight_eq]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    rw [hC.sum_kraus_pauliEncode, smul_smul, Complex.ofReal_mul]

/-- Normalized output version (Section 2.6, `main.tex:186`): when `V *ᵥ ψ ≠ 0`, `C.apply ρ` is a
$(\gamma \eta \|V\psi\|)$-NDME of the normalized state $V\psi / \|V\psi\|$. -/
theorem IsPQCOp.apply_pauliEncode_normalized {n : ℕ} {C : BlockDiagChannel (Fin n → Bool)}
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η γ : ℝ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n}
    (hC : IsPQCOp C V η) (hρ : IsNDME ρ (pauliEncode ψ) γ)
    (hVψ : WithLp.toLp 2 (V *ᵥ ψ.ofLp) ≠ 0) :
    IsNDME (C.apply ρ)
      (pauliEncode
        (((‖WithLp.toLp 2 (V *ᵥ ψ.ofLp)‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (V *ᵥ ψ.ofLp)))
      (γ * η * ‖WithLp.toLp 2 (V *ᵥ ψ.ofLp)‖) := by
  have hnorm : 0 < ‖WithLp.toLp 2 (V *ᵥ ψ.ofLp)‖ := norm_pos_iff.mpr hVψ
  have hraw := hC.apply_pauliEncode hρ
  refine ⟨hraw.density, mul_pos hraw.gamma_pos hnorm, ?_⟩
  rw [hraw.upperRight_eq, pauliEncode_smul, smul_smul]
  congr 1
  push_cast
  rw [mul_assoc, mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hnorm), mul_one]

/-- Composing two PQC operations composes their operators and multiplies their $\eta$ factors. -/
theorem IsPQCOp.comp {n : ℕ} {C₁ C₂ : BlockDiagChannel (Fin n → Bool)}
    {V₁ V₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {η₁ η₂ : ℝ}
    (h₂ : IsPQCOp C₂ V₂ η₂) (h₁ : IsPQCOp C₁ V₁ η₁) :
    IsPQCOp (C₂.comp C₁) (V₂ * V₁) (η₂ * η₁) := by
  obtain ⟨F₂, hfix₂, hcbe₂⟩ := h₂
  obtain ⟨F₁, hfix₁, hcbe₁⟩ := h₁
  refine ⟨F₂ * F₁, ?_, ?_⟩
  · rw [← mulVec_mulVec, hfix₁, hfix₂]
  · have hmul : pqcTargetOp F₂ V₂ * pqcTargetOp F₁ V₁ =
        pqcTargetOp (F₂ * F₁) (V₂ * V₁) := by
      simp only [pqcTargetOp, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc (bellCircuit n), bellCircuit_mul_conjTranspose, Matrix.one_mul,
        ← Matrix.mul_assoc, ← mul_kronecker_mul]
    rw [← hmul]
    exact hcbe₂.comp hcbe₁

theorem isPQCOp_id (n : ℕ) :
    IsPQCOp (BlockDiagChannel.id (Fin n → Bool)) 1 1 := by
  refine ⟨1, by simp, ⟨by norm_num, ?_⟩⟩
  simp [BlockDiagChannel.id_kroneckerOp, pqcTargetOp, bellCircuit_conjTranspose_mul]

end Papers.arxiv_2412_03109
