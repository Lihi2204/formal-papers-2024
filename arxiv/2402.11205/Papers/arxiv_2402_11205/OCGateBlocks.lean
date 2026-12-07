module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v3), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11205.Defs

/-!
# Gate-Level $O_C$ Circuit Blocks (`circuit.tex` Section 4.1.3, Figures 5–7)

This module constructs the elementary quantum gates and composite $U_\ell$ and $O_C$ circuits on
the four-register workspace `OCReg m n` (`(v, a, ℓ, j)`) shared across Sections 4 and 5 of
`arXiv:2402.11205v3`:

1. **Workspace and elementary gate slices**:
   - `OCReg m n`: validation qubit `v : Bool`, controlling ancilla `a : Bool`, `m`-qubit selection
     register `ℓ : Fin m → Bool`, and `n`-qubit Fock register `j : Fin n → Bool`.
   - `uBlockDiag` (Figure 7, $p = q$), `uOffGate1`–`uOffGate4` (Figure 6, $p \neq q$, with
     selection control $C_\ell$ on Gate 4), and `uOffGate4Literal` (literal Figure 6 Slice 4).
2. **Composite unitary blocks and sequential $O_C$ circuit**:
   - `uBlockOffDiag`, `uBlockOffDiagLiteral`, `uBlock`, `uBlockLiteral`, `pauliXVal`, and
     `ocGateCircuit`, together with unitarity in `Matrix.unitaryGroup (OCReg m n) ℂ` and
     computational-basis action lemmas.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-- Four-register workspace `(v, a, ℓ, j)` for the gate-level $O_C$ oracle (`Figures 5–7`):
validation qubit `v : Bool`, controlling ancilla `a : Bool`, `m`-qubit selection register
`ℓ : Fin m → Bool`, and `n`-qubit Fock register `j : Fin n → Bool`. -/
abbrev OCReg (m n : ℕ) : Type :=
  Bool × Bool × (Fin m → Bool) × (Fin n → Bool)

private lemma permMatrix_mem_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (Matrix.of fun x y : α ↦ if x = σ y then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm x)
    (fun z _ hz ↦ by
      have hxz : x ≠ σ z := fun h ↦ hz (σ.symm_apply_apply z ▸ congrArg σ.symm h.symm)
      simp [hxz])
    (by simp)]
  simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx]

private lemma permMatrix_mulVec_single {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (y : α) :
    (Matrix.of fun x z : α ↦ if x = σ z then (1 : ℂ) else 0) *ᵥ Pi.single y 1 =
      Pi.single (σ y) 1 := by
  ext x; rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [Pi.single_apply]

private def diagPerm (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) : Equiv.Perm (OCReg m n) where
  toFun | (v, a, ℓ, j) => (if ℓ = ℓ₀ ∧ j p = true then !v else v, a, ℓ, j)
  invFun | (v, a, ℓ, j) => (if ℓ = ℓ₀ ∧ j p = true then !v else v, a, ℓ, j)
  left_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp

private def offGate1Perm (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Equiv.Perm (OCReg m n) where
  toFun := fun ⟨v, a, ℓ, j⟩ ↦
    (v, if v = true ∧ ℓ = ℓ₀ ∧ j p = false ∧ j q = true then !a else a, ℓ, j)
  invFun := fun ⟨v, a, ℓ, j⟩ ↦
    (v, if v = true ∧ ℓ = ℓ₀ ∧ j p = false ∧ j q = true then !a else a, ℓ, j)
  left_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp

private def offGate2Perm (m n : ℕ) (p q : Fin n) : Equiv.Perm (OCReg m n) where
  toFun | (v, a, ℓ, j) => (v, a, ℓ, if a = true then j ∘ Equiv.swap p q else j)
  invFun | (v, a, ℓ, j) => (v, a, ℓ, if a = true then j ∘ Equiv.swap p q else j)
  left_inv := fun ⟨v, a, ℓ, j⟩ ↦ by
    dsimp only; by_cases ha : a = true
    · simp only [ha, ↓reduceIte]; congr 3; ext r; simp
    · simp [ha]
  right_inv := fun ⟨v, a, ℓ, j⟩ ↦ by
    dsimp only; by_cases ha : a = true
    · simp only [ha, ↓reduceIte]; congr 3; ext r; simp
    · simp [ha]

private def offGate3Perm (m n : ℕ) : Equiv.Perm (OCReg m n) where
  toFun | (v, a, ℓ, j) => (if a = true then !v else v, a, ℓ, j)
  invFun | (v, a, ℓ, j) => (if a = true then !v else v, a, ℓ, j)
  left_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp

private def offGate4Perm (m n : ℕ) (ℓ₀ : Fin m → Bool) : Equiv.Perm (OCReg m n) where
  toFun | (v, a, ℓ, j) => (v, if v = false ∧ ℓ = ℓ₀ then !a else a, ℓ, j)
  invFun | (v, a, ℓ, j) => (v, if v = false ∧ ℓ = ℓ₀ then !a else a, ℓ, j)
  left_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp

private def offGate4LiteralPerm (m n : ℕ) : Equiv.Perm (OCReg m n) where
  toFun | (v, a, ℓ, j) => (v, if v = false then !a else a, ℓ, j)
  invFun | (v, a, ℓ, j) => (v, if v = false then !a else a, ℓ, j)
  left_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨v, a, ℓ, j⟩ ↦ by dsimp only; split_ifs <;> simp

/-- Diagonal $U_\ell$ block (`Figure 7`, `circuit.tex:257-270`, `p = q`): multi-controlled NOT
flipping the validation qubit `v` when `ℓ = ℓ₀` and `j p = true`. -/
def uBlockDiag (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  Matrix.of fun s₁ s₂ : OCReg m n ↦ if s₁ = diagPerm m n ℓ₀ p s₂ then 1 else 0

/-- Slice 1 of off-diagonal $U_\ell$ (`Figure 6`, `circuit.tex:211-225`, column 1): multi-controlled
NOT flipping controlling ancilla `a` when `v = true ∧ ℓ = ℓ₀ ∧ j p = false ∧ j q = true`. -/
def uOffGate1 (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  Matrix.of fun s₁ s₂ : OCReg m n ↦ if s₁ = offGate1Perm m n ℓ₀ p q s₂ then 1 else 0

/-- Slice 2 of off-diagonal $U_\ell$ (`Figure 6`, column 2): Fredkin (controlled-SWAP) gate
exchanging Fock qubits `p` and `q` when controlling ancilla `a = true`. -/
def uOffGate2 (m n : ℕ) (p q : Fin n) : Matrix (OCReg m n) (OCReg m n) ℂ :=
  Matrix.of fun s₁ s₂ : OCReg m n ↦ if s₁ = offGate2Perm m n p q s₂ then 1 else 0

/-- Slice 3 of off-diagonal $U_\ell$ (`Figure 6`, column 3): CNOT flipping validation qubit `v`
when controlling ancilla `a = true`. -/
def uOffGate3 (m n : ℕ) : Matrix (OCReg m n) (OCReg m n) ℂ :=
  Matrix.of fun s₁ s₂ : OCReg m n ↦ if s₁ = offGate3Perm m n s₂ then 1 else 0

/-- Repaired Slice 4 of off-diagonal $U_\ell$ (`Figure 6`, column 4 with selection control $C_\ell$
restored): open-control CNOT flipping controlling ancilla `a` when `v = false ∧ ℓ = ℓ₀`. -/
def uOffGate4 (m n : ℕ) (ℓ₀ : Fin m → Bool) : Matrix (OCReg m n) (OCReg m n) ℂ :=
  Matrix.of fun s₁ s₂ : OCReg m n ↦ if s₁ = offGate4Perm m n ℓ₀ s₂ then 1 else 0

/-- Literal Slice 4 of Figure 6 (`circuit.tex:214-218` without selection control $C_\ell$):
open-control CNOT flipping `a` whenever `v = false`, regardless of `ℓ`. -/
def uOffGate4Literal (m n : ℕ) : Matrix (OCReg m n) (OCReg m n) ℂ :=
  Matrix.of fun s₁ s₂ : OCReg m n ↦ if s₁ = offGate4LiteralPerm m n s₂ then 1 else 0

/-- Off-diagonal $U_\ell$ circuit block (`Figure 6` with selection control $C_\ell$ on Slice 4):
sequential application of `uOffGate1`, `uOffGate2`, `uOffGate3`, and `uOffGate4`. -/
def uBlockOffDiag (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  uOffGate4 m n ℓ₀ * uOffGate3 m n * uOffGate2 m n p q * uOffGate1 m n ℓ₀ p q

lemma uBlockOffDiag_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockOffDiag m n ℓ₀ p q =
      uOffGate4 m n ℓ₀ * uOffGate3 m n * uOffGate2 m n p q * uOffGate1 m n ℓ₀ p q := by rfl

/-- Literal Figure 6 off-diagonal $U_\ell$ circuit block (omitting selection control $C_\ell$ on
Slice 4). -/
def uBlockOffDiagLiteral (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  uOffGate4Literal m n * uOffGate3 m n * uOffGate2 m n p q * uOffGate1 m n ℓ₀ p q

lemma uBlockOffDiagLiteral_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockOffDiagLiteral m n ℓ₀ p q =
      uOffGate4Literal m n * uOffGate3 m n * uOffGate2 m n p q * uOffGate1 m n ℓ₀ p q := by rfl

/-- Unified gate-level $U_\ell$ block (`Figures 6–7`) for pair `(p, q)` at selection label `ℓ₀`. -/
def uBlock (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  if p = q then uBlockDiag m n ℓ₀ p else uBlockOffDiag m n ℓ₀ p q

lemma uBlock_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlock m n ℓ₀ p q = if p = q then uBlockDiag m n ℓ₀ p else uBlockOffDiag m n ℓ₀ p q := by rfl

/-- Unified literal Figure 6/7 block (using `uBlockOffDiagLiteral` when `p ≠ q`). -/
def uBlockLiteral (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  if p = q then uBlockDiag m n ℓ₀ p else uBlockOffDiagLiteral m n ℓ₀ p q

lemma uBlockLiteral_def (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockLiteral m n ℓ₀ p q =
      if p = q then uBlockDiag m n ℓ₀ p else uBlockOffDiagLiteral m n ℓ₀ p q := by rfl

/-- Validation-qubit Pauli-$X$ initialization gate $X_v \otimes I$ on `OCReg m n`. -/
def pauliXVal (m n : ℕ) : Matrix (OCReg m n) (OCReg m n) ℂ :=
  pauliXBool ⊗ₖ
    (1 : Matrix (Bool × (Fin m → Bool) × (Fin n → Bool))
      (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ)

lemma pauliXVal_def (m n : ℕ) :
    pauliXVal m n = pauliXBool ⊗ₖ
      (1 : Matrix (Bool × (Fin m → Bool) × (Fin n → Bool))
        (Bool × (Fin m → Bool) × (Fin n → Bool)) ℂ) := by rfl

/-- Complete gate-level $O_C$ oracle circuit (`Figure 5`, `circuit.tex:189-201`): initializes
`v` via `pauliXVal m n` followed sequentially by `uBlock` for `k = 0, …, L - 1`. -/
def ocGateCircuit {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  (List.ofFn fun k : Fin L ↦
    uBlock m n (natToBits m k.1) (terms k).1 (terms k).2).reverse.prod * pauliXVal m n

lemma ocGateCircuit_def {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    ocGateCircuit m n terms =
      (List.ofFn fun k : Fin L ↦
        uBlock m n (natToBits m k.1) (terms k).1 (terms k).2).reverse.prod * pauliXVal m n := by
  rfl

theorem uBlockDiag_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) :
    uBlockDiag m n ℓ₀ p ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  permMatrix_mem_unitary (diagPerm m n ℓ₀ p)

theorem uOffGate1_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uOffGate1 m n ℓ₀ p q ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  permMatrix_mem_unitary (offGate1Perm m n ℓ₀ p q)

theorem uOffGate2_mem_unitaryGroup (m n : ℕ) (p q : Fin n) :
    uOffGate2 m n p q ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  permMatrix_mem_unitary (offGate2Perm m n p q)

theorem uOffGate3_mem_unitaryGroup (m n : ℕ) :
    uOffGate3 m n ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  permMatrix_mem_unitary (offGate3Perm m n)

theorem uOffGate4_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) :
    uOffGate4 m n ℓ₀ ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  permMatrix_mem_unitary (offGate4Perm m n ℓ₀)

theorem uOffGate4Literal_mem_unitaryGroup (m n : ℕ) :
    uOffGate4Literal m n ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  permMatrix_mem_unitary (offGate4LiteralPerm m n)

theorem uBlockOffDiag_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockOffDiag m n ℓ₀ p q ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  mul_mem (mul_mem (mul_mem (uOffGate4_mem_unitaryGroup m n ℓ₀) (uOffGate3_mem_unitaryGroup m n))
    (uOffGate2_mem_unitaryGroup m n p q)) (uOffGate1_mem_unitaryGroup m n ℓ₀ p q)

theorem uBlockOffDiagLiteral_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockOffDiagLiteral m n ℓ₀ p q ∈ Matrix.unitaryGroup (OCReg m n) ℂ :=
  mul_mem (mul_mem (mul_mem (uOffGate4Literal_mem_unitaryGroup m n)
    (uOffGate3_mem_unitaryGroup m n)) (uOffGate2_mem_unitaryGroup m n p q))
    (uOffGate1_mem_unitaryGroup m n ℓ₀ p q)

theorem uBlock_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlock m n ℓ₀ p q ∈ Matrix.unitaryGroup (OCReg m n) ℂ := by
  unfold uBlock; split_ifs; exacts [uBlockDiag_mem_unitaryGroup m n ℓ₀ p,
    uBlockOffDiag_mem_unitaryGroup m n ℓ₀ p q]

theorem uBlockLiteral_mem_unitaryGroup (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    uBlockLiteral m n ℓ₀ p q ∈ Matrix.unitaryGroup (OCReg m n) ℂ := by
  unfold uBlockLiteral; split_ifs; exacts [uBlockDiag_mem_unitaryGroup m n ℓ₀ p,
    uBlockOffDiagLiteral_mem_unitaryGroup m n ℓ₀ p q]

theorem pauliXVal_mem_unitaryGroup (m n : ℕ) :
    pauliXVal m n ∈ Matrix.unitaryGroup (OCReg m n) ℂ := by
  rw [pauliXVal, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hx : pauliXBool * pauliXBoolᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using
      pauliXBool_mem_unitaryGroup
  rw [hx, Matrix.conjTranspose_one, mul_one, Matrix.one_kronecker_one]

theorem ocGateCircuit_mem_unitaryGroup {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    ocGateCircuit m n terms ∈ Matrix.unitaryGroup (OCReg m n) ℂ := by
  refine mul_mem ?_ (pauliXVal_mem_unitaryGroup m n)
  have hmem : ∀ x ∈ (List.ofFn fun k : Fin L ↦
      uBlock m n (natToBits m k.1) (terms k).1 (terms k).2).reverse,
      x ∈ Matrix.unitaryGroup (OCReg m n) ℂ := by
    intro x hx
    rw [List.mem_reverse, List.mem_ofFn] at hx
    rcases hx with ⟨k, rfl⟩
    exact uBlock_mem_unitaryGroup m n _ _ _
  exact Submonoid.list_prod_mem _ hmem

theorem uBlockDiag_mulVec_single (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uBlockDiag m n ℓ₀ p *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (if ℓ = ℓ₀ ∧ j p = true then !v else v, a, ℓ, j) 1 :=
  permMatrix_mulVec_single (diagPerm m n ℓ₀ p) (v, a, ℓ, j)

theorem uOffGate1_mulVec_single (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uOffGate1 m n ℓ₀ p q *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (v, if v = true ∧ ℓ = ℓ₀ ∧ j p = false ∧ j q = true then !a else a, ℓ, j) 1 :=
  permMatrix_mulVec_single (offGate1Perm m n ℓ₀ p q) (v, a, ℓ, j)

theorem uOffGate2_mulVec_single (m n : ℕ) (p q : Fin n)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uOffGate2 m n p q *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (v, a, ℓ, if a = true then j ∘ Equiv.swap p q else j) 1 :=
  permMatrix_mulVec_single (offGate2Perm m n p q) (v, a, ℓ, j)

theorem uOffGate3_mulVec_single (m n : ℕ)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uOffGate3 m n *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (if a = true then !v else v, a, ℓ, j) 1 :=
  permMatrix_mulVec_single (offGate3Perm m n) (v, a, ℓ, j)

theorem uOffGate4_mulVec_single (m n : ℕ) (ℓ₀ : Fin m → Bool)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uOffGate4 m n ℓ₀ *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (v, if v = false ∧ ℓ = ℓ₀ then !a else a, ℓ, j) 1 :=
  permMatrix_mulVec_single (offGate4Perm m n ℓ₀) (v, a, ℓ, j)

theorem uOffGate4Literal_mulVec_single (m n : ℕ)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uOffGate4Literal m n *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (v, if v = false then !a else a, ℓ, j) 1 :=
  permMatrix_mulVec_single (offGate4LiteralPerm m n) (v, a, ℓ, j)

theorem pauliXVal_mulVec_single (m n : ℕ)
    (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    pauliXVal m n *ᵥ Pi.single (v, a, ℓ, j) 1 = Pi.single (!v, a, ℓ, j) 1 := by
  ext ⟨v', a', ℓ', j'⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, pauliXVal, Matrix.kronecker_apply,
    pauliXBool_apply, Matrix.one_apply]
  by_cases hv : v' = !v
  · subst hv
    by_cases hrest : (a', ℓ', j') = (a, ℓ, j)
    · rcases Prod.mk.inj hrest with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      cases v <;> simp
    · simp [hrest, Prod.ext_iff]
  · have hv' : (v' != v) = false := by cases v <;> cases v' <;> simp_all
    simp [hv, hv', Prod.ext_iff]

/-- Action of `uBlock m n ℓ₀ p q` on `|true⟩_v |false⟩_a |ℓ⟩ |j⟩`: transitions to
`|false⟩_v |false⟩_a |ℓ₀⟩ |swap(j, p, q)⟩` when `ℓ = ℓ₀ ∧ pqCond p q j` and leaves the basis ket
unchanged otherwise. -/
theorem uBlock_mulVec_true_false (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n)
    (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uBlock m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 =
      if ℓ = ℓ₀ ∧ pqCond p q j then Pi.single (false, false, ℓ, j ∘ Equiv.swap p q) 1
      else Pi.single (true, false, ℓ, j) 1 := by
  unfold uBlock
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, uBlockDiag_mulVec_single, pqCond_iff, Equiv.swap_self]
    split_ifs <;> rfl
  · simp only [hpq, ↓reduceIte, uBlockOffDiag, ← Matrix.mulVec_mulVec,
      uOffGate1_mulVec_single, uOffGate2_mulVec_single, uOffGate3_mulVec_single,
      uOffGate4_mulVec_single, pqCond_iff]
    by_cases hℓ : ℓ = ℓ₀
    · subst hℓ
      cases hjp : j p <;> cases hjq : j q <;> simp
    · simp [hℓ]

/-- Single-block agreement on `|true⟩_v |false⟩_a |ℓ⟩ |j⟩`: when `p ≠ q`, a single isolated
application of `uBlockOffDiagLiteral` agrees with `uBlockOffDiag` on `v = true, a = false`. -/
theorem uBlockOffDiagLiteral_mulVec_true_false (m n : ℕ) (ℓ₀ : Fin m → Bool) {p q : Fin n}
    (hpq : p ≠ q) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    uBlockOffDiagLiteral m n ℓ₀ p q *ᵥ Pi.single (true, false, ℓ, j) 1 =
      if ℓ = ℓ₀ ∧ pqCond p q j then Pi.single (false, false, ℓ, j ∘ Equiv.swap p q) 1
      else Pi.single (true, false, ℓ, j) 1 := by
  simp only [uBlockOffDiagLiteral, ← Matrix.mulVec_mulVec, uOffGate1_mulVec_single,
    uOffGate2_mulVec_single, uOffGate3_mulVec_single, uOffGate4Literal_mulVec_single,
    pqCond_iff, hpq, ↓reduceIte]
  by_cases hℓ : ℓ = ℓ₀
  · subst hℓ
    cases hjp : j p <;> cases hjq : j q <;> simp
  · simp [hℓ]

/-- Action of `uBlock m n ℓ₀ p q` when `ℓ ≠ ℓ₀` and `a = false`: fixes `|v⟩_v |false⟩_a |ℓ⟩ |j⟩`
for **both** `v = false` and `v = true`. -/
theorem uBlock_mulVec_ne_false (m n : ℕ) {ℓ₀ ℓ : Fin m → Bool} (hne : ℓ ≠ ℓ₀) (p q : Fin n)
    (v : Bool) (j : Fin n → Bool) :
    uBlock m n ℓ₀ p q *ᵥ Pi.single (v, false, ℓ, j) 1 = Pi.single (v, false, ℓ, j) 1 := by
  unfold uBlock
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, uBlockDiag_mulVec_single, hne, false_and]
  · simp only [hpq, ↓reduceIte, uBlockOffDiag, ← Matrix.mulVec_mulVec,
      uOffGate1_mulVec_single, uOffGate2_mulVec_single, uOffGate3_mulVec_single,
      uOffGate4_mulVec_single, hne, false_and, and_false, Bool.false_eq_true]

end Papers.arxiv_2402_11205
