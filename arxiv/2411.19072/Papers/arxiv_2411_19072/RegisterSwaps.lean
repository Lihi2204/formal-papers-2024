module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lila Cadi Tazi, David Muñoz Ramo, Alex J.
   W. Thom, "Shallow Quantum Scalar Products with Phase Information", arXiv:2411.19072 (v1),
   https://arxiv.org/abs/2411.19072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2411_19072.SingleQubitGates
public import Papers.arxiv_2411_19072.BipartiteRegisters

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Multi-Qubit Register Swaps and Controlled Swaps

This module defines the $n$-qubit two-register swap `swapReg`, its ancilla-controlled version
`cswap12`, and the three-register register-swap and controlled-swap unitaries `swapReg12`,
`swapReg13`, `cswap12Three`, and `zeroCswap13Three` acting on `QubitSpace (1 + (n + (n + n)))`
as used in the SWAP, one-control, and zero-control circuits of arXiv:2411.19072v1
(`main.tex`).

## Main declarations

- `Papers.arxiv_2411_19072.swapReg`, `Papers.arxiv_2411_19072.cswap12`: register swap between
  two $n$-qubit registers in `QubitSpace (n + n)` and its $1$-controlled CSWAP lift to
  `QubitSpace (1 + (n + n))`.
- `Papers.arxiv_2411_19072.swapReg12`, `Papers.arxiv_2411_19072.swapReg13`,
  `Papers.arxiv_2411_19072.cswap12Three`, `Papers.arxiv_2411_19072.zeroCswap13Three`: swaps
  between registers $(1, 2)$ and $(1, 3)$ across three $n$-qubit registers together with the
  $1$-controlled $(1, 2)$ CSWAP and $0$-controlled $(1, 3)$ CSWAP of the zero-control test.

## Source correspondence

- `main.tex` (`arXiv:2411.19072v1`):
  - Two-register CSWAP in SWAP and one-control tests (`main.tex:121-124, 224-226, 256-258`):
    `swapReg`, `cswap12`
  - Three-register $1$- and $0$-controlled CSWAPs in the zero-control test (`main.tex:289-293`):
    `swapReg12`, `swapReg13`, `cswap12Three`, `zeroCswap13Three`

## Formalization Notes

None in this register-swap module.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace ComplexOrder

section TwoRegisterSwap

/-- Bitstring equivalence swapping the two $n$-qubit blocks of `Fin (n + n) → Bool`. -/
def swapRegEquiv (n : ℕ) : (Fin (n + n) → Bool) ≃ (Fin (n + n) → Bool) :=
  (splitFinAdd n n).trans ((Equiv.prodComm (Fin n → Bool) (Fin n → Bool)).trans
    (splitFinAdd n n).symm)

/-- Evaluating `swapRegEquiv n` on `Fin.append x y`. -/
@[simp] lemma swapRegEquiv_append {n : ℕ} (x y : Fin n → Bool) :
    swapRegEquiv n (Fin.append x y) = Fin.append y x := by
  unfold swapRegEquiv
  simp

/-- `swapRegEquiv n` is self-inverse. -/
@[simp] lemma swapRegEquiv_symm (n : ℕ) :
    (swapRegEquiv n).symm = swapRegEquiv n := by
  ext z k
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitFinAdd n n).symm.surjective z
  have hL : (swapRegEquiv n).symm (Fin.append x y) = Fin.append y x := by
    apply (swapRegEquiv n).injective
    simp
  simp [hL]

/-- Unitary swap operator between two $n$-qubit registers in `QubitSpace (n + n)`. -/
noncomputable def swapReg (n : ℕ) : QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapRegEquiv n)

/-- Coordinate evaluation of `swapReg n`. -/
@[simp] lemma swapReg_apply {n : ℕ} (ψ : QubitSpace (n + n)) (z : Fin (n + n) → Bool) :
    (swapReg n ψ).ofLp z = ψ.ofLp (swapRegEquiv n z) := by
  unfold swapReg
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [swapRegEquiv_symm]

/-- `swapReg n` swaps bipartite product states `tensorQubit ψ φ`. -/
@[simp] lemma swapReg_tensorQubit {n : ℕ} (ψ φ : QubitSpace n) :
    swapReg n (tensorQubit ψ φ) = tensorQubit φ ψ := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitFinAdd n n).symm.surjective z
  simp [mul_comm]

/-- `swapReg n` swaps computational basis states `ket (Fin.append x y)`. -/
@[simp] lemma swapReg_ket {n : ℕ} (x y : Fin n → Bool) :
    swapReg n (ket (Fin.append x y)) = ket (Fin.append y x) := by
  rw [← tensorQubit_ket, swapReg_tensorQubit, tensorQubit_ket]

/-- `swapReg n` is self-inverse. -/
@[simp] lemma swapReg_symm (n : ℕ) : (swapReg n).symm = swapReg n := by
  unfold swapReg
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, swapRegEquiv_symm]

/-- Applying `swapReg n` twice is the identity. -/
@[simp] lemma swapReg_comp_self (n : ℕ) :
    (swapReg n).trans (swapReg n) = LinearIsometryEquiv.refl ℂ (QubitSpace (n + n)) := by
  ext ψ z
  simp only [LinearIsometryEquiv.trans_apply, swapReg_apply]
  have h := (swapRegEquiv n).left_inv z
  have h' : swapRegEquiv n (swapRegEquiv n z) = z := by
    simpa [swapRegEquiv_symm] using h
  rw [h']
  rfl

/-- $1$-controlled $n$-qubit register swap ($\mathrm{CSWAP}$) on `QubitSpace (1 + (n + n))`. -/
noncomputable def cswap12 (n : ℕ) :
    QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)) :=
  ctrl1 (swapReg n)

/-- Definitional expansion of `cswap12`. -/
lemma cswap12_def (n : ℕ) : cswap12 n = ctrl1 (swapReg n) := by
  unfold cswap12; rfl

/-- Action of `cswap12 n` when the ancilla is $|0\rangle$. -/
@[simp] lemma cswap12_tensorQubit_ket0 {n : ℕ} (ψ φ : QubitSpace n) :
    cswap12 n (tensorQubit ket0 (tensorQubit ψ φ)) = tensorQubit ket0 (tensorQubit ψ φ) := by
  unfold cswap12; simp

/-- Action of `cswap12 n` when the ancilla is $|1\rangle$. -/
@[simp] lemma cswap12_tensorQubit_ket1 {n : ℕ} (ψ φ : QubitSpace n) :
    cswap12 n (tensorQubit ket1 (tensorQubit ψ φ)) = tensorQubit ket1 (tensorQubit φ ψ) := by
  unfold cswap12; simp

end TwoRegisterSwap

section ThreeRegisterSwap

/-- Canonical bijection splitting `Fin (n + (n + n)) → Bool` into three $n$-bit strings. -/
def splitFinAdd3 (n : ℕ) :
    (Fin (n + (n + n)) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) :=
  (splitFinAdd n (n + n)).trans (Equiv.prodCongr (Equiv.refl _) (splitFinAdd n n))

/-- Evaluating `splitFinAdd3 n` on a triple concatenation `Fin.append x (Fin.append y z)`. -/
@[simp] lemma splitFinAdd3_append {n : ℕ} (x y z : Fin n → Bool) :
    splitFinAdd3 n (Fin.append x (Fin.append y z)) = (x, y, z) := by
  unfold splitFinAdd3
  simp

/-- Evaluating `(splitFinAdd3 n).symm` on `(x, y, z)`. -/
@[simp] lemma splitFinAdd3_symm_apply {n : ℕ} (x y z : Fin n → Bool) :
    (splitFinAdd3 n).symm (x, y, z) = Fin.append x (Fin.append y z) := by
  unfold splitFinAdd3
  simp

private def prodPerm12 (n : ℕ) :
    (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ≃
      (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv p := by rcases p with ⟨x, y, z⟩; rfl
  right_inv p := by rcases p with ⟨x, y, z⟩; rfl

private def prodPerm13 (n : ℕ) :
    (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ≃
      (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv p := by rcases p with ⟨x, y, z⟩; rfl
  right_inv p := by rcases p with ⟨x, y, z⟩; rfl

/-- Bitstring equivalence swapping registers $1$ and $2$ inside three $n$-qubit registers. -/
def swapReg12Equiv (n : ℕ) :
    (Fin (n + (n + n)) → Bool) ≃ (Fin (n + (n + n)) → Bool) :=
  (splitFinAdd3 n).trans ((prodPerm12 n).trans (splitFinAdd3 n).symm)

/-- Bitstring equivalence swapping registers $1$ and $3$ inside three $n$-qubit registers. -/
def swapReg13Equiv (n : ℕ) :
    (Fin (n + (n + n)) → Bool) ≃ (Fin (n + (n + n)) → Bool) :=
  (splitFinAdd3 n).trans ((prodPerm13 n).trans (splitFinAdd3 n).symm)

@[simp] private lemma swapReg12Equiv_append {n : ℕ} (x y z : Fin n → Bool) :
    swapReg12Equiv n (Fin.append x (Fin.append y z)) = Fin.append y (Fin.append x z) := by
  unfold swapReg12Equiv prodPerm12; simp

@[simp] private lemma swapReg13Equiv_append {n : ℕ} (x y z : Fin n → Bool) :
    swapReg13Equiv n (Fin.append x (Fin.append y z)) = Fin.append z (Fin.append y x) := by
  unfold swapReg13Equiv prodPerm13; simp

@[simp] private lemma swapReg12Equiv_symm (n : ℕ) :
    (swapReg12Equiv n).symm = swapReg12Equiv n := by
  ext w i
  obtain ⟨⟨x, y, z⟩, rfl⟩ := (splitFinAdd3 n).symm.surjective w
  have hL : (swapReg12Equiv n).symm (Fin.append x (Fin.append y z)) =
      Fin.append y (Fin.append x z) := by
    apply (swapReg12Equiv n).injective
    simp
  simp [hL]

@[simp] private lemma swapReg13Equiv_symm (n : ℕ) :
    (swapReg13Equiv n).symm = swapReg13Equiv n := by
  ext w i
  obtain ⟨⟨x, y, z⟩, rfl⟩ := (splitFinAdd3 n).symm.surjective w
  have hL : (swapReg13Equiv n).symm (Fin.append x (Fin.append y z)) =
      Fin.append z (Fin.append y x) := by
    apply (swapReg13Equiv n).injective
    simp
  simp [hL]

/-- Unitary operator swapping registers $1$ and $2$ inside `QubitSpace (n + (n + n))`. -/
noncomputable def swapReg12 (n : ℕ) :
    QubitSpace (n + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (n + (n + n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapReg12Equiv n)

/-- Unitary operator swapping registers $1$ and $3$ inside `QubitSpace (n + (n + n))`. -/
noncomputable def swapReg13 (n : ℕ) :
    QubitSpace (n + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (n + (n + n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapReg13Equiv n)

/-- Coordinate evaluation of `swapReg12 n`. -/
@[simp] lemma swapReg12_apply {n : ℕ} (ψ : QubitSpace (n + (n + n)))
    (w : Fin (n + (n + n)) → Bool) :
    (swapReg12 n ψ).ofLp w = ψ.ofLp (swapReg12Equiv n w) := by
  unfold swapReg12
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [swapReg12Equiv_symm]

/-- Coordinate evaluation of `swapReg13 n`. -/
@[simp] lemma swapReg13_apply {n : ℕ} (ψ : QubitSpace (n + (n + n)))
    (w : Fin (n + (n + n)) → Bool) :
    (swapReg13 n ψ).ofLp w = ψ.ofLp (swapReg13Equiv n w) := by
  unfold swapReg13
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [swapReg13Equiv_symm]

/-- Action of `swapReg12 n` on three-register tensor states. -/
@[simp] lemma swapReg12_tensorQubit {n : ℕ} (ψ₁ ψ₂ ψ₃ : QubitSpace n) :
    swapReg12 n (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃)) =
      tensorQubit ψ₂ (tensorQubit ψ₁ ψ₃) := by
  ext w
  obtain ⟨⟨x, y, z⟩, rfl⟩ := (splitFinAdd3 n).symm.surjective w
  simp only [splitFinAdd3_symm_apply, swapReg12_apply, swapReg12Equiv_append, tensorQubit_append]
  ring

/-- Action of `swapReg13 n` on three-register tensor states. -/
@[simp] lemma swapReg13_tensorQubit {n : ℕ} (ψ₁ ψ₂ ψ₃ : QubitSpace n) :
    swapReg13 n (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃)) =
      tensorQubit ψ₃ (tensorQubit ψ₂ ψ₁) := by
  ext w
  obtain ⟨⟨x, y, z⟩, rfl⟩ := (splitFinAdd3 n).symm.surjective w
  simp only [splitFinAdd3_symm_apply, swapReg13_apply, swapReg13Equiv_append, tensorQubit_append]
  ring

/-- $1$-controlled CSWAP between registers $1$ and $2$ of `QubitSpace (1 + (n + (n + n)))`. -/
noncomputable def cswap12Three (n : ℕ) :
    QubitSpace (1 + (n + (n + n))) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + (n + n))) :=
  ctrl1 (swapReg12 n)

/-- Definitional expansion of `cswap12Three`. -/
lemma cswap12Three_def (n : ℕ) : cswap12Three n = ctrl1 (swapReg12 n) := by
  unfold cswap12Three; rfl

/-- $0$-controlled CSWAP between registers $1$ and $3$ of `QubitSpace (1 + (n + (n + n)))`. -/
noncomputable def zeroCswap13Three (n : ℕ) :
    QubitSpace (1 + (n + (n + n))) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + (n + n))) :=
  ctrl0 (swapReg13 n)

/-- Definitional expansion of `zeroCswap13Three`. -/
lemma zeroCswap13Three_def (n : ℕ) : zeroCswap13Three n = ctrl0 (swapReg13 n) := by
  unfold zeroCswap13Three; rfl

/-- Action of `cswap12Three n` when the ancilla is $|0\rangle$. -/
@[simp] lemma cswap12Three_ket0 {n : ℕ} (ψ₁ ψ₂ ψ₃ : QubitSpace n) :
    cswap12Three n (tensorQubit ket0 (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃))) =
      tensorQubit ket0 (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃)) := by
  unfold cswap12Three; simp

/-- Action of `cswap12Three n` when the ancilla is $|1\rangle$. -/
@[simp] lemma cswap12Three_ket1 {n : ℕ} (ψ₁ ψ₂ ψ₃ : QubitSpace n) :
    cswap12Three n (tensorQubit ket1 (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃))) =
      tensorQubit ket1 (tensorQubit ψ₂ (tensorQubit ψ₁ ψ₃)) := by
  unfold cswap12Three; simp

/-- Action of `zeroCswap13Three n` when the ancilla is $|0\rangle$. -/
@[simp] lemma zeroCswap13Three_ket0 {n : ℕ} (ψ₁ ψ₂ ψ₃ : QubitSpace n) :
    zeroCswap13Three n (tensorQubit ket0 (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃))) =
      tensorQubit ket0 (tensorQubit ψ₃ (tensorQubit ψ₂ ψ₁)) := by
  unfold zeroCswap13Three; simp

/-- Action of `zeroCswap13Three n` when the ancilla is $|1\rangle$. -/
@[simp] lemma zeroCswap13Three_ket1 {n : ℕ} (ψ₁ ψ₂ ψ₃ : QubitSpace n) :
    zeroCswap13Three n (tensorQubit ket1 (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃))) =
      tensorQubit ket1 (tensorQubit ψ₁ (tensorQubit ψ₂ ψ₃)) := by
  unfold zeroCswap13Three; simp

end ThreeRegisterSwap

end Papers.arxiv_2411_19072

end
