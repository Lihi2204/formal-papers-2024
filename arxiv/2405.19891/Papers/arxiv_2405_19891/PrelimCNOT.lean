module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Transvection

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Sign

/-!
# Quantum Circuit Preliminaries, Clifford Group, and CNOT Parity Matrix Synthesis

This module formalizes Sections 2.1 and 2.2 of Dohun Kim, Minyoung Kim, Sarah Meng Li, and
Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware" (`arXiv:2405.19891v1`),
covering:

1. **Single-qubit Pauli operators and Clifford group** (`subsec:conventions`):
   - Single-qubit Pauli matrices `pauliI`, `pauliX`, `pauliY`, `pauliZ` over `ZMod 2`, bridged to
     `QuantumInformation.pauliXMat`, `pauliYMat`, and `pauliZMat`, together with their traces,
     involutivity, Hermiticity, and unitarity.
   - Clifford generators `hadamardGate`, `phaseSGate`, and `cnotGate2`, multi-qubit CNOT action
     `cnotBitAction` and unitary matrix `cnotUnitary`, the $n$-qubit Clifford group
     `cliffordGroup`, tensor-product closure via `Matrix.subsystemLift` and `Matrix.piKronecker`,
     and the single-qubit characterization `cliffordGroup_one_eq_singleQubit`.
2. **Elementary row/column operations and CNOT parity matrices** (`subsec:synthesis`):
   - Elementary row and column addition matrices `rowOpMat` and `colOpMat` over `ZMod 2`,
     transpose duality, entrywise action formulas, involutivity, determinants, and invertibility.
   - Valid CNOT gates (`CNOTGate`, `CNOTGate.IsValid`), circuits (`CNOTCircuit`,
     `CNOTCircuit.IsValid`), classical state evaluation `evalCNOTCircuit`, unitary matrix
     semantics `cnotCircuitMatrix`, and binary parity matrix `parityMatrix`.
   - Composition laws (`parityMatrix_cons`, `parityMatrix_append`), full-rank theorem
     (`isUnit_parityMatrix`, `rank_parityMatrix`), reverse-engineering CNOT circuit synthesis
     (`reverse_engineering_cnot_synthesis`), SWAP circuit decomposition (`swapGate`, `SWAPGate`,
     `SWAPCircuit`, `swapCircuit`, `permMatrix`), synthesis up to qubit permutation
     (`reverse_engineering_cnot_synthesis_up_to_perm`), and the concrete 4-qubit CNOT and SWAP
     circuit benchmarks.

## Source correspondence

- `scripts/2-newprelim.tex`:
  - `subsec:conventions`: `pauliI`, `pauliX`, `pauliY`, `pauliZ`,
    `trace_pauliI`, `trace_pauliX`, `trace_pauliY`, `trace_pauliZ`, `hadamardGate`, `phaseSGate`,
    `cnotGate2`, `cnotBitAction`, `cnotUnitary`, `cliffordGroup`,
    `cliffordGroup_one_eq_singleQubit`.
  - `\label{def:row column operation}`: `rowOpMat`, `colOpMat`, `rowOpMat_transpose`,
    `colOpMat_eq_rowOpMat_swap`, `rowOpMat_mul_apply`, `mul_colOpMat_apply`,
    `rowOpMat_mul_self_of_ne`, `det_rowOpMat_of_ne`, `isUnit_rowOpMat_of_ne`.
  - `\label{def:parity row}` and `\label{fig: example circuit matrix correspondence}`:
    `CNOTGate`, `CNOTCircuit`, `evalCNOTCircuit`, `cnotCircuitMatrix`, `parityMatrix`,
    `parityMatrix_nil`, `parityMatrix_singleton`, `evalCNOTCircuit_eq_vecMul_parityMatrix`,
    `cnotCircuitMatrix_eq_basisPerm`, `example4QCircuit`, `example4QParityMatrix`.
  - `\label{def: CNOT composition}`: `parityMatrix_cons`, `parityMatrix_append`,
    `erratum_def_cnot_composition`.
  - `\label{lem:fullrank}`: `isUnit_parityMatrix`, `rank_parityMatrix`.
  - `\label{lem: reverse engineering}`: `applyRowOps`, `synthesizeFromRowOps`,
    `reverse_engineering_cnot_synthesis`.
  - `\label{fig:circuit matrix correspondence}` and
    `\label{lem: reverse engineering permutation}`:
    `swapGate`, `SWAPGate`, `SWAPCircuit`, `swapCircuit`, `permMatrix`, `parityMatrix_swapGate`,
    `parityMatrix_swapCircuit_isPerm`, `reverse_engineering_cnot_synthesis_up_to_perm`,
    `example4QSwapCircuit`.

## Formalization Notes

- In `\label{def: CNOT composition}` (`arXiv:2405.19891v1`, `scripts/2-newprelim.tex`, lines
  238–250), right-concatenating a circuit `C` with `CNOT(j₀, i₀)` is stated to left-multiply
  its parity matrix `A` by `R(i₀, j₀)`. In left-to-right circuit execution order,
  right-concatenation `C ++ [⟨j₀, i₀⟩]` right-multiplies `A` by `C(j₀, i₀) = R(i₀, j₀)`,
  whereas left-multiplication `R(i₀, j₀) * A` corresponds to left-concatenating `[⟨j₀, i₀⟩] ++ C`
  before `C`. See `erratum_def_cnot_composition` for an explicit 2-qubit counterexample.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_19891

/-! ### Section 2.1: Pauli Matrices and the Clifford Group -/

section PauliMatrices

/-- Single-qubit identity matrix $I = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ indexed by
$\mathbb{Z}_2$. -/
def pauliI : Matrix (ZMod 2) (ZMod 2) ℂ := 1

/-- Definitional expansion of `pauliI`. -/
lemma pauliI_def : pauliI = (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := rfl

/-- Entry evaluation of `pauliI`. -/
@[simp, grind =]
lemma pauliI_apply (i j : ZMod 2) : pauliI i j = if i = j then 1 else 0 := Matrix.one_apply

/-- Single-qubit Pauli-$X$ matrix $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ indexed by
$\mathbb{Z}_2$. -/
def pauliX : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- Entry evaluation of `pauliX`. -/
@[simp, grind =]
lemma pauliX_apply (i j : ZMod 2) : pauliX i j = if i = j then 0 else 1 := rfl

/-- Single-qubit Pauli-$Y$ matrix $Y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ indexed by
$\mathbb{Z}_2$. -/
noncomputable def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else if i = 0 then -Complex.I else Complex.I

/-- Entry evaluation of `pauliY`. -/
@[simp, grind =]
lemma pauliY_apply (i j : ZMod 2) :
    pauliY i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := rfl

/-- $(0, 0)$ entry of `pauliY`. -/
lemma pauliY_apply_zero_zero : pauliY 0 0 = 0 := by simp
/-- $(0, 1)$ entry of `pauliY`. -/
lemma pauliY_apply_zero_one : pauliY 0 1 = -Complex.I := by simp
/-- $(1, 0)$ entry of `pauliY`. -/
lemma pauliY_apply_one_zero : pauliY 1 0 = Complex.I := by simp
/-- $(1, 1)$ entry of `pauliY`. -/
lemma pauliY_apply_one_one : pauliY 1 1 = 0 := by simp

/-- Single-qubit Pauli-$Z$ matrix $Z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ indexed by
$\mathbb{Z}_2$. -/
def pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j => if i ≠ j then 0 else if i = 0 then 1 else -1

/-- Entry evaluation of `pauliZ`. -/
@[simp, grind =]
lemma pauliZ_apply (i j : ZMod 2) :
    pauliZ i j = if i ≠ j then 0 else if i = 0 then 1 else -1 := rfl

/-- $(0, 0)$ entry of `pauliZ`. -/
lemma pauliZ_apply_zero_zero : pauliZ 0 0 = 1 := by simp
/-- $(0, 1)$ entry of `pauliZ`. -/
lemma pauliZ_apply_zero_one : pauliZ 0 1 = 0 := by simp
/-- $(1, 0)$ entry of `pauliZ`. -/
lemma pauliZ_apply_one_zero : pauliZ 1 0 = 0 := by simp
/-- $(1, 1)$ entry of `pauliZ`. -/
lemma pauliZ_apply_one_one : pauliZ 1 1 = -1 := by simp

/-- Bridge identifying `pauliX` with the complexified `QuantumInformation.pauliXMat` via
`ZMod.finEquiv 2`. -/
lemma pauliX_eq_pauliXMat :
    pauliX =
      (QuantumInformation.pauliXMat.map Complex.ofReal).submatrix
        (ZMod.finEquiv 2) (ZMod.finEquiv 2) := by
  refine Matrix.ext fun (i j : ZMod 2) => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Bridge identifying `pauliY` with `QuantumInformation.pauliYMat` via `ZMod.finEquiv 2`. -/
lemma pauliY_eq_pauliYMat :
    pauliY = QuantumInformation.pauliYMat.submatrix (ZMod.finEquiv 2) (ZMod.finEquiv 2) := by
  refine Matrix.ext fun (i j : ZMod 2) => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Bridge identifying `pauliZ` with the complexified `QuantumInformation.pauliZMat` via
`ZMod.finEquiv 2`. -/
lemma pauliZ_eq_pauliZMat :
    pauliZ =
      (QuantumInformation.pauliZMat.map Complex.ofReal).submatrix
        (ZMod.finEquiv 2) (ZMod.finEquiv 2) := by
  refine Matrix.ext fun (i j : ZMod 2) => ?_
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · dsimp only [Matrix.submatrix_apply, Matrix.map_apply]
    change pauliZ 1 1 = Complex.ofReal (QuantumInformation.pauliZMat 1 1)
    rw [pauliZ_apply_one_one, QuantumInformation.pauliZMat_apply_one_one,
      Complex.ofReal_neg, Complex.ofReal_one]

/-- Trace of the single-qubit identity matrix: $\mathrm{tr}(I) = 2$. -/
@[simp] lemma trace_pauliI : Matrix.trace pauliI = 2 := by
  simp [pauliI_def, Matrix.trace]

/-- Trace of the single-qubit Pauli-$X$ matrix: $\mathrm{tr}(X) = 0$. -/
@[simp] lemma trace_pauliX : Matrix.trace pauliX = 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h : Matrix.trace pauliX = ((QuantumInformation.pauliXMat.trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Fin.sum_univ_two, Complex.ofReal_add]
    rfl
  rw [h, QuantumInformation.pauliXMat_trace, Complex.ofReal_zero]

/-- Trace of the single-qubit Pauli-$Y$ matrix: $\mathrm{tr}(Y) = 0$. -/
@[simp] lemma trace_pauliY : Matrix.trace pauliY = 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h : Matrix.trace pauliY = QuantumInformation.pauliYMat.trace := by
    simp only [Matrix.trace, Matrix.diag, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Fin.sum_univ_two]
    rfl
  rw [h, QuantumInformation.pauliYMat_trace]

/-- Trace of the single-qubit Pauli-$Z$ matrix: $\mathrm{tr}(Z) = 0$. -/
@[simp] lemma trace_pauliZ : Matrix.trace pauliZ = 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h : Matrix.trace pauliZ = ((QuantumInformation.pauliZMat.trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Fin.sum_univ_two]
    norm_num
  rw [h, QuantumInformation.pauliZMat_trace, Complex.ofReal_zero]

/-- Involutivity of `pauliI`: $I^2 = I$. -/
@[simp] lemma pauliI_mul_self : pauliI * pauliI = 1 := by simp [pauliI_def]

private lemma zmodTwo_mul_self_of_finTwo {A : Matrix (ZMod 2) (ZMod 2) ℂ}
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B * B = 1)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A * A = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h00' := congr_fun₂ hB 0 0; have h01' := congr_fun₂ hB 0 1
  have h10' := congr_fun₂ hB 1 0; have h11' := congr_fun₂ hB 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00' h01' h10' h11'
  ext i j
  have hi := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) i
  have hj := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) j
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [Matrix.mul_apply, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      Matrix.one_apply, h00, h01, h10, h11]
  · exact h00'
  · exact h01'
  · exact h10'
  · exact h11'

private lemma zmodTwo_isHermitian_of_finTwo {A : Matrix (ZMod 2) (ZMod 2) ℂ}
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.IsHermitian)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A.IsHermitian := by
  have h00' := congr_fun₂ hB.eq 0 0; have h01' := congr_fun₂ hB.eq 0 1
  have h10' := congr_fun₂ hB.eq 1 0; have h11' := congr_fun₂ hB.eq 1 1
  simp only [Matrix.conjTranspose_apply] at h00' h01' h10' h11'
  ext i j
  have hi := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) i
  have hj := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) j
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [Matrix.conjTranspose_apply, h00, h01, h10, h11]
  · exact h00'
  · exact h01'
  · exact h10'
  · exact h11'

/-- Involutivity of `pauliX`: $X^2 = I$. -/
@[simp] lemma pauliX_mul_self : pauliX * pauliX = 1 :=
  zmodTwo_mul_self_of_finTwo (B := QuantumInformation.pauliXMat.map Complex.ofReal)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    rfl rfl rfl rfl

/-- Involutivity of `pauliY`: $Y^2 = I$. -/
@[simp] lemma pauliY_mul_self : pauliY * pauliY = 1 :=
  zmodTwo_mul_self_of_finTwo QuantumInformation.pauliYMat_mul_self rfl rfl rfl rfl

/-- Involutivity of `pauliZ`: $Z^2 = I$. -/
@[simp] lemma pauliZ_mul_self : pauliZ * pauliZ = 1 :=
  zmodTwo_mul_self_of_finTwo (B := QuantumInformation.pauliZMat.map Complex.ofReal)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    rfl rfl rfl (by simp)

/-- Hermiticity of `pauliI`. -/
lemma isHermitian_pauliI : pauliI.IsHermitian := Matrix.isHermitian_one

/-- Hermiticity of `pauliX`. -/
lemma isHermitian_pauliX : pauliX.IsHermitian :=
  zmodTwo_isHermitian_of_finTwo (B := QuantumInformation.pauliXMat.map Complex.ofReal)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) rfl rfl rfl rfl

/-- Hermiticity of `pauliY`. -/
lemma isHermitian_pauliY : pauliY.IsHermitian :=
  zmodTwo_isHermitian_of_finTwo QuantumInformation.pauliYMat_isHermitian rfl rfl rfl rfl

/-- Hermiticity of `pauliZ`. -/
lemma isHermitian_pauliZ : pauliZ.IsHermitian :=
  zmodTwo_isHermitian_of_finTwo (B := QuantumInformation.pauliZMat.map Complex.ofReal)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) rfl rfl rfl (by simp)

/-- Unitarity of `pauliI`: $I \in \mathrm{U}(2)$. -/
lemma pauliI_mem_unitaryGroup : pauliI ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; simp [pauliI_def]

/-- Unitarity of `pauliX`: $X \in \mathrm{U}(2)$. -/
lemma pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_pauliX.eq,
    pauliX_mul_self]

/-- Unitarity of `pauliY`: $Y \in \mathrm{U}(2)$. -/
lemma pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_pauliY.eq,
    pauliY_mul_self]

/-- Unitarity of `pauliZ`: $Z \in \mathrm{U}(2)$. -/
lemma pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_pauliZ.eq,
    pauliZ_mul_self]

end PauliMatrices

section CliffordGroup

/-- Single-qubit Hadamard gate
$H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def hadamardGate : Matrix (ZMod 2) (ZMod 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun i j => if i = 1 ∧ j = 1 then -1 else 1

/-- Entry evaluation of `hadamardGate`. -/
@[simp, grind =]
lemma hadamardGate_apply (i j : ZMod 2) :
    hadamardGate i j = ((1 / Real.sqrt 2 : ℝ) : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- Single-qubit phase gate $S = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}$. -/
def phaseSGate : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j => if i ≠ j then 0 else if i = 0 then 1 else Complex.I

/-- Entry evaluation of `phaseSGate`. -/
@[simp, grind =]
lemma phaseSGate_apply (i j : ZMod 2) :
    phaseSGate i j = if i ≠ j then 0 else if i = 0 then 1 else Complex.I := rfl

/-- Classical action of $\mathrm{CNOT}(c, t)$ on an $n$-bit string $x \in \mathbb{Z}_2^n$,
mapping wire $t$ to $x_c \oplus x_t$ and leaving all other wires unchanged. -/
def cnotBitAction (n : ℕ) (c t : Fin n) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update x t (x c + x t)

/-- Definitional expansion of `cnotBitAction`. -/
lemma cnotBitAction_def (n : ℕ) (c t : Fin n) (x : Fin n → ZMod 2) :
    cnotBitAction n c t x = Function.update x t (x c + x t) := rfl

/-- Evaluation of `cnotBitAction` on the target wire $t$. -/
@[simp, grind =]
lemma cnotBitAction_self (n : ℕ) (c t : Fin n) (x : Fin n → ZMod 2) :
    cnotBitAction n c t x t = x c + x t := by rw [cnotBitAction_def, Function.update_self]

/-- Evaluation of `cnotBitAction` on any wire $k \ne t$. -/
@[simp, grind =]
lemma cnotBitAction_ne {n : ℕ} {c t k : Fin n} (hk : k ≠ t) (x : Fin n → ZMod 2) :
    cnotBitAction n c t x k = x k := by rw [cnotBitAction_def, Function.update_of_ne hk]

/-- When $c \ne t$, `cnotBitAction n c t` is an involution on $\mathbb{Z}_2^n$. -/
lemma cnotBitAction_involutive {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    Function.Involutive (cnotBitAction n c t) := by
  intro x; ext k
  by_cases hk : k = t
  · subst hk
    simp only [cnotBitAction_self, cnotBitAction_ne hct]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · simp [hk]

/-- $n$-qubit unitary matrix of $\mathrm{CNOT}(c, t)$ in the computational basis
$\{|x\rangle : x \in \mathbb{Z}_2^n\}$. -/
def cnotUnitary (n : ℕ) (c t : Fin n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun y x => if y = cnotBitAction n c t x then 1 else 0

/-- Entry evaluation of `cnotUnitary`. -/
@[simp, grind =]
lemma cnotUnitary_apply (n : ℕ) (c t : Fin n) (y x : Fin n → ZMod 2) :
    cnotUnitary n c t y x = if y = cnotBitAction n c t x then 1 else 0 := rfl

/-- Canonical two-qubit CNOT gate $\mathrm{CNOT}(0, 1)$ on $\mathbb{Z}_2^2$. -/
def cnotGate2 : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ := cnotUnitary 2 0 1

/-- Definitional expansion of `cnotGate2`. -/
lemma cnotGate2_def : cnotGate2 = cnotUnitary 2 0 1 := rfl

/-- Canonical equivalence between two-qubit bitstrings $\mathbb{Z}_2^2$ and `Fin 4` in
lexicographic order $|00\rangle, |01\rangle, |10\rangle, |11\rangle$. -/
def twoQubitEquiv : (Fin 2 → ZMod 2) ≃ Fin 4 where
  toFun x := ⟨2 * (x 0).val + (x 1).val, by
    set a := (x 0).val; set b := (x 1).val
    have ha : a < 2 := ZMod.val_lt (x 0); have hb : b < 2 := ZMod.val_lt (x 1); omega⟩
  invFun k := ![((k.val / 2 : ℕ) : ZMod 2), ((k.val % 2 : ℕ) : ZMod 2)]
  left_inv x := by
    ext i; set a := (x 0).val; set b := (x 1).val
    have ha : a < 2 := ZMod.val_lt (x 0); have hb : b < 2 := ZMod.val_lt (x 1)
    fin_cases i
    · change (((2 * a + b) / 2 : ℕ) : ZMod 2) = x 0
      rw [show (2 * a + b) / 2 = a by omega, ZMod.natCast_zmod_val]
    · change (((2 * a + b) % 2 : ℕ) : ZMod 2) = x 1
      rw [show (2 * a + b) % 2 = b by omega, ZMod.natCast_zmod_val]
  right_inv k := by fin_cases k <;> rfl

/-- Explicit $4 \times 4$ matrix form of `cnotGate2` in computational basis order. -/
lemma cnotGate2_eq_finFour :
    cnotGate2.submatrix twoQubitEquiv.symm twoQubitEquiv.symm =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, 0, 1;
         0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cnotGate2_def, cnotUnitary_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    split_ifs with h <;>
    first | rfl | (exfalso; revert h; decide)

/-- Hermiticity of `hadamardGate`. -/
lemma isHermitian_hadamardGate : hadamardGate.IsHermitian := by
  ext i j
  have hi := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) i
  have hj := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) j
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp

/-- Involutivity of `hadamardGate`: $H^2 = I$. -/
@[simp]
lemma hadamardGate_mul_self : hadamardGate * hadamardGate = 1 := by
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : ∀ f : ZMod 2 → ℂ, (∑ x : ZMod 2, f x) = f 0 + f 1 :=
    fun f => by rw [huniv, Finset.sum_pair (by decide)]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  ext i j
  have hi := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) i
  have hj := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) j
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rw [Matrix.mul_apply, hsum] <;>
    simp only [hadamardGate_apply, Matrix.one_apply, h01, h10, ↓reduceIte, and_self, and_false,
      false_and, mul_one, mul_neg, neg_mul, neg_neg, add_neg_cancel]
  · rw [hsq]; norm_num
  · rw [hsq]; norm_num

/-- Unitarity of `hadamardGate`: $H \in \mathrm{U}(2)$. -/
lemma hadamardGate_mem_unitaryGroup : hadamardGate ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_hadamardGate.eq,
    hadamardGate_mul_self]

/-- Right unitary identity for `phaseSGate`: $S S^{\dagger} = I$. -/
@[simp]
lemma phaseSGate_mul_conjTranspose : phaseSGate * phaseSGateᴴ = 1 := by
  ext i j
  have hi := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) i
  have hj := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) j
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [Matrix.mul_apply]

/-- Left unitary identity for `phaseSGate`: $S^{\dagger} S = I$. -/
@[simp]
lemma conjTranspose_mul_phaseSGate : phaseSGateᴴ * phaseSGate = 1 := by
  ext i j
  have hi := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) i
  have hj := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) j
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [Matrix.mul_apply]

/-- Unitarity of `phaseSGate`: $S \in \mathrm{U}(2)$. -/
lemma phaseSGate_mem_unitaryGroup : phaseSGate ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseSGate_mul_conjTranspose]

/-- Hermiticity of `cnotUnitary n c t` whenever $c \ne t$. -/
lemma isHermitian_cnotUnitary {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (cnotUnitary n c t).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, cnotUnitary_apply]
  by_cases h : x = cnotBitAction n c t y
  · have h' : y = cnotBitAction n c t x := (cnotBitAction_involutive hct).eq_iff.mp h.symm
    rw [h, h', cnotBitAction_involutive hct]
    simp only [↓reduceIte, star_one]
  · have h' : y ≠ cnotBitAction n c t x :=
      fun hy => h ((cnotBitAction_involutive hct).eq_iff.mpr hy).symm
    simp only [h, h', ↓reduceIte, star_zero]

/-- Involutivity of `cnotUnitary n c t` whenever $c \ne t$. -/
lemma cnotUnitary_mul_self {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotUnitary n c t * cnotUnitary n c t = 1 := by
  ext y x
  simp only [Matrix.mul_apply, cnotUnitary_apply, mul_boole]
  rw [Finset.sum_ite_eq' Finset.univ (cnotBitAction n c t x)]
  simp only [Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  rw [cnotBitAction_involutive hct x, eq_comm]

/-- Unitarity of `cnotUnitary n c t` whenever $c \ne t$. -/
lemma cnotUnitary_mem_unitaryGroup {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotUnitary n c t ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (isHermitian_cnotUnitary hct).eq, cnotUnitary_mul_self hct]

/-- Unitarity of `cnotGate2`. -/
lemma cnotGate2_mem_unitaryGroup : cnotGate2 ∈ Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ :=
  cnotUnitary_mem_unitaryGroup (by decide)

/-- Single-qubit unitary element corresponding to `hadamardGate`. -/
noncomputable def hadamardGateUnitary : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨hadamardGate, hadamardGate_mem_unitaryGroup⟩

/-- Single-qubit unitary element corresponding to `phaseSGate`. -/
def phaseSGateUnitary : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨phaseSGate, phaseSGate_mem_unitaryGroup⟩

/-- Single-qubit Clifford group $\mathcal{C}_1 = \langle H, S \rangle \le \mathrm{U}(2)$. -/
noncomputable def singleQubitCliffordGroup : Subgroup (Matrix.unitaryGroup (ZMod 2) ℂ) :=
  Subgroup.closure {hadamardGateUnitary, phaseSGateUnitary}

/-- Lift a single-qubit unitary $U \in \mathrm{U}(2)$ to qubit $i$ of an $n$-qubit register via
`Matrix.subsystemLift`. -/
def subsystemLiftUnitary {n : ℕ} (i : Fin n) :
    Matrix.unitaryGroup (ZMod 2) ℂ →* Matrix.unitaryGroup (Fin n → ZMod 2) ℂ where
  toFun U := ⟨Matrix.subsystemLift i (U : Matrix (ZMod 2) (ZMod 2) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      ← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul]
    have hU : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hU, Matrix.subsystemLift_one]⟩
  map_one' := by ext σ τ; simp only [OneMemClass.coe_one, Matrix.subsystemLift_one]
  map_mul' U V := by ext σ τ; simp only [Submonoid.coe_mul, Matrix.subsystemLift_mul]

/-- Underlying matrix of `subsystemLiftUnitary i U` is `Matrix.subsystemLift i U`. -/
@[simp, grind =]
lemma coe_subsystemLiftUnitary {n : ℕ} (i : Fin n) (U : Matrix.unitaryGroup (ZMod 2) ℂ) :
    ((subsystemLiftUnitary i U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
      Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
      Matrix.subsystemLift i (U : Matrix (ZMod 2) (ZMod 2) ℂ) := rfl

/-- $n$-qubit unitary element for Hadamard on qubit $i$. -/
noncomputable def hadamardUnitary (n : ℕ) (i : Fin n) :
    Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  subsystemLiftUnitary i hadamardGateUnitary

/-- $n$-qubit unitary element for phase gate $S$ on qubit $i$. -/
def phaseSUnitary (n : ℕ) (i : Fin n) :
    Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  subsystemLiftUnitary i phaseSGateUnitary

/-- $n$-qubit unitary element for $\mathrm{CNOT}(c, t)$ with $c \ne t$. -/
def cnotGateUnitary (n : ℕ) (c t : Fin n) (hct : c ≠ t) :
    Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
  ⟨cnotUnitary n c t, cnotUnitary_mem_unitaryGroup hct⟩

/-- Generating set of the $n$-qubit Clifford group consisting of single-qubit $H$ and $S$ gates
and two-qubit $\mathrm{CNOT}(c, t)$ gates ($c \ne t$). -/
noncomputable def cliffordGenerators (n : ℕ) : Set (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :=
  {U | (∃ i, U = hadamardUnitary n i) ∨
       (∃ i, U = phaseSUnitary n i) ∨
       (∃ (c t : Fin n) (hct : c ≠ t), U = cnotGateUnitary n c t hct)}

/-- The $n$-qubit Clifford group $\mathcal{C}_n = \langle H, S, \mathrm{CNOT} \rangle$ as a
subgroup of $\mathrm{U}(2^n)$. -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :=
  Subgroup.closure (cliffordGenerators n)

/-- Definitional expansion of `cliffordGroup`. -/
lemma cliffordGroup_def (n : ℕ) : cliffordGroup n = Subgroup.closure (cliffordGenerators n) := rfl

private lemma list_prod_subsystemLift_apply {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup)
    (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) (σ τ : Fin n → ZMod 2) :
    (L.map fun i => Matrix.subsystemLift i (M i)).prod σ τ =
      if ∀ j, j ∉ L → σ j = τ j then (L.map fun i => M i (σ i) (τ i)).prod else 0 := by
  classical
  induction L generalizing σ with
  | nil => simp [Matrix.one_apply, funext_iff]
  | cons a L ih =>
    rw [List.nodup_cons] at hnd; rcases hnd with ⟨ha, hnd'⟩
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    simp_rw [Matrix.subsystemLift_apply, ih hnd']
    rw [Finset.sum_eq_single (Function.update σ a (τ a))]
    · have h1 : ∀ j, j ≠ a → σ j = Function.update σ a (τ a) j :=
        fun j hj => (Function.update_of_ne hj (τ a) σ).symm
      have hiff : (∀ j, j ∉ L → Function.update σ a (τ a) j = τ j) ↔
          ∀ j, j ∉ a :: L → σ j = τ j := by
        refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
        · have hja : j ≠ a := fun hjeq => hj (hjeq ▸ List.mem_cons_self)
          simpa [Function.update_of_ne hja] using h j (fun hjL => hj (List.mem_cons_of_mem a hjL))
        · by_cases hja : j = a
          · subst hja; simp
          · simpa [Function.update_of_ne hja] using h j (by simp [hja, hj])
      have hprod : (L.map fun i => M i (Function.update σ a (τ a) i) (τ i)).prod =
          (L.map fun i => M i (σ i) (τ i)).prod := by
        congr 1; refine List.map_congr_left fun i hi => ?_
        rw [Function.update_of_ne (fun hia => by subst hia; exact ha hi)]
      simp only [eq_true h1, ↓reduceIte, Function.update_self, hprod, List.map_cons,
        List.prod_cons]
      by_cases hcond : ∀ j, j ∉ a :: L → σ j = τ j
      · split_ifs with hA
        · rfl
        · exact absurd (hiff.mpr hcond) hA
      · split_ifs with hA
        · exact absurd (hiff.mp hA) hcond
        · simp
    · intro ρ _ hne
      by_cases h1 : ∀ j, j ≠ a → σ j = ρ j
      · by_cases h2 : ∀ k, k ∉ L → ρ k = τ k
        · exfalso; apply hne; ext j
          by_cases hja : j = a
          · rw [hja, Function.update_self]; exact h2 a ha
          · rw [Function.update_of_ne hja]; exact (h1 j hja).symm
        · simp [eq_false h2]
      · simp [eq_false h1]
    · simp

private lemma fin_prod_eq_list_map_prod {α : Type*} [CommMonoid α] :
    ∀ (n : ℕ) (f : Fin n → α), (∏ i : Fin n, f i) = ((List.finRange n).map f).prod
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.prod_univ_succ, List.finRange_succ, List.map_cons, List.prod_cons,
      fin_prod_eq_list_map_prod n (fun i => f i.succ), List.map_map]
    rfl

/-- Decomposition of `Matrix.piKronecker` as the ordered list product of single-qubit
`Matrix.subsystemLift` operators across `List.finRange n`. -/
lemma piKronecker_eq_list_prod_subsystemLift {n : ℕ}
    (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix.piKronecker M =
      ((List.finRange n).map fun i => Matrix.subsystemLift i (M i)).prod := by
  ext σ τ
  rw [list_prod_subsystemLift_apply (List.finRange n) (List.nodup_finRange n)]
  have hvac : ∀ j : Fin n, j ∉ List.finRange n → σ j = τ j :=
    fun j hj => (hj (List.mem_finRange j)).elim
  simp only [eq_true hvac, ↓reduceIte, Matrix.piKronecker_apply]
  exact fin_prod_eq_list_map_prod n fun i => M i (σ i) (τ i)

private lemma subsystemLiftUnitary_mem_cliffordGroup {n : ℕ} (i : Fin n)
    {U : Matrix.unitaryGroup (ZMod 2) ℂ} (hU : U ∈ singleQubitCliffordGroup) :
    subsystemLiftUnitary i U ∈ cliffordGroup n := by
  have hle : singleQubitCliffordGroup ≤
      Subgroup.comap (subsystemLiftUnitary i) (cliffordGroup n) := by
    rw [singleQubitCliffordGroup, Subgroup.closure_le]
    intro V hV; rcases hV with rfl | rfl
    · exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))
  exact hle hU

private lemma coe_list_prod_subsystemLiftUnitary {n : ℕ}
    (L : List (Fin n)) (U : Fin n → Matrix.unitaryGroup (ZMod 2) ℂ) :
    (((L.map fun i => subsystemLiftUnitary i (U i)).prod :
      Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
      Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
      (L.map fun i => Matrix.subsystemLift i (U i : Matrix (ZMod 2) (ZMod 2) ℂ)).prod := by
  induction L with
  | nil => simp
  | cons i L ih => simp [ih]

/-- Every $n$-fold Kronecker product `Matrix.piKronecker U` of single-qubit Clifford gates belongs
to the $n$-qubit Clifford group `cliffordGroup n`. -/
theorem piKronecker_mem_cliffordGroup {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ i, U i ∈ singleQubitCliffordGroup) :
    (⟨Matrix.piKronecker fun i => (U i : Matrix (ZMod 2) (ZMod 2) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
      have h1 : (fun i => (U i : Matrix (ZMod 2) (ZMod 2) ℂ) *
          (U i : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
          fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
        funext i; exact Matrix.mem_unitaryGroup_iff.mp (U i).2
      rw [h1, Matrix.piKronecker_one]⟩ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) ∈
      cliffordGroup n := by
  have hprod :
      (⟨Matrix.piKronecker fun i => (U i : Matrix (ZMod 2) (ZMod 2) ℂ), by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
        have h1 : (fun i => (U i : Matrix (ZMod 2) (ZMod 2) ℂ) *
            (U i : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
            fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
          funext i; exact Matrix.mem_unitaryGroup_iff.mp (U i).2
        rw [h1, Matrix.piKronecker_one]⟩ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) =
        ((List.finRange n).map fun i => subsystemLiftUnitary i (U i)).prod := by
    refine Subtype.ext (Matrix.ext fun σ τ => ?_)
    rw [coe_list_prod_subsystemLiftUnitary]
    exact congr_fun₂
      (piKronecker_eq_list_prod_subsystemLift fun i => (U i : Matrix (ZMod 2) (ZMod 2) ℂ)) σ τ
  rw [hprod]
  refine Subgroup.list_prod_mem _ fun V hV => ?_
  rw [List.mem_map] at hV; rcases hV with ⟨i, _, rfl⟩
  exact subsystemLiftUnitary_mem_cliffordGroup i (hU i)

/-- Canonical equivalence between single-qubit bitstrings `Fin 1 → ZMod 2` and `ZMod 2`. -/
def singleQubitBitEquiv : (Fin 1 → ZMod 2) ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)

/-- Group isomorphism between $\mathrm{U}(2^1)$ on `Fin 1 → ZMod 2` and $\mathrm{U}(2)$ on
`ZMod 2`. -/
def singleQubitUnitaryEquiv :
    Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ ≃* Matrix.unitaryGroup (ZMod 2) ℂ :=
  { toEquiv :=
      { toFun := fun U =>
          ⟨(U : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ).submatrix
              singleQubitBitEquiv.symm singleQubitBitEquiv.symm, by
            have hU2 := U.2
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU2 ⊢
            ext a b
            have hU := congr_fun₂ hU2 (singleQubitBitEquiv.symm a) (singleQubitBitEquiv.symm b)
            simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.one_apply, singleQubitBitEquiv.symm.injective.eq_iff] at hU ⊢
            rw [Equiv.sum_comp singleQubitBitEquiv.symm fun k =>
              (U : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ)
                (singleQubitBitEquiv.symm a) k *
                star ((U : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ)
                  (singleQubitBitEquiv.symm b) k), hU]⟩
        invFun := fun V =>
          ⟨(V : Matrix (ZMod 2) (ZMod 2) ℂ).submatrix
              singleQubitBitEquiv singleQubitBitEquiv, by
            have hV2 := V.2
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hV2 ⊢
            ext σ τ
            have hV := congr_fun₂ hV2 (singleQubitBitEquiv σ) (singleQubitBitEquiv τ)
            simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.one_apply] at hV ⊢
            rw [Equiv.sum_comp singleQubitBitEquiv fun k =>
              (V : Matrix (ZMod 2) (ZMod 2) ℂ) (singleQubitBitEquiv σ) k *
                star ((V : Matrix (ZMod 2) (ZMod 2) ℂ) (singleQubitBitEquiv τ) k), hV]
            by_cases h : σ = τ
            · simp [h]
            · have h' : singleQubitBitEquiv σ ≠ singleQubitBitEquiv τ :=
                fun heq => h (singleQubitBitEquiv.injective heq)
              simp [h, h']⟩
        left_inv := fun U => by
          refine Subtype.ext (Matrix.ext fun σ τ => ?_)
          simp only [Matrix.submatrix_apply, singleQubitBitEquiv.symm_apply_apply]
        right_inv := fun V => by
          refine Subtype.ext (Matrix.ext fun (a b : ZMod 2) => ?_)
          simp only [Matrix.submatrix_apply, singleQubitBitEquiv.apply_symm_apply] }
    map_mul' := fun U₁ U₂ => by
      refine Subtype.ext (Matrix.ext fun (a b : ZMod 2) => ?_)
      simp only [Submonoid.coe_mul, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp singleQubitBitEquiv.symm fun k =>
        (U₁ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) (singleQubitBitEquiv.symm a) k *
          (U₂ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ)
            k (singleQubitBitEquiv.symm b)).symm }

private lemma singleQubitUnitaryEquiv_subsystemLift (V : Matrix.unitaryGroup (ZMod 2) ℂ) :
    singleQubitUnitaryEquiv (subsystemLiftUnitary (0 : Fin 1) V) = V := by
  refine Subtype.ext (Matrix.ext fun (a b : ZMod 2) => ?_)
  dsimp only [singleQubitUnitaryEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.submatrix_apply, coe_subsystemLiftUnitary]
  simp [singleQubitBitEquiv]

/-- For $n = 1$, the Clifford group $\mathcal{C}_1$ is generated solely by $H$ and $S$
($\mathcal{C}_1 = \langle H, S \rangle$). -/
theorem cliffordGroup_one_eq_singleQubit :
    Subgroup.map singleQubitUnitaryEquiv.toMonoidHom (cliffordGroup 1) =
      singleQubitCliffordGroup := by
  have hgen : cliffordGenerators 1 = {hadamardUnitary 1 0, phaseSUnitary 1 0} := by
    ext U
    simp only [cliffordGenerators, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨c, t, hct, _⟩)
      · exact Or.inl (by rw [Fin.eq_zero i])
      · exact Or.inr (by rw [Fin.eq_zero i])
      · exact (hct (Subsingleton.elim c t)).elim
    · rintro (rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
  rw [cliffordGroup_def, hgen, MonoidHom.map_closure]
  congr 1; ext V
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨U, rfl | rfl, rfl⟩
    · exact Or.inl (singleQubitUnitaryEquiv_subsystemLift hadamardGateUnitary)
    · exact Or.inr (singleQubitUnitaryEquiv_subsystemLift phaseSGateUnitary)
  · rintro (rfl | rfl)
    · exact ⟨hadamardUnitary 1 0, Or.inl rfl,
        singleQubitUnitaryEquiv_subsystemLift hadamardGateUnitary⟩
    · exact ⟨phaseSUnitary 1 0, Or.inr rfl,
        singleQubitUnitaryEquiv_subsystemLift phaseSGateUnitary⟩

end CliffordGroup

/-! ### Section 2.2: Elementary Row/Column Operations and CNOT Parity Matrices -/

section RowColOps

/-- Elementary row addition matrix $\llbracket R(c, t) \rrbracket = I + E_{t, c}$ over
$\mathbb{Z}_2$, whose left-multiplication adds row $c$ to row $t$ modulo $2$. -/
def rowOpMat (n : ℕ) (c t : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.transvection t c 1

/-- Definitional expansion of `rowOpMat`. -/
lemma rowOpMat_def (n : ℕ) (c t : Fin n) :
    rowOpMat n c t = 1 + Matrix.single t c (1 : ZMod 2) := rfl

/-- Elementary column addition matrix $\llbracket C(c, t) \rrbracket = I + E_{c, t}$ over
$\mathbb{Z}_2$, whose right-multiplication adds column $c$ to column $t$ modulo $2$. -/
def colOpMat (n : ℕ) (c t : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.transvection c t 1

/-- Definitional expansion of `colOpMat`. -/
lemma colOpMat_def (n : ℕ) (c t : Fin n) :
    colOpMat n c t = 1 + Matrix.single c t (1 : ZMod 2) := rfl

/-- Transpose duality between row and column operations:
$\llbracket R(c, t) \rrbracket^{\top} = \llbracket C(c, t) \rrbracket$. -/
@[simp] lemma rowOpMat_transpose (n : ℕ) (c t : Fin n) :
    (rowOpMat n c t)ᵀ = colOpMat n c t := by simp [rowOpMat_def, colOpMat_def]

/-- Swapping control and target exchanges column and row operations:
$\llbracket C(c, t) \rrbracket = \llbracket R(t, c) \rrbracket$. -/
lemma colOpMat_eq_rowOpMat_swap (n : ℕ) (c t : Fin n) :
    colOpMat n c t = rowOpMat n t c := rfl

/-- Entrywise action of left-multiplying $M$ by $\llbracket R(c, t) \rrbracket$:
row $t$ becomes $M_{t, \cdot} + M_{c, \cdot}$ (vanishing to $0$ over $\mathbb{Z}_2$ when
$c = t$) and every other row is unchanged. -/
lemma rowOpMat_mul_apply {n : ℕ} {c t : Fin n}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (rowOpMat n c t * M) i j = if i = t then M t j + M c j else M i j := by
  by_cases hi : i = t <;> simp [rowOpMat, hi]

/-- Entrywise action of right-multiplying $M$ by $\llbracket C(c, t) \rrbracket$:
column $t$ becomes $M_{\cdot, t} + M_{\cdot, c}$ (vanishing to $0$ over $\mathbb{Z}_2$ when
$c = t$) and every other column is unchanged. -/
lemma mul_colOpMat_apply {n : ℕ} {c t : Fin n}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (M * colOpMat n c t) i j = if j = t then M i t + M i c else M i j := by
  by_cases hj : j = t <;> simp [colOpMat, hj]

/-- Involutivity of `rowOpMat n c t` over $\mathbb{Z}_2$ whenever $c \ne t$. -/
@[simp] lemma rowOpMat_mul_self_of_ne {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    rowOpMat n c t * rowOpMat n c t = 1 := by
  rw [rowOpMat, Matrix.transvection_mul_transvection_same t c hct.symm 1 1]
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  rw [htwo, Matrix.transvection_zero]

/-- Involutivity of `colOpMat n c t` over $\mathbb{Z}_2$ whenever $c \ne t$. -/
@[simp] lemma colOpMat_mul_self_of_ne {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    colOpMat n c t * colOpMat n c t = 1 := by
  rw [colOpMat_eq_rowOpMat_swap]; exact rowOpMat_mul_self_of_ne hct.symm

/-- Determinant of `rowOpMat n c t` equals $1$ whenever $c \ne t$. -/
@[simp] lemma det_rowOpMat_of_ne {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    (rowOpMat n c t).det = 1 :=
  Matrix.det_transvection_of_ne t c hct.symm 1

/-- Invertibility of `rowOpMat n c t` whenever $c \ne t$. -/
lemma isUnit_rowOpMat_of_ne {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    IsUnit (rowOpMat n c t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_rowOpMat_of_ne hct]; exact isUnit_one)

/-- Degenerate self-operation `rowOpMat n c c` has zero row $c$ and therefore determinant $0$. -/
@[simp] lemma det_rowOpMat_self {n : ℕ} (c : Fin n) :
    (rowOpMat n c c).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero c fun j => ?_
  by_cases hj : j = c
  · subst hj
    simp only [rowOpMat_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_same]
    decide
  · simp [rowOpMat_def, Ne.symm hj]

end RowColOps

section CNOTParity

/-- A CNOT gate on $n$ qubits specified by a control wire `ctrl` and a target wire `target`. -/
@[ext]
structure CNOTGate (n : ℕ) where
  /-- Control qubit wire index. -/
  ctrl : Fin n
  /-- Target qubit wire index. -/
  target : Fin n
  deriving DecidableEq

/-- Validity predicate for a CNOT gate: control and target wires must be distinct. -/
def CNOTGate.IsValid {n : ℕ} (g : CNOTGate n) : Prop := g.ctrl ≠ g.target

/-- Definitional expansion of `CNOTGate.IsValid`. -/
lemma CNOTGate.isValid_def {n : ℕ} (g : CNOTGate n) : g.IsValid ↔ g.ctrl ≠ g.target := Iff.rfl

/-- Unfolding simp lemma for `CNOTGate.IsValid`. -/
@[simp, grind =]
lemma CNOTGate.isValid_iff {n : ℕ} (g : CNOTGate n) : g.IsValid ↔ g.ctrl ≠ g.target := Iff.rfl

/-- An $n$-qubit CNOT circuit represented as a list of CNOT gates in left-to-right execution
order. -/
abbrev CNOTCircuit (n : ℕ) := List (CNOTGate n)

/-- Validity predicate for a CNOT circuit: every gate in the circuit has distinct control and
target wires. -/
def CNOTCircuit.IsValid {n : ℕ} (C : CNOTCircuit n) : Prop := ∀ g ∈ C, g.IsValid

/-- Definitional expansion of `CNOTCircuit.IsValid`. -/
lemma CNOTCircuit.isValid_def {n : ℕ} (C : CNOTCircuit n) :
    CNOTCircuit.IsValid C ↔ ∀ g ∈ C, g.IsValid := Iff.rfl

/-- Unfolding simp lemma for `CNOTCircuit.IsValid`. -/
@[simp, grind =]
lemma CNOTCircuit.isValid_iff {n : ℕ} (C : CNOTCircuit n) :
    CNOTCircuit.IsValid C ↔ ∀ g ∈ C, g.IsValid := Iff.rfl

/-- Classical computational-basis action of an $n$-qubit CNOT circuit on $x \in \mathbb{Z}_2^n$. -/
def evalCNOTCircuit (n : ℕ) : CNOTCircuit n → (Fin n → ZMod 2) → (Fin n → ZMod 2)
  | [], x => x
  | g :: C, x => evalCNOTCircuit n C (cnotBitAction n g.ctrl g.target x)

/-- Evaluation of the empty CNOT circuit is the identity. -/
@[simp, grind =]
lemma evalCNOTCircuit_nil (n : ℕ) (x : Fin n → ZMod 2) : evalCNOTCircuit n [] x = x := rfl

/-- Evaluation of a cons circuit `g :: C` applies `g` first and then `C`. -/
@[simp, grind =]
lemma evalCNOTCircuit_cons (n : ℕ) (g : CNOTGate n) (C : CNOTCircuit n)
    (x : Fin n → ZMod 2) :
    evalCNOTCircuit n (g :: C) x =
      evalCNOTCircuit n C (cnotBitAction n g.ctrl g.target x) := rfl

/-- Evaluation of concatenated circuits `C₁ ++ C₂` composes `evalCNOTCircuit n C₁` followed by
`evalCNOTCircuit n C₂`. -/
@[simp]
lemma evalCNOTCircuit_append (n : ℕ) (C₁ C₂ : CNOTCircuit n) (x : Fin n → ZMod 2) :
    evalCNOTCircuit n (C₁ ++ C₂) x = evalCNOTCircuit n C₂ (evalCNOTCircuit n C₁ x) := by
  induction C₁ generalizing x with
  | nil => rfl
  | cons g C₁ ih => simp [ih]

/-- Unitary matrix of an $n$-qubit CNOT circuit in the computational basis. -/
def cnotCircuitMatrix (n : ℕ) :
    CNOTCircuit n → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
  | [] => 1
  | g :: C => cnotCircuitMatrix n C * cnotUnitary n g.ctrl g.target

/-- Unitary matrix of the empty CNOT circuit is the identity matrix. -/
@[simp] lemma cnotCircuitMatrix_nil (n : ℕ) : cnotCircuitMatrix n [] = 1 := rfl

/-- Unitary matrix of `g :: C` left-multiplies the gate unitary by `cnotCircuitMatrix n C`. -/
@[simp] lemma cnotCircuitMatrix_cons (n : ℕ) (g : CNOTGate n) (C : CNOTCircuit n) :
    cnotCircuitMatrix n (g :: C) = cnotCircuitMatrix n C * cnotUnitary n g.ctrl g.target := rfl

/-- Unitary matrix of concatenated circuits `C₁ ++ C₂`. -/
@[simp]
lemma cnotCircuitMatrix_append (n : ℕ) (C₁ C₂ : CNOTCircuit n) :
    cnotCircuitMatrix n (C₁ ++ C₂) = cnotCircuitMatrix n C₂ * cnotCircuitMatrix n C₁ := by
  induction C₁ with
  | nil => simp
  | cons g C₁ ih => simp [ih, Matrix.mul_assoc]

/-- The $n \times n$ binary parity matrix of an $n$-qubit CNOT circuit, whose $(i, j)$ entry
records whether input wire $i$ participates in the parity sum on output wire $j$. -/
def parityMatrix (n : ℕ) : CNOTCircuit n → Matrix (Fin n) (Fin n) (ZMod 2)
  | [] => 1
  | g :: C => rowOpMat n g.target g.ctrl * parityMatrix n C

/-- The parity matrix of an empty $n$-qubit circuit is the $n \times n$ identity matrix. -/
@[simp] lemma parityMatrix_nil (n : ℕ) : parityMatrix n [] = 1 := rfl

/-- Cons decomposition of the parity matrix:
`parityMatrix n (g :: C) = rowOpMat n g.target g.ctrl * parityMatrix n C`. -/
@[simp] lemma parityMatrix_cons (n : ℕ) (g : CNOTGate n) (C : CNOTCircuit n) :
    parityMatrix n (g :: C) = rowOpMat n g.target g.ctrl * parityMatrix n C := rfl

/-- Single-gate CNOT parity matrix identity:
`parityMatrix n [⟨c, t⟩] = 1 * colOpMat n c t` and `1 * colOpMat n c t = rowOpMat n t c * 1`. -/
lemma parityMatrix_singleton (n : ℕ) (c t : Fin n) :
    parityMatrix n [⟨c, t⟩] = 1 * colOpMat n c t ∧
      1 * colOpMat n c t = rowOpMat n t c * 1 := by
  simp [colOpMat_eq_rowOpMat_swap]

/-- Concatenation law for parity matrices:
`parityMatrix n (C₁ ++ C₂) = parityMatrix n C₁ * parityMatrix n C₂`. -/
@[simp]
lemma parityMatrix_append (n : ℕ) (C₁ C₂ : CNOTCircuit n) :
    parityMatrix n (C₁ ++ C₂) = parityMatrix n C₁ * parityMatrix n C₂ := by
  induction C₁ with
  | nil => simp
  | cons g C₁ ih => simp [ih, Matrix.mul_assoc]

private lemma vecMul_rowOpMat_swap (n : ℕ) (c t : Fin n) (x : Fin n → ZMod 2) :
    Matrix.vecMul x (rowOpMat n t c) = cnotBitAction n c t x := by
  ext j
  simp only [Matrix.vecMul, dotProduct, rowOpMat_def, Matrix.add_apply, Matrix.one_apply,
    mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, x i * if i = j then (1 : ZMod 2) else 0) = x j := by simp
  have h2 : (∑ i : Fin n, x i * Matrix.single c t (1 : ZMod 2) i j) =
      if j = t then x c else 0 := by
    by_cases hj : j = t
    · subst hj
      rw [Finset.sum_eq_single c]
      · simp
      · intro i _ hic
        simp only [Matrix.single_apply, hic.symm, false_and, ↓reduceIte, mul_zero]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro i _
        simp only [Matrix.single_apply, Ne.symm hj, and_false, ↓reduceIte, mul_zero]
  rw [h1, h2]
  by_cases hj : j = t
  · subst hj; simp [add_comm]
  · simp [hj]

/-- Fundamental correspondence between circuit evaluation and the parity matrix:
evaluating `C` on input bitstring `x` equals the row-vector matrix product `x ᵥ* parityMatrix n C`.
-/
theorem evalCNOTCircuit_eq_vecMul_parityMatrix (n : ℕ) (C : CNOTCircuit n)
    (x : Fin n → ZMod 2) :
    evalCNOTCircuit n C x = Matrix.vecMul x (parityMatrix n C) := by
  induction C generalizing x with
  | nil => simp [Matrix.vecMul_one]
  | cons g C ih =>
    rw [evalCNOTCircuit_cons, ih, parityMatrix_cons, ← Matrix.vecMul_vecMul,
      vecMul_rowOpMat_swap]

/-- Computational-basis matrix semantics of a CNOT circuit: the $(y, x)$ entry of
`cnotCircuitMatrix n C` is $1$ iff $y = \mathrm{evalCNOTCircuit}\,n\,C\,x$. -/
theorem cnotCircuitMatrix_eq_basisPerm (n : ℕ) (C : CNOTCircuit n) :
    cnotCircuitMatrix n C =
      Matrix.of fun y x => if y = evalCNOTCircuit n C x then 1 else 0 := by
  induction C with
  | nil =>
    ext y x
    simp only [cnotCircuitMatrix_nil, Matrix.one_apply, evalCNOTCircuit_nil, Matrix.of_apply]
    by_cases h : y = x <;> simp [h]
  | cons g C ih =>
    ext y x
    rw [cnotCircuitMatrix_cons, ih, Matrix.mul_apply]
    simp only [Matrix.of_apply, cnotUnitary_apply, mul_boole]
    rw [Finset.sum_ite_eq' Finset.univ (cnotBitAction n g.ctrl g.target x)]
    simp only [Finset.mem_univ, ↓reduceIte, evalCNOTCircuit_cons]
    by_cases h : y = evalCNOTCircuit n C (cnotBitAction n g.ctrl g.target x) <;> simp [h]

/-- Basis-permutation characterization of `cnotCircuitMatrix` directly in terms of the parity
matrix `parityMatrix n C`. -/
theorem cnotCircuitMatrix_eq_parityBasisPerm (n : ℕ) (C : CNOTCircuit n) :
    cnotCircuitMatrix n C =
      Matrix.of fun y x => if y = Matrix.vecMul x (parityMatrix n C) then 1 else 0 := by
  rw [cnotCircuitMatrix_eq_basisPerm]
  ext y x
  simp only [Matrix.of_apply, evalCNOTCircuit_eq_vecMul_parityMatrix]

/-- Every valid CNOT circuit defines a unitary operator in the $n$-qubit Clifford group
`cliffordGroup n`. -/
theorem cnotCircuitMatrix_mem_cliffordGroup {n : ℕ} {C : CNOTCircuit n}
    (hC : CNOTCircuit.IsValid C) :
    ∃ hU : cnotCircuitMatrix n C ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ,
      (⟨cnotCircuitMatrix n C, hU⟩ : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) ∈
        cliffordGroup n := by
  induction C with
  | nil => exact ⟨Submonoid.one_mem _, Subgroup.one_mem _⟩
  | cons g C ih =>
    have hg : g.IsValid := hC g List.mem_cons_self
    have hC' : CNOTCircuit.IsValid C := fun x hx => hC x (List.mem_cons_of_mem g hx)
    obtain ⟨hUC, hmemC⟩ := ih hC'
    have hUg : cnotUnitary n g.ctrl g.target ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
      cnotUnitary_mem_unitaryGroup hg
    refine ⟨Submonoid.mul_mem _ hUC hUg, ?_⟩
    exact Subgroup.mul_mem _ hmemC
      (Subgroup.subset_closure (Or.inr (Or.inr ⟨g.ctrl, g.target, hg, rfl⟩)))

/-- Counterexample witnessing the composition-order discrepancy in `def: CNOT composition`:
for $n = 2$ and $C = [\mathrm{CNOT}(1, 0)]$, right-concatenating $\mathrm{CNOT}(0, 1)$ gives
$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$, whereas left-multiplying by
$\llbracket R(1, 0) \rrbracket$ gives $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ (which
instead corresponds to left-concatenating $\mathrm{CNOT}(0, 1)$ before $C$). -/
theorem erratum_def_cnot_composition :
    let C : CNOTCircuit 2 := [⟨1, 0⟩]
    parityMatrix 2 (C ++ [⟨0, 1⟩]) = !![1, 1; 1, 0] ∧
      rowOpMat 2 1 0 * parityMatrix 2 C = !![0, 1; 1, 1] ∧
      parityMatrix 2 (C ++ [⟨0, 1⟩]) ≠ rowOpMat 2 1 0 * parityMatrix 2 C ∧
      parityMatrix 2 ([⟨0, 1⟩] ++ C) = rowOpMat 2 1 0 * parityMatrix 2 C := by
  intro C
  have h1 : parityMatrix 2 (C ++ [⟨0, 1⟩]) = !![1, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h2 : rowOpMat 2 1 0 * parityMatrix 2 C = !![0, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hne : parityMatrix 2 (C ++ [⟨0, 1⟩]) ≠ rowOpMat 2 1 0 * parityMatrix 2 C := by
    rw [h1, h2]; intro heq
    have h00 : (!![(1 : ZMod 2), 1; 1, 0]) 0 0 = (!![(0 : ZMod 2), 1; 1, 1]) 0 0 :=
      congr_fun₂ heq 0 0
    simp at h00
  exact ⟨h1, h2, hne, by simp [C]⟩

end CNOTParity

section FullRankAndSynthesis

/-- Every valid $n$-qubit CNOT circuit has an invertible parity matrix over $\mathbb{Z}_2$. -/
theorem isUnit_parityMatrix {n : ℕ} {C : CNOTCircuit n} (hC : CNOTCircuit.IsValid C) :
    IsUnit (parityMatrix n C) := by
  induction C with
  | nil => rw [parityMatrix_nil]; exact isUnit_one
  | cons g C ih =>
    have hg : g.IsValid := hC g List.mem_cons_self
    rw [parityMatrix_cons]
    exact (isUnit_rowOpMat_of_ne hg.symm).mul
      (ih fun x hx => hC x (List.mem_cons_of_mem g hx))

/-- Every valid $n$-qubit CNOT circuit has parity matrix determinant equal to $1$ over
$\mathbb{Z}_2$. -/
theorem det_parityMatrix {n : ℕ} {C : CNOTCircuit n} (hC : CNOTCircuit.IsValid C) :
    (parityMatrix n C).det = 1 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    have hg : g.IsValid := hC g List.mem_cons_self
    rw [parityMatrix_cons, Matrix.det_mul, det_rowOpMat_of_ne hg.symm,
      ih fun x hx => hC x (List.mem_cons_of_mem g hx), mul_one]

/-- Every valid $n$-qubit CNOT circuit has an $n \times n$ parity matrix of full rank $n$. -/
theorem rank_parityMatrix {n : ℕ} {C : CNOTCircuit n} (hC : CNOTCircuit.IsValid C) :
    (parityMatrix n C).rank = n := by
  rw [Matrix.rank_of_isUnit _ (isUnit_parityMatrix hC), Fintype.card_fin]

/-- Apply a list of row operations `[(i₀, j₀), ..., (i_{t-1}, j_{t-1})]` sequentially on the
left to a binary matrix `A`:
$R(i_{t-1}, j_{t-1}) \cdots R(i_1, j_1) R(i_0, j_0) A$. -/
def applyRowOps (n : ℕ) :
    List (Fin n × Fin n) → Matrix (Fin n) (Fin n) (ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2)
  | [], A => A
  | (i, j) :: ops, A => applyRowOps n ops (rowOpMat n i j * A)

/-- Definitional expansion of `applyRowOps` on `[]`. -/
@[simp, grind =]
lemma applyRowOps_nil (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    applyRowOps n [] A = A := rfl

/-- Definitional expansion of `applyRowOps` on `(i, j) :: ops`. -/
@[simp, grind =]
lemma applyRowOps_cons (n : ℕ) (i j : Fin n) (ops : List (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    applyRowOps n ((i, j) :: ops) A = applyRowOps n ops (rowOpMat n i j * A) := rfl

/-- Synthesize a CNOT circuit from a sequence of row operations
`[(i₀, j₀), ..., (i_{t-1}, j_{t-1})]` by mapping each row addition $R(i_k, j_k)$ to
$\mathrm{CNOT}(j_k, i_k)$ in circuit order. -/
def synthesizeFromRowOps (n : ℕ) (ops : List (Fin n × Fin n)) : CNOTCircuit n :=
  ops.map fun p => ⟨p.2, p.1⟩

/-- Definitional expansion of `synthesizeFromRowOps`. -/
lemma synthesizeFromRowOps_def (n : ℕ) (ops : List (Fin n × Fin n)) :
    synthesizeFromRowOps n ops = ops.map fun p => ⟨p.2, p.1⟩ := rfl

/-- Evaluation of `synthesizeFromRowOps` on `[]`. -/
@[simp] lemma synthesizeFromRowOps_nil (n : ℕ) : synthesizeFromRowOps n [] = [] := rfl

/-- Evaluation of `synthesizeFromRowOps` on `(i, j) :: ops`. -/
@[simp] lemma synthesizeFromRowOps_cons (n : ℕ) (i j : Fin n) (ops : List (Fin n × Fin n)) :
    synthesizeFromRowOps n ((i, j) :: ops) = ⟨j, i⟩ :: synthesizeFromRowOps n ops := rfl

private lemma det_applyRowOps_eq_zero_of_det_eq_zero {n : ℕ} (ops : List (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det = 0) :
    (applyRowOps n ops M).det = 0 := by
  induction ops generalizing M with
  | nil => simpa using hM
  | cons r ops ih => exact ih (rowOpMat n r.1 r.2 * M) (by rw [Matrix.det_mul, hM, mul_zero])

private lemma det_applyRowOps_eq_zero_of_mem_eq {n : ℕ} (ops : List (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n × Fin n) (hp : p ∈ ops)
    (hpEq : p.1 = p.2) :
    (applyRowOps n ops A).det = 0 := by
  induction ops generalizing A with
  | nil => simp at hp
  | cons q ops ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [applyRowOps_cons]
      refine det_applyRowOps_eq_zero_of_det_eq_zero ops (rowOpMat n p.1 p.2 * A) ?_
      rw [Matrix.det_mul, ← hpEq, det_rowOpMat_self, zero_mul]
    · exact ih (rowOpMat n q.1 q.2 * A) hp'

private lemma ne_of_mem_of_det_applyRowOps_eq_one {n : ℕ} (ops : List (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hdet : (applyRowOps n ops A).det = 1) :
    ∀ p ∈ ops, p.1 ≠ p.2 := by
  intro p hp hpEq
  have hzero := det_applyRowOps_eq_zero_of_mem_eq ops A p hp hpEq
  rw [hzero] at hdet; exact absurd hdet (by decide)

private lemma parityMatrix_synthesize_mul_applyRowOps {n : ℕ} (ops : List (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hne : ∀ p ∈ ops, p.1 ≠ p.2) :
    parityMatrix n (synthesizeFromRowOps n ops) * applyRowOps n ops A = A := by
  induction ops generalizing A with
  | nil => simp
  | cons p ops ih =>
    rcases p with ⟨i, j⟩
    have hij : i ≠ j := hne (i, j) List.mem_cons_self
    have hne' : ∀ q ∈ ops, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem (i, j) hq)
    rw [synthesizeFromRowOps_cons, parityMatrix_cons, applyRowOps_cons, Matrix.mul_assoc,
      ih (rowOpMat n i j * A) hne', ← Matrix.mul_assoc, rowOpMat_mul_self_of_ne hij,
      Matrix.one_mul]

/-- Reverse-engineering CNOT circuit synthesis: if row operations `ops` reduce a binary matrix
`A` to the identity matrix $I$, then `synthesizeFromRowOps n ops` is a valid CNOT circuit with
parity matrix `A`, and therefore shares the exact classical and unitary semantics of any circuit
representing `A`. -/
theorem reverse_engineering_cnot_synthesis {n : ℕ} (ops : List (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (h : applyRowOps n ops A = 1) :
    CNOTCircuit.IsValid (synthesizeFromRowOps n ops) ∧
      parityMatrix n (synthesizeFromRowOps n ops) = A ∧
      (∀ C : CNOTCircuit n, parityMatrix n C = A →
        evalCNOTCircuit n (synthesizeFromRowOps n ops) = evalCNOTCircuit n C ∧
          cnotCircuitMatrix n (synthesizeFromRowOps n ops) = cnotCircuitMatrix n C) := by
  have hdet : (applyRowOps n ops A).det = 1 := by rw [h, Matrix.det_one]
  have hne : ∀ p ∈ ops, p.1 ≠ p.2 := ne_of_mem_of_det_applyRowOps_eq_one ops A hdet
  have hvalid : CNOTCircuit.IsValid (synthesizeFromRowOps n ops) := by
    intro g hg; rw [synthesizeFromRowOps_def, List.mem_map] at hg
    rcases hg with ⟨p, hp, rfl⟩; exact (hne p hp).symm
  have hpar : parityMatrix n (synthesizeFromRowOps n ops) = A := by
    have hmul := parityMatrix_synthesize_mul_applyRowOps ops A hne
    rwa [h, Matrix.mul_one] at hmul
  refine ⟨hvalid, hpar, fun C hC => ?_⟩
  have hparEq : parityMatrix n (synthesizeFromRowOps n ops) = parityMatrix n C :=
    hpar.trans hC.symm
  refine ⟨funext fun x => ?_, ?_⟩
  · rw [evalCNOTCircuit_eq_vecMul_parityMatrix, evalCNOTCircuit_eq_vecMul_parityMatrix, hparEq]
  · rw [cnotCircuitMatrix_eq_parityBasisPerm, cnotCircuitMatrix_eq_parityBasisPerm, hparEq]

end FullRankAndSynthesis

section SWAPCircuitsAndPermSynthesis

/-- Three-CNOT decomposition of a SWAP gate between qubits `a` and `b`:
$\mathrm{CNOT}(a, b) \circ \mathrm{CNOT}(b, a) \circ \mathrm{CNOT}(a, b)$. -/
def swapGate (n : ℕ) (a b : Fin n) : CNOTCircuit n := [⟨a, b⟩, ⟨b, a⟩, ⟨a, b⟩]

/-- Definitional expansion of `swapGate`. -/
lemma swapGate_def (n : ℕ) (a b : Fin n) : swapGate n a b = [⟨a, b⟩, ⟨b, a⟩, ⟨a, b⟩] := rfl

/-- Validity of `swapGate n a b` whenever `a ≠ b`. -/
lemma swapGate_isValid {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    CNOTCircuit.IsValid (swapGate n a b) := by
  intro g hg
  simp only [swapGate_def, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact hab
  · exact hab.symm
  · exact hab

/-- A SWAP gate on $n$ qubits specified by two wire indices `fst` and `snd`. -/
@[ext]
structure SWAPGate (n : ℕ) where
  /-- First swapped qubit wire index. -/
  fst : Fin n
  /-- Second swapped qubit wire index. -/
  snd : Fin n
  deriving DecidableEq

/-- Validity predicate for a SWAP gate: its two wires must be distinct. -/
def SWAPGate.IsValid {n : ℕ} (g : SWAPGate n) : Prop := g.fst ≠ g.snd

/-- Definitional expansion of `SWAPGate.IsValid`. -/
lemma SWAPGate.isValid_def {n : ℕ} (g : SWAPGate n) : g.IsValid ↔ g.fst ≠ g.snd := Iff.rfl

/-- Unfolding simp lemma for `SWAPGate.IsValid`. -/
@[simp, grind =]
lemma SWAPGate.isValid_iff {n : ℕ} (g : SWAPGate n) : g.IsValid ↔ g.fst ≠ g.snd := Iff.rfl

/-- An $n$-qubit SWAP circuit represented as a list of SWAP gates. -/
abbrev SWAPCircuit (n : ℕ) := List (SWAPGate n)

/-- Validity predicate for a SWAP circuit: every SWAP gate has distinct wires. -/
def SWAPCircuit.IsValid {n : ℕ} (S : SWAPCircuit n) : Prop := ∀ g ∈ S, g.IsValid

/-- Definitional expansion of `SWAPCircuit.IsValid`. -/
lemma SWAPCircuit.isValid_def {n : ℕ} (S : SWAPCircuit n) :
    SWAPCircuit.IsValid S ↔ ∀ g ∈ S, g.IsValid := Iff.rfl

/-- Unfolding simp lemma for `SWAPCircuit.IsValid`. -/
@[simp, grind =]
lemma SWAPCircuit.isValid_iff {n : ℕ} (S : SWAPCircuit n) :
    SWAPCircuit.IsValid S ↔ ∀ g ∈ S, g.IsValid := Iff.rfl

/-- Expansion of a SWAP circuit into a CNOT circuit via 3-CNOT SWAP decompositions. -/
def swapCircuit (n : ℕ) (S : SWAPCircuit n) : CNOTCircuit n :=
  S.flatMap fun g => swapGate n g.fst g.snd

/-- Expansion of `swapCircuit` on `[]`. -/
@[simp] lemma swapCircuit_nil (n : ℕ) : swapCircuit n [] = [] := rfl

/-- Expansion of `swapCircuit` on `g :: S`. -/
@[simp] lemma swapCircuit_cons (n : ℕ) (g : SWAPGate n) (S : SWAPCircuit n) :
    swapCircuit n (g :: S) = swapGate n g.fst g.snd ++ swapCircuit n S := rfl

/-- Expansion of `swapCircuit` on `S₁ ++ S₂`. -/
@[simp] lemma swapCircuit_append (n : ℕ) (S₁ S₂ : SWAPCircuit n) :
    swapCircuit n (S₁ ++ S₂) = swapCircuit n S₁ ++ swapCircuit n S₂ := List.flatMap_append

/-- A valid SWAP circuit expands into a valid CNOT circuit. -/
lemma swapCircuit_isValid {n : ℕ} {S : SWAPCircuit n} (hS : SWAPCircuit.IsValid S) :
    CNOTCircuit.IsValid (swapCircuit n S) := by
  induction S with
  | nil => simp
  | cons g S ih =>
    rw [swapCircuit_cons]
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact swapGate_isValid (hS g List.mem_cons_self) x hx1
    · exact ih (fun y hy => hS y (List.mem_cons_of_mem g hy)) x hx2

/-- Binary permutation matrix associated with a permutation $\sigma \in S_n$. -/
def permMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  σ.permMatrix (ZMod 2)

/-- Definitional expansion of `permMatrix`. -/
lemma permMatrix_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrix n σ = σ.permMatrix (ZMod 2) := rfl

/-- Entry evaluation of `permMatrix n σ`: entry $(i, j)$ is $1$ iff $\sigma(i) = j$. -/
@[simp, grind =]
lemma permMatrix_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix n σ i j = if σ i = j then 1 else 0 := by
  simp only [permMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]

/-- Determinant of a binary permutation matrix over $\mathbb{Z}_2$ equals $1$. -/
@[simp]
lemma det_permMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) : (permMatrix n σ).det = 1 := by
  rw [permMatrix_def, Matrix.det_permutation]
  have h1 : (1 : ZMod 2) = -1 := by decide
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, ← h1]

private lemma rowOpMat_mul_of_apply {n : ℕ} {c t : Fin n}
    (f : Fin n → Fin n → ZMod 2) :
    rowOpMat n c t * Matrix.of f =
      Matrix.of fun i j => if i = t then f t j + f c j else f i j := by
  ext i j; exact rowOpMat_mul_apply (Matrix.of f) i j

private lemma one_eq_matrixOf (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) (ZMod 2)) =
      Matrix.of fun i j => if i = j then 1 else 0 := by
  ext i j; simp [Matrix.one_apply]

/-- Parity matrix of `swapGate n a b` (`a ≠ b`) equals the transposition permutation matrix
`permMatrix n (Equiv.swap a b)`. -/
lemma parityMatrix_swapGate {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    parityMatrix n (swapGate n a b) = permMatrix n (Equiv.swap a b) := by
  rw [swapGate_def, parityMatrix_cons, parityMatrix_cons, parityMatrix_cons, parityMatrix_nil,
    one_eq_matrixOf]
  dsimp only
  rw [rowOpMat_mul_of_apply, rowOpMat_mul_of_apply, rowOpMat_mul_of_apply]
  ext i j
  simp only [Matrix.of_apply, permMatrix_apply]
  by_cases hia : i = a
  · rw [show (Equiv.swap a b) i = b from hia ▸ Equiv.swap_apply_left a b]
    simp only [hia, ↓reduceIte, hab, hab.symm]
    set x : ZMod 2 := if a = j then 1 else 0
    set y : ZMod 2 := if b = j then 1 else 0
    rw [add_left_comm y x y, CharTwo.add_self_eq_zero, add_zero, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add]
  · by_cases hib : i = b
    · rw [show (Equiv.swap a b) i = a from hib ▸ Equiv.swap_apply_right a b]
      simp only [hib, ↓reduceIte, hab.symm]
      rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
      simp only [hia, hib, ↓reduceIte]

/-- Every valid SWAP circuit has a parity matrix equal to the permutation matrix of some
permutation $\sigma \in S_n$. -/
theorem parityMatrix_swapCircuit_isPerm {n : ℕ} {S : SWAPCircuit n}
    (hS : SWAPCircuit.IsValid S) :
    ∃ σ : Equiv.Perm (Fin n), parityMatrix n (swapCircuit n S) = permMatrix n σ := by
  induction S with
  | nil => exact ⟨1, by simp [permMatrix_def]⟩
  | cons g S ih =>
    have hg : g.IsValid := hS g List.mem_cons_self
    obtain ⟨σ, hσ⟩ := ih (fun x hx => hS x (List.mem_cons_of_mem g hx))
    refine ⟨σ * Equiv.swap g.fst g.snd, ?_⟩
    rw [swapCircuit_cons, parityMatrix_append, parityMatrix_swapGate hg, hσ, permMatrix_def,
      permMatrix_def, ← Matrix.permMatrix_mul]
    rfl

/-- Conversely, every permutation $\sigma \in S_n$ is realized as the parity matrix of a valid
SWAP circuit. -/
theorem exists_swapCircuit_parityMatrix_eq_permMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∃ S : SWAPCircuit n,
      SWAPCircuit.IsValid S ∧ parityMatrix n (swapCircuit n S) = permMatrix n σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[], by simp, by simp [permMatrix_def]⟩
  | swap_mul f x y hxy ih =>
    rcases ih with ⟨S, hS, hP⟩
    refine ⟨S ++ [⟨x, y⟩], ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg1 | hg2
      · exact hS g hg1
      · simp only [List.mem_singleton] at hg2; subst hg2; exact hxy
    · rw [swapCircuit_append, parityMatrix_append, hP]
      simp [parityMatrix_swapGate hxy, permMatrix_def, Matrix.permMatrix_mul]

/-- Reverse-engineering CNOT circuit synthesis up to qubit permutation: if row operations `ops`
reduce a binary matrix `A` to the parity matrix of a valid SWAP circuit `S`, then concatenating
`synthesizeFromRowOps n ops` with `swapCircuit n S` yields a valid CNOT circuit with parity
matrix `A` and identical classical and unitary semantics to any circuit representing `A`. -/
theorem reverse_engineering_cnot_synthesis_up_to_perm {n : ℕ} (ops : List (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (S : SWAPCircuit n) (hS : SWAPCircuit.IsValid S)
    (h : applyRowOps n ops A = parityMatrix n (swapCircuit n S)) :
    CNOTCircuit.IsValid (synthesizeFromRowOps n ops ++ swapCircuit n S) ∧
      parityMatrix n (synthesizeFromRowOps n ops ++ swapCircuit n S) = A ∧
      (∀ C : CNOTCircuit n, parityMatrix n C = A →
        evalCNOTCircuit n (synthesizeFromRowOps n ops ++ swapCircuit n S) =
            evalCNOTCircuit n C ∧
          cnotCircuitMatrix n (synthesizeFromRowOps n ops ++ swapCircuit n S) =
            cnotCircuitMatrix n C) := by
  have hSwapValid : CNOTCircuit.IsValid (swapCircuit n S) := swapCircuit_isValid hS
  have hdet : (applyRowOps n ops A).det = 1 := by rw [h]; exact det_parityMatrix hSwapValid
  have hne : ∀ p ∈ ops, p.1 ≠ p.2 := ne_of_mem_of_det_applyRowOps_eq_one ops A hdet
  have hSynValid : CNOTCircuit.IsValid (synthesizeFromRowOps n ops) := by
    intro g hg; rw [synthesizeFromRowOps_def, List.mem_map] at hg
    rcases hg with ⟨p, hp, rfl⟩; exact (hne p hp).symm
  have hFullValid : CNOTCircuit.IsValid (synthesizeFromRowOps n ops ++ swapCircuit n S) := by
    intro g hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · exact hSynValid g hg1
    · exact hSwapValid g hg2
  have hpar : parityMatrix n (synthesizeFromRowOps n ops ++ swapCircuit n S) = A := by
    rw [parityMatrix_append, ← h]; exact parityMatrix_synthesize_mul_applyRowOps ops A hne
  refine ⟨hFullValid, hpar, fun C hC => ?_⟩
  have hparEq :
      parityMatrix n (synthesizeFromRowOps n ops ++ swapCircuit n S) = parityMatrix n C :=
    hpar.trans hC.symm
  refine ⟨funext fun x => ?_, ?_⟩
  · rw [evalCNOTCircuit_eq_vecMul_parityMatrix, evalCNOTCircuit_eq_vecMul_parityMatrix, hparEq]
  · rw [cnotCircuitMatrix_eq_parityBasisPerm, cnotCircuitMatrix_eq_parityBasisPerm, hparEq]

end SWAPCircuitsAndPermSynthesis

section Concrete4QBenchmarks

/-- Four-qubit benchmark CNOT circuit from the circuit-to-parity-matrix correspondence figure:
`CNOT(0, 1); CNOT(2, 1); CNOT(0, 3); CNOT(1, 3); CNOT(2, 0); CNOT(1, 2); CNOT(3, 1)`. -/
def example4QCircuit : CNOTCircuit 4 :=
  [⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 3⟩, ⟨1, 3⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨3, 1⟩]

/-- Expected $4 \times 4$ binary parity matrix of `example4QCircuit`. -/
def example4QParityMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, 1, 1, 0;
     0, 0, 1, 1;
     1, 0, 0, 1;
     0, 1, 0, 1]

/-- Validity of `example4QCircuit`. -/
lemma example4QCircuit_isValid : CNOTCircuit.IsValid example4QCircuit := by
  intro g hg
  simp only [example4QCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [CNOTGate.isValid_iff] <;> decide

/-- Verification that `parityMatrix 4 example4QCircuit = example4QParityMatrix`. -/
theorem parityMatrix_example4QCircuit :
    parityMatrix 4 example4QCircuit = example4QParityMatrix := by
  rw [example4QCircuit, parityMatrix_cons, parityMatrix_cons, parityMatrix_cons,
    parityMatrix_cons, parityMatrix_cons, parityMatrix_cons, parityMatrix_cons,
    parityMatrix_nil, one_eq_matrixOf]
  dsimp only
  iterate 7 rw [rowOpMat_mul_of_apply]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Verification of the output parity terms of `example4QCircuit`:
$(x_0 \oplus x_2,\; x_0 \oplus x_3,\; x_0 \oplus x_1,\; x_1 \oplus x_2 \oplus x_3)$. -/
theorem evalCNOTCircuit_example4QCircuit (x : Fin 4 → ZMod 2) :
    evalCNOTCircuit 4 example4QCircuit x =
      ![x 0 + x 2, x 0 + x 3, x 0 + x 1, x 1 + x 2 + x 3] := by
  rw [evalCNOTCircuit_eq_vecMul_parityMatrix, parityMatrix_example4QCircuit]
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, example4QParityMatrix, Fin.sum_univ_four]

/-- Four-qubit benchmark SWAP circuit mapping input wires $(0, 1, 2, 3)$ to output wires
$(2', 0', 3', 1')$. -/
def example4QSwapCircuit : SWAPCircuit 4 := [⟨0, 1⟩, ⟨1, 3⟩, ⟨2, 3⟩]

/-- Validity of `example4QSwapCircuit`. -/
lemma example4QSwapCircuit_isValid : SWAPCircuit.IsValid example4QSwapCircuit := by
  intro g hg
  simp only [example4QSwapCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rw [SWAPGate.isValid_iff] <;> decide

/-- Verification that the parity matrix of `example4QSwapCircuit` equals the permutation matrix
$\begin{pmatrix} 0 & 0 & 1 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 1 & 0 & 0 \end{pmatrix}$. -/
theorem parityMatrix_example4QSwapCircuit :
    parityMatrix 4 (swapCircuit 4 example4QSwapCircuit) =
      !![0, 0, 1, 0;
         1, 0, 0, 0;
         0, 0, 0, 1;
         0, 1, 0, 0] := by
  rw [example4QSwapCircuit, swapCircuit_cons, swapCircuit_cons, swapCircuit_cons,
    swapCircuit_nil, List.append_nil, parityMatrix_append, parityMatrix_append,
    parityMatrix_swapGate (by decide), parityMatrix_swapGate (by decide),
    parityMatrix_swapGate (by decide), permMatrix_def, permMatrix_def, permMatrix_def,
    ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, ← permMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [permMatrix_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    decide

/-- Verification of the wire permutation action of `example4QSwapCircuit`: output wires
$(0', 1', 2', 3')$ receive $(x_1, x_3, x_0, x_2)$. -/
theorem evalCNOTCircuit_example4QSwapCircuit (x : Fin 4 → ZMod 2) :
    evalCNOTCircuit 4 (swapCircuit 4 example4QSwapCircuit) x = ![x 1, x 3, x 0, x 2] := by
  rw [evalCNOTCircuit_eq_vecMul_parityMatrix, parityMatrix_example4QSwapCircuit]
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]

end Concrete4QBenchmarks

end Papers.arxiv_2405_19891
