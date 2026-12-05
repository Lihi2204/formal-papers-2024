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

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Basis Kets and Single-Qubit Gates for Shallow Scalar Product Circuits

This module defines the canonical $n$-qubit all-zero computational basis ket
$|0\rangle^{\otimes n}$, the single-qubit basis kets $|0\rangle, |1\rangle$ in
`QubitSpace 1`, and the unitary single-qubit gates $H$, $S$, $S^\dagger$, and $X$ on `QubitSpace 1`
used throughout arXiv:2411.19072v1 (`main.tex`).

## Main declarations

- `Papers.arxiv_2411_19072.ketZero`, `Papers.arxiv_2411_19072.ket0`,
  `Papers.arxiv_2411_19072.ket1`: computational all-zero $n$-qubit ket and single-qubit basis
  kets $|0\rangle, |1\rangle \in \mathrm{QubitSpace}(1)$.
- `Papers.arxiv_2411_19072.hadamardGate`, `Papers.arxiv_2411_19072.sGateMat`,
  `Papers.arxiv_2411_19072.sDagGateMat`, `Papers.arxiv_2411_19072.sGate`,
  `Papers.arxiv_2411_19072.sDagGate`, `Papers.arxiv_2411_19072.xGate`: single-qubit Hadamard,
  $S$, $S^\dagger$, and Pauli-$X$ unitary gates on `QubitSpace 1`, together with their basis
  actions, adjoints, and $(HS^\dagger)|0\rangle = \frac{1}{\sqrt{2}}(|0\rangle - i|1\rangle)$.

## Source correspondence

- `main.tex` (`arXiv:2411.19072v1`):
  - Standing $n$-qubit notation (`main.tex:106-111`): `ketZero`, `ket0`, `ket1`
  - Single-qubit $H, S^\dagger, X$ gates (`main.tex:121, 184, 256, 331`): `hadamardGate`, `sGate`,
    `sDagGate`, `xGate`, `hadamard_trans_sDag_ket0`

## Formalization Notes

None in this primitives module.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace ComplexOrder

section BasisKets

/-- The all-zero computational basis state $|0\rangle^{\otimes n} \in \mathrm{QubitSpace}(n)$. -/
noncomputable def ketZero (n : ℕ) : QubitSpace n :=
  ket (fun _ : Fin n ↦ false)

/-- Definitional expansion of `ketZero`. -/
lemma ketZero_def (n : ℕ) : ketZero n = ket (fun _ : Fin n ↦ false) := by
  unfold ketZero; rfl

/-- Coordinate evaluation of `ketZero`. -/
@[simp, grind =] lemma ketZero_apply (n : ℕ) (x : Fin n → Bool) :
    (ketZero n).ofLp x = if x = (fun _ ↦ false) then 1 else 0 := by
  simp [ketZero_def]

/-- Norm of `ketZero n`. -/
@[simp] lemma norm_ketZero (n : ℕ) : ‖ketZero n‖ = 1 := by
  rw [ketZero_def, norm_ket]

/-- `ketZero n` is a normalized quantum state. -/
lemma isNormalizedState_ketZero (n : ℕ) : IsNormalizedState (ketZero n) := by
  rw [ketZero_def]; exact isNormalizedState_ket _

/-- Single-qubit computational basis state $|0\rangle \in \mathrm{QubitSpace}(1)$. -/
noncomputable def ket0 : QubitSpace 1 :=
  ket ![false]

/-- Single-qubit computational basis state $|1\rangle \in \mathrm{QubitSpace}(1)$. -/
noncomputable def ket1 : QubitSpace 1 :=
  ket ![true]

/-- Definitional expansion of `ket0`. -/
lemma ket0_def : ket0 = ket ![false] := by
  unfold ket0; rfl

/-- Definitional expansion of `ket1`. -/
lemma ket1_def : ket1 = ket ![true] := by
  unfold ket1; rfl

/-- `ketZero 1` coincides with `ket0`. -/
lemma ketZero_one : ketZero 1 = ket0 := by
  rw [ketZero_def, ket0_def]
  congr 1
  ext i
  fin_cases i
  rfl

/-- Norm of `ket0`. -/
@[simp] lemma norm_ket0 : ‖ket0‖ = 1 := by
  rw [ket0_def, norm_ket]

/-- Norm of `ket1`. -/
@[simp] lemma norm_ket1 : ‖ket1‖ = 1 := by
  rw [ket1_def, norm_ket]

/-- `ket0` is normalized. -/
lemma isNormalizedState_ket0 : IsNormalizedState ket0 := by
  rw [ket0_def]; exact isNormalizedState_ket _

/-- `ket1` is normalized. -/
lemma isNormalizedState_ket1 : IsNormalizedState ket1 := by
  rw [ket1_def]; exact isNormalizedState_ket _

/-- Inner product of computational basis states $|x\rangle$ and $|y\rangle$. -/
@[simp] lemma inner_ket_ket {n : ℕ} (x y : Fin n → Bool) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_ket_left, ket_apply, eq_comm]

/-- Inner product $\langle 0 | 0 \rangle = 1$. -/
lemma inner_ket0_ket0 : ⟪ket0, ket0⟫_ℂ = 1 := by
  simp [ket0_def]

/-- Inner product $\langle 1 | 1 \rangle = 1$. -/
lemma inner_ket1_ket1 : ⟪ket1, ket1⟫_ℂ = 1 := by
  simp [ket1_def]

/-- Inner product $\langle 0 | 1 \rangle = 0$. -/
@[simp] lemma inner_ket0_ket1 : ⟪ket0, ket1⟫_ℂ = 0 := by
  simp [ket0_def, ket1_def]

/-- Inner product $\langle 1 | 0 \rangle = 0$. -/
@[simp] lemma inner_ket1_ket0 : ⟪ket1, ket0⟫_ℂ = 0 := by
  simp [ket0_def, ket1_def]

/-- `ket0` is orthogonal to `ket1` and hence distinct from it. -/
lemma ket0_ne_ket1 : ket0 ≠ ket1 := by
  intro h
  have := congr_arg (fun ψ : QubitSpace 1 ↦ ⟪ket0, ψ⟫_ℂ) h
  simp at this

end BasisKets

section SingleQubitGates

private noncomputable def finTwoUnitaryToQubit1
    (U : Matrix.unitaryGroup (Fin 2) ℂ) : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  (singleQubitSpaceEquiv.trans (Matrix.UnitaryGroup.toLinearIsometryEquiv U)).trans
    singleQubitSpaceEquiv.symm

private lemma finTwoUnitaryToQubit1_symm (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (finTwoUnitaryToQubit1 U).symm = finTwoUnitaryToQubit1 U⁻¹ := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  change singleQubitSpaceEquiv.symm
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).symm (singleQubitSpaceEquiv ψ)) =
    singleQubitSpaceEquiv.symm
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv U⁻¹) (singleQubitSpaceEquiv ψ))
  congr 1
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply U (singleQubitSpaceEquiv ψ)).symm

private lemma singleQubitIndexEquiv_symm_zero :
    singleQubitIndexEquiv.symm 0 = ![false] := by
  ext i; fin_cases i; simp [finTwoEquiv]

private lemma singleQubitIndexEquiv_symm_one :
    singleQubitIndexEquiv.symm 1 = ![true] := by
  ext i; fin_cases i; simp [finTwoEquiv]

private lemma finTwoUnitaryToQubit1_apply_ket0 (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    finTwoUnitaryToQubit1 U ket0 = (U.1 0 0) • ket0 + (U.1 1 0) • ket1 := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  simp only [finTwoUnitaryToQubit1, LinearIsometryEquiv.trans_apply,
    singleQubitSpaceEquiv_symm_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket0_def, ket1_def, ket_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, singleQubitSpaceEquiv_apply,
    singleQubitIndexEquiv_symm_zero, singleQubitIndexEquiv_symm_one,
    singleQubitIndexEquiv_apply, finTwoEquiv]
  rcases hx with rfl | rfl <;> simp

private lemma finTwoUnitaryToQubit1_apply_ket1 (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    finTwoUnitaryToQubit1 U ket1 = (U.1 0 1) • ket0 + (U.1 1 1) • ket1 := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  simp only [finTwoUnitaryToQubit1, LinearIsometryEquiv.trans_apply,
    singleQubitSpaceEquiv_symm_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket0_def, ket1_def, ket_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, singleQubitSpaceEquiv_apply,
    singleQubitIndexEquiv_symm_zero, singleQubitIndexEquiv_symm_one,
    singleQubitIndexEquiv_apply, finTwoEquiv]
  rcases hx with rfl | rfl <;> simp

/-- Single-qubit Hadamard unitary gate on `QubitSpace 1`, lifted from
`QuantumInformation.hadamardMat`. -/
noncomputable def hadamardGate : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  finTwoUnitaryToQubit1 ⟨hadamardMat, hadamardMat_mem_unitaryGroup⟩

/-- Action of `hadamardGate` on $|0\rangle$: $H|0\rangle = \frac{1}{\sqrt{2}}(|0\rangle +
|1\rangle)$. -/
@[simp] lemma hadamardGate_ket0 :
    hadamardGate ket0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket0 + ket1) := by
  unfold hadamardGate
  rw [finTwoUnitaryToQubit1_apply_ket0]
  simp [hadamardMat_apply, smul_add]

/-- Action of `hadamardGate` on $|1\rangle$: $H|1\rangle = \frac{1}{\sqrt{2}}(|0\rangle -
|1\rangle)$. -/
@[simp] lemma hadamardGate_ket1 :
    hadamardGate ket1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket0 - ket1) := by
  unfold hadamardGate
  rw [finTwoUnitaryToQubit1_apply_ket1]
  simp [hadamardMat_apply, sub_eq_add_neg]

/-- `hadamardGate` is self-inverse: $H^\dagger = H$. -/
@[simp] lemma hadamardGate_symm : hadamardGate.symm = hadamardGate := by
  have hinv : (⟨hadamardMat, hadamardMat_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Fin 2) ℂ)⁻¹ =
      ⟨hadamardMat, hadamardMat_mem_unitaryGroup⟩ := by
    ext i j
    rw [Matrix.UnitaryGroup.inv_apply, Matrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [hadamardMat_apply]
  unfold hadamardGate
  rw [finTwoUnitaryToQubit1_symm, hinv]

/-- Applying `hadamardGate` twice yields the identity. -/
@[simp] lemma hadamardGate_comp_self :
    hadamardGate.trans hadamardGate = LinearIsometryEquiv.refl ℂ (QubitSpace 1) := by
  ext ψ x
  rw [LinearIsometryEquiv.trans_apply]
  have h := hadamardGate.symm_apply_apply ψ
  rw [hadamardGate_symm] at h
  rw [h]
  rfl

/-- Matrix representation of the single-qubit phase gate $S = \mathrm{diag}(1, i)$. -/
noncomputable def sGateMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.I]

/-- Matrix representation of the adjoint phase gate $S^\dagger = \mathrm{diag}(1, -i)$. -/
noncomputable def sDagGateMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -Complex.I]

/-- `sGateMat` belongs to $\mathrm{U}(2)$. -/
lemma sGateMat_mem_unitaryGroup : sGateMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sGateMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `sDagGateMat` belongs to $\mathrm{U}(2)$. -/
lemma sDagGateMat_mem_unitaryGroup : sDagGateMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sDagGateMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Single-qubit phase gate $S$ on `QubitSpace 1`. -/
noncomputable def sGate : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  finTwoUnitaryToQubit1 ⟨sGateMat, sGateMat_mem_unitaryGroup⟩

/-- Single-qubit adjoint phase gate $S^\dagger$ on `QubitSpace 1`. -/
noncomputable def sDagGate : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  finTwoUnitaryToQubit1 ⟨sDagGateMat, sDagGateMat_mem_unitaryGroup⟩

/-- Action of `sGate` on $|0\rangle$. -/
@[simp] lemma sGate_ket0 : sGate ket0 = ket0 := by
  unfold sGate
  rw [finTwoUnitaryToQubit1_apply_ket0]
  simp [sGateMat]

/-- Action of `sGate` on $|1\rangle$. -/
@[simp] lemma sGate_ket1 : sGate ket1 = Complex.I • ket1 := by
  unfold sGate
  rw [finTwoUnitaryToQubit1_apply_ket1]
  simp [sGateMat]

/-- Action of `sDagGate` on $|0\rangle$. -/
@[simp] lemma sDagGate_ket0 : sDagGate ket0 = ket0 := by
  unfold sDagGate
  rw [finTwoUnitaryToQubit1_apply_ket0]
  simp [sDagGateMat]

/-- Action of `sDagGate` on $|1\rangle$. -/
@[simp] lemma sDagGate_ket1 : sDagGate ket1 = (-Complex.I) • ket1 := by
  unfold sDagGate
  rw [finTwoUnitaryToQubit1_apply_ket1]
  simp [sDagGateMat]

/-- `sDagGate` is the inverse of `sGate`. -/
@[simp] lemma sGate_symm : sGate.symm = sDagGate := by
  have hinv : (⟨sGateMat, sGateMat_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Fin 2) ℂ)⁻¹ =
      ⟨sDagGateMat, sDagGateMat_mem_unitaryGroup⟩ := by
    ext i j
    rw [Matrix.UnitaryGroup.inv_apply, Matrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [sGateMat, sDagGateMat]
  unfold sGate sDagGate
  rw [finTwoUnitaryToQubit1_symm, hinv]

/-- `sGate` is the inverse of `sDagGate`. -/
@[simp] lemma sDagGate_symm : sDagGate.symm = sGate := by
  rw [← sGate_symm, LinearIsometryEquiv.symm_symm]

/-- Applying `hadamardGate` followed by `sDagGate` to $|0\rangle$ yields
$\frac{1}{\sqrt{2}}(|0\rangle - i|1\rangle)$ (`main.tex:184`). -/
lemma hadamard_trans_sDag_ket0 :
    (hadamardGate.trans sDagGate) ket0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket0 - Complex.I • ket1) := by
  rw [LinearIsometryEquiv.trans_apply, hadamardGate_ket0, map_smul, map_add, sDagGate_ket0,
    sDagGate_ket1, neg_smul, sub_eq_add_neg]

/-- Applying `hadamardGate` followed by `sGate` to $|0\rangle$ yields
$\frac{1}{\sqrt{2}}(|0\rangle + i|1\rangle)$. -/
lemma hadamard_trans_s_ket0 :
    (hadamardGate.trans sGate) ket0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket0 + Complex.I • ket1) := by
  rw [LinearIsometryEquiv.trans_apply, hadamardGate_ket0, map_smul, map_add, sGate_ket0,
    sGate_ket1]

/-- Single-qubit Pauli-$X$ gate on `QubitSpace 1`. -/
noncomputable def xGate : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1 :=
  pauliXLinearIsometryEquiv 0

/-- `xGate` swaps $|0\rangle$ to $|1\rangle$. -/
@[simp] lemma xGate_ket0 : xGate ket0 = ket1 := by
  unfold xGate
  rw [pauliXLinearIsometryEquiv_apply, ket0_def, pauliXOp_ket, ket1_def]
  congr 1
  ext i
  fin_cases i
  simp

/-- `xGate` swaps $|1\rangle$ to $|0\rangle$. -/
@[simp] lemma xGate_ket1 : xGate ket1 = ket0 := by
  unfold xGate
  rw [pauliXLinearIsometryEquiv_apply, ket1_def, pauliXOp_ket, ket0_def]
  congr 1
  ext i
  fin_cases i
  simp

/-- `xGate` is self-inverse. -/
@[simp] lemma xGate_symm : xGate.symm = xGate := by
  unfold xGate
  exact pauliXLinearIsometryEquiv_symm 0

end SingleQubitGates

end Papers.arxiv_2411_19072

end
