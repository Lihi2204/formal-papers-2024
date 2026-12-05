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
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2411_19072.SingleQubitGates
public import Papers.arxiv_2411_19072.BipartiteRegisters
public import Papers.arxiv_2411_19072.RegisterSwaps
public import Papers.arxiv_2411_19072.BornMeasurements
public import Papers.arxiv_2411_19072.FredkinDecomposition

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Existing Quantum Scalar-Product Circuits (SWAP, Vacuum, Hadamard, and OEA)

Formalization of Section 2 ("Existing Approaches") of `arXiv:2411.19072v1`
(`main.tex`, lines 113–213) under standard Lean axioms:
- **Sec. 2.1 SWAP test** (`fig:stest`, Eq. (2)): `swapTestCircuit`, `swapTestPreparedState`,
  `swapTest_prob_false`, `swapTest_prob_true`, `swapTest_eq_norm_sq`, `swapTest_cswap_cnot_count`,
  `swapTest_phase_insensitive`.
- **Sec. 2.2 Vacuum test** (`fig:Vacuum_Test`): `vacuumTestCircuit`, `vacuumTest_prob_ketZero`.
- **Sec. 2.3 Hadamard tests** (`fig:htest`, `fig:ScalarProd_H_Test`, Eqs. (3)–(5)):
  `hadamardTestCircuit`, `hadamardTestImagCircuit`, `hadamardTest_prob_diff`,
  `hadamardTest_imag_prob_diff`, `scalarProdHadamardCircuit`, `scalarProdHadamard_real_eq`,
  `scalarProdHadamard_imag_eq`.
- **Sec. 2.4 Overlap Estimation Algorithm** (`main.tex:212`): `oeaStatePrep`, `oeaCircuit`,
  `oeaImagCircuit`, `oea_real_eq`, `oea_imag_eq`.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace TensorProduct ComplexOrder

section SwapTest

/-- Full $n$-qubit SWAP test circuit (`fig:stest`, `main.tex:120-124`). -/
noncomputable def swapTestCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)) :=
  (onLeft hadamardGate).trans ((onRight (m := 1) (onLeft U_A)).trans
    ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate))))

/-- Definitional expansion of `swapTestCircuit`. -/
lemma swapTestCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    swapTestCircuit U_A U_B = (onLeft hadamardGate).trans ((onRight (m := 1) (onLeft U_A)).trans
      ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate)))) := by
  unfold swapTestCircuit; rfl

/-- Output state of the SWAP test on prepared register states `A` and `B` (`main.tex:129`). -/
noncomputable def swapTestPreparedState {n : ℕ} (A B : QubitSpace n) :
    QubitSpace (1 + (n + n)) :=
  (onLeft hadamardGate) (cswap12 n (onLeft hadamardGate (tensorQubit ket0 (tensorQubit A B))))

/-- Definitional expansion of `swapTestPreparedState`. -/
lemma swapTestPreparedState_def {n : ℕ} (A B : QubitSpace n) :
    swapTestPreparedState A B = (onLeft hadamardGate)
      (cswap12 n (onLeft hadamardGate (tensorQubit ket0 (tensorQubit A B)))) := by
  unfold swapTestPreparedState; rfl

/-- Action of `swapTestCircuit U_A U_B` on the all-zero state (`main.tex:120-129`). -/
theorem swapTestCircuit_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    swapTestCircuit U_A U_B (tensorQubit ket0 (tensorQubit (ketZero n) (ketZero n))) =
      swapTestPreparedState (U_A (ketZero n)) (U_B (ketZero n)) := by
  rw [swapTestCircuit_def, swapTestPreparedState_def]
  simp only [LinearIsometryEquiv.trans_apply, onLeft_tensorQubit, onRight_tensorQubit]

/-- `swapTestPreparedState A B` as Hadamard interference of `A ⊗ B` and `B ⊗ A`. -/
lemma swapTestPreparedState_eq_interference {n : ℕ} (A B : QubitSpace n) :
    swapTestPreparedState A B =
      onLeft hadamardGate (interferenceState (tensorQubit A B) (tensorQubit B A)) := by
  rw [swapTestPreparedState_def, onLeft_tensorQubit, hadamardGate_ket0, tensorQubit_smul_left,
    tensorQubit_add_left, map_smul, map_add, cswap12_tensorQubit_ket0, cswap12_tensorQubit_ket1,
    interferenceState_def]

/-- Expansion of `swapTestPreparedState A B` into $|0\rangle$ and $|1\rangle$ branches. -/
lemma swapTestPreparedState_expand {n : ℕ} (A B : QubitSpace n) :
    swapTestPreparedState A B =
      (2 : ℂ)⁻¹ • (tensorQubit ket0 (tensorQubit A B + tensorQubit B A) +
        tensorQubit ket1 (tensorQubit A B - tensorQubit B A)) := by
  rw [swapTestPreparedState_eq_interference, onLeft_hadamard_interferenceState]

/-- `swapTestPreparedState A B` is normalized when `A` and `B` are normalized. -/
lemma isNormalizedState_swapTestPreparedState {n : ℕ} {A B : QubitSpace n}
    (hA : IsNormalizedState A) (hB : IsNormalizedState B) :
    IsNormalizedState (swapTestPreparedState A B) := by
  rw [swapTestPreparedState_eq_interference]
  exact (isNormalizedState_interferenceState (isNormalizedState_tensorQubit hA hB)
    (isNormalizedState_tensorQubit hB hA)).map_linearIsometryEquiv _

/-- Output of `swapTestCircuit U_A U_B` on the all-zero state is normalized. -/
lemma isNormalizedState_swapTestCircuit_ketZero {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState
      (swapTestCircuit U_A U_B (tensorQubit ket0 (tensorQubit (ketZero n) (ketZero n)))) := by
  rw [swapTestCircuit_ketZero]
  exact isNormalizedState_swapTestPreparedState
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_A)
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_B)

private lemma re_inner_tensor_swap {n : ℕ} (A B : QubitSpace n) :
    (⟪tensorQubit A B, tensorQubit B A⟫_ℂ).re = ‖⟪B, A⟫_ℂ‖ ^ 2 := by
  rw [inner_tensorQubit, ← inner_conj_symm A B, mul_comm (starRingEnd ℂ ⟪B, A⟫_ℂ) ⟪B, A⟫_ℂ,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- SWAP-test probability of `false` ($|0\rangle$):
$p(0) = \frac{1}{2} + \frac{1}{2}|\langle B, A\rangle|^2$ (`main.tex:130`). -/
theorem swapTest_prob_false {n : ℕ} {A B : QubitSpace n}
    (hA : IsNormalizedState A) (hB : IsNormalizedState B) :
    ancillaZProb (n + n) (swapTestPreparedState A B)
        (isNormalizedState_swapTestPreparedState hA hB) false =
      1 / 2 + 1 / 2 * ‖⟪B, A⟫_ℂ‖ ^ 2 := by
  have h1 := interference_prob_false (isNormalizedState_tensorQubit hA hB)
    (isNormalizedState_tensorQubit hB hA)
  simp_rw [← swapTestPreparedState_eq_interference] at h1; rw [h1, re_inner_tensor_swap]

/-- SWAP-test probability of `true` ($|1\rangle$):
$p(1) = \frac{1}{2} - \frac{1}{2}|\langle B, A\rangle|^2$ (`main.tex:130`). -/
theorem swapTest_prob_true {n : ℕ} {A B : QubitSpace n}
    (hA : IsNormalizedState A) (hB : IsNormalizedState B) :
    ancillaZProb (n + n) (swapTestPreparedState A B)
        (isNormalizedState_swapTestPreparedState hA hB) true =
      1 / 2 - 1 / 2 * ‖⟪B, A⟫_ℂ‖ ^ 2 := by
  have h1 := interference_prob_true (isNormalizedState_tensorQubit hA hB)
    (isNormalizedState_tensorQubit hB hA)
  simp_rw [← swapTestPreparedState_eq_interference] at h1; rw [h1, re_inner_tensor_swap]

/-- SWAP-test Eq. (2) (`main.tex:134`): $p(0) - p(1) = |\langle B, A\rangle|^2$. -/
theorem swapTest_eq_norm_sq {n : ℕ} {A B : QubitSpace n}
    (hA : IsNormalizedState A) (hB : IsNormalizedState B) :
    ancillaZProb (n + n) (swapTestPreparedState A B)
        (isNormalizedState_swapTestPreparedState hA hB) false -
      ancillaZProb (n + n) (swapTestPreparedState A B)
        (isNormalizedState_swapTestPreparedState hA hB) true = ‖⟪B, A⟫_ℂ‖ ^ 2 := by
  rw [swapTest_prob_false hA hB, swapTest_prob_true hA hB]; ring

/-- Specialization of `swapTest_prob_false` to `swapTestCircuit U_A U_B`. -/
theorem swapTestCircuit_prob_false {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n)
        (swapTestCircuit U_A U_B (tensorQubit ket0 (tensorQubit (ketZero n) (ketZero n))))
        (isNormalizedState_swapTestCircuit_ketZero U_A U_B) false =
      1 / 2 + 1 / 2 * ‖⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ‖ ^ 2 := by
  simp_rw [swapTestCircuit_ketZero]
  exact swapTest_prob_false ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_A)
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_B)

/-- Specialization of `swapTest_prob_true` to `swapTestCircuit U_A U_B`. -/
theorem swapTestCircuit_prob_true {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n)
        (swapTestCircuit U_A U_B (tensorQubit ket0 (tensorQubit (ketZero n) (ketZero n))))
        (isNormalizedState_swapTestCircuit_ketZero U_A U_B) true =
      1 / 2 - 1 / 2 * ‖⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ‖ ^ 2 := by
  simp_rw [swapTestCircuit_ketZero]
  exact swapTest_prob_true ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_A)
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_B)

/-- Specialization of `swapTest_eq_norm_sq` (Eq. (2)) to `swapTestCircuit U_A U_B`. -/
theorem swapTestCircuit_eq_norm_sq {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n)
        (swapTestCircuit U_A U_B (tensorQubit ket0 (tensorQubit (ketZero n) (ketZero n))))
        (isNormalizedState_swapTestCircuit_ketZero U_A U_B) false -
      ancillaZProb (n + n)
        (swapTestCircuit U_A U_B (tensorQubit ket0 (tensorQubit (ketZero n) (ketZero n))))
        (isNormalizedState_swapTestCircuit_ketZero U_A U_B) true =
      ‖⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ‖ ^ 2 := by
  rw [swapTestCircuit_prob_false, swapTestCircuit_prob_true]; ring

/-- `cswap12 n` decomposes into Clifford+$T$ with $8n$ CNOTs (`main.tex:137`). -/
theorem swapTest_cswap_cnot_count (n : ℕ) :
    cliffordTCircuitUnitary (cswap12CliffordTCircuit n) = cswap12 n ∧
      cliffordTCountCX (cswap12CliffordTCircuit n) = 8 * n :=
  ⟨cswap12_eq_cliffordTCircuit n, cswap12CliffordTCircuit_countCX n⟩

/-- Multiplying a normalized state by a global phase $e^{i\theta}$ preserves normalization. -/
lemma isNormalizedState_phase_smul {n : ℕ} {A : QubitSpace n}
    (hA : IsNormalizedState A) (θ : ℝ) :
    IsNormalizedState (Complex.exp (Complex.I * θ) • A) := by
  rw [isNormalizedState_iff, norm_smul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I,
    one_mul, hA.norm_eq_one]

/-- SWAP-test probabilities are invariant under global phase on `A` (`main.tex:138`). -/
theorem swapTest_phase_insensitive {n : ℕ} {A B : QubitSpace n}
    (hA : IsNormalizedState A) (hB : IsNormalizedState B) (θ : ℝ) (b : Bool) :
    ancillaZProb (n + n) (swapTestPreparedState (Complex.exp (Complex.I * θ) • A) B)
        (isNormalizedState_swapTestPreparedState (isNormalizedState_phase_smul hA θ) hB) b =
      ancillaZProb (n + n) (swapTestPreparedState A B)
        (isNormalizedState_swapTestPreparedState hA hB) b := by
  have hnorm : ‖⟪B, Complex.exp (Complex.I * θ) • A⟫_ℂ‖ ^ 2 = ‖⟪B, A⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I,
      one_mul]
  cases b
  · rw [swapTest_prob_false (isNormalizedState_phase_smul hA θ) hB,
      swapTest_prob_false hA hB, hnorm]
  · rw [swapTest_prob_true (isNormalizedState_phase_smul hA θ) hB,
      swapTest_prob_true hA hB, hnorm]

end SwapTest

section VacuumTest

/-- Vacuum test circuit (`fig:Vacuum_Test`, `main.tex:142-151`): applies $U_B^\dagger U_A$. -/
noncomputable def vacuumTestCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  U_A.trans U_B.symm

/-- Definitional expansion of `vacuumTestCircuit`. -/
lemma vacuumTestCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    vacuumTestCircuit U_A U_B = U_A.trans U_B.symm := by unfold vacuumTestCircuit; rfl

/-- Output state `vacuumTestCircuit U_A U_B (ketZero n)` is normalized. -/
lemma isNormalizedState_vacuumTestCircuit_ketZero {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState (vacuumTestCircuit U_A U_B (ketZero n)) :=
  (isNormalizedState_ketZero n).map_linearIsometryEquiv (vacuumTestCircuit U_A U_B)

/-- Adjoint identity $\langle 0^{\otimes n}, U_B^\dagger U_A 0^{\otimes n}\rangle =
\langle U_B 0^{\otimes n}, U_A 0^{\otimes n}\rangle$. -/
lemma vacuumTest_inner_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ⟪ketZero n, vacuumTestCircuit U_A U_B (ketZero n)⟫_ℂ =
      ⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ := by
  rw [vacuumTestCircuit_def, LinearIsometryEquiv.trans_apply]
  have h := U_B.inner_map_map (ketZero n) (U_B.symm (U_A (ketZero n)))
  rw [U_B.apply_symm_apply] at h; exact h.symm

/-- Intermediate all-zero probability formula
$p(0^{\otimes n}) = |\langle 0^{\otimes n}, U_B^\dagger U_A 0^{\otimes n}\rangle|^2$. -/
lemma vacuumTest_prob_ketZero_eq_inner {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    compBasisProb n (vacuumTestCircuit U_A U_B (ketZero n))
        (isNormalizedState_vacuumTestCircuit_ketZero U_A U_B) (fun _ ↦ false) =
      ‖⟪ketZero n, vacuumTestCircuit U_A U_B (ketZero n)⟫_ℂ‖ ^ 2 := by
  rw [compBasisProb_eq_norm_inner_ket, ← ketZero_def]

/-- Vacuum test (`main.tex:142`): measuring all-zero after $U_B^\dagger U_A |0\rangle^{\otimes n}$
yields $|\langle U_B 0^{\otimes n}, U_A 0^{\otimes n}\rangle|^2$. -/
theorem vacuumTest_prob_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    compBasisProb n (vacuumTestCircuit U_A U_B (ketZero n))
        (isNormalizedState_vacuumTestCircuit_ketZero U_A U_B) (fun _ ↦ false) =
      ‖⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ‖ ^ 2 := by
  rw [vacuumTest_prob_ketZero_eq_inner, vacuumTest_inner_ketZero]

end VacuumTest

section HadamardTests

/-- General Hadamard test circuit (`fig:htest`, `main.tex:157-168`) for `U : H ≃ₗᵢ[ℂ] H`. -/
noncomputable def hadamardTestCircuit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) :
    (QubitSpace 1 ⊗[ℂ] H) ≃ₗᵢ[ℂ] (QubitSpace 1 ⊗[ℂ] H) :=
  (hadamardOnTensor H).trans ((ctrlTensor U).trans (hadamardOnTensor H))

/-- Definitional expansion of `hadamardTestCircuit`. -/
lemma hadamardTestCircuit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : hadamardTestCircuit U =
      (hadamardOnTensor H).trans ((ctrlTensor U).trans (hadamardOnTensor H)) := by
  unfold hadamardTestCircuit; rfl

/-- Imaginary-part Hadamard test (`main.tex:184`), replacing the first $H$ by $H S^\dagger$. -/
noncomputable def hadamardTestImagCircuit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) :
    (QubitSpace 1 ⊗[ℂ] H) ≃ₗᵢ[ℂ] (QubitSpace 1 ⊗[ℂ] H) :=
  (hadamardOnTensor H).trans ((sDagOnTensor H).trans ((ctrlTensor U).trans (hadamardOnTensor H)))

/-- Definitional expansion of `hadamardTestImagCircuit`. -/
lemma hadamardTestImagCircuit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : hadamardTestImagCircuit U = (hadamardOnTensor H).trans
      ((sDagOnTensor H).trans ((ctrlTensor U).trans (hadamardOnTensor H))) := by
  unfold hadamardTestImagCircuit; rfl

/-- Output of `hadamardTestCircuit U` on $|0\rangle \otimes \psi$. -/
lemma hadamardTestCircuit_ket0_tmul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (ψ : H) : hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ) =
      hadamardOnTensor H (interferenceTensorState ψ (U ψ)) := by
  rw [hadamardTestCircuit_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hadamardOnTensor_tmul, hadamardGate_ket0, ← TensorProduct.smul_tmul', TensorProduct.add_tmul,
    map_smul, map_add, ctrlTensor_ket0, ctrlTensor_ket1, interferenceTensorState_def]

/-- Output of `hadamardTestImagCircuit U` on $|0\rangle \otimes \psi$. -/
lemma hadamardTestImagCircuit_ket0_tmul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    hadamardTestImagCircuit U (ket0 ⊗ₜ[ℂ] ψ) =
      hadamardOnTensor H (interferenceTensorState ψ ((-Complex.I) • U ψ)) := by
  rw [hadamardTestImagCircuit_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hadamardOnTensor_tmul,
    sDagOnTensor_tmul, ← LinearIsometryEquiv.trans_apply hadamardGate sDagGate ket0,
    hadamard_trans_sDag_ket0, sub_eq_add_neg, ← neg_smul, ← TensorProduct.smul_tmul',
    TensorProduct.add_tmul, TensorProduct.smul_tmul]
  simp only [map_smul, map_add, ctrlTensor_ket0, ctrlTensor_ket1, interferenceTensorState_def]

private lemma ancillaZProbTensor_hadamardInterference_false {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (α β : H) :
    ancillaZProbTensor H (hadamardOnTensor H (interferenceTensorState α β)) false =
      1 / 4 * ‖α + β‖ ^ 2 := by
  rw [ancillaZProbTensor_def, hadamardOnTensor_interferenceTensorState, map_smul,
    ancillaZProjTensor_false, norm_smul, TensorProduct.norm_tmul, norm_ket0, one_mul, mul_pow]
  norm_num

private lemma ancillaZProbTensor_hadamardInterference_true {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (α β : H) :
    ancillaZProbTensor H (hadamardOnTensor H (interferenceTensorState α β)) true =
      1 / 4 * ‖α - β‖ ^ 2 := by
  rw [ancillaZProbTensor_def, hadamardOnTensor_interferenceTensorState, map_smul,
    ancillaZProjTensor_true, norm_smul, TensorProduct.norm_tmul, norm_ket1, one_mul, mul_pow]
  norm_num

/-- Complex identity $\langle \psi, (I + U^\dagger)(I + U)\psi\rangle = \|(I + U)\psi\|^2$. -/
lemma inner_id_add_adjoint_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ⟪ψ, (((LinearMap.id : H →ₗ[ℂ] H) + U.symm.toLinearMap) ∘ₗ
        ((LinearMap.id : H →ₗ[ℂ] H) + U.toLinearMap)) ψ⟫_ℂ =
      (‖((LinearMap.id : H →ₗ[ℂ] H) + U.toLinearMap) ψ‖ : ℂ) ^ 2 := by
  change ⟪ψ, (ψ + U ψ) + U.symm (ψ + U ψ)⟫_ℂ = (‖ψ + U ψ‖ : ℂ) ^ 2
  have h := (U.inner_map_map ψ (U.symm (ψ + U ψ))).symm; rw [U.apply_symm_apply] at h
  rw [inner_add_right, h, ← inner_add_left, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Complex identity $\langle \psi, (I - U^\dagger)(I - U)\psi\rangle = \|(I - U)\psi\|^2$. -/
lemma inner_id_sub_adjoint_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ⟪ψ, (((LinearMap.id : H →ₗ[ℂ] H) - U.symm.toLinearMap) ∘ₗ
        ((LinearMap.id : H →ₗ[ℂ] H) - U.toLinearMap)) ψ⟫_ℂ =
      (‖((LinearMap.id : H →ₗ[ℂ] H) - U.toLinearMap) ψ‖ : ℂ) ^ 2 := by
  change ⟪ψ, (ψ - U ψ) - U.symm (ψ - U ψ)⟫_ℂ = (‖ψ - U ψ‖ : ℂ) ^ 2
  have h := (U.inner_map_map ψ (U.symm (ψ - U ψ))).symm; rw [U.apply_symm_apply] at h
  rw [inner_sub_right, h, ← inner_sub_left, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Hadamard test Eq. (3) (`main.tex:174`) for outcome `false`. -/
theorem hadamardTest_prob_false_operator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) false =
        1 / 4 * (⟪ψ, (((LinearMap.id : H →ₗ[ℂ] H) + U.symm.toLinearMap) ∘ₗ
          ((LinearMap.id : H →ₗ[ℂ] H) + U.toLinearMap)) ψ⟫_ℂ).re ∧
      ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) false =
        1 / 4 * ‖((LinearMap.id : H →ₗ[ℂ] H) + U.toLinearMap) ψ‖ ^ 2 := by
  have hnorm : ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) false =
      1 / 4 * ‖((LinearMap.id : H →ₗ[ℂ] H) + U.toLinearMap) ψ‖ ^ 2 := by
    rw [hadamardTestCircuit_ket0_tmul, ancillaZProbTensor_hadamardInterference_false]; rfl
  refine ⟨?_, hnorm⟩; rw [hnorm, inner_id_add_adjoint_comp]; norm_cast

/-- Hadamard test Eq. (3) (`main.tex:175`) for outcome `true`. -/
theorem hadamardTest_prob_true_operator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) true =
        1 / 4 * (⟪ψ, (((LinearMap.id : H →ₗ[ℂ] H) - U.symm.toLinearMap) ∘ₗ
          ((LinearMap.id : H →ₗ[ℂ] H) - U.toLinearMap)) ψ⟫_ℂ).re ∧
      ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) true =
        1 / 4 * ‖((LinearMap.id : H →ₗ[ℂ] H) - U.toLinearMap) ψ‖ ^ 2 := by
  have hnorm : ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) true =
      1 / 4 * ‖((LinearMap.id : H →ₗ[ℂ] H) - U.toLinearMap) ψ‖ ^ 2 := by
    rw [hadamardTestCircuit_ket0_tmul, ancillaZProbTensor_hadamardInterference_true]; rfl
  refine ⟨?_, hnorm⟩; rw [hnorm, inner_id_sub_adjoint_comp]; norm_cast

/-- Complex identity $\frac{1}{2}\langle \psi, (U^\dagger + U)\psi\rangle =
\mathrm{Re}\langle \psi, U\psi\rangle$ (`main.tex:180`). -/
lemma half_inner_adjoint_add_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    (1 / 2 : ℂ) * ⟪ψ, (U.symm.toLinearMap + U.toLinearMap) ψ⟫_ℂ = ((⟪ψ, U ψ⟫_ℂ).re : ℂ) := by
  change (1 / 2 : ℂ) * ⟪ψ, U.symm ψ + U ψ⟫_ℂ = ((⟪ψ, U ψ⟫_ℂ).re : ℂ)
  have h := (U.inner_map_map ψ (U.symm ψ)).symm; rw [U.apply_symm_apply] at h
  rw [inner_add_right, h, ← inner_conj_symm (U ψ) ψ, add_comm, Complex.add_conj]
  push_cast; ring

/-- Hadamard test Eq. (4) (`main.tex:180`): $p(0) - p(1) = \mathrm{Re}\langle \psi, U\psi\rangle$
via $\frac{1}{2}\langle \psi, (U^\dagger + U)\psi\rangle$. -/
theorem hadamardTest_prob_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) false -
        ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) true =
      1 / 2 * (⟪ψ, (U.symm.toLinearMap + U.toLinearMap) ψ⟫_ℂ).re ∧
      ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) false -
        ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) true = (⟪ψ, U ψ⟫_ℂ).re := by
  have hdiff : ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) false -
      ancillaZProbTensor H (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) true = (⟪ψ, U ψ⟫_ℂ).re := by
    rw [hadamardTestCircuit_ket0_tmul, ancillaZProbTensor_hadamardInterference_false,
      ancillaZProbTensor_hadamardInterference_true, norm_add_sq (𝕜 := ℂ) ψ (U ψ),
      norm_sub_sq (𝕜 := ℂ) ψ (U ψ), RCLike.re_to_complex]; ring
  refine ⟨?_, hdiff⟩; have hre := congr_arg Complex.re (half_inner_adjoint_add_self U ψ)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero] at hre
  rw [hdiff, ← hre]

/-- Imaginary-part Hadamard test (`main.tex:184`):
$p_{\Im}(0) - p_{\Im}(1) = \mathrm{Im}\langle \psi, U\psi\rangle$. -/
theorem hadamardTest_imag_prob_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ancillaZProbTensor H (hadamardTestImagCircuit U (ket0 ⊗ₜ[ℂ] ψ)) false -
        ancillaZProbTensor H (hadamardTestImagCircuit U (ket0 ⊗ₜ[ℂ] ψ)) true =
      (⟪ψ, U ψ⟫_ℂ).im := by
  rw [hadamardTestImagCircuit_ket0_tmul, ancillaZProbTensor_hadamardInterference_false,
    ancillaZProbTensor_hadamardInterference_true, norm_add_sq (𝕜 := ℂ) ψ ((-Complex.I) • U ψ),
    norm_sub_sq (𝕜 := ℂ) ψ ((-Complex.I) • U ψ), inner_smul_right, RCLike.re_to_complex]
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re]; ring

private lemma isNormalizedState_ket0_tmul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ : H} (hψ : IsNormalizedState ψ) :
    IsNormalizedState (ket0 ⊗ₜ[ℂ] ψ) := by
  rw [isNormalizedState_iff, TensorProduct.norm_tmul, norm_ket0, one_mul]; exact hψ.norm_eq_one

/-- Normalization of `hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)`. -/
lemma isNormalizedState_hadamardTest_ket0_tmul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) {ψ : H} (hψ : IsNormalizedState ψ) :
    IsNormalizedState (hadamardTestCircuit U (ket0 ⊗ₜ[ℂ] ψ)) :=
  (isNormalizedState_ket0_tmul hψ).map_linearIsometryEquiv (hadamardTestCircuit U)

/-- Normalization of `hadamardTestImagCircuit U (ket0 ⊗ₜ[ℂ] ψ)`. -/
lemma isNormalizedState_hadamardTestImag_ket0_tmul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) {ψ : H} (hψ : IsNormalizedState ψ) :
    IsNormalizedState (hadamardTestImagCircuit U (ket0 ⊗ₜ[ℂ] ψ)) :=
  (isNormalizedState_ket0_tmul hψ).map_linearIsometryEquiv (hadamardTestImagCircuit U)

/-- Born-PMF bridge for Eq. (3) (`hadamardTest_prob_false_operator`, `_true_operator`). -/
theorem hadamardTest_bornPMF_prob_operator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : H ≃ₗᵢ[ℂ] H) {ψ : H}
    (hψ : IsNormalizedState ψ) :
    ((isDensityOperator_rankOne
          (isNormalizedState_hadamardTest_ket0_tmul U hψ).norm_eq_one).bornPMF
        (ancillaZMeasTensor_isProjective H) false).toReal =
        1 / 4 * (⟪ψ, (((LinearMap.id : H →ₗ[ℂ] H) + U.symm.toLinearMap) ∘ₗ
          ((LinearMap.id : H →ₗ[ℂ] H) + U.toLinearMap)) ψ⟫_ℂ).re ∧
      ((isDensityOperator_rankOne
            (isNormalizedState_hadamardTest_ket0_tmul U hψ).norm_eq_one).bornPMF
          (ancillaZMeasTensor_isProjective H) true).toReal =
        1 / 4 * (⟪ψ, (((LinearMap.id : H →ₗ[ℂ] H) - U.symm.toLinearMap) ∘ₗ
          ((LinearMap.id : H →ₗ[ℂ] H) - U.toLinearMap)) ψ⟫_ℂ).re := by
  simp_rw [← ancillaZProbTensor_eq_bornPMF H (isNormalizedState_hadamardTest_ket0_tmul U hψ)]
  exact ⟨(hadamardTest_prob_false_operator U ψ).1, (hadamardTest_prob_true_operator U ψ).1⟩

/-- Born-PMF bridge for `hadamardTest_prob_diff` and `hadamardTest_imag_prob_diff`. -/
theorem hadamardTest_bornPMF_prob_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : H ≃ₗᵢ[ℂ] H) {ψ : H}
    (hψ : IsNormalizedState ψ) :
    ((isDensityOperator_rankOne
          (isNormalizedState_hadamardTest_ket0_tmul U hψ).norm_eq_one).bornPMF
        (ancillaZMeasTensor_isProjective H) false).toReal -
        ((isDensityOperator_rankOne
            (isNormalizedState_hadamardTest_ket0_tmul U hψ).norm_eq_one).bornPMF
          (ancillaZMeasTensor_isProjective H) true).toReal = (⟪ψ, U ψ⟫_ℂ).re ∧
      ((isDensityOperator_rankOne
            (isNormalizedState_hadamardTestImag_ket0_tmul U hψ).norm_eq_one).bornPMF
          (ancillaZMeasTensor_isProjective H) false).toReal -
        ((isDensityOperator_rankOne
            (isNormalizedState_hadamardTestImag_ket0_tmul U hψ).norm_eq_one).bornPMF
          (ancillaZMeasTensor_isProjective H) true).toReal = (⟪ψ, U ψ⟫_ℂ).im := by
  simp_rw [← ancillaZProbTensor_eq_bornPMF H (isNormalizedState_hadamardTest_ket0_tmul U hψ),
    ← ancillaZProbTensor_eq_bornPMF H (isNormalizedState_hadamardTestImag_ket0_tmul U hψ)]
  exact ⟨(hadamardTest_prob_diff U ψ).2, hadamardTest_imag_prob_diff U ψ⟩

/-- Scalar-product Hadamard test (`fig:ScalarProd_H_Test`, `main.tex:188-200`). -/
noncomputable def scalarProdHadamardCircuit {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + n) ≃ₗᵢ[ℂ] QubitSpace (1 + n) :=
  (onLeft hadamardGate).trans ((ctrl1 (U_A.trans U_B.symm)).trans (onLeft hadamardGate))

/-- Definitional expansion of `scalarProdHadamardCircuit`. -/
lemma scalarProdHadamardCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    scalarProdHadamardCircuit U_A U_B = (onLeft hadamardGate).trans
      ((ctrl1 (U_A.trans U_B.symm)).trans (onLeft hadamardGate)) := by
  unfold scalarProdHadamardCircuit; rfl

/-- Imaginary-part scalar-product Hadamard test (`main.tex:202`). -/
noncomputable def scalarProdHadamardImagCircuit {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + n) ≃ₗᵢ[ℂ] QubitSpace (1 + n) :=
  (onLeft hadamardGate).trans
    ((onLeft sDagGate).trans ((ctrl1 (U_A.trans U_B.symm)).trans (onLeft hadamardGate)))

/-- Definitional expansion of `scalarProdHadamardImagCircuit`. -/
lemma scalarProdHadamardImagCircuit_def {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) : scalarProdHadamardImagCircuit U_A U_B =
      (onLeft hadamardGate).trans ((onLeft sDagGate).trans
        ((ctrl1 (U_A.trans U_B.symm)).trans (onLeft hadamardGate))) := by
  unfold scalarProdHadamardImagCircuit; rfl

/-- Output of `scalarProdHadamardCircuit U_A U_B` on $|0\rangle \otimes |0\rangle^{\otimes n}$. -/
lemma scalarProdHadamardCircuit_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    scalarProdHadamardCircuit U_A U_B (tensorQubit ket0 (ketZero n)) =
      onLeft hadamardGate (interferenceState (ketZero n) ((U_A.trans U_B.symm) (ketZero n))) := by
  rw [scalarProdHadamardCircuit_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, onLeft_tensorQubit, hadamardGate_ket0, tensorQubit_smul_left,
    tensorQubit_add_left, map_smul, map_add, ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1,
    interferenceState_def]

/-- Output of `scalarProdHadamardImagCircuit U_A U_B` on `ket0 ⊗ ketZero n`. -/
lemma scalarProdHadamardImagCircuit_ketZero {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    scalarProdHadamardImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)) = onLeft hadamardGate
      (interferenceState (ketZero n) ((-Complex.I) • ((U_A.trans U_B.symm) (ketZero n)))) := by
  rw [scalarProdHadamardImagCircuit_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, onLeft_tensorQubit,
    onLeft_tensorQubit, ← LinearIsometryEquiv.trans_apply hadamardGate sDagGate ket0,
    hadamard_trans_sDag_ket0, sub_eq_add_neg, ← neg_smul, tensorQubit_smul_left,
    tensorQubit_add_left, tensorQubit_smul_left, ← tensorQubit_smul_right]
  simp only [map_smul, map_add, ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1,
    interferenceState_def]

/-- Normalization of `scalarProdHadamardCircuit U_A U_B (tensorQubit ket0 (ketZero n))`. -/
lemma isNormalizedState_scalarProdHadamard_ketZero {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState (scalarProdHadamardCircuit U_A U_B (tensorQubit ket0 (ketZero n))) :=
  (isNormalizedState_tensorQubit isNormalizedState_ket0
    (isNormalizedState_ketZero n)).map_linearIsometryEquiv _

/-- Normalization of `scalarProdHadamardImagCircuit U_A U_B (tensorQubit ket0 (ketZero n))`. -/
lemma isNormalizedState_scalarProdHadamardImag_ketZero {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState (scalarProdHadamardImagCircuit U_A U_B (tensorQubit ket0 (ketZero n))) :=
  (isNormalizedState_tensorQubit isNormalizedState_ket0
    (isNormalizedState_ketZero n)).map_linearIsometryEquiv _

/-- Scalar-product Hadamard test Eq. (5) (`main.tex:200`):
$p_{\Re}(0) - p_{\Re}(1) = \mathrm{Re}\langle U_B 0^{\otimes n}, U_A 0^{\otimes n}\rangle$. -/
theorem scalarProdHadamard_real_eq {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb n (scalarProdHadamardCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
        (isNormalizedState_scalarProdHadamard_ketZero U_A U_B) false -
      ancillaZProb n (scalarProdHadamardCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
        (isNormalizedState_scalarProdHadamard_ketZero U_A U_B) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ).re := by
  have h1 := interference_prob_diff (isNormalizedState_ketZero n)
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv (U_A.trans U_B.symm))
  simp_rw [← scalarProdHadamardCircuit_ketZero] at h1
  rw [h1, ← vacuumTestCircuit_def, vacuumTest_inner_ketZero]

/-- Imaginary-part scalar-product Hadamard test (`main.tex:202`):
$p_{\Im}(0) - p_{\Im}(1) = \mathrm{Im}\langle U_B 0^{\otimes n}, U_A 0^{\otimes n}\rangle$. -/
theorem scalarProdHadamard_imag_eq {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb n (scalarProdHadamardImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
        (isNormalizedState_scalarProdHadamardImag_ketZero U_A U_B) false -
      ancillaZProb n (scalarProdHadamardImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
        (isNormalizedState_scalarProdHadamardImag_ketZero U_A U_B) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ).im := by
  have h1 := interference_prob_imag_diff (isNormalizedState_ketZero n)
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv (U_A.trans U_B.symm))
  simp_rw [← scalarProdHadamardImagCircuit_ketZero] at h1
  rw [h1, ← vacuumTestCircuit_def, vacuumTest_inner_ketZero]

end HadamardTests

section OverlapEstimationAlgorithm

/-- State preparation subcircuit of OEA (`main.tex:212`): $H$, $C_0(U_A)$, and $C_1(U_B)$. -/
noncomputable def oeaStatePrep {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + n) ≃ₗᵢ[ℂ] QubitSpace (1 + n) :=
  (onLeft hadamardGate).trans ((ctrl0 U_A).trans (ctrl1 U_B))

/-- Definitional expansion of `oeaStatePrep`. -/
lemma oeaStatePrep_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oeaStatePrep U_A U_B = (onLeft hadamardGate).trans ((ctrl0 U_A).trans (ctrl1 U_B)) := by
  unfold oeaStatePrep; rfl

/-- Full OEA circuit (`main.tex:212`) for the real part of the overlap. -/
noncomputable def oeaCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + n) ≃ₗᵢ[ℂ] QubitSpace (1 + n) :=
  (oeaStatePrep U_A U_B).trans (onLeft hadamardGate)

/-- Definitional expansion of `oeaCircuit`. -/
lemma oeaCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oeaCircuit U_A U_B = (oeaStatePrep U_A U_B).trans (onLeft hadamardGate) := by
  unfold oeaCircuit; rfl

/-- Imaginary-part OEA circuit (`main.tex:212`) with $S^\dagger$ after initial $H$. -/
noncomputable def oeaImagCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + n) ≃ₗᵢ[ℂ] QubitSpace (1 + n) :=
  (onLeft hadamardGate).trans
    ((onLeft sDagGate).trans ((ctrl0 U_A).trans ((ctrl1 U_B).trans (onLeft hadamardGate))))

/-- Definitional expansion of `oeaImagCircuit`. -/
lemma oeaImagCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oeaImagCircuit U_A U_B = (onLeft hadamardGate).trans ((onLeft sDagGate).trans
      ((ctrl0 U_A).trans ((ctrl1 U_B).trans (onLeft hadamardGate)))) := by
  unfold oeaImagCircuit; rfl

/-- `oeaStatePrep U_A U_B` on $|0\rangle \otimes |0\rangle^{\otimes n}$ prepares
$\frac{1}{\sqrt{2}}(|0\rangle|A\rangle + |1\rangle|B\rangle)$ (`main.tex:212`). -/
theorem oeaStatePrep_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oeaStatePrep U_A U_B (tensorQubit ket0 (ketZero n)) =
      interferenceState (U_A (ketZero n)) (U_B (ketZero n)) := by
  rw [oeaStatePrep_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    onLeft_tensorQubit, hadamardGate_ket0, tensorQubit_smul_left, tensorQubit_add_left, map_smul,
    map_add, ctrl0_tensorQubit_ket0, ctrl0_tensorQubit_ket1, map_smul, map_add,
    ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1, interferenceState_def]

/-- Normalization of `oeaCircuit U_A U_B (tensorQubit ket0 (ketZero n))`. -/
lemma isNormalizedState_oea_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState (oeaCircuit U_A U_B (tensorQubit ket0 (ketZero n))) :=
  (isNormalizedState_tensorQubit isNormalizedState_ket0
    (isNormalizedState_ketZero n)).map_linearIsometryEquiv _

/-- Normalization of `oeaImagCircuit U_A U_B (tensorQubit ket0 (ketZero n))`. -/
lemma isNormalizedState_oeaImag_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState (oeaImagCircuit U_A U_B (tensorQubit ket0 (ketZero n))) :=
  (isNormalizedState_tensorQubit isNormalizedState_ket0
    (isNormalizedState_ketZero n)).map_linearIsometryEquiv _

/-- OEA real-part identity (`main.tex:212`):
$p_{\Re}(0) - p_{\Re}(1) = \mathrm{Re}\langle U_B 0^{\otimes n}, U_A 0^{\otimes n}\rangle$. -/
theorem oea_real_eq {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb n (oeaCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
        (isNormalizedState_oea_ketZero U_A U_B) false -
      ancillaZProb n (oeaCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
        (isNormalizedState_oea_ketZero U_A U_B) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ).re := by
  have h1 := interference_prob_diff ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_A)
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_B)
  simp_rw [← oeaStatePrep_ketZero,
    ← LinearIsometryEquiv.trans_apply (oeaStatePrep U_A U_B) (onLeft hadamardGate),
    ← oeaCircuit_def] at h1
  rw [h1, ← inner_conj_symm (U_A (ketZero n)) (U_B (ketZero n)), Complex.conj_re]

private lemma oeaImagCircuit_ketZero {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oeaImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)) =
      onLeft hadamardGate
        (interferenceState (U_A (ketZero n)) ((-Complex.I) • U_B (ketZero n))) := by
  rw [oeaImagCircuit_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, onLeft_tensorQubit,
    onLeft_tensorQubit, ← LinearIsometryEquiv.trans_apply hadamardGate sDagGate ket0,
    hadamard_trans_sDag_ket0, sub_eq_add_neg, ← neg_smul, tensorQubit_smul_left,
    tensorQubit_add_left, tensorQubit_smul_left, ← tensorQubit_smul_right]
  simp only [map_smul, map_add, ctrl0_tensorQubit_ket0, ctrl0_tensorQubit_ket1,
    ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1, interferenceState_def]

/-- OEA imaginary-part identity (`main.tex:212`):
$-(p_{\Im}(0) - p_{\Im}(1)) = \mathrm{Im}\langle U_B 0^{\otimes n}, U_A 0^{\otimes n}\rangle$. -/
theorem oea_imag_eq {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    -(ancillaZProb n (oeaImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
          (isNormalizedState_oeaImag_ketZero U_A U_B) false -
        ancillaZProb n (oeaImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
          (isNormalizedState_oeaImag_ketZero U_A U_B) true) =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ).im := by
  have h1 := interference_prob_imag_diff
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_A)
    ((isNormalizedState_ketZero n).map_linearIsometryEquiv U_B)
  simp_rw [← oeaImagCircuit_ketZero] at h1
  rw [h1, ← inner_conj_symm (U_A (ketZero n)) (U_B (ketZero n)), Complex.conj_im, neg_neg]

end OverlapEstimationAlgorithm

end Papers.arxiv_2411_19072

end
