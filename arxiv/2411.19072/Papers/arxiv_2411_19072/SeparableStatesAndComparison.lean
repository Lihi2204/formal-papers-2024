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
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2411_19072.SingleQubitGates
public import Papers.arxiv_2411_19072.BipartiteRegisters
public import Papers.arxiv_2411_19072.RegisterSwaps
public import Papers.arxiv_2411_19072.BornMeasurements
public import Papers.arxiv_2411_19072.SingleQubitLift
public import Papers.arxiv_2411_19072.FredkinDecomposition
public import Papers.arxiv_2411_19072.ExistingTests
public import Papers.arxiv_2411_19072.ControlReducedTests

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Separable Product State Preparation, Resource Comparison, and Joint `n = 2` Witness

This module formalizes Section 3.4 (`fig:uA_sep`, Eq. (16)) and Section 4 (qubit and CNOT-count
comparison across the Hadamard, one-control, and zero-control tests) of `arXiv:2411.19072v1`
(`main.tex`), together with an explicit non-degenerate $n = 2$
joint intended-domain non-vacuity witness:
1. **Separable product state preparation (`main.tex:362-377`, `fig:uA_sep`, Eq. (16))**:
   `tensorPowState`, `tensorPowUnitary`, inner-product factorization `inner_tensorPowState`,
   Eq. (16) `tensorPowUnitary_ketZero`, index-commuting bridge `finMulCommEquiv`,
   `tensorPowUnitaryMulComm`, and `oneControl_separable_recovery`.
2. **Qubit-count and gate-count scaling comparison (`main.tex:413`)**: `finrank_qubitSpace`,
   `hadamardTest_qubit_count`, `oneControl_qubit_count`, `zeroControl_qubit_count`, corresponding
   Hilbert-space dimensions, and `controlReduced_comparison_summary`.
3. **Joint $n = 2$ non-vacuity witness (`main.tex:106-377`)**: separable $p = 2, k = 1$ unitary
   `witnessUA` preparing a product state with $a_0 = i/2$, entangled Bell-type unitary
   `witnessUB` preparing $\frac{1}{\sqrt{2}}(|00\rangle - i|11\rangle)$
   (`witnessUB_not_separable`) with $b_0 = 1/\sqrt{2}$ and
   $\langle B, A \rangle = \frac{1 + i}{2\sqrt{2}}$, and `joint_n2_scalar_product_recovery`
   verifying simultaneous overlap recovery across all methods.

## Source correspondence

- `main.tex` (`arXiv:2411.19072v1`):
  - Sec. 3.4 separable state preparation (`362-377`, `fig:uA_sep`, Eq. (16)):
    `tensorPowState`, `tensorPowUnitary`, `tensorPowUnitary_ketZero`,
    `oneControl_separable_recovery`
  - Sec. 4 resource comparison (`413`): `hadamardTest_qubit_count`, `oneControl_qubit_count`,
    `zeroControl_qubit_count`, `controlReduced_comparison_summary`
  - Standing problem setup (`106-377`): `witnessUA`, `witnessUB`,
    `joint_n2_scalar_product_recovery`
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace ComplexOrder

section SeparableProductStates

/-- Repeated $p$-fold tensor product state $\bigotimes^p |a\rangle \in \mathrm{QubitSpace}(k p)$
from a $k$-qubit state `a : QubitSpace k` (`main.tex:376`). -/
noncomputable def tensorPowState (k p : ℕ) (a : QubitSpace k) : QubitSpace (k * p) :=
  Nat.rec (motive := fun m ↦ QubitSpace (k * m)) (ketZero 0)
    (fun _ prev ↦ tensorQubit prev a) p

/-- Definitional expansion of `tensorPowState`. -/
lemma tensorPowState_def (k p : ℕ) (a : QubitSpace k) :
    tensorPowState k p a = Nat.rec (motive := fun m ↦ QubitSpace (k * m)) (ketZero 0)
      (fun _ prev ↦ tensorQubit prev a) p := by
  unfold tensorPowState; rfl

/-- Base case $p = 0$ of `tensorPowState`. -/
@[simp] lemma tensorPowState_zero (k : ℕ) (a : QubitSpace k) :
    tensorPowState k 0 a = ketZero 0 := by
  unfold tensorPowState; rfl

/-- Inductive step $p + 1$ of `tensorPowState`. -/
@[simp] lemma tensorPowState_succ (k p : ℕ) (a : QubitSpace k) :
    tensorPowState k (p + 1) a = tensorQubit (tensorPowState k p a) a := by
  unfold tensorPowState; rfl

/-- The $p$-fold tensor power of $|0\rangle^{\otimes k}$ equals $|0\rangle^{\otimes kp}$. -/
lemma tensorPowState_ketZero (k p : ℕ) :
    tensorPowState k p (ketZero k) = ketZero (k * p) := by
  induction p with
  | zero => rw [tensorPowState_zero]; rfl
  | succ p ih => rw [tensorPowState_succ, ih, tensorQubit_ketZero]; rfl

/-- Repeated tensor power of a normalized state is normalized. -/
lemma isNormalizedState_tensorPowState {k : ℕ} (p : ℕ) {a : QubitSpace k}
    (ha : IsNormalizedState a) :
    IsNormalizedState (tensorPowState k p a) := by
  induction p with
  | zero => rw [tensorPowState_zero]; exact isNormalizedState_ketZero 0
  | succ p ih => rw [tensorPowState_succ]; exact isNormalizedState_tensorQubit ih ha

/-- Inner product of $p$-fold tensor product states:
$\langle \bigotimes^p b, \bigotimes^p a \rangle = \langle b, a \rangle^p$. -/
@[simp] lemma inner_tensorPowState (k p : ℕ) (b a : QubitSpace k) :
    ⟪tensorPowState k p b, tensorPowState k p a⟫_ℂ = ⟪b, a⟫_ℂ ^ p := by
  induction p with
  | zero =>
    simp only [tensorPowState_zero, pow_zero]
    rw [ketZero_def, inner_ket_ket, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  | succ p ih =>
    rw [tensorPowState_succ, tensorPowState_succ, inner_tensorQubit, ih, pow_succ]

/-- All-zero amplitude of a $p$-fold tensor product state:
$\langle 0^{\otimes kp}, \bigotimes^p a \rangle = \langle 0^{\otimes k}, a \rangle^p$. -/
@[simp] lemma inner_ketZero_tensorPowState (k p : ℕ) (a : QubitSpace k) :
    ⟪ketZero (k * p), tensorPowState k p a⟫_ℂ = ⟪ketZero k, a⟫_ℂ ^ p := by
  rw [← tensorPowState_ketZero, inner_tensorPowState]

/-- Parallel $p$-fold tensor product unitary $\bigotimes^p U_a$ on `QubitSpace (k * p)`
(`fig:uA_sep`, `main.tex:362-377`). -/
noncomputable def tensorPowUnitary (k p : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    QubitSpace (k * p) ≃ₗᵢ[ℂ] QubitSpace (k * p) :=
  Nat.rec (motive := fun m ↦ QubitSpace (k * m) ≃ₗᵢ[ℂ] QubitSpace (k * m))
    (LinearIsometryEquiv.refl ℂ (QubitSpace 0))
    (fun m prev ↦ (onLeft (n := k) prev).trans (onRight (m := k * m) U_a)) p

/-- Definitional expansion of `tensorPowUnitary`. -/
lemma tensorPowUnitary_def (k p : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    tensorPowUnitary k p U_a =
      Nat.rec (motive := fun m ↦ QubitSpace (k * m) ≃ₗᵢ[ℂ] QubitSpace (k * m))
        (LinearIsometryEquiv.refl ℂ (QubitSpace 0))
        (fun m prev ↦ (onLeft (n := k) prev).trans (onRight (m := k * m) U_a)) p := by
  unfold tensorPowUnitary; rfl

/-- Base case $p = 0$ of `tensorPowUnitary`. -/
@[simp] lemma tensorPowUnitary_zero (k : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    tensorPowUnitary k 0 U_a = LinearIsometryEquiv.refl ℂ (QubitSpace 0) := by
  unfold tensorPowUnitary; rfl

/-- Inductive step $p + 1$ of `tensorPowUnitary`. -/
@[simp] lemma tensorPowUnitary_succ (k p : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    tensorPowUnitary k (p + 1) U_a =
      (onLeft (n := k) (tensorPowUnitary k p U_a)).trans (onRight (m := k * p) U_a) := by
  unfold tensorPowUnitary; rfl

/-- Action of `tensorPowUnitary k p U_a` on a product state `tensorPowState k p a`. -/
theorem tensorPowUnitary_tensorPowState (k p : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k)
    (a : QubitSpace k) :
    tensorPowUnitary k p U_a (tensorPowState k p a) = tensorPowState k p (U_a a) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [tensorPowUnitary_succ, tensorPowState_succ, LinearIsometryEquiv.trans_apply,
      onLeft_tensorQubit, onRight_tensorQubit, ih, tensorPowState_succ]

/-- Separable state preparation Eq. (16) (`main.tex:375-377`, `fig:uA_sep`):
$\left(\bigotimes^p U_a\right) |0\rangle^{\otimes kp} =
\bigotimes^p (U_a |0\rangle^{\otimes k})$. -/
theorem tensorPowUnitary_ketZero (k p : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    tensorPowUnitary k p U_a (ketZero (k * p)) = tensorPowState k p (U_a (ketZero k)) := by
  rw [← tensorPowState_ketZero, tensorPowUnitary_tensorPowState]

/-- Bitstring index equivalence identifying `Fin (p * k) → Bool` with `Fin (k * p) → Bool`. -/
def finMulCommBitEquiv (p k : ℕ) : (Fin (p * k) → Bool) ≃ (Fin (k * p) → Bool) :=
  Equiv.arrowCongr (finCongr (Nat.mul_comm p k)) (Equiv.refl Bool)

/-- Definitional expansion of `finMulCommBitEquiv`. -/
lemma finMulCommBitEquiv_def (p k : ℕ) :
    finMulCommBitEquiv p k =
      Equiv.arrowCongr (finCongr (Nat.mul_comm p k)) (Equiv.refl Bool) := by
  unfold finMulCommBitEquiv; rfl

/-- `finMulCommBitEquiv p k` preserves the all-false bitstring. -/
@[simp] lemma finMulCommBitEquiv_const_false (p k : ℕ) :
    finMulCommBitEquiv p k (fun _ ↦ false) = fun _ ↦ false := by
  rw [finMulCommBitEquiv_def]; rfl

/-- `(finMulCommBitEquiv p k).symm` preserves the all-false bitstring. -/
@[simp] lemma finMulCommBitEquiv_symm_const_false (p k : ℕ) :
    (finMulCommBitEquiv p k).symm (fun _ ↦ false) = fun _ ↦ false := by
  rw [finMulCommBitEquiv_def]; rfl

/-- Isometric equivalence `QubitSpace (p * k) ≃ₗᵢ[ℂ] QubitSpace (k * p)` reindexing $p$ blocks
of $k = n / p$ qubits (`main.tex:362`). -/
noncomputable def finMulCommEquiv (p k : ℕ) : QubitSpace (p * k) ≃ₗᵢ[ℂ] QubitSpace (k * p) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finMulCommBitEquiv p k)

/-- Definitional expansion of `finMulCommEquiv`. -/
lemma finMulCommEquiv_def (p k : ℕ) :
    finMulCommEquiv p k = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finMulCommBitEquiv p k) := by
  unfold finMulCommEquiv; rfl

/-- Action of `finMulCommEquiv p k` on a computational basis ket `ket x`. -/
@[simp] lemma finMulCommEquiv_ket (p k : ℕ) (x : Fin (p * k) → Bool) :
    finMulCommEquiv p k (ket x) = ket (finMulCommBitEquiv p k x) := by
  rw [finMulCommEquiv_def, ket_def, EuclideanSpace.piLpCongrLeft_single, ← ket_def]

/-- Action of `(finMulCommEquiv p k).symm` on a computational basis ket `ket y`. -/
@[simp] lemma finMulCommEquiv_symm_ket (p k : ℕ) (y : Fin (k * p) → Bool) :
    (finMulCommEquiv p k).symm (ket y) = ket ((finMulCommBitEquiv p k).symm y) := by
  rw [finMulCommEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm, ket_def,
    EuclideanSpace.piLpCongrLeft_single, ← ket_def]

/-- `finMulCommEquiv p k` sends `ketZero (p * k)` to `ketZero (k * p)`. -/
@[simp] lemma finMulCommEquiv_ketZero (p k : ℕ) :
    finMulCommEquiv p k (ketZero (p * k)) = ketZero (k * p) := by
  rw [ketZero_def, finMulCommEquiv_ket, finMulCommBitEquiv_const_false, ← ketZero_def]

/-- `(finMulCommEquiv p k).symm` sends `ketZero (k * p)` to `ketZero (p * k)`. -/
@[simp] lemma finMulCommEquiv_symm_ketZero (p k : ℕ) :
    (finMulCommEquiv p k).symm (ketZero (k * p)) = ketZero (p * k) := by
  rw [ketZero_def, finMulCommEquiv_symm_ket, finMulCommBitEquiv_symm_const_false, ← ketZero_def]

/-- Separable $p$-fold parallel unitary `tensorPowUnitary k p U_a` conjugated onto
`QubitSpace (p * k)` (`main.tex:362`, $p$ copies of $n / p = k$ qubits). -/
noncomputable def tensorPowUnitaryMulComm (p k : ℕ)
    (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    QubitSpace (p * k) ≃ₗᵢ[ℂ] QubitSpace (p * k) :=
  (finMulCommEquiv p k).trans ((tensorPowUnitary k p U_a).trans (finMulCommEquiv p k).symm)

/-- Definitional expansion of `tensorPowUnitaryMulComm`. -/
lemma tensorPowUnitaryMulComm_def (p k : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    tensorPowUnitaryMulComm p k U_a =
      (finMulCommEquiv p k).trans
        ((tensorPowUnitary k p U_a).trans (finMulCommEquiv p k).symm) := by
  unfold tensorPowUnitaryMulComm; rfl

/-- Separable state preparation Eq. (16) on `QubitSpace (p * k)` via `tensorPowUnitaryMulComm`. -/
theorem tensorPowUnitaryMulComm_ketZero (p k : ℕ)
    (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k) :
    tensorPowUnitaryMulComm p k U_a (ketZero (p * k)) =
      (finMulCommEquiv p k).symm (tensorPowState k p (U_a (ketZero k))) := by
  rw [tensorPowUnitaryMulComm_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, finMulCommEquiv_ketZero, tensorPowUnitary_ketZero]

/-- Combining Eq. (16) (`tensorPowUnitary_ketZero`) with the one-control scalar-product recovery
(`oneControl_scalar_product_recovery`, Eq. (9)) for a separable state $|A\rangle = \bigotimes^p
(U_a |0\rangle^{\otimes k})$ and any state $|B\rangle = U_B |0\rangle^{\otimes kp}$ with
$b_0 = \langle 0^{\otimes kp} | B \rangle \ne 0$. -/
theorem oneControl_separable_recovery (k p : ℕ) (U_a : QubitSpace k ≃ₗᵢ[ℂ] QubitSpace k)
    (U_B : QubitSpace (k * p) ≃ₗᵢ[ℂ] QubitSpace (k * p))
    (hb0 : ⟪ketZero (k * p), U_B (ketZero (k * p))⟫_ℂ ≠ 0) :
    let U_A := tensorPowUnitary k p U_a
    let a := U_a (ketZero k)
    let A := U_A (ketZero (k * p))
    let B := U_B (ketZero (k * p))
    let b0 := ⟪ketZero (k * p), B⟫_ℂ
    let c := b0.re; let d := b0.im
    let R := ancillaZProb (k * p + k * p)
        (oneControlCircuit U_A U_B (ketZero (1 + (k * p + k * p))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (k * p + k * p)
        (oneControlCircuit U_A U_B (ketZero (1 + (k * p + k * p))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    let I := ancillaZProb (k * p + k * p)
        (oneControlImagCircuit U_A U_B (ketZero (1 + (k * p + k * p))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (k * p + k * p)
        (oneControlImagCircuit U_A U_B (ketZero (1 + (k * p + k * p))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    A = tensorPowState k p a ∧
      IsNormalizedState (tensorPowState k p a) ∧
      ⟪B, tensorPowState k p a⟫_ℂ = ⟪B, A⟫_ℂ ∧
      ⟪B, tensorPowState k p a⟫_ℂ = (((c * R + d * I) / ‖b0‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((c * I - d * R) / ‖b0‖ ^ 2 : ℝ) : ℂ) := by
  intro U_A a A B b0 c d R I
  have hA : A = tensorPowState k p a := tensorPowUnitary_ketZero k p U_a
  have hnorm : IsNormalizedState (tensorPowState k p a) :=
    isNormalizedState_tensorPowState p ((isNormalizedState_ketZero k).map_linearIsometryEquiv U_a)
  have hrec := oneControl_scalar_product_recovery U_A U_B hb0
  refine ⟨hA, hnorm, ?_, ?_⟩
  · rw [hA]
  · rw [← hA]; exact hrec

end SeparableProductStates

section ResourceComparison

/-- Complex Hilbert-space dimension of an $m$-qubit register `QubitSpace m` equals $2^m$. -/
theorem finrank_qubitSpace (m : ℕ) : Module.finrank ℂ (QubitSpace m) = 2 ^ m := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin m → Bool)) = 2 ^ m
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Total qubit count of the Hadamard scalar-product circuit (`main.tex:413`): $n + 1$. -/
lemma hadamardTest_qubit_count (n : ℕ) : 1 + n = n + 1 :=
  Nat.add_comm 1 n

/-- Hilbert-space dimension of the Hadamard scalar-product register: $2^{n+1}$. -/
theorem hadamardTest_finrank (n : ℕ) :
    Module.finrank ℂ (QubitSpace (1 + n)) = 2 ^ (n + 1) := by
  rw [finrank_qubitSpace, hadamardTest_qubit_count]

/-- Total qubit count of the one-control circuit (`main.tex:413`): $2n + 1$. -/
lemma oneControl_qubit_count (n : ℕ) : 1 + (n + n) = 2 * n + 1 := by
  omega

/-- Hilbert-space dimension of the one-control register: $2^{2n+1}$. -/
theorem oneControl_finrank (n : ℕ) :
    Module.finrank ℂ (QubitSpace (1 + (n + n))) = 2 ^ (2 * n + 1) := by
  rw [finrank_qubitSpace, oneControl_qubit_count]

/-- Total qubit count of the zero-control circuit (`main.tex:331, 413`): $3n + 1$. -/
lemma zeroControl_qubit_count (n : ℕ) : 1 + (n + (n + n)) = 3 * n + 1 := by
  omega

/-- Hilbert-space dimension of the zero-control register: $2^{3n+1}$. -/
theorem zeroControl_finrank (n : ℕ) :
    Module.finrank ℂ (QubitSpace (1 + (n + (n + n)))) = 2 ^ (3 * n + 1) := by
  rw [finrank_qubitSpace, zeroControl_qubit_count]

/-- **Section 4 Resource & Recovery Comparison Summary (`main.tex:413`)**: simultaneously
records the qubit counts ($n + 1$, $2n + 1$, $3n + 1$), Hilbert-space dimensions, exact $8n$ /
$16n$ CSWAP CNOT decompositions (`cswap12_eq_cliffordTCircuit`,
`zeroControlSwaps_eq_cliffordTCircuit`), and complex scalar-product recovery identities across the
scalar-product Hadamard, one-control, and repaired zero-control circuits. -/
theorem controlReduced_comparison_summary {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    let A := U_A (ketZero n); let B := U_B (ketZero n)
    let a0 := ⟪ketZero n, A⟫_ℂ; let b0 := ⟪ketZero n, B⟫_ℂ
    (1 + n = n + 1 ∧ Module.finrank ℂ (QubitSpace (1 + n)) = 2 ^ (n + 1)) ∧
    (1 + (n + n) = 2 * n + 1 ∧
      Module.finrank ℂ (QubitSpace (1 + (n + n))) = 2 ^ (2 * n + 1)) ∧
    (1 + (n + (n + n)) = 3 * n + 1 ∧
      Module.finrank ℂ (QubitSpace (1 + (n + (n + n)))) = 2 ^ (3 * n + 1)) ∧
    (cliffordTCircuitUnitary (cswap12CliffordTCircuit n) = cswap12 n ∧
      cliffordTCountCX (cswap12CliffordTCircuit n) = 8 * n) ∧
    (cliffordTCircuitUnitary (zeroControlSwapsCliffordTCircuit n) =
        (cswap12Three n).trans (zeroCswap13Three n) ∧
      cliffordTCountCX (zeroControlSwapsCliffordTCircuit n) = 16 * n) ∧
    (ancillaZProb n (scalarProdHadamardCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
          (isNormalizedState_scalarProdHadamard_ketZero U_A U_B) false -
        ancillaZProb n (scalarProdHadamardCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
          (isNormalizedState_scalarProdHadamard_ketZero U_A U_B) true = (⟪B, A⟫_ℂ).re ∧
      ancillaZProb n (scalarProdHadamardImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
          (isNormalizedState_scalarProdHadamardImag_ketZero U_A U_B) false -
        ancillaZProb n (scalarProdHadamardImagCircuit U_A U_B (tensorQubit ket0 (ketZero n)))
          (isNormalizedState_scalarProdHadamardImag_ketZero U_A U_B) true = (⟪B, A⟫_ℂ).im) ∧
    (b0 ≠ 0 →
      let c := b0.re; let d := b0.im
      let R := ancillaZProb (n + n) (oneControlCircuit U_A U_B (ketZero (1 + (n + n))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
        ancillaZProb (n + n) (oneControlCircuit U_A U_B (ketZero (1 + (n + n))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
      let I := ancillaZProb (n + n) (oneControlImagCircuit U_A U_B (ketZero (1 + (n + n))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
        ancillaZProb (n + n) (oneControlImagCircuit U_A U_B (ketZero (1 + (n + n))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
      ⟪B, A⟫_ℂ = (((c * R + d * I) / ‖b0‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((c * I - d * R) / ‖b0‖ ^ 2 : ℝ) : ℂ)) ∧
    (a0 ≠ 0 → b0 ≠ 0 →
      let e := a0.re; let f := a0.im; let c := b0.re; let d := b0.im
      let g' := e * c + f * d; let h' := e * d - f * c
      let R := ancillaZProb (n + (n + n))
          (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
        ancillaZProb (n + (n + n))
          (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
      let I := ancillaZProb (n + (n + n))
          (zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
        ancillaZProb (n + (n + n))
          (zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
      ⟪B, A⟫_ℂ = (((g' * R + h' * I) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ) +
        Complex.I * (((g' * I - h' * R) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ)) := by
  refine ⟨⟨hadamardTest_qubit_count n, hadamardTest_finrank n⟩,
    ⟨oneControl_qubit_count n, oneControl_finrank n⟩,
    ⟨zeroControl_qubit_count n, zeroControl_finrank n⟩,
    ⟨cswap12_eq_cliffordTCircuit n, cswap12CliffordTCircuit_countCX n⟩,
    ⟨zeroControlSwaps_eq_cliffordTCircuit n, zeroControlSwapsCliffordTCircuit_countCX n⟩,
    ⟨scalarProdHadamard_real_eq U_A U_B, scalarProdHadamard_imag_eq U_A U_B⟩,
    fun hb0 ↦ oneControl_scalar_product_recovery U_A U_B hb0,
    fun ha0 hb0 ↦ zeroControl_scalar_product_recovery U_A U_B ha0 hb0⟩

end ResourceComparison

section JointNonVacuityWitness

private lemma inv_sqrt2_sq_c :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma tensorQubit_ketZero_zero_one (a : QubitSpace 1) :
    tensorQubit (ketZero 0) a = a := by
  ext z
  obtain ⟨⟨x, y⟩, hxy⟩ := (splitFinAdd 0 1).symm.surjective z
  rw [splitFinAdd_symm_apply] at hxy
  subst hxy
  have hx : x = fun _ ↦ false := by ext i; exact Fin.elim0 i
  have hxy_eq : Fin.append x y = y := by
    ext i; fin_cases i; exact Fin.append_right x y 0
  rw [tensorQubit_append, ketZero_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul,
    hxy_eq]

private lemma tensorPowState_one_two (a : QubitSpace 1) :
    tensorPowState 1 2 a = tensorQubit a a := by
  rw [tensorPowState_succ, tensorPowState_succ, tensorPowState_zero,
    tensorQubit_ketZero_zero_one]

private lemma hsh_ketZero :
    (hadamardGate.trans (sGate.trans hadamardGate)) (ketZero 1) =
      (2 : ℂ)⁻¹ • ((1 + Complex.I) • ket0 + (1 - Complex.I) • ket1) := by
  rw [ketZero_one, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hadamardGate_ket0, map_smul, map_add, sGate_ket0, sGate_ket1, map_smul, map_add,
    hadamardGate_ket0, map_smul, hadamardGate_ket1]
  simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul, one_smul, inv_sqrt2_sq_c]
  rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      (2 : ℂ)⁻¹ * Complex.I by rw [mul_left_comm, inv_sqrt2_sq_c, mul_comm]]
  abel

private lemma applyAt_sDagGate_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    applyAt i sDagGate (ket x) = (if x i then -Complex.I else 1) • ket x := by
  rw [applyAt_ket]
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  cases hxi : x i
  · have hup : Function.update x i false = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sDagGate_ket0]
    simp [ket0_def, h10, hup]
  · have hup : Function.update x i true = x := by
      ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp only [↓reduceIte]
    rw [sDagGate_ket1]
    simp [ket1_def, h01, hup]

/-- Explicit separable $2$-qubit unitary `witnessUA` ($p = 2$ parallel copies of $H S H$ on
$k = 1$ qubit), preparing $|A\rangle$ with non-real $a_0 = i / 2$ (`main.tex:362-377`). -/
noncomputable def witnessUA : QubitSpace 2 ≃ₗᵢ[ℂ] QubitSpace 2 :=
  tensorPowUnitary 1 2 (hadamardGate.trans (sGate.trans hadamardGate))

/-- Definitional expansion of `witnessUA`. -/
lemma witnessUA_def :
    witnessUA = tensorPowUnitary 1 2 (hadamardGate.trans (sGate.trans hadamardGate)) := by
  unfold witnessUA; rfl

/-- Explicit entangled $2$-qubit unitary `witnessUB` preparing the Bell-type state
$|B\rangle = \frac{1}{\sqrt{2}}(|00\rangle - i|11\rangle)$ (`main.tex:106-377`). -/
noncomputable def witnessUB : QubitSpace 2 ≃ₗᵢ[ℂ] QubitSpace 2 :=
  (applyAt (0 : Fin 2) hadamardGate).trans
    ((applyAt (0 : Fin 2) sDagGate).trans (cnotOp (by decide : (0 : Fin 2) ≠ 1)))

/-- Definitional expansion of `witnessUB`. -/
lemma witnessUB_def :
    witnessUB = (applyAt (0 : Fin 2) hadamardGate).trans
      ((applyAt (0 : Fin 2) sDagGate).trans (cnotOp (by decide : (0 : Fin 2) ≠ 1))) := by
  unfold witnessUB; rfl

/-- State prepared by `witnessUA` on $|00\rangle$ has the separable product structure of
Eq. (16). -/
theorem witnessUA_ketZero :
    witnessUA (ketZero 2) =
      tensorPowState 1 2 ((hadamardGate.trans (sGate.trans hadamardGate)) (ketZero 1)) := by
  rw [witnessUA_def]
  exact tensorPowUnitary_ketZero 1 2 (hadamardGate.trans (sGate.trans hadamardGate))

/-- Explicit $2$-qubit Bell-type expansion of `witnessUB (ketZero 2)`. -/
theorem witnessUB_ketZero :
    witnessUB (ketZero 2) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![false, false] - Complex.I • ket ![true, true]) := by
  have h00 : (fun _ : Fin 2 ↦ false) = ![false, false] := by
    ext i; fin_cases i <;> rfl
  have hu0 : Function.update (![false, false] : Fin 2 → Bool) 0 false = ![false, false] := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update (![false, false] : Fin 2 → Bool) 0 true = ![true, false] := by
    ext i; fin_cases i <;> rfl
  have hbf : bitFlip (1 : Fin 2) ![true, false] = ![true, true] := by
    ext i; fin_cases i <;> simp [bitFlip_apply]
  rw [witnessUB_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    ketZero_def, h00, applyAt_hadamard_ket, hu0, hu1]
  simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [map_smul, map_add, applyAt_sDagGate_ket, applyAt_sDagGate_ket]
  simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [map_smul, map_add, map_smul, cnotOp_ket, cnotOp_ket]
  simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, hbf, neg_smul,
    ← sub_eq_add_neg]

/-- `witnessUB (ketZero 2)` is genuinely entangled (not a bipartite product state). -/
theorem witnessUB_not_separable :
    ¬ ∃ u v : QubitSpace 1, witnessUB (ketZero 2) = tensorQubit u v := by
  rintro ⟨u, v, h⟩
  have h00 : (witnessUB (ketZero 2)).ofLp ![false, false] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [witnessUB_ketZero]
    simp [show (![false, false] : Fin 2 → Bool) ≠ ![true, true] by decide]
  have h11 : (witnessUB (ketZero 2)).ofLp ![true, true] =
      -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I := by
    rw [witnessUB_ketZero]
    simp [show (![true, true] : Fin 2 → Bool) ≠ ![false, false] by decide]
  have h01 : (witnessUB (ketZero 2)).ofLp ![false, true] = 0 := by
    rw [witnessUB_ketZero]
    simp [show (![false, true] : Fin 2 → Bool) ≠ ![false, false] by decide,
      show (![false, true] : Fin 2 → Bool) ≠ ![true, true] by decide]
  have h10 : (witnessUB (ketZero 2)).ofLp ![true, false] = 0 := by
    rw [witnessUB_ketZero]
    simp [show (![true, false] : Fin 2 → Bool) ≠ ![false, false] by decide,
      show (![true, false] : Fin 2 → Bool) ≠ ![true, true] by decide]
  have hf00 : Fin.append ![false] ![false] = ![false, false] := by ext i; fin_cases i <;> rfl
  have hf11 : Fin.append ![true] ![true] = ![true, true] := by ext i; fin_cases i <;> rfl
  have hf01 : Fin.append ![false] ![true] = ![false, true] := by ext i; fin_cases i <;> rfl
  have hf10 : Fin.append ![true] ![false] = ![true, false] := by ext i; fin_cases i <;> rfl
  have hc00 : u.ofLp ![false] * v.ofLp ![false] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← tensorQubit_append, ← h, hf00, h00]
  have hc11 : u.ofLp ![true] * v.ofLp ![true] = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I := by
    rw [← tensorQubit_append, ← h, hf11, h11]
  have hc01 : u.ofLp ![false] * v.ofLp ![true] = 0 := by
    rw [← tensorQubit_append, ← h, hf01, h01]
  have hc10 : u.ofLp ![true] * v.ofLp ![false] = 0 := by
    rw [← tensorQubit_append, ← h, hf10, h10]
  have hdet : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) = 0 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I)
        = (u.ofLp ![false] * v.ofLp ![false]) * (u.ofLp ![true] * v.ofLp ![true]) := by
            rw [hc00, hc11]
      _ = (u.ofLp ![false] * v.ofLp ![true]) * (u.ofLp ![true] * v.ofLp ![false]) := by ring
      _ = 0 := by rw [hc01, hc10, mul_zero]
  have hne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  simp [hne, Complex.I_ne_zero] at hdet

/-- Exact all-zero overlap $a_0 = \langle 00 | A \rangle = \frac{i}{2}$ for `witnessUA`. -/
theorem witness_a0_eq :
    ⟪ketZero 2, witnessUA (ketZero 2)⟫_ℂ = (2 : ℂ)⁻¹ * Complex.I := by
  rw [witnessUA_ketZero]
  change ⟪ketZero (1 * 2), tensorPowState 1 2 _⟫_ℂ = (2 : ℂ)⁻¹ * Complex.I
  rw [inner_ketZero_tensorPowState, hsh_ketZero, ketZero_one, inner_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right, inner_ket0_ket0, inner_ket0_ket1,
    mul_one, mul_zero, add_zero]
  ring_nf; rw [Complex.I_sq]; ring

/-- Exact all-zero overlap $b_0 = \langle 00 | B \rangle = \frac{1}{\sqrt{2}}$ for `witnessUB`. -/
theorem witness_b0_eq :
    ⟪ketZero 2, witnessUB (ketZero 2)⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have h00 : (fun _ : Fin 2 ↦ false) = ![false, false] := by ext i; fin_cases i <;> rfl
  rw [witnessUB_ketZero, ketZero_def, h00, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_ket_ket, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_ket_ket,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    mul_zero, sub_zero, mul_one]

/-- Exact complex scalar product $\langle B | A \rangle = \frac{1 + i}{2\sqrt{2}}$ for
`witnessUA` and `witnessUB`. -/
theorem witness_inner_eq :
    ⟪witnessUB (ketZero 2), witnessUA (ketZero 2)⟫_ℂ =
      ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) := by
  have ha_false :
      ((hadamardGate.trans (sGate.trans hadamardGate)) (ketZero 1)).ofLp ![false] =
        (2 : ℂ)⁻¹ * (1 + Complex.I) := by
    rw [← inner_ket_left, ← ket0_def, hsh_ketZero, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_ket0_ket0, inner_ket0_ket1, mul_one, mul_zero,
      add_zero]
  have ha_true :
      ((hadamardGate.trans (sGate.trans hadamardGate)) (ketZero 1)).ofLp ![true] =
        (2 : ℂ)⁻¹ * (1 - Complex.I) := by
    rw [← inner_ket_left, ← ket1_def, hsh_ketZero, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_ket1_ket0, inner_ket1_ket1, mul_zero, zero_add,
      mul_one]
  have h00 : (witnessUA (ketZero 2)).ofLp ![false, false] = (2 : ℂ)⁻¹ * Complex.I := by
    rw [witnessUA_ketZero, tensorPowState_one_two,
      show (![false, false] : Fin 2 → Bool) = Fin.append ![false] ![false] by
        ext i; fin_cases i <;> rfl,
      tensorQubit_append, ha_false]
    ring_nf; rw [Complex.I_sq]; ring
  have h11 : (witnessUA (ketZero 2)).ofLp ![true, true] = -(2 : ℂ)⁻¹ * Complex.I := by
    rw [witnessUA_ketZero, tensorPowState_one_two,
      show (![true, true] : Fin 2 → Bool) = Fin.append ![true] ![true] by
        ext i; fin_cases i <;> rfl,
      tensorQubit_append, ha_true]
    ring_nf; rw [Complex.I_sq]; ring
  rw [witnessUB_ketZero, inner_smul_left, inner_sub_left, inner_smul_left,
    inner_ket_left, inner_ket_left, h00, h11]
  simp only [map_inv₀, Complex.conj_ofReal, Complex.conj_I]
  push_cast; rw [mul_inv]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Joint $n = 2$ Intended-Domain Non-Vacuity Theorem (`main.tex:106-377`)**: simultaneously
verifies that the explicit $2$-qubit pair `(witnessUA, witnessUB)` satisfies all standing
hypotheses (`IsNormalizedState A`, `IsNormalizedState B`, $a_0 \ne 0$, $b_0 \ne 0$,
$\mathrm{Re}\langle B | A \rangle \ne 0$, $\mathrm{Im}\langle B | A \rangle \ne 0$), exhibits
genuine entanglement of $B$ (`¬ ∃ u v, B = tensorQubit u v`) alongside separable Eq. (16)
preparation of $A$, and satisfies exact simultaneous scalar-product recovery across the SWAP,
Vacuum, Scalar-product Hadamard, OEA, One-control, and Repaired Zero-control circuits. -/
theorem joint_n2_scalar_product_recovery :
    let A := witnessUA (ketZero 2)
    let B := witnessUB (ketZero 2)
    let a0 := ⟪ketZero 2, A⟫_ℂ
    let b0 := ⟪ketZero 2, B⟫_ℂ
    let e := a0.re; let f := a0.im; let c := b0.re; let d := b0.im
    let g' := e * c + f * d; let h' := e * d - f * c
    let R1 := ancillaZProb (2 + 2) (oneControlCircuit witnessUA witnessUB (ketZero (1 + (2 + 2))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (2 + 2) (oneControlCircuit witnessUA witnessUB (ketZero (1 + (2 + 2))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    let I1 := ancillaZProb (2 + 2)
        (oneControlImagCircuit witnessUA witnessUB (ketZero (1 + (2 + 2))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (2 + 2) (oneControlImagCircuit witnessUA witnessUB (ketZero (1 + (2 + 2))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    let R0 := ancillaZProb (2 + (2 + 2))
        (zeroControlCircuit witnessUA witnessUB (ketZero (1 + (2 + (2 + 2)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (2 + (2 + 2))
        (zeroControlCircuit witnessUA witnessUB (ketZero (1 + (2 + (2 + 2)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    let I0 := ancillaZProb (2 + (2 + 2))
        (zeroControlImagCircuit witnessUA witnessUB (ketZero (1 + (2 + (2 + 2)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (2 + (2 + 2))
        (zeroControlImagCircuit witnessUA witnessUB (ketZero (1 + (2 + (2 + 2)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    IsNormalizedState A ∧ IsNormalizedState B ∧ a0 ≠ 0 ∧ b0 ≠ 0 ∧
      (⟪B, A⟫_ℂ).re ≠ 0 ∧ (⟪B, A⟫_ℂ).im ≠ 0 ∧
      (¬ ∃ u v : QubitSpace 1, B = tensorQubit u v) ∧
      A = tensorPowState 1 2 ((hadamardGate.trans (sGate.trans hadamardGate)) (ketZero 1)) ∧
      (ancillaZProb (2 + 2)
          (swapTestCircuit witnessUA witnessUB
            (tensorQubit ket0 (tensorQubit (ketZero 2) (ketZero 2))))
          (isNormalizedState_swapTestCircuit_ketZero witnessUA witnessUB) false -
        ancillaZProb (2 + 2)
          (swapTestCircuit witnessUA witnessUB
            (tensorQubit ket0 (tensorQubit (ketZero 2) (ketZero 2))))
          (isNormalizedState_swapTestCircuit_ketZero witnessUA witnessUB) true =
        ‖⟪B, A⟫_ℂ‖ ^ 2) ∧
      (compBasisProb 2 (vacuumTestCircuit witnessUA witnessUB (ketZero 2))
          (isNormalizedState_vacuumTestCircuit_ketZero witnessUA witnessUB) (fun _ ↦ false) =
        ‖⟪B, A⟫_ℂ‖ ^ 2) ∧
      (ancillaZProb 2
          (scalarProdHadamardCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
          (isNormalizedState_scalarProdHadamard_ketZero witnessUA witnessUB) false -
        ancillaZProb 2
          (scalarProdHadamardCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
          (isNormalizedState_scalarProdHadamard_ketZero witnessUA witnessUB) true =
        (⟪B, A⟫_ℂ).re) ∧
      (ancillaZProb 2
          (scalarProdHadamardImagCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
          (isNormalizedState_scalarProdHadamardImag_ketZero witnessUA witnessUB) false -
        ancillaZProb 2
          (scalarProdHadamardImagCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
          (isNormalizedState_scalarProdHadamardImag_ketZero witnessUA witnessUB) true =
        (⟪B, A⟫_ℂ).im) ∧
      (ancillaZProb 2 (oeaCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
          (isNormalizedState_oea_ketZero witnessUA witnessUB) false -
        ancillaZProb 2 (oeaCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
          (isNormalizedState_oea_ketZero witnessUA witnessUB) true = (⟪B, A⟫_ℂ).re) ∧
      (-(ancillaZProb 2 (oeaImagCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
            (isNormalizedState_oeaImag_ketZero witnessUA witnessUB) false -
          ancillaZProb 2 (oeaImagCircuit witnessUA witnessUB (tensorQubit ket0 (ketZero 2)))
            (isNormalizedState_oeaImag_ketZero witnessUA witnessUB) true) =
        (⟪B, A⟫_ℂ).im) ∧
      (⟪B, A⟫_ℂ = (((c * R1 + d * I1) / ‖b0‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((c * I1 - d * R1) / ‖b0‖ ^ 2 : ℝ) : ℂ)) ∧
      (⟪B, A⟫_ℂ = (((g' * R0 + h' * I0) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ) +
        Complex.I * (((g' * I0 - h' * R0) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ)) := by
  intro A B a0 b0 e f c d g' h' R1 I1 R0 I0
  have ha0 : a0 ≠ 0 := by
    rw [show a0 = (2 : ℂ)⁻¹ * Complex.I from witness_a0_eq]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hb0 : b0 ≠ 0 := by
    rw [show b0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ from witness_b0_eq]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have hre : (⟪B, A⟫_ℂ).re ≠ 0 := by
    rw [show ⟪B, A⟫_ℂ = ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)
      from witness_inner_eq]
    simp only [Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im, Complex.I_im,
      add_zero, zero_add, mul_one, sub_zero]
    positivity
  have him : (⟪B, A⟫_ℂ).im ≠ 0 := by
    rw [show ⟪B, A⟫_ℂ = ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)
      from witness_inner_eq]
    simp only [Complex.mul_im, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im, Complex.I_im,
      add_zero, zero_add, mul_one]
    positivity
  exact ⟨(isNormalizedState_ketZero 2).map_linearIsometryEquiv witnessUA,
    (isNormalizedState_ketZero 2).map_linearIsometryEquiv witnessUB,
    ha0, hb0, hre, him, witnessUB_not_separable, witnessUA_ketZero,
    swapTestCircuit_eq_norm_sq witnessUA witnessUB,
    vacuumTest_prob_ketZero witnessUA witnessUB,
    scalarProdHadamard_real_eq witnessUA witnessUB,
    scalarProdHadamard_imag_eq witnessUA witnessUB,
    oea_real_eq witnessUA witnessUB,
    oea_imag_eq witnessUA witnessUB,
    oneControl_scalar_product_recovery witnessUA witnessUB hb0,
    zeroControl_scalar_product_recovery witnessUA witnessUB ha0 hb0⟩

end JointNonVacuityWitness

end Papers.arxiv_2411_19072

end
