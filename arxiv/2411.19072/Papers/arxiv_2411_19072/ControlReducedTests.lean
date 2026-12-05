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
public import Papers.arxiv_2411_19072.SingleQubitGates
public import Papers.arxiv_2411_19072.BipartiteRegisters
public import Papers.arxiv_2411_19072.RegisterSwaps
public import Papers.arxiv_2411_19072.BornMeasurements
public import Papers.arxiv_2411_19072.SingleQubitLift

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Control-Reduced Scalar Product Circuits: One-Control, Zero-Control, and Projection

Formalizes Section 3.1–3.3 of arXiv:2411.19072v1 (`main.tex`)
under standard Lean axioms:
1. **One-control test** (`oneControlCircuit`, `oneControlImagCircuit`, Eqs. (6)–(9)): recovers
   $\langle B | A \rangle$ via $\mathrm{Re}/\mathrm{Im}(\langle B | A \rangle b_0)$ for
   $b_0 = \langle 0^{\otimes n} | B \rangle \ne 0$, controlling only $U_A$ plus one CSWAP.
2. **Zero-control test** (`zeroControlCircuit`, `zeroControlImagCircuit`, Eqs. (11)–(15)):
   uses two CSWAP gates on $3n + 1$ qubits to recover $\langle B | A \rangle$ from
   $\langle B | A \rangle \overline{a_0} b_0$ without controlling $U_A$ or $U_B$.
3. **Arbitrary-bitstring projection** (`xorMaskOp`, `zeroCnotBitMaskCircuit`,
   `oneControlProjCircuit`, `oneControlProjImagCircuit`, Sec. 3.3): replaces
   $|0\rangle^{\otimes n}$ with $|s\rangle$ via `QuantumInformation.zeroCnotOp` and proves
   `exists_bitstring_inner_ne_zero`.

## Source correspondence & errata

- `main.tex` (`arXiv:2411.19072v1`): Sec. 3.1 (`217-280`),
  Sec. 3.2 (`282-333`), Sec. 3.3 (`334-352`).
- **Erratum 1 (`238, 240`, Eq. (6) middle)**: writes $\langle B | 0 \rangle$ instead of
  $\langle 0 | B \rangle = b_0$; refuted by `oneControl_eq6_middle_refuted`.
- **Erratum 2 (`300, 304, 320-328`, Eqs. (11)–(15))**: omits $\overline{a_0}$ conjugation
  and swaps signs in $g, h$; refuted by `zeroControl_eq11_refuted`, `zeroControl_eq12_refuted`,
  and `zeroControl_eq15_refuted`.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace ComplexOrder

section AlgebraicHelpers

private lemma ketZero_oneControl_eq (n : ℕ) :
    ketZero (1 + (n + n)) = tensorQubit ket0 (tensorQubit (ketZero n) (ketZero n)) := by
  rw [← ketZero_one, ← tensorQubit_ketZero 1 (n + n), ← tensorQubit_ketZero n n]

private lemma ketZero_zeroControl_eq (n : ℕ) :
    ketZero (1 + (n + (n + n))) =
      tensorQubit ket0 (tensorQubit (ketZero n) (tensorQubit (ketZero n) (ketZero n))) := by
  rw [← ketZero_one, ← tensorQubit_ketZero 1 (n + (n + n)), ← tensorQubit_ketZero n (n + n),
    ← tensorQubit_ketZero n n]

private lemma inv_sqrt2_mul_self_c :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt2_smul_ket0_add_imag_ket1 {m : ℕ} (φ : QubitSpace m) :
    onLeft sDagGate (onLeft hadamardGate (tensorQubit ket0 φ)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (tensorQubit ket0 φ + tensorQubit ket1 ((-Complex.I) • φ)) := by
  rw [← LinearIsometryEquiv.trans_apply, onLeft_trans, onLeft_tensorQubit,
    hadamard_trans_sDag_ket0, tensorQubit_smul_left, sub_eq_add_neg, tensorQubit_add_left,
    ← neg_smul, tensorQubit_smul_left, ← tensorQubit_smul_right]

private lemma isNorm_U {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState (U (ketZero n)) :=
  (isNormalizedState_ketZero n).map_linearIsometryEquiv U

private lemma complex_div_eq_re_im {z w : ℂ} (hw : w ≠ 0) :
    z = (((w.re * (z * w).re + w.im * (z * w).im) / ‖w‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * (((w.re * (z * w).im - w.im * (z * w).re) / ‖w‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hc2d2 : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    rw [← hnorm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      rw [hnorm_sq]; field_simp [hc2d2]; ring

end AlgebraicHelpers

section OneControlTest

/-- One-control test circuit (`fig:one-control`, `main.tex:223-227`) on `QubitSpace (1 + (n + n))`
computing $\mathrm{Re}(\langle B | A \rangle b_0)$ while controlling only $U_A$. -/
noncomputable def oneControlCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)) :=
  (onLeft hadamardGate).trans ((ctrl1 (onLeft U_A)).trans
    ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate))))

/-- Definitional expansion of `oneControlCircuit`. -/
lemma oneControlCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlCircuit U_A U_B = (onLeft hadamardGate).trans ((ctrl1 (onLeft U_A)).trans
      ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate)))) := by
  unfold oneControlCircuit; rfl

/-- Imaginary-part one-control test circuit (`fig:Im one-control`, `main.tex:255-259`). -/
noncomputable def oneControlImagCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)) :=
  (onLeft hadamardGate).trans ((onLeft sDagGate).trans ((ctrl1 (onLeft U_A)).trans
    ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate)))))

/-- Definitional expansion of `oneControlImagCircuit`. -/
lemma oneControlImagCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlImagCircuit U_A U_B = (onLeft hadamardGate).trans ((onLeft sDagGate).trans
      ((ctrl1 (onLeft U_A)).trans ((onRight (m := 1) (onRight U_B)).trans
        ((cswap12 n).trans (onLeft hadamardGate))))) := by unfold oneControlImagCircuit; rfl

/-- State of `oneControlCircuit` just before the final ancilla Hadamard gate. -/
lemma oneControl_state_before_hadamard {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    (cswap12 n) ((onRight (m := 1) (onRight U_B)) ((ctrl1 (onLeft U_A))
        ((onLeft hadamardGate) (ketZero (1 + (n + n)))))) =
      interferenceState (tensorQubit (ketZero n) (U_B (ketZero n)))
        (tensorQubit (U_B (ketZero n)) (U_A (ketZero n))) := by
  rw [ketZero_oneControl_eq, onLeft_tensorQubit, hadamardGate_ket0, tensorQubit_smul_left,
    tensorQubit_add_left, interferenceState_def]
  simp only [map_smul, map_add, ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1,
    onLeft_tensorQubit, onRight_tensorQubit, cswap12_tensorQubit_ket0, cswap12_tensorQubit_ket1]

/-- `oneControlCircuit U_A U_B (ketZero (1 + (n + n)))` as Hadamard interference. -/
lemma oneControl_eq_hadamard_interference {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlCircuit U_A U_B (ketZero (1 + (n + n))) =
      onLeft hadamardGate (interferenceState (tensorQubit (ketZero n) (U_B (ketZero n)))
        (tensorQubit (U_B (ketZero n)) (U_A (ketZero n)))) := by
  rw [oneControlCircuit_def]; simp [oneControl_state_before_hadamard]

/-- State of `oneControlImagCircuit` just before the final ancilla Hadamard gate. -/
lemma oneControlImag_state_before_hadamard {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    (cswap12 n) ((onRight (m := 1) (onRight U_B)) ((ctrl1 (onLeft U_A))
        ((onLeft sDagGate) ((onLeft hadamardGate) (ketZero (1 + (n + n))))))) =
      interferenceState (tensorQubit (ketZero n) (U_B (ketZero n)))
        ((-Complex.I) • tensorQubit (U_B (ketZero n)) (U_A (ketZero n))) := by
  rw [ketZero_oneControl_eq, inv_sqrt2_smul_ket0_add_imag_ket1, interferenceState_def]
  simp only [map_smul, map_add, ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1,
    onLeft_tensorQubit, onRight_tensorQubit, cswap12_tensorQubit_ket0, cswap12_tensorQubit_ket1,
    tensorQubit_smul_right]

/-- `oneControlImagCircuit U_A U_B (ketZero (1 + (n + n)))` as imaginary interference. -/
lemma oneControlImag_eq_hadamard_interference {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlImagCircuit U_A U_B (ketZero (1 + (n + n))) =
      onLeft hadamardGate (interferenceState (tensorQubit (ketZero n) (U_B (ketZero n)))
        ((-Complex.I) • tensorQubit (U_B (ketZero n)) (U_A (ketZero n)))) := by
  rw [oneControlImagCircuit_def]; simp [oneControlImag_state_before_hadamard]

/-- Outcome-`0` probability (`main.tex:238`, repaired `b0 = ⟪ketZero n, B⟫_ℂ`):
$p_{\Re}(0) = \frac{1}{2} + \frac{1}{2}\mathrm{Re}(\langle B | A \rangle b_0)$. -/
theorem oneControl_prob_false {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n) (oneControlCircuit U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false =
      1 / 2 + 1 / 2 *
        (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).re := by
  simp only [oneControl_eq_hadamard_interference]
  rw [interference_prob_false (isNormalizedState_tensorQubit (isNormalizedState_ketZero n)
    (isNorm_U U_B)) (isNormalizedState_tensorQubit (isNorm_U U_B) (isNorm_U U_A)),
    inner_tensorQubit, mul_comm ⟪ketZero n, U_B (ketZero n)⟫_ℂ]

/-- Outcome-`1` probability (`main.tex:240`, repaired `b0 = ⟪ketZero n, B⟫_ℂ`):
$p_{\Re}(1) = \frac{1}{2} - \frac{1}{2}\mathrm{Re}(\langle B | A \rangle b_0)$. -/
theorem oneControl_prob_true {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n) (oneControlCircuit U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      1 / 2 - 1 / 2 *
        (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).re := by
  simp only [oneControl_eq_hadamard_interference]
  rw [interference_prob_true (isNormalizedState_tensorQubit (isNormalizedState_ketZero n)
    (isNorm_U U_B)) (isNormalizedState_tensorQubit (isNorm_U U_B) (isNorm_U U_A)),
    inner_tensorQubit, mul_comm ⟪ketZero n, U_B (ketZero n)⟫_ℂ]

/-- One-control real difference (Eq. (7), `main.tex:245`):
$R = p_{\Re}(0) - p_{\Re}(1) = \mathrm{Re}(\langle B | A \rangle b_0)$. -/
theorem oneControl_real_diff {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n) (oneControlCircuit U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + n) (oneControlCircuit U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).re := by
  rw [oneControl_prob_false, oneControl_prob_true]; ring

/-- One-control imaginary difference (Eq. (8), `main.tex:250`):
$I = p_{\Im}(0) - p_{\Im}(1) = \mathrm{Im}(\langle B | A \rangle b_0)$. -/
theorem oneControl_imag_diff {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n) (oneControlImagCircuit U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + n) (oneControlImagCircuit U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).im := by
  simp only [oneControlImag_eq_hadamard_interference]
  rw [interference_prob_imag_diff (isNormalizedState_tensorQubit (isNormalizedState_ketZero n)
    (isNorm_U U_B)) (isNormalizedState_tensorQubit (isNorm_U U_B) (isNorm_U U_A)),
    inner_tensorQubit, mul_comm ⟪ketZero n, U_B (ketZero n)⟫_ℂ]

/-- Classical scalar-product recovery (Eq. (9), `main.tex:265-273`): for $b_0 = c + i d \ne 0$,
$\langle B | A \rangle = \frac{c R + d I}{|b_0|^2} + i \frac{c I - d R}{|b_0|^2}$. -/
theorem oneControl_scalar_product_recovery {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (hb0 : ⟪ketZero n, U_B (ketZero n)⟫_ℂ ≠ 0) :
    let A := U_A (ketZero n); let B := U_B (ketZero n); let b0 := ⟪ketZero n, B⟫_ℂ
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
      Complex.I * (((c * I - d * R) / ‖b0‖ ^ 2 : ℝ) : ℂ) := by
  intro A B b0 c d R I
  rw [show R = (⟪B, A⟫_ℂ * b0).re from oneControl_real_diff U_A U_B,
    show I = (⟪B, A⟫_ℂ * b0).im from oneControl_imag_diff U_A U_B]
  exact complex_div_eq_re_im hb0

end OneControlTest

section ZeroControlTest

/-- Zero-control test circuit (`fig:zero-control`, `main.tex:288-293`) on `3n + 1` qubits. -/
noncomputable def zeroControlCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + (n + (n + n))) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + (n + n))) :=
  (onLeft hadamardGate).trans ((onRight (m := 1) (onRight (m := n) (onLeft U_A))).trans
    ((onRight (m := 1) (onRight (m := n) (onRight U_B))).trans
      ((cswap12Three n).trans ((zeroCswap13Three n).trans (onLeft hadamardGate)))))

/-- Definitional expansion of `zeroControlCircuit`. -/
lemma zeroControlCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    zeroControlCircuit U_A U_B = (onLeft hadamardGate).trans
      ((onRight (m := 1) (onRight (m := n) (onLeft U_A))).trans
        ((onRight (m := 1) (onRight (m := n) (onRight U_B))).trans
          ((cswap12Three n).trans ((zeroCswap13Three n).trans (onLeft hadamardGate))))) := by
  unfold zeroControlCircuit; rfl

/-- Imaginary-part zero-control test circuit (`main.tex:302-304`). -/
noncomputable def zeroControlImagCircuit {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + (n + (n + n))) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + (n + n))) :=
  (onLeft hadamardGate).trans ((onLeft sDagGate).trans
    ((onRight (m := 1) (onRight (m := n) (onLeft U_A))).trans
      ((onRight (m := 1) (onRight (m := n) (onRight U_B))).trans
        ((cswap12Three n).trans ((zeroCswap13Three n).trans (onLeft hadamardGate))))))

/-- Definitional expansion of `zeroControlImagCircuit`. -/
lemma zeroControlImagCircuit_def {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    zeroControlImagCircuit U_A U_B = (onLeft hadamardGate).trans ((onLeft sDagGate).trans
      ((onRight (m := 1) (onRight (m := n) (onLeft U_A))).trans
        ((onRight (m := 1) (onRight (m := n) (onRight U_B))).trans
          ((cswap12Three n).trans ((zeroCswap13Three n).trans (onLeft hadamardGate)))))) := by
  unfold zeroControlImagCircuit; rfl

/-- `zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n))))` as Hadamard interference. -/
lemma zeroControl_eq_hadamard_interference {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))) =
      onLeft hadamardGate (interferenceState
        (tensorQubit (U_B (ketZero n)) (tensorQubit (U_A (ketZero n)) (ketZero n)))
        (tensorQubit (U_A (ketZero n)) (tensorQubit (ketZero n) (U_B (ketZero n))))) := by
  rw [zeroControlCircuit_def]; simp only [LinearIsometryEquiv.trans_apply]; congr 1
  rw [ketZero_zeroControl_eq, onLeft_tensorQubit, hadamardGate_ket0, tensorQubit_smul_left,
    tensorQubit_add_left, interferenceState_def]
  simp only [map_smul, map_add, onRight_tensorQubit, onLeft_tensorQubit,
    cswap12Three_ket0, cswap12Three_ket1, zeroCswap13Three_ket0, zeroCswap13Three_ket1]

/-- `zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n))))` as imaginary interference. -/
lemma zeroControlImag_eq_hadamard_interference {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n)))) =
      onLeft hadamardGate (interferenceState
        (tensorQubit (U_B (ketZero n)) (tensorQubit (U_A (ketZero n)) (ketZero n)))
        ((-Complex.I) •
          tensorQubit (U_A (ketZero n)) (tensorQubit (ketZero n) (U_B (ketZero n))))) := by
  rw [zeroControlImagCircuit_def]; simp only [LinearIsometryEquiv.trans_apply]; congr 1
  rw [ketZero_zeroControl_eq, inv_sqrt2_smul_ket0_add_imag_ket1, interferenceState_def]
  simp only [map_smul, map_add, onRight_tensorQubit, onLeft_tensorQubit,
    cswap12Three_ket0, cswap12Three_ket1, zeroCswap13Three_ket0, zeroCswap13Three_ket1,
    tensorQubit_smul_right]

private lemma zeroControl_inner_eq {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ⟪tensorQubit (U_B (ketZero n)) (tensorQubit (U_A (ketZero n)) (ketZero n)),
      tensorQubit (U_A (ketZero n)) (tensorQubit (ketZero n) (U_B (ketZero n)))⟫_ℂ =
      ⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ *
        starRingEnd ℂ ⟪ketZero n, U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ := by
  rw [inner_tensorQubit, inner_tensorQubit, inner_conj_symm (U_A (ketZero n)) (ketZero n),
    mul_assoc]

private lemma isNorm_three1 {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState
      (tensorQubit (U_B (ketZero n)) (tensorQubit (U_A (ketZero n)) (ketZero n))) :=
  isNormalizedState_tensorQubit (isNorm_U U_B)
    (isNormalizedState_tensorQubit (isNorm_U U_A) (isNormalizedState_ketZero n))

private lemma isNorm_three2 {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    IsNormalizedState
      (tensorQubit (U_A (ketZero n)) (tensorQubit (ketZero n) (U_B (ketZero n)))) :=
  isNormalizedState_tensorQubit (isNorm_U U_A)
    (isNormalizedState_tensorQubit (isNormalizedState_ketZero n) (isNorm_U U_B))

/-- Outcome-`0` probability in the zero-control test (repaired from `main.tex:298-305`):
$p_{\Re}(0) = \frac{1}{2} + \frac{1}{2}\mathrm{Re}(\langle B | A \rangle \overline{a_0} b_0)$. -/
theorem zeroControl_prob_false {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + (n + n)) (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false =
      1 / 2 + 1 / 2 *
        (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ *
          starRingEnd ℂ ⟪ketZero n, U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).re := by
  simp only [zeroControl_eq_hadamard_interference]
  rw [interference_prob_false (isNorm_three1 U_A U_B) (isNorm_three2 U_A U_B),
    zeroControl_inner_eq]

/-- Outcome-`1` probability in the zero-control test (repaired from `main.tex:298-305`):
$p_{\Re}(1) = \frac{1}{2} - \frac{1}{2}\mathrm{Re}(\langle B | A \rangle \overline{a_0} b_0)$. -/
theorem zeroControl_prob_true {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + (n + n)) (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      1 / 2 - 1 / 2 *
        (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ *
          starRingEnd ℂ ⟪ketZero n, U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).re := by
  simp only [zeroControl_eq_hadamard_interference]
  rw [interference_prob_true (isNorm_three1 U_A U_B) (isNorm_three2 U_A U_B),
    zeroControl_inner_eq]

/-- Repaired zero-control real difference (Eq. (11), `main.tex:300`):
$R = p_{\Re}(0) - p_{\Re}(1) = \mathrm{Re}(\langle B | A \rangle \overline{a_0} b_0)$. -/
theorem zeroControl_real_diff {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + (n + n)) (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + (n + n)) (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ *
        starRingEnd ℂ ⟪ketZero n, U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).re := by
  rw [zeroControl_prob_false, zeroControl_prob_true]; ring

/-- Repaired zero-control imaginary difference (Eq. (12), `main.tex:304`):
$I = p_{\Im}(0) - p_{\Im}(1) = \mathrm{Im}(\langle B | A \rangle \overline{a_0} b_0)$. -/
theorem zeroControl_imag_diff {n : ℕ} (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + (n + n)) (zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + (n + n)) (zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ *
        starRingEnd ℂ ⟪ketZero n, U_A (ketZero n)⟫_ℂ * ⟪ketZero n, U_B (ketZero n)⟫_ℂ).im := by
  simp only [zeroControlImag_eq_hadamard_interference]
  rw [interference_prob_imag_diff (isNorm_three1 U_A U_B) (isNorm_three2 U_A U_B),
    zeroControl_inner_eq]

/-- Repaired scalar-product recovery (Eqs. (13)–(15), `main.tex:310-329`): for
$a_0 = e + i f \ne 0$, $b_0 = c + i d \ne 0$, $g' = e c + f d$, $h' = e d - f c$,
$\langle B | A \rangle = \frac{g' R + h' I}{|a_0|^2 |b_0|^2} +
i \frac{g' I - h' R}{|a_0|^2 |b_0|^2}$. -/
theorem zeroControl_scalar_product_recovery {n : ℕ}
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (ha0 : ⟪ketZero n, U_A (ketZero n)⟫_ℂ ≠ 0) (hb0 : ⟪ketZero n, U_B (ketZero n)⟫_ℂ ≠ 0) :
    let A := U_A (ketZero n); let B := U_B (ketZero n)
    let a0 := ⟪ketZero n, A⟫_ℂ; let b0 := ⟪ketZero n, B⟫_ℂ
    let e := a0.re; let f := a0.im; let c := b0.re; let d := b0.im
    let g' := e * c + f * d; let h' := e * d - f * c
    let R := ancillaZProb (n + (n + n)) (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + (n + n)) (zeroControlCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    let I := ancillaZProb (n + (n + n))
        (zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + (n + n))
        (zeroControlImagCircuit U_A U_B (ketZero (1 + (n + (n + n)))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    ⟪B, A⟫_ℂ = (((g' * R + h' * I) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ) +
      Complex.I * (((g' * I - h' * R) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ) := by
  intro A B a0 b0 e f c d g' h' R I
  set w : ℂ := starRingEnd ℂ a0 * b0
  have hmul : ⟪B, A⟫_ℂ * w = ⟪B, A⟫_ℂ * starRingEnd ℂ a0 * b0 := (mul_assoc _ _ _).symm
  have hR : R = (⟪B, A⟫_ℂ * w).re := by rw [hmul]; exact zeroControl_real_diff U_A U_B
  have hI : I = (⟪B, A⟫_ℂ * w).im := by rw [hmul]; exact zeroControl_imag_diff U_A U_B
  have halg := complex_div_eq_re_im (z := ⟪B, A⟫_ℂ) (w := w)
    (mul_ne_zero (star_ne_zero.mpr ha0) hb0)
  rwa [show w.re = g' by simp [w, g', e, f, c, d, Complex.mul_re],
    show w.im = h' by simp [w, h', e, f, c, d, Complex.mul_im]; ring,
    show ‖w‖ ^ 2 = ‖a0‖ ^ 2 * ‖b0‖ ^ 2 by simp [w, mul_pow], ← hR, ← hI] at halg

end ZeroControlTest

section SourceErrataDisproofs

private lemma hsx_ketZero :
    (hadamardGate.trans (sGate.trans xGate)) (ketZero 1) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Complex.I • ket0 + ket1) := by
  rw [ketZero_one, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hadamardGate_ket0, map_smul, map_add, sGate_ket0, sGate_ket1, map_smul, map_add,
    xGate_ket0, map_smul, xGate_ket1, add_comm]

private lemma inner_ketZero_hsx :
    ⟪ketZero 1, (hadamardGate.trans (sGate.trans xGate)) (ketZero 1)⟫_ℂ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I := by
  rw [hsx_ketZero, ketZero_one, inner_smul_right, inner_add_right, inner_smul_right,
    inner_ket0_ket0, inner_ket0_ket1]; ring

private lemma inner_hsx_ketZero :
    ⟪(hadamardGate.trans (sGate.trans xGate)) (ketZero 1), ketZero 1⟫_ℂ =
      -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) := by
  rw [← inner_conj_symm, inner_ketZero_hsx]; simp

private lemma hsh_ketZero :
    (hadamardGate.trans (sGate.trans hadamardGate)) (ketZero 1) =
      (2 : ℂ)⁻¹ • ((1 + Complex.I) • ket0 + (1 - Complex.I) • ket1) := by
  rw [ketZero_one, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hadamardGate_ket0, map_smul, map_add, sGate_ket0, sGate_ket1, map_smul, map_add,
    hadamardGate_ket0, map_smul, hadamardGate_ket1]
  simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul, one_smul, inv_sqrt2_mul_self_c]
  rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      (2 : ℂ)⁻¹ * Complex.I by rw [mul_left_comm, inv_sqrt2_mul_self_c, mul_comm]]; abel

private lemma inner_ketZero_hsh :
    ⟪ketZero 1, (hadamardGate.trans (sGate.trans hadamardGate)) (ketZero 1)⟫_ℂ =
      (2 : ℂ)⁻¹ * (1 + Complex.I) := by
  rw [hsh_ketZero, ketZero_one, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_ket0_ket0, inner_ket0_ket1]; ring

private lemma inv_sqrt2_I_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))) Complex.I_ne_zero

private lemma inv_sqrt2_I_mul_self : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) *
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ := by
  rw [mul_mul_mul_comm, inv_sqrt2_mul_self_c, Complex.I_mul_I, mul_neg_one]

private lemma inv_sqrt2_I_mul_conj : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) *
    starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
  rw [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_neg,
    inv_sqrt2_I_mul_self, neg_neg]

private lemma inv_sqrt2_I_re : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I).re = 0 := by simp

private lemma inv_sqrt2_I_im : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I).im = (Real.sqrt 2)⁻¹ := by
  rw [Complex.mul_im, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

private lemma inv_sqrt2_I_norm_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I‖ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [norm_mul, Complex.norm_I, mul_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]

/-- **Erratum 1 Disproof (`main.tex:238, 240`)**: Eq. (6) middle writes $\langle B | 0 \rangle$
instead of $\langle 0 | B \rangle = b_0$, failing for $U_A = I, U_B = X S H$. -/
theorem oneControl_eq6_middle_refuted :
    ∃ (U_A U_B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1),
      ⟪ketZero 1, U_B (ketZero 1)⟫_ℂ ≠ 0 ∧
      ancillaZProb (1 + 1) (oneControlCircuit U_A U_B (ketZero (1 + (1 + 1))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false ≠
        1 / 2 + 1 / 2 *
          (⟪U_B (ketZero 1), U_A (ketZero 1)⟫_ℂ * ⟪U_B (ketZero 1), ketZero 1⟫_ℂ).re ∧
      ancillaZProb (1 + 1) (oneControlCircuit U_A U_B (ketZero (1 + (1 + 1))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true ≠
        1 / 2 - 1 / 2 *
          (⟪U_B (ketZero 1), U_A (ketZero 1)⟫_ℂ * ⟪U_B (ketZero 1), ketZero 1⟫_ℂ).re := by
  refine ⟨LinearIsometryEquiv.refl ℂ (QubitSpace 1), hadamardGate.trans (sGate.trans xGate),
    ?_, ?_, ?_⟩
  · rw [inner_ketZero_hsx]; exact inv_sqrt2_I_ne_zero
  · rw [oneControl_prob_false, LinearIsometryEquiv.coe_refl, id_eq, inner_hsx_ketZero,
      inner_ketZero_hsx, neg_mul, inv_sqrt2_I_mul_self, neg_neg, neg_mul_neg,
      inv_sqrt2_I_mul_self]; norm_num
  · rw [oneControl_prob_true, LinearIsometryEquiv.coe_refl, id_eq, inner_hsx_ketZero,
      inner_ketZero_hsx, neg_mul, inv_sqrt2_I_mul_self, neg_neg, neg_mul_neg,
      inv_sqrt2_I_mul_self]; norm_num

/-- **Erratum 2 Disproof (Eq. (11), `main.tex:300`)**: $R$ equals
$\mathrm{Re}(\langle B | A \rangle \overline{a_0} b_0)$, not
$\mathrm{Re}(\langle B | A \rangle a_0 b_0)$ ($U_A = X S H, U_B = I$). -/
theorem zeroControl_eq11_refuted :
    ∃ (U_A U_B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1),
      let A := U_A (ketZero 1); let B := U_B (ketZero 1)
      let a0 := ⟪ketZero 1, A⟫_ℂ; let b0 := ⟪ketZero 1, B⟫_ℂ
      a0 ≠ 0 ∧ b0 ≠ 0 ∧
        ancillaZProb (1 + (1 + 1)) (zeroControlCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
            ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
          ancillaZProb (1 + (1 + 1)) (zeroControlCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
            ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true ≠
          (⟪B, A⟫_ℂ * a0 * b0).re := by
  refine ⟨hadamardGate.trans (sGate.trans xGate), LinearIsometryEquiv.refl ℂ (QubitSpace 1),
    ?_, ?_, ?_⟩
  · rw [inner_ketZero_hsx]; exact inv_sqrt2_I_ne_zero
  · rw [LinearIsometryEquiv.coe_refl, id_eq, ketZero_one, inner_ket0_ket0]; exact one_ne_zero
  · rw [zeroControl_real_diff, LinearIsometryEquiv.coe_refl, id_eq, inner_ketZero_hsx,
      ketZero_one, inner_ket0_ket0, mul_one, inv_sqrt2_I_mul_conj, inv_sqrt2_I_mul_self]; norm_num

/-- **Erratum 2 Disproof (Eq. (12), `main.tex:304`)**: $I$ equals
$\mathrm{Im}(\langle B | A \rangle \overline{a_0} b_0)$, not
$\mathrm{Im}(\langle B | A \rangle a_0 b_0)$ ($U_A = H S H, U_B = I$). -/
theorem zeroControl_eq12_refuted :
    ∃ (U_A U_B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1),
      let A := U_A (ketZero 1); let B := U_B (ketZero 1)
      let a0 := ⟪ketZero 1, A⟫_ℂ; let b0 := ⟪ketZero 1, B⟫_ℂ
      a0 ≠ 0 ∧ b0 ≠ 0 ∧
        ancillaZProb (1 + (1 + 1)) (zeroControlImagCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
            ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
          ancillaZProb (1 + (1 + 1))
            (zeroControlImagCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
            ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true ≠
          (⟪B, A⟫_ℂ * a0 * b0).im := by
  refine ⟨hadamardGate.trans (sGate.trans hadamardGate),
    LinearIsometryEquiv.refl ℂ (QubitSpace 1), ?_, ?_, ?_⟩
  · rw [inner_ketZero_hsh]; intro h; have him := congr_arg Complex.im h; norm_num at him
  · rw [LinearIsometryEquiv.coe_refl, id_eq, ketZero_one, inner_ket0_ket0]; exact one_ne_zero
  · rw [zeroControl_imag_diff, LinearIsometryEquiv.coe_refl, id_eq, inner_ketZero_hsh,
      ketZero_one, inner_ket0_ket0, mul_one]; norm_num [Complex.mul_im]

/-- **Erratum 2 Disproof (Eqs. (14)–(15), `main.tex:320-328`)**: $g = e c - f d, h = e d + f c$
fails in Eq. (15) when $\mathrm{Im}(a_0) \ne 0$ and $b_0 \ne 0$ ($U_A = X S H, U_B = I$). -/
theorem zeroControl_eq15_refuted :
    ∃ (U_A U_B : QubitSpace 1 ≃ₗᵢ[ℂ] QubitSpace 1),
      let A := U_A (ketZero 1); let B := U_B (ketZero 1)
      let a0 := ⟪ketZero 1, A⟫_ℂ; let b0 := ⟪ketZero 1, B⟫_ℂ
      let e := a0.re; let f := a0.im; let c := b0.re; let d := b0.im
      let g := e * c - f * d; let h := e * d + f * c
      let R := ancillaZProb (1 + (1 + 1))
          (zeroControlCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
        ancillaZProb (1 + (1 + 1)) (zeroControlCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
      let I := ancillaZProb (1 + (1 + 1))
          (zeroControlImagCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
        ancillaZProb (1 + (1 + 1)) (zeroControlImagCircuit U_A U_B (ketZero (1 + (1 + (1 + 1)))))
          ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
      a0 ≠ 0 ∧ b0 ≠ 0 ∧
        ⟪B, A⟫_ℂ ≠ (((g * R + h * I) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ) +
          Complex.I * (((g * I - h * R) / (‖a0‖ ^ 2 * ‖b0‖ ^ 2) : ℝ) : ℂ) := by
  refine ⟨hadamardGate.trans (sGate.trans xGate), LinearIsometryEquiv.refl ℂ (QubitSpace 1),
    ?_, ?_, ?_⟩
  · rw [inner_ketZero_hsx]; exact inv_sqrt2_I_ne_zero
  · rw [LinearIsometryEquiv.coe_refl, id_eq, ketZero_one, inner_ket0_ket0]; exact one_ne_zero
  · rw [zeroControl_real_diff, zeroControl_imag_diff, LinearIsometryEquiv.coe_refl, id_eq,
      inner_ketZero_hsx, ketZero_one, inner_ket0_ket0, mul_one, norm_one, one_pow,
      inv_sqrt2_I_mul_conj, inv_sqrt2_I_re, inv_sqrt2_I_im, inv_sqrt2_I_norm_sq,
      Complex.one_re, Complex.one_im, show ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ by norm_num,
      show ((2 : ℂ)⁻¹).im = 0 by norm_num]
    intro h; have him := congr_arg Complex.im h; rw [inv_sqrt2_I_im] at him
    simp at him; linarith [show (0 : ℝ) < (Real.sqrt 2)⁻¹ by positivity,
      show (0 : ℝ) < Real.sqrt 2 by positivity]

end SourceErrataDisproofs

section ArbitraryBitstringProjection

/-- Bitstring involution XORing each coordinate with the fixed mask `s : Fin n → Bool`. -/
def xorMaskEquiv {n : ℕ} (s : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x i := xor (x i) (s i)
  invFun x i := xor (x i) (s i)
  left_inv x := by ext i; dsimp only; cases x i <;> cases s i <;> rfl
  right_inv x := by ext i; dsimp only; cases x i <;> cases s i <;> rfl

/-- Definitional expansion of `xorMaskEquiv`. -/
lemma xorMaskEquiv_def {n : ℕ} (s : Fin n → Bool) :
    xorMaskEquiv s = ⟨fun x i ↦ xor (x i) (s i), fun x i ↦ xor (x i) (s i),
      fun x ↦ by ext i; dsimp only; cases x i <;> cases s i <;> rfl,
      fun x ↦ by ext i; dsimp only; cases x i <;> cases s i <;> rfl⟩ := by
  unfold xorMaskEquiv; rfl

/-- Pointwise evaluation of `xorMaskEquiv s`. -/
@[simp] lemma xorMaskEquiv_apply {n : ℕ} (s x : Fin n → Bool) (i : Fin n) :
    xorMaskEquiv s x i = xor (x i) (s i) := by unfold xorMaskEquiv; rfl

/-- `xorMaskEquiv s` is self-inverse. -/
@[simp] lemma xorMaskEquiv_symm {n : ℕ} (s : Fin n → Bool) :
    (xorMaskEquiv s).symm = xorMaskEquiv s := by unfold xorMaskEquiv; rfl

/-- Unitary Pauli-$X$ mask operator on `QubitSpace n` mapping
$|x\rangle \mapsto |x \oplus s\rangle$. -/
noncomputable def xorMaskOp {n : ℕ} (s : Fin n → Bool) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (xorMaskEquiv s)

/-- Definitional expansion of `xorMaskOp`. -/
lemma xorMaskOp_def {n : ℕ} (s : Fin n → Bool) :
    xorMaskOp s = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (xorMaskEquiv s) := by
  unfold xorMaskOp; rfl

/-- Action of `xorMaskOp s` on a computational basis ket `ket x`. -/
@[simp] lemma xorMaskOp_ket {n : ℕ} (s x : Fin n → Bool) :
    xorMaskOp s (ket x) = ket (fun i ↦ xor (x i) (s i)) := by
  rw [xorMaskOp_def, ket_def, EuclideanSpace.piLpCongrLeft_single, ← ket_def]; rfl

/-- Applying `xorMaskOp s` to `ketZero n` produces `ket s`. -/
@[simp] lemma xorMaskOp_ketZero {n : ℕ} (s : Fin n → Bool) : xorMaskOp s (ketZero n) = ket s := by
  rw [ketZero_def, xorMaskOp_ket]; congr 1; ext i; simp

/-- Index of the ancilla qubit in `QubitSpace (1 + (n + n))`. -/
def ancillaIdx (n : ℕ) : Fin (1 + (n + n)) := Fin.castAdd (n + n) 0

/-- Definitional expansion of `ancillaIdx`. -/
lemma ancillaIdx_def (n : ℕ) : ancillaIdx n = Fin.castAdd (n + n) 0 := by unfold ancillaIdx; rfl

/-- Index of qubit `k : Fin n` of the first $n$-qubit register in `QubitSpace (1 + (n + n))`. -/
def firstRegIdx (n : ℕ) (k : Fin n) : Fin (1 + (n + n)) := Fin.natAdd 1 (Fin.castAdd n k)

/-- Definitional expansion of `firstRegIdx`. -/
lemma firstRegIdx_def (n : ℕ) (k : Fin n) :
    firstRegIdx n k = Fin.natAdd 1 (Fin.castAdd n k) := by unfold firstRegIdx; rfl

/-- The ancilla qubit is distinct from every qubit of the first $n$-qubit register. -/
lemma ancillaIdx_ne_firstRegIdx (n : ℕ) (k : Fin n) : ancillaIdx n ≠ firstRegIdx n k := fun h ↦ by
  have hv := congr_arg Fin.val h; simp [ancillaIdx_def, firstRegIdx_def] at hv; omega

/-- Composition over `((List.finRange n).filter (fun k ↦ s k))` of $0$-controlled NOT gates
`QuantumInformation.zeroCnotOp` (`main.tex:351`, `fig:one-control-arbitrary-projection`). -/
noncomputable def zeroCnotBitMaskCircuit (n : ℕ) (s : Fin n → Bool) :
    QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)) :=
  ((List.finRange n).filter (fun k ↦ s k)).foldl
    (fun U k ↦ U.trans (zeroCnotOp (ancillaIdx_ne_firstRegIdx n k)))
    (LinearIsometryEquiv.refl ℂ (QubitSpace (1 + (n + n))))

/-- Definitional expansion of `zeroCnotBitMaskCircuit`. -/
lemma zeroCnotBitMaskCircuit_def (n : ℕ) (s : Fin n → Bool) :
    zeroCnotBitMaskCircuit n s = ((List.finRange n).filter (fun k ↦ s k)).foldl
      (fun U k ↦ U.trans (zeroCnotOp (ancillaIdx_ne_firstRegIdx n k)))
      (LinearIsometryEquiv.refl ℂ (QubitSpace (1 + (n + n)))) := by
  unfold zeroCnotBitMaskCircuit; rfl

private lemma bitFlip_firstRegIdx_append {n : ℕ} (a : Fin 1 → Bool) (x y : Fin n → Bool)
    (k : Fin n) :
    bitFlip (firstRegIdx n k) (Fin.append a (Fin.append x y)) =
      Fin.append a (Fin.append (Function.update x k (!x k)) y) := by
  ext j; rw [bitFlip_eval]; refine Fin.addCases (fun i ↦ ?_) (fun m ↦ ?_) j
  · have hne : Fin.castAdd (n + n) i ≠ firstRegIdx n k := fun h ↦ by
      have hv := congr_arg Fin.val h; simp [firstRegIdx_def] at hv; omega
    simp [hne, Fin.append_left]
  · refine Fin.addCases (fun m₁ ↦ ?_) (fun m₂ ↦ ?_) m
    · by_cases hm : m₁ = k
      · subst hm; simp [firstRegIdx_def, Fin.append_right, Fin.append_left]
      · have hne : Fin.natAdd 1 (Fin.castAdd n m₁) ≠ firstRegIdx n k := fun h ↦ by
          simp only [firstRegIdx_def, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] at h
          exact hm (Fin.ext (by omega))
        simp [hne, Fin.append_right, Fin.append_left, Function.update_of_ne hm]
    · have hne : Fin.natAdd 1 (Fin.natAdd n m₂) ≠ firstRegIdx n k := fun h ↦ by
        simp only [firstRegIdx_def, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] at h; omega
      simp only [hne, ↓reduceIte, Fin.append_right]

private lemma foldl_trans_zeroCnotOp_ket (n : ℕ) (ks : List (Fin n)) (hnd : ks.Nodup)
    (U : QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)))
    (a : Fin 1 → Bool) (x y : Fin n → Bool) :
    (ks.foldl (fun V k ↦ V.trans (zeroCnotOp (ancillaIdx_ne_firstRegIdx n k))) U)
        (U.symm (ket (Fin.append a (Fin.append x y)))) =
      if a 0 then ket (Fin.append a (Fin.append x y))
      else ket (Fin.append a (Fin.append (fun i ↦ if i ∈ ks then !x i else x i) y)) := by
  induction ks generalizing U x with
  | nil => simp [LinearIsometryEquiv.apply_symm_apply]
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd; rcases hnd with ⟨hk_not, hks⟩; simp only [List.foldl_cons]
    have hanc : (Fin.append a (Fin.append x y)) (ancillaIdx n) = a 0 := by
      simp [ancillaIdx_def, Fin.append_left]
    cases ha : a 0
    · have hsub : (U.trans (zeroCnotOp (ancillaIdx_ne_firstRegIdx n k))).symm
          (ket (Fin.append a (Fin.append (Function.update x k (!x k)) y))) =
          U.symm (ket (Fin.append a (Fin.append x y))) := by
        apply (U.trans (zeroCnotOp (ancillaIdx_ne_firstRegIdx n k))).injective
        simp [zeroCnotOp_ket, hanc, ha, bitFlip_firstRegIdx_append]
      rw [← hsub, ih hks _ (Function.update x k (!x k))]
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      congr 3; ext i; by_cases hik : i = k <;> simp [hik, hk_not]
    · have hsub : (U.trans (zeroCnotOp (ancillaIdx_ne_firstRegIdx n k))).symm
          (ket (Fin.append a (Fin.append x y))) =
          U.symm (ket (Fin.append a (Fin.append x y))) := by
        apply (U.trans (zeroCnotOp (ancillaIdx_ne_firstRegIdx n k))).injective
        simp [zeroCnotOp_ket, hanc, ha]
      rw [← hsub, ih hks _ x]; simp [ha]

/-- `zeroCnotBitMaskCircuit n s` equals `ctrl0 (onLeft (xorMaskOp s))`. -/
theorem zeroCnotBitMaskCircuit_eq_ctrl0_xorMask (n : ℕ) (s : Fin n → Bool) :
    zeroCnotBitMaskCircuit n s = ctrl0 (onLeft (xorMaskOp s)) := by
  refine linearIsometryEquiv_eq_of_ket fun z ↦ ?_
  obtain ⟨⟨a, w⟩, rfl⟩ := (splitFinAdd 1 (n + n)).symm.surjective z
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitFinAdd n n).symm.surjective w
  rw [splitFinAdd_symm_apply, splitFinAdd_symm_apply, zeroCnotBitMaskCircuit_def]
  have hfold := foldl_trans_zeroCnotOp_ket n ((List.finRange n).filter (fun k ↦ s k))
    ((List.nodup_finRange n).filter _) (LinearIsometryEquiv.refl ℂ (QubitSpace (1 + (n + n))))
    a x y
  rw [show (LinearIsometryEquiv.refl ℂ (QubitSpace (1 + (n + n)))).symm =
      LinearIsometryEquiv.refl ℂ _ from rfl, LinearIsometryEquiv.coe_refl, id_eq] at hfold
  rw [hfold]
  rcases (by cases h0 : a 0 <;> [left; right] <;> ext i <;> fin_cases i <;> exact h0 :
      a = ![false] ∨ a = ![true]) with rfl | rfl
  · simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
    conv_rhs => rw [← tensorQubit_ket, ← tensorQubit_ket, ← ket0_def]
    rw [ctrl0_tensorQubit_ket0, onLeft_tensorQubit, xorMaskOp_ket, ket0_def, tensorQubit_ket,
      tensorQubit_ket]; congr 3; ext i
    by_cases hsi : s i = true <;> simp [hsi]
  · simp only [Matrix.cons_val_zero, ↓reduceIte]
    conv_rhs => rw [← tensorQubit_ket, ← tensorQubit_ket, ← ket1_def]
    rw [ctrl0_tensorQubit_ket1, ket1_def, tensorQubit_ket, tensorQubit_ket]

/-- Applying `zeroCnotBitMaskCircuit n s` to `|0⟩ ⊗ |0⟩^{\otimes n} ⊗ φ` prepares `|s⟩`. -/
lemma zeroCnotBitMaskCircuit_ket_ketZero {n : ℕ} (s : Fin n → Bool) (φ : QubitSpace n) :
    zeroCnotBitMaskCircuit n s (tensorQubit ket0 (tensorQubit (ketZero n) φ)) =
      tensorQubit ket0 (tensorQubit (ket s) φ) := by
  rw [zeroCnotBitMaskCircuit_eq_ctrl0_xorMask, ctrl0_tensorQubit_ket0, onLeft_tensorQubit,
    xorMaskOp_ketZero]

/-- Arbitrary-bitstring projected one-control test circuit
(`fig:one-control-arbitrary-projection`, `main.tex:336-352`) projecting $B$ onto $|s\rangle$. -/
noncomputable def oneControlProjCircuit {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)) :=
  (onLeft hadamardGate).trans ((zeroCnotBitMaskCircuit n s).trans ((ctrl1 (onLeft U_A)).trans
    ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate)))))

/-- Definitional expansion of `oneControlProjCircuit`. -/
lemma oneControlProjCircuit_def {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlProjCircuit s U_A U_B = (onLeft hadamardGate).trans
      ((zeroCnotBitMaskCircuit n s).trans ((ctrl1 (onLeft U_A)).trans
        ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate))))) := by
  unfold oneControlProjCircuit; rfl

/-- Imaginary-part arbitrary-bitstring projected one-control test circuit. -/
noncomputable def oneControlProjImagCircuit {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (1 + (n + n)) ≃ₗᵢ[ℂ] QubitSpace (1 + (n + n)) :=
  (onLeft hadamardGate).trans ((onLeft sDagGate).trans
    ((zeroCnotBitMaskCircuit n s).trans ((ctrl1 (onLeft U_A)).trans
      ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans (onLeft hadamardGate))))))

/-- Definitional expansion of `oneControlProjImagCircuit`. -/
lemma oneControlProjImagCircuit_def {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlProjImagCircuit s U_A U_B = (onLeft hadamardGate).trans ((onLeft sDagGate).trans
      ((zeroCnotBitMaskCircuit n s).trans ((ctrl1 (onLeft U_A)).trans
        ((onRight (m := 1) (onRight U_B)).trans ((cswap12 n).trans
          (onLeft hadamardGate)))))) := by unfold oneControlProjImagCircuit; rfl

/-- `oneControlProjCircuit` as Hadamard interference of `|s⟩ ⊗ B` and `B ⊗ A`. -/
lemma oneControlProj_eq_hadamard_interference {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlProjCircuit s U_A U_B (ketZero (1 + (n + n))) =
      onLeft hadamardGate (interferenceState (tensorQubit (ket s) (U_B (ketZero n)))
        (tensorQubit (U_B (ketZero n)) (U_A (ketZero n)))) := by
  rw [oneControlProjCircuit_def]; simp only [LinearIsometryEquiv.trans_apply]
  rw [ketZero_oneControl_eq, onLeft_tensorQubit, hadamardGate_ket0, tensorQubit_smul_left,
    tensorQubit_add_left, interferenceState_def]
  simp only [map_smul, map_add, zeroCnotBitMaskCircuit_eq_ctrl0_xorMask, ctrl0_tensorQubit_ket0,
    ctrl0_tensorQubit_ket1, xorMaskOp_ketZero, ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1,
    onLeft_tensorQubit, onRight_tensorQubit, cswap12_tensorQubit_ket0, cswap12_tensorQubit_ket1]

/-- `oneControlProjImagCircuit` as imaginary Hadamard interference of `|s⟩ ⊗ B` and `B ⊗ A`. -/
lemma oneControlProjImag_eq_hadamard_interference {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    oneControlProjImagCircuit s U_A U_B (ketZero (1 + (n + n))) =
      onLeft hadamardGate (interferenceState (tensorQubit (ket s) (U_B (ketZero n)))
        ((-Complex.I) • tensorQubit (U_B (ketZero n)) (U_A (ketZero n)))) := by
  rw [oneControlProjImagCircuit_def]; simp only [LinearIsometryEquiv.trans_apply]
  rw [ketZero_oneControl_eq, inv_sqrt2_smul_ket0_add_imag_ket1, interferenceState_def]
  simp only [map_smul, map_add, zeroCnotBitMaskCircuit_eq_ctrl0_xorMask, ctrl0_tensorQubit_ket0,
    ctrl0_tensorQubit_ket1, xorMaskOp_ketZero, ctrl1_tensorQubit_ket0, ctrl1_tensorQubit_ket1,
    onLeft_tensorQubit, onRight_tensorQubit, cswap12_tensorQubit_ket0, cswap12_tensorQubit_ket1,
    tensorQubit_smul_right]

/-- Real-part difference for the projected one-control test (`main.tex:351`):
$p_{\Re}(0) - p_{\Re}(1) = \mathrm{Re}(\langle B | A \rangle b_s)$
where $b_s = \langle s | B \rangle$. -/
theorem oneControlProj_real_diff {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n) (oneControlProjCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + n) (oneControlProjCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ * ⟪ket s, U_B (ketZero n)⟫_ℂ).re := by
  simp only [oneControlProj_eq_hadamard_interference]
  rw [interference_prob_diff
    (isNormalizedState_tensorQubit (isNormalizedState_ket s) (isNorm_U U_B))
    (isNormalizedState_tensorQubit (isNorm_U U_B) (isNorm_U U_A)), inner_tensorQubit,
    mul_comm ⟪ket s, U_B (ketZero n)⟫_ℂ]

/-- Imaginary-part difference for the projected one-control test:
$p_{\Im}(0) - p_{\Im}(1) = \mathrm{Im}(\langle B | A \rangle b_s)$
where $b_s = \langle s | B \rangle$. -/
theorem oneControlProj_imag_diff {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    ancillaZProb (n + n) (oneControlProjImagCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + n) (oneControlProjImagCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true =
      (⟪U_B (ketZero n), U_A (ketZero n)⟫_ℂ * ⟪ket s, U_B (ketZero n)⟫_ℂ).im := by
  simp only [oneControlProjImag_eq_hadamard_interference]
  rw [interference_prob_imag_diff
    (isNormalizedState_tensorQubit (isNormalizedState_ket s) (isNorm_U U_B))
    (isNormalizedState_tensorQubit (isNorm_U U_B) (isNorm_U U_A)), inner_tensorQubit,
    mul_comm ⟪ket s, U_B (ketZero n)⟫_ℂ]

/-- Classical scalar-product recovery for the projected one-control test
(`main.tex:275, 336-352`): for $b_s = \langle s | B \rangle = c + i d \ne 0$,
$\langle B | A \rangle = \frac{c R + d I}{|b_s|^2} + i \frac{c I - d R}{|b_s|^2}$. -/
theorem oneControlProj_scalar_product_recovery {n : ℕ} (s : Fin n → Bool)
    (U_A U_B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (hbs : ⟪ket s, U_B (ketZero n)⟫_ℂ ≠ 0) :
    let A := U_A (ketZero n); let B := U_B (ketZero n); let b_s := ⟪ket s, B⟫_ℂ
    let c := b_s.re; let d := b_s.im
    let R := ancillaZProb (n + n) (oneControlProjCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + n) (oneControlProjCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    let I := ancillaZProb (n + n) (oneControlProjImagCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) false -
      ancillaZProb (n + n) (oneControlProjImagCircuit s U_A U_B (ketZero (1 + (n + n))))
        ((isNormalizedState_ketZero _).map_linearIsometryEquiv _) true
    ⟪B, A⟫_ℂ = (((c * R + d * I) / ‖b_s‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * (((c * I - d * R) / ‖b_s‖ ^ 2 : ℝ) : ℂ) := by
  intro A B b_s c d R I
  rw [show R = (⟪B, A⟫_ℂ * b_s).re from oneControlProj_real_diff s U_A U_B,
    show I = (⟪B, A⟫_ℂ * b_s).im from oneControlProj_imag_diff s U_A U_B]
  exact complex_div_eq_re_im hbs

/-- Every normalized $n$-qubit state $B$ has some basis bitstring $s$ with
$\langle s | B \rangle \ne 0$ (`main.tex:275, 336-352`). -/
theorem exists_bitstring_inner_ne_zero {n : ℕ} {B : QubitSpace n} (hB : IsNormalizedState B) :
    ∃ s : Fin n → Bool, ⟪ket s, B⟫_ℂ ≠ 0 := by
  by_contra h; push Not at h
  exact hB.ne_zero (by ext s; simpa [inner_ket_left] using h s)

end ArbitraryBitstringProjection

end Papers.arxiv_2411_19072

end
