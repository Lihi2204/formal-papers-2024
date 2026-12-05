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

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2411_19072.SingleQubitGates
public import Papers.arxiv_2411_19072.BipartiteRegisters

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Projective Ancilla Z-Measurements, Computational-Basis Measurements, and Interference

This module formalizes Born-rule $Z$-measurements on the ancilla qubit (`ancillaZMeas`,
`ancillaZProb`), computational-basis projective measurements on `QubitSpace n` (`compBasisMeas`,
`compBasisProb`), the interference-probability identity for states of the form
$\frac{1}{\sqrt{2}}(|0\rangle\otimes\phi_0 + |1\rangle\otimes\phi_1)$ followed by $H_0$, and the
general Hilbert-space tensor operators on `QubitSpace 1 ⊗[ℂ] H` for the Hadamard test of
arXiv:2411.19072v1 (`main.tex`).

## Main declarations

- `Papers.arxiv_2411_19072.ancillaZProj`, `Papers.arxiv_2411_19072.ancillaZMeas`,
  `Papers.arxiv_2411_19072.ancillaZMeas_isProjective`, `Papers.arxiv_2411_19072.ancillaZProb`,
  `Papers.arxiv_2411_19072.ancillaZProb_eq_norm_sq`: Born-rule projective measurement of the
  first (ancilla) qubit in the computational $Z$ basis on `QubitSpace (1 + m)`.
- `Papers.arxiv_2411_19072.compBasisProj`, `Papers.arxiv_2411_19072.compBasisMeas`,
  `Papers.arxiv_2411_19072.compBasisProb`: full $n$-qubit computational-basis projective
  measurement for the vacuum test (`main.tex:142-151`).
- `Papers.arxiv_2411_19072.interferenceState`,
  `Papers.arxiv_2411_19072.interference_prob_false`,
  `Papers.arxiv_2411_19072.interference_prob_true`,
  `Papers.arxiv_2411_19072.interference_prob_diff`,
  `Papers.arxiv_2411_19072.interference_prob_imag_diff`: exact Born probabilities
  $p(0), p(1), p(0) - p(1)$ after Hadamard interference.
- `Papers.arxiv_2411_19072.hadamardOnTensor`, `Papers.arxiv_2411_19072.sDagOnTensor`,
  `Papers.arxiv_2411_19072.ctrlTensor`, `Papers.arxiv_2411_19072.ancillaZProbTensor`,
  `Papers.arxiv_2411_19072.ancillaZMeasTensor`,
  `Papers.arxiv_2411_19072.ancillaZProbTensor_eq_bornPMF`,
  `Papers.arxiv_2411_19072.hadamardTensor_interference_prob_false`,
  `Papers.arxiv_2411_19072.hadamardTensor_interference_prob_true`,
  `Papers.arxiv_2411_19072.hadamardTensor_interference_prob_diff`,
  `Papers.arxiv_2411_19072.hadamardTensor_interference_prob_imag_diff`: general Hilbert-space
  lifting and Born-rule bridge for the Hadamard test (`main.tex:157-185`).

## Source correspondence

- `main.tex` (`arXiv:2411.19072v1`):
  - Ancilla $Z$-measurements (`main.tex:130-135, 171-185, 234-251, 298-305`): `ancillaZMeas`,
    `ancillaZProb`, `interference_prob_diff`, `interference_prob_imag_diff`
  - Computational-basis measurement (`main.tex:142`): `compBasisMeas`, `compBasisProb`

## Formalization Notes

None in this measurement module.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace TensorProduct ComplexOrder

section QubitMeasurements

private lemma isStarProjection_diagBasisOp_indicator {k : ℕ} (p : (Fin k → Bool) → Bool) :
    IsStarProjection (diagBasisOp fun z ↦ if p z then (1 : ℝ) else 0) := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, isSymmetric_diagBasisOp _⟩
  rw [IsIdempotentElem, Module.End.mul_eq_comp, diagBasisOp_comp]
  congr 1
  ext z
  by_cases hp : p z <;> simp [hp]

/-- Orthogonal projection onto the ancilla-$|b\rangle$ subspace of `QubitSpace (1 + m)`. -/
noncomputable def ancillaZProj (m : ℕ) (b : Bool) :
    QubitSpace (1 + m) →ₗ[ℂ] QubitSpace (1 + m) :=
  diagBasisOp (fun z : Fin (1 + m) → Bool ↦ if (splitFinAdd 1 m z).1 0 == b then 1 else 0)

/-- Coordinate evaluation of `ancillaZProj m b`. -/
@[simp] lemma ancillaZProj_apply (m : ℕ) (b : Bool) (ψ : QubitSpace (1 + m))
    (z : Fin (1 + m) → Bool) :
    (ancillaZProj m b ψ).ofLp z =
      if (splitFinAdd 1 m z).1 0 == b then ψ.ofLp z else 0 := by
  unfold ancillaZProj
  simp only [diagBasisOp_apply]
  split_ifs <;> simp

/-- Action of `ancillaZProj m false` on `tensorQubit ket0 α + tensorQubit ket1 β`. -/
@[simp] lemma ancillaZProj_false_ket0_add_ket1 {m : ℕ} (α β : QubitSpace m) :
    ancillaZProj m false (tensorQubit ket0 α + tensorQubit ket1 β) = tensorQubit ket0 α := by
  ext z
  obtain ⟨⟨a, y⟩, rfl⟩ := (splitFinAdd 1 m).symm.surjective z
  simp only [splitFinAdd_symm_apply, ancillaZProj_apply, splitFinAdd_append, PiLp.add_apply,
    tensorQubit_append]
  cases ha : a 0
  · have h_eq : a = ![false] := by ext i; fin_cases i; exact ha
    simp [h_eq, ket1_def]
  · have h_eq : a = ![true] := by ext i; fin_cases i; exact ha
    simp [h_eq, ket0_def]

/-- Action of `ancillaZProj m true` on `tensorQubit ket0 α + tensorQubit ket1 β`. -/
@[simp] lemma ancillaZProj_true_ket0_add_ket1 {m : ℕ} (α β : QubitSpace m) :
    ancillaZProj m true (tensorQubit ket0 α + tensorQubit ket1 β) = tensorQubit ket1 β := by
  ext z
  obtain ⟨⟨a, y⟩, rfl⟩ := (splitFinAdd 1 m).symm.surjective z
  simp only [splitFinAdd_symm_apply, ancillaZProj_apply, splitFinAdd_append, PiLp.add_apply,
    tensorQubit_append]
  cases ha : a 0
  · have h_eq : a = ![false] := by ext i; fin_cases i; exact ha
    simp [h_eq, ket1_def]
  · have h_eq : a = ![true] := by ext i; fin_cases i; exact ha
    simp [h_eq, ket0_def]

/-- Projective measurement family on `QubitSpace (1 + m)` measuring the ancilla qubit in the
$Z$ basis. -/
noncomputable def ancillaZMeas (m : ℕ) :
    Bool →₀ (QubitSpace (1 + m) →ₗ[ℂ] QubitSpace (1 + m)) :=
  Finsupp.equivFunOnFinite.symm (ancillaZProj m)

/-- Evaluation of `ancillaZMeas m` at outcome `b : Bool`. -/
@[simp] lemma ancillaZMeas_apply (m : ℕ) (b : Bool) :
    ancillaZMeas m b = ancillaZProj m b := by
  unfold ancillaZMeas; rfl

/-- `ancillaZMeas m` is a projective measurement on `QubitSpace (1 + m)`. -/
lemma ancillaZMeas_isProjective (m : ℕ) : IsProjectiveMeasurement (ancillaZMeas m) := by
  rw [isProjectiveMeasurement_iff]
  refine ⟨fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_, ?_⟩
  · simpa [ancillaZMeas_apply, ancillaZProj] using
      isStarProjection_diagBasisOp_indicator (k := 1 + m) (fun z ↦ (splitFinAdd 1 m z).1 0 == b)
  · simp only [ancillaZMeas_apply]
    unfold ancillaZProj
    rw [Module.End.mul_eq_comp, diagBasisOp_comp, ← diagBasisOp_zero (n := 1 + m)]
    congr 1
    ext z
    cases (splitFinAdd 1 m z).1 0 <;> cases b₁ <;> cases b₂ <;> simp_all
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    simp only [ancillaZMeas_apply]
    unfold ancillaZProj
    rw [← diagBasisOp_add]
    change _ = LinearMap.id
    rw [← diagBasisOp_one (n := 1 + m)]
    congr 1
    ext z
    cases h : (splitFinAdd 1 m z).1 0 <;> simp [h]

/-- Born-rule probability of obtaining ancilla outcome `b : Bool` when measuring normalized state
`ψ : QubitSpace (1 + m)`. -/
noncomputable def ancillaZProb (m : ℕ) (ψ : QubitSpace (1 + m))
    (hψ : IsNormalizedState ψ) (b : Bool) : ℝ :=
  ((isDensityOperator_rankOne hψ.norm_eq_one).bornPMF (ancillaZMeas_isProjective m) b).toReal

/-- Born-rule probability `ancillaZProb m ψ hψ b` equals `‖ancillaZProj m b ψ‖ ^ 2`. -/
lemma ancillaZProb_eq_norm_sq {m : ℕ} (ψ : QubitSpace (1 + m)) (hψ : IsNormalizedState ψ)
    (b : Bool) :
    ancillaZProb m ψ hψ b = ‖ancillaZProj m b ψ‖ ^ 2 := by
  unfold ancillaZProb
  rw [toReal_bornPMF_apply, bornFinsupp_apply, LinearMap.trace_mul_comm, trace_mul_rankOne_self,
    (ancillaZMeas_isProjective m).inner_apply_eq_norm_sq b ψ]
  norm_cast

/-- Orthogonal projection onto computational basis state $|x\rangle$ in `QubitSpace n`. -/
noncomputable def compBasisProj (n : ℕ) (x : Fin n → Bool) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun y : Fin n → Bool ↦ if y = x then 1 else 0)

/-- Coordinate evaluation of `compBasisProj n x`. -/
@[simp] lemma compBasisProj_apply {n : ℕ} (x : Fin n → Bool) (ψ : QubitSpace n)
    (y : Fin n → Bool) :
    (compBasisProj n x ψ).ofLp y = if y = x then ψ.ofLp x else 0 := by
  unfold compBasisProj
  simp only [diagBasisOp_apply]
  split_ifs with hy
  · subst hy; simp
  · simp

/-- Norm squared of `compBasisProj n x ψ` equals `‖ψ.ofLp x‖ ^ 2`. -/
@[simp] lemma norm_sq_compBasisProj {n : ℕ} (x : Fin n → Bool) (ψ : QubitSpace n) :
    ‖compBasisProj n x ψ‖ ^ 2 = ‖ψ.ofLp x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [compBasisProj_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

/-- Full computational-basis projective measurement on `QubitSpace n`. -/
noncomputable def compBasisMeas (n : ℕ) :
    (Fin n → Bool) →₀ (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  Finsupp.equivFunOnFinite.symm (compBasisProj n)

/-- Evaluation of `compBasisMeas n` at outcome `x : Fin n → Bool`. -/
@[simp] lemma compBasisMeas_apply (n : ℕ) (x : Fin n → Bool) :
    compBasisMeas n x = compBasisProj n x := by
  unfold compBasisMeas; rfl

/-- `compBasisMeas n` is a projective measurement on `QubitSpace n`. -/
lemma compBasisMeas_isProjective (n : ℕ) : IsProjectiveMeasurement (compBasisMeas n) := by
  rw [isProjectiveMeasurement_iff]
  refine ⟨fun x ↦ ?_, fun x₁ x₂ hne ↦ ?_, ?_⟩
  · classical
    simpa [compBasisMeas_apply, compBasisProj] using
      isStarProjection_diagBasisOp_indicator (k := n) (fun y ↦ decide (y = x))
  · simp only [compBasisMeas_apply]
    unfold compBasisProj
    rw [Module.End.mul_eq_comp, diagBasisOp_comp, ← diagBasisOp_zero (n := n)]
    congr 1
    ext y
    by_cases h1 : y = x₁ <;> by_cases h2 : y = x₂ <;> simp_all
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [compBasisMeas_apply]
    unfold compBasisProj
    have hsum : (∑ x : Fin n → Bool, diagBasisOp (fun y ↦ if y = x then (1 : ℝ) else 0)) =
        diagBasisOp (∑ x : Fin n → Bool, fun y ↦ if y = x then (1 : ℝ) else 0) :=
      (_root_.map_sum (diagBasisAlgHom n) (fun x y ↦ if y = x then (1 : ℝ) else 0)
        Finset.univ).symm
    rw [hsum]
    change _ = LinearMap.id
    rw [← diagBasisOp_one (n := n)]
    congr 1
    ext y
    simp

/-- Born-rule probability of observing computational-basis bitstring `x` upon measuring normalized
state `ψ : QubitSpace n`. -/
noncomputable def compBasisProb (n : ℕ) (ψ : QubitSpace n)
    (hψ : IsNormalizedState ψ) (x : Fin n → Bool) : ℝ :=
  ((isDensityOperator_rankOne hψ.norm_eq_one).bornPMF (compBasisMeas_isProjective n) x).toReal

/-- Born-rule probability `compBasisProb n ψ hψ x` equals `‖ψ.ofLp x‖ ^ 2`. -/
lemma compBasisProb_eq_norm_sq {n : ℕ} (ψ : QubitSpace n) (hψ : IsNormalizedState ψ)
    (x : Fin n → Bool) :
    compBasisProb n ψ hψ x = ‖ψ.ofLp x‖ ^ 2 := by
  unfold compBasisProb
  rw [toReal_bornPMF_apply, bornFinsupp_apply, LinearMap.trace_mul_comm, trace_mul_rankOne_self,
    (compBasisMeas_isProjective n).inner_apply_eq_norm_sq x ψ]
  norm_cast
  simp

/-- Born-rule probability `compBasisProb n ψ hψ x` equals `‖⟪ket x, ψ⟫_ℂ‖ ^ 2`. -/
lemma compBasisProb_eq_norm_inner_ket {n : ℕ} (ψ : QubitSpace n) (hψ : IsNormalizedState ψ)
    (x : Fin n → Bool) :
    compBasisProb n ψ hψ x = ‖⟪ket x, ψ⟫_ℂ‖ ^ 2 := by
  rw [compBasisProb_eq_norm_sq, inner_ket_left]

end QubitMeasurements

section InterferenceCalculus

/-- Bipartite interference state $\frac{1}{\sqrt{2}}(|0\rangle\otimes\phi_0 +
|1\rangle\otimes\phi_1) \in \mathrm{QubitSpace}(1 + m)$. -/
noncomputable def interferenceState {m : ℕ} (φ₀ φ₁ : QubitSpace m) : QubitSpace (1 + m) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tensorQubit ket0 φ₀ + tensorQubit ket1 φ₁)

/-- Definitional expansion of `interferenceState`. -/
lemma interferenceState_def {m : ℕ} (φ₀ φ₁ : QubitSpace m) :
    interferenceState φ₀ φ₁ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tensorQubit ket0 φ₀ + tensorQubit ket1 φ₁) := by
  unfold interferenceState; rfl

private lemma inv_sqrt2_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Norm squared of `interferenceState φ₀ φ₁` when `φ₀, φ₁` are normalized. -/
lemma isNormalizedState_interferenceState {m : ℕ} {φ₀ φ₁ : QubitSpace m}
    (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    IsNormalizedState (interferenceState φ₀ φ₁) := by
  have hsq : ‖interferenceState φ₀ φ₁‖ ^ 2 = 1 := by
    unfold interferenceState
    rw [norm_smul, mul_pow]
    have hnorm_sum : ‖tensorQubit ket0 φ₀ + tensorQubit ket1 φ₁‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ) (tensorQubit ket0 φ₀) (tensorQubit ket1 φ₁)]
      simp [h₀.norm_eq_one, h₁.norm_eq_one]
      norm_num
    have hinv_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]
    rw [hnorm_sum, hinv_sq]
    norm_num
  rw [isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Applying `onLeft hadamardGate` to `interferenceState φ₀ φ₁` produces
$\frac{1}{2}(|0\rangle\otimes(\phi_0 + \phi_1) + |1\rangle\otimes(\phi_0 - \phi_1))$. -/
lemma onLeft_hadamard_interferenceState {m : ℕ} (φ₀ φ₁ : QubitSpace m) :
    onLeft hadamardGate (interferenceState φ₀ φ₁) =
      (2 : ℂ)⁻¹ • (tensorQubit ket0 (φ₀ + φ₁) + tensorQubit ket1 (φ₀ - φ₁)) := by
  unfold interferenceState
  rw [map_smul, map_add, onLeft_tensorQubit, onLeft_tensorQubit, hadamardGate_ket0,
    hadamardGate_ket1, tensorQubit_smul_left, tensorQubit_smul_left, ← smul_add, smul_smul,
    inv_sqrt2_mul_self]
  congr 1
  simp only [tensorQubit_add_left, tensorQubit_sub_left, tensorQubit_add_right,
    tensorQubit_sub_right]
  abel

private lemma norm_sq_inv_two_smul_proj {m : ℕ} (b : Bool) (α β : QubitSpace m) :
    ‖ancillaZProj m b ((2 : ℂ)⁻¹ • (tensorQubit ket0 α + tensorQubit ket1 β))‖ ^ 2 =
      (4 : ℝ)⁻¹ * (if b then ‖β‖ ^ 2 else ‖α‖ ^ 2) := by
  rw [map_smul, norm_smul, mul_pow]
  have h2 : ‖(2 : ℂ)⁻¹‖ ^ 2 = (4 : ℝ)⁻¹ := by norm_num
  rw [h2]
  congr 1
  cases b <;> simp

/-- Born probability $p(0) = \frac{1}{2} + \frac{1}{2}\mathrm{Re}\langle \phi_0, \phi_1 \rangle$
after Hadamard interference. -/
theorem interference_prob_false {m : ℕ} {φ₀ φ₁ : QubitSpace m}
    (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProb m (onLeft hadamardGate (interferenceState φ₀ φ₁))
        ((isNormalizedState_interferenceState h₀ h₁).map_linearIsometryEquiv _) false =
      1 / 2 + 1 / 2 * (⟪φ₀, φ₁⟫_ℂ).re := by
  rw [ancillaZProb_eq_norm_sq, onLeft_hadamard_interferenceState, norm_sq_inv_two_smul_proj]
  simp only [Bool.false_eq_true, ↓reduceIte, norm_add_sq (𝕜 := ℂ) φ₀ φ₁, h₀.norm_eq_one,
    h₁.norm_eq_one, one_pow, RCLike.re_to_complex]
  ring

/-- Born probability $p(1) = \frac{1}{2} - \frac{1}{2}\mathrm{Re}\langle \phi_0, \phi_1 \rangle$
after Hadamard interference. -/
theorem interference_prob_true {m : ℕ} {φ₀ φ₁ : QubitSpace m}
    (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProb m (onLeft hadamardGate (interferenceState φ₀ φ₁))
        ((isNormalizedState_interferenceState h₀ h₁).map_linearIsometryEquiv _) true =
      1 / 2 - 1 / 2 * (⟪φ₀, φ₁⟫_ℂ).re := by
  rw [ancillaZProb_eq_norm_sq, onLeft_hadamard_interferenceState, norm_sq_inv_two_smul_proj]
  simp only [↓reduceIte, norm_sub_sq (𝕜 := ℂ) φ₀ φ₁, h₀.norm_eq_one, h₁.norm_eq_one, one_pow,
    RCLike.re_to_complex]
  ring

/-- Difference of Born probabilities $p(0) - p(1) = \mathrm{Re}\langle \phi_0, \phi_1 \rangle$. -/
theorem interference_prob_diff {m : ℕ} {φ₀ φ₁ : QubitSpace m}
    (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProb m (onLeft hadamardGate (interferenceState φ₀ φ₁))
        ((isNormalizedState_interferenceState h₀ h₁).map_linearIsometryEquiv _) false -
      ancillaZProb m (onLeft hadamardGate (interferenceState φ₀ φ₁))
        ((isNormalizedState_interferenceState h₀ h₁).map_linearIsometryEquiv _) true =
      (⟪φ₀, φ₁⟫_ℂ).re := by
  rw [interference_prob_false h₀ h₁, interference_prob_true h₀ h₁]
  ring

/-- Imaginary-part variant with $-i$ relative phase:
$p(0) - p(1) = \mathrm{Im}\langle \phi_0, \phi_1 \rangle$. -/
theorem interference_prob_imag_diff {m : ℕ} {φ₀ φ₁ : QubitSpace m}
    (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProb m (onLeft hadamardGate (interferenceState φ₀ ((-Complex.I) • φ₁)))
        ((isNormalizedState_interferenceState h₀ (by
          rw [isNormalizedState_iff, norm_smul, norm_neg, Complex.norm_I, one_mul]
          exact h₁.norm_eq_one)).map_linearIsometryEquiv _) false -
      ancillaZProb m (onLeft hadamardGate (interferenceState φ₀ ((-Complex.I) • φ₁)))
        ((isNormalizedState_interferenceState h₀ (by
          rw [isNormalizedState_iff, norm_smul, norm_neg, Complex.norm_I, one_mul]
          exact h₁.norm_eq_one)).map_linearIsometryEquiv _) true =
      (⟪φ₀, φ₁⟫_ℂ).im := by
  have h1' : IsNormalizedState ((-Complex.I) • φ₁) := by
    rw [isNormalizedState_iff, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact h₁.norm_eq_one
  rw [interference_prob_diff h₀ h1', inner_smul_right]
  simp

end InterferenceCalculus

section TensorHadamardSpace

/-- Rank-one projector $|0\rangle\langle 0|$ on `QubitSpace 1`. -/
noncomputable def projKet0 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
  (InnerProductSpace.rankOne ℂ ket0 ket0 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1)

/-- Rank-one projector $|1\rangle\langle 1|$ on `QubitSpace 1`. -/
noncomputable def projKet1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
  (InnerProductSpace.rankOne ℂ ket1 ket1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1)

private lemma qubit1_decomp (q : QubitSpace 1) :
    q = q.ofLp ![false] • ket0 + q.ofLp ![true] • ket1 := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := by decide
  have h10 : (![true] : Fin 1 → Bool) ≠ ![false] := by decide
  rcases hx with rfl | rfl
  · simp [ket0_def, ket1_def, h01]
  · simp [ket0_def, ket1_def, h10]

@[simp] private lemma projKet0_ket0 : projKet0 ket0 = ket0 := by
  unfold projKet0; simp [InnerProductSpace.rankOne_apply]

@[simp] private lemma projKet0_ket1 : projKet0 ket1 = 0 := by
  unfold projKet0; simp [InnerProductSpace.rankOne_apply]

@[simp] private lemma projKet1_ket0 : projKet1 ket0 = 0 := by
  unfold projKet1; simp [InnerProductSpace.rankOne_apply]

@[simp] private lemma projKet1_ket1 : projKet1 ket1 = ket1 := by
  unfold projKet1; simp [InnerProductSpace.rankOne_apply]

private lemma projKet0_add_projKet1 : projKet0 + projKet1 = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  conv_lhs => rw [qubit1_decomp q]
  simp only [LinearMap.add_apply, map_add, map_smul, projKet0_ket0, projKet0_ket1,
    projKet1_ket0, projKet1_ket1, add_zero, zero_add, LinearMap.id_apply]
  exact (qubit1_decomp q).symm

private lemma projKet0_mul_self : projKet0 * projKet0 = projKet0 := by
  refine LinearMap.ext fun q ↦ ?_
  conv_lhs => rw [qubit1_decomp q]
  conv_rhs => rw [qubit1_decomp q]
  simp [mul_apply_eq_comp]

private lemma projKet1_mul_self : projKet1 * projKet1 = projKet1 := by
  refine LinearMap.ext fun q ↦ ?_
  conv_lhs => rw [qubit1_decomp q]
  conv_rhs => rw [qubit1_decomp q]
  simp [mul_apply_eq_comp]

private lemma projKet0_mul_projKet1 : projKet0 * projKet1 = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  conv_lhs => rw [qubit1_decomp q]
  simp [mul_apply_eq_comp]

private lemma projKet1_mul_projKet0 : projKet1 * projKet0 = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  conv_lhs => rw [qubit1_decomp q]
  simp [mul_apply_eq_comp]

private lemma inner_qubit1_decomp (q q' : QubitSpace 1) :
    ⟪q, q'⟫_ℂ = ⟪q, ket0⟫_ℂ * ⟪ket0, q'⟫_ℂ + ⟪q, ket1⟫_ℂ * ⟪ket1, q'⟫_ℂ := by
  conv_lhs => rw [qubit1_decomp q, qubit1_decomp q']
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ket0_ket0, inner_ket0_ket1, inner_ket1_ket0, inner_ket1_ket1, mul_zero,
    add_zero, zero_add, mul_one]
  conv_rhs => rw [qubit1_decomp q, qubit1_decomp q']
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ket0_ket0, inner_ket0_ket1, inner_ket1_ket0, inner_ket1_ket1, mul_zero,
    add_zero, zero_add, mul_one]
  ring

/-- Unitary lift $H_0 \otimes I_H$ on `QubitSpace 1 ⊗[ℂ] H`. -/
noncomputable def hadamardOnTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (QubitSpace 1 ⊗[ℂ] H) ≃ₗᵢ[ℂ] (QubitSpace 1 ⊗[ℂ] H) :=
  hadamardGate.rTensor H

/-- Evaluation of `hadamardOnTensor H` on pure tensors. -/
@[simp] lemma hadamardOnTensor_tmul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : QubitSpace 1) (ψ : H) :
    hadamardOnTensor H (q ⊗ₜ[ℂ] ψ) = hadamardGate q ⊗ₜ[ℂ] ψ := by
  unfold hadamardOnTensor; rfl

/-- Unitary lift $S_0^\dagger \otimes I_H$ on `QubitSpace 1 ⊗[ℂ] H`. -/
noncomputable def sDagOnTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (QubitSpace 1 ⊗[ℂ] H) ≃ₗᵢ[ℂ] (QubitSpace 1 ⊗[ℂ] H) :=
  sDagGate.rTensor H

/-- Evaluation of `sDagOnTensor H` on pure tensors. -/
@[simp] lemma sDagOnTensor_tmul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : QubitSpace 1) (ψ : H) :
    sDagOnTensor H (q ⊗ₜ[ℂ] ψ) = sDagGate q ⊗ₜ[ℂ] ψ := by
  unfold sDagOnTensor; rfl

private noncomputable def ctrlTensorLinear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H →ₗ[ℂ] H) :
    (QubitSpace 1 ⊗[ℂ] H) →ₗ[ℂ] (QubitSpace 1 ⊗[ℂ] H) :=
  projKet0.rTensor H + TensorProduct.map projKet1 U

private lemma ctrlTensorLinear_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V : H →ₗ[ℂ] H) :
    (ctrlTensorLinear U).comp (ctrlTensorLinear V) = ctrlTensorLinear (U.comp V) := by
  refine TensorProduct.ext' fun q ψ ↦ ?_
  have h01 := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ T q) projKet0_mul_projKet1
  have h10 := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ T q) projKet1_mul_projKet0
  have h00 := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ T q) projKet0_mul_self
  have h11 := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ T q) projKet1_mul_self
  simp only [mul_apply_eq_comp, LinearMap.zero_apply] at h01 h10 h00 h11
  simp [ctrlTensorLinear, h00, h01, h10, h11]

private lemma ctrlTensorLinear_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ctrlTensorLinear (LinearMap.id : H →ₗ[ℂ] H) = LinearMap.id := by
  refine TensorProduct.ext' fun q ψ ↦ ?_
  simp only [ctrlTensorLinear, LinearMap.add_apply, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.add_tmul]
  rw [← LinearMap.add_apply, projKet0_add_projKet1, LinearMap.id_apply]

/-- $1$-controlled unitary $C_1(U)$ acting on `QubitSpace 1 ⊗[ℂ] H` for an arbitrary complex
inner product space $H$. -/
noncomputable def ctrlTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) :
    (QubitSpace 1 ⊗[ℂ] H) ≃ₗᵢ[ℂ] (QubitSpace 1 ⊗[ℂ] H) :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (ctrlTensorLinear U.toLinearMap) (ctrlTensorLinear U.symm.toLinearMap)
      (by
        rw [ctrlTensorLinear_comp]
        have h : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ U.apply_symm_apply x
        rw [h, ctrlTensorLinear_id])
      (by
        rw [ctrlTensorLinear_comp]
        have h : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ U.symm_apply_apply x
        rw [h, ctrlTensorLinear_id]))
    (fun x y ↦ by
      refine TensorProduct.inductionOn x (fun a b ↦ ?_) (fun a₁ a₂ h₁ h₂ ↦ ?_)
      · refine TensorProduct.inductionOn y (fun c d ↦ ?_) (fun b₁ b₂ h₁ h₂ ↦ ?_)
        · change ⟪ctrlTensorLinear U.toLinearMap (a ⊗ₜ[ℂ] b),
              ctrlTensorLinear U.toLinearMap (c ⊗ₜ[ℂ] d)⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ
          have hU : ⟪U.toLinearMap b, U.toLinearMap d⟫_ℂ = ⟪b, d⟫_ℂ := U.inner_map_map b d
          simp only [ctrlTensorLinear, LinearMap.add_apply, LinearMap.rTensor_tmul,
            TensorProduct.map_tmul, inner_add_left, inner_add_right, TensorProduct.inner_tmul, hU]
          have h00 : ⟪projKet0 a, projKet0 c⟫_ℂ = ⟪a, ket0⟫_ℂ * ⟪ket0, c⟫_ℂ := by
            unfold projKet0
            simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
            ring
          have h11 : ⟪projKet1 a, projKet1 c⟫_ℂ = ⟪a, ket1⟫_ℂ * ⟪ket1, c⟫_ℂ := by
            unfold projKet1
            simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
            ring
          have h01 : ⟪projKet0 a, projKet1 c⟫_ℂ = 0 := by
            unfold projKet0 projKet1
            simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
          have h10 : ⟪projKet1 a, projKet0 c⟫_ℂ = 0 := by
            unfold projKet0 projKet1
            simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
          rw [h00, h01, h10, h11, zero_mul, zero_mul, add_zero, zero_add, ← add_mul,
            ← inner_qubit1_decomp]
        · simp only [inner_add_right, map_add, h₁, h₂]
      · simp only [inner_add_left, map_add, h₁, h₂])

/-- Action of `ctrlTensor U` on $|0\rangle \otimes \psi$. -/
@[simp] lemma ctrlTensor_ket0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ctrlTensor U (ket0 ⊗ₜ[ℂ] ψ) = ket0 ⊗ₜ[ℂ] ψ := by
  unfold ctrlTensor
  simp [ctrlTensorLinear]

/-- Action of `ctrlTensor U` on $|1\rangle \otimes \psi$. -/
@[simp] lemma ctrlTensor_ket1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    ctrlTensor U (ket1 ⊗ₜ[ℂ] ψ) = ket1 ⊗ₜ[ℂ] (U ψ) := by
  unfold ctrlTensor
  simp [ctrlTensorLinear]

/-- Ancilla $Z$-projection operator on `QubitSpace 1 ⊗[ℂ] H`. -/
noncomputable def ancillaZProjTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Bool) : (QubitSpace 1 ⊗[ℂ] H) →ₗ[ℂ] (QubitSpace 1 ⊗[ℂ] H) :=
  if b then projKet1.rTensor H else projKet0.rTensor H

/-- Action of `ancillaZProjTensor H false` on `ket0 ⊗ₜ α + ket1 ⊗ₜ β`. -/
@[simp] lemma ancillaZProjTensor_false {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α β : H) :
    ancillaZProjTensor H false (ket0 ⊗ₜ[ℂ] α + ket1 ⊗ₜ[ℂ] β) = ket0 ⊗ₜ[ℂ] α := by
  unfold ancillaZProjTensor; simp

/-- Action of `ancillaZProjTensor H true` on `ket0 ⊗ₜ α + ket1 ⊗ₜ β`. -/
@[simp] lemma ancillaZProjTensor_true {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α β : H) :
    ancillaZProjTensor H true (ket0 ⊗ₜ[ℂ] α + ket1 ⊗ₜ[ℂ] β) = ket1 ⊗ₜ[ℂ] β := by
  unfold ancillaZProjTensor; simp

/-- Ancilla $Z$-measurement probability `‖ancillaZProjTensor H b z‖ ^ 2` on `QubitSpace 1 ⊗[ℂ] H`.
When `H` is finite-dimensional, `ancillaZProbTensor_eq_bornPMF` proves it coincides with
`IsDensityOperator.bornPMF`. -/
noncomputable def ancillaZProbTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : QubitSpace 1 ⊗[ℂ] H) (b : Bool) : ℝ :=
  ‖ancillaZProjTensor H b z‖ ^ 2

/-- Definitional expansion of `ancillaZProbTensor`. -/
lemma ancillaZProbTensor_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : QubitSpace 1 ⊗[ℂ] H) (b : Bool) :
    ancillaZProbTensor H z b = ‖ancillaZProjTensor H b z‖ ^ 2 := by
  unfold ancillaZProbTensor; rfl

/-- Projective measurement family on `QubitSpace 1 ⊗[ℂ] H` for the ancilla $Z$-basis. -/
noncomputable def ancillaZMeasTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Bool →₀ ((QubitSpace 1 ⊗[ℂ] H) →ₗ[ℂ] (QubitSpace 1 ⊗[ℂ] H)) :=
  Finsupp.equivFunOnFinite.symm (ancillaZProjTensor H)

/-- Evaluation of `ancillaZMeasTensor H` at outcome `b : Bool`. -/
@[simp] lemma ancillaZMeasTensor_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Bool) :
    ancillaZMeasTensor H b = ancillaZProjTensor H b := by
  unfold ancillaZMeasTensor; rfl

/-- `ancillaZMeasTensor H` is a projective measurement when `FiniteDimensional ℂ H`. -/
lemma ancillaZMeasTensor_isProjective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] :
    IsProjectiveMeasurement (ancillaZMeasTensor H) := by
  rw [isProjectiveMeasurement_iff]
  refine ⟨fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_, ?_⟩
  · rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
    have hsym0 : projKet0.IsSymmetric := by
      intro x y; unfold projKet0
      simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]; ring
    have hsym1 : projKet1.IsSymmetric := by
      intro x y; unfold projKet1
      simp [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]; ring
    have hproj_symm : ∀ (P : QubitSpace 1 →ₗ[ℂ] QubitSpace 1),
        P.IsSymmetric → P * P = P → LinearMap.IsSymmetricProjection (P.rTensor H) := by
      intro P hPs hPid
      refine ⟨?_, fun x y ↦ ?_⟩
      · rw [IsIdempotentElem]
        refine TensorProduct.ext' fun a b ↦ ?_
        have := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ T a) hPid
        simp only [mul_apply_eq_comp] at this
        simp [mul_apply_eq_comp, this]
      · refine TensorProduct.inductionOn x (fun a b ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ ?_)
        · refine TensorProduct.inductionOn y (fun c d ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
          · simp only [LinearMap.rTensor_tmul, TensorProduct.inner_tmul, hPs a c]
          · simp only [inner_add_right, map_add, h₁, h₂]
        · simp only [inner_add_left, map_add, h₁, h₂]
    cases b
    · simpa [ancillaZMeasTensor_apply, ancillaZProjTensor] using
        hproj_symm projKet0 hsym0 projKet0_mul_self
    · simpa [ancillaZMeasTensor_apply, ancillaZProjTensor] using
        hproj_symm projKet1 hsym1 projKet1_mul_self
  · simp only [ancillaZMeasTensor_apply, ancillaZProjTensor]
    refine TensorProduct.ext' fun a b ↦ ?_
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · have := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ T a) projKet0_mul_projKet1
      simp only [mul_apply_eq_comp, LinearMap.zero_apply] at this
      simp [mul_apply_eq_comp, this]
    · have := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ T a) projKet1_mul_projKet0
      simp only [mul_apply_eq_comp, LinearMap.zero_apply] at this
      simp [mul_apply_eq_comp, this]
    · exact absurd rfl hne
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    simp only [ancillaZMeasTensor_apply, ancillaZProjTensor, ↓reduceIte, Bool.false_eq_true]
    change projKet1.rTensor H + projKet0.rTensor H = LinearMap.id
    refine TensorProduct.ext' fun a b ↦ ?_
    rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      ← TensorProduct.add_tmul, ← LinearMap.add_apply, add_comm projKet1 projKet0,
      projKet0_add_projKet1, LinearMap.id_apply, LinearMap.id_apply]

/-- In finite dimension, `ancillaZProbTensor` agrees with the Born-rule `IsDensityOperator.bornPMF`
of `ancillaZMeasTensor H`. -/
lemma ancillaZProbTensor_eq_bornPMF (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {z : QubitSpace 1 ⊗[ℂ] H} (hz : IsNormalizedState z) (b : Bool) :
    ancillaZProbTensor H z b =
      ((isDensityOperator_rankOne hz.norm_eq_one).bornPMF
        (ancillaZMeasTensor_isProjective H) b).toReal := by
  unfold ancillaZProbTensor
  rw [toReal_bornPMF_apply, bornFinsupp_apply, LinearMap.trace_mul_comm, trace_mul_rankOne_self,
    (ancillaZMeasTensor_isProjective H).inner_apply_eq_norm_sq b z]
  norm_cast

/-- General Hilbert-space interference state
$\frac{1}{\sqrt{2}}(|0\rangle\otimes\phi_0 + |1\rangle\otimes\phi_1) \in
\mathrm{QubitSpace}\,1 \otimes_{\mathbb{C}} H$. -/
noncomputable def interferenceTensorState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (φ₀ φ₁ : H) : QubitSpace 1 ⊗[ℂ] H :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket0 ⊗ₜ[ℂ] φ₀ + ket1 ⊗ₜ[ℂ] φ₁)

/-- Definitional expansion of `interferenceTensorState`. -/
lemma interferenceTensorState_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (φ₀ φ₁ : H) :
    interferenceTensorState φ₀ φ₁ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket0 ⊗ₜ[ℂ] φ₀ + ket1 ⊗ₜ[ℂ] φ₁) := by
  unfold interferenceTensorState; rfl

/-- Normalization of `interferenceTensorState φ₀ φ₁` when `φ₀, φ₁` are normalized. -/
lemma isNormalizedState_interferenceTensorState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ₀ φ₁ : H} (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    IsNormalizedState (interferenceTensorState φ₀ φ₁) := by
  have hsq : ‖interferenceTensorState φ₀ φ₁‖ ^ 2 = 1 := by
    unfold interferenceTensorState
    rw [norm_smul, mul_pow]
    have hnorm_sum : ‖ket0 ⊗ₜ[ℂ] φ₀ + ket1 ⊗ₜ[ℂ] φ₁‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ) (ket0 ⊗ₜ[ℂ] φ₀) (ket1 ⊗ₜ[ℂ] φ₁)]
      simp [TensorProduct.norm_tmul, norm_ket0, norm_ket1, h₀.norm_eq_one, h₁.norm_eq_one,
        TensorProduct.inner_tmul, inner_ket0_ket1]
      norm_num
    have hinv_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]
    rw [hnorm_sum, hinv_sq]
    norm_num
  rw [isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Applying `hadamardOnTensor H` to `interferenceTensorState φ₀ φ₁` produces
$\frac{1}{2}(|0\rangle\otimes(\phi_0+\phi_1) + |1\rangle\otimes(\phi_0-\phi_1))$. -/
lemma hadamardOnTensor_interferenceTensorState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (φ₀ φ₁ : H) :
    hadamardOnTensor H (interferenceTensorState φ₀ φ₁) =
      (2 : ℂ)⁻¹ • (ket0 ⊗ₜ[ℂ] (φ₀ + φ₁) + ket1 ⊗ₜ[ℂ] (φ₀ - φ₁)) := by
  unfold interferenceTensorState
  rw [map_smul, map_add, hadamardOnTensor_tmul, hadamardOnTensor_tmul, hadamardGate_ket0,
    hadamardGate_ket1, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← smul_add,
    smul_smul, inv_sqrt2_mul_self]
  congr 1
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]
  abel

private lemma norm_sq_ancillaZProjTensor_inv_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : Bool) (α β : H) :
    ‖ancillaZProjTensor H b ((2 : ℂ)⁻¹ • (ket0 ⊗ₜ[ℂ] α + ket1 ⊗ₜ[ℂ] β))‖ ^ 2 =
      (4 : ℝ)⁻¹ * (if b then ‖β‖ ^ 2 else ‖α‖ ^ 2) := by
  rw [map_smul, norm_smul, mul_pow]
  have h2 : ‖(2 : ℂ)⁻¹‖ ^ 2 = (4 : ℝ)⁻¹ := by norm_num
  rw [h2]
  congr 1
  cases b <;> simp [TensorProduct.norm_tmul, norm_ket0, norm_ket1]

/-- General Hilbert-space Hadamard interference probability for outcome `false`:
$p(0) = \frac{1}{2} + \frac{1}{2}\mathrm{Re}\langle\phi_0,\phi_1\rangle$. -/
theorem hadamardTensor_interference_prob_false {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ₀ φ₁ : H} (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProbTensor H (hadamardOnTensor H (interferenceTensorState φ₀ φ₁)) false =
      1 / 2 + 1 / 2 * (⟪φ₀, φ₁⟫_ℂ).re := by
  unfold ancillaZProbTensor
  rw [hadamardOnTensor_interferenceTensorState, norm_sq_ancillaZProjTensor_inv_two]
  simp only [Bool.false_eq_true, ↓reduceIte, norm_add_sq (𝕜 := ℂ) φ₀ φ₁, h₀.norm_eq_one,
    h₁.norm_eq_one, one_pow, RCLike.re_to_complex]
  ring

/-- General Hilbert-space Hadamard interference probability for outcome `true`:
$p(1) = \frac{1}{2} - \frac{1}{2}\mathrm{Re}\langle\phi_0,\phi_1\rangle$. -/
theorem hadamardTensor_interference_prob_true {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ₀ φ₁ : H} (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProbTensor H (hadamardOnTensor H (interferenceTensorState φ₀ φ₁)) true =
      1 / 2 - 1 / 2 * (⟪φ₀, φ₁⟫_ℂ).re := by
  unfold ancillaZProbTensor
  rw [hadamardOnTensor_interferenceTensorState, norm_sq_ancillaZProjTensor_inv_two]
  simp only [↓reduceIte, norm_sub_sq (𝕜 := ℂ) φ₀ φ₁, h₀.norm_eq_one, h₁.norm_eq_one, one_pow,
    RCLike.re_to_complex]
  ring

/-- General Hilbert-space Hadamard interference difference:
$p(0) - p(1) = \mathrm{Re}\langle\phi_0,\phi_1\rangle$. -/
theorem hadamardTensor_interference_prob_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ₀ φ₁ : H} (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProbTensor H (hadamardOnTensor H (interferenceTensorState φ₀ φ₁)) false -
      ancillaZProbTensor H (hadamardOnTensor H (interferenceTensorState φ₀ φ₁)) true =
      (⟪φ₀, φ₁⟫_ℂ).re := by
  rw [hadamardTensor_interference_prob_false h₀ h₁, hadamardTensor_interference_prob_true h₀ h₁]
  ring

/-- General Hilbert-space imaginary-part Hadamard interference difference:
$p(0) - p(1) = \mathrm{Im}\langle\phi_0,\phi_1\rangle$. -/
theorem hadamardTensor_interference_prob_imag_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ₀ φ₁ : H} (h₀ : IsNormalizedState φ₀) (h₁ : IsNormalizedState φ₁) :
    ancillaZProbTensor H
        (hadamardOnTensor H (interferenceTensorState φ₀ ((-Complex.I) • φ₁))) false -
      ancillaZProbTensor H
        (hadamardOnTensor H (interferenceTensorState φ₀ ((-Complex.I) • φ₁))) true =
      (⟪φ₀, φ₁⟫_ℂ).im := by
  have h1' : IsNormalizedState ((-Complex.I) • φ₁) := by
    rw [isNormalizedState_iff, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact h₁.norm_eq_one
  rw [hadamardTensor_interference_prob_diff h₀ h1', inner_smul_right]
  simp

end TensorHadamardSpace

end Papers.arxiv_2411_19072

end
