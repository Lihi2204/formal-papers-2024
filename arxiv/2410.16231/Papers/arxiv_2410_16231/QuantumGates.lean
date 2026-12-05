module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.Grover
public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_16231.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamentals of Quantum Computing, Grover's Search, and Grover's Adaptive Search

Formalizes Section 5 (`sec:Fundamentals of Quantum Computing`, `main.tex` lines 191–240,
Algorithm 1 `alg:GAS`) and Appendix A (`app:quantum_prelim`, `main.tex` lines 595–660) of Tina
Radvand, Alireza Talebpour, and Homa Khosravian, *"A Quantum Optimization Algorithm for Optimal
Electric Vehicle Charging Station Placement for Intercity Trips"* (`arXiv:2410.16231v3`), under
standard Lean axioms.

## Main declarations

- **Section 4.1 (`\label{subsec:Qubit and Superposition}`)**: `qubitState_eq_sum_ket`,
  `singleQubitState_eq_ket_sum`, `quditState_eq_sum_single`, `sum_qudit_bornProb_eq_one_iff`,
  `sum_bornProb_eq_one_iff`, `twoQubitState_eq_ket_sum`.
- **Section 4.2 (`Unitary Operations and Quantum Gates`)**: `pauliX_singleQubit_superposition`,
  `hadamardWire`, `ketPlus`, `ketMinus`, `hadamardWire_zero_ket_false`,
  `hadamardWire_zero_ket_true`, `allHadamard`, `uniformSuperposition`, `allHadamard_ket_false`,
  `norm_uniformSuperposition`, `cnotOp_ctrl_false`, `cnotOp_ctrl_true`,
  `dyadicPhaseWire`, `bornProb_dyadicPhaseWire`.
- **Section 4.3 (`\label{Grover's Search Algorithm}`)**: `groverMarkedCount`, `groverUniformState`,
  `groverNonSolState`, `groverSolState`, `groverHalfAngle`, `groverUniformState_eq_trig_span`,
  `appendQubitState`, `bitOracleUnitary`, `ketMinus_xor_eq`, `bitOracleUnitary_phaseKickback`,
  `groverDiffuser`, `meanAmplitude`, `groverDiffuser_apply_eq_two_mul_meanAmplitude_sub`,
  `groverIterate`, `groverIterate_pow_uniformState`, `groverNearPeakSteps`,
  `groverNearPeakSteps_le_ceil_sqrt`, `bbhtDefaultLambda`, `bbhtNextWindow`,
  `bbht_avg_marked_prob_ge_quarter`, `bbht_avg_marked_prob_ge_quarter_of_sin_two_mul`,
  `bbht_geom_sum_le`.
- **Section 4.4 (`\label{Grover's Adaptive Search}`)**: `gasImprovingOracle`, `gasStepUpdate`,
  `gasRunSteps`, `IsGASOptimal`, `gasStepUpdate_cost_le`, `gasStepUpdate_cost_lt`,
  `forall_gasStepUpdate_eq_iff`, `gas_repeat_success_prob_ge`, `durrHoyerBudget`.

## Source correspondence

- `main.tex`, Section 5 (`sec:Fundamentals of Quantum Computing`, lines 191–240, `alg:GAS`) and
  Appendix A (`app:quantum_prelim`, lines 595–660). (`qudit_omitted_zero_index_counterexample` is
  retained as a general normalization witness originally motivated by a `v1`-only `k`-level
  qudit sum removed in `v3`.)
-/

public section

namespace Papers.arxiv_2410_16231

open QuantumInformation
open scoped InnerProductSpace

/-! ### Section 4.1: Qubits, Superposition, and Normalization -/

/-- Basis expansion of an `n`-qubit state (Eq. (8)): $|\psi\rangle = \sum_x \alpha_x |x\rangle$. -/
theorem qubitState_eq_sum_ket {n : ℕ} (ψ : QubitSpace n) :
    ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := by
  ext y; simp [ket_apply]

/-- Single-qubit expansion (Eq. (6)): $|\psi_1\rangle = \alpha_0 |0\rangle + \alpha_1 |1\rangle$.
-/
theorem singleQubitState_eq_ket_sum (ψ : QubitSpace 1) :
    ψ = ψ.ofLp ![false] • ket ![false] + ψ.ofLp ![true] • ket ![true] := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0 <;> [left; right] <;> (ext i; fin_cases i; exact h0)
  rcases hx with rfl | rfl <;> simp [ket_apply]

/-- `k`-level state expansion on `EuclideanSpace ℂ (Fin k)` (Eq. (7)). -/
theorem quditState_eq_sum_single {k : ℕ} (ψ : EuclideanSpace ℂ (Fin k)) :
    ψ = ∑ i : Fin k, ψ.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

/-- Normalization equivalence for a `k`-level state (Section 4.1, `main.tex:239`, full index set
`Fin k`). -/
theorem sum_qudit_bornProb_eq_one_iff {k : ℕ} (ψ : EuclideanSpace ℂ (Fin k)) :
    (∑ i : Fin k, bornProb ψ i = 1) ↔ IsNormalizedState ψ := by
  rw [sum_bornProb_eq_norm_sq, isNormalizedState_iff]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg ψ], fun h ↦ by rw [h, one_pow]⟩

/-- Counterexample to the literal lower index `i = 1` in Section 4.1 (`main.tex:239`): the
computational basis state $|0\rangle \in \mathbb{C}^2$ is normalized, yet summing $|\alpha_i|^2$
over $i \ge 1$ yields $0 \ne 1$. -/
theorem qudit_omitted_zero_index_counterexample :
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    IsNormalizedState ψ₀ ∧ (∑ i ∈ Finset.univ.erase (0 : Fin 2), bornProb ψ₀ i) ≠ 1 := by
  dsimp only
  refine ⟨(isNormalizedState_iff _).mpr (by simp), ?_⟩
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [herase, Finset.sum_singleton, bornProb_apply]
  simp [EuclideanSpace.single]

/-- Normalization equivalence for an `n`-qubit state (Section 4.1, `main.tex:243`). -/
theorem sum_bornProb_eq_one_iff {n : ℕ} (ψ : QubitSpace n) :
    (∑ x : Fin n → Bool, bornProb ψ x = 1) ↔ IsNormalizedState ψ := by
  rw [sum_bornProb_eq_norm_sq, isNormalizedState_iff]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg ψ], fun h ↦ by rw [h, one_pow]⟩

/-- Single-qubit Born normalization $|\alpha_0|^2 + |\alpha_1|^2 = 1$ (Section 4.1,
`main.tex:229`). -/
theorem singleQubit_bornProb_add_eq_one_iff (ψ : QubitSpace 1) :
    (bornProb ψ ![false] + bornProb ψ ![true] = 1) ↔ IsNormalizedState ψ := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : x 0 <;> [left; right] <;> (ext i; fin_cases i; exact h0)
  have hne : (![false] : Fin 1 → Bool) ≠ ![true] := fun h ↦ by
    have := congrFun h 0; simp at this
  have hsum : (∑ x : Fin 1 → Bool, bornProb ψ x) = bornProb ψ ![false] + bornProb ψ ![true] := by
    rw [huniv, Finset.sum_pair hne]
  rw [← hsum, sum_bornProb_eq_one_iff]

/-- Two-qubit basis expansion (Eq. (9)). -/
theorem twoQubitState_eq_ket_sum (ψ : QubitSpace 2) :
    ψ = ψ.ofLp ![false, false] • ket ![false, false] +
        ψ.ofLp ![false, true] • ket ![false, true] +
        ψ.ofLp ![true, false] • ket ![true, false] +
        ψ.ofLp ![true, true] • ket ![true, true] := by
  ext x
  have hx : x = ![false, false] ∨ x = ![false, true] ∨
      x = ![true, false] ∨ x = ![true, true] := by
    cases h0 : x 0 <;> cases h1 : x 1
    · left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; right; right; ext i; fin_cases i <;> assumption
  rcases hx with rfl | rfl | rfl | rfl <;> simp [ket_apply]

/-! ### Section 4.2: Pauli-X, Hadamard, CNOT, and Dyadic Phase Gates -/

/-- Action of Pauli-X on $\alpha_0 |0\rangle + \alpha_1 |1\rangle$ (Eq. (10),
Fig. 1 `\label{fig:Pauli-X}`). -/
theorem pauliX_singleQubit_superposition (α₀ α₁ : ℂ) :
    pauliXLinearIsometryEquiv (0 : Fin 1) (α₀ • ket ![false] + α₁ • ket ![true]) =
      α₁ • ket ![false] + α₀ • ket ![true] := by
  have h0 : bitFlip (0 : Fin 1) ![false] = ![true] := by ext i; fin_cases i; rfl
  have h1 : bitFlip (0 : Fin 1) ![true] = ![false] := by ext i; fin_cases i; rfl
  rw [map_add, map_smul, map_smul, pauliXLinearIsometryEquiv_apply,
    pauliXLinearIsometryEquiv_apply, pauliXOp_ket, pauliXOp_ket, h0, h1, add_comm]

private noncomputable def hadamardLinearMap {n : ℕ} (i : Fin n) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (pauliZOp i + pauliXOp i)

private lemma hadamardLinearMap_apply_eq {n : ℕ} (i : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (hadamardLinearMap i ψ).ofLp x =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        (ψ.ofLp (Function.update x i false) +
          (if x i then -1 else 1) * ψ.ofLp (Function.update x i true)) := by
  change (((Real.sqrt 2)⁻¹ : ℂ) • (pauliZOp i ψ + pauliXOp i ψ)).ofLp x = _
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, pauliZOp_apply,
    pauliXOp_apply, smul_eq_mul]
  cases hx : x i
  · have h0 : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hx]
    have h1 : bitFlip i x = Function.update x i true := by rw [bitFlip_apply, hx]; rfl
    rw [h0, h1, bitSpin_false]; simp
  · have h1 : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hx]
    have h0 : bitFlip i x = Function.update x i false := by rw [bitFlip_apply, hx]; rfl
    rw [h1, h0, bitSpin_true]; simp; ring

private lemma hadamardLinearMap_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (hadamardLinearMap i) := by
  intro ψ; ext x
  have hc : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) * 2 = 1 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcC : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * 2 = 1 := by exact_mod_cast hc
  change (((Real.sqrt 2)⁻¹ : ℂ) • (pauliZOp i (hadamardLinearMap i ψ) +
    pauliXOp i (hadamardLinearMap i ψ))).ofLp x = ψ.ofLp x
  simp only [hadamardLinearMap, LinearMap.smul_apply, LinearMap.add_apply, WithLp.ofLp_smul,
    WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, pauliZOp_apply, pauliXOp_apply, bitFlip_same,
    bitFlip_bitFlip, smul_eq_mul]
  cases hx : x i
  · simp only [Bool.not_false, bitSpin_false, bitSpin_true, Complex.ofReal_one,
      Complex.ofReal_neg]
    rw [show ((Real.sqrt 2)⁻¹ : ℂ) *
        (1 * (((Real.sqrt 2)⁻¹ : ℂ) * (1 * ψ.ofLp x + ψ.ofLp (bitFlip i x))) +
          ((Real.sqrt 2)⁻¹ : ℂ) * (-1 * ψ.ofLp (bitFlip i x) + ψ.ofLp x)) =
      (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * 2) * ψ.ofLp x by ring, hcC, one_mul]
  · simp only [Bool.not_true, bitSpin_true, bitSpin_false, Complex.ofReal_one,
      Complex.ofReal_neg]
    rw [show ((Real.sqrt 2)⁻¹ : ℂ) *
        (-1 * (((Real.sqrt 2)⁻¹ : ℂ) * (-1 * ψ.ofLp x + ψ.ofLp (bitFlip i x))) +
          ((Real.sqrt 2)⁻¹ : ℂ) * (1 * ψ.ofLp (bitFlip i x) + ψ.ofLp x)) =
      (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * 2) * ψ.ofLp x by ring, hcC, one_mul]

private lemma isSymmetric_hadamardLinearMap {n : ℕ} (i : Fin n) :
    (hadamardLinearMap i).IsSymmetric := by
  intro ψ φ
  change ⟪((Real.sqrt 2)⁻¹ : ℂ) • (pauliZOp i ψ + pauliXOp i ψ), φ⟫_ℂ =
    ⟪ψ, ((Real.sqrt 2)⁻¹ : ℂ) • (pauliZOp i φ + pauliXOp i φ)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    isSymmetric_pauliZOp i ψ φ, isSymmetric_pauliXOp i ψ φ]
  simp

/-- Single-wire Hadamard unitary $H_i$ on `QubitSpace n` (Eq. (11)). -/
noncomputable def hadamardWire {n : ℕ} (i : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive (hadamardLinearMap i) (hadamardLinearMap_involutive i)
  norm_map' ψ := by
    change ‖hadamardLinearMap i ψ‖ = ‖ψ‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← isSymmetric_hadamardLinearMap i (hadamardLinearMap i ψ) ψ,
      hadamardLinearMap_involutive i ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

@[simp]
lemma hadamardWire_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (hadamardWire i ψ).ofLp x =
      ((Real.sqrt 2)⁻¹ : ℂ) *
        (ψ.ofLp (Function.update x i false) +
          (if x i then -1 else 1) * ψ.ofLp (Function.update x i true)) :=
  hadamardLinearMap_apply_eq i ψ x

@[simp]
lemma hadamardWire_symm_eq_self {n : ℕ} (i : Fin n) :
    (hadamardWire i).symm = hadamardWire i := by rfl

@[simp]
lemma hadamardWire_involutive {n : ℕ} (i : Fin n) (ψ : QubitSpace n) :
    hadamardWire i (hadamardWire i ψ) = ψ :=
  hadamardLinearMap_involutive i ψ

/-- Equal-superposition state $|+\rangle = \frac{|0\rangle + |1\rangle}{\sqrt{2}}$ (Eq. (12)). -/
noncomputable def ketPlus : QubitSpace 1 :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ket ![false] + ket ![true])

/-- Equal-superposition state $|-\rangle = \frac{|0\rangle - |1\rangle}{\sqrt{2}}$ (Eq. (13)). -/
noncomputable def ketMinus : QubitSpace 1 :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ket ![false] - ket ![true])

/-- Hadamard action $H|0\rangle = |+\rangle$ (Eq. (12)). -/
theorem hadamardWire_zero_ket_false :
    hadamardWire (0 : Fin 1) (ket ![false]) = ketPlus := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0 <;> [left; right] <;> (ext i; fin_cases i; exact h0)
  have h0 : ∀ y : Fin 1 → Bool, Function.update y 0 false = ![false] :=
    fun _ ↦ by ext i; fin_cases i; rfl
  have h1 : ∀ y : Fin 1 → Bool, Function.update y 0 true = ![true] :=
    fun _ ↦ by ext i; fin_cases i; rfl
  rcases hx with rfl | rfl <;> simp [ketPlus, h0, h1, ket_apply]

/-- Hadamard action $H|1\rangle = |-\rangle$ (Eq. (13)). -/
theorem hadamardWire_zero_ket_true :
    hadamardWire (0 : Fin 1) (ket ![true]) = ketMinus := by
  ext x
  have hx : x = ![false] ∨ x = ![true] := by
    cases h0 : x 0 <;> [left; right] <;> (ext i; fin_cases i; exact h0)
  have h0 : ∀ y : Fin 1 → Bool, Function.update y 0 false = ![false] :=
    fun _ ↦ by ext i; fin_cases i; rfl
  have h1 : ∀ y : Fin 1 → Bool, Function.update y 0 true = ![true] :=
    fun _ ↦ by ext i; fin_cases i; rfl
  rcases hx with rfl | rfl <;> simp [ketMinus, h0, h1, ket_apply]

/-- Hadamard action on $\alpha_0 |0\rangle + \alpha_1 |1\rangle$
(Fig. 2 `\label{fig:Hadamard}`). -/
theorem hadamardWire_singleQubit_superposition (α₀ α₁ : ℂ) :
    hadamardWire (0 : Fin 1) (α₀ • ket ![false] + α₁ • ket ![true]) =
      α₀ • ketPlus + α₁ • ketMinus := by
  rw [map_add, map_smul, map_smul, hadamardWire_zero_ket_false, hadamardWire_zero_ket_true]

private lemma norm_ket_eq_one {n : ℕ} (x : Fin n → Bool) : ‖ket x‖ = 1 := by
  rw [ket_def, PiLp.norm_single]; simp

@[simp]
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [← hadamardWire_zero_ket_false, LinearIsometryEquiv.norm_map, norm_ket_eq_one]

@[simp]
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [← hadamardWire_zero_ket_true, LinearIsometryEquiv.norm_map, norm_ket_eq_one]

theorem isNormalizedState_ketPlus : IsNormalizedState ketPlus :=
  (isNormalizedState_iff ketPlus).mpr norm_ketPlus

theorem isNormalizedState_ketMinus : IsNormalizedState ketMinus :=
  (isNormalizedState_iff ketMinus).mpr norm_ketMinus

@[simp]
theorem inner_ketPlus_ketMinus : ⟪ketPlus, ketMinus⟫_ℂ = 0 := by
  rw [← hadamardWire_zero_ket_false, ← hadamardWire_zero_ket_true,
    LinearIsometryEquiv.inner_map_map, inner_ket_left, ket_apply]
  simp

private noncomputable def prefixHadamard (n : ℕ) :
    ∀ k : ℕ, k ≤ n → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | 0, _ => LinearIsometryEquiv.refl ℂ (QubitSpace n)
  | k + 1, hk => (prefixHadamard n k (Nat.le_of_succ_le hk)).trans (hadamardWire ⟨k, hk⟩)

/-- Tensor-power Hadamard gate $H^{\otimes n}$ across all `n` wires of `QubitSpace n`. -/
noncomputable def allHadamard (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  prefixHadamard n n le_rfl

/-- Uniform `n`-qubit superposition $|+^n\rangle = \frac{1}{\sqrt{2^n}} \sum_x |x\rangle$
(Eq. (17), `\label{Eq: initial state}`). -/
noncomputable def uniformSuperposition (n : ℕ) : QubitSpace n :=
  (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • ∑ x : Fin n → Bool, ket x

@[simp]
lemma uniformSuperposition_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformSuperposition n).ofLp x = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) := by
  simp [uniformSuperposition, ket_apply]

private lemma prefixHadamard_ket_false_apply (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool),
      (prefixHadamard n k hk (ket (fun _ ↦ false))).ofLp x =
        if ∀ j : Fin n, k ≤ j.val → x j = false then (((Real.sqrt 2)⁻¹ : ℂ) ^ k) else 0
  | 0, _, x => by
    dsimp [prefixHadamard]
    rw [ket_apply, pow_zero]
    by_cases hx : x = fun _ ↦ false
    · subst hx; simp
    · have hnot : ¬ ∀ j : Fin n, 0 ≤ j.val → x j = false :=
        fun h ↦ hx (funext fun j ↦ h j (Nat.zero_le j.val))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
        ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | k + 1, hk, x => by
    simp only [prefixHadamard, LinearIsometryEquiv.trans_apply, hadamardWire_apply,
      prefixHadamard_ket_false_apply n k (Nat.le_of_succ_le hk)]
    have htrue : ¬ ∀ j : Fin n, k ≤ j.val → Function.update x ⟨k, hk⟩ true j = false :=
      fun h ↦ by simpa using h ⟨k, hk⟩ le_rfl
    have hfalse_iff :
        (∀ j : Fin n, k ≤ j.val → Function.update x ⟨k, hk⟩ false j = false) ↔
          (∀ j : Fin n, k + 1 ≤ j.val → x j = false) := by
      constructor
      · intro h j hj
        have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by subst heq; simp at hj
        simpa [Function.update_of_ne hne] using h j (by omega)
      · intro h j hj
        by_cases hjeq : j = ⟨k, hk⟩
        · subst hjeq; simp
        · have hjne : j.val ≠ k := fun hv ↦ hjeq (Fin.ext hv)
          simpa [Function.update_of_ne hjeq] using h j (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false htrue), mul_zero, add_zero]
    by_cases hcond : ∀ j : Fin n, k + 1 ≤ j.val → x j = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hfalse_iff.mpr hcond)),
        ite_eq_left_of_eq_true _ _ (eq_true hcond), pow_succ']
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hfalse_iff.mp hcond)),
        ite_eq_right_of_eq_false _ _ (eq_false hcond), mul_zero]

private lemma hadamardWire_comm {n : ℕ} {i j : Fin n} (hne : i ≠ j) (ψ : QubitSpace n) :
    hadamardWire i (hadamardWire j ψ) = hadamardWire j (hadamardWire i ψ) := by
  ext x
  have hij0 : Function.update x i false j = x j := by simp [hne.symm]
  have hij1 : Function.update x i true j = x j := by simp [hne.symm]
  have hji0 : Function.update x j false i = x i := by simp [hne]
  have hji1 : Function.update x j true i = x i := by simp [hne]
  have h00 : Function.update (Function.update x i false) j false =
      Function.update (Function.update x j false) i false := Function.update_comm hne _ _ _
  have h01 : Function.update (Function.update x i false) j true =
      Function.update (Function.update x j true) i false := Function.update_comm hne _ _ _
  have h10 : Function.update (Function.update x i true) j false =
      Function.update (Function.update x j false) i true := Function.update_comm hne _ _ _
  have h11 : Function.update (Function.update x i true) j true =
      Function.update (Function.update x j true) i true := Function.update_comm hne _ _ _
  simp only [hadamardWire_apply, hij0, hij1, hji0, hji1, h00, h01, h10, h11]
  ring

private lemma prefixHadamard_comm (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n), k ≤ j.val → ∀ (ψ : QubitSpace n),
      prefixHadamard n k hk (hadamardWire j ψ) = hadamardWire j (prefixHadamard n k hk ψ)
  | 0, _, _, _, _ => rfl
  | k + 1, hk, j, hkj, ψ => by
    have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h ↦ by
      have hv : k = j.val := congrArg Fin.val h
      omega
    simp only [prefixHadamard, LinearIsometryEquiv.trans_apply]
    rw [prefixHadamard_comm n k (Nat.le_of_succ_le hk) j (by omega), hadamardWire_comm hne]

private lemma prefixHadamard_involutive (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ψ : QubitSpace n),
      prefixHadamard n k hk (prefixHadamard n k hk ψ) = ψ
  | 0, _, _ => rfl
  | k + 1, hk, ψ => by
    simp only [prefixHadamard, LinearIsometryEquiv.trans_apply]
    rw [prefixHadamard_comm n k (Nat.le_of_succ_le hk) ⟨k, hk⟩ le_rfl,
      hadamardWire_involutive, prefixHadamard_involutive n k (Nat.le_of_succ_le hk)]

/-- Tensor-power Hadamard `allHadamard n` is self-inverse ($H^{\otimes n} H^{\otimes n} = I$). -/
@[simp]
theorem allHadamard_involutive (n : ℕ) (ψ : QubitSpace n) :
    allHadamard n (allHadamard n ψ) = ψ :=
  prefixHadamard_involutive n n le_rfl ψ

/-- Tensor-power Hadamard `allHadamard n` is self-adjoint (`(allHadamard n).symm = allHadamard n`).
-/
@[simp]
theorem allHadamard_symm_eq_self (n : ℕ) :
    (allHadamard n).symm = allHadamard n := by
  ext ψ x
  exact congrArg (fun φ : QubitSpace n ↦ φ.ofLp x)
    ((LinearIsometryEquiv.symm_apply_eq _).mpr (allHadamard_involutive n ψ).symm)

/-- Preparing $|+^n\rangle$ from $|0^n\rangle$ via $H^{\otimes n} |0^n\rangle = |+^n\rangle$. -/
theorem allHadamard_ket_false (n : ℕ) :
    allHadamard n (ket (fun _ ↦ false)) = uniformSuperposition n := by
  ext x
  rw [allHadamard, prefixHadamard_ket_false_apply, uniformSuperposition_apply]
  have hall : ∀ j : Fin n, n ≤ j.val → x j = false := fun j hj ↦ absurd j.isLt (not_lt.mpr hj)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
  have hsq : ((Real.sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hr : ((Real.sqrt 2)⁻¹ : ℝ) ^ n = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
    rw [inv_pow, ← hsq, Real.sqrt_sq (by positivity)]
  exact_mod_cast hr

/-- Unit norm of the `n`-qubit uniform superposition: $\||+^n\rangle\| = 1$. -/
@[simp]
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  rw [← allHadamard_ket_false, LinearIsometryEquiv.norm_map, norm_ket_eq_one]

/-- Control-`false` invariance of CNOT (Eq. (14), Fig. 3(A) `\label{fig:CNOT-0}`). -/
theorem cnotOp_ctrl_false (α₀ α₁ : ℂ) :
    cnotOp (c := (0 : Fin 2)) (t := (1 : Fin 2)) (by decide)
        (α₀ • ket ![false, false] + α₁ • ket ![false, true]) =
      α₀ • ket ![false, false] + α₁ • ket ![false, true] := by
  rw [map_add, map_smul, map_smul, cnotOp_ket, cnotOp_ket]; simp

/-- Control-`true` target flip of CNOT (Eq. (15), Fig. 3(B) `\label{fig:CNOT-1}`). -/
theorem cnotOp_ctrl_true (α₀ α₁ : ℂ) :
    cnotOp (c := (0 : Fin 2)) (t := (1 : Fin 2)) (by decide)
        (α₀ • ket ![true, false] + α₁ • ket ![true, true]) =
      α₁ • ket ![true, false] + α₀ • ket ![true, true] := by
  have h10 : bitFlip (1 : Fin 2) ![true, false] = ![true, true] := by ext i; fin_cases i <;> rfl
  have h11 : bitFlip (1 : Fin 2) ![true, true] = ![true, false] := by ext i; fin_cases i <;> rfl
  rw [map_add, map_smul, map_smul, cnotOp_ket, cnotOp_ket]; simp [h10, h11, add_comm]

/-- Dyadic phase gate $R_m$ on wire `i` (Eq. (16), Fig. 4 `\label{fig:PhaseGate}`). -/
noncomputable def dyadicPhaseWire {n : ℕ} (m : ℕ) (i : Fin n) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  diagPhaseLinearIsometryEquiv (-2 * Real.pi / (2 ^ m : ℝ)) (fun x ↦ if x i then 1 else 0)

@[simp]
lemma dyadicPhaseWire_apply {n : ℕ} (m : ℕ) (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (dyadicPhaseWire m i ψ).ofLp x =
      (if x i then Complex.exp (2 * Real.pi * Complex.I / (2 ^ m : ℂ)) else 1) * ψ.ofLp x := by
  rw [dyadicPhaseWire, diagPhaseLinearIsometryEquiv_apply, diagPhaseUnitary_apply]
  cases x i
  · simp
  · simp only [↓reduceIte, Complex.ofReal_one, mul_one]; congr 2; push_cast; ring

/-- Eigenvector action of $R_m$ on $|x\rangle$ when $x_i = 0$ (Section 4.2, `main.tex:421`). -/
theorem dyadicPhaseWire_ket_of_false {n : ℕ} (m : ℕ) (i : Fin n) {x : Fin n → Bool}
    (hx : x i = false) : dyadicPhaseWire m i (ket x) = ket x := by
  ext y; rw [dyadicPhaseWire_apply, ket_apply]
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [hy]

/-- Eigenvector action of $R_m$ on $|x\rangle$ when $x_i = 1$ (Section 4.2, `main.tex:421`). -/
theorem dyadicPhaseWire_ket_of_true {n : ℕ} (m : ℕ) (i : Fin n) {x : Fin n → Bool}
    (hx : x i = true) :
    dyadicPhaseWire m i (ket x) = Complex.exp (2 * Real.pi * Complex.I / (2 ^ m : ℂ)) • ket x := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [hx, ket_apply]
  · simp [hy, ket_apply]

/-- Action of $R_m$ on $\alpha_0 |0\rangle + \alpha_1 |1\rangle$
(Fig. 4 `\label{fig:PhaseGate}`). -/
theorem dyadicPhaseWire_singleQubit_superposition (m : ℕ) (α₀ α₁ : ℂ) :
    dyadicPhaseWire m (0 : Fin 1) (α₀ • ket ![false] + α₁ • ket ![true]) =
      α₀ • ket ![false] +
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ m : ℂ)) * α₁) • ket ![true] := by
  rw [map_add, map_smul, map_smul, dyadicPhaseWire_ket_of_false m 0 rfl,
    dyadicPhaseWire_ket_of_true m 0 rfl, smul_smul, mul_comm]

/-- Born measurement probabilities are invariant under $R_m$ (Section 4.2, `main.tex:414`). -/
theorem bornProb_dyadicPhaseWire {n : ℕ} (m : ℕ) (i : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    bornProb (dyadicPhaseWire m i ψ) x = bornProb ψ x :=
  bornProb_diagPhaseUnitary (-2 * Real.pi / (2 ^ m : ℝ)) (fun y ↦ if y i then 1 else 0) ψ x

/-! ### Section 4.3: Grover's Search Algorithm and Quantum Exponential Search -/

/-- Number of marked elements $M = |\{x \mid f(x) = 1\}|$ in a finite search domain. -/
def groverMarkedCount {α : Type*} [Fintype α] (f : α → Bool) : ℕ :=
  (Finset.univ.filter fun x ↦ f x = true).card

lemma groverMarkedCount_le_card {α : Type*} [Fintype α] (f : α → Bool) :
    groverMarkedCount f ≤ Fintype.card α := Finset.card_filter_le Finset.univ _

lemma card_nonSol_eq_sub {α : Type*} [Fintype α] (f : α → Bool) :
    (Finset.univ.filter fun x ↦ f x = false).card = Fintype.card α - groverMarkedCount f := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (p := fun x ↦ f x = true)
  have hnot : (Finset.univ.filter fun x ↦ ¬ f x = true) =
      Finset.univ.filter fun x ↦ f x = false := by ext x; simp
  rw [hnot, Finset.card_univ] at hsum; dsimp [groverMarkedCount]; omega

/-- Initial uniform superposition $|\psi\rangle = \frac{1}{\sqrt{N}} \sum_x |x\rangle$
(Eq. (17), `\label{Eq: initial state}`). -/
noncomputable def groverUniformState (α : Type*) [Fintype α] : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun _ ↦ ((Real.sqrt (Fintype.card α : ℝ))⁻¹ : ℂ))

@[simp]
lemma groverUniformState_apply {α : Type*} [Fintype α] (x : α) :
    (groverUniformState α).ofLp x = ((Real.sqrt (Fintype.card α : ℝ))⁻¹ : ℂ) := by rfl

lemma groverUniformState_qubit_eq (n : ℕ) :
    groverUniformState (Fin n → Bool) = uniformSuperposition n := by
  ext x; simp [Fintype.card_pi, Fintype.card_bool]

@[simp]
theorem norm_groverUniformState (α : Type*) [Fintype α] [Nonempty α] :
    ‖groverUniformState α‖ = 1 := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖groverUniformState α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [groverUniformState_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hpos),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hpos)
  nlinarith [norm_nonneg (groverUniformState α)]

/-- Non-solution state $|\bar{\omega}\rangle = \frac{1}{\sqrt{N - M}} \sum_{f(x)=0} |x\rangle$
(Eq. (19), `\label{Eq: alpha}`). -/
noncomputable def groverNonSolState {α : Type*} [Fintype α] (f : α → Bool) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun x ↦
    if f x then 0 else ((Real.sqrt ((Fintype.card α - groverMarkedCount f : ℕ) : ℝ))⁻¹ : ℂ)

/-- Solution state $|\omega\rangle = \frac{1}{\sqrt{M}} \sum_{f(x)=1} |x\rangle$
(Eq. (20), `\label{Eq: beta}`). -/
noncomputable def groverSolState {α : Type*} [Fintype α] (f : α → Bool) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun x ↦ if f x then ((Real.sqrt (groverMarkedCount f : ℝ))⁻¹ : ℂ) else 0

@[simp]
lemma groverNonSolState_apply {α : Type*} [Fintype α] (f : α → Bool) (x : α) :
    (groverNonSolState f).ofLp x =
      if f x then 0 else ((Real.sqrt ((Fintype.card α - groverMarkedCount f : ℕ) : ℝ))⁻¹ : ℂ) := by
  rfl

@[simp]
lemma groverSolState_apply {α : Type*} [Fintype α] (f : α → Bool) (x : α) :
    (groverSolState f).ofLp x =
      if f x then ((Real.sqrt (groverMarkedCount f : ℝ))⁻¹ : ℂ) else 0 := by rfl

theorem norm_groverNonSolState {α : Type*} [Fintype α] {f : α → Bool}
    (hM_lt : groverMarkedCount f < Fintype.card α) : ‖groverNonSolState f‖ = 1 := by
  have hsub : (0 : ℝ) < ((Fintype.card α - groverMarkedCount f : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hM_lt)
  have hsq : ‖groverNonSolState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : α, ‖(groverNonSolState f).ofLp x‖ ^ 2 =
        if f x = false then (((Fintype.card α - groverMarkedCount f : ℕ) : ℝ))⁻¹ else 0 := by
      intro x; cases hx : f x <;> simp [hx, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hsub)]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, card_nonSol_eq_sub, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hsub)
  nlinarith [norm_nonneg (groverNonSolState f)]

theorem norm_groverSolState {α : Type*} [Fintype α] {f : α → Bool}
    (hM_pos : 0 < groverMarkedCount f) : ‖groverSolState f‖ = 1 := by
  have hpos : (0 : ℝ) < (groverMarkedCount f : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsq : ‖groverSolState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : α, ‖(groverSolState f).ofLp x‖ ^ 2 =
        if f x = true then (groverMarkedCount f : ℝ)⁻¹ else 0 := by
      intro x; cases hx : f x <;> simp [hx, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hpos)]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hpos)
  nlinarith [norm_nonneg (groverSolState f)]

@[simp]
theorem inner_groverNonSolState_groverSolState {α : Type*} [Fintype α] (f : α → Bool) :
    ⟪groverNonSolState f, groverSolState f⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun x _ ↦ ?_; cases hx : f x <;> simp [hx]

/-- Grover half-angle $\theta / 2 = \arcsin(\sqrt{M / N})$ (Section 4.3, line 456). -/
noncomputable def groverHalfAngle (N M : ℕ) : ℝ :=
  Real.arcsin (Real.sqrt ((M : ℝ) / (N : ℝ)))

theorem sin_groverHalfAngle {N M : ℕ} (hle : M ≤ N) :
    Real.sin (groverHalfAngle N M) = Real.sqrt ((M : ℝ) / (N : ℝ)) := by
  rw [groverHalfAngle, Real.sin_arcsin]
  · exact (Real.sqrt_nonneg _).trans' (by norm_num)
  · refine Real.sqrt_le_one.mpr ?_
    by_cases hN : N = 0 <;> [subst hN; skip]
    · simp
    · exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg N)

theorem cos_groverHalfAngle {N M : ℕ} (hN : 0 < N) (hle : M ≤ N) :
    Real.cos (groverHalfAngle N M) = Real.sqrt (((N - M : ℕ) : ℝ) / (N : ℝ)) := by
  rw [groverHalfAngle, Real.cos_arcsin, Real.sq_sqrt (by positivity)]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  rw [Nat.cast_sub hle]; field_simp [hNne]

/-- Square-root spanning identity (Eq. (18), `\label{Eq: span psi}`). -/
theorem groverUniformState_eq_sqrt_span {α : Type*} [Fintype α] (f : α → Bool) :
    groverUniformState α =
      (Real.sqrt (((Fintype.card α - groverMarkedCount f : ℕ) : ℝ) / Fintype.card α) : ℂ) •
          groverNonSolState f +
        (Real.sqrt ((groverMarkedCount f : ℝ) / Fintype.card α) : ℂ) • groverSolState f := by
  ext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    groverUniformState_apply, groverNonSolState_apply, groverSolState_apply]
  cases hx : f x
  · have hlt : groverMarkedCount f < Fintype.card α := by
      have hpos : 0 < (Finset.univ.filter (fun y ↦ f y = false)).card :=
        Finset.card_pos.mpr ⟨x, by simp [hx]⟩
      rw [card_nonSol_eq_sub] at hpos; omega
    have hsub : (0 : ℝ) < ((Fintype.card α - groverMarkedCount f : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    have hne := Real.sqrt_ne_zero'.mpr hsub
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    have hr : Real.sqrt (((Fintype.card α - groverMarkedCount f : ℕ) : ℝ) / Fintype.card α) *
        (Real.sqrt ((Fintype.card α - groverMarkedCount f : ℕ) : ℝ))⁻¹ =
        (Real.sqrt (Fintype.card α : ℝ))⁻¹ := by
      rw [Real.sqrt_div (le_of_lt hsub), div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hne,
        one_mul]
    exact_mod_cast hr.symm
  · have hpos : (0 : ℝ) < (groverMarkedCount f : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, by simp [hx]⟩)
    have hne := Real.sqrt_ne_zero'.mpr hpos
    simp only [↓reduceIte, mul_zero, zero_add]
    have hr : Real.sqrt ((groverMarkedCount f : ℝ) / Fintype.card α) *
        (Real.sqrt (groverMarkedCount f : ℝ))⁻¹ =
        (Real.sqrt (Fintype.card α : ℝ))⁻¹ := by
      rw [Real.sqrt_div (le_of_lt hpos), div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hne,
        one_mul]
    exact_mod_cast hr.symm

/-- Trigonometric spanning identity $|\psi\rangle = \cos(\theta/2)|\bar{\omega}\rangle +
\sin(\theta/2)|\omega\rangle$ (Eq. (18) `\label{Eq: span psi}`, Fig. 5 `\label{fig:Grover_1_1}`).
-/
theorem groverUniformState_eq_trig_span {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) :
    groverUniformState α =
      (Real.cos (groverHalfAngle (Fintype.card α) (groverMarkedCount f)) : ℂ) •
          groverNonSolState f +
        (Real.sin (groverHalfAngle (Fintype.card α) (groverMarkedCount f)) : ℂ) •
          groverSolState f := by
  rw [cos_groverHalfAngle Fintype.card_pos (groverMarkedCount_le_card f),
    sin_groverHalfAngle (groverMarkedCount_le_card f), groverUniformState_eq_sqrt_span]

/-- Initial solution measurement probability in $|\psi\rangle$ equals $M / N$ (line 497). -/
theorem groverUniformState_sol_prob {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) :
    (∑ x ∈ Finset.univ.filter (fun x ↦ f x = true), bornProb (groverUniformState α) x) =
      (groverMarkedCount f : ℝ) / Fintype.card α := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  simp [bornProb_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hpos), groverMarkedCount,
    div_eq_mul_inv]

/-- Initial non-solution measurement probability in $|\psi\rangle$ equals $(N - M) / N$
(line 497). -/
theorem groverUniformState_nonSol_prob {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) :
    (∑ x ∈ Finset.univ.filter (fun x ↦ f x = false), bornProb (groverUniformState α) x) =
      ((Fintype.card α - groverMarkedCount f : ℕ) : ℝ) / Fintype.card α := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  simp [bornProb_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hpos), card_nonSol_eq_sub,
    div_eq_mul_inv]

/-- Tensor product $|\psi\rangle \otimes |\varphi\rangle$ adjoining a 1-qubit ancilla as
`Fin.last n` on `QubitSpace (n + 1)`. -/
noncomputable def appendQubitState {n : ℕ} (ψ : QubitSpace n) (φ : QubitSpace 1) :
    QubitSpace (n + 1) :=
  WithLp.toLp 2 fun x ↦ ψ.ofLp (x ∘ Fin.castSucc) * φ.ofLp ![x (Fin.last n)]

@[simp]
lemma appendQubitState_apply {n : ℕ} (ψ : QubitSpace n) (φ : QubitSpace 1)
    (x : Fin (n + 1) → Bool) :
    (appendQubitState ψ φ).ofLp x = ψ.ofLp (x ∘ Fin.castSucc) * φ.ofLp ![x (Fin.last n)] := by rfl

lemma appendQubitState_ket {n : ℕ} (s : Fin n → Bool) (b : Bool) :
    appendQubitState (ket s) (ket ![b]) = ket (Fin.snoc s b : Fin (n + 1) → Bool) := by
  ext x; rw [appendQubitState_apply, ket_apply, ket_apply, ket_apply]
  by_cases hx : x = (Fin.snoc s b : Fin (n + 1) → Bool)
  · subst hx
    have hs : (Fin.snoc s b : Fin (n + 1) → Bool) ∘ Fin.castSucc = s := by ext i; simp
    simp [hs]
  · simp only [hx, ↓reduceIte]
    by_cases hs : x ∘ Fin.castSucc = s
    · have hb : x (Fin.last n) ≠ b := fun hlast ↦ hx <| by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simpa using hlast
        · intro j; simpa using congrFun hs j
      have hvec : (![x (Fin.last n)] : Fin 1 → Bool) ≠ ![b] := fun hv ↦ hb (congrFun hv 0)
      simp [hs, hvec]
    · simp [hs]

private def bitOracleStep {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin (n + 1) → Bool) :
    Fin (n + 1) → Bool :=
  Function.update x (Fin.last n) (x (Fin.last n) ^^ f (x ∘ Fin.castSucc))

private lemma bitOracleStep_involutive {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Function.Involutive (bitOracleStep f) := fun x ↦ by
  have hpre : bitOracleStep f x ∘ Fin.castSucc = x ∘ Fin.castSucc := by
    ext j; simp [bitOracleStep, Fin.castSucc_ne_last]
  ext i; refine Fin.lastCases ?_ ?_ i
  · rw [bitOracleStep, hpre, Function.update_self, bitOracleStep, Function.update_self]
    cases x (Fin.last n) <;> cases f (x ∘ Fin.castSucc) <;> rfl
  · intro j; simp [bitOracleStep, Fin.castSucc_ne_last]

/-- Reversible bit-flip oracle $O$ on `QubitSpace (n + 1)` (Eq. (21), `\label{Eq:Oracle}`). -/
noncomputable def bitOracleUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) :
    QubitSpace (n + 1) ≃ₗᵢ[ℂ] QubitSpace (n + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Function.Involutive.toPerm (bitOracleStep f) (bitOracleStep_involutive f))

@[simp]
lemma bitOracleUnitary_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (Ψ : QubitSpace (n + 1))
    (x : Fin (n + 1) → Bool) :
    (bitOracleUnitary f Ψ).ofLp x =
      Ψ.ofLp (Function.update x (Fin.last n) (x (Fin.last n) ^^ f (x ∘ Fin.castSucc))) := by
  simp [bitOracleUnitary, LinearIsometryEquiv.piLpCongrLeft_apply, bitOracleStep]

/-- Basis action $O(|s\rangle|\varphi\rangle) = |s\rangle|\varphi \oplus f(s)\rangle$
(Eq. (21), `\label{Eq:Oracle}`). -/
theorem bitOracleUnitary_append_ket {n : ℕ} (f : (Fin n → Bool) → Bool) (s : Fin n → Bool)
    (b : Bool) :
    bitOracleUnitary f (appendQubitState (ket s) (ket ![b])) =
      appendQubitState (ket s) (ket ![b ^^ f s]) := by
  rw [appendQubitState_ket, appendQubitState_ket]; ext x
  rw [bitOracleUnitary_apply, ket_apply, ket_apply]
  have hinv := bitOracleStep_involutive f
  have hsnoc : bitOracleStep f (Fin.snoc s b : Fin (n + 1) → Bool) =
      (Fin.snoc s (b ^^ f s) : Fin (n + 1) → Bool) := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · have hpre : (Fin.snoc s b : Fin (n + 1) → Bool) ∘ Fin.castSucc = s := by ext j; simp
      simp [bitOracleStep, hpre]
    · intro j; simp [bitOracleStep, Fin.castSucc_ne_last]
  change (if bitOracleStep f x = (Fin.snoc s b : Fin (n + 1) → Bool) then (1 : ℂ) else 0) =
    if x = (Fin.snoc s (b ^^ f s) : Fin (n + 1) → Bool) then 1 else 0
  have heq : (bitOracleStep f x = (Fin.snoc s b : Fin (n + 1) → Bool)) ↔
      (x = (Fin.snoc s (b ^^ f s) : Fin (n + 1) → Bool)) :=
    ⟨fun h ↦ by rw [← hsnoc, ← h, hinv x], fun h ↦ by rw [h, ← hsnoc, hinv _]⟩
  simp [heq]

/-- XOR-shifted minus state identity $\frac{|0 \oplus b\rangle - |1 \oplus b\rangle}{\sqrt{2}} =
(-1)^b |-\rangle$ (Eq. (22), `\label{Eq:-XOR}`). -/
theorem ketMinus_xor_eq (b : Bool) :
    ((Real.sqrt 2)⁻¹ : ℂ) • (ket ![false ^^ b] - ket ![true ^^ b]) =
      if b then -ketMinus else ketMinus := by
  cases b
  · simp [ketMinus]
  · simp only [Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte, ketMinus]
    rw [← smul_neg, neg_sub]

/-- **Phase Kickback** (Eq. (23), `\label{eq:kickback}`): `bitOracleUnitary f` on `ψ ⊗ |-⟩`
applies `QuantumQuery.phaseFlip` to `ψ` while keeping `|-⟩` unchanged. -/
theorem bitOracleUnitary_phaseKickback {n : ℕ} (f : (Fin n → Bool) → Bool) (ψ : QubitSpace n) :
    bitOracleUnitary f (appendQubitState ψ ketMinus) =
      appendQubitState (QuantumQuery.phaseFlip (fun s ↦ f s = true) ψ) ketMinus := by
  ext x
  rw [bitOracleUnitary_apply, appendQubitState_apply, appendQubitState_apply,
    QuantumQuery.phaseFlip_apply]
  have hpre : Function.update x (Fin.last n) (x (Fin.last n) ^^ f (x ∘ Fin.castSucc)) ∘
      Fin.castSucc = x ∘ Fin.castSucc := by ext j; simp [Fin.castSucc_ne_last]
  rw [hpre, Function.update_self]
  have h01 : (![false] : Fin 1 → Bool) ≠ ![true] := fun h ↦ by have := congrFun h 0; simp at this
  cases x (Fin.last n) <;> cases f (x ∘ Fin.castSucc) <;> simp [ketMinus, ket_apply, h01, h01.symm]

/-- Basis-state Phase Kickback $O(|s\rangle|-\rangle) = (-1)^{f(s)} |s\rangle|-\rangle$
(Eq. (23), `\label{eq:kickback}`). -/
theorem bitOracleUnitary_ket_ketMinus {n : ℕ} (f : (Fin n → Bool) → Bool) (s : Fin n → Bool) :
    bitOracleUnitary f (appendQubitState (ket s) ketMinus) =
      (if f s then (-1 : ℂ) else 1) • appendQubitState (ket s) ketMinus := by
  rw [bitOracleUnitary_phaseKickback]; ext x
  by_cases hs : x ∘ Fin.castSucc = s <;> cases hf : f s <;>
    simp [hs, hf, QuantumQuery.phaseFlip_apply, ket_apply]

lemma phaseFlip_groverNonSolState {α : Type*} [Fintype α] (f : α → Bool) :
    QuantumQuery.phaseFlip (fun x ↦ f x = true) (groverNonSolState f) = groverNonSolState f := by
  ext x; cases hx : f x <;> simp [QuantumQuery.phaseFlip_apply, hx]

lemma phaseFlip_groverSolState {α : Type*} [Fintype α] (f : α → Bool) :
    QuantumQuery.phaseFlip (fun x ↦ f x = true) (groverSolState f) = -groverSolState f := by
  ext x; cases hx : f x <;> simp [QuantumQuery.phaseFlip_apply, hx]

/-- Oracle reflection in the $\{|\bar{\omega}\rangle, |\omega\rangle\}$ plane (Eq. (24)). -/
theorem phaseFlip_grover_span {α : Type*} [Fintype α] (f : α → Bool) (c₀ c₁ : ℂ) :
    QuantumQuery.phaseFlip (fun x ↦ f x = true)
        (c₀ • groverNonSolState f + c₁ • groverSolState f) =
      c₀ • groverNonSolState f - c₁ • groverSolState f := by
  rw [map_add, map_smul, map_smul, phaseFlip_groverNonSolState, phaseFlip_groverSolState,
    smul_neg, sub_eq_add_neg]

/-- Grover diffuser $2|+^n\rangle\langle +^n| - I$ on `QubitSpace n` (Section 4.3, `main.tex:568`).
-/
noncomputable def groverDiffuser (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  QuantumQuery.reflectUnitVec (uniformSuperposition n) (norm_uniformSuperposition n)

lemma groverDiffuser_def (n : ℕ) :
    groverDiffuser n =
      QuantumQuery.reflectUnitVec (uniformSuperposition n) (norm_uniformSuperposition n) := by
  rfl

/-- Mean amplitude $\mu = \frac{1}{2^n} \sum_x \alpha_x$ of an `n`-qubit state (Section 4.3,
`main.tex:568`). -/
noncomputable def meanAmplitude {n : ℕ} (ψ : QubitSpace n) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * ∑ x : Fin n → Bool, ψ.ofLp x

/-- **Diffuser Inversion About the Mean** (Eq. (25)):
$((2|+^n\rangle\langle +^n| - I)\psi)_x = 2\mu - \psi_x$. -/
theorem groverDiffuser_apply_eq_two_mul_meanAmplitude_sub {n : ℕ} (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (groverDiffuser n ψ).ofLp x = 2 * meanAmplitude ψ - ψ.ofLp x := by
  rw [groverDiffuser, QuantumQuery.reflectUnitVec_apply]
  change (2 * ⟪uniformSuperposition n, ψ⟫_ℂ) * (uniformSuperposition n).ofLp x - ψ.ofLp x =
    2 * (((2 ^ n : ℂ)⁻¹) * ∑ y : Fin n → Bool, ψ.ofLp y) - ψ.ofLp x
  rw [uniformSuperposition_apply, PiLp.inner_apply]
  have hinner :
      (∑ y : Fin n → Bool, ⟪(uniformSuperposition n).ofLp y, ψ.ofLp y⟫_ℂ) =
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ∑ y : Fin n → Bool, ψ.ofLp y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [uniformSuperposition_apply, RCLike.inner_apply, ← Complex.ofReal_inv,
      Complex.conj_ofReal, mul_comm]
  have hsq : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) =
      (2 ^ n : ℂ)⁻¹ := by
    have hr : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt (by positivity)]
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hr
  rw [hinner]
  calc 2 * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ∑ y : Fin n → Bool, ψ.ofLp y) *
          ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) - ψ.ofLp x =
      2 * ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
          ∑ y : Fin n → Bool, ψ.ofLp y) - ψ.ofLp x := by ring
    _ = 2 * ((2 ^ n : ℂ)⁻¹ * ∑ y : Fin n → Bool, ψ.ofLp y) - ψ.ofLp x := by rw [hsq]

/-- Single Grover iteration $G = (2|\psi\rangle\langle\psi| - I) O$ on `α` (Section 4.3,
`main.tex:621`). -/
noncomputable def groverIterate {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  (QuantumQuery.phaseFlip (fun x ↦ f x = true)).trans
    (QuantumQuery.reflectUnitVec (groverUniformState α) (norm_groverUniformState α))

/-- Specialization of `groverIterate` to `QubitSpace n` ($N = 2^n$). -/
noncomputable def qubitGroverIterate {n : ℕ} (f : (Fin n → Bool) → Bool) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  (QuantumQuery.phaseFlip (fun x ↦ f x = true)).trans (groverDiffuser n)

lemma qubitGroverIterate_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    qubitGroverIterate f =
      (QuantumQuery.phaseFlip (fun x ↦ f x = true)).trans (groverDiffuser n) := by rfl

@[simp]
lemma qubitGroverIterate_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (ψ : QubitSpace n) :
    qubitGroverIterate f ψ =
      groverDiffuser n (QuantumQuery.phaseFlip (fun x ↦ f x = true) ψ) := by rfl

/-- `qubitGroverIterate f` coincides with `groverIterate f` on `QubitSpace n`. -/
theorem qubitGroverIterate_eq_groverIterate {n : ℕ} (f : (Fin n → Bool) → Bool) :
    qubitGroverIterate f = groverIterate f := by
  ext ψ x
  rw [qubitGroverIterate_apply, groverIterate, LinearIsometryEquiv.trans_apply,
    groverDiffuser_def, QuantumQuery.reflectUnitVec_apply, QuantumQuery.reflectUnitVec_apply,
    groverUniformState_qubit_eq]

/-- **$k$-Step Grover Rotation Formula** (Eq. (26), `\label{EQ:Gk}`):
$G^k |\psi\rangle = \cos\left(\frac{2k+1}{2}\theta\right)|\bar{\omega}\rangle +
\sin\left(\frac{2k+1}{2}\theta\right)|\omega\rangle$. -/
theorem groverIterate_pow_uniformState {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool)
    (hM_pos : 0 < groverMarkedCount f) (hM_lt : groverMarkedCount f < Fintype.card α) (k : ℕ) :
    ((groverIterate f) ^ k) (groverUniformState α) =
      (Real.cos ((2 * (k : ℝ) + 1) *
          groverHalfAngle (Fintype.card α) (groverMarkedCount f)) : ℂ) • groverNonSolState f +
        (Real.sin ((2 * (k : ℝ) + 1) *
          groverHalfAngle (Fintype.card α) (groverMarkedCount f)) : ℂ) • groverSolState f := by
  let φ := groverHalfAngle (Fintype.card α) (groverMarkedCount f)
  let a0 := (Real.cos φ : ℂ) • groverNonSolState f + (Real.sin φ : ℂ) • groverSolState f
  have hrot := QuantumQuery.grover_iterate_pow (groverNonSolState f) (groverSolState f) φ
    (norm_groverNonSolState hM_lt) (norm_groverSolState hM_pos)
    (inner_groverNonSolState_groverSolState f)
    (QuantumQuery.phaseFlip (fun x ↦ f x = true))
    (phaseFlip_groverNonSolState f) (phaseFlip_groverSolState f)
  dsimp only at hrot
  have ha0 : groverUniformState α = a0 := groverUniformState_eq_trig_span f
  have ha0_norm : ‖a0‖ = 1 := by rw [← ha0]; exact norm_groverUniformState α
  have hG : groverIterate f =
      (QuantumQuery.phaseFlip (fun x ↦ f x = true)).trans
        (QuantumQuery.reflectUnitVec a0 ha0_norm) := by
    ext v x
    change (QuantumQuery.reflectUnitVec (groverUniformState α) (norm_groverUniformState α)
        (QuantumQuery.phaseFlip (fun x ↦ f x = true) v)).ofLp x =
      (QuantumQuery.reflectUnitVec a0 ha0_norm
        (QuantumQuery.phaseFlip (fun x ↦ f x = true) v)).ofLp x
    rw [QuantumQuery.reflectUnitVec_apply, QuantumQuery.reflectUnitVec_apply, ha0]
  calc ((groverIterate f) ^ k) (groverUniformState α)
      = ((groverIterate f) ^ k) a0 := by rw [ha0]
    _ = (((QuantumQuery.phaseFlip (fun x ↦ f x = true)).trans
          (QuantumQuery.reflectUnitVec a0 ha0_norm)) ^ k) a0 := by rw [hG]
    _ = _ := hrot k

/-- Total probability of measuring a solution after `k` Grover iterations equals
$\sin^2((2k + 1)\theta / 2)$ for all $1 \le M \le N$. -/
theorem groverIterate_marked_prob {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool)
    (hM_pos : 0 < groverMarkedCount f) (k : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x ↦ f x = true),
        bornProb (((groverIterate f) ^ k) (groverUniformState α)) x) =
      Real.sin ((2 * (k : ℝ) + 1) *
        groverHalfAngle (Fintype.card α) (groverMarkedCount f)) ^ 2 := by
  by_cases hM_lt : groverMarkedCount f < Fintype.card α
  · rw [groverIterate_pow_uniformState f hM_pos hM_lt k]
    let θh := groverHalfAngle (Fintype.card α) (groverMarkedCount f)
    have hterm : ∀ x ∈ Finset.univ.filter (fun x ↦ f x = true),
        bornProb ((Real.cos ((2 * (k : ℝ) + 1) * θh) : ℂ) • groverNonSolState f +
          (Real.sin ((2 * (k : ℝ) + 1) * θh) : ℂ) • groverSolState f) x =
          Real.sin ((2 * (k : ℝ) + 1) * θh) ^ 2 * ‖(groverSolState f).ofLp x‖ ^ 2 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [bornProb_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, groverNonSolState_apply, hx.2,
        ↓reduceIte, mul_zero, zero_add]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsol : (∑ x ∈ Finset.univ.filter (fun x ↦ f x = true),
        ‖(groverSolState f).ofLp x‖ ^ 2) = 1 := by
      have h1 : ‖groverSolState f‖ ^ 2 = 1 := by rw [norm_groverSolState hM_pos, one_pow]
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ _)] at h1
      · exact h1
      · intro x _ hx; rw [Finset.mem_filter] at hx; simp [not_and.mp hx (Finset.mem_univ x)]
    rw [hsol, mul_one]
  · have hM_eq : groverMarkedCount f = Fintype.card α :=
      le_antisymm (groverMarkedCount_le_card f) (not_lt.mp hM_lt)
    have hfilter : Finset.univ.filter (fun x ↦ f x = true) = Finset.univ :=
      Finset.eq_univ_of_card _ hM_eq
    have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hangle : groverHalfAngle (Fintype.card α) (groverMarkedCount f) = Real.pi / 2 := by
      rw [hM_eq, groverHalfAngle, div_self (ne_of_gt hcard_pos), Real.sqrt_one, Real.arcsin_one]
    have hsin1 : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
      rw [show (2 * (k : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hfilter, sum_bornProb_eq_norm_sq, LinearIsometryEquiv.norm_map, norm_groverUniformState,
      one_pow, hangle, hsin1]

/-- Grover near-peak iteration count $K = \lfloor \pi / (2\theta) \rfloor$ (lines 628–631). -/
noncomputable def groverNearPeakSteps (θ : ℝ) : ℕ :=
  Nat.floor (Real.pi / (2 * θ))

/-- **Grover Iteration Bound** $K \le \lceil \frac{\pi}{4}\sqrt{\frac{N}{M}} \rceil$
(Eq. (27), `\label{eq:K}`). -/
theorem groverNearPeakSteps_le_ceil_sqrt {N M : ℕ} (hM : 0 < M) (hle : M ≤ N) :
    groverNearPeakSteps (2 * groverHalfAngle N M) ≤
      Nat.ceil ((Real.pi / 4) * Real.sqrt ((N : ℝ) / (M : ℝ))) := by
  have hN : 0 < N := lt_of_lt_of_le hM hle
  let t := Real.sqrt ((M : ℝ) / (N : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let φ := groverHalfAngle N M
  have hφ_nn : 0 ≤ φ := Real.arcsin_nonneg.mpr (le_of_lt ht_pos)
  have ht_le_φ : t ≤ φ := by
    rw [show t = Real.sin φ from (sin_groverHalfAngle hle).symm]
    exact Real.sin_le hφ_nn
  have hbound : Real.pi / (2 * (2 * φ)) ≤ (Real.pi / 4) * Real.sqrt ((N : ℝ) / (M : ℝ)) := by
    have hdiv : Real.pi / (2 * (2 * φ)) ≤ Real.pi / (4 * t) :=
      div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) (by linarith)
    have hinv : t⁻¹ = Real.sqrt ((N : ℝ) / (M : ℝ)) := by dsimp [t]; rw [← Real.sqrt_inv, inv_div]
    calc Real.pi / (2 * (2 * φ)) ≤ Real.pi / (4 * t) := hdiv
      _ = (Real.pi / 4) * t⁻¹ := by ring
      _ = (Real.pi / 4) * Real.sqrt ((N : ℝ) / (M : ℝ)) := by rw [hinv]
  exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono hbound)

/-- Default BBHT window growth factor $\lambda = 8 / 7$ (Algorithm `\label{alg:ExponentialSearch}`,
line 642). -/
noncomputable def bbhtDefaultLambda : ℝ := 8 / 7

/-- Admissibility of $\lambda = 8 / 7 \in (1, 4 / 3)$ (Algorithm 1 comment, line 643). -/
theorem bbhtDefaultLambda_mem_interval :
    1 < bbhtDefaultLambda ∧ bbhtDefaultLambda < 4 / 3 := by dsimp [bbhtDefaultLambda]; norm_num

/-- BBHT window update $m \leftarrow \min(\lambda m, N)$ (Algorithm 1, line 651). -/
noncomputable def bbhtNextWindow (lam : ℝ) (N : ℕ) (m : ℝ) : ℝ :=
  min (lam * m) (N : ℝ)

lemma bbhtNextWindow_le_card (lam : ℝ) (N : ℕ) (m : ℝ) :
    bbhtNextWindow lam N m ≤ (N : ℝ) := min_le_right _ _

lemma le_bbhtNextWindow {lam m : ℝ} {N : ℕ} (hlam : 1 ≤ lam) (hm0 : 0 ≤ m) (hmN : m ≤ (N : ℝ)) :
    m ≤ bbhtNextWindow lam N m := le_min (by nlinarith) hmN

/-- **BBHT Uniform-Window Success Probability Lower Bound ($\ge 1 / 4$)** under
$1 \le m \sin(\theta / 2)$ (`m ≥ √(N / M)`). -/
theorem bbht_avg_marked_prob_ge_quarter {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool)
    (hM_pos : 0 < groverMarkedCount f) {m : ℕ} (hm : 1 ≤ m)
    (hmsin : 1 ≤ (m : ℝ) *
      Real.sin (groverHalfAngle (Fintype.card α) (groverMarkedCount f))) :
    (1 / 4 : ℝ) ≤
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
        ∑ x ∈ Finset.univ.filter (fun x ↦ f x = true),
          bornProb (((groverIterate f) ^ j) (groverUniformState α)) x := by
  simp_rw [groverIterate_marked_prob f hM_pos]
  have hθ_pos : 0 < groverHalfAngle (Fintype.card α) (groverMarkedCount f) :=
    Real.arcsin_pos.mpr (Real.sqrt_pos.mpr
      (div_pos (Nat.cast_pos.mpr hM_pos) (Nat.cast_pos.mpr Fintype.card_pos)))
  exact QuantumQuery.grover_trig_avg_ge_quarter hm hθ_pos (Real.arcsin_le_pi_div_two _) hmsin

/-- **BBHT Uniform-Window Bound ($\ge 1 / 4$)** under $1 \le m \sin \theta$. -/
theorem bbht_avg_marked_prob_ge_quarter_of_sin_two_mul {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) (hM_pos : 0 < groverMarkedCount f) {m : ℕ} (hm : 1 ≤ m)
    (hmsin : 1 ≤ (m : ℝ) *
      Real.sin (2 * groverHalfAngle (Fintype.card α) (groverMarkedCount f))) :
    (1 / 4 : ℝ) ≤
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
        ∑ x ∈ Finset.univ.filter (fun x ↦ f x = true),
          bornProb (((groverIterate f) ^ j) (groverUniformState α)) x := by
  simp_rw [groverIterate_marked_prob f hM_pos]
  let φ := groverHalfAngle (Fintype.card α) (groverMarkedCount f)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsin2_pos : 0 < Real.sin (2 * φ) := by
    by_contra hnot
    have hle : Real.sin (2 * φ) ≤ 0 := not_lt.mp hnot
    linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hm_pos) hle]
  rw [QuantumQuery.grover_trig_avg_eq m (ne_of_gt hsin2_pos), le_inv_mul_iff₀ hm_pos]
  have hquot : Real.sin (4 * (m : ℝ) * φ) / (4 * Real.sin (2 * φ)) ≤ (m : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    calc Real.sin (4 * (m : ℝ) * φ) * 4 ≤ 1 * 4 :=
          mul_le_mul_of_nonneg_right (Real.sin_le_one _) (by norm_num)
      _ ≤ (m : ℝ) * Real.sin (2 * φ) * 4 := by linarith
      _ = (m : ℝ) * (4 * Real.sin (2 * φ)) := by ring
  linarith

/-- Geometric query-budget bound across `K` BBHT stages:
$\sum_{t=0}^{K-1} (8 / 7)^t \le 7 (8 / 7)^K$. -/
theorem bbht_geom_sum_le (K : ℕ) :
    ∑ t ∈ Finset.range K, (8 / 7 : ℝ) ^ t ≤ 7 * (8 / 7 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) k]

/-- General BBHT geometric query-budget bound for any growth factor $\lambda \in (1, 4 / 3)$
(Section 4.3, line 643): $0 < 1 - \frac{3}{4}\lambda$ and
$\sum_{t=0}^{K-1} \lambda^t \le (\lambda - 1)^{-1} \lambda^K$. -/
theorem bbht_geom_sum_le_of_mem_interval {lam : ℝ} (hlo : 1 < lam) (hhi : lam < 4 / 3) (K : ℕ) :
    0 < 1 - (3 / 4 : ℝ) * lam ∧
    ∑ t ∈ Finset.range K, lam ^ t ≤ (lam - 1)⁻¹ * lam ^ K := by
  have hpos : 0 < lam - 1 := sub_pos.mpr hlo
  refine ⟨by linarith [hhi], (le_inv_mul_iff₀ hpos).mpr ?_⟩
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    nlinarith [pow_nonneg (by linarith [hlo] : (0 : ℝ) ≤ lam) k]

/-! ### Section 4.4: Grover's Adaptive Search (Algorithm 2) -/

/-- Threshold-improving oracle for Grover's Adaptive Search (Algorithm `\label{alg:GAS}`,
lines 659 and 667). -/
def gasImprovingOracle {α : Type*} (f : α → Bool) (T : α → ℕ) (τ x : α) : Bool :=
  f x && decide (T x < T τ)

/-- Single threshold-update step of Grover's Adaptive Search (Algorithm 2, lines 669–671). -/
def gasStepUpdate {α : Type*} (f : α → Bool) (T : α → ℕ) (τ cand : α) : α :=
  if f cand && decide (T cand < T τ) then cand else τ

/-- Multi-step threshold trajectory of Grover's Adaptive Search. -/
def gasRunSteps {α : Type*} (f : α → Bool) (T : α → ℕ) (τ₀ : α) (cands : List α) : α :=
  cands.foldl (gasStepUpdate f T) τ₀

/-- Optimality predicate for Grover's Adaptive Search (Section 4.4, line 659). -/
def IsGASOptimal {α : Type*} (f : α → Bool) (T : α → ℕ) (τ : α) : Prop :=
  f τ = true ∧ ∀ x : α, f x = true → T τ ≤ T x

/-- Cost monotonicity of a GAS update step: $T(\tau_{\mathrm{next}}) \le T(\tau)$. -/
theorem gasStepUpdate_cost_le {α : Type*} (f : α → Bool) (T : α → ℕ) (τ cand : α) :
    T (gasStepUpdate f T τ cand) ≤ T τ := by
  dsimp [gasStepUpdate]; split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact le_of_lt h.2
  · exact le_rfl

/-- Feasibility preservation of a GAS update step. -/
theorem gasStepUpdate_feasible {α : Type*} (f : α → Bool) (T : α → ℕ) {τ : α} (cand : α)
    (hτ : f τ = true) : f (gasStepUpdate f T τ cand) = true := by
  dsimp [gasStepUpdate]; split_ifs with h
  · simp only [Bool.and_eq_true] at h; exact h.1
  · exact hτ

/-- Strict cost descent when a valid candidate satisfies $T(\mathrm{cand}) < T(\tau)$. -/
theorem gasStepUpdate_cost_lt {α : Type*} (f : α → Bool) (T : α → ℕ) {τ cand : α}
    (hf : f cand = true) (hT : T cand < T τ) : T (gasStepUpdate f T τ cand) < T τ := by
  simp [gasStepUpdate, hf, hT]

/-- Multi-step cost monotonicity of Grover's Adaptive Search. -/
theorem gasRunSteps_cost_le {α : Type*} (f : α → Bool) (T : α → ℕ) (τ₀ : α) (cands : List α) :
    T (gasRunSteps f T τ₀ cands) ≤ T τ₀ := by
  induction cands generalizing τ₀ with
  | nil => exact le_rfl
  | cons c cs ih => exact (ih (gasStepUpdate f T τ₀ c)).trans (gasStepUpdate_cost_le f T τ₀ c)

/-- Fixed-point optimality characterization of `gasStepUpdate`. -/
theorem forall_gasStepUpdate_eq_iff {α : Type*} (f : α → Bool) (T : α → ℕ) (τ : α) :
    (∀ cand : α, gasStepUpdate f T τ cand = τ) ↔ ¬ ∃ x : α, f x = true ∧ T x < T τ := by
  constructor
  · intro hfix ⟨x, hfx, hTx⟩
    have hxeq : x = τ := by simpa [gasStepUpdate, hfx, hTx] using hfix x
    subst hxeq; exact Nat.lt_irrefl _ hTx
  · intro hno cand; dsimp [gasStepUpdate]; split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact False.elim (hno ⟨cand, h.1, h.2⟩)
    · rfl

theorem isGASOptimal_iff_fixedPoint {α : Type*} (f : α → Bool) (T : α → ℕ) {τ : α}
    (hτ : f τ = true) : IsGASOptimal f T τ ↔ ∀ cand : α, gasStepUpdate f T τ cand = τ := by
  rw [forall_gasStepUpdate_eq_iff]; dsimp [IsGASOptimal]
  exact ⟨fun ⟨_, hmin⟩ ⟨x, hfx, hTx⟩ ↦ not_lt_of_ge (hmin x hfx) hTx,
    fun hno ↦ ⟨hτ, fun x hfx ↦ not_lt.mp fun hlt ↦ hno ⟨x, hfx, hlt⟩⟩⟩

/-- Constant-repetition success-probability amplification $1 - (1 - p)^r \ge 1 - (1 / 2)^r$
(Section 4.4, line 659). -/
theorem gas_repeat_success_prob_ge {p : ℝ} (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (r : ℕ) :
    1 - (1 / 2 : ℝ) ^ r ≤ 1 - (1 - p) ^ r := by
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1 / 2) r]

/-- Dürr–Høyer outer-loop runtime bound $22.5 \sqrt{N} + 1.4 \log^2 N$ (Algorithm 2, line 665). -/
noncomputable def durrHoyerBudget (N : ℕ) : ℝ :=
  22.5 * Real.sqrt (N : ℝ) + 1.4 * Real.log (N : ℝ) ^ 2

theorem durrHoyerBudget_pos {N : ℕ} (hN : 1 ≤ N) : 0 < durrHoyerBudget N := by
  dsimp [durrHoyerBudget]
  linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N), sq_nonneg (Real.log (N : ℝ))]

end Papers.arxiv_2410_16231
