module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijiang Ma, Tan Chye Cheah, "Quantum
   evolutionary algorithm for TSP combinatorial optimisation problem", arXiv:2409.13788,
   https://arxiv.org/abs/2409.13788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13788.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Gates, Initialization, Revolving Updates, and Binary Encoding (`arXiv:2409.13788`)

Formalizes the quantum-computing background (§1.1.1), multi-qubit chromosome representation
(Eq. (1)), Hadamard and rotation-gate initialization (Eqs. (2)–(4)), quantum mutation (§3.1.6),
quantum revolving gate update (Eqs. (5)–(6)), dynamic angular step-size schedule (§3.2.3), and
binary city encoding analysis (§3.1.1) from `paper.md`.

## Main results

* `hadamardGate_ketZero`, `hadamardGate_ketOne_measureProb`: Hadamard gate creates equal `1/2`
  superposition probabilities from `|0⟩` and `|1⟩` (§1.1.1, Eq. (2)).
* `pauliXGate_ket`, `pauliYGate_ketZero`, `pauliYGate_ketOne`, `pauliZGate_ketZero`,
  `pauliZGate_ketOne`, `cnotGate_ket`, `toffoliGate_ket`, `fredkinGate_ket_control_false`,
  `fredkinGate_ket_control_true`: basis actions of all §1.1.1 quantum gates.
* `QuantumChromosome.norm_toQubits`, `QuantumChromosome.measure_toQubits_eq_prod`: normalization
  over `2ᵐ` basis states and factorized Born rule for Eq. (1).
* `Qubit.init_probZero`, `Qubit.init_probOne`, `Qubit.init_collapse_bias_on_Ioo`: exact Eq. (4)
  probabilities and proof that `θ ∈ (0, π / 2)` strictly biases collapse toward `|1⟩`.
* `Qubit.toQubits1_swap`, `Qubit.toQubits1_rotate`, `Qubit.rotate_pos_probOne_lt`,
  `Qubit.rotate_neg_probZero_lt`, `Qubit.rotate_second_quadrant_counterexample`: mutation/rotation
  unitary equivalence, first-quadrant monotone convergence, and second-quadrant sign counterexample.
* `dynamicStepSize_pos`, `dynamicStepSize_strictAnti`, `dynamicStepSize_tendsto_zero`: properties
  of the §3.2.3 angular step-size schedule.
* `bitsToNat_bijective`, `floor_log2_not_surjective_of_not_pow_two`,
  `tsplib_floor_log2_capacities`, `clog2_encoding_minimal`: impossibility of `n = ⌊log₂ N⌋` for
  non-powers of 2 (including `Burma 14`, `Bayg 29`, `Att 48`) and sharp minimality of
  `n = ⌈log₂ N⌉`.
-/

public section

namespace Papers.arxiv_2409_13788

open scoped BigOperators Matrix
open Cslib.Quantum Filter Topology

private theorem unitaryEquiv_ket_apply {k : ℕ} (U : Gate k) (x y : Fin k → Bool) :
    (unitaryEquiv U (ket x)).ofLp y = (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro z _ hz
    simp [ket_apply, hz]
  · intro h; exact absurd (Finset.mem_univ x) h

/-! ### §1.1.1 Quantum gates and Eq. (2) Hadamard superposition -/

/-- The Hadamard gate is involutive (`H² = I`), recalled from
`Cslib.Quantum.Gate.hadamard_mul_self`. -/
theorem hadamardGate_mul_self : hadamardGate * hadamardGate = 1 :=
  Gate.hadamard_mul_self

/-- Eq. (2) (`paper.md`, §3.1.1 L125–127): applying the Hadamard gate to `|0⟩` produces the
equal-superposition state `plusState = (1/√2)(|0⟩ + |1⟩)`. -/
theorem hadamardGate_ketZero :
    unitaryEquiv hadamardGate (ket (fun _ : Fin 1 => false)) = Qubit.plusState.toQubits1 := by
  ext y
  rw [unitaryEquiv_ket_apply, Gate.hadamard_apply]
  cases hy : y 0 <;> simp [Qubit.toQubits1_apply, hy]

/-- Measurement of `H|0⟩` yields `|0⟩` and `|1⟩` each with probability `1/2`
(`paper.md`, §1.1.1 L32, §3.1.1 L123). -/
theorem hadamardGate_ketZero_measureProb (b : Bool) :
    measureProb (unitaryEquiv hadamardGate (ket (fun _ : Fin 1 => false))) {fun _ => b} =
      1 / 2 := by
  rw [hadamardGate_ketZero, measureProb]
  simp only [Finset.sum_singleton, Qubit.toQubits1_apply, Qubit.plusState_α, Qubit.plusState_β,
    ite_self, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Measurement of `H|1⟩` also yields `|0⟩` and `|1⟩` each with probability `1/2`
(`paper.md`, §1.1.1 L32). -/
theorem hadamardGate_ketOne_measureProb (b : Bool) :
    measureProb (unitaryEquiv hadamardGate (ket (fun _ : Fin 1 => true))) {fun _ => b} =
      1 / 2 := by
  rw [measureProb, Finset.sum_singleton, unitaryEquiv_ket_apply, Gate.hadamard_apply]
  cases b <;>
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The Pauli-X (NOT) gate flips `|b⟩` to `|¬b⟩` (`paper.md`, §1.1.1 L34). -/
theorem pauliXGate_ket (b : Bool) :
    unitaryEquiv pauliXGate (ket (fun _ : Fin 1 => b)) = ket (fun _ : Fin 1 => !b) := by
  ext y
  rw [unitaryEquiv_ket_apply, pauliXGate_apply, ket_apply]

/-- The Pauli-Y gate maps `|0⟩ ↦ i|1⟩` (`paper.md`, §1.1.1 L34). -/
theorem pauliYGate_ketZero :
    unitaryEquiv pauliYGate (ket (fun _ : Fin 1 => false)) =
      Complex.I • ket (fun _ : Fin 1 => true) := by
  ext y
  rw [unitaryEquiv_ket_apply, pauliYGate_apply, pauliYMatrix_apply]
  cases hy : y 0
  · have hne : y ≠ (fun _ : Fin 1 => true) := fun h => by
      have := congr_fun h 0; simp [hy] at this
    simp [ket_apply, hne]
  · have heq : y = (fun _ : Fin 1 => true) := funext fun i => by fin_cases i; exact hy
    simp [heq, ket_apply]

/-- The Pauli-Y gate maps `|1⟩ ↦ -i|0⟩` (`paper.md`, §1.1.1 L34). -/
theorem pauliYGate_ketOne :
    unitaryEquiv pauliYGate (ket (fun _ : Fin 1 => true)) =
      (-Complex.I) • ket (fun _ : Fin 1 => false) := by
  ext y
  rw [unitaryEquiv_ket_apply, pauliYGate_apply, pauliYMatrix_apply]
  cases hy : y 0
  · have heq : y = (fun _ : Fin 1 => false) := funext fun i => by fin_cases i; exact hy
    simp [heq, ket_apply]
  · have hne : y ≠ (fun _ : Fin 1 => false) := fun h => by
      have := congr_fun h 0; simp [hy] at this
    simp [ket_apply, hne]

/-- The Pauli-Z gate leaves `|0⟩` unchanged (`paper.md`, §1.1.1 L34). -/
theorem pauliZGate_ketZero :
    unitaryEquiv pauliZGate (ket (fun _ : Fin 1 => false)) = ket (fun _ : Fin 1 => false) := by
  ext y
  rw [unitaryEquiv_ket_apply, pauliZGate_apply, pauliZ_apply, ket_apply]
  cases hy : y 0
  · have heq : y = (fun _ : Fin 1 => false) := funext fun i => by fin_cases i; exact hy
    simp [heq]
  · have hne : y ≠ (fun _ : Fin 1 => false) := fun h => by
      have := congr_fun h 0; simp [hy] at this
    simp [hne]

/-- The Pauli-Z gate introduces a `-1` phase on `|1⟩` (`paper.md`, §1.1.1 L34). -/
theorem pauliZGate_ketOne :
    unitaryEquiv pauliZGate (ket (fun _ : Fin 1 => true)) = -(ket (fun _ : Fin 1 => true)) := by
  ext y
  rw [unitaryEquiv_ket_apply, pauliZGate_apply, pauliZ_apply]
  cases hy : y 0
  · have hne : y ≠ (fun _ : Fin 1 => true) := fun h => by
      have := congr_fun h 0; simp [hy] at this
    simp [ket_apply, hne]
  · have heq : y = (fun _ : Fin 1 => true) := funext fun i => by fin_cases i; exact hy
    simp [heq, ket_apply]

/-- The CNOT gate flips the target bit iff the control bit is `true` (`paper.md`, §1.1.1 L36). -/
theorem cnotGate_ket (x : Fin 2 → Bool) :
    unitaryEquiv cnotGate (ket x) = ket (Function.update x 1 (x 1 ^^ x 0)) := by
  ext y
  rw [unitaryEquiv_ket_apply, cnotGate_apply, ket_apply]

/-- The Toffoli gate flips the third bit iff both control bits are `true`
(`paper.md`, §1.1.1 L36). -/
theorem toffoliGate_ket (x : Fin 3 → Bool) :
    unitaryEquiv toffoliGate (ket x) = ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  ext y
  rw [unitaryEquiv_ket_apply, toffoliGate_apply, ket_apply]

/-- The Fredkin (controlled-SWAP) gate leaves the target bits unchanged when control bit 0 is
`false` (`paper.md`, §1.1.1 L36–37). -/
theorem fredkinGate_ket_control_false (x : Fin 3 → Bool) (h0 : x 0 = false) :
    unitaryEquiv fredkinGate (ket x) = ket x := by
  ext y
  rw [unitaryEquiv_ket_apply, fredkinGate_apply, ket_apply]
  have hfix : fredkinFun x = x := by
    funext i
    rw [fredkinFun_apply, h0]
    rfl
  rw [hfix]

/-- The Fredkin (controlled-SWAP) gate swaps bits 1 and 2 when control bit 0 is `true`
(`paper.md`, §1.1.1 L36–37). -/
theorem fredkinGate_ket_control_true (x : Fin 3 → Bool) (h0 : x 0 = true) :
    unitaryEquiv fredkinGate (ket x) =
      ket (fun i : Fin 3 => if i = 1 then x 2 else if i = 2 then x 1 else x 0) := by
  ext y
  rw [unitaryEquiv_ket_apply, fredkinGate_apply, ket_apply]
  have hswap : fredkinFun x =
      (fun i : Fin 3 => if i = 1 then x 2 else if i = 2 then x 1 else x 0) := by
    funext i
    rw [fredkinFun_apply, h0]
    rfl
  rw [hswap]

/-- The Fredkin gate is its own inverse (`Fredkin² = I`). -/
theorem fredkinGate_mul_self : fredkinGate * fredkinGate = 1 := by
  apply Subtype.ext
  ext y x
  change ((fredkinGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
      (fredkinGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) y x =
    (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fredkinFun x)]
  · rw [fredkinGate_apply (fredkinFun x) x]
    simp only [↓reduceIte, mul_one, fredkinGate_apply, fredkinFun_involutive x]
  · intro z _ hz
    rw [fredkinGate_apply z x]
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### §3.1.1 Eq. (1) Multi-qubit chromosome superposition and Born rule -/

/-- An `m`-qubit chromosome spans `2ᵐ` simultaneous computational basis states
(`paper.md`, §3.1.1 L108). -/
theorem QuantumChromosome.card_basis_states (m : ℕ) :
    Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

/-- The squared amplitudes of the `2ᵐ` basis states of an `m`-qubit chromosome sum to `1`
(`paper.md`, §3.1.1 Eq. (1)). -/
theorem QuantumChromosome.sum_sq_norm_toQubits {m : ℕ} (c : QuantumChromosome m) :
    ∑ x : Fin m → Bool, ‖c.toQubits.ofLp x‖ ^ 2 = 1 := by
  have hfactor :
      ∀ x : Fin m → Bool,
        ‖c.toQubits.ofLp x‖ ^ 2 =
          ∏ j : Fin m, if x j then (c.qubits j).probOne else (c.qubits j).probZero := by
    intro x
    rw [QuantumChromosome.toQubits_apply, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases x j <;>
      simp [Qubit.probZero_eq, Qubit.probOne_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) =>
    if b then (c.qubits j).probOne else (c.qubits j).probZero)]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [add_comm]
  exact (c.qubits j).probZero_add_probOne

/-- Every `m`-qubit chromosome embeds as a unit vector in `Cslib.Quantum.Qubits m`. -/
theorem QuantumChromosome.norm_toQubits {m : ℕ} (c : QuantumChromosome m) :
    ‖c.toQubits‖ = 1 := by
  have hsq : ‖c.toQubits‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact c.sum_sq_norm_toQubits
  nlinarith [norm_nonneg c.toQubits]

/-- Measuring a product-state `m`-qubit chromosome yields the product of single-qubit Born
probabilities (`paper.md`, §3.1.1 Eq. (1), §3.1.2). -/
theorem QuantumChromosome.measure_toQubits_eq_prod {m : ℕ} (c : QuantumChromosome m)
    (x : Fin m → Bool) :
    Cslib.Quantum.measure c.toQubits c.norm_toQubits x =
      ∏ j : Fin m, (c.qubits j).measurePMF (x j) := by
  rw [Cslib.Quantum.measure_apply, QuantumChromosome.toQubits_apply, norm_prod, ← Finset.prod_pow]
  have hnonneg :
      ∀ j ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ ‖if x j = true then ((c.qubits j).β : ℂ) else ((c.qubits j).α : ℂ)‖ ^ 2 := by
    intro j _
    exact sq_nonneg _
  rw [ENNReal.ofReal_prod_of_nonneg hnonneg]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hx : x j
  · simp [Qubit.measurePMF_apply_false, Qubit.probZero_eq, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  · simp [Qubit.measurePMF_apply_true, Qubit.probOne_eq, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]

/-! ### §3.1.1 Eqs. (3)–(4) Rotation matrices, initialization, and collapse bias -/

/-- Rotation matrices satisfy the additive group law `U(θ₁) U(θ₂) = U(θ₁ + θ₂)`
(`paper.md`, §3.1.1 Eq. (3), §3.1.7 Eq. (5)). -/
theorem rotationMatrix_mul (θ₁ θ₂ : ℝ) :
    rotationMatrix θ₁ * rotationMatrix θ₂ = rotationMatrix (θ₁ + θ₂) := by
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, rotationMatrix_ff, rotationMatrix_ft,
      rotationMatrix_tf, rotationMatrix_tt, Real.cos_add, Real.sin_add] <;> ring

/-- Every rotation matrix `U(θ)` is orthogonal (`U(θ)ᵀ U(θ) = I`). -/
theorem rotationMatrix_transpose_mul_self (θ : ℝ) :
    (rotationMatrix θ)ᵀ * rotationMatrix θ = 1 := by
  ext b c
  have hcs := Real.cos_sq_add_sin_sq θ
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_bool,
      rotationMatrix_ff, rotationMatrix_ft, rotationMatrix_tf, rotationMatrix_tt,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- Every rotation matrix `U(θ)` has determinant `1` (`U(θ) ∈ SO(2)`). -/
theorem rotationMatrix_det (θ : ℝ) : (rotationMatrix θ).det = 1 := by
  rw [Matrix.det_apply]
  have huniv :
      (Finset.univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap false true} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : σ false
    · left
      ext b
      cases b
      · exact hf
      · by_contra h
        have ht : σ true = false := by cases h' : σ true <;> simp_all
        exact absurd (σ.injective (hf.trans ht.symm)) (by decide)
    · right
      ext b
      cases b
      · simp [hf]
      · by_contra h
        have ht : σ true = true := by cases h' : σ true <;> simp_all
        exact absurd (σ.injective (hf.trans ht.symm)) (by decide)
  have hne : (1 : Equiv.Perm Bool) ≠ Equiv.swap false true := by
    intro h
    have := Equiv.congr_fun h false
    simp at this
  rw [huniv, Finset.sum_pair hne]
  simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : false ≠ true),
    Fintype.prod_bool, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right, rotationMatrix_ff, rotationMatrix_ft, rotationMatrix_tf,
    rotationMatrix_tt, Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination hcs

/-- Exact Eq. (4) amplitudes `(α, β) = U(θ)(H|0⟩)` (`paper.md`, §3.1.1 L137–142). -/
theorem Qubit.init_α (θ : ℝ) :
    (Qubit.init θ).α = (Real.cos θ - Real.sin θ) * (Real.sqrt 2)⁻¹ := by
  rw [Qubit.init_eq_rotate_plusState, Qubit.rotate_α, Qubit.plusState_α, Qubit.plusState_β]
  ring

theorem Qubit.init_β (θ : ℝ) :
    (Qubit.init θ).β = (Real.sin θ + Real.cos θ) * (Real.sqrt 2)⁻¹ := by
  rw [Qubit.init_eq_rotate_plusState, Qubit.rotate_β, Qubit.plusState_α, Qubit.plusState_β]
  ring

/-- Exact `|0⟩` measurement probability of Eq. (4) initialization: `α² = (1 - sin(2θ)) / 2`. -/
theorem Qubit.init_probZero (θ : ℝ) :
    (Qubit.init θ).probZero = (1 - Real.sin (2 * θ)) / 2 := by
  rw [Qubit.probZero_eq, Qubit.init_α, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sin_two_mul]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Exact `|1⟩` measurement probability of Eq. (4) initialization: `β² = (1 + sin(2θ)) / 2`. -/
theorem Qubit.init_probOne (θ : ℝ) :
    (Qubit.init θ).probOne = (1 + Real.sin (2 * θ)) / 2 := by
  rw [Qubit.probOne_eq, Qubit.init_β, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sin_two_mul]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Probability gap of Eq. (4) initialization: `β² - α² = sin(2θ)`. -/
theorem Qubit.init_probOne_sub_probZero (θ : ℝ) :
    (Qubit.init θ).probOne - (Qubit.init θ).probZero = Real.sin (2 * θ) := by
  rw [Qubit.init_probOne, Qubit.init_probZero]
  ring

/-- Collapse bias of Eq. (4) initialization on the paper's initialization interval `θ ∈ (0, π / 2)`
(`paper.md`, §3.1.1 L129, §3.1.2 L147): `α² < 1/2 < β²`, so comparing `α²` and `β²` always
collapses the initialized qubit to `|1⟩`. -/
theorem Qubit.init_collapse_bias_on_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    (Qubit.init θ).probZero < 1 / 2 ∧
      1 / 2 < (Qubit.init θ).probOne ∧
      (Qubit.init θ).collapse = true := by
  have hsin : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h0' : (Qubit.init θ).probZero < 1 / 2 := by
    rw [Qubit.init_probZero]; linarith
  have h1' : 1 / 2 < (Qubit.init θ).probOne := by
    rw [Qubit.init_probOne]; linarith
  refine ⟨h0', h1', (Qubit.collapse_eq_true_iff _).mpr (lt_trans h0' h1')⟩

/-- At `θ = 0`, Eq. (4) initialization reduces to `plusState` with equal probabilities `1/2`. -/
theorem Qubit.init_zero : Qubit.init 0 = Qubit.plusState := by
  ext <;> simp [Qubit.init_α, Qubit.init_β]

/-- Printed Eq. (4) discrepancy witness (`paper.md`, §3.1.1 L137–142): multiplying `U(θ)` by `H`
and applying to `|0⟩ = (1, 0)` reproduces `Qubit.init θ`, whereas the unapplied matrix product
`U(θ) H` on the printed RHS of Eq. (4) is a `2 × 2` matrix with nonzero second column (e.g.
`(U(0) H)_{0,1} = 1/√2 ≠ 0`). -/
theorem eq4_matrix_mul_hadamard_apply_ketZero (θ : ℝ) :
    ((rotationMatrix θ * hadamardReal) *ᵥ fun b => if b then (0 : ℝ) else 1) false =
      (Qubit.init θ).α ∧
    ((rotationMatrix θ * hadamardReal) *ᵥ fun b => if b then (0 : ℝ) else 1) true =
      (Qubit.init θ).β ∧
    (rotationMatrix 0 * hadamardReal) false true ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct]
    simp only [Fintype.sum_bool, Matrix.mul_apply, rotationMatrix_ff, rotationMatrix_ft,
      hadamardReal_apply, Qubit.init_α, Bool.false_eq_true, ↓reduceIte, Bool.and_self,
      Bool.false_and, Bool.and_false, mul_zero, mul_one, zero_add]
    ring
  · rw [Matrix.mulVec, dotProduct]
    simp only [Fintype.sum_bool, Matrix.mul_apply, rotationMatrix_tf, rotationMatrix_tt,
      hadamardReal_apply, Qubit.init_β, Bool.false_eq_true, ↓reduceIte, Bool.and_self,
      Bool.true_and, mul_zero, mul_one, zero_add]
    ring
  · simp [Matrix.mul_apply]

/-! ### §3.1.6 Quantum mutation (amplitude exchange = Pauli-X) -/

/-- Quantum mutation is an involution (`swap (swap q) = q`) (`paper.md`, §3.1.6 L172). -/
theorem Qubit.swap_swap (q : Qubit) : q.swap.swap = q := by
  ext <;> simp

/-- Quantum mutation exchanges the `|0⟩` and `|1⟩` measurement probabilities. -/
theorem Qubit.probZero_swap (q : Qubit) : q.swap.probZero = q.probOne := by
  rw [Qubit.probZero_eq, Qubit.probOne_eq, Qubit.swap_α]

theorem Qubit.probOne_swap (q : Qubit) : q.swap.probOne = q.probZero := by
  rw [Qubit.probOne_eq, Qubit.probZero_eq, Qubit.swap_β]

/-- Quantum amplitude-swap mutation equals applying the Pauli-X gate in `Cslib.Quantum.Qubits 1`
(`paper.md`, §3.1.6 L172). -/
theorem Qubit.toQubits1_swap (q : Qubit) :
    q.swap.toQubits1 = unitaryEquiv pauliXGate q.toQubits1 := by
  ext y
  rw [Qubit.toQubits1_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp_rw [pauliXGate_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => !y 0)]
  · have hy : y = fun _ : Fin 1 => !(!y 0) := by
      funext i; fin_cases i; simp
    have hite : (if y = fun _ : Fin 1 => !(!y 0) then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h => absurd hy h
    rw [hite, one_mul, Qubit.toQubits1_apply]
    cases y 0 <;> simp
  · intro x _ hx
    have hne : y ≠ fun _ : Fin 1 => !x 0 := by
      intro h
      apply hx
      funext i; fin_cases i
      have h0 := congr_fun h 0
      simp [h0]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Amplitude-swap mutation flips the deterministic collapse outcome whenever `α² ≠ β²`. -/
theorem Qubit.collapse_swap_of_ne {q : Qubit} (hne : q.probZero ≠ q.probOne) :
    q.swap.collapse = !q.collapse := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : q.collapse = true := (Qubit.collapse_eq_true_iff q).mpr hlt
    have h2 : q.swap.collapse = false := by
      rw [Qubit.collapse_eq_false_iff, Qubit.probZero_swap, Qubit.probOne_swap]
      exact le_of_lt hlt
    rw [h1, h2]; rfl
  · have h1 : q.collapse = false := (Qubit.collapse_eq_false_iff q).mpr (le_of_lt hgt)
    have h2 : q.swap.collapse = true := by
      rw [Qubit.collapse_eq_true_iff, Qubit.probZero_swap, Qubit.probOne_swap]
      exact hgt
    rw [h1, h2]; rfl

/-- Mutating the same qubit twice on a chromosome restores the original chromosome. -/
theorem QuantumChromosome.mutateAt_mutateAt {m : ℕ} (c : QuantumChromosome m) (j : Fin m) :
    (c.mutateAt j).mutateAt j = c := by
  ext k
  · by_cases hk : k = j
    · subst hk; simp [Function.update]
    · simp [Function.update, hk]
  · by_cases hk : k = j
    · subst hk; simp [Function.update]
    · simp [Function.update, hk]

/-! ### §3.1.7 Eqs. (5)–(6) Revolving gate update and quadrant monotonicity -/

/-- Rotating by angle `0` leaves a qubit unchanged. -/
theorem Qubit.rotate_zero (q : Qubit) : q.rotate 0 = q := by
  ext <;> simp

/-- Sequential revolving gate updates compose additively: `U(θ₂)(U(θ₁)q) = U(θ₁ + θ₂)q`. -/
theorem Qubit.rotate_add (θ₁ θ₂ : ℝ) (q : Qubit) :
    (q.rotate θ₁).rotate θ₂ = q.rotate (θ₁ + θ₂) := by
  ext <;> simp only [Qubit.rotate_α, Qubit.rotate_β, Real.cos_add, Real.sin_add] <;> ring

/-- Revolving gate update on `Qubit` agrees exactly with `Cslib.Quantum.unitaryEquiv` of
`rotationGate θ` (`paper.md`, §3.1.7 Eq. (6)). -/
theorem Qubit.toQubits1_rotate (θ : ℝ) (q : Qubit) :
    (q.rotate θ).toQubits1 = unitaryEquiv (rotationGate θ) q.toQubits1 := by
  ext y
  rw [Qubit.toQubits1_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hcard :
      (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · left; funext i; fin_cases i; exact hx
    · right; funext i; fin_cases i; exact hx
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; have := congr_fun h 0; simp at this
  rw [hcard, Finset.sum_pair hne]
  cases hy : y 0
  · simp [rotationGate_apply, Qubit.toQubits1_apply, hy]; ring
  · simp [rotationGate_apply, Qubit.toQubits1_apply, hy]

/-- First-quadrant update toward `|1⟩` (`paper.md`, §3.1.7 L206, Fig. 3): for a first-quadrant
qubit `q = (cos φ, sin φ)` with `0 ≤ φ` and `0 < Δθ` satisfying `φ + Δθ ≤ π / 2`, rotating by
`+Δθ` strictly increases `β²` and strictly decreases `α²`. -/
theorem Qubit.rotate_pos_probOne_lt {q : Qubit} {φ Δθ : ℝ}
    (hα : q.α = Real.cos φ) (hβ : q.β = Real.sin φ)
    (hφ0 : 0 ≤ φ) (hΔ : 0 < Δθ) (hsum : φ + Δθ ≤ Real.pi / 2) :
    q.probOne < (q.rotate Δθ).probOne ∧ (q.rotate Δθ).probZero < q.probZero := by
  have hβ' : (q.rotate Δθ).β = Real.sin (φ + Δθ) := by
    rw [Qubit.rotate_β, hα, hβ, Real.sin_add]; ring
  have hsin_lt : Real.sin φ < Real.sin (φ + Δθ) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hsum⟩
      (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have h1 : q.probOne < (q.rotate Δθ).probOne := by
    rw [Qubit.probOne_eq, Qubit.probOne_eq, hβ, hβ']
    nlinarith
  have h0 : (q.rotate Δθ).probZero < q.probZero := by
    have ha := q.probZero_add_probOne
    have hb := (q.rotate Δθ).probZero_add_probOne
    linarith
  exact ⟨h1, h0⟩

/-- First-quadrant update toward `|0⟩` (`paper.md`, §3.1.7 L206, Fig. 4): for a first-quadrant
qubit `q = (cos φ, sin φ)` with `φ ≤ π / 2` and `0 < Δθ ≤ φ`, rotating by `-Δθ` strictly increases
`α²` and strictly decreases `β²`. -/
theorem Qubit.rotate_neg_probZero_lt {q : Qubit} {φ Δθ : ℝ}
    (hα : q.α = Real.cos φ) (hβ : q.β = Real.sin φ)
    (hφpi : φ ≤ Real.pi / 2) (hΔ : 0 < Δθ) (hsub : Δθ ≤ φ) :
    q.probZero < (q.rotate (-Δθ)).probZero ∧ (q.rotate (-Δθ)).probOne < q.probOne := by
  have hβ' : (q.rotate (-Δθ)).β = Real.sin (φ - Δθ) := by
    rw [Qubit.rotate_β, hα, hβ, Real.sin_neg, Real.cos_neg, Real.sin_sub]; ring
  have hsin_lt : Real.sin (φ - Δθ) < Real.sin φ :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hφpi⟩
      (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin (φ - Δθ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h1 : (q.rotate (-Δθ)).probOne < q.probOne := by
    rw [Qubit.probOne_eq, Qubit.probOne_eq, hβ, hβ']
    nlinarith
  have h0 : q.probZero < (q.rotate (-Δθ)).probZero := by
    have ha := q.probZero_add_probOne
    have hb := (q.rotate (-Δθ)).probZero_add_probOne
    linarith
  exact ⟨h0, h1⟩

/-- Quadrant-sign sharpness counterexample (`paper.md`, §3.1.7 L206): for the second-quadrant
normalized qubit `q = (-1/√2, 1/√2)` (`α < 0 < β`) and step `Δθ = π / 8`, applying the naive
positive direction (`+Δθ`) for `(sample = 1, current = 0)` strictly *decreases* `probOne` instead
of increasing it, whereas `quadrantDirection q true false = -1` (`-Δθ`) strictly increases
`probOne`. -/
theorem Qubit.rotate_second_quadrant_counterexample :
    ∃ q : Qubit,
      q.α < 0 ∧ 0 < q.β ∧
      (q.rotate (Real.pi / 8)).probOne < q.probOne ∧
      quadrantDirection q true false = -1 ∧
      q.probOne < (q.rotate (-Real.pi / 8)).probOne := by
  let q : Qubit :=
    ⟨-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, by
      rw [neg_sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num⟩
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hα : q.α < 0 := neg_lt_zero.mpr (inv_pos.mpr hsqrt)
  have hβ : 0 < q.β := inv_pos.mpr hsqrt
  have hsin : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]; positivity
  have hq1 : q.probOne = 1 / 2 := by
    simp [q, Qubit.probOne_eq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos_rot : (q.rotate (Real.pi / 8)).probOne < q.probOne := by
    have hrot1 : (q.rotate (Real.pi / 8)).probOne = (1 - Real.sin (Real.pi / 4)) / 2 := by
      have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
      rw [Qubit.probOne_eq, Qubit.rotate_β]
      simp only [q]
      have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
      have hsin2 : Real.sin (Real.pi / 4) = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) :=
        by rw [← h2, Real.sin_two_mul]
      have hinv : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [sq_nonneg (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8))]
    linarith
  have hneg_rot : q.probOne < (q.rotate (-Real.pi / 8)).probOne := by
    have hrot1 : (q.rotate (-Real.pi / 8)).probOne = (1 + Real.sin (Real.pi / 4)) / 2 := by
      have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
      rw [Qubit.probOne_eq, Qubit.rotate_β]
      simp only [q, neg_div, Real.sin_neg, Real.cos_neg]
      have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
      have hsin2 : Real.sin (Real.pi / 4) = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) :=
        by rw [← h2, Real.sin_two_mul]
      have hinv : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [sq_nonneg (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8))]
    linarith
  have hdir : quadrantDirection q true false = -1 := by
    rw [quadrantDirection_of_neg (mul_neg_of_neg_of_pos hα hβ), rotationDirection_tf]
  exact ⟨q, hα, hβ, hpos_rot, hdir, hneg_rot⟩

/-! ### §3.2.3 Dynamic angular step-size schedule -/

/-- The dynamic angular step size `Δθ(g) = 0.01 · G_max / (g + 1)` is strictly positive when
`0 < G_max` (`paper.md`, §3.2.3 L234). -/
theorem dynamicStepSize_pos {genMax : ℕ} (hG : 0 < genMax) (gen : ℕ) :
    0 < dynamicStepSize genMax gen := by
  rw [dynamicStepSize_eq]
  have h1 : (0 : ℝ) < (genMax : ℝ) := Nat.cast_pos.mpr hG
  have h2 : (0 : ℝ) < (gen : ℝ) + 1 := by positivity
  positivity

/-- The dynamic angular step size strictly decreases with generation index `g` when `0 < G_max`
(`paper.md`, §3.1.7 L208, §3.2.3 L234). -/
theorem dynamicStepSize_strictAnti {genMax : ℕ} (hG : 0 < genMax) :
    StrictAnti (dynamicStepSize genMax) := by
  intro g₁ g₂ hlt
  rw [dynamicStepSize_eq, dynamicStepSize_eq]
  have hGpos : (0 : ℝ) < (genMax : ℝ) := Nat.cast_pos.mpr hG
  have hg1 : (0 : ℝ) < (g₁ : ℝ) + 1 := by positivity
  have hle : (g₁ : ℝ) + 1 < (g₂ : ℝ) + 1 := by
    have : (g₁ : ℝ) < (g₂ : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hdiv : (genMax : ℝ) / ((g₂ : ℝ) + 1) < (genMax : ℝ) / ((g₁ : ℝ) + 1) :=
    div_lt_div_of_pos_left hGpos hg1 hle
  linarith

/-- Initial step size at generation `0` equals `G_max / 100`. -/
theorem dynamicStepSize_zero (genMax : ℕ) :
    dynamicStepSize genMax 0 = (genMax : ℝ) / 100 := by
  rw [dynamicStepSize_eq]
  simp [div_eq_mul_inv, mul_comm]

/-- For every generation `g`, `Δθ(g) ≤ Δθ(0)`. -/
theorem dynamicStepSize_le_init (genMax gen : ℕ) :
    dynamicStepSize genMax gen ≤ dynamicStepSize genMax 0 := by
  rcases Nat.eq_zero_or_pos genMax with rfl | hG
  · simp [dynamicStepSize_eq]
  · exact (dynamicStepSize_strictAnti hG).antitone (Nat.zero_le gen)

/-- As `g → ∞`, the dynamic step size `Δθ(g)` converges to `0`. -/
theorem dynamicStepSize_tendsto_zero (genMax : ℕ) :
    Tendsto (dynamicStepSize genMax) atTop (𝓝 0) := by
  have heq :
      dynamicStepSize genMax =
        fun g : ℕ => ((1 / 100 : ℝ) * (genMax : ℝ)) * ((g : ℝ) + 1)⁻¹ := by
    funext g
    rw [dynamicStepSize_eq]
    ring
  rw [heq]
  have h1 : Tendsto (fun g : ℕ => ((1 / 100 : ℝ) * (genMax : ℝ)) * ((g : ℝ) + 1)⁻¹)
      atTop (𝓝 (((1 / 100 : ℝ) * (genMax : ℝ)) * 0)) := by
    refine Tendsto.const_mul _ ?_
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using h1

/-- Concrete evaluation for `Att 48` (`G_max = 600`, `paper.md`, §4.4 L440): at `g = 0`,
`Δθ(0) = 6` radians, while at `g = 599`, `Δθ(599) = 1 / 100` radian. -/
theorem dynamicStepSize_att48_endpoints :
    dynamicStepSize 600 0 = 6 ∧ dynamicStepSize 600 599 = 1 / 100 := by
  constructor <;> simp [dynamicStepSize_eq] <;> norm_num

/-! ### §3.1.1 Multi-qubit binary decoding and `n = ⌊log₂ N⌋` vs `⌈log₂ N⌉` analysis -/

private theorem bitsToNat_succ (n : ℕ) (b : Fin (n + 1) → Bool) :
    bitsToNat b =
      bitsToNat (fun i : Fin n => b i.castSucc) +
        (if b (Fin.last n) then 2 ^ n else 0) := by
  rw [bitsToNat_eq, bitsToNat_eq, Fin.sum_univ_castSucc]
  simp

/-- Binary decoding of any `n`-bit string lies strictly below `2ⁿ`. -/
theorem bitsToNat_lt {n : ℕ} (b : Fin n → Bool) : bitsToNat b < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat_eq]
  | succ n ih =>
    rw [bitsToNat_succ]
    have hlt := ih (fun i : Fin n => b i.castSucc)
    cases b (Fin.last n) <;> simp [pow_succ] <;> omega

/-- Binary-to-decimal decoding is a bijection between `Fin n → Bool` and `Fin (2ⁿ)`
(`paper.md`, §3.1.1 L108, §3.1.3 L151). -/
theorem bitsToNat_bijective (n : ℕ) :
    Function.Bijective (fun b : Fin n → Bool => (⟨bitsToNat b, bitsToNat_lt b⟩ : Fin (2 ^ n))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  induction n with
  | zero =>
    intro b₁ b₂ _
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro b₁ b₂ h
    have hval : bitsToNat b₁ = bitsToNat b₂ := by
      have h' := congrArg Fin.val h
      simpa using h'
    rw [bitsToNat_succ, bitsToNat_succ] at hval
    have hlt₁ := bitsToNat_lt (fun i : Fin n => b₁ i.castSucc)
    have hlt₂ := bitsToNat_lt (fun i : Fin n => b₂ i.castSucc)
    have hlast : b₁ (Fin.last n) = b₂ (Fin.last n) := by
      cases hb₁ : b₁ (Fin.last n) <;> cases hb₂ : b₂ (Fin.last n)
      · rfl
      · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, add_zero] at hval; omega
      · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, add_zero] at hval; omega
      · rfl
    have hpref : bitsToNat (fun i : Fin n => b₁ i.castSucc) =
        bitsToNat (fun i : Fin n => b₂ i.castSucc) := by
      rw [hlast] at hval; omega
    have hcast : (fun i : Fin n => b₁ i.castSucc) = (fun i : Fin n => b₂ i.castSucc) :=
      ih (Fin.ext hpref)
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j; exact congr_fun hcast j

/-- Counterexample to the printed `n = ⌊log₂ N⌋` formula (`paper.md`, §3.1.1 L108): whenever
`0 < N` is not a power of `2`, `2 ^ Nat.log 2 N < N`, so no decoding function from
`Fin (Nat.log 2 N) → Bool` to `Fin N` can be surjective onto all `N` cities. -/
theorem floor_log2_not_surjective_of_not_pow_two {N : ℕ} (hN : 0 < N)
    (hpow : ∀ k : ℕ, N ≠ 2 ^ k) :
    2 ^ Nat.log 2 N < N ∧
      ¬ ∃ f : (Fin (Nat.log 2 N) → Bool) → Fin N, Function.Surjective f := by
  have hle : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)
  have hlt : 2 ^ Nat.log 2 N < N := lt_of_le_of_ne hle (Ne.symm (hpow (Nat.log 2 N)))
  refine ⟨hlt, ?_⟩
  rintro ⟨f, hf⟩
  have hcard : Fintype.card (Fin N) ≤ Fintype.card (Fin (Nat.log 2 N) → Bool) :=
    Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
  omega

/-- Concrete evaluation of `n = ⌊log₂ N⌋` on all four TSPLIB benchmarks from §3.2.2 (`paper.md`,
L227): `Burma 14` (`8 < 14`), `Bayg 29` (`16 < 29`), and `Att 48` (`32 < 48`) fail to cover all
cities, whereas `Ulysses 16` (`16 = 16`) is a power of `2`. -/
theorem tsplib_floor_log2_capacities :
    2 ^ Nat.log 2 14 = 8 ∧
    2 ^ Nat.log 2 16 = 16 ∧
    2 ^ Nat.log 2 29 = 16 ∧
    2 ^ Nat.log 2 48 = 32 := by
  decide

/-- Sharp repair for §3.1.1 (L108): for every `N`, `n = ⌈log₂ N⌉ = Nat.clog 2 N` is the minimum
number of qubits per city gene admitting an injective binary encoding of `Fin N`. -/
theorem clog2_encoding_minimal (N m : ℕ) :
    (∃ f : Fin N → (Fin m → Bool), Function.Injective f) ↔ Nat.clog 2 N ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  constructor
  · rintro ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f hf
    simpa using hcard
  · intro hle
    have hbij := bitsToNat_bijective m
    let e : (Fin m → Bool) ≃ Fin (2 ^ m) := Equiv.ofBijective _ hbij
    refine ⟨fun c => e.symm ⟨c.val, lt_of_lt_of_le c.isLt hle⟩, ?_⟩
    intro c₁ c₂ heq
    have h1 := e.symm.injective heq
    have hv : c₁.val = c₂.val := by simpa using congrArg Fin.val h1
    exact Fin.ext hv

end Papers.arxiv_2409_13788
