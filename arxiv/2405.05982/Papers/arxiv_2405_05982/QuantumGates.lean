module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihao Xu, Wenjie Shang, Seongmin Kim,
   Alexandria Bobbitt, Eungkyu Lee, Tengfei Luo, "Quantum-Inspired Genetic Algorithm for
   Designing Planar Multilayer Photonic Structure", arXiv:2405.05982,
   https://arxiv.org/abs/2405.05982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.LinearAlgebra.Matrix.Pauli
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum States, Chromosomes, and Gates for the Quantum Genetic Algorithm

Formalizes the quantum-state, quantum-chromosome, and single-qubit gate foundations of
Xu–Shang–Kim–Bobbitt–Lee–Luo, *Quantum-Inspired Genetic Algorithm for Designing Planar Multilayer
Photonic Structure* (`arXiv:2405.05982`):

- **Eq. (8)** (`paper.md:241–247`): single-qubit superposition `|φ⟩ = a|0⟩ + b|1⟩` with
  `|a|² + |b|² = 1` (`QubitState` and real-amplitude subtype `RealQubit`), embedded into
  `Cslib.Quantum.Qubits 1`.
- **Eqs. (9)–(10)** (`paper.md:247–258`): `n`-qubit registers (`Cslib.Quantum.Qubits n`),
  basis expansion (`Cslib.Quantum.sum_smul_ket`), and Born-rule probability normalization
  (`Cslib.Quantum.measureProb_univ`, `Cslib.Quantum.measure`).
- **Eq. (11)** (`paper.md:259–267`): `n`-qubit quantum chromosome `q = [[a₁,…,aₙ],[b₁,…,bₙ]]`
  (`QuantumChromosome n`), its product-state embedding into `Cslib.Quantum.Qubits n`, proof that
  the product amplitudes satisfy Eq. (10), and proof that per-qubit marginal measurement
  probabilities equal `|a_k|²` and `|b_k|²`.
- **Eqs. (1)–(2)** (`paper.md:37–59`): rotation-`Y` gate `R_y(θ)` (linked to `TauCeti`'s
  `Matrix.SpecialLinearGroup.rotation` over `ℝ` and lifted to `Cslib.Quantum.Gate 1`), group laws,
  unitarity, orthogonality, and preservation of normalization during evolution.
- **Eq. (4)** (`paper.md:91–104`): Pauli-`X` mutation gate (linked to `Cslib.Quantum.pauliX`,
  `Cslib.Quantum.Gate.not`, and `PaperLib`'s `Matrix.pauliXFin`), involution, probability swap,
  and reversal of rotation direction `X R_y(θ) X = R_y(-θ)`.
- **Eq. (6)** (`paper.md:122–133`): Hadamard gate `H` (linked to
  `Cslib.Quantum.Gate.hadamardMatrix` and `Cslib.Quantum.Gate.hadamard`) mapping `|0⟩` to the
  uniform superposition `(1/√2, 1/√2)`.

## Main definitions

- `QubitState`, `RealQubit`, `QuantumChromosome`, `RealChromosome`: single-qubit states and
  `n`-qubit product chromosomes (Eqs. 8, 11).
- `ryReal`, `ryMatrix`, `ryGate`: real, complex, and unitary `Gate 1` forms of `R_y(θ)` (Eq. 1).
- `RealQubit.rotateY`, `QubitState.rotateY`: Eq. (2) qubit evolution.
- `RealQubit.mutateX`, `QubitState.mutateX`: Eq. (4) Pauli-`X` mutation.
- `uniformRealQubit`, `uniformQubit`: Eq. (6) Hadamard-initialized uniform superposition.

## Main results

- `QuantumChromosome.norm_toQubits`, `QuantumChromosome.measure_apply`,
  `QuantumChromosome.measureProb_bit_false`, `QuantumChromosome.measureProb_bit_true`,
  `card_registerBasis`: `2^n` computational basis size, normalization, and Born-rule marginal
  probabilities for Eqs. (9)–(11).
- `ryReal_mul`, `ryGate_mul`, `ryGate_inv`, `ryMatrix_mem_unitaryGroup`, `det_ryReal`:
  algebraic and unitary properties of Eq. (1).
- `pauliXFin_conj_ryReal`: `X R_y(θ) X = R_y(-θ)`, showing Pauli-`X` reverses `R_y` evolution.
- `hadamardMatrix_mulVec_ketZero`, `measureProb_uniformQubit_false`: Eq. (6) uniform
  superposition and equal `1/2` measurement probabilities.
-/

public section

namespace Papers.arxiv_2405_05982

open Cslib.Quantum Matrix Finset

/-! ### Single-qubit states and `n`-qubit quantum chromosomes (Eqs. 8–11) -/

/-- A normalized complex single-qubit state `|φ⟩ = a|0⟩ + b|1⟩` with `‖a‖² + ‖b‖² = 1`
(Eq. (8), `paper.md:241–247`). -/
@[ext]
structure QubitState where
  /-- Probability amplitude `a` of the basis state `|0⟩`. -/
  ampZero : ℂ
  /-- Probability amplitude `b` of the basis state `|1⟩`. -/
  ampOne : ℂ
  /-- Normalization condition `|a|² + |b|² = 1`. -/
  norm_sq_eq : ‖ampZero‖ ^ 2 + ‖ampOne‖ ^ 2 = 1

/-- A normalized real single-qubit state `[a, b]ᵀ` with `a² + b² = 1`, the carrier used by
QGA's real-valued `R_y`, `X`, and `H` operations (Eqs. (1)–(6)). -/
@[ext]
structure RealQubit where
  /-- Real probability amplitude `a` of the basis state `|0⟩`. -/
  a : ℝ
  /-- Real probability amplitude `b` of the basis state `|1⟩`. -/
  b : ℝ
  /-- Real normalization condition `a² + b² = 1`. -/
  norm_sq_eq : a ^ 2 + b ^ 2 = 1

/-- The computational basis state `|0⟩` as a `RealQubit`. -/
def RealQubit.ketZero : RealQubit where
  a := 1
  b := 0
  norm_sq_eq := by norm_num

/-- The computational basis state `|1⟩` as a `RealQubit`. -/
def RealQubit.ketOne : RealQubit where
  a := 0
  b := 1
  norm_sq_eq := by norm_num

/-- Embed a real qubit amplitude pair into a complex `QubitState`. -/
def RealQubit.toQubitState (q : RealQubit) : QubitState where
  ampZero := (q.a : ℂ)
  ampOne := (q.b : ℂ)
  norm_sq_eq := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact q.norm_sq_eq

/-- Amplitude of a `QubitState` on a single Boolean outcome (`false ↦ a`, `true ↦ b`). -/
def QubitState.amp (q : QubitState) (x : Bool) : ℂ :=
  if x then q.ampOne else q.ampZero

@[simp]
theorem QubitState.amp_false (q : QubitState) : q.amp false = q.ampZero := by
  rfl

@[simp]
theorem QubitState.amp_true (q : QubitState) : q.amp true = q.ampOne := by
  rfl

/-- Embed a single-qubit state into the canonical `1`-qubit space `Cslib.Quantum.Qubits 1`. -/
noncomputable def QubitState.toQubits (q : QubitState) : Qubits 1 :=
  WithLp.toLp 2 fun x ↦ q.amp (x 0)

/-- Coordinate formula for `QubitState.toQubits`. -/
theorem QubitState.toQubits_apply (q : QubitState) (x : Fin 1 → Bool) :
    q.toQubits.ofLp x = q.amp (x 0) := by
  rfl

/-- Eq. (8): `|φ⟩ = a|0⟩ + b|1⟩` in `Cslib.Quantum.Qubits 1`. -/
theorem QubitState.toQubits_eq_superposition (q : QubitState) :
    q.toQubits = q.ampZero • ket (fun _ : Fin 1 ↦ false) +
      q.ampOne • ket (fun _ : Fin 1 ↦ true) := by
  ext x
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h
    have := congrFun h 0
    simp at this
  have hx : x = (fun _ : Fin 1 ↦ false) ∨ x = (fun _ : Fin 1 ↦ true) := by
    cases h : x 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  rcases hx with rfl | rfl
  · simp [toQubits_apply, hne]
  · simp [toQubits_apply, hne.symm]

/-- Every `QubitState` embeds as a unit vector in `Cslib.Quantum.Qubits 1`. -/
theorem QubitState.norm_toQubits (q : QubitState) : ‖q.toQubits‖ = 1 := by
  have hsq : ‖q.toQubits‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (univ : Finset (Fin 1 → Bool)) =
        {fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ true} := by
      ext x
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases h : x 0
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
      intro h
      have := congrFun h 0
      simp at this
    rw [hcard, sum_pair hne]
    simpa [toQubits_apply] using q.norm_sq_eq
  nlinarith [norm_nonneg q.toQubits]

/-- An `n`-qubit quantum register is the `2^n`-dimensional space `Cslib.Quantum.Qubits n`
(Eqs. (9)–(10), `paper.md:247–258`). -/
abbrev QuantumRegister (n : ℕ) := Qubits n

/-- An `n`-qubit register has `2^n` computational basis states (Eq. (9)). -/
theorem card_registerBasis (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_pi]

/-- Eq. (9): every `n`-qubit state is the superposition `∑ x, c_x |x⟩` of computational basis
states (recalled directly from `Cslib.Quantum.sum_smul_ket`). -/
theorem register_superposition {n : ℕ} (ψ : QuantumRegister n) :
    ∑ x : Fin n → Bool, ψ.ofLp x • ket x = ψ :=
  Cslib.Quantum.sum_smul_ket ψ

/-- Eq. (10): a unit `n`-qubit register satisfies `∑ x, |c_x|² = 1` (recalled directly from
`Cslib.Quantum.measureProb_univ`). -/
theorem register_norm_sq_sum {n : ℕ} {ψ : QuantumRegister n} (hψ : ‖ψ‖ = 1) :
    ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
  have h := Cslib.Quantum.measureProb_univ ψ
  rw [hψ, one_pow] at h
  exact h

/-- An `n`-qubit quantum chromosome `q = [[a₁,…,aₙ],[b₁,…,bₙ]]` with `|a_k|² + |b_k|² = 1`
for every qubit `k` (Eq. (11), `paper.md:259–267`). -/
abbrev QuantumChromosome (n : ℕ) := Fin n → QubitState

/-- An `n`-qubit real-amplitude quantum chromosome used during QGA evolution. -/
abbrev RealChromosome (n : ℕ) := Fin n → RealQubit

/-- Embed a `RealChromosome` into a complex `QuantumChromosome`. -/
def RealChromosome.toQuantumChromosome {n : ℕ} (q : RealChromosome n) : QuantumChromosome n :=
  fun k ↦ (q k).toQubitState

/-- Product-state embedding of an `n`-qubit quantum chromosome into `Cslib.Quantum.Qubits n`,
with computational-basis amplitude `c_x = ∏ k, q_k(x_k)`. -/
noncomputable def QuantumChromosome.toQubits {n : ℕ} (q : QuantumChromosome n) : Qubits n :=
  WithLp.toLp 2 fun x ↦ ∏ k : Fin n, (q k).amp (x k)

/-- Computational-basis amplitude of a quantum chromosome product state. -/
theorem QuantumChromosome.toQubits_apply {n : ℕ} (q : QuantumChromosome n) (x : Fin n → Bool) :
    q.toQubits.ofLp x = ∏ k : Fin n, (q k).amp (x k) := by
  rfl

private theorem sum_prod_sq_norm {n : ℕ} (f : Fin n → Bool → ℂ) :
    ∑ x : Fin n → Bool, ‖∏ k : Fin n, f k (x k)‖ ^ 2 =
      ∏ k : Fin n, (‖f k false‖ ^ 2 + ‖f k true‖ ^ 2) := by
  have h1 : ∀ x : Fin n → Bool,
      ‖∏ k : Fin n, f k (x k)‖ ^ 2 = ∏ k : Fin n, ‖f k (x k)‖ ^ 2 := by
    intro x
    rw [norm_prod, Finset.prod_pow]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k b ↦ ‖f k b‖ ^ 2)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

/-- Every `n`-qubit quantum chromosome embeds as a unit vector in `Cslib.Quantum.Qubits n`,
verifying Eq. (10) from the per-qubit normalization of Eq. (11). -/
theorem QuantumChromosome.norm_toQubits {n : ℕ} (q : QuantumChromosome n) :
    ‖q.toQubits‖ = 1 := by
  have hsq : ‖q.toQubits‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := sum_prod_sq_norm (fun k b ↦ (q k).amp b)
    have hsum : ∑ x : Fin n → Bool, ‖q.toQubits.ofLp x‖ ^ 2 =
        ∏ k : Fin n, (‖(q k).ampZero‖ ^ 2 + ‖(q k).ampOne‖ ^ 2) := by
      simpa [toQubits_apply] using h
    rw [hsum]
    exact Finset.prod_eq_one fun k _ ↦ (q k).norm_sq_eq
  nlinarith [norm_nonneg q.toQubits]

/-- Born-rule measurement distribution (`PMF`) of an `n`-qubit quantum chromosome. -/
noncomputable def QuantumChromosome.measure {n : ℕ} (q : QuantumChromosome n) :
    PMF (Fin n → Bool) :=
  Cslib.Quantum.measure q.toQubits q.norm_toQubits

/-- Measuring an `n`-qubit quantum chromosome produces bit string `x` with probability equal to
the product `∏ k, |q_k(x_k)|²` of independent per-qubit probabilities. -/
theorem QuantumChromosome.measure_apply {n : ℕ} (q : QuantumChromosome n) (x : Fin n → Bool) :
    q.measure x = ENNReal.ofReal (∏ k : Fin n, ‖(q k).amp (x k)‖ ^ 2) := by
  rw [QuantumChromosome.measure, Cslib.Quantum.measure_apply, toQubits_apply, norm_prod,
    Finset.prod_pow]

/-- Marginal probability that measuring chromosome `q` collapses qubit `k` to outcome `b` equals
`‖(q k).amp b‖²` (`paper.md:267`, Eq. (11)). -/
theorem QuantumChromosome.measureProb_bit {n : ℕ} (q : QuantumChromosome n) (k : Fin n)
    (b : Bool) :
    measureProb q.toQubits (univ.filter fun x : Fin n → Bool ↦ x k = b) =
      ‖(q k).amp b‖ ^ 2 := by
  rw [measureProb]
  have hterm : ∀ x : Fin n → Bool,
      ‖q.toQubits.ofLp x‖ ^ 2 = ∏ j : Fin n, ‖(q j).amp (x j)‖ ^ 2 := by
    intro x
    rw [toQubits_apply, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  let f : Fin n → Bool → ℝ := fun j c ↦
    if j = k then (if c = b then ‖(q j).amp c‖ ^ 2 else 0) else ‖(q j).amp c‖ ^ 2
  have hsum : ∑ x ∈ univ.filter (fun x : Fin n → Bool ↦ x k = b),
        ∏ j : Fin n, ‖(q j).amp (x j)‖ ^ 2 =
      ∑ x : Fin n → Bool, ∏ j : Fin n, f j (x j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxk : x k = b
    · simp only [hxk, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [f, hxk]
      · simp [f, hjk]
    · simp only [hxk, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (mem_univ k) (by simp [f, hxk])
  rw [hsum, ← Fintype.prod_sum]
  have hprod : ∏ j : Fin n, ∑ c : Bool, f j c =
      ∏ j : Fin n, if j = k then ‖(q k).amp b‖ ^ 2 else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      rw [Fintype.sum_bool]
      cases b <;> simp [f]
    · simp only [f, hjk, ↓reduceIte, Fintype.sum_bool, add_comm]
      exact (q j).norm_sq_eq
  rw [hprod, Finset.prod_ite_eq']
  simp

/-- Eq. (11): qubit `k` is measured in state `|0⟩` with probability `|a_k|²`. -/
theorem QuantumChromosome.measureProb_bit_false {n : ℕ} (q : QuantumChromosome n) (k : Fin n) :
    measureProb q.toQubits (univ.filter fun x : Fin n → Bool ↦ x k = false) =
      ‖(q k).ampZero‖ ^ 2 := by
  simpa using q.measureProb_bit k false

/-- Eq. (11): qubit `k` is measured in state `|1⟩` with probability `|b_k|²`. -/
theorem QuantumChromosome.measureProb_bit_true {n : ℕ} (q : QuantumChromosome n) (k : Fin n) :
    measureProb q.toQubits (univ.filter fun x : Fin n → Bool ↦ x k = true) =
      ‖(q k).ampOne‖ ^ 2 := by
  simpa using q.measureProb_bit k true

/-! ### Rotation-`Y` gate `R_y(θ)` and Eq. (2) qubit evolution (Eqs. 1–2) -/

/-- The real `2 × 2` rotation-`Y` gate `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
(Eq. (1), `paper.md:39–42`), defined via `TauCeti`'s `Matrix.SpecialLinearGroup.rotation`. -/
noncomputable def ryReal (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.SpecialLinearGroup.rotation (-(θ / 2)) : Matrix (Fin 2) (Fin 2) ℝ)

/-- Entry formulas for `ryReal θ`, matching Eq. (1) verbatim. -/
theorem ryReal_apply (θ : ℝ) :
    ryReal θ 0 0 = Real.cos (θ / 2) ∧
    ryReal θ 0 1 = -Real.sin (θ / 2) ∧
    ryReal θ 1 0 = Real.sin (θ / 2) ∧
    ryReal θ 1 1 = Real.cos (θ / 2) := by
  simp [ryReal, Matrix.SpecialLinearGroup.coe_rotation, Real.cos_neg, Real.sin_neg]

/-- `det (R_y(θ)) = 1`. -/
theorem det_ryReal (θ : ℝ) : (ryReal θ).det = 1 := by
  exact (Matrix.SpecialLinearGroup.rotation (-(θ / 2))).prop

/-- `R_y(0) = I`. -/
@[simp]
theorem ryReal_zero : ryReal 0 = 1 := by
  simp [ryReal]

/-- Group law `R_y(θ₁) * R_y(θ₂) = R_y(θ₁ + θ₂)`. -/
theorem ryReal_mul (θ₁ θ₂ : ℝ) : ryReal θ₁ * ryReal θ₂ = ryReal (θ₁ + θ₂) := by
  unfold ryReal
  have h : -((θ₁ + θ₂) / 2) = -(θ₁ / 2) + -(θ₂ / 2) := by ring
  rw [h, Matrix.SpecialLinearGroup.rotation_add, Matrix.SpecialLinearGroup.coe_mul]

/-- Transpose equals inverse rotation: `R_y(θ)ᵀ = R_y(-θ)`. -/
theorem ryReal_transpose (θ : ℝ) : (ryReal θ)ᵀ = ryReal (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryReal, Matrix.SpecialLinearGroup.coe_rotation, neg_div, Real.cos_neg, Real.sin_neg]

/-- `R_y(θ)` is orthogonal: `R_y(θ)ᵀ * R_y(θ) = I`. -/
theorem ryReal_transpose_mul_self (θ : ℝ) : (ryReal θ)ᵀ * ryReal θ = 1 := by
  rw [ryReal_transpose, ryReal_mul, neg_add_cancel, ryReal_zero]

/-- `R_y(θ)` is orthogonal: `R_y(θ) * R_y(θ)ᵀ = I`. -/
theorem ryReal_mul_transpose_self (θ : ℝ) : ryReal θ * (ryReal θ)ᵀ = 1 := by
  rw [ryReal_transpose, ryReal_mul, add_neg_cancel, ryReal_zero]

/-- `2π`-antiperiodicity: `R_y(θ + 2π) = -R_y(θ)`. -/
theorem ryReal_add_two_pi (θ : ℝ) : ryReal (θ + 2 * Real.pi) = -ryReal θ := by
  ext i j
  have harg : -((θ + 2 * Real.pi) / 2) = -(θ / 2) - Real.pi := by ring
  fin_cases i <;> fin_cases j <;>
    simp [ryReal, Matrix.SpecialLinearGroup.coe_rotation, harg, Real.cos_sub_pi, Real.sin_sub_pi]

/-- `4π`-periodicity: `R_y(θ + 4π) = R_y(θ)`. -/
theorem ryReal_add_four_pi (θ : ℝ) : ryReal (θ + 4 * Real.pi) = ryReal θ := by
  have h : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
  rw [h, ryReal_add_two_pi, ryReal_add_two_pi, neg_neg]

/-- Complex `Bool`-indexed `R_y(θ)` matrix matching `Cslib.Quantum`'s single-qubit convention. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦ match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- Entry formulas for `ryMatrix θ`. -/
theorem ryMatrix_apply (θ : ℝ) :
    ryMatrix θ false false = (Real.cos (θ / 2) : ℂ) ∧
    ryMatrix θ false true = -(Real.sin (θ / 2) : ℂ) ∧
    ryMatrix θ true false = (Real.sin (θ / 2) : ℂ) ∧
    ryMatrix θ true true = (Real.cos (θ / 2) : ℂ) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `R_y(θ)` is unitary (`ryMatrix θ ∈ unitaryGroup Bool ℂ`). -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  have hcs : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose, conjTranspose_apply,
      ryMatrix, Complex.star_def, Complex.conj_ofReal, map_neg, Matrix.one_apply, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- The `R_y(θ)` single-qubit unitary gate as a canonical `Cslib.Quantum.Gate 1`. -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨(ryMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (ryMatrix_mem_unitaryGroup θ)⟩

/-- `ryGate 0 = 1`. -/
@[simp]
theorem ryGate_zero : ryGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  change ryMatrix 0 (y 0) (x 0) = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  have hxy : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  cases hy : y 0 <;> cases hx : x 0 <;> simp [ryMatrix, Matrix.one_apply, hxy, hy, hx]

/-- Group law `ryGate θ₁ * ryGate θ₂ = ryGate (θ₁ + θ₂)` in `Cslib.Quantum.Gate 1`. -/
theorem ryGate_mul (θ₁ θ₂ : ℝ) : ryGate θ₁ * ryGate θ₂ = ryGate (θ₁ + θ₂) := by
  apply Subtype.ext
  change (ryMatrix θ₁).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
      (ryMatrix θ₂).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (ryMatrix (θ₁ + θ₂)).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [submatrix_mul_equiv]
  congr 1
  have harg : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  have hcos : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) -
      (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [harg, Real.cos_add]; push_cast; ring
  have hsin : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.sin (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
      (Real.cos (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [harg, Real.sin_add]; push_cast; ring
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, ryMatrix, hcos, hsin] <;> ring

/-- Inverse law `(ryGate θ)⁻¹ = ryGate (-θ)`. -/
@[simp]
theorem ryGate_inv (θ : ℝ) : (ryGate θ)⁻¹ = ryGate (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [ryGate_mul, add_neg_cancel, ryGate_zero])

/-- Eq. (2) qubit evolution on a real qubit state:
`[a', b']ᵀ = R_y(θ) [a, b]ᵀ` (`paper.md:45–58`). -/
noncomputable def RealQubit.rotateY (θ : ℝ) (q : RealQubit) : RealQubit where
  a := Real.cos (θ / 2) * q.a - Real.sin (θ / 2) * q.b
  b := Real.sin (θ / 2) * q.a + Real.cos (θ / 2) * q.b
  norm_sq_eq := by
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    have hq := q.norm_sq_eq
    nlinarith [sq_nonneg (Real.cos (θ / 2)), sq_nonneg (Real.sin (θ / 2)),
      sq_nonneg q.a, sq_nonneg q.b]

/-- First coordinate of `RealQubit.rotateY θ q`. -/
theorem RealQubit.rotateY_a (θ : ℝ) (q : RealQubit) :
    (q.rotateY θ).a = Real.cos (θ / 2) * q.a - Real.sin (θ / 2) * q.b := by
  rfl

/-- Second coordinate of `RealQubit.rotateY θ q`. -/
theorem RealQubit.rotateY_b (θ : ℝ) (q : RealQubit) :
    (q.rotateY θ).b = Real.sin (θ / 2) * q.a + Real.cos (θ / 2) * q.b := by
  rfl

/-- `RealQubit.rotateY` matches matrix-vector multiplication by `ryReal θ` (Eq. (2)). -/
theorem RealQubit.rotateY_eq_mulVec (θ : ℝ) (q : RealQubit) :
    ![(q.rotateY θ).a, (q.rotateY θ).b] = ryReal θ *ᵥ ![q.a, q.b] := by
  ext i
  fin_cases i <;>
    simp [RealQubit.rotateY, mulVec, dotProduct, Fin.sum_univ_two, ryReal,
      Matrix.SpecialLinearGroup.coe_rotation, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]

/-- Rotating by `0` leaves a real qubit unchanged. -/
@[simp]
theorem RealQubit.rotateY_zero (q : RealQubit) : q.rotateY 0 = q := by
  ext <;> simp [RealQubit.rotateY]

/-- Sequential `R_y` rotations add their angles: `R_y(θ₂)(R_y(θ₁) q) = R_y(θ₁ + θ₂) q`. -/
theorem RealQubit.rotateY_rotateY (θ₁ θ₂ : ℝ) (q : RealQubit) :
    (q.rotateY θ₁).rotateY θ₂ = q.rotateY (θ₁ + θ₂) := by
  have harg : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  ext <;> simp only [RealQubit.rotateY, harg, Real.cos_add, Real.sin_add] <;> ring

/-- Eq. (2) qubit evolution on a complex `QubitState`. -/
noncomputable def QubitState.rotateY (θ : ℝ) (q : QubitState) : QubitState where
  ampZero := (Real.cos (θ / 2) : ℂ) * q.ampZero - (Real.sin (θ / 2) : ℂ) * q.ampOne
  ampOne := (Real.sin (θ / 2) : ℂ) * q.ampZero + (Real.cos (θ / 2) : ℂ) * q.ampOne
  norm_sq_eq := by
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm, hnorm]
    have hq : q.ampZero.re ^ 2 + q.ampZero.im ^ 2 + (q.ampOne.re ^ 2 + q.ampOne.im ^ 2) = 1 := by
      have := q.norm_sq_eq
      rw [hnorm, hnorm] at this
      exact this
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    linear_combination
      (q.ampZero.re ^ 2 + q.ampZero.im ^ 2 + q.ampOne.re ^ 2 + q.ampOne.im ^ 2) * hcs + hq

/-- `QubitState.rotateY` agrees with applying `Cslib.Quantum.unitaryEquiv (ryGate θ)` in
`Cslib.Quantum.Qubits 1`. -/
theorem QubitState.toQubits_rotateY (θ : ℝ) (q : QubitState) :
    (q.rotateY θ).toQubits = unitaryEquiv (ryGate θ) q.toQubits := by
  ext x
  rw [toQubits_apply, unitaryEquiv_apply]
  change (q.rotateY θ).amp (x 0) =
    ∑ y : Fin 1 → Bool, (ryGate θ : Matrix _ _ ℂ) x y * q.amp (y 0)
  have hsum : ∑ y : Fin 1 → Bool, (ryGate θ : Matrix _ _ ℂ) x y * q.amp (y 0) =
      ryMatrix θ (x 0) false * q.ampZero + ryMatrix θ (x 0) true * q.ampOne := by
    have huniv : (univ : Finset (Fin 1 → Bool)) =
        {fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ true} := by
      ext y
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases h : y 0
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
      intro h
      have := congrFun h 0
      simp at this
    rw [huniv, sum_pair hne]
    rfl
  rw [hsum]
  cases x 0 <;> simp [QubitState.rotateY, ryMatrix, sub_eq_add_neg]

/-- Applying a single-qubit `R_y` gate to each qubit `k` of a chromosome `q`. -/
noncomputable def RealChromosome.rotateY {n : ℕ} (θ : Fin n → ℝ) (q : RealChromosome n) :
    RealChromosome n :=
  fun k ↦ (q k).rotateY (θ k)

/-- Applying `ryGate θ` to wire `k` of an `n`-qubit product state updates solely qubit `k`
(compatibility of Eq. (2) with `Cslib.Quantum.PlacedGate.eval`). -/
theorem QuantumChromosome.placedGate_ryGate_eval {n : ℕ} (q : QuantumChromosome n) (k : Fin n)
    (θ : ℝ) :
    let wire : Fin 1 ↪ Fin n := ⟨fun _ ↦ k, fun i j _ ↦ Subsingleton.elim i j⟩
    (PlacedGate.mk 1 (ryGate θ) wire).eval q.toQubits =
      QuantumChromosome.toQubits (Function.update q k ((q k).rotateY θ)) := by
  intro wire
  ext y
  rw [PlacedGate.eval, unitaryEquiv_apply]
  simp only [mulVec, dotProduct, PlacedGate.matrix_apply, toQubits_apply]
  let y0 : Fin n → Bool := Function.update y k false
  let y1 : Fin n → Bool := Function.update y k true
  have hne : y0 ≠ y1 := by
    intro h
    have := congrFun h k
    simp [y0, y1] at this
  have hcond : ∀ x : Fin n → Bool,
      (∀ j, (¬∃ i : Fin 1, wire i = j) → y j = x j) ↔ x = y0 ∨ x = y1 := by
    intro x
    constructor
    · intro h
      cases hxk : x k
      · left
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [y0, hxk]
        · have hj : ¬∃ i : Fin 1, wire i = j := by
            rintro ⟨_, rfl⟩; exact hjk rfl
          simpa [y0, hjk] using (h j hj).symm
      · right
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [y1, hxk]
        · have hj : ¬∃ i : Fin 1, wire i = j := by
            rintro ⟨_, rfl⟩; exact hjk rfl
          simpa [y1, hjk] using (h j hj).symm
    · intro hx j hj
      have hjk : j ≠ k := by
        intro h; exact hj ⟨0, h.symm⟩
      rcases hx with rfl | rfl <;> simp [y0, y1, hjk]
  have hsum : ∑ x : Fin n → Bool,
        (if ∀ j, (¬∃ i : Fin 1, wire i = j) → y j = x j then
          (ryGate θ : Matrix _ _ ℂ) (y ∘ wire) (x ∘ wire) else 0) *
          ∏ j : Fin n, (q j).amp (x j) =
      ryMatrix θ (y k) false * (∏ j : Fin n, (q j).amp (y0 j)) +
        ryMatrix θ (y k) true * (∏ j : Fin n, (q j).amp (y1 j)) := by
    have hsplit : ∑ x : Fin n → Bool,
          (if ∀ j, (¬∃ i : Fin 1, wire i = j) → y j = x j then
            (ryGate θ : Matrix _ _ ℂ) (y ∘ wire) (x ∘ wire) else 0) *
            ∏ j : Fin n, (q j).amp (x j) =
        ∑ x ∈ ({y0, y1} : Finset (Fin n → Bool)),
          (ryGate θ : Matrix _ _ ℂ) (y ∘ wire) (x ∘ wire) *
            ∏ j : Fin n, (q j).amp (x j) := by
      rw [← Finset.sum_subset (subset_univ ({y0, y1} : Finset (Fin n → Bool)))]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h' : ∀ j, (¬∃ i : Fin 1, wire i = j) → y j = x j :=
          (hcond x).mpr (by simpa [mem_insert, mem_singleton] using hx)
        split_ifs
        rfl
      · intro x _ hx
        have h' : ¬∀ j, (¬∃ i : Fin 1, wire i = j) → y j = x j := by
          rw [hcond]
          simpa [mem_insert, mem_singleton] using hx
        split_ifs
        exact zero_mul _
    rw [hsplit, sum_pair hne]
    have h0 : (ryGate θ : Matrix _ _ ℂ) (y ∘ wire) (y0 ∘ wire) = ryMatrix θ (y k) false := by
      change ryMatrix θ (y k) (y0 k) = ryMatrix θ (y k) false
      simp [y0]
    have h1 : (ryGate θ : Matrix _ _ ℂ) (y ∘ wire) (y1 ∘ wire) = ryMatrix θ (y k) true := by
      change ryMatrix θ (y k) (y1 k) = ryMatrix θ (y k) true
      simp [y1]
    rw [h0, h1]
  rw [hsum]
  have hprod0 : ∏ j : Fin n, (q j).amp (y0 j) =
      (q k).ampZero * ∏ j ∈ univ.erase k, (q j).amp (y j) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
    congr 1
    · simp [y0]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [y0, (mem_erase.mp hj).1]
  have hprod1 : ∏ j : Fin n, (q j).amp (y1 j) =
      (q k).ampOne * ∏ j ∈ univ.erase k, (q j).amp (y j) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
    congr 1
    · simp [y1]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [y1, (mem_erase.mp hj).1]
  have hprodRhs : ∏ j : Fin n, (Function.update q k ((q k).rotateY θ) j).amp (y j) =
      ((q k).rotateY θ).amp (y k) * ∏ j ∈ univ.erase k, (q j).amp (y j) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [(mem_erase.mp hj).1]
  rw [hprod0, hprod1, hprodRhs]
  cases y k <;> simp only [QubitState.amp_false, QubitState.amp_true, QubitState.rotateY,
    ryMatrix] <;> ring

/-! ### Pauli-`X` mutation gate (Eq. 4) -/

/-- Eq. (4) quantum mutation on a real qubit: swaps probability amplitudes `[a, b]ᵀ ↦ [b, a]ᵀ`
(`paper.md:94–103`). -/
def RealQubit.mutateX (q : RealQubit) : RealQubit where
  a := q.b
  b := q.a
  norm_sq_eq := by rw [add_comm]; exact q.norm_sq_eq

/-- Eq. (4) quantum mutation on a complex `QubitState`. -/
def QubitState.mutateX (q : QubitState) : QubitState where
  ampZero := q.ampOne
  ampOne := q.ampZero
  norm_sq_eq := by rw [add_comm]; exact q.norm_sq_eq

/-- `RealQubit.mutateX` matches `PaperLib`'s `Matrix.pauliXFin ℝ` (Eq. (4)). -/
theorem RealQubit.mutateX_eq_pauliXFin_mulVec (q : RealQubit) :
    ![q.mutateX.a, q.mutateX.b] = Matrix.pauliXFin ℝ *ᵥ ![q.a, q.b] := by
  ext i
  fin_cases i <;>
    simp [RealQubit.mutateX, mulVec, dotProduct, Fin.sum_univ_two, Matrix.pauliXFin_apply]

/-- `QubitState.mutateX` matches `Cslib.Quantum.pauliX` on `Bool → ℂ`. -/
theorem QubitState.mutateX_amp_eq_pauliX_mulVec (q : QubitState) (b : Bool) :
    q.mutateX.amp b = (Cslib.Quantum.pauliX *ᵥ q.amp) b := by
  rw [Cslib.Quantum.pauliX_mulVec]
  cases b <;> rfl

/-- `QubitState.mutateX` agrees with `Cslib.Quantum.Gate.not` on `Cslib.Quantum.Qubits 1`. -/
theorem QubitState.toQubits_mutateX (q : QubitState) :
    q.mutateX.toQubits = unitaryEquiv Gate.not q.toQubits := by
  ext x
  rw [toQubits_apply, unitaryEquiv_apply]
  change q.mutateX.amp (x 0) =
    ∑ y : Fin 1 → Bool, (Gate.not : Matrix _ _ ℂ) x y * q.amp (y 0)
  have hnot : ∀ y : Fin 1 → Bool,
      (Gate.not : Matrix _ _ ℂ) x y = if x = (fun _ : Fin 1 ↦ !y 0) then 1 else 0 := by
    intro y
    exact Gate.ofPerm_apply _ x y
  simp_rw [hnot]
  have huniv : (univ : Finset (Fin 1 → Bool)) =
      {fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ true} := by
    ext y
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h : y 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h
    have := congrFun h 0
    simp at this
  rw [huniv, sum_pair hne]
  have hx : x = (fun _ : Fin 1 ↦ false) ∨ x = (fun _ : Fin 1 ↦ true) := by
    cases h : x 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  rcases hx with rfl | rfl <;> simp [QubitState.mutateX, hne, hne.symm]

/-- Mutation is an involution: `X(X q) = q`. -/
@[simp]
theorem RealQubit.mutateX_mutateX (q : RealQubit) : q.mutateX.mutateX = q := by
  ext <;> rfl

/-- Mutation is an involution on complex qubits. -/
@[simp]
theorem QubitState.mutateX_mutateX (q : QubitState) : q.mutateX.mutateX = q := by
  ext <;> rfl

/-- Conjugating `R_y(θ)` by `X` reverses the rotation angle: `X R_y(θ) X = R_y(-θ)`
(`paper.md:91–92`, reversing evolutionary direction). -/
theorem pauliXFin_conj_ryReal (θ : ℝ) :
    Matrix.pauliXFin ℝ * ryReal θ * Matrix.pauliXFin ℝ = ryReal (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.pauliXFin_apply, ryReal,
      Matrix.SpecialLinearGroup.coe_rotation, neg_div, Real.cos_neg, Real.sin_neg]

/-- Mutation reverses the direction of `R_y` rotation on real qubits:
`X(R_y(θ) q) = R_y(-θ)(X q)`. -/
theorem RealQubit.mutateX_rotateY (θ : ℝ) (q : RealQubit) :
    (q.rotateY θ).mutateX = q.mutateX.rotateY (-θ) := by
  ext <;> simp [RealQubit.mutateX, RealQubit.rotateY, neg_div, Real.cos_neg, Real.sin_neg] <;>
    ring

/-! ### Hadamard gate and uniform superposition (Eq. 6) -/

/-- The uniform superposition state `[1/√2, 1/√2]ᵀ` produced by `H |0⟩` (Eq. (6),
`paper.md:122–133`). -/
noncomputable def uniformRealQubit : RealQubit where
  a := (Real.sqrt 2)⁻¹
  b := (Real.sqrt 2)⁻¹
  norm_sq_eq := by
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    linarith

/-- First amplitude of `uniformRealQubit` equals `1 / √2`. -/
theorem uniformRealQubit_a : uniformRealQubit.a = (Real.sqrt 2)⁻¹ := by
  rfl

/-- Second amplitude of `uniformRealQubit` equals `1 / √2`. -/
theorem uniformRealQubit_b : uniformRealQubit.b = (Real.sqrt 2)⁻¹ := by
  rfl

/-- Squared `|0⟩`-amplitude of `uniformRealQubit` equals `1 / 2`. -/
theorem uniformRealQubit_a_sq : uniformRealQubit.a ^ 2 = 1 / 2 := by
  rw [uniformRealQubit_a, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Squared `|1⟩`-amplitude of `uniformRealQubit` equals `1 / 2`. -/
theorem uniformRealQubit_b_sq : uniformRealQubit.b ^ 2 = 1 / 2 := by
  rw [uniformRealQubit_b, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Amplitude product `a * b` of `uniformRealQubit` equals `1 / 2`. -/
theorem uniformRealQubit_a_mul_b : uniformRealQubit.a * uniformRealQubit.b = 1 / 2 := by
  rw [uniformRealQubit_a, uniformRealQubit_b, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The complex uniform superposition state `H |0⟩`. -/
noncomputable def uniformQubit : QubitState :=
  uniformRealQubit.toQubitState

/-- Eq. (6): applying `Cslib.Quantum.Gate.hadamardMatrix` to `[1, 0]ᵀ` yields
`[1/√2, 1/√2]ᵀ`. -/
theorem hadamardMatrix_mulVec_ketZero (b : Bool) :
    (Gate.hadamardMatrix *ᵥ RealQubit.ketZero.toQubitState.amp) b = uniformQubit.amp b := by
  cases b <;>
    simp [Gate.hadamardMatrix, mulVec, dotProduct, RealQubit.ketZero,
      RealQubit.toQubitState, uniformQubit, uniformRealQubit]

/-- Eq. (6): applying `Cslib.Quantum.Gate.hadamard` to `|0⟩` in `Cslib.Quantum.Qubits 1`
produces `uniformQubit.toQubits`. -/
theorem hadamard_eval_ketZero :
    unitaryEquiv Gate.hadamard (ket (fun _ : Fin 1 ↦ false)) = uniformQubit.toQubits := by
  ext x
  rw [unitaryEquiv_apply, QubitState.toQubits_apply]
  simp only [mulVec, dotProduct]
  have hket : ∀ y : Fin 1 → Bool,
      (ket (fun _ : Fin 1 ↦ false)).ofLp y = if y = (fun _ : Fin 1 ↦ false) then 1 else 0 :=
    fun y ↦ ket_apply _ y
  simp only [hket, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  cases hx : x 0 <;>
    simp [Gate.hadamard_apply, hx, uniformQubit, uniformRealQubit, RealQubit.toQubitState]

/-- The uniform superposition `H |0⟩` yields outcome `0` with exact probability `1/2`. -/
theorem measureProb_uniformQubit_false :
    measureProb uniformQubit.toQubits {fun _ : Fin 1 ↦ false} = 1 / 2 := by
  simp only [measureProb, sum_singleton, QubitState.toQubits_apply, QubitState.amp_false,
    uniformQubit, uniformRealQubit, RealQubit.toQubitState, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- The uniform superposition `H |0⟩` yields outcome `1` with exact probability `1/2`. -/
theorem measureProb_uniformQubit_true :
    measureProb uniformQubit.toQubits {fun _ : Fin 1 ↦ true} = 1 / 2 := by
  simp only [measureProb, sum_singleton, QubitState.toQubits_apply, QubitState.amp_true,
    uniformQubit, uniformRealQubit, RealQubit.toQubitState, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

end Papers.arxiv_2405_05982
