module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijiang Ma, Tan Chye Cheah, "Quantum
   evolutionary algorithm for TSP combinatorial optimisation problem", arXiv:2409.13788v1,
   https://arxiv.org/abs/2409.13788v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Evolutionary Algorithm for TSP (`arXiv:2409.13788v1`)

Core mathematical objects for the formalization of Yijiang Ma and Tan Chye Cheah,
*"Quantum evolutionary algorithm for TSP combinatorial optimisation problem"*
(`arXiv:2409.13788v1`).

## Main definitions

* `Papers.arxiv_2409_13788.Qubit`: normalized real-amplitude qubit `(α, β)` with
  `α ^ 2 + β ^ 2 = 1` (§1.1.1, §3.1.1), bridged to `Cslib.Quantum.Qubits 1` and `PMF Bool`.
* `Papers.arxiv_2409_13788.QuantumChromosome`: `m`-qubit amplitude matrix (§3.1.1, Eq. (1)),
  bridged to `Cslib.Quantum.Qubits m`.
* `Papers.arxiv_2409_13788.hadamardGate`, `pauliXGate`, `pauliYGate`, `pauliZGate`,
  `cnotGate`, `toffoliGate`, `fredkinGate`: single- and multi-qubit gates from §1.1.1 on
  `Cslib.Quantum.Gate`.
* `Papers.arxiv_2409_13788.rotationMatrix`, `rotationGate`, `Qubit.rotate`, `Qubit.init`,
  `Qubit.swap`, `dynamicStepSize`: QGA initialization (Eqs. (2)–(4)), quantum mutation (§3.1.6),
  revolving gate update (Eqs. (5)–(6)), and dynamic angular step schedule (§3.2.3).
* `Papers.arxiv_2409_13788.bitsToNat`, `tourCost`, `IsOptimalTour`, `repairTour`,
  `orderCrossover`, `eliteReplace`, `bestTourAt`: binary decoding, TSP tour fitness, duplicate-city
  repair (§3.1.3), order-preserving decimal crossover (§3.1.5), elite selection (§3.1.4), and
  elitist generation tracking (§3.1.8).
-/

public section

namespace Papers.arxiv_2409_13788

open scoped BigOperators
open Cslib.Quantum

private theorem submatrix_funUnique_mem_unitary {U : Matrix Bool Bool ℂ}
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    U.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) ∈
      Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hU]
  ext x y
  have hxy : x 0 = y 0 ↔ x = y :=
    ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => congr_fun h 0⟩
  simp [Matrix.submatrix, Matrix.one_apply, hxy]

/-! ### Single-qubit states and multi-qubit chromosomes (§1.1.1, §3.1.1 Eq. (1)) -/

/-- A normalized single-qubit state `|ψ⟩ = α|0⟩ + β|1⟩` with real amplitudes satisfying
`α² + β² = 1` (`arXiv:2409.13788v1`, §1.1.1, §3.1.1). -/
@[ext]
structure Qubit where
  /-- Probability amplitude `α` of the computational basis state `|0⟩`. -/
  α : ℝ
  /-- Probability amplitude `β` of the computational basis state `|1⟩`. -/
  β : ℝ
  /-- Normalization condition `α² + β² = 1`. -/
  norm_sq : α ^ 2 + β ^ 2 = 1

namespace Qubit

/-- The computational basis state `|0⟩ = (1, 0)`. -/
def ketZero : Qubit where
  α := 1
  β := 0
  norm_sq := by norm_num

@[simp]
theorem ketZero_α : ketZero.α = 1 := by rfl

@[simp]
theorem ketZero_β : ketZero.β = 0 := by rfl

/-- The computational basis state `|1⟩ = (0, 1)`. -/
def ketOne : Qubit where
  α := 0
  β := 1
  norm_sq := by norm_num

@[simp]
theorem ketOne_α : ketOne.α = 0 := by rfl

@[simp]
theorem ketOne_β : ketOne.β = 1 := by rfl

instance : Inhabited Qubit := ⟨ketZero⟩

/-- The equal-superposition state `H|0⟩ = (1/√2, 1/√2)` (`arXiv:2409.13788v1`, §3.1.1 Eq. (2)). -/
noncomputable def plusState : Qubit where
  α := (Real.sqrt 2)⁻¹
  β := (Real.sqrt 2)⁻¹
  norm_sq := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

@[simp]
theorem plusState_α : plusState.α = (Real.sqrt 2)⁻¹ := by rfl

@[simp]
theorem plusState_β : plusState.β = (Real.sqrt 2)⁻¹ := by rfl

/-- Probability `α²` of measuring `|0⟩` (`arXiv:2409.13788v1`, §1.1.1, §3.1.2). -/
def probZero (q : Qubit) : ℝ := q.α ^ 2

/-- Probability `β²` of measuring `|1⟩` (`arXiv:2409.13788v1`, §1.1.1, §3.1.2). -/
def probOne (q : Qubit) : ℝ := q.β ^ 2

theorem probZero_eq (q : Qubit) : q.probZero = q.α ^ 2 := by rfl

theorem probOne_eq (q : Qubit) : q.probOne = q.β ^ 2 := by rfl

theorem probZero_nonneg (q : Qubit) : 0 ≤ q.probZero := sq_nonneg q.α

theorem probOne_nonneg (q : Qubit) : 0 ≤ q.probOne := sq_nonneg q.β

theorem probZero_add_probOne (q : Qubit) : q.probZero + q.probOne = 1 := q.norm_sq

theorem probZero_le_one (q : Qubit) : q.probZero ≤ 1 := by
  have h1 := q.probOne_nonneg
  have h2 := q.probZero_add_probOne
  linarith

theorem probOne_le_one (q : Qubit) : q.probOne ≤ 1 := by
  have h1 := q.probZero_nonneg
  have h2 := q.probZero_add_probOne
  linarith

/-- Embedding of `Qubit` into the canonical 1-qubit Hilbert space `Cslib.Quantum.Qubits 1`. -/
noncomputable def toQubits1 (q : Qubit) : Qubits 1 :=
  WithLp.toLp 2 fun x : Fin 1 → Bool => if x 0 then (q.β : ℂ) else (q.α : ℂ)

@[simp]
theorem toQubits1_apply (q : Qubit) (x : Fin 1 → Bool) :
    q.toQubits1.ofLp x = if x 0 then (q.β : ℂ) else (q.α : ℂ) := by
  rfl

/-- Every `Qubit` maps to a unit vector in `Cslib.Quantum.Qubits 1`. -/
theorem norm_toQubits1 (q : Qubit) : ‖q.toQubits1‖ = 1 := by
  have hsq : ‖q.toQubits1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard :
        (Finset.univ : Finset (Fin 1 → Bool)) =
          {fun _ => false, fun _ => true} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; funext i; fin_cases i; exact hx
      · right; funext i; fin_cases i; exact hx
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
      intro h
      have := congr_fun h 0
      simp at this
    rw [hcard, Finset.sum_pair hne]
    simp [toQubits1, Complex.norm_real, Real.norm_eq_abs, sq_abs, q.norm_sq]
  nlinarith [norm_nonneg q.toQubits1]

/-- Born-rule measurement distribution on `Bool` induced via `Cslib.Quantum.measure`
(`arXiv:2409.13788v1`, §1.1.1, §3.1.2). -/
noncomputable def measurePMF (q : Qubit) : PMF Bool :=
  (Cslib.Quantum.measure q.toQubits1 q.norm_toQubits1).map fun x => x 0

theorem measurePMF_apply_false (q : Qubit) :
    q.measurePMF false = ENNReal.ofReal q.probZero := by
  rw [measurePMF, PMF.map_apply, tsum_eq_single (fun _ : Fin 1 => false)]
  · simp [Cslib.Quantum.measure_apply, toQubits1, probZero, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  · intro a ha
    have hne : false ≠ a 0 := by
      intro h0
      apply ha
      funext i; fin_cases i; exact h0.symm
    simp [hne]

theorem measurePMF_apply_true (q : Qubit) :
    q.measurePMF true = ENNReal.ofReal q.probOne := by
  rw [measurePMF, PMF.map_apply, tsum_eq_single (fun _ : Fin 1 => true)]
  · simp [Cslib.Quantum.measure_apply, toQubits1, probOne, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  · intro a ha
    have hne : true ≠ a 0 := by
      intro h0
      apply ha
      funext i; fin_cases i; exact h0.symm
    simp [hne]

/-- Deterministic collapse rule comparing `α²` and `β²` (`arXiv:2409.13788v1`, §3.1.2): returns
`true`
(`|1⟩`) when `α² < β²` and `false` (`|0⟩`) otherwise. -/
noncomputable def collapse (q : Qubit) : Bool := by
  classical
  exact if q.probZero < q.probOne then true else false

theorem collapse_eq_true_iff (q : Qubit) : q.collapse = true ↔ q.probZero < q.probOne := by
  unfold collapse
  split_ifs with h <;> simp [h]

theorem collapse_eq_false_iff (q : Qubit) : q.collapse = false ↔ q.probOne ≤ q.probZero := by
  unfold collapse
  split_ifs with h <;> simp [h, not_lt.mp]

/-- Quantum revolving gate update `U(θ) (α, β)ᵀ` (`arXiv:2409.13788v1`, §3.1.7 Eqs. (5)–(6)). -/
noncomputable def rotate (θ : ℝ) (q : Qubit) : Qubit where
  α := Real.cos θ * q.α - Real.sin θ * q.β
  β := Real.sin θ * q.α + Real.cos θ * q.β
  norm_sq := by
    have hcs := Real.sin_sq_add_cos_sq θ
    have hq := q.norm_sq
    nlinarith [sq_nonneg (Real.cos θ * q.α - Real.sin θ * q.β),
      sq_nonneg (Real.sin θ * q.α + Real.cos θ * q.β)]

@[simp]
theorem rotate_α (θ : ℝ) (q : Qubit) :
    (q.rotate θ).α = Real.cos θ * q.α - Real.sin θ * q.β := by
  rfl

@[simp]
theorem rotate_β (θ : ℝ) (q : Qubit) :
    (q.rotate θ).β = Real.sin θ * q.α + Real.cos θ * q.β := by
  rfl

/-- Single-qubit initialization `U(θ)(H|0⟩)` (`arXiv:2409.13788v1`, §3.1.1 Eqs. (2)–(4)). -/
noncomputable def init (θ : ℝ) : Qubit :=
  plusState.rotate θ

theorem init_eq_rotate_plusState (θ : ℝ) : init θ = plusState.rotate θ := by rfl

/-- Quantum mutation exchanging amplitudes `(α, β) ↦ (β, α)` (`arXiv:2409.13788v1`, §3.1.6). -/
def swap (q : Qubit) : Qubit where
  α := q.β
  β := q.α
  norm_sq := by rw [add_comm]; exact q.norm_sq

@[simp]
theorem swap_α (q : Qubit) : q.swap.α = q.β := by rfl

@[simp]
theorem swap_β (q : Qubit) : q.swap.β = q.α := by rfl

end Qubit

/-- An `m`-qubit quantum chromosome storing `m` single-qubit amplitude pairs
(`arXiv:2409.13788v1`, §3.1.1 Eq. (1)). -/
@[ext]
structure QuantumChromosome (m : ℕ) where
  /-- The `j`-th qubit of the chromosome. -/
  qubits : Fin m → Qubit

namespace QuantumChromosome

instance (m : ℕ) : Inhabited (QuantumChromosome m) := ⟨⟨fun _ => Qubit.ketZero⟩⟩

/-- The `2 × m` amplitude matrix of Eq. (1) (`arXiv:2409.13788v1`, §3.1.1), with row `false`
containing `α₁, …, αₘ` and row `true` containing `β₁, …, βₘ`. -/
def ampMatrix {m : ℕ} (c : QuantumChromosome m) : Matrix Bool (Fin m) ℝ :=
  fun b j => if b then (c.qubits j).β else (c.qubits j).α

@[simp]
theorem ampMatrix_false {m : ℕ} (c : QuantumChromosome m) (j : Fin m) :
    c.ampMatrix false j = (c.qubits j).α := by
  rfl

@[simp]
theorem ampMatrix_true {m : ℕ} (c : QuantumChromosome m) (j : Fin m) :
    c.ampMatrix true j = (c.qubits j).β := by
  rfl

/-- Product-state embedding of an `m`-qubit chromosome into the `2ᵐ`-dimensional Hilbert space
`Cslib.Quantum.Qubits m` (`arXiv:2409.13788v1`, §3.1.1). -/
noncomputable def toQubits {m : ℕ} (c : QuantumChromosome m) : Qubits m :=
  WithLp.toLp 2 fun x : Fin m → Bool =>
    ∏ j : Fin m, if x j then ((c.qubits j).β : ℂ) else ((c.qubits j).α : ℂ)

@[simp]
theorem toQubits_apply {m : ℕ} (c : QuantumChromosome m) (x : Fin m → Bool) :
    c.toQubits.ofLp x =
      ∏ j : Fin m, if x j then ((c.qubits j).β : ℂ) else ((c.qubits j).α : ℂ) := by
  rfl

/-- Mutate qubit `j` of the chromosome by swapping its amplitudes (`arXiv:2409.13788v1`, §3.1.6). -/
def mutateAt {m : ℕ} (c : QuantumChromosome m) (j : Fin m) : QuantumChromosome m where
  qubits := Function.update c.qubits j (c.qubits j).swap

@[simp]
theorem mutateAt_qubits {m : ℕ} (c : QuantumChromosome m) (j k : Fin m) :
    (c.mutateAt j).qubits k = Function.update c.qubits j (c.qubits j).swap k := by
  rfl

/-- Update every qubit `j` of the chromosome by a rotation angle `θ j` (`arXiv:2409.13788v1`,
§3.1.7). -/
noncomputable def rotateAll {m : ℕ} (θ : Fin m → ℝ) (c : QuantumChromosome m) :
    QuantumChromosome m where
  qubits j := (c.qubits j).rotate (θ j)

@[simp]
theorem rotateAll_qubits {m : ℕ} (θ : Fin m → ℝ) (c : QuantumChromosome m) (j : Fin m) :
    (c.rotateAll θ).qubits j = (c.qubits j).rotate (θ j) := by
  rfl

end QuantumChromosome

/-! ### Quantum gates (§1.1.1, §3.1.1 Eqs. (2)–(3), §3.1.7 Eq. (5)) -/

/-- The single-qubit Hadamard gate `H` (`arXiv:2409.13788v1`, §1.1.1, §3.1.1 Eq. (2)), reusing
`Cslib.Quantum.Gate.hadamard`. -/
noncomputable abbrev hadamardGate : Gate 1 := Gate.hadamard

/-- The real `2 × 2` Hadamard matrix `(1/√2) [[1, 1], [1, -1]]` (`arXiv:2409.13788v1`, §3.1.1
Eq. (2)). -/
noncomputable def hadamardReal : Matrix Bool Bool ℝ :=
  fun b c => (if b && c then -1 else 1) * (Real.sqrt 2)⁻¹

@[simp]
theorem hadamardReal_apply (b c : Bool) :
    hadamardReal b c = (if b && c then -1 else 1) * (Real.sqrt 2)⁻¹ := by
  rfl

/-- The single-qubit Pauli-X (NOT / bit-flip) gate (`arXiv:2409.13788v1`, §1.1.1), reusing
`Cslib.Quantum.Gate.not`. -/
noncomputable abbrev pauliXGate : Gate 1 := Gate.not

theorem pauliXGate_apply (y x : Fin 1 → Bool) :
    (pauliXGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = (fun _ : Fin 1 => !x 0) then 1 else 0 := by
  unfold pauliXGate Gate.not Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  change (if y = (fun _ : Fin 1 => !x 0) then (1 : ℂ) else 0) = _
  by_cases hy : y = (fun _ : Fin 1 => !x 0) <;> simp only [hy, ↓reduceIte]

/-- The `2 × 2` Pauli-Y matrix `[[0, -i], [i, 0]]` (`arXiv:2409.13788v1`, §1.1.1). -/
noncomputable def pauliYMatrix : Matrix Bool Bool ℂ :=
  fun b c => if b = !c then (if b then Complex.I else -Complex.I) else 0

@[simp]
theorem pauliYMatrix_apply (b c : Bool) :
    pauliYMatrix b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rfl

theorem pauliYMatrix_mem_unitaryGroup : pauliYMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [pauliYMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.I_mul_I]

/-- The single-qubit Pauli-Y gate (`arXiv:2409.13788v1`, §1.1.1). -/
noncomputable def pauliYGate : Gate 1 :=
  ⟨pauliYMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_funUnique_mem_unitary pauliYMatrix_mem_unitaryGroup⟩

theorem pauliYGate_apply (y x : Fin 1 → Bool) :
    (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = pauliYMatrix (y 0) (x 0) := by
  rfl

/-- The single-qubit Pauli-Z gate (`arXiv:2409.13788v1`, §1.1.1), built from
`Cslib.Quantum.pauliZ`. -/
noncomputable def pauliZGate : Gate 1 :=
  ⟨pauliZ.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_funUnique_mem_unitary pauliZ_mem_unitaryGroup⟩

theorem pauliZGate_apply (y x : Fin 1 → Bool) :
    (pauliZGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = pauliZ (y 0) (x 0) := by
  rfl

/-- The two-qubit CNOT gate (`arXiv:2409.13788v1`, §1.1.1), reusing `Cslib.Quantum.Gate.cnot`. -/
noncomputable abbrev cnotGate : Gate 2 := Gate.cnot

theorem cnotGate_apply (y x : Fin 2 → Bool) :
    (cnotGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = Function.update x 1 (x 1 ^^ x 0) then 1 else 0 := by
  unfold cnotGate Gate.cnot Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  change (if y = Function.update x 1 (x 1 ^^ x 0) then (1 : ℂ) else 0) = _
  by_cases hy : y = Function.update x 1 (x 1 ^^ x 0) <;> simp only [hy, ↓reduceIte]

/-- The three-qubit Toffoli (CCNOT) gate (`arXiv:2409.13788v1`, §1.1.1), reusing
`Cslib.Quantum.Gate.toffoli`. -/
noncomputable abbrev toffoliGate : Gate 3 := Gate.toffoli

theorem toffoliGate_apply (y x : Fin 3 → Bool) :
    (toffoliGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
  unfold toffoliGate Gate.toffoli Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  change (if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then (1 : ℂ) else 0) = _
  by_cases hy : y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) <;> simp only [hy, ↓reduceIte]

/-- The classical controlled-SWAP involution on 3 bits (`arXiv:2409.13788v1`, §1.1.1). -/
def fredkinFun (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i => if x 0 then (if i = 1 then x 2 else if i = 2 then x 1 else x 0) else x i

theorem fredkinFun_apply (x : Fin 3 → Bool) (i : Fin 3) :
    fredkinFun x i = if x 0 then (if i = 1 then x 2 else if i = 2 then x 1 else x 0) else x i := by
  rfl

theorem fredkinFun_involutive : Function.Involutive fredkinFun := by
  intro x
  funext i
  cases hx0 : x 0 <;> fin_cases i <;> simp [fredkinFun, hx0]

/-- The three-qubit Fredkin (controlled-SWAP) gate (`arXiv:2409.13788v1`, §1.1.1), built via
`Cslib.Quantum.Gate.ofInvolutive`. -/
noncomputable def fredkinGate : Gate 3 :=
  Gate.ofInvolutive fredkinFun fredkinFun_involutive

theorem fredkinGate_apply (y x : Fin 3 → Bool) :
    (fredkinGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = fredkinFun x then 1 else 0 := by
  by_cases hy : y = fredkinFun x <;>
    simp [fredkinGate, Gate.ofInvolutive, Gate.ofPerm_apply, hy]

/-- The real `2 × 2` quantum rotation matrix `U(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`
(`arXiv:2409.13788v1`, §3.1.1 Eq. (3), §3.1.7 Eq. (5)). -/
noncomputable def rotationMatrix (θ : ℝ) : Matrix Bool Bool ℝ :=
  fun b c =>
    match b, c with
    | false, false => Real.cos θ
    | false, true => -Real.sin θ
    | true, false => Real.sin θ
    | true, true => Real.cos θ

@[simp]
theorem rotationMatrix_ff (θ : ℝ) : rotationMatrix θ false false = Real.cos θ := by rfl

@[simp]
theorem rotationMatrix_ft (θ : ℝ) : rotationMatrix θ false true = -Real.sin θ := by rfl

@[simp]
theorem rotationMatrix_tf (θ : ℝ) : rotationMatrix θ true false = Real.sin θ := by rfl

@[simp]
theorem rotationMatrix_tt (θ : ℝ) : rotationMatrix θ true true = Real.cos θ := by rfl

/-- Complex embedding of `rotationMatrix θ` into `Matrix Bool Bool ℂ`. -/
noncomputable def rotationMatrixC (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c => (rotationMatrix θ b c : ℂ)

@[simp]
theorem rotationMatrixC_apply (θ : ℝ) (b c : Bool) :
    rotationMatrixC θ b c = (rotationMatrix θ b c : ℂ) := by
  rfl

theorem rotationMatrixC_mem_unitaryGroup (θ : ℝ) :
    rotationMatrixC θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  cases b <;> cases c <;>
    simp only [rotationMatrixC, rotationMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_bool, Complex.star_def,
      Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · simp only [Complex.ofReal_neg]; linear_combination hcs
  · simp only [Complex.ofReal_neg]; ring
  · simp only [Complex.ofReal_neg]; ring
  · linear_combination hcs

/-- The single-qubit revolving gate `U(θ)` as a `Cslib.Quantum.Gate 1`
(`arXiv:2409.13788v1`, §3.1.1 Eq. (3), §3.1.7 Eq. (5)). -/
noncomputable def rotationGate (θ : ℝ) : Gate 1 :=
  ⟨(rotationMatrixC θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_funUnique_mem_unitary (rotationMatrixC_mem_unitaryGroup θ)⟩

theorem rotationGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotationGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (rotationMatrix θ (y 0) (x 0) : ℂ) := by
  rfl

/-- Rotation direction rule from §3.1.7 (`arXiv:2409.13788v1`): `+1` when the evolutionary
sample bit
is `1` and the current bit is `0`, `-1` when sample is `0` and current is `1`, and `0` when equal.
-/
def rotationDirection (sample current : Bool) : ℤ :=
  match sample, current with
  | true, false => 1
  | false, true => -1
  | _, _ => 0

@[simp]
theorem rotationDirection_tf : rotationDirection true false = 1 := by rfl

@[simp]
theorem rotationDirection_ft : rotationDirection false true = -1 := by rfl

@[simp]
theorem rotationDirection_same (b : Bool) : rotationDirection b b = 0 := by
  cases b <;> rfl

/-- Quadrant-aware rotation direction `s(α, β)` multiplying `rotationDirection` by `-1` when
`α · β < 0` (quadrants II and IV). -/
noncomputable def quadrantDirection (q : Qubit) (sample current : Bool) : ℤ := by
  classical
  exact if q.α * q.β < 0 then -rotationDirection sample current
    else rotationDirection sample current

theorem quadrantDirection_of_nonneg {q : Qubit} (h : 0 ≤ q.α * q.β) (sample current : Bool) :
    quadrantDirection q sample current = rotationDirection sample current := by
  unfold quadrantDirection
  simp [not_lt.mpr h]

theorem quadrantDirection_of_neg {q : Qubit} (h : q.α * q.β < 0) (sample current : Bool) :
    quadrantDirection q sample current = -rotationDirection sample current := by
  unfold quadrantDirection
  simp [h]

/-- Dynamic angular step size `Δθ(g) = 0.01 · (G_max / (g + 1))`
(`arXiv:2409.13788v1`, §3.1.7, §3.2.3). -/
noncomputable def dynamicStepSize (genMax gen : ℕ) : ℝ :=
  (1 / 100 : ℝ) * ((genMax : ℝ) / ((gen : ℝ) + 1))

theorem dynamicStepSize_eq (genMax gen : ℕ) :
    dynamicStepSize genMax gen = (1 / 100 : ℝ) * ((genMax : ℝ) / ((gen : ℝ) + 1)) := by
  rfl

/-! ### Binary decoding, TSP tours, repair, crossover, and elite selection (§3.1–§3.2) -/

/-- Binary-to-decimal decoding of an `n`-bit gene into a natural number in `[0, 2ⁿ)`
(`arXiv:2409.13788v1`, §3.1.1, §3.1.3). -/
def bitsToNat {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if b i then 2 ^ i.val else 0

theorem bitsToNat_eq {n : ℕ} (b : Fin n → Bool) :
    bitsToNat b = ∑ i : Fin n, if b i then 2 ^ i.val else 0 := by
  rfl

/-- Cyclic successor `(k + 1) mod n` on `Fin n`. -/
def nextFin {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Cyclic predecessor `(k + n - 1) mod n` on `Fin n`. -/
def prevFin {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

@[simp]
theorem nextFin_val {n : ℕ} (k : Fin n) : (nextFin k).val = (k.val + 1) % n := by rfl

@[simp]
theorem prevFin_val {n : ℕ} (k : Fin n) : (prevFin k).val = (k.val + n - 1) % n := by rfl

theorem prevFin_nextFin {n : ℕ} (k : Fin n) : prevFin (nextFin k) = k := by
  ext
  simp only [prevFin_val, nextFin_val]
  have hk := k.isLt
  by_cases h : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : k.val + 1 + n - 1 = k.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : k.val + 1 = n := by omega
    rw [h1, Nat.mod_self]
    have h2 : 0 + n - 1 = k.val := by omega
    rw [h2, Nat.mod_eq_of_lt hk]

theorem nextFin_prevFin {n : ℕ} (k : Fin n) : nextFin (prevFin k) = k := by
  ext
  simp only [nextFin_val, prevFin_val]
  have hk := k.isLt
  by_cases h : k.val = 0
  · rw [h]
    have h1 : 0 + n - 1 = n - 1 := by omega
    have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : n - 1 + 1 = n := by omega
    rw [h1, hmod, h2, Nat.mod_self]
  · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
    have hmod : ((k.val - 1) + n) % n = k.val - 1 := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : k.val - 1 + 1 = k.val := by omega
    rw [h1, hmod, h2, Nat.mod_eq_of_lt hk]

/-- Cyclic shift permutation `k ↦ nextFin k` on `Fin n`. -/
def nextFinPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := nextFin
  invFun := prevFin
  left_inv := prevFin_nextFin
  right_inv := nextFin_prevFin

@[simp]
theorem nextFinPerm_apply {n : ℕ} (k : Fin n) : nextFinPerm n k = nextFin k := by rfl

@[simp]
theorem nextFinPerm_symm_apply {n : ℕ} (k : Fin n) : (nextFinPerm n).symm k = prevFin k := by rfl

/-- Total cyclic length of a TSP tour `π : Equiv.Perm (Fin n)` under distance matrix `d`
(`arXiv:2409.13788v1`, §3.1.3, §3.2.1). -/
def tourCost {n : ℕ} (d : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, d (π k) (π (nextFin k))

theorem tourCost_eq {n : ℕ} (d : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    tourCost d π = ∑ k : Fin n, d (π k) (π (nextFin k)) := by
  rfl

/-- A tour `π : Equiv.Perm (Fin n)` is globally optimal for distance matrix `d` if no permutation
has strictly smaller tour cost (`arXiv:2409.13788v1`, §3.2.1). -/
def IsOptimalTour {n : ℕ} (d : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), tourCost d π ≤ tourCost d σ

theorem isOptimalTour_iff {n : ℕ} (d : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    IsOptimalTour d π ↔ ∀ σ : Equiv.Perm (Fin n), tourCost d π ≤ tourCost d σ :=
  Iff.rfl

/-- Predicate holding when position `i` of raw decoded city indices `raw : Fin n → ℕ` is a valid
city (`raw i < n`) and its first occurrence in `raw`. -/
def isFirstValid {n : ℕ} (raw : Fin n → ℕ) (i : Fin n) : Bool :=
  decide (raw i < n ∧ ∀ j : Fin n, j < i → raw j ≠ raw i)

theorem isFirstValid_eq_true_iff {n : ℕ} (raw : Fin n → ℕ) (i : Fin n) :
    isFirstValid raw i = true ↔ raw i < n ∧ ∀ j : Fin n, j < i → raw j ≠ raw i := by
  simp [isFirstValid]

private def validPositions {n : ℕ} (raw : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter (isFirstValid raw)

private def badPositions {n : ℕ} (raw : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i => !isFirstValid raw i

private def keptCities {n : ℕ} (raw : Fin n → ℕ) : List (Fin n) :=
  (validPositions raw).pmap (fun i hi => ⟨raw i, (of_decide_eq_true hi).1⟩) fun _ hi =>
    (List.mem_filter.mp hi).2

private def missingCities {n : ℕ} (raw : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter fun c => decide (c ∉ keptCities raw)

private theorem validPositions_nodup {n : ℕ} (raw : Fin n → ℕ) :
    (validPositions raw).Nodup :=
  (List.nodup_finRange n).filter _

private theorem keptCities_nodup {n : ℕ} (raw : Fin n → ℕ) :
    (keptCities raw).Nodup := by
  rw [keptCities]
  refine (validPositions_nodup raw).pmap ?_
  intro a ha b hb hval
  have hfa := of_decide_eq_true ha
  have hfb := of_decide_eq_true hb
  have heq : raw a = raw b := congrArg Fin.val hval
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd heq (hfb.2 a hlt)
  · rfl
  · exact absurd heq.symm (hfa.2 b hgt)

private theorem missingCities_nodup {n : ℕ} (raw : Fin n → ℕ) :
    (missingCities raw).Nodup :=
  (List.nodup_finRange n).filter _

private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [List.filter, h] <;> omega

private theorem keptCities_length {n : ℕ} (raw : Fin n → ℕ) :
    (keptCities raw).length = (validPositions raw).length := by
  simp [keptCities]

private theorem missingCities_length_add_keptCities_length {n : ℕ} (raw : Fin n → ℕ) :
    (missingCities raw).length + (keptCities raw).length = n := by
  have h1 : (missingCities raw).length =
      ((List.finRange n).filter fun c => !decide (c ∈ keptCities raw)).length := by
    unfold missingCities
    apply congrArg List.length
    apply List.filter_congr
    intro c _
    simp
  have h2 := length_filter_add_not (List.finRange n) (fun c => decide (c ∈ keptCities raw))
  have h3 : ((List.finRange n).filter fun c => decide (c ∈ keptCities raw)).length =
      (keptCities raw).length := by
    have hperm : ((List.finRange n).filter fun c => decide (c ∈ keptCities raw)).Perm
        (keptCities raw) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
        (keptCities_nodup raw)).mpr ?_
      intro c
      simp [List.mem_finRange]
    exact hperm.length_eq
  rw [List.length_finRange] at h2
  omega

private theorem badPositions_length_eq_missingCities_length {n : ℕ} (raw : Fin n → ℕ) :
    (badPositions raw).length = (missingCities raw).length := by
  have h1 := length_filter_add_not (List.finRange n) (isFirstValid raw)
  rw [List.length_finRange] at h1
  have h2 := missingCities_length_add_keptCities_length raw
  have h3 := keptCities_length raw
  have hv : (validPositions raw).length + (badPositions raw).length = n := h1
  omega

/-- Underlying map of the duplicate-city repair operator (`arXiv:2409.13788v1`, §3.1.3): preserves
every first valid occurrence in place and fills each duplicate or out-of-range slot with the
corresponding missing city in `Fin n`. -/
def repairFun {n : ℕ} (raw : Fin n → ℕ) (i : Fin n) : Fin n :=
  if h : isFirstValid raw i = true then
    ⟨raw i, (of_decide_eq_true h).1⟩
  else
    let idx := (badPositions raw).idxOf i
    have hmem : i ∈ badPositions raw := by
      simp [badPositions, List.mem_finRange, h]
    have hlt : idx < (missingCities raw).length := by
      rw [← badPositions_length_eq_missingCities_length]
      exact List.idxOf_lt_length_of_mem hmem
    (missingCities raw)[idx]'hlt

private theorem repairFun_mem_keptCities_of_valid {n : ℕ} (raw : Fin n → ℕ) {i : Fin n}
    (hi : isFirstValid raw i = true) : repairFun raw i ∈ keptCities raw := by
  simp only [repairFun, hi, ↓reduceDIte, keptCities, List.mem_pmap]
  exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩, rfl⟩

private theorem repairFun_mem_missingCities_of_bad {n : ℕ} (raw : Fin n → ℕ) {i : Fin n}
    (hi : isFirstValid raw i ≠ true) : repairFun raw i ∈ missingCities raw := by
  simp only [repairFun, hi]
  exact List.getElem_mem _

private theorem repairFun_injective {n : ℕ} (raw : Fin n → ℕ) :
    Function.Injective (repairFun raw) := by
  intro i j hij
  by_cases hi : isFirstValid raw i = true <;> by_cases hj : isFirstValid raw j = true
  · have hfi := of_decide_eq_true hi
    have hfj := of_decide_eq_true hj
    simp only [repairFun, hi, hj, ↓reduceDIte, Fin.mk.injEq] at hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hfj.2 i hlt)
    · rfl
    · exact absurd hij.symm (hfi.2 j hgt)
  · exfalso
    have h1 := repairFun_mem_keptCities_of_valid raw hi
    have h2 := repairFun_mem_missingCities_of_bad raw hj
    rw [← hij] at h2
    exact (of_decide_eq_true (List.mem_filter.mp h2).2) h1
  · exfalso
    have h1 := repairFun_mem_missingCities_of_bad raw hi
    have h2 := repairFun_mem_keptCities_of_valid raw hj
    rw [hij] at h1
    exact (of_decide_eq_true (List.mem_filter.mp h1).2) h2
  · simp only [repairFun, hi, hj] at hij
    have hidx : (badPositions raw).idxOf i = (badPositions raw).idxOf j :=
      (List.Nodup.getElem_inj_iff (missingCities_nodup raw)).mp hij
    have hmi : i ∈ badPositions raw := by simp [badPositions, List.mem_finRange, hi]
    have hmj : j ∈ badPositions raw := by simp [badPositions, List.mem_finRange, hj]
    have hli : (badPositions raw).idxOf i < (badPositions raw).length :=
      List.idxOf_lt_length_of_mem hmi
    have hlj : (badPositions raw).idxOf j < (badPositions raw).length :=
      List.idxOf_lt_length_of_mem hmj
    calc i = (badPositions raw)[(badPositions raw).idxOf i]'hli := (List.getElem_idxOf hli).symm
      _ = (badPositions raw)[(badPositions raw).idxOf j]'hlj := by simp [hidx]
      _ = j := List.getElem_idxOf hlj

/-- Duplicate-city repair operator returning a valid TSP permutation tour `Equiv.Perm (Fin n)`
from any raw decoded sequence `raw : Fin n → ℕ` (`arXiv:2409.13788v1`, §3.1.3). -/
noncomputable def repairTour {n : ℕ} (raw : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (repairFun raw)
    (Finite.injective_iff_bijective.mp (repairFun_injective raw))

theorem repairTour_apply_of_firstValid {n : ℕ} (raw : Fin n → ℕ) {i : Fin n}
    (hi : isFirstValid raw i = true) :
    (repairTour raw i).val = raw i := by
  change (repairFun raw i).val = raw i
  simp [repairFun, hi]

theorem repairTour_apply_not_valid_of_missing {n : ℕ} (raw : Fin n → ℕ) {c : Fin n}
    (hc : ∀ j : Fin n, raw j ≠ c.val) :
    isFirstValid raw ((repairTour raw).symm c) ≠ true := by
  intro hvalid
  have hval := repairTour_apply_of_firstValid raw hvalid
  rw [Equiv.apply_symm_apply] at hval
  exact hc ((repairTour raw).symm c) hval.symm

private def inSeg {n : ℕ} (lo hi : ℕ) (i : Fin n) : Bool :=
  decide (lo ≤ i.val ∧ i.val < hi)

private def segPositions {n : ℕ} (lo hi : ℕ) : List (Fin n) :=
  (List.finRange n).filter (inSeg lo hi)

private def outPositions {n : ℕ} (lo hi : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i => !inSeg lo hi i

private def segCities {n : ℕ} (p1 : Equiv.Perm (Fin n)) (lo hi : ℕ) : List (Fin n) :=
  (segPositions lo hi).map p1

private def remCities {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ) : List (Fin n) :=
  ((List.finRange n).map p2).filter fun c => decide (c ∉ segCities p1 lo hi)

private theorem segCities_nodup {n : ℕ} (p1 : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    (segCities p1 lo hi).Nodup :=
  ((List.nodup_finRange n).filter _).map p1.injective

private theorem remCities_nodup {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    (remCities p1 p2 lo hi).Nodup :=
  ((List.nodup_finRange n).map p2.injective).filter _

private theorem outPositions_length_eq_remCities_length {n : ℕ}
    (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    (outPositions (n := n) lo hi).length = (remCities p1 p2 lo hi).length := by
  have h1 := length_filter_add_not (List.finRange n) (inSeg lo hi)
  rw [List.length_finRange] at h1
  have h2 := length_filter_add_not ((List.finRange n).map p2)
    (fun c => decide (c ∈ segCities p1 lo hi))
  rw [List.length_map, List.length_finRange] at h2
  have h3 : (((List.finRange n).map p2).filter fun c => decide (c ∈ segCities p1 lo hi)).length =
      (segCities p1 lo hi).length := by
    have hperm :
        (((List.finRange n).map p2).filter fun c => decide (c ∈ segCities p1 lo hi)).Perm
          (segCities p1 lo hi) := by
      refine (List.perm_ext_iff_of_nodup
        (((List.nodup_finRange n).map p2.injective).filter _)
        (segCities_nodup p1 lo hi)).mpr ?_
      intro c
      simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hc => ⟨⟨p2.symm c, by simp⟩, hc⟩⟩
    exact hperm.length_eq
  have h4 : (remCities p1 p2 lo hi).length =
      (((List.finRange n).map p2).filter fun c => !decide (c ∈ segCities p1 lo hi)).length := by
    unfold remCities
    apply congrArg List.length
    apply List.filter_congr
    intro c _
    simp
  have h5 : (segCities p1 lo hi).length = (segPositions (n := n) lo hi).length := by
    simp [segCities]
  have hseg : (segPositions (n := n) lo hi).length + (outPositions (n := n) lo hi).length = n := h1
  omega

/-- Underlying map of order-preserving decimal crossover (`arXiv:2409.13788v1`, §3.1.5). -/
def orderCrossoverFun {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ) (i : Fin n) : Fin n :=
  if h : inSeg lo hi i = true then
    p1 i
  else
    let idx := (outPositions (n := n) lo hi).idxOf i
    have hmem : i ∈ outPositions (n := n) lo hi := by
      simp [outPositions, List.mem_finRange, h]
    have hlt : idx < (remCities p1 p2 lo hi).length := by
      rw [← outPositions_length_eq_remCities_length]
      exact List.idxOf_lt_length_of_mem hmem
    (remCities p1 p2 lo hi)[idx]'hlt

private theorem orderCrossoverFun_mem_remCities {n : ℕ} (p1 p2 : Equiv.Perm (Fin n))
    (lo hi : ℕ) {i : Fin n} (hi' : inSeg lo hi i ≠ true) :
    orderCrossoverFun p1 p2 lo hi i ∈ remCities p1 p2 lo hi := by
  simp only [orderCrossoverFun, hi']
  exact List.getElem_mem _

private theorem orderCrossoverFun_injective {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    Function.Injective (orderCrossoverFun p1 p2 lo hi) := by
  intro i j hij
  by_cases hi' : inSeg lo hi i = true <;> by_cases hj' : inSeg lo hi j = true
  · simp only [orderCrossoverFun, hi', hj', ↓reduceDIte] at hij
    exact p1.injective hij
  · exfalso
    have h1 : p1 i ∈ segCities p1 lo hi :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hi'⟩, rfl⟩
    have h2 := orderCrossoverFun_mem_remCities p1 p2 lo hi hj'
    have heq : orderCrossoverFun p1 p2 lo hi i = p1 i := by simp [orderCrossoverFun, hi']
    rw [← hij, heq] at h2
    exact (of_decide_eq_true (List.mem_filter.mp h2).2) h1
  · exfalso
    have h1 := orderCrossoverFun_mem_remCities p1 p2 lo hi hi'
    have h2 : p1 j ∈ segCities p1 lo hi :=
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, hj'⟩, rfl⟩
    have heq : orderCrossoverFun p1 p2 lo hi j = p1 j := by simp [orderCrossoverFun, hj']
    rw [hij, heq] at h1
    exact (of_decide_eq_true (List.mem_filter.mp h1).2) h2
  · simp only [orderCrossoverFun, hi', hj'] at hij
    have hidx : (outPositions (n := n) lo hi).idxOf i = (outPositions (n := n) lo hi).idxOf j :=
      (List.Nodup.getElem_inj_iff (remCities_nodup p1 p2 lo hi)).mp hij
    have hmi : i ∈ outPositions (n := n) lo hi := by simp [outPositions, List.mem_finRange, hi']
    have hmj : j ∈ outPositions (n := n) lo hi := by simp [outPositions, List.mem_finRange, hj']
    have hli : (outPositions (n := n) lo hi).idxOf i < (outPositions (n := n) lo hi).length :=
      List.idxOf_lt_length_of_mem hmi
    have hlj : (outPositions (n := n) lo hi).idxOf j < (outPositions (n := n) lo hi).length :=
      List.idxOf_lt_length_of_mem hmj
    calc i = (outPositions (n := n) lo hi)[(outPositions (n := n) lo hi).idxOf i]'hli :=
          (List.getElem_idxOf hli).symm
      _ = (outPositions (n := n) lo hi)[(outPositions (n := n) lo hi).idxOf j]'hlj := by
          simp [hidx]
      _ = j := List.getElem_idxOf hlj

/-- Order-preserving decimal crossover (OX) on two legitimate TSP tours producing a valid
permutation tour `Equiv.Perm (Fin n)` (`arXiv:2409.13788v1`, §3.1.5). -/
noncomputable def orderCrossover {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (orderCrossoverFun p1 p2 lo hi)
    (Finite.injective_iff_bijective.mp (orderCrossoverFun_injective p1 p2 lo hi))

theorem orderCrossover_apply_inSeg {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ)
    {i : Fin n} (hlo : lo ≤ i.val) (hhi : i.val < hi) :
    orderCrossover p1 p2 lo hi i = p1 i := by
  change orderCrossoverFun p1 p2 lo hi i = p1 i
  have h : inSeg lo hi i = true := by simp [inSeg, hlo, hhi]
  simp [orderCrossoverFun, h]

theorem orderCrossover_self {n : ℕ} (p : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    orderCrossover p p lo hi = p := by
  refine Equiv.ext fun i => ?_
  change orderCrossoverFun p p lo hi i = p i
  by_cases hi' : inSeg lo hi i = true
  · simp [orderCrossoverFun, hi']
  · simp only [orderCrossoverFun, hi']
    have hrem : remCities p p lo hi = (outPositions (n := n) lo hi).map p := by
      unfold remCities outPositions
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro j _
      simp only [Function.comp_apply, segCities, segPositions, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      cases hj : inSeg lo hi j <;> simp [hj, p.injective.eq_iff]
    have hmi : i ∈ outPositions (n := n) lo hi := by simp [outPositions, List.mem_finRange, hi']
    have hli : (outPositions (n := n) lo hi).idxOf i < (outPositions (n := n) lo hi).length :=
      List.idxOf_lt_length_of_mem hmi
    have hlt :
        (outPositions (n := n) lo hi).idxOf i < ((outPositions (n := n) lo hi).map p).length := by
      simpa using hli
    calc (remCities p p lo hi)[(outPositions (n := n) lo hi).idxOf i]'(by rw [hrem]; exact hlt)
        = ((outPositions (n := n) lo hi).map p)[(outPositions (n := n) lo hi).idxOf i]'hlt := by
            simp [hrem]
      _ = p ((outPositions (n := n) lo hi)[(outPositions (n := n) lo hi).idxOf i]'hli) := by
            simp
      _ = p i := by rw [List.getElem_idxOf hli]

/-- Sort a population in nondecreasing order of fitness (`arXiv:2409.13788v1`, §3.1.4). -/
noncomputable def sortByFitness {α : Type*} (fitness : α → ℝ) (pop : List α) : List α := by
  classical
  exact pop.mergeSort fun a b => decide (fitness a ≤ fitness b)

theorem sortByFitness_perm {α : Type*} (fitness : α → ℝ) (pop : List α) :
    (sortByFitness fitness pop).Perm pop := by
  unfold sortByFitness
  exact List.mergeSort_perm pop _

theorem sortByFitness_length {α : Type*} (fitness : α → ℝ) (pop : List α) :
    (sortByFitness fitness pop).length = pop.length :=
  (sortByFitness_perm fitness pop).length_eq

theorem sortByFitness_pairwise {α : Type*} (fitness : α → ℝ) (pop : List α) :
    (sortByFitness fitness pop).Pairwise fun a b => fitness a ≤ fitness b := by
  classical
  unfold sortByFitness
  have hpw := List.pairwise_mergeSort (l := pop)
    (le := fun a b => decide (fitness a ≤ fitness b))
    (by
      intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (by
      intro a b
      rcases le_total (fitness a) (fitness b) with h | h <;> simp [h])
  exact hpw.imp fun h => of_decide_eq_true h

/-- Elite selection replacing the `min k pop.length` worst-fitness individuals with the
`min k pop.length` best-fitness individuals (`arXiv:2409.13788v1`, §3.1.4). -/
noncomputable def eliteReplace {α : Type*} (fitness : α → ℝ) (k : ℕ) (pop : List α) : List α :=
  let s := sortByFitness fitness pop
  let m := min k s.length
  s.take m ++ s.take (s.length - m)

theorem eliteReplace_eq {α : Type*} (fitness : α → ℝ) (k : ℕ) (pop : List α) :
    eliteReplace fitness k pop =
      let s := sortByFitness fitness pop
      let m := min k s.length
      s.take m ++ s.take (s.length - m) := by
  rfl

/-- Select a minimum-fitness element from a nonempty list (`arXiv:2409.13788v1`, §3.1.3). -/
noncomputable def bestOfList {α : Type*} (fitness : α → ℝ) :
    (l : List α) → l ≠ [] → α
  | [x], _ => x
  | x :: y :: t, _ => by
    classical
    exact if fitness x ≤ fitness (bestOfList fitness (y :: t) (List.cons_ne_nil y t)) then
      x else bestOfList fitness (y :: t) (List.cons_ne_nil y t)

theorem bestOfList_mem {α : Type*} (fitness : α → ℝ) (l : List α) (hl : l ≠ []) :
    bestOfList fitness l hl ∈ l := by
  match l with
  | [x] => simp [bestOfList]
  | x :: y :: t =>
    unfold bestOfList
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (bestOfList_mem fitness (y :: t) (List.cons_ne_nil y t))

theorem bestOfList_le {α : Type*} (fitness : α → ℝ) (l : List α) (hl : l ≠ [])
    {x : α} (hx : x ∈ l) :
    fitness (bestOfList fitness l hl) ≤ fitness x := by
  match l with
  | [a] =>
    simp only [List.mem_singleton] at hx
    subst hx
    simp [bestOfList]
  | a :: b :: t =>
    unfold bestOfList
    rcases List.mem_cons.mp hx with rfl | hmem
    · split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h
    · have ih := bestOfList_le fitness (b :: t) (List.cons_ne_nil b t) hmem
      split_ifs with h
      · exact le_trans h ih
      · exact ih

/-- Best tour recorded across generations `0, …, t` by an elitist evolutionary algorithm
(`arXiv:2409.13788v1`, §3.1.8). -/
noncomputable def bestTourAt {n : ℕ} (d : Fin n → Fin n → ℝ)
    (pops : ℕ → List (Equiv.Perm (Fin n))) (hne : ∀ t, pops t ≠ []) :
    ℕ → Equiv.Perm (Fin n)
  | 0 => bestOfList (tourCost d) (pops 0) (hne 0)
  | t + 1 => by
    classical
    exact if tourCost d (bestOfList (tourCost d) (pops (t + 1)) (hne (t + 1))) ≤
        tourCost d (bestTourAt d pops hne t) then
      bestOfList (tourCost d) (pops (t + 1)) (hne (t + 1))
    else bestTourAt d pops hne t

theorem bestTourAt_succ_le {n : ℕ} (d : Fin n → Fin n → ℝ)
    (pops : ℕ → List (Equiv.Perm (Fin n))) (hne : ∀ t, pops t ≠ []) (t : ℕ) :
    tourCost d (bestTourAt d pops hne (t + 1)) ≤ tourCost d (bestTourAt d pops hne t) := by
  change tourCost d (if _ : _ then _ else _) ≤ _
  split_ifs with h
  · exact h
  · exact le_rfl

theorem bestTourAt_le_mem {n : ℕ} (d : Fin n → Fin n → ℝ)
    (pops : ℕ → List (Equiv.Perm (Fin n))) (hne : ∀ t, pops t ≠ [])
    (t : ℕ) {π : Equiv.Perm (Fin n)} (hπ : π ∈ pops t) :
    tourCost d (bestTourAt d pops hne t) ≤ tourCost d π := by
  cases t with
  | zero => exact bestOfList_le (tourCost d) (pops 0) (hne 0) hπ
  | succ t =>
    have hcur := bestOfList_le (tourCost d) (pops (t + 1)) (hne (t + 1)) hπ
    change tourCost d (if _ : _ then _ else _) ≤ _
    split_ifs with h
    · exact hcur
    · exact le_trans (le_of_not_ge h) hcur

end Papers.arxiv_2409_13788
