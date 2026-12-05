module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Gaur, Himanshu Thapliyal,
   "Crosstalk Attack Resilient RNS Quantum Addition", arXiv:2410.23217,
   https://arxiv.org/abs/2410.23217. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import TauCeti.Analysis.Matrix.Entropy
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.Quantum.Clifford
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-qubit gates, ket conventions, and entanglement entropy for `arXiv:2410.23217`

This module provides the shared two-qubit quantum gate primitives, basis-state conventions, and
bipartite von Neumann entanglement entropy machinery used to formalize the crosstalk attack
circuits of Bhaskar Gaur and Himanshu Thapliyal, *Crosstalk Attack Resilient RNS Quantum Addition*
(`arXiv:2410.23217`, Figure 1 and Sections I–II).

All quantum states, gates, placed gates, circuits, and reduced density matrices are built directly
on `Cslib.Quantum` (`CslibFrontier`) and `Matrix.vonNeumannEntropy` (`TauCeti`), strictly under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_23217.bitPair`, `ketPair`, `ketLE`: two-qubit computational basis states
  in wire order `(q₀, q₁)` (big-endian) and Qiskit order `|q₁ q₀⟩` (little-endian).
* `Papers.arxiv_2410_23217.pauliYGate`, `rotYGate`, `rotZGate`: single-qubit register gates
  `Y`, `R_Y(θ)`, and `R_Z(θ)` in `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2410_23217.h0`, `h1`, `x0`, `x1`, `cnot01`, `cnot10`, `cy01`, `cy10`, `cz01`,
  `cz10`, `cry01`, `cry10`, `crz01`, `crz10`: placed two-qubit gates on `Fin 2`.
* `Papers.arxiv_2410_23217.reducedDensity`, `entanglementEntropy`: reduced density matrix on the
  top qubit and its von Neumann entanglement entropy `S(Tr_B |ψ⟩⟨ψ|)`.

## Main results

* `Papers.arxiv_2410_23217.eval_h0_h1_ketPair`: exact evaluation of `(H ⊗ H) |a, b⟩`.
* `Papers.arxiv_2410_23217.entanglementEntropy_eq_zero_of_idempotent`: any pure (idempotent)
  reduced density matrix has zero von Neumann entanglement entropy.
* `Papers.arxiv_2410_23217.entanglementEntropy_eq_log_two_of_half_one`: a maximally mixed
  reduced density matrix `(1 / 2) • 1` has von Neumann entanglement entropy `Real.log 2`.
-/

public section

namespace Papers.arxiv_2410_23217

open Cslib.Quantum Matrix Finset

/-! ### Two-qubit basis strings and ket conventions -/

/-- A two-qubit bit string assigning `a` to the top wire (`0 : Fin 2`) and `b` to the bottom wire
(`1 : Fin 2`). -/
def bitPair (a b : Bool) : Fin 2 → Bool :=
  fun i ↦ if i = 0 then a else b

/-- Value of `bitPair a b` on the top wire `0`. -/
@[simp] theorem bitPair_zero (a b : Bool) : bitPair a b 0 = a := by rfl

/-- Value of `bitPair a b` on the bottom wire `1`. -/
@[simp] theorem bitPair_one (a b : Bool) : bitPair a b 1 = b := by rfl

/-- Every `Fin 2 → Bool` bit string equals `bitPair (x 0) (x 1)`. -/
@[simp] theorem bitPair_eta (x : Fin 2 → Bool) : bitPair (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

/-- Equality of two `bitPair` bit strings reduces to componentwise equality. -/
theorem bitPair_eq_iff (a b c d : Bool) : bitPair a b = bitPair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Extensionality for two-qubit states in terms of `bitPair` amplitudes. -/
theorem qubits2_ext {ψ φ : Qubits 2}
    (h : ∀ a b : Bool, ψ.ofLp (bitPair a b) = φ.ofLp (bitPair a b)) : ψ = φ := by
  ext x
  rw [← bitPair_eta x]
  exact h (x 0) (x 1)

/-- Two-qubit computational basis ket `|a⟩ ⊗ |b⟩` with `a` on wire `0` (top) and `b` on wire `1`
(bottom). -/
noncomputable def ketPair (a b : Bool) : Qubits 2 :=
  ket (bitPair a b)

/-- Two-qubit computational basis ket `|b₁ b₀⟩` in Qiskit little-endian ordering, where `b₀` is the
top wire (`0 : Fin 2`) and `b₁` is the bottom wire (`1 : Fin 2`). -/
noncomputable def ketLE (b₁ b₀ : Bool) : Qubits 2 :=
  ket (bitPair b₀ b₁)

/-- Amplitude of `ketPair a b` at `bitPair c d`. -/
theorem ketPair_ofLp (a b c d : Bool) :
    (ketPair a b).ofLp (bitPair c d) = if c = a ∧ d = b then 1 else 0 := by
  simp only [ketPair, ket_apply, bitPair_eq_iff]

/-- Amplitude of `ketLE b₁ b₀` at `bitPair c d`. -/
theorem ketLE_ofLp (b₁ b₀ c d : Bool) :
    (ketLE b₁ b₀).ofLp (bitPair c d) = if c = b₀ ∧ d = b₁ then 1 else 0 := by
  simp only [ketLE, ket_apply, bitPair_eq_iff]

/-- `ketPair` is a unit vector. -/
theorem norm_ketPair (a b : Bool) : ‖ketPair a b‖ = 1 :=
  norm_ket (bitPair a b)

/-- `ketLE` is a unit vector. -/
theorem norm_ketLE (b₁ b₀ : Bool) : ‖ketLE b₁ b₀‖ = 1 :=
  norm_ket (bitPair b₀ b₁)

/-- `ket (bitPair a b)` equals `ketPair a b`. -/
theorem ket_bitPair (a b : Bool) : ket (bitPair a b) = ketPair a b := by rfl

/-- Running a two-qubit circuit on `bitPair a b` evaluates it on `ketPair a b`. -/
theorem circuit_run_bitPair (C : Circuit 2) (a b : Bool) :
    C.run (bitPair a b) = C.eval (ketPair a b) := by rfl

/-- A two-qubit unitary matrix acting as the identity on all `Qubits 2` states equals `1`. -/
theorem unitary_eq_one_of_eval_eq_id {U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ}
    (h : ∀ ψ : Qubits 2, unitaryEquiv U ψ = ψ) : U = 1 := by
  apply Subtype.ext
  ext y x
  have hy := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp y) (h (ket x))
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] at hy
  have ht (z : Fin 2 → Bool) :
      (U : Matrix _ _ ℂ) y z * (ket x).ofLp z =
        if z = x then (U : Matrix _ _ ℂ) y x else 0 := by
    rw [ket_apply]
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ ↦ ht z] at hy
  simpa [Matrix.one_apply] using hy

/-! ### Wire embeddings on `Fin 2` -/

/-- Embedding selecting wire `0` (top qubit) of a two-qubit register. -/
def wire0 : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Embedding selecting wire `1` (bottom qubit) of a two-qubit register. -/
def wire1 : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Identity embedding `(0 ↦ 0, 1 ↦ 1)` for a two-qubit gate with control on wire `0` and target
on wire `1`. -/
def wire01 : Fin 2 ↪ Fin 2 :=
  Function.Embedding.refl (Fin 2)

/-- Swap embedding `(0 ↦ 1, 1 ↦ 0)` for a two-qubit gate with control on wire `1` and target on
wire `0`. -/
def wire10 : Fin 2 ↪ Fin 2 :=
  (Equiv.swap (0 : Fin 2) 1).toEmbedding

@[simp] theorem wire0_apply (i : Fin 1) : wire0 i = 0 := by rfl

@[simp] theorem wire1_apply (i : Fin 1) : wire1 i = 1 := by rfl

@[simp] theorem wire01_apply (i : Fin 2) : wire01 i = i := by rfl

@[simp] theorem wire10_zero : wire10 0 = 1 := by rfl

@[simp] theorem wire10_one : wire10 1 = 0 := by rfl

/-! ### Single-qubit register gates `Y`, `R_Y(θ)`, and `R_Z(θ)` -/

/-- Single-qubit Pauli-`Y` register gate (`[[0, -i], [i, 0]]`), reindexing `Cslib.Quantum.pauliY`
along `Fin 1 → Bool ≃ Bool`. -/
noncomputable def pauliYGate : Gate 1 :=
  ⟨Cslib.Quantum.pauliY.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr pauliY_mem_unitaryGroup⟩

/-- Matrix entries of `pauliYGate`. -/
theorem pauliYGate_apply (y x : Fin 1 → Bool) :
    (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then 0 else if y 0 then Complex.I else -Complex.I := by
  change Cslib.Quantum.pauliY (y 0) (x 0) = _
  rw [Cslib.Quantum.pauliY_apply]

/-- Single-qubit `Y`-rotation matrix `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rotYMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then (Real.cos (θ / 2) : ℂ)
    else if b then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)

private theorem rotYMatrix_mem_unitaryGroup (θ : ℝ) : rotYMatrix θ ∈ unitaryGroup Bool ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    norm_cast
    have h := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith [sq (Real.cos (θ / 2)), sq (Real.sin (θ / 2))]
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases b <;> cases c
  · simp only [rotYMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.false_eq_true,
      star_neg, Complex.star_def, Complex.conj_ofReal]
    linear_combination hcs
  · simp only [rotYMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, Complex.star_def, Complex.conj_ofReal]
    ring
  · simp only [rotYMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, star_neg, Complex.star_def, Complex.conj_ofReal]
    ring
  · simp only [rotYMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.true_eq_false,
      Complex.star_def, Complex.conj_ofReal]
    linear_combination hcs

/-- Single-qubit `Y`-rotation register gate `R_Y(θ)` in `Cslib.Quantum.Gate 1`. -/
noncomputable def rotYGate (θ : ℝ) : Gate 1 :=
  ⟨(rotYMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotYMatrix_mem_unitaryGroup θ)⟩

/-- Matrix entries of `rotYGate θ`. -/
theorem rotYGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rfl

/-- At `θ = π`, `R_Y(π) = [[0, -1], [1, 0]] = -i Y`. -/
theorem rotYGate_pi_apply (y x : Fin 1 → Bool) :
    (rotYGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then 0 else if y 0 then 1 else -1 := by
  rw [rotYGate_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Single-qubit `Z`-rotation matrix `R_Z(θ) = diag(e^{-i θ / 2}, e^{i θ / 2})`. -/
noncomputable def rotZMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then
      if b then Complex.exp (Complex.I * (θ / 2 : ℝ))
      else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))
    else 0

private theorem rotZMatrix_mem_unitaryGroup (θ : ℝ) : rotZMatrix θ ∈ unitaryGroup Bool ℂ := by
  have hpos : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : Complex.I * ((θ / 2 : ℝ) : ℂ) +
        (starRingEnd ℂ) (Complex.I * ((θ / 2 : ℝ) : ℂ)) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  have hneg : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) +
        (starRingEnd ℂ) (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = 0 := by
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases b <;> cases c
  · simp only [rotZMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.false_eq_true,
      star_zero, mul_zero, zero_add, Complex.star_def, hneg]
  · simp only [rotZMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, star_zero, mul_zero, zero_mul, add_zero]
  · simp only [rotZMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, star_zero, mul_zero, zero_mul, add_zero]
  · simp only [rotZMatrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, Bool.true_eq_false,
      star_zero, mul_zero, add_zero, Complex.star_def, hpos]

/-- Single-qubit `Z`-rotation register gate `R_Z(θ)` in `Cslib.Quantum.Gate 1`. -/
noncomputable def rotZGate (θ : ℝ) : Gate 1 :=
  ⟨(rotZMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotZMatrix_mem_unitaryGroup θ)⟩

/-- Matrix entries of `rotZGate θ`. -/
theorem rotZGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if y 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
        else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))
      else 0 := by
  rfl

/-- At `θ = π`, `R_Z(π) = diag(-i, i) = -i Z`. -/
theorem rotZGate_pi_apply (y x : Fin 1 → Bool) :
    (rotZGate Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if y 0 then Complex.I else -Complex.I) else 0 := by
  rw [rotZGate_apply]
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have h2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [show -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  rw [h1, h2]

/-! ### Placed two-qubit gates on `Fin 2` -/

/-- Hadamard gate `H` placed on wire `0` (top qubit). -/
noncomputable def h0 : PlacedGate 2 := ⟨1, Gate.hadamard, wire0⟩

/-- Hadamard gate `H` placed on wire `1` (bottom qubit). -/
noncomputable def h1 : PlacedGate 2 := ⟨1, Gate.hadamard, wire1⟩

/-- Pauli-`X` (`NOT`) gate placed on wire `0` (top qubit). -/
noncomputable def x0 : PlacedGate 2 := ⟨1, Gate.not, wire0⟩

/-- Pauli-`X` (`NOT`) gate placed on wire `1` (bottom qubit). -/
noncomputable def x1 : PlacedGate 2 := ⟨1, Gate.not, wire1⟩

/-- `CNOT` gate with control on wire `0` (top) and target on wire `1` (bottom). -/
noncomputable def cnot01 : PlacedGate 2 := ⟨2, Gate.cnot, wire01⟩

/-- `CNOT` gate with control on wire `1` (bottom) and target on wire `0` (top). -/
noncomputable def cnot10 : PlacedGate 2 := ⟨2, Gate.cnot, wire10⟩

/-- Controlled-`Y` (`CY`) gate with control on wire `0` and target on wire `1`. -/
noncomputable def cy01 : PlacedGate 2 := ⟨2, Gate.controlled pauliYGate, wire01⟩

/-- Controlled-`Y` (`CY`) gate with control on wire `1` and target on wire `0`. -/
noncomputable def cy10 : PlacedGate 2 := ⟨2, Gate.controlled pauliYGate, wire10⟩

/-- Controlled-`Z` (`CZ`) gate with control on wire `0` and target on wire `1`. -/
noncomputable def cz01 : PlacedGate 2 := ⟨2, Gate.controlled Gate.pauliZ, wire01⟩

/-- Controlled-`Z` (`CZ`) gate with control on wire `1` and target on wire `0`. -/
noncomputable def cz10 : PlacedGate 2 := ⟨2, Gate.controlled Gate.pauliZ, wire10⟩

/-- Controlled-`R_Y(θ)` gate with control on wire `0` and target on wire `1`. -/
noncomputable def cry01 (θ : ℝ) : PlacedGate 2 := ⟨2, Gate.controlled (rotYGate θ), wire01⟩

/-- Controlled-`R_Y(θ)` gate with control on wire `1` and target on wire `0`. -/
noncomputable def cry10 (θ : ℝ) : PlacedGate 2 := ⟨2, Gate.controlled (rotYGate θ), wire10⟩

/-- Controlled-`R_Z(θ)` gate with control on wire `0` and target on wire `1`. -/
noncomputable def crz01 (θ : ℝ) : PlacedGate 2 := ⟨2, Gate.controlled (rotZGate θ), wire01⟩

/-- Controlled-`R_Z(θ)` gate with control on wire `1` and target on wire `0`. -/
noncomputable def crz10 (θ : ℝ) : PlacedGate 2 := ⟨2, Gate.controlled (rotZGate θ), wire10⟩

/-! ### Exact amplitude action of every placed two-qubit gate -/

private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℂ) :
    (∑ x : Fin 2 → Bool, f x) =
      f (bitPair false false) + f (bitPair false true) +
        f (bitPair true false) + f (bitPair true true) := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ bitPair p.1 p.2
      left_inv := fun x ↦ bitPair_eta x
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f (bitPair p.1 p.2)) (fun x ↦ by simp [e]),
    Fintype.sum_prod_type]
  simp
  ring

private theorem eval_placed_ofLp (g : PlacedGate 2) (ψ : Qubits 2) (a b : Bool) :
    (g.eval ψ).ofLp (bitPair a b) =
      (g.matrix : Matrix _ _ ℂ) (bitPair a b) (bitPair false false) *
        ψ.ofLp (bitPair false false) +
      (g.matrix : Matrix _ _ ℂ) (bitPair a b) (bitPair false true) *
        ψ.ofLp (bitPair false true) +
      (g.matrix : Matrix _ _ ℂ) (bitPair a b) (bitPair true false) *
        ψ.ofLp (bitPair true false) +
      (g.matrix : Matrix _ _ ℂ) (bitPair a b) (bitPair true true) *
        ψ.ofLp (bitPair true true) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, sum_fin2_bool]

/-- Action of `x0` on amplitudes. -/
theorem eval_x0_ofLp (ψ : Qubits 2) (a b : Bool) :
    (x0.eval ψ).ofLp (bitPair a b) = ψ.ofLp (bitPair (!a) b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, x0, Gate.not_apply, funext_iff, Fin.forall_fin_one,
    Function.comp_apply, wire0_apply, bitPair_zero]
  cases a <;> cases b <;> simp

/-- Action of `x1` on amplitudes. -/
theorem eval_x1_ofLp (ψ : Qubits 2) (a b : Bool) :
    (x1.eval ψ).ofLp (bitPair a b) = ψ.ofLp (bitPair a (!b)) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, x1, Gate.not_apply, funext_iff, Fin.forall_fin_one,
    Function.comp_apply, wire1_apply, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `h0` on amplitudes. -/
theorem eval_h0_ofLp (ψ : Qubits 2) (a b : Bool) :
    (h0.eval ψ).ofLp (bitPair a b) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (bitPair false b) + (if a then -1 else 1) * ψ.ofLp (bitPair true b)) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, h0, Gate.hadamard_apply, Function.comp_apply, wire0_apply,
    bitPair_zero]
  cases a <;> cases b <;> simp <;> ring

/-- Action of `h1` on amplitudes. -/
theorem eval_h1_ofLp (ψ : Qubits 2) (a b : Bool) :
    (h1.eval ψ).ofLp (bitPair a b) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (bitPair a false) + (if b then -1 else 1) * ψ.ofLp (bitPair a true)) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, h1, Gate.hadamard_apply, Function.comp_apply, wire1_apply,
    bitPair_one]
  cases a <;> cases b <;> simp <;> ring

/-- Exact amplitudes of `(H ⊗ H) |a, b⟩` after applying `[h0, h1]` to `ketPair a b`. -/
theorem eval_h0_h1_ketPair (a b c d : Bool) :
    (Circuit.eval [h0, h1] (ketPair a b)).ofLp (bitPair c d) =
      ((if c && a then (-1 : ℂ) else 1) * (if d && b then (-1 : ℂ) else 1)) / 2 := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil, eval_h1_ofLp, eval_h0_ofLp,
    eval_h0_ofLp]
  simp only [ketPair_ofLp]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      Bool.false_and, Bool.true_and, mul_zero, mul_one, one_mul, mul_neg, neg_mul, add_zero,
      zero_add, neg_neg, hsq, neg_div]

/-- Action of `cnot01` on amplitudes. -/
theorem eval_cnot01_ofLp (ψ : Qubits 2) (a b : Bool) :
    (cnot01.eval ψ).ofLp (bitPair a b) = ψ.ofLp (bitPair a (b ^^ a)) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cnot01, Gate.cnot_apply, funext_iff, Fin.forall_fin_two,
    Function.update_apply, Function.comp_apply, wire01_apply, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `cnot10` on amplitudes. -/
theorem eval_cnot10_ofLp (ψ : Qubits 2) (a b : Bool) :
    (cnot10.eval ψ).ofLp (bitPair a b) = ψ.ofLp (bitPair (a ^^ b) b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cnot10, Gate.cnot_apply, funext_iff, Fin.forall_fin_two,
    Function.update_apply, Function.comp_apply, wire10_zero, wire10_one, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `cy01` (control wire `0`, target wire `1`) on amplitudes. -/
theorem eval_cy01_ofLp (ψ : Qubits 2) (a b : Bool) :
    (cy01.eval ψ).ofLp (bitPair a b) =
      if a then (if b then Complex.I else -Complex.I) * ψ.ofLp (bitPair true (!b))
      else ψ.ofLp (bitPair false b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cy01, Gate.controlled_apply, pauliYGate_apply,
    Function.comp_apply, wire01_apply, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `cy10` (control wire `1`, target wire `0`) on amplitudes. -/
theorem eval_cy10_ofLp (ψ : Qubits 2) (a b : Bool) :
    (cy10.eval ψ).ofLp (bitPair a b) =
      if b then (if a then Complex.I else -Complex.I) * ψ.ofLp (bitPair (!a) true)
      else ψ.ofLp (bitPair a false) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cy10, Gate.controlled_apply, pauliYGate_apply,
    Function.comp_apply, wire10_zero, wire10_one, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `cz01` on amplitudes. -/
theorem eval_cz01_ofLp (ψ : Qubits 2) (a b : Bool) :
    (cz01.eval ψ).ofLp (bitPair a b) =
      (if a && b then -1 else 1) * ψ.ofLp (bitPair a b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cz01, Gate.controlled_apply, Gate.pauliZ_apply,
    Function.comp_apply, wire01_apply, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `cz10` on amplitudes (`CZ` is symmetric between control and target). -/
theorem eval_cz10_ofLp (ψ : Qubits 2) (a b : Bool) :
    (cz10.eval ψ).ofLp (bitPair a b) =
      (if a && b then -1 else 1) * ψ.ofLp (bitPair a b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cz10, Gate.controlled_apply, Gate.pauliZ_apply,
    Function.comp_apply, wire10_zero, wire10_one, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `cry01 π` (control wire `0`, target wire `1`) on amplitudes. -/
theorem eval_cry01_pi_ofLp (ψ : Qubits 2) (a b : Bool) :
    ((cry01 Real.pi).eval ψ).ofLp (bitPair a b) =
      if a then (if b then 1 else -1) * ψ.ofLp (bitPair true (!b))
      else ψ.ofLp (bitPair false b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cry01, Gate.controlled_apply, rotYGate_pi_apply,
    Function.comp_apply, wire01_apply, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `cry10 π` (control wire `1`, target wire `0`) on amplitudes. -/
theorem eval_cry10_pi_ofLp (ψ : Qubits 2) (a b : Bool) :
    ((cry10 Real.pi).eval ψ).ofLp (bitPair a b) =
      if b then (if a then 1 else -1) * ψ.ofLp (bitPair (!a) true)
      else ψ.ofLp (bitPair a false) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, cry10, Gate.controlled_apply, rotYGate_pi_apply,
    Function.comp_apply, wire10_zero, wire10_one, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `crz01 π` (control wire `0`, target wire `1`) on amplitudes. -/
theorem eval_crz01_pi_ofLp (ψ : Qubits 2) (a b : Bool) :
    ((crz01 Real.pi).eval ψ).ofLp (bitPair a b) =
      (if a then if b then Complex.I else -Complex.I else 1) * ψ.ofLp (bitPair a b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, crz01, Gate.controlled_apply, rotZGate_pi_apply,
    Function.comp_apply, wire01_apply, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-- Action of `crz10 π` (control wire `1`, target wire `0`) on amplitudes. -/
theorem eval_crz10_pi_ofLp (ψ : Qubits 2) (a b : Bool) :
    ((crz10 Real.pi).eval ψ).ofLp (bitPair a b) =
      (if b then if a then Complex.I else -Complex.I else 1) * ψ.ofLp (bitPair a b) := by
  rw [eval_placed_ofLp]
  simp only [PlacedGate.matrix_apply, crz10, Gate.controlled_apply, rotZGate_pi_apply,
    Function.comp_apply, wire10_zero, wire10_one, bitPair_zero, bitPair_one]
  cases a <;> cases b <;> simp

/-! ### Reduced density matrix and von Neumann entanglement entropy -/

/-- Reindexing a two-qubit state `Qubits 2` onto `Bool × Bool` (top wire × bottom wire). -/
noncomputable def toPairState (ψ : Qubits 2) : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p ↦ ψ.ofLp (bitPair p.1 p.2)

/-- Reduced density matrix `ρ_A = Tr_B |ψ⟩⟨ψ|` of a two-qubit pure state `ψ` on wire `0`. -/
noncomputable def reducedDensity (ψ : Qubits 2) : Matrix Bool Bool ℂ :=
  Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState (toPairState ψ))

/-- Bipartite von Neumann entanglement entropy `S(ρ_A) = -Tr(ρ_A log ρ_A)` (in nats) of a two-qubit
pure state `ψ`. -/
noncomputable def entanglementEntropy (ψ : Qubits 2) : ℝ :=
  (reducedDensity ψ).vonNeumannEntropy

/-- Entry formula for the reduced density matrix `reducedDensity ψ`. -/
theorem reducedDensity_apply (ψ : Qubits 2) (a a' : Bool) :
    reducedDensity ψ a a' =
      ψ.ofLp (bitPair a false) * star (ψ.ofLp (bitPair a' false)) +
        ψ.ofLp (bitPair a true) * star (ψ.ofLp (bitPair a' true)) := by
  rw [reducedDensity, Cslib.Quantum.partialTraceRight_apply, Fintype.sum_bool]
  simp only [Cslib.Quantum.pureState_apply, toPairState]
  ring

/-- The reduced density matrix `reducedDensity ψ` is Hermitian for every `ψ : Qubits 2`. -/
theorem reducedDensity_isHermitian (ψ : Qubits 2) : (reducedDensity ψ).IsHermitian := by
  ext a a'
  rw [Matrix.conjTranspose_apply, reducedDensity_apply, reducedDensity_apply]
  simp [mul_comm]

/-- Any idempotent Hermitian matrix `ρ * ρ = ρ` has eigenvalues in `{0, 1}` and therefore zero
von Neumann entropy. -/
theorem vonNeumannEntropy_eq_zero_of_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hH : ρ.IsHermitian) (hidem : ρ * ρ = ρ) :
    ρ.vonNeumannEntropy = 0 := by
  rw [hH.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hv := hH.mulVec_eigenvectorBasis i
  have h2 : ρ *ᵥ (ρ *ᵥ ⇑(hH.eigenvectorBasis i)) =
      (hH.eigenvalues i * hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) := by
    rw [hv, Matrix.mulVec_smul, hv, smul_smul]
  rw [Matrix.mulVec_mulVec, hidem, hv] at h2
  have hne : (⇑(hH.eigenvectorBasis i) : n → ℂ) ≠ 0 := by
    intro h0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have hv0 : hH.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h0 j
    rw [hv0, norm_zero] at hnorm
    norm_num at hnorm
  have hlam : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
    by_contra hne'
    apply hne
    have hsub : (hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) •
        (⇑(hH.eigenvectorBasis i) : n → ℂ) = 0 := by
      rw [sub_smul, ← h2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne')
  have h01 : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linear_combination hlam
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · rw [h0, Real.negMulLog_zero]
  · rw [h1, Real.negMulLog_one]

/-- If the reduced density matrix `reducedDensity ψ` is idempotent (`ρ_A^2 = ρ_A`), then `ψ` is
unentangled (`entanglementEntropy ψ = 0`). -/
theorem entanglementEntropy_eq_zero_of_idempotent {ψ : Qubits 2}
    (hidem : reducedDensity ψ * reducedDensity ψ = reducedDensity ψ) :
    entanglementEntropy ψ = 0 :=
  vonNeumannEntropy_eq_zero_of_idempotent (reducedDensity_isHermitian ψ) hidem

/-- A maximally mixed single-qubit reduced density matrix `(1 / 2) • I₂` has von Neumann
entanglement entropy `Real.log 2`. -/
theorem entanglementEntropy_eq_log_two_of_half_one {ψ : Qubits 2}
    (hρ : reducedDensity ψ = ((1 / 2 : ℝ) • (1 : Matrix Bool Bool ℂ))) :
    entanglementEntropy ψ = Real.log 2 := by
  rw [entanglementEntropy, hρ]
  have h1H : (1 : Matrix Bool Bool ℂ).IsHermitian := Matrix.isHermitian_one
  rw [h1H.vonNeumannEntropy_smul (1 / 2 : ℝ), Matrix.vonNeumannEntropy_one, mul_zero, zero_add]
  have htr : RCLike.re (1 : Matrix Bool Bool ℂ).trace = 2 := by
    simp [Matrix.trace]
  rw [htr, Real.negMulLog, one_div, Real.log_inv]
  ring

/-- Every computational basis state `ketPair a b` is unentangled. -/
theorem entanglementEntropy_ketPair (a b : Bool) : entanglementEntropy (ketPair a b) = 0 := by
  apply entanglementEntropy_eq_zero_of_idempotent
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [reducedDensity_apply, ketPair_ofLp]
  cases a <;> cases b <;> cases u <;> cases v <;> simp

end Papers.arxiv_2410_23217

end
