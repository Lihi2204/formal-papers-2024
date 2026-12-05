module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Amaithi Rajan, Vetriselvi V,
   "QMedShield: A Novel Quantum Chaos-based Image Encryption Scheme for Secure Medical Image
   Storage in the Cloud", arXiv:2405.09191, https://arxiv.org/abs/2405.09191, DOI:
   https://doi.org/10.1080/09500340.2024.2436521. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Bell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Operations: Hadamard, CNOT, Bloch Rotation, and Entanglement Circuit

Formalizes Section 3.3 (Quantum Operations: Hadamard Gate in Equation 7 and CNOT Gate in
Equation 8, `main.tex:229-285`) and the Hadamard–CNOT–measurement circuit of Section 4 Steps
5–6 (`main.tex:353-354`) from `arXiv:2405.09191`, reusing canonical upstream quantum circuit,
Pauli-operator, measurement, and Bell-state infrastructure from `CslibFrontier`.

## Main definitions

- `hadamardCircuit`, `cnotCircuit`, `bellCircuit`, `bellCircuitInv`: canonical `Cslib.Quantum`
  circuits implementing Equation 7, Equation 8, and the Step 5 Hadamard-then-CNOT entanglement
  circuit and its unitary inverse.
- `pauliY`, `blochMatrix`, `hadamardBlochMatrix`, `rotX`: Pauli-Bloch representation of
  single-qubit Hermitian traceless operators on `Matrix Bool Bool ℂ` (extending
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`) and $SO(3)$ Bloch-sphere rotation matrices.

## Main results

- `hadamardMatrix_eq7_properties`, `hadamardCircuit_measure_prob_half`,
  `hadamardCircuit_involutive`: Equation 7 matches `Cslib.Quantum.Gate.hadamardMatrix` (which is
  unitary, Hermitian, and involutive), maps basis states to equal superpositions whose
  computational-basis measurement yields `0` and `1` with probability `1/2` each
  (Figure 7(b), `main.tex:265`), and is involutive.
- `hadamard_bloch_conj`, `hadamard_not_rotX_action`: exact Bloch-sphere conjugation
  `H · blochMatrix v · Hᴴ = blochMatrix (hadamardBlochMatrix *ᵥ v)` is the $180^\circ$
  half-turn about `(1, 0, 1)` swapping the `X` and `Z` axes — disproving the prose remark at
  `main.tex:256` that it is a $90^\circ$ rotation around the `x`-axis.
- `cnotMatrix_eq8_properties`, `cnotCircuit_run_ket`, `cnotCircuit_measure_deterministic`:
  Equation 8 matches `Cslib.Quantum.Gate.cnotMatrix` (unitary, Hermitian, and involutive) and
  acts on computational basis states as classical XOR on the target qubit (`main.tex:269`).
- `bellCircuit_run_zero_eq_bell`, `bellCircuit_run_entangled`, `bellCircuit_unitary_inv`,
  `bellCircuit_measure_indep_fst`: the Step 5 `H`-then-`CNOT` circuit prepares the maximally
  entangled Bell state `Cslib.Quantum.bell` from `|00⟩`, produces an entangled state for every
  computational basis input, is unitarily inverted by `CNOT`-then-`H`, and under projective
  Z-basis measurement (Step 6) erases the relative phase encoding the control input bit.
-/

public section

namespace Papers.arxiv_2405_09191

open Cslib.Quantum
open scoped Matrix

/-! ### Section 3.3.1: Hadamard Gate (Equation 7, `main.tex:256-265`) -/

/-- Exact matrix entries and algebraic properties of `Cslib.Quantum.Gate.hadamardMatrix`,
matching Equation (7) (`main.tex:258-263`): entries `(1/√2)[[1, 1], [1, -1]]`, unitarity,
Hermiticity, and involutivity (`H * H = I`). -/
theorem hadamardMatrix_eq7_properties :
    (Gate.hadamardMatrix false false = ((Real.sqrt 2)⁻¹ : ℝ) ∧
      Gate.hadamardMatrix false true = ((Real.sqrt 2)⁻¹ : ℝ) ∧
      Gate.hadamardMatrix true false = ((Real.sqrt 2)⁻¹ : ℝ) ∧
      Gate.hadamardMatrix true true = -((Real.sqrt 2)⁻¹ : ℝ)) ∧
    Gate.hadamardMatrix ∈ Matrix.unitaryGroup Bool ℂ ∧
    Gate.hadamardMatrix.IsHermitian ∧
    Gate.hadamard * Gate.hadamard = 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Gate.hadamardMatrix_mem_unitaryGroup, Gate.star_hadamardMatrix,
    Gate.hadamard_mul_self⟩ <;> simp [Gate.hadamardMatrix]

/-- Single-qubit circuit consisting of one Hadamard gate (Figure 7(a), `main.tex:256`). -/
noncomputable def hadamardCircuit : Circuit 1 :=
  [⟨1, Gate.hadamard, Function.Embedding.refl (Fin 1)⟩]

/-- Exact amplitudes of `hadamardCircuit.run x` on computational basis state `|x⟩`. -/
theorem hadamardCircuit_run_apply (x y : Fin 1 → Bool) :
    (hadamardCircuit.run x).ofLp y =
      (if y 0 && x 0 then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
  simp only [hadamardCircuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil,
    PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hcond : ∀ j : Fin 1, (¬∃ i : Fin 1, Function.Embedding.refl (Fin 1) i = j) →
      y j = x j := fun j hj ↦ absurd ⟨j, rfl⟩ hj
  rw [ite_eq_left hcond]
  exact Gate.hadamard_apply y x

/-- Applying the Hadamard circuit twice recovers the original state
(`main.tex:256`: "`|0⟩` into an equal superposition ... and vice versa"). -/
theorem hadamardCircuit_involutive (ψ : Qubits 1) :
    hadamardCircuit.eval (hadamardCircuit.eval ψ) = ψ := by
  have hplace : (PlacedGate.mk 1 Gate.hadamard (Function.Embedding.refl (Fin 1))).matrix =
      Gate.hadamard := by
    ext a b
    simp only [PlacedGate.matrix_apply]
    have hcond : ∀ j : Fin 1, (¬∃ i : Fin 1, Function.Embedding.refl (Fin 1) i = j) →
        a j = b j := fun j hj ↦ absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left hcond]
    rfl
  ext y
  have hev : (hadamardCircuit.eval (hadamardCircuit.eval ψ)).ofLp =
      (((hadamardCircuit ++ hadamardCircuit).matrix : Matrix.unitaryGroup _ ℂ) :
        Matrix _ _ ℂ) *ᵥ ψ.ofLp := by
    rw [← Circuit.eval_append]
    simp only [Circuit.eval, unitaryEquiv_apply]
  have hmat : (hadamardCircuit ++ hadamardCircuit).matrix = 1 := by
    simp only [hadamardCircuit, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, hplace, Gate.hadamard_mul_self]
  have h := congrFun hev y
  rw [hmat] at h
  simpa using h

/-- Measuring `H|x⟩` in the computational basis yields each outcome (`|0⟩` or `|1⟩`) with exact
equal probability `1 / 2` (Figure 7(b), `main.tex:265`). -/
theorem hadamardCircuit_measure_prob_half (x y : Fin 1 → Bool) :
    measureProb (hadamardCircuit.run x) {y} = 1 / 2 := by
  simp only [measureProb, Finset.sum_singleton, hadamardCircuit_run_apply]
  have hsign : ‖(if y 0 && x 0 then (-1 : ℂ) else 1)‖ = 1 := by
    split_ifs <;> norm_num
  rw [norm_mul, hsign, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- The computational-basis measurement distribution of `H|x⟩` is uniform over `{0, 1}`
(Figure 7(b), `main.tex:265`). -/
theorem hadamardCircuit_measure_apply (x y : Fin 1 → Bool) :
    hadamardCircuit.measure x y = ENNReal.ofReal (1 / 2) := by
  rw [Circuit.measure_apply]
  have h := hadamardCircuit_measure_prob_half x y
  simp only [measureProb, Finset.sum_singleton] at h
  rw [h]

/-! ### Bloch-Sphere Action of Hadamard (Formalization Note, `main.tex:256`) -/

/-- The Pauli `Y` matrix on `Bool × Bool` complementing `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- Traceless Hermitian operator corresponding to a Bloch vector `v = (v_x, v_y, v_z) ∈ ℝ³`:
`v_x σ_x + v_y σ_y + v_z σ_z`. -/
noncomputable def blochMatrix (v : Fin 3 → ℝ) : Matrix Bool Bool ℂ :=
  (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ

/-- The Bloch representation `v ↦ v_x σ_x + v_y σ_y + v_z σ_z` is injective. -/
theorem blochMatrix_injective : Function.Injective blochMatrix := by
  intro u v h
  have h00 := congrFun (congrFun h false) false
  have h10 := congrFun (congrFun h true) false
  simp only [blochMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliX_apply,
    pauliZ_apply, pauliY, Matrix.of_apply, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    mul_zero, zero_add, add_zero, mul_one] at h00 h10
  have hz : u 2 = v 2 := Complex.ofReal_injective h00
  have hx : u 0 = v 0 := by
    have := congrArg Complex.re h10
    simpa using this
  have hy : u 1 = v 1 := by
    have := congrArg Complex.im h10
    simpa using this
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- The true Bloch-sphere $SO(3)$ matrix of the Hadamard gate:
a $180^\circ$ half-turn around the axis `(1/√2, 0, 1/√2)` swapping `x ↔ z` and negating `y`. -/
def hadamardBlochMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 1 => -1
    | 2, 0 => 1
    | _, _ => 0

/-- Standard $SO(3)$ rotation matrix around the `x`-axis by angle `θ`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => Real.cos θ
    | 1, 2 => -Real.sin θ
    | 2, 1 => Real.sin θ
    | 2, 2 => Real.cos θ
    | _, _ => 0

/-- Exact Bloch-sphere action of the Hadamard gate:
`H · blochMatrix(v) · Hᴴ = blochMatrix(hadamardBlochMatrix *ᵥ v)` for all `v ∈ ℝ³`. -/
theorem hadamard_bloch_conj (v : Fin 3 → ℝ) :
    Gate.hadamardMatrix * blochMatrix v * star Gate.hadamardMatrix =
      blochMatrix (hadamardBlochMatrix *ᵥ v) := by
  rw [Gate.star_hadamardMatrix]
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hsqC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, hsq]
    norm_num
  have hmv0 : (hadamardBlochMatrix *ᵥ v) 0 = v 2 := by
    simp [hadamardBlochMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmv1 : (hadamardBlochMatrix *ᵥ v) 1 = -v 1 := by
    simp [hadamardBlochMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmv2 : (hadamardBlochMatrix *ᵥ v) 2 = v 0 := by
    simp [hadamardBlochMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ext b c
  simp only [Matrix.mul_apply, Fintype.sum_bool, blochMatrix, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, pauliX_apply, pauliZ_apply, pauliY, Matrix.of_apply,
    Gate.hadamardMatrix, hmv0, hmv1, hmv2]
  cases b <;> cases c <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_false, Bool.and_true, ↓reduceIte, one_mul, neg_one_mul, mul_one, mul_neg,
      mul_zero, add_zero, zero_add, Complex.ofReal_neg]
  all_goals ring_nf
  all_goals rw [hsqC]
  all_goals ring

/-- The Bloch-sphere action of Hadamard is an involution (rotation angle `π = 180°`). -/
theorem hadamardBlochMatrix_mul_self :
    hadamardBlochMatrix * hadamardBlochMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardBlochMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- The Bloch-sphere action of Hadamard fixes the bisector axis `(1, 0, 1)` in the `x–z` plane. -/
theorem hadamardBlochMatrix_fixes_xz_bisector :
    hadamardBlochMatrix *ᵥ ![1, 0, 1] = ![1, 0, 1] := by
  ext i
  fin_cases i <;> simp [hadamardBlochMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The Bloch-sphere action of Hadamard maps the `x`-axis `(1, 0, 0)` to the `z`-axis `(0, 0, 1)`,
not fixing the `x`-axis. -/
theorem hadamardBlochMatrix_mulVec_xAxis :
    hadamardBlochMatrix *ᵥ ![1, 0, 0] = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [hadamardBlochMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Formalization note on `main.tex:256`: the Hadamard gate does NOT represent a rotation
around the `x`-axis of the Bloch sphere (neither by `90°` nor by any angle `θ`), because any
`x`-axis rotation fixes `(1, 0, 0)` whereas Hadamard maps `(1, 0, 0)` to `(0, 0, 1)`. -/
theorem hadamard_not_rotX_action (θ : ℝ) :
    Gate.hadamardMatrix * blochMatrix ![1, 0, 0] * star Gate.hadamardMatrix ≠
      blochMatrix (rotX θ *ᵥ ![1, 0, 0]) := by
  intro h
  rw [hadamard_bloch_conj] at h
  have hv := blochMatrix_injective h
  have h0 := congrFun hv 0
  simp [hadamardBlochMatrix, rotX, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0

/-! ### Section 3.3.2: CNOT Gate (Equation 8, `main.tex:267-285`) -/

/-- Exact `4 × 4` entries and algebraic properties of `Cslib.Quantum.Gate.cnotMatrix`,
matching Equation (8) (`main.tex:272-277`): permutation entries, unitarity, Hermiticity, and
involutivity (`CNOT * CNOT = I`). -/
theorem cnotMatrix_eq8_properties :
    (∀ a b c d : Bool,
      Gate.cnotMatrix (a, b) (c, d) = if a = c ∧ b = (d ^^ c) then 1 else 0) ∧
    Gate.cnotMatrix ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
    Gate.cnotMatrix.IsHermitian ∧
    Gate.cnotMatrix * Gate.cnotMatrix = 1 :=
  ⟨fun a b c d ↦ Gate.cnotMatrix_apply (a, b) (c, d), Gate.cnotMatrix_mem_unitaryGroup,
    Gate.cnotMatrix_isHermitian, Gate.cnotMatrix_mul_self⟩

/-- Two-qubit circuit consisting of a single CNOT gate with control wire `0` and target wire `1`
(Figure 8, `main.tex:280-285`). -/
noncomputable def cnotCircuit : Circuit 2 :=
  [⟨2, Gate.cnot, Function.Embedding.refl (Fin 2)⟩]

/-- Action of the CNOT circuit on any two-qubit computational basis state `|c, t⟩`:
leaves target `t` unchanged when `c = false` (`|0⟩`), flips `t` when `c = true` (`|1⟩`),
matching classical XOR `|c, t ⊕ c⟩` (`main.tex:269`). -/
theorem cnotCircuit_run_ket (x : Fin 2 → Bool) :
    cnotCircuit.run x = ket (Function.update x 1 (x 1 ^^ x 0)) := by
  ext y
  simp only [cnotCircuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil,
    PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  have hcond : ∀ j : Fin 2, (¬∃ i : Fin 2, Function.Embedding.refl (Fin 2) i = j) →
      y j = x j := fun j hj ↦ absurd ⟨j, rfl⟩ hj
  rw [ite_eq_left hcond]
  exact Gate.cnot_apply y x

/-- Measuring `CNOT |c, t⟩` yields the classical XOR basis state deterministically with
probability `1`. -/
theorem cnotCircuit_measure_deterministic (x : Fin 2 → Bool) :
    cnotCircuit.measure x (Function.update x 1 (x 1 ^^ x 0)) = 1 := by
  rw [Circuit.measure_apply, cnotCircuit_run_ket, ket_apply]
  simp

/-! ### Section 4, Steps 5–6: Hadamard–CNOT Entanglement Circuit and Measurement Collapse -/

/-- Wire embedding placing a 1-qubit gate on qubit `0` of a 2-qubit register. -/
def wire0Emb : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The Step 5 two-qubit entanglement circuit (`main.tex:353`): Hadamard on qubit `0` followed
by `CNOT` with control `0` and target `1`. -/
noncomputable def bellCircuit : Circuit 2 :=
  [⟨1, Gate.hadamard, wire0Emb⟩, ⟨2, Gate.cnot, Function.Embedding.refl (Fin 2)⟩]

/-- Exact unitary inverse of `bellCircuit`: `CNOT` followed by Hadamard on qubit `0`. -/
noncomputable def bellCircuitInv : Circuit 2 :=
  [⟨2, Gate.cnot, Function.Embedding.refl (Fin 2)⟩, ⟨1, Gate.hadamard, wire0Emb⟩]

private theorem placedHadamard0_ket_apply (x y : Fin 2 → Bool) :
    ((PlacedGate.mk 1 Gate.hadamard wire0Emb).eval (ket x)).ofLp y =
      if y 1 = x 1 then (if y 0 && x 0 then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) else 0 := by
  simp only [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hiff : (∀ j : Fin 2, (¬∃ i : Fin 1, wire0Emb i = j) → y j = x j) ↔ y 1 = x 1 := by
    constructor
    · intro h
      refine h 1 ?_
      rintro ⟨i, hi⟩
      change (0 : Fin 2) = 1 at hi
      exact absurd hi (by decide)
    · intro h1 j hj
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · exact h1
  by_cases hy1 : y 1 = x 1
  · rw [ite_eq_left (hiff.mpr hy1), ite_eq_left hy1]
    exact Gate.hadamard_apply (y ∘ wire0Emb) (x ∘ wire0Emb)
  · rw [ite_eq_right (fun h ↦ hy1 (hiff.mp h)), ite_eq_right hy1]

private theorem placedCnot_eval_apply (ψ : Qubits 2) (y : Fin 2 → Bool) :
    ((PlacedGate.mk 2 Gate.cnot (Function.Embedding.refl (Fin 2))).eval ψ).ofLp y =
      ψ.ofLp (Function.update y 1 (y 1 ^^ y 0)) := by
  refine PlacedGate.eval_apply_of_involutive _ (f := fun z ↦ Function.update z 1 (z 1 ^^ z 0))
    ?_ ?_ ψ y
  · intro z
    ext i
    fin_cases i
    · simp
    · cases z 0 <;> cases z 1 <;> simp
  · intro x
    simpa [cnotCircuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil] using
      cnotCircuit_run_ket x

/-- Exact amplitudes of the Step 5 Hadamard–CNOT circuit on any 2-qubit basis state `|x⟩`. -/
theorem bellCircuit_run_apply (x y : Fin 2 → Bool) :
    (bellCircuit.run x).ofLp y =
      if y 1 = (x 1 ^^ y 0) then
        (if y 0 && x 0 then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
      else 0 := by
  simp only [bellCircuit, Circuit.run, Circuit.eval_cons, Circuit.eval_nil]
  rw [placedCnot_eval_apply, placedHadamard0_ket_apply]
  have h0 : Function.update y 1 (y 1 ^^ y 0) 0 = y 0 := by simp
  have h1 : Function.update y 1 (y 1 ^^ y 0) 1 = (y 1 ^^ y 0) := by simp
  rw [h0, h1]
  have hiff : ((y 1 ^^ y 0) = x 1) ↔ (y 1 = (x 1 ^^ y 0)) := by
    cases y 0 <;> cases y 1 <;> cases x 1 <;> decide
  by_cases h : y 1 = (x 1 ^^ y 0)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hc ↦ h (hiff.mp hc)), ite_eq_right h]

/-- On input `|00⟩`, `bellCircuit` produces the canonical Bell state `Cslib.Quantum.bell`
`(1/√2)(|00⟩ + |11⟩)` (`main.tex:353`). -/
theorem bellCircuit_run_zero_eq_bell (y : Fin 2 → Bool) :
    (bellCircuit.run (fun _ ↦ false)).ofLp y = bell.ofLp (y 0, y 1) := by
  rw [bellCircuit_run_apply, bell_apply]
  cases y 0 <;> cases y 1 <;> simp

/-- For every computational basis input `x : Fin 2 → Bool`, the output of `bellCircuit.run x` is
genuinely entangled (it cannot be factored as a product state `α(y₀) · β(y₁)`). -/
theorem bellCircuit_run_entangled (x : Fin 2 → Bool) :
    ¬∃ α β : Bool → ℂ, ∀ y : Fin 2 → Bool, (bellCircuit.run x).ofLp y = α (y 0) * β (y 1) := by
  rintro ⟨α, β, h⟩
  have h00 : α false * β (x 1) = (bellCircuit.run x).ofLp ![false, x 1] := by
    simpa using (h ![false, x 1]).symm
  have h11 : α true * β (!x 1) = (bellCircuit.run x).ofLp ![true, !x 1] := by
    simpa using (h ![true, !x 1]).symm
  have h01 : α false * β (!x 1) = (bellCircuit.run x).ofLp ![false, !x 1] := by
    simpa using (h ![false, !x 1]).symm
  rw [bellCircuit_run_apply] at h00 h11 h01
  have h01_zero : α false * β (!x 1) = 0 := by
    rw [h01]
    cases hx1 : x 1 <;> simp
  have h00_ne : α false * β (x 1) ≠ 0 := by
    rw [h00]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp
  have h11_ne : α true * β (!x 1) ≠ 0 := by
    rw [h11]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp
  rcases mul_eq_zero.mp h01_zero with hα | hβ
  · exact h00_ne (by rw [hα, zero_mul])
  · exact h11_ne (by rw [hβ, mul_zero])

/-- Unitary invertibility of `bellCircuit`: `bellCircuit ++ bellCircuitInv` acts as the identity
on all 2-qubit states `ψ` (reversible prior to measurement collapse). -/
theorem bellCircuit_unitary_inv (ψ : Qubits 2) :
    (bellCircuit ++ bellCircuitInv).eval ψ = ψ := by
  have hcnot_inv : ∀ φ : Qubits 2,
      (PlacedGate.mk 2 Gate.cnot (Function.Embedding.refl (Fin 2))).eval
        ((PlacedGate.mk 2 Gate.cnot (Function.Embedding.refl (Fin 2))).eval φ) = φ := by
    intro φ
    ext z
    rw [placedCnot_eval_apply, placedCnot_eval_apply]
    have hupd : Function.update (Function.update z 1 (z 1 ^^ z 0)) 1
        ((Function.update z 1 (z 1 ^^ z 0)) 1 ^^ (Function.update z 1 (z 1 ^^ z 0)) 0) = z := by
      funext i
      fin_cases i
      · simp
      · simp only [Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        cases z 0 <;> cases z 1 <;> rfl
    rw [hupd]
  have hH_inv : ∀ φ : Qubits 2,
      (PlacedGate.mk 1 Gate.hadamard wire0Emb).eval
        ((PlacedGate.mk 1 Gate.hadamard wire0Emb).eval φ) = φ := by
    intro φ
    have h1 : (PlacedGate.mk 1 Gate.hadamard wire0Emb).matrix *
        (PlacedGate.mk 1 Gate.hadamard wire0Emb).matrix = 1 := by
      simp only [PlacedGate.matrix]
      rw [← map_mul, Gate.hadamard_mul_self, map_one]
    simp only [PlacedGate.eval, ← unitaryEquiv_mul, h1, unitaryEquiv_one]
  simp only [Circuit.eval_append, bellCircuit, bellCircuitInv, Circuit.eval_cons,
    Circuit.eval_nil, hcnot_inv, hH_inv]

/-- Exact computational-basis measurement distribution of `bellCircuit` (Step 6, `main.tex:354`):
each of the two correlated outcomes `y 1 = x 1 ^^ y 0` occurs with probability `1 / 2`,
independent of the control input `x 0`. -/
theorem bellCircuit_measure_apply (x y : Fin 2 → Bool) :
    bellCircuit.measure x y =
      if y 1 = (x 1 ^^ y 0) then ENNReal.ofReal (1 / 2) else 0 := by
  rw [Circuit.measure_apply, bellCircuit_run_apply]
  by_cases h : y 1 = (x 1 ^^ y 0)
  · rw [ite_eq_left h, ite_eq_left h]
    have hsign : ‖(if y 0 && x 0 then (-1 : ℂ) else 1)‖ = 1 := by
      split_ifs <;> norm_num
    rw [norm_mul, hsign, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_pow, Real.sq_sqrt (by norm_num), one_div]
  · rw [ite_eq_right h, ite_eq_right h]
    simp

/-- Formalization note on Steps 5–6 (`main.tex:353-354`) and Equation (12) (`main.tex:364`):
projective Z-basis measurement of `bellCircuit.run ![a, b]` erases the relative phase `(-1)^a`,
producing the exact same output probability distribution for `a = false` and `a = true`.
Consequently, lossless decryption in Equation (12) relies either on unitary reversal
(`bellCircuitInv`) before measurement or on the classical CNOT/XOR diffusion step `SI ⊕ K_S`. -/
theorem bellCircuit_measure_indep_fst (a₁ a₂ b : Bool) :
    bellCircuit.measure ![a₁, b] = bellCircuit.measure ![a₂, b] := by
  ext y
  rw [bellCircuit_measure_apply, bellCircuit_measure_apply]
  simp

end Papers.arxiv_2405_09191
