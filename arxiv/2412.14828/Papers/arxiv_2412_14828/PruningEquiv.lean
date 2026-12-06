module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.TwoQubitSQiSW
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Structures and Pruning Symmetries (`main.tex:921-1105`)

Formalizes the trace-fidelity error `circuitError`, 3-qubit `SQiSW` circuit structures
`CircuitStructure N`, qubit rearrangement (`S₃`) and circuit reversion (`ℤ/2`), the `12`-element
group action `PruningGroup`, equivalence closures `pruningClosure`, and exact numerical and error
equivalence for `{Gate.toffoli}` and `SU(8)`.

## Main definitions

- `circuitError`: trace-fidelity error `E(U, V) = 1 - ‖tr(U† V)‖ / 2^n` (`main.tex:926`).
- `QubitPair3`, `CircuitStructure`: 3-qubit two-qubit gate positions and length-`N` structures.
- `layerGate`, `structureGate`, `RealizableByStructure`, `ApproxRealizableByStructure`: parametric
  `SQiSW` ansatz on a fixed circuit structure.
- `NumericallyEquiv`, `ErrorEquiv`: numerical equivalence over a target gate set.
- `PruningGroup`, `PruningStep`, `PruningEquiv`, `pruningClosure`, `prunedSpaceCard`.

## Main results

- `circuitError_nonneg`, `circuitError_le_one`, `circuitError_self`, `circuitError_symm`.
- `pruningEquiv_iff_orbit`: `PruningEquiv` equals the orbit relation of `PruningGroup`.
- `errorEquiv_toffoli_of_pruningEquiv`, `numericallyEquiv_toffoli_of_pruningEquiv`.
- `errorEquiv_su8_of_pruningEquiv`, `numericallyEquiv_su8_of_pruningEquiv`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

/-! ### Error metric `E(U, V) = 1 - |tr(U† V)| / 2^n` (`main.tex:925-927`) -/

/-- The circuit synthesis error `E(U, V) = 1 - |tr(U† V)| / 2^n` (`main.tex:926`). -/
noncomputable def circuitError {n : ℕ} (U V : Gate n) : ℝ :=
  1 - ‖((star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
    (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace)‖ / (2 : ℝ) ^ n

theorem circuitError_eq {n : ℕ} (U V : Gate n) :
    circuitError U V =
      1 - ‖((star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace)‖ / (2 : ℝ) ^ n := by rfl

/-- `E(U, U) = 0`. -/
theorem circuitError_self {n : ℕ} (U : Gate n) : circuitError U U = 0 := by
  rw [circuitError_eq, mem_unitaryGroup_iff'.mp U.2, Matrix.trace_one]
  simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]

/-- `E(U, V) ≤ 1`. -/
theorem circuitError_le_one {n : ℕ} (U V : Gate n) : circuitError U V ≤ 1 := by
  rw [circuitError_eq]
  have h : 0 ≤ ‖((star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace)‖ / (2 : ℝ) ^ n := by
    positivity
  linarith

/-- `0 ≤ E(U, V)`. -/
theorem circuitError_nonneg {n : ℕ} (U V : Gate n) : 0 ≤ circuitError U V := by
  rw [circuitError_eq]
  let W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  have hW_u : W ∈ unitaryGroup (Fin n → Bool) ℂ := mul_mem (Unitary.star_mem U.2) V.2
  have hdiag_le (x : Fin n → Bool) : ‖W x x‖ ≤ 1 := by
    have hrow := congrFun (congrFun (mem_unitaryGroup_iff.mp hW_u) x) x
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply, RCLike.star_def] at hrow
    have hre := congrArg Complex.re hrow
    simp only [Complex.re_sum, Complex.one_re] at hre
    have hterm (y : Fin n → Bool) : (W x y * (starRingEnd ℂ) (W x y)).re = ‖W x y‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [hterm] at hre
    have hle : ‖W x x‖ ^ 2 ≤ ∑ y : Fin n → Bool, ‖W x y‖ ^ 2 :=
      Finset.single_le_sum (fun y _ => sq_nonneg ‖W x y‖) (Finset.mem_univ x)
    rw [hre] at hle
    nlinarith [norm_nonneg (W x x)]
  have htr_le : ‖W.trace‖ ≤ (2 : ℝ) ^ n := by
    calc
      ‖W.trace‖ = ‖∑ x : Fin n → Bool, W x x‖ := rfl
      _ ≤ ∑ x : Fin n → Bool, ‖W x x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ => hdiag_le x
      _ = (2 : ℝ) ^ n := by
        simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : ‖W.trace‖ / (2 : ℝ) ^ n ≤ 1 := (div_le_one hpos).mpr htr_le
  linarith

/-- `E(U, V) = E(V, U)`. -/
theorem circuitError_symm {n : ℕ} (U V : Gate n) : circuitError U V = circuitError V U := by
  rw [circuitError_eq, circuitError_eq]
  have hconj : (star (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace =
      (starRingEnd ℂ) ((star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace) := by
    have hstar : (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ =
        star (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      change star (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) = _
      rw [star_mul, star_star]
    rw [← hstar, Matrix.trace_conjTranspose, RCLike.star_def]
  rw [hconj, RCLike.norm_conj]

/-- Left unitary invariance: `E(W * U, W * V) = E(U, V)`. -/
theorem circuitError_mul_left {n : ℕ} (W U V : Gate n) :
    circuitError (W * U) (W * V) = circuitError U V := by
  rw [circuitError_eq, circuitError_eq]
  have h : star ((W * U : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((W * V : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simp only [Submonoid.coe_mul, star_mul]
    calc
      star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          star (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
          = star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (star (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
                (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
              (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by simp only [Matrix.mul_assoc]
      _ = star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
            rw [mem_unitaryGroup_iff'.mp W.2, mul_one]
  rw [h]

/-- Right unitary invariance: `E(U * W, V * W) = E(U, V)`. -/
theorem circuitError_mul_right {n : ℕ} (U V W : Gate n) :
    circuitError (U * W) (V * W) = circuitError U V := by
  rw [circuitError_eq, circuitError_eq]
  have h : (star ((U * W : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((V * W : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace =
      (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace := by
    simp only [Submonoid.coe_mul, star_mul]
    calc
      (star (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))).trace
          = ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (star (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
                star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
              (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace := by
                rw [← Matrix.mul_assoc (star (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
                  star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)),
                  Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              star (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
            star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace := by simp only [Matrix.mul_assoc]
      _ = (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace := by
            rw [mem_unitaryGroup_iff.mp W.2, one_mul]
  rw [h]

/-- Adjoint invariance: `E(U†, V†) = E(U, V)`. -/
theorem circuitError_star {n : ℕ} (U V : Gate n) :
    circuitError (star U) (star V) = circuitError U V := by
  rw [circuitError_eq, circuitError_eq]
  have h : (star ((star U : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      ((star V : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace =
      (starRingEnd ℂ) ((star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace) := by
    have h1 : star ((star U : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        ((star V : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          star (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      change star (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
        star (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
      rw [star_star]
    rw [h1, Matrix.trace_mul_comm]
    have h2 : (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ =
        star (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      change star (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) = _
      rw [star_mul, star_star]
    rw [← h2, Matrix.trace_conjTranspose, RCLike.star_def]
  rw [h, RCLike.norm_conj]

/-! ### 3-qubit pairs, circuit structures, and parametric `SQiSW` ansatz (`main.tex:931-935`) -/

/-- The `3` unordered qubit pairs `(0, 1)`, `(0, 2)`, `(1, 2)` on a 3-qubit system
(`main.tex:1034`). -/
inductive QubitPair3 : Type
  | p01
  | p02
  | p12
deriving DecidableEq

instance : Fintype QubitPair3 where
  elems := {QubitPair3.p01, QubitPair3.p02, QubitPair3.p12}
  complete x := by cases x <;> simp

theorem card_qubitPair3 : Fintype.card QubitPair3 = 3 := by decide

/-- Canonical wire embedding `Fin 2 ↪ Fin 3` for each 3-qubit pair. -/
def QubitPair3.wires : QubitPair3 → (Fin 2 ↪ Fin 3)
  | .p01 => wire2 (0 : Fin 3) 1 (by decide)
  | .p02 => wire2 (0 : Fin 3) 2 (by decide)
  | .p12 => wire2 (1 : Fin 3) 2 (by decide)

@[simp] theorem QubitPair3.wires_p01 : QubitPair3.p01.wires = wire2 (0 : Fin 3) 1 (by decide) := by
  rfl
@[simp] theorem QubitPair3.wires_p02 : QubitPair3.p02.wires = wire2 (0 : Fin 3) 2 (by decide) := by
  rfl
@[simp] theorem QubitPair3.wires_p12 : QubitPair3.p12.wires = wire2 (1 : Fin 3) 2 (by decide) := by
  rfl

/-- A 3-qubit circuit structure of `N` `SQiSW` gates (`main.tex:932-935`). -/
abbrev CircuitStructure (N : ℕ) : Type := Fin N → QubitPair3

theorem card_circuitStructure (N : ℕ) : Fintype.card (CircuitStructure N) = 3 ^ N := by
  simp [card_qubitPair3]

/-- A layer of three single-qubit gates acting on wires `0`, `1`, `2`. -/
noncomputable def layerGate (L : Fin 3 → Gate 1) : Gate 3 :=
  place (wire1 (2 : Fin 3)) (L 2) * place (wire1 (1 : Fin 3)) (L 1) *
    place (wire1 (0 : Fin 3)) (L 0)

theorem layerGate_one : layerGate (fun _ => 1) = 1 := by
  simp [layerGate]

/-- The 3-qubit unitary gate produced by a circuit structure `S` with single-qubit gate layers
`θ : Fin (N + 1) → Fin 3 → Gate 1`, interleaving layers `θ 0, …, θ N` with `SQiSW` gates at
positions `S 0, …, S (N - 1)` in chronological order. -/
noncomputable def structureGate : {N : ℕ} → CircuitStructure N →
    (Fin (N + 1) → Fin 3 → Gate 1) → Gate 3
  | 0, _, θ => layerGate (θ 0)
  | k + 1, S, θ =>
      layerGate (θ (Fin.last (k + 1))) *
      place (S (Fin.last k)).wires sqisw *
      structureGate (Fin.init S) (Fin.init θ)

theorem structureGate_zero (S : CircuitStructure 0) (θ : Fin 1 → Fin 3 → Gate 1) :
    structureGate S θ = layerGate (θ 0) := by rfl

theorem structureGate_succ {k : ℕ} (S : CircuitStructure (k + 1))
    (θ : Fin (k + 2) → Fin 3 → Gate 1) :
    structureGate S θ =
      layerGate (θ (Fin.last (k + 1))) * place (S (Fin.last k)).wires sqisw *
      structureGate (Fin.init S) (Fin.init θ) := by rfl

/-- Exact realizability of a 3-qubit gate `T` by circuit structure `S`. -/
def RealizableByStructure {N : ℕ} (S : CircuitStructure N) (T : Gate 3) : Prop :=
  ∃ θ : Fin (N + 1) → Fin 3 → Gate 1, structureGate S θ = T

theorem realizableByStructure_iff {N : ℕ} (S : CircuitStructure N) (T : Gate 3) :
    RealizableByStructure S T ↔ ∃ θ : Fin (N + 1) → Fin 3 → Gate 1, structureGate S θ = T := by
  rfl

/-- Approximate realizability of `T` within error `ε` by circuit structure `S`. -/
def ApproxRealizableByStructure {N : ℕ} (S : CircuitStructure N) (T : Gate 3) (ε : ℝ) : Prop :=
  ∃ θ : Fin (N + 1) → Fin 3 → Gate 1, circuitError (structureGate S θ) T ≤ ε

theorem approxRealizableByStructure_iff {N : ℕ} (S : CircuitStructure N) (T : Gate 3) (ε : ℝ) :
    ApproxRealizableByStructure S T ε ↔
      ∃ θ : Fin (N + 1) → Fin 3 → Gate 1, circuitError (structureGate S θ) T ≤ ε := by rfl

/-- **Definition (Numerical equivalence, `main.tex:1062-1073`)**: Two circuit structures `S₁, S₂`
are numerically equivalent over target gate set `T` if they realize `T` equivalently. -/
def NumericallyEquiv {N : ℕ} (T : Set (Gate 3)) (S₁ S₂ : CircuitStructure N) : Prop :=
  (∀ U ∈ T, RealizableByStructure S₁ U) ↔ (∀ U ∈ T, RealizableByStructure S₂ U)

theorem numericallyEquiv_iff {N : ℕ} (T : Set (Gate 3)) (S₁ S₂ : CircuitStructure N) :
    NumericallyEquiv T S₁ S₂ ↔
      ((∀ U ∈ T, RealizableByStructure S₁ U) ↔ (∀ U ∈ T, RealizableByStructure S₂ U)) := by rfl

/-- Stronger error-threshold equivalence over a target gate set `T` for every `ε : ℝ`. -/
def ErrorEquiv {N : ℕ} (T : Set (Gate 3)) (S₁ S₂ : CircuitStructure N) : Prop :=
  ∀ ε : ℝ, (∀ U ∈ T, ApproxRealizableByStructure S₁ U ε) ↔
    (∀ U ∈ T, ApproxRealizableByStructure S₂ U ε)

theorem errorEquiv_iff {N : ℕ} (T : Set (Gate 3)) (S₁ S₂ : CircuitStructure N) :
    ErrorEquiv T S₁ S₂ ↔
      ∀ ε : ℝ, (∀ U ∈ T, ApproxRealizableByStructure S₁ U ε) ↔
        (∀ U ∈ T, ApproxRealizableByStructure S₂ U ε) := by rfl

/-! ### Qubit rearrangement (`S₃`) and circuit reversion (`ℤ/2`) -/

/-- Action of a qubit permutation `σ ∈ S₃` on unordered 3-qubit pairs. -/
@[expose] def rearrangePair (σ : Equiv.Perm (Fin 3)) : QubitPair3 → QubitPair3
  | .p01 =>
      let a := σ 0
      let b := σ 1
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then .p01
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then .p02
      else .p12
  | .p02 =>
      let a := σ 0
      let b := σ 2
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then .p01
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then .p02
      else .p12
  | .p12 =>
      let a := σ 1
      let b := σ 2
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then .p01
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then .p02
      else .p12

theorem rearrangePair_one (p : QubitPair3) : rearrangePair 1 p = p := by
  cases p <;> decide

theorem rearrangePair_mul (σ τ : Equiv.Perm (Fin 3)) (p : QubitPair3) :
    rearrangePair (σ * τ) p = rearrangePair σ (rearrangePair τ p) := by
  revert σ τ p; decide

/-- Qubit rearrangement of a circuit structure (`main.tex:1081`). -/
def rearrangeStructure {N : ℕ} (σ : Equiv.Perm (Fin 3)) (S : CircuitStructure N) :
    CircuitStructure N :=
  fun i => rearrangePair σ (S i)

theorem rearrangeStructure_apply {N : ℕ} (σ : Equiv.Perm (Fin 3)) (S : CircuitStructure N)
    (i : Fin N) : rearrangeStructure σ S i = rearrangePair σ (S i) := by rfl

/-- Circuit reversion of a circuit structure (`main.tex:1081`). -/
def reverseStructure {N : ℕ} (S : CircuitStructure N) : CircuitStructure N :=
  fun i => S (Fin.rev i)

theorem reverseStructure_apply {N : ℕ} (S : CircuitStructure N) (i : Fin N) :
    reverseStructure S i = S (Fin.rev i) := by rfl

/-- Single pruning step: either a qubit rearrangement or a circuit reversion (`main.tex:1081`). -/
inductive PruningStep {N : ℕ} : CircuitStructure N → CircuitStructure N → Prop
  | rearrange (σ : Equiv.Perm (Fin 3)) (S : CircuitStructure N) :
      PruningStep S (rearrangeStructure σ S)
  | reverse (S : CircuitStructure N) :
      PruningStep S (reverseStructure S)

/-- Equivalence relation generated by qubit rearrangement and circuit reversion
(`main.tex:1077-1082`). -/
def PruningEquiv {N : ℕ} (S₁ S₂ : CircuitStructure N) : Prop :=
  Relation.EqvGen PruningStep S₁ S₂

/-- The `12`-element pruning symmetry group `S₃ × ℤ/2` (qubit rearrangements commuting with circuit
reversion). -/
abbrev PruningGroup : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

theorem card_pruningGroup : Fintype.card PruningGroup = 12 := by
  simp [Fintype.card_prod, Fintype.card_perm, ZMod.card, Nat.factorial]

/-- The non-identity element of `Multiplicative (ZMod 2)`. -/
def z2Rev : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

theorem z2_eq_one_or_rev (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = z2Rev := by
  revert a; decide

theorem one_ne_z2Rev : (1 : Multiplicative (ZMod 2)) ≠ z2Rev := by decide

theorem z2Rev_mul_self : z2Rev * z2Rev = 1 := by decide

/-- Group action of `PruningGroup = S₃ × ℤ/2` on `CircuitStructure N`. -/
def pruningAct {N : ℕ} (g : PruningGroup) (S : CircuitStructure N) : CircuitStructure N :=
  if g.2 = z2Rev then rearrangeStructure g.1 (reverseStructure S)
  else rearrangeStructure g.1 S

theorem pruningAct_one_right {N : ℕ} (σ : Equiv.Perm (Fin 3)) (S : CircuitStructure N) :
    pruningAct (σ, 1) S = rearrangeStructure σ S := by
  simp [pruningAct, one_ne_z2Rev]

theorem pruningAct_rev_right {N : ℕ} (σ : Equiv.Perm (Fin 3)) (S : CircuitStructure N) :
    pruningAct (σ, z2Rev) S = rearrangeStructure σ (reverseStructure S) := by
  simp [pruningAct]

instance instMulActionPruningGroup {N : ℕ} : MulAction PruningGroup (CircuitStructure N) where
  smul := pruningAct
  one_smul S := by
    change pruningAct (1, 1) S = S
    rw [pruningAct_one_right]
    funext i
    exact rearrangePair_one (S i)
  mul_smul g h S := by
    rcases g with ⟨σ, a⟩; rcases h with ⟨τ, b⟩
    change pruningAct (σ * τ, a * b) S = pruningAct (σ, a) (pruningAct (τ, b) S)
    rcases z2_eq_one_or_rev a with rfl | rfl <;> rcases z2_eq_one_or_rev b with rfl | rfl
    · rw [one_mul, pruningAct_one_right, pruningAct_one_right, pruningAct_one_right]
      funext i; exact rearrangePair_mul σ τ (S i)
    · rw [one_mul, pruningAct_rev_right, pruningAct_rev_right, pruningAct_one_right]
      funext i; exact rearrangePair_mul σ τ (S (Fin.rev i))
    · rw [mul_one, pruningAct_rev_right, pruningAct_one_right, pruningAct_rev_right]
      funext i; exact rearrangePair_mul σ τ (S (Fin.rev i))
    · rw [z2Rev_mul_self, pruningAct_one_right, pruningAct_rev_right, pruningAct_rev_right]
      funext i
      simp only [rearrangeStructure_apply, reverseStructure_apply, Fin.rev_rev, rearrangePair_mul]

theorem smul_one_right {N : ℕ} (σ : Equiv.Perm (Fin 3)) (S : CircuitStructure N) :
    ((σ, 1) : PruningGroup) • S = rearrangeStructure σ S :=
  pruningAct_one_right σ S

theorem smul_rev_right {N : ℕ} (σ : Equiv.Perm (Fin 3)) (S : CircuitStructure N) :
    ((σ, z2Rev) : PruningGroup) • S = rearrangeStructure σ (reverseStructure S) :=
  pruningAct_rev_right σ S

/-- `PruningEquiv` coincides with the orbit relation of `PruningGroup`. -/
theorem pruningEquiv_iff_orbit {N : ℕ} (S₁ S₂ : CircuitStructure N) :
    PruningEquiv S₁ S₂ ↔ ∃ g : PruningGroup, g • S₁ = S₂ := by
  constructor
  · intro h
    induction h with
    | rel x y hstep =>
      cases hstep with
      | rearrange σ _ => exact ⟨(σ, 1), smul_one_right σ x⟩
      | reverse _ =>
        refine ⟨(1, z2Rev), ?_⟩
        rw [smul_rev_right]
        funext i; exact rearrangePair_one _
    | refl x => exact ⟨1, one_smul _ _⟩
    | symm x y _ ih =>
      rcases ih with ⟨g, rfl⟩
      exact ⟨g⁻¹, inv_smul_smul g x⟩
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨g₁, rfl⟩
      rcases ih₂ with ⟨g₂, rfl⟩
      exact ⟨g₂ * g₁, mul_smul g₂ g₁ x⟩
  · rintro ⟨⟨σ, a⟩, rfl⟩
    rcases z2_eq_one_or_rev a with rfl | rfl
    · rw [smul_one_right]
      exact Relation.EqvGen.rel _ _ (PruningStep.rearrange σ S₁)
    · rw [smul_rev_right]
      exact Relation.EqvGen.trans _ (reverseStructure S₁) _
        (Relation.EqvGen.rel _ _ (PruningStep.reverse S₁))
        (Relation.EqvGen.rel _ _ (PruningStep.rearrange σ _))

/-- Equivalence closure of a circuit structure `S` under `R = {rearrange, reverse}`
(`main.tex:1077-1079`). -/
noncomputable def pruningClosure {N : ℕ} (S : CircuitStructure N) : Finset (CircuitStructure N) :=
  by classical exact Finset.univ.filter (fun S' => PruningEquiv S S')

theorem mem_pruningClosure_iff {N : ℕ} (S S' : CircuitStructure N) :
    S' ∈ pruningClosure S ↔ PruningEquiv S S' := by
  classical simp [pruningClosure]

/-- Number of remaining circuit structures after Algorithm 3 pruning (`main.tex:1085-1102`): the
number of equivalence closures (orbits of `PruningGroup` on `CircuitStructure N`). -/
noncomputable def prunedSpaceCard (N : ℕ) : ℕ :=
  by classical exact Fintype.card (MulAction.orbitRel.Quotient PruningGroup (CircuitStructure N))

theorem prunedSpaceCard_eq (N : ℕ)
    [Fintype (MulAction.orbitRel.Quotient PruningGroup (CircuitStructure N))] :
    prunedSpaceCard N =
      Fintype.card (MulAction.orbitRel.Quotient PruningGroup (CircuitStructure N)) := by
  dsimp only [prunedSpaceCard]
  convert Fintype.card_congr (Equiv.refl _)

/-! ### Exact numerical & error equivalence under rearrangement and reversion (`main.tex:1081`) -/

private lemma place_wire1_comm {a b : Fin 3} (hab : a ≠ b) (G H : Gate 1) :
    place (wire1 a) G * place (wire1 b) H = place (wire1 b) H * place (wire1 a) G := by
  have hrow (c d : Fin 3) (hcd : c ≠ d) (A B : Gate 1) (y x : Fin 3 → Bool) :
      ∑ z : Fin 3 → Bool,
        (place (wire1 c) A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
        (place (wire1 d) B : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x =
      if ∀ j, j ≠ c → j ≠ d → y j = x j then
        (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y c) (fun _ => x c) *
        (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y d) (fun _ => x d)
      else 0 := by
    let z0 : Fin 3 → Bool := Function.update x d (y d)
    rw [Finset.sum_eq_single z0]
    · rw [place_apply, place_apply]
      have h1 : (∀ j, (¬∃ i, wire1 c i = j) → y j = z0 j) ∧
          (∀ j, (¬∃ i, wire1 d i = j) → z0 j = x j) ↔
          (∀ j, j ≠ c → j ≠ d → y j = x j) := by
        constructor
        · intro ⟨hyz, hzx⟩ j hjc hjd
          rw [hyz j (by intro ⟨i, hi⟩; exact hjc (by rw [← hi, wire1_apply])),
            hzx j (by intro ⟨i, hi⟩; exact hjd (by rw [← hi, wire1_apply]))]
        · intro h
          refine ⟨fun j hjc => ?_, fun j hjd => ?_⟩
          · have hjc' : j ≠ c := fun heq => hjc ⟨0, by rw [wire1_apply, heq]⟩
            by_cases hjd : j = d
            · subst hjd; simp [z0]
            · simp only [z0, Function.update_of_ne hjd]; exact h j hjc' hjd
          · have hjd' : j ≠ d := fun heq => hjd ⟨0, by rw [wire1_apply, heq]⟩
            simp [z0, Function.update_of_ne hjd']
      by_cases hC : ∀ j, j ≠ c → j ≠ d → y j = x j
      · have hAB := h1.mpr hC
        rw [ite_eq_left_iff.mpr fun h => absurd hAB.1 h,
          ite_eq_left_iff.mpr fun h => absurd hAB.2 h,
          ite_eq_left_iff.mpr fun h => absurd hC h]
        have f1 : y ∘ wire1 c = fun _ => y c := by funext i; simp [wire1_apply]
        have f2 : z0 ∘ wire1 c = fun _ => x c := by
          funext i; simp [wire1_apply, z0, Function.update_of_ne hcd]
        have f3 : z0 ∘ wire1 d = fun _ => y d := by funext i; simp [wire1_apply, z0]
        have f4 : x ∘ wire1 d = fun _ => x d := by funext i; simp [wire1_apply]
        change (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 c) (z0 ∘ wire1 c) *
            (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (z0 ∘ wire1 d) (x ∘ wire1 d) = _
        rw [f1, f2, f3, f4]
      · simp only [hC, ↓reduceIte]
        by_cases hA : ∀ j, (¬∃ i, wire1 c i = j) → y j = z0 j
        · have hB : ¬∀ j, (¬∃ i, wire1 d i = j) → z0 j = x j := fun hB => hC (h1.mp ⟨hA, hB⟩)
          simp only [hB, ↓reduceIte, mul_zero]
        · simp only [hA, ↓reduceIte, zero_mul]
    · intro z _ hzne
      rw [place_apply, place_apply]
      by_cases hc : ∀ j, (¬∃ i, wire1 c i = j) → y j = z j
      · by_cases hd : ∀ j, (¬∃ i, wire1 d i = j) → z j = x j
        · exfalso; apply hzne; funext j
          by_cases hjd : j = d
          · rcases hjd with rfl
            have hnd : ¬∃ i, wire1 c i = j := by
              intro ⟨i, hi⟩; exact hcd (by rw [← hi, wire1_apply])
            simpa [z0] using (hc j hnd).symm
          · have hnd : ¬∃ i, wire1 d i = j := by
              intro ⟨i, hi⟩; exact hjd (by rw [← hi, wire1_apply])
            simpa [z0, Function.update_of_ne hjd] using hd j hnd
        · simp only [hd, ↓reduceIte, mul_zero]
      · simp only [hc, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ z0) h
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  rw [hrow a b hab G H y x, hrow b a hab.symm H G y x]
  have hiff : (∀ j, j ≠ a → j ≠ b → y j = x j) ↔ (∀ j, j ≠ b → j ≠ a → y j = x j) :=
    ⟨fun h j hjb hja => h j hja hjb, fun h j hja hjb => h j hjb hja⟩
  rw [if_congr hiff (mul_comm _ _) rfl]

private lemma layerGate_mul (L₁ L₂ : Fin 3 → Gate 1) :
    layerGate L₁ * layerGate L₂ = layerGate (fun q => L₁ q * L₂ q) := by
  simp only [layerGate, map_mul]
  have c21 : place (wire1 (1 : Fin 3)) (L₁ 1) * place (wire1 (2 : Fin 3)) (L₂ 2) =
      place (wire1 (2 : Fin 3)) (L₂ 2) * place (wire1 (1 : Fin 3)) (L₁ 1) :=
    place_wire1_comm (by decide) _ _
  have c20 : place (wire1 (0 : Fin 3)) (L₁ 0) * place (wire1 (2 : Fin 3)) (L₂ 2) =
      place (wire1 (2 : Fin 3)) (L₂ 2) * place (wire1 (0 : Fin 3)) (L₁ 0) :=
    place_wire1_comm (by decide) _ _
  have c10 : place (wire1 (0 : Fin 3)) (L₁ 0) * place (wire1 (1 : Fin 3)) (L₂ 1) =
      place (wire1 (1 : Fin 3)) (L₂ 1) * place (wire1 (0 : Fin 3)) (L₁ 0) :=
    place_wire1_comm (by decide) _ _
  calc
    place (wire1 2) (L₁ 2) * place (wire1 1) (L₁ 1) * place (wire1 0) (L₁ 0) *
        (place (wire1 2) (L₂ 2) * place (wire1 1) (L₂ 1) * place (wire1 0) (L₂ 0))
        = place (wire1 2) (L₁ 2) * place (wire1 1) (L₁ 1) *
            (place (wire1 0) (L₁ 0) * place (wire1 2) (L₂ 2)) *
            place (wire1 1) (L₂ 1) * place (wire1 0) (L₂ 0) := by simp only [mul_assoc]
    _ = place (wire1 2) (L₁ 2) *
          (place (wire1 1) (L₁ 1) * place (wire1 2) (L₂ 2)) *
          (place (wire1 0) (L₁ 0) * place (wire1 1) (L₂ 1)) *
          place (wire1 0) (L₂ 0) := by rw [c20]; simp only [mul_assoc]
    _ = place (wire1 2) (L₁ 2) * place (wire1 2) (L₂ 2) *
          (place (wire1 1) (L₁ 1) * place (wire1 1) (L₂ 1)) *
          (place (wire1 0) (L₁ 0) * place (wire1 0) (L₂ 0)) := by
            rw [c21, c10]; simp only [mul_assoc]

private lemma layerGate_star (L : Fin 3 → Gate 1) :
    star (layerGate L) = layerGate (fun q => star (L q)) := by
  simp only [layerGate, star_mul, place_star]
  have c01 : place (wire1 (0 : Fin 3)) (star (L 0)) * place (wire1 (1 : Fin 3)) (star (L 1)) =
      place (wire1 (1 : Fin 3)) (star (L 1)) * place (wire1 (0 : Fin 3)) (star (L 0)) :=
    place_wire1_comm (by decide) _ _
  have c02 : place (wire1 (0 : Fin 3)) (star (L 0)) * place (wire1 (2 : Fin 3)) (star (L 2)) =
      place (wire1 (2 : Fin 3)) (star (L 2)) * place (wire1 (0 : Fin 3)) (star (L 0)) :=
    place_wire1_comm (by decide) _ _
  have c12 : place (wire1 (1 : Fin 3)) (star (L 1)) * place (wire1 (2 : Fin 3)) (star (L 2)) =
      place (wire1 (2 : Fin 3)) (star (L 2)) * place (wire1 (1 : Fin 3)) (star (L 1)) :=
    place_wire1_comm (by decide) _ _
  calc
    place (wire1 0) (star (L 0)) * (place (wire1 1) (star (L 1)) * place (wire1 2) (star (L 2)))
        = (place (wire1 0) (star (L 0)) * place (wire1 1) (star (L 1))) *
            place (wire1 2) (star (L 2)) := by simp only [mul_assoc]
    _ = place (wire1 1) (star (L 1)) *
          (place (wire1 0) (star (L 0)) * place (wire1 2) (star (L 2))) := by
            rw [c01]; simp only [mul_assoc]
    _ = (place (wire1 1) (star (L 1)) * place (wire1 2) (star (L 2))) *
          place (wire1 0) (star (L 0)) := by rw [c02]; simp only [mul_assoc]
    _ = place (wire1 2) (star (L 2)) * place (wire1 1) (star (L 1)) *
          place (wire1 0) (star (L 0)) := by rw [c12]

private lemma place_wire1_eq_layerGate (q : Fin 3) (G : Gate 1) :
    place (wire1 q) G = layerGate (fun r => if r = q then G else 1) := by
  fin_cases q <;> simp [layerGate, map_one]

private lemma star_sqisw_eq_z_conj :
    star sqisw = kroneckerGate gateZ 1 * sqisw * kroneckerGate gateZ 1 := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [gate2EquivUnitaryFin4_star, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_sqisw, gate2EquivUnitaryFin4_kroneckerGate,
    gate1EquivUnitaryFin2_gateZ, map_one, Submonoid.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqiswMatrix_apply, kronFin2_apply, matZ_apply, Matrix.mul_apply, Fin.sum_univ_four,
      star_apply, Matrix.one_apply]

private lemma swap_conj_sqisw : swap * sqisw * swap = sqisw := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, gate2EquivUnitaryFin4_swap,
    gate2EquivUnitaryFin4_sqisw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix_apply, sqiswMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four]

private lemma place_star_sqisw_eq (p : QubitPair3) :
    ∃ L : Fin 3 → Gate 1,
      place p.wires (star sqisw) = layerGate L * place p.wires sqisw * layerGate L := by
  have h1 : place p.wires (kroneckerGate gateZ 1) =
      place (wire1 (p.wires 0)) gateZ := by
    rw [kroneckerGate_eq_place_mul_place, map_one, mul_one]
    have hcomp : place p.wires (place (wire1 (0 : Fin 2)) gateZ) =
        place ((wire1 (0 : Fin 2)).trans p.wires) gateZ := by
      apply Subtype.ext; ext y x
      rw [place_apply]; symm; rw [place_apply]; symm
      by_cases h1 : ∀ j : Fin 3, (¬∃ i, p.wires i = j) → y j = x j
      · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
        rw [place_apply]
        have hiff : (∀ j : Fin 2, (¬∃ i, wire1 (0 : Fin 2) i = j) →
              (y ∘ p.wires) j = (x ∘ p.wires) j) ↔
            (∀ j : Fin 3, (¬∃ i, ((wire1 (0 : Fin 2)).trans p.wires) i = j) → y j = x j) := by
          constructor
          · intro h2 j hj
            by_cases hmem : ∃ k : Fin 2, p.wires k = j
            · rcases hmem with ⟨k, rfl⟩
              exact h2 k (fun ⟨i, hi⟩ => hj ⟨i, by simp [hi]⟩)
            · exact h1 j hmem
          · intro h2 j hj
            refine h2 (p.wires j) ?_
            rintro ⟨i, hi⟩
            exact hj ⟨i, p.wires.injective (by simpa using hi)⟩
        rw [if_congr hiff rfl rfl]
        rfl
      · have h2 : ¬∀ j : Fin 3, (¬∃ i, ((wire1 (0 : Fin 2)).trans p.wires) i = j) → y j = x j := by
          intro h2; apply h1; intro j hj
          exact h2 j (fun ⟨i, hi⟩ => hj ⟨wire1 0 i, by simpa using hi⟩)
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h2]
    rw [hcomp]
    refine congrArg (fun e => place e gateZ) ?_
    ext i; fin_cases i; simp [wire1_apply]
  refine ⟨fun r => if r = p.wires 0 then gateZ else 1, ?_⟩
  rw [← place_wire1_eq_layerGate, ← h1, ← map_mul, ← map_mul, ← star_sqisw_eq_z_conj]

private lemma structureGate_mul_left {N : ℕ} (S : CircuitStructure N)
    (θ : Fin (N + 1) → Fin 3 → Gate 1) (L : Fin 3 → Gate 1) :
    ∃ θ', layerGate L * structureGate S θ = structureGate S θ' := by
  cases N with
  | zero =>
    refine ⟨fun _ q => L q * θ 0 q, ?_⟩
    simp [structureGate, layerGate_mul]
  | succ k =>
    refine ⟨Function.update θ (Fin.last (k + 1)) (fun q => L q * θ (Fin.last (k + 1)) q), ?_⟩
    have hinit : Fin.init (Function.update θ (Fin.last (k + 1))
        (fun q => L q * θ (Fin.last (k + 1)) q)) = Fin.init θ := by
      funext i
      simp [Fin.init]
    simp only [structureGate, hinit, Function.update_self, ← mul_assoc, layerGate_mul]

private lemma structureGate_mul_right {N : ℕ} (S : CircuitStructure N)
    (θ : Fin (N + 1) → Fin 3 → Gate 1) (L : Fin 3 → Gate 1) :
    ∃ θ', structureGate S θ * layerGate L = structureGate S θ' := by
  induction N with
  | zero =>
    refine ⟨fun _ q => θ 0 q * L q, ?_⟩
    simp [structureGate, layerGate_mul]
  | succ k ih =>
    obtain ⟨θ', hθ'⟩ := ih (Fin.init S) (Fin.init θ)
    refine ⟨Fin.snoc θ' (θ (Fin.last (k + 1))), ?_⟩
    simp only [structureGate, Fin.snoc_last, Fin.init_snoc, mul_assoc, hθ']

private lemma structureGate_head_mul {k : ℕ} (S : CircuitStructure (k + 1))
    (θ' : Fin (k + 1) → Fin 3 → Gate 1) (L0 : Fin 3 → Gate 1) :
    ∃ (θ : Fin (k + 2) → Fin 3 → Gate 1),
      structureGate (Fin.tail S) θ' * place (S 0).wires sqisw * layerGate L0 =
        structureGate S θ := by
  induction k with
  | zero =>
    refine ⟨Fin.cons L0 θ', ?_⟩
    simp [structureGate, Fin.init, Fin.last, Fin.cons_zero]
  | succ m ih =>
    have hinit_tail : Fin.init (Fin.tail S) = Fin.tail (Fin.init S) := by
      funext i; rfl
    obtain ⟨θ1, hθ1⟩ := ih (Fin.init S) (Fin.init θ')
    refine ⟨Fin.snoc θ1 (θ' (Fin.last (m + 1))), ?_⟩
    have hlast : Fin.tail S (Fin.last m) = S (Fin.last (m + 1)) := by
      simp [Fin.tail]
    have h0 : Fin.init S 0 = S 0 := rfl
    have hstep : structureGate S (Fin.snoc θ1 (θ' (Fin.last (m + 1)))) =
        layerGate (θ' (Fin.last (m + 1))) * place (S (Fin.last (m + 1))).wires sqisw *
        structureGate (Fin.init S) θ1 := by
      simp only [structureGate, Fin.snoc_last, Fin.init_snoc]
    rw [hstep, ← hθ1, ← hinit_tail, ← hlast, h0]
    simp only [structureGate, mul_assoc]

/-- Adjoint of any circuit of structure `S` is realized by the reversed structure
`reverseStructure S`. -/
theorem exists_star_structureGate {N : ℕ} (S : CircuitStructure N)
    (θ : Fin (N + 1) → Fin 3 → Gate 1) :
    ∃ θ', star (structureGate S θ) = structureGate (reverseStructure S) θ' := by
  induction N with
  | zero =>
    refine ⟨fun _ q => star (θ 0 q), ?_⟩
    simp [structureGate, layerGate_star]
  | succ k ih =>
    obtain ⟨θ1, hθ1⟩ := ih (Fin.init S) (Fin.init θ)
    obtain ⟨Lz, hLz⟩ := place_star_sqisw_eq (S (Fin.last k))
    have htail : Fin.tail (reverseStructure S) = reverseStructure (Fin.init S) := by
      funext i
      simp [Fin.tail, reverseStructure, Fin.init, Fin.rev_succ]
    have hhead : reverseStructure S 0 = S (Fin.last k) := by
      simp [reverseStructure, Fin.rev_zero]
    have hstar : star (structureGate S θ) =
        star (structureGate (Fin.init S) (Fin.init θ)) *
        place (S (Fin.last k)).wires (star sqisw) *
        layerGate (fun q => star (θ (Fin.last (k + 1)) q)) := by
      simp only [structureGate, star_mul, place_star, layerGate_star, mul_assoc]
    rw [hstar, hθ1, hLz]
    obtain ⟨θ2, hθ2⟩ := structureGate_mul_right (reverseStructure (Fin.init S)) θ1 Lz
    have hmul : structureGate (reverseStructure (Fin.init S)) θ1 *
        (layerGate Lz * place (S (Fin.last k)).wires sqisw * layerGate Lz) *
        layerGate (fun q => star (θ (Fin.last (k + 1)) q)) =
        structureGate (Fin.tail (reverseStructure S)) θ2 *
          place (reverseStructure S 0).wires sqisw *
          layerGate (fun q => Lz q * star (θ (Fin.last (k + 1)) q)) := by
      rw [htail, hhead, ← hθ2, ← layerGate_mul]
      simp only [mul_assoc]
    rw [hmul]
    exact structureGate_head_mul (reverseStructure S) θ2 _

/-- 3-qubit wire-permutation unitary gate implementing `|x⟩ ↦ |x ∘ σ⁻¹⟩`. -/
noncomputable def wirePermGate (σ : Equiv.Perm (Fin 3)) : Gate 3 :=
  Gate.ofPerm (Equiv.arrowCongr σ (Equiv.refl Bool))

private lemma wirePermGate_conj_place {k : ℕ} (σ : Equiv.Perm (Fin 3))
    (e : Fin k ↪ Fin 3) (G : Gate k) :
    wirePermGate σ * place e G * star (wirePermGate σ) =
      place (e.trans σ.toEmbedding) G := by
  let perm3 : Equiv.Perm (Fin 3 → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  have hperm_apply (y x : Fin 3 → Bool) :
      (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
        if y = perm3 x then 1 else 0 := by
    rw [wirePermGate, Gate.ofPerm_apply]
  have hstar_apply (y x : Fin 3 → Bool) :
      (star (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) y x =
        if x = perm3 y then 1 else 0 := by
    simp only [star_apply, hperm_apply]
    split_ifs <;> simp
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  have hstep1 (z : Fin 3 → Bool) :
      ∑ w : Fin 3 → Bool, (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y w *
        (place e G : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) w z =
        (place e G : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (perm3.symm y) z := by
    rw [Finset.sum_eq_single (perm3.symm y)]
    · rw [hperm_apply, Equiv.apply_symm_apply]; simp
    · intro w _ hne; rw [hperm_apply]
      have hne' : y ≠ perm3 w := fun h => hne (by rw [h, Equiv.symm_apply_apply])
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep1]
  rw [Finset.sum_eq_single (perm3.symm x)]
  · change (place e G : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (perm3.symm y) (perm3.symm x) *
      (star (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) (perm3.symm x) x = _
    rw [hstar_apply, Equiv.apply_symm_apply]
    simp only [↓reduceIte, mul_one]
    rw [place_apply, place_apply]
    have hiff : (∀ j, (¬∃ i, e i = j) → (perm3.symm y) j = (perm3.symm x) j) ↔
        (∀ j, (¬∃ i, (e.trans σ.toEmbedding) i = j) → y j = x j) := by
      constructor
      · intro h j hj
        have h1 := h (σ.symm j) (by
          rintro ⟨i, hi⟩; exact hj ⟨i, by simp [hi]⟩)
        simpa [perm3] using h1
      · intro h j hj
        have h1 := h (σ j) (by
          rintro ⟨i, hi⟩; exact hj ⟨i, σ.injective (by simpa using hi)⟩)
        simpa [perm3] using h1
    rw [if_congr hiff rfl rfl]
    split_ifs
    · congr 1
    · rfl
  · intro z _ hne
    change (place e G : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (perm3.symm y) z *
      (star (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) z x = 0
    rw [hstar_apply]
    have hne' : x ≠ perm3 z := fun h => hne (by rw [h, Equiv.symm_apply_apply])
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma wirePermGate_conj_layerGate (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → Gate 1) :
    wirePermGate σ * layerGate L * star (wirePermGate σ) =
      layerGate (fun q => L (σ.symm q)) := by
  have h1 (q : Fin 3) : wirePermGate σ * place (wire1 q) (L q) * star (wirePermGate σ) =
      place (wire1 (σ q)) (L q) := by
    rw [wirePermGate_conj_place]
    refine congrArg (fun e => place e (L q)) ?_
    ext i; fin_cases i; simp [wire1_apply]
  have hmul : wirePermGate σ * layerGate L * star (wirePermGate σ) =
      place (wire1 (σ 2)) (L 2) * place (wire1 (σ 1)) (L 1) * place (wire1 (σ 0)) (L 0) := by
    dsimp only [layerGate]
    have hunit : star (wirePermGate σ) * wirePermGate σ = 1 :=
      Subtype.ext (mem_unitaryGroup_iff'.mp (wirePermGate σ).2)
    calc
      wirePermGate σ * (place (wire1 2) (L 2) * place (wire1 1) (L 1) * place (wire1 0) (L 0)) *
          star (wirePermGate σ)
          = (wirePermGate σ * place (wire1 2) (L 2) * star (wirePermGate σ)) *
              (wirePermGate σ * place (wire1 1) (L 1) * star (wirePermGate σ)) *
              (wirePermGate σ * place (wire1 0) (L 0) * star (wirePermGate σ)) := by
                simp only [mul_assoc, ← mul_assoc (star (wirePermGate σ)), hunit, one_mul]
      _ = place (wire1 (σ 2)) (L 2) * place (wire1 (σ 1)) (L 1) * place (wire1 (σ 0)) (L 0) := by
            rw [h1, h1, h1]
  rw [hmul, place_wire1_eq_layerGate, place_wire1_eq_layerGate, place_wire1_eq_layerGate,
    layerGate_mul, layerGate_mul]
  congr 1; funext q
  have hcases : q = σ 0 ∨ q = σ 1 ∨ q = σ 2 := by
    generalize hk : σ.symm q = k
    fin_cases k
    · exact Or.inl (by have h := congrArg σ hk; simpa using h)
    · exact Or.inr (Or.inl (by have h := congrArg σ hk; simpa using h))
    · exact Or.inr (Or.inr (by have h := congrArg σ hk; simpa using h))
  rcases hcases with rfl | rfl | rfl
  · simp [show σ 0 ≠ σ 1 by intro h; exact absurd (σ.injective h) (by decide),
      show σ 0 ≠ σ 2 by intro h; exact absurd (σ.injective h) (by decide)]
  · simp [show σ 1 ≠ σ 0 by intro h; exact absurd (σ.injective h) (by decide),
      show σ 1 ≠ σ 2 by intro h; exact absurd (σ.injective h) (by decide)]
  · simp [show σ 2 ≠ σ 0 by intro h; exact absurd (σ.injective h) (by decide),
      show σ 2 ≠ σ 1 by intro h; exact absurd (σ.injective h) (by decide)]

private lemma wirePermGate_conj_sqisw (σ : Equiv.Perm (Fin 3)) (p : QubitPair3) :
    wirePermGate σ * place p.wires sqisw * star (wirePermGate σ) =
      place (rearrangePair σ p).wires sqisw := by
  rw [wirePermGate_conj_place]
  have hrev (a b : Fin 3) (hne : a ≠ b) :
      place (wire2 b a hne.symm) sqisw = place (wire2 a b hne) sqisw := by
    have hcomp : place (wire2 b a hne.symm) sqisw =
        place (wire2 a b hne) (swap * sqisw * swap) := by
      rw [swap_conj_eq_place]
      apply Subtype.ext; ext y x
      rw [place_apply, place_apply]
      have hiff : (∀ j, (¬∃ i, wire2 b a hne.symm i = j) → y j = x j) ↔
          (∀ j, (¬∃ i, wire2 a b hne i = j) → y j = x j) := by
        constructor <;> intro h j hj <;> apply h j <;> rintro ⟨i, hi⟩ <;> fin_cases i
        · exact hj ⟨1, by simpa [wire2_zero, wire2_one] using hi⟩
        · exact hj ⟨0, by simpa [wire2_zero, wire2_one] using hi⟩
        · exact hj ⟨1, by simpa [wire2_zero, wire2_one] using hi⟩
        · exact hj ⟨0, by simpa [wire2_zero, wire2_one] using hi⟩
      rw [if_congr hiff rfl rfl]
      split_ifs
      · rw [place_apply]
        have htriv : ∀ j : Fin 2, (¬∃ i, wire2 (1 : Fin 2) 0 (by decide) i = j) →
            (y ∘ wire2 a b hne) j = (x ∘ wire2 a b hne) j := by
          intro j hj; fin_cases j
          · exact absurd ⟨1, by simp [wire2_one]⟩ hj
          · exact absurd ⟨0, by simp [wire2_zero]⟩ hj
        rw [ite_eq_left_iff.mpr fun h => absurd htriv h]
        have hf1 : y ∘ wire2 b a hne.symm = (y ∘ wire2 a b hne) ∘ wire2 (1 : Fin 2) 0 (by decide) :=
          by funext i; fin_cases i <;> simp [wire2_zero, wire2_one]
        have hf2 : x ∘ wire2 b a hne.symm = (x ∘ wire2 a b hne) ∘ wire2 (1 : Fin 2) 0 (by decide) :=
          by funext i; fin_cases i <;> simp [wire2_zero, wire2_one]
        change (sqisw : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) _ _ =
          (sqisw : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) _ _
        rw [hf1, hf2]
      · rfl
    rw [hcomp, swap_conj_sqisw]
  have hpair : p.wires.trans σ.toEmbedding = (rearrangePair σ p).wires ∨
      ∃ (a b : Fin 3) (hne : a ≠ b),
        p.wires.trans σ.toEmbedding = wire2 b a hne.symm ∧
        (rearrangePair σ p).wires = wire2 a b hne := by
    have hext : ∀ e₁ e₂ : Fin 2 ↪ Fin 3, e₁ 0 = e₂ 0 → e₁ 1 = e₂ 1 → e₁ = e₂ := by
      intro e₁ e₂ h0 h1
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    cases p
    · generalize ha : σ 0 = a; generalize hb : σ 1 = b
      have hne : a ≠ b := by rw [← ha, ← hb]; intro h; exact absurd (σ.injective h) (by decide)
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hne
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inr ⟨0, 1, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inr ⟨0, 2, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
      · exact Or.inr ⟨1, 2, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
    · generalize ha : σ 0 = a; generalize hb : σ 2 = b
      have hne : a ≠ b := by rw [← ha, ← hb]; intro h; exact absurd (σ.injective h) (by decide)
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hne
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inr ⟨0, 1, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inr ⟨0, 2, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
      · exact Or.inr ⟨1, 2, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
    · generalize ha : σ 1 = a; generalize hb : σ 2 = b
      have hne : a ≠ b := by rw [← ha, ← hb]; intro h; exact absurd (σ.injective h) (by decide)
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hne
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inr ⟨0, 1, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
      · exact Or.inl (hext _ _ (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_zero])
          (by simp [QubitPair3.wires, rearrangePair, ha, hb, wire2_one]))
      · exact Or.inr ⟨0, 2, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
      · exact Or.inr ⟨1, 2, by decide,
          hext _ _ (by simp [QubitPair3.wires, ha, wire2_zero])
            (by simp [QubitPair3.wires, hb, wire2_one]),
          by simp [rearrangePair, ha, hb, QubitPair3.wires]⟩
  rcases hpair with h | ⟨a, b, hne, h1, h2⟩
  · rw [h]
  · rw [h1, h2, hrev]

/-- Conjugating a circuit of structure `S` by `wirePermGate σ` yields a circuit of structure
`rearrangeStructure σ S`. -/
theorem wirePermGate_conj_structureGate {N : ℕ} (σ : Equiv.Perm (Fin 3))
    (S : CircuitStructure N) (θ : Fin (N + 1) → Fin 3 → Gate 1) :
    wirePermGate σ * structureGate S θ * star (wirePermGate σ) =
      structureGate (rearrangeStructure σ S) (fun i q => θ i (σ.symm q)) := by
  have hunit : star (wirePermGate σ) * wirePermGate σ = 1 :=
    Subtype.ext (mem_unitaryGroup_iff'.mp (wirePermGate σ).2)
  induction N with
  | zero =>
    simpa [structureGate] using wirePermGate_conj_layerGate σ (θ 0)
  | succ k ih =>
    have hinit_rearr : Fin.init (rearrangeStructure σ S) = rearrangeStructure σ (Fin.init S) := rfl
    simp only [structureGate, hinit_rearr]
    calc
      wirePermGate σ * (layerGate (θ (Fin.last (k + 1))) *
          place (S (Fin.last k)).wires sqisw * structureGate (Fin.init S) (Fin.init θ)) *
          star (wirePermGate σ)
          = (wirePermGate σ * layerGate (θ (Fin.last (k + 1))) * star (wirePermGate σ)) *
              (wirePermGate σ * place (S (Fin.last k)).wires sqisw * star (wirePermGate σ)) *
              (wirePermGate σ * structureGate (Fin.init S) (Fin.init θ) *
                star (wirePermGate σ)) := by
                simp only [mul_assoc, ← mul_assoc (star (wirePermGate σ)), hunit, one_mul]
      _ = layerGate (fun q => θ (Fin.last (k + 1)) (σ.symm q)) *
            place (rearrangeStructure σ S (Fin.last k)).wires sqisw *
            structureGate (rearrangeStructure σ (Fin.init S))
              (fun i q => Fin.init θ i (σ.symm q)) := by
            rw [wirePermGate_conj_layerGate, wirePermGate_conj_sqisw, ih]; rfl

private lemma inv_sqrt_two_mul_self_pr :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 2⁻¹ := by
  have h : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h' := congrArg ((↑) : ℝ → ℂ) h
  simpa using h'

private lemma toffoli_matrix_apply (y x : Fin 3 → Bool) :
    (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
  simp only [Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm]
  have hinv : ∀ u v : Fin 3 → Bool,
      (Function.update u 2 (u 2 ^^ (u 0 && u 1)) = v) ↔
      (u = Function.update v 2 (v 2 ^^ (v 0 && v 1))) := by
    intro u v
    constructor <;> rintro rfl <;> funext i <;> fin_cases i <;> simp [Function.update]
  simpa [Function.Involutive.toPerm] using
    (if_congr (hinv y x) rfl rfl : (if Function.update y 2 (y 2 ^^ (y 0 && y 1)) = x then (1 : ℂ)
      else 0) = if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0)

private lemma hadamard_mul_self : Gate.hadamard * Gate.hadamard = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  have hH (a b : Fin 1 → Bool) :
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        (if a 0 && b 0 then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [Gate.hadamard_apply]
    cases a 0 <;> cases b 0 <;> simp
  simp_rw [hH]
  have hsum (f : (Fin 1 → Bool) → ℂ) :
      ∑ z : Fin 1 → Bool, f z = f (fun _ => false) + f (fun _ => true) := by
    have hu : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
      ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hz : z 0
      · left; funext i; fin_cases i; exact hz
      · right; funext i; fin_cases i; exact hz
    rw [hu, Finset.sum_pair (fun h => Bool.noConfusion (congrFun h 0))]
  rw [hsum]
  have h2 : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have hyeq : y = x ↔ y 0 = x 0 := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  rw [if_congr hyeq rfl rfl]
  cases y 0 <;> cases x 0 <;> simp [inv_sqrt_two_mul_self_pr, h2]

private lemma star_toffoli_eq_self : star Gate.toffoli = Gate.toffoli := by
  apply Subtype.ext
  ext y x
  change (starRingEnd ℂ) ((Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) x y) =
    (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x
  rw [toffoli_matrix_apply, toffoli_matrix_apply]
  have hinv : (x = Function.update y 2 (y 2 ^^ (y 0 && y 1))) ↔
      (y = Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
    constructor <;> rintro rfl <;> funext i <;> fin_cases i <;> simp [Function.update]
  rw [if_congr hinv rfl rfl]
  split_ifs <;> simp

private lemma wirePermGate_conj_ccz (σ : Equiv.Perm (Fin 3)) :
    let h2 := place (wire1 (2 : Fin 3)) Gate.hadamard
    wirePermGate σ * (h2 * Gate.toffoli * h2) * star (wirePermGate σ) =
      h2 * Gate.toffoli * h2 := by
  intro h2
  have hccz (y x : Fin 3 → Bool) :
      ((h2 * Gate.toffoli * h2 : Gate 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
        if y = x then (if x 0 && x 1 && x 2 then -1 else 1) else 0 := by
    have hH (a b : Bool) :
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
          (if a && b then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
      rw [Gate.hadamard_apply]
      cases a <;> cases b <;> simp
    have h1 (u v : Fin 3 → Bool) :
        ((h2 * Gate.toffoli : Gate 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) u v =
          (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) u
            (Function.update v 2 (v 2 ^^ (v 0 && v 1))) := by
      simp only [Submonoid.coe_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Function.update v 2 (v 2 ^^ (v 0 && v 1)))]
      · rw [toffoli_matrix_apply]; simp
      · intro w _ hne
        rw [toffoli_matrix_apply, ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    have h1' : ∀ z : Fin 3 → Bool,
        ((h2 * Gate.toffoli : Gate 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
          (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x =
        (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y
            (Function.update z 2 (z 2 ^^ (z 0 && z 1))) *
          (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x := fun z => by rw [h1 y z]
    change ∑ z : Fin 3 → Bool,
        ((h2 * Gate.toffoli : Gate 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
          (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x = _
    simp_rw [h1']
    have hsum : ∑ z : Fin 3 → Bool,
        (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y
          (Function.update z 2 (z 2 ^^ (z 0 && z 1))) *
        (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x =
        if y 0 = x 0 ∧ y 1 = x 1 then
          ∑ b : Bool,
            ((if y 2 && (b ^^ (x 0 && x 1)) then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            ((if b && x 2 then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
        else 0 := by
      split_ifs with h01
      · let mkB (b : Bool) : Fin 3 → Bool := Function.update x 2 b
        have hsupp : ∀ z : Fin 3 → Bool, z ≠ mkB false → z ≠ mkB true →
            (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y
              (Function.update z 2 (z 2 ^^ (z 0 && z 1))) *
            (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x = 0 := by
          intro z hf ht
          have hne01 : ¬(z 0 = x 0 ∧ z 1 = x 1) := by
            intro ⟨h0, h1⟩
            cases hz2 : z 2
            · apply hf; funext i; fin_cases i <;> simp [mkB, h0, h1, hz2]
            · apply ht; funext i; fin_cases i <;> simp [mkB, h0, h1, hz2]
          have h2z : (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x = 0 := by
            dsimp only [h2]; rw [place_apply]
            have hnot : ¬(∀ j, (¬∃ i, wire1 (2 : Fin 3) i = j) → z j = x j) := by
              intro hall
              apply hne01
              have h0 : z 0 = x 0 := hall 0 (by rintro ⟨i, hi⟩; simp [wire1_apply] at hi)
              have h1 : z 1 = x 1 := hall 1 (by rintro ⟨i, hi⟩; simp [wire1_apply] at hi)
              exact ⟨h0, h1⟩
            rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
          rw [h2z, mul_zero]
        have hne_ft : mkB false ≠ mkB true := by
          intro h; have h2 := congrFun h 2; simp [mkB] at h2
        have hpair : ∑ z : Fin 3 → Bool,
            (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y
              (Function.update z 2 (z 2 ^^ (z 0 && z 1))) *
            (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x =
            (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y
              (Function.update (mkB false) 2
                ((mkB false) 2 ^^ ((mkB false) 0 && (mkB false) 1))) *
              (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (mkB false) x +
            (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y
              (Function.update (mkB true) 2
                ((mkB true) 2 ^^ ((mkB true) 0 && (mkB true) 1))) *
              (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (mkB true) x := by
          rw [← Finset.sum_subset (s₁ := {mkB false, mkB true}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne_ft]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            exact hsupp z hz.1 hz.2
        rw [hpair, Fintype.sum_bool, add_comm]
        have heval (b : Bool) :
            (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y
              (Function.update (mkB b) 2
                ((mkB b) 2 ^^ ((mkB b) 0 && (mkB b) 1))) *
              (h2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (mkB b) x =
            ((if y 2 && (b ^^ (x 0 && x 1)) then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            ((if b && x 2 then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
          dsimp only [h2]; rw [place_apply, place_apply]
          have ha : ∀ j : Fin 3, (¬∃ i, wire1 (2 : Fin 3) i = j) →
              y j = Function.update (mkB b) 2 ((mkB b) 2 ^^ ((mkB b) 0 && (mkB b) 1)) j := by
            intro j hj; fin_cases j
            · simp [mkB, Function.update, h01.1]
            · simp [mkB, Function.update, h01.2]
            · exact absurd ⟨0, by simp [wire1_apply]⟩ hj
          have hb : ∀ j : Fin 3, (¬∃ i, wire1 (2 : Fin 3) i = j) → mkB b j = x j := by
            intro j hj; fin_cases j
            · simp [mkB]
            · simp [mkB]
            · exact absurd ⟨0, by simp [wire1_apply]⟩ hj
          rw [ite_eq_left_iff.mpr fun h => absurd ha h, ite_eq_left_iff.mpr fun h => absurd hb h]
          have hf1 : (fun i : Fin 1 => y (wire1 (2 : Fin 3) i)) = fun _ => y 2 := by
            funext i; simp [wire1_apply]
          have hf2 : (fun i : Fin 1 => Function.update (mkB b) 2
              ((mkB b) 2 ^^ ((mkB b) 0 && (mkB b) 1)) (wire1 (2 : Fin 3) i)) =
              fun _ => b ^^ (x 0 && x 1) := by
            funext i; simp [wire1_apply, mkB, Function.update]
          have hf3 : (fun i : Fin 1 => mkB b (wire1 (2 : Fin 3) i)) = fun _ => b := by
            funext i; simp [wire1_apply, mkB]
          have hf4 : (fun i : Fin 1 => x (wire1 (2 : Fin 3) i)) = fun _ => x 2 := by
            funext i; simp [wire1_apply]
          change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 2) _ *
            (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (mkB b ∘ wire1 2)
              (x ∘ wire1 2) = _
          rw [show y ∘ wire1 (2 : Fin 3) = fun _ => y 2 from hf1,
            show Function.update (mkB b) 2 ((mkB b) 2 ^^ ((mkB b) 0 && (mkB b) 1)) ∘
              wire1 (2 : Fin 3) = fun _ => b ^^ (x 0 && x 1) from hf2,
            show mkB b ∘ wire1 (2 : Fin 3) = fun _ => b from hf3,
            show x ∘ wire1 (2 : Fin 3) = fun _ => x 2 from hf4, hH, hH]
        rw [heval false, heval true]
      · refine Finset.sum_eq_zero fun z _ => ?_
        dsimp only [h2]; rw [place_apply, place_apply]
        split_ifs with ha hb
        · exfalso; apply h01
          have h0 : y 0 = z 0 := by
            have hn0 : ¬∃ i, wire1 (2 : Fin 3) i = 0 := by
              rintro ⟨i, hi⟩; simp [wire1_apply] at hi
            simpa [Function.update] using ha 0 hn0
          have h1 : y 1 = z 1 := by
            have hn1 : ¬∃ i, wire1 (2 : Fin 3) i = 1 := by
              rintro ⟨i, hi⟩; simp [wire1_apply] at hi
            simpa [Function.update] using ha 1 hn1
          have h0' : z 0 = x 0 := by
            have hn0 : ¬∃ i, wire1 (2 : Fin 3) i = 0 := by
              rintro ⟨i, hi⟩; simp [wire1_apply] at hi
            exact hb 0 hn0
          have h1' : z 1 = x 1 := by
            have hn1 : ¬∃ i, wire1 (2 : Fin 3) i = 1 := by
              rintro ⟨i, hi⟩; simp [wire1_apply] at hi
            exact hb 1 hn1
          exact ⟨h0.trans h0', h1.trans h1'⟩
        · simp
        · simp
        · simp
    rw [hsum]
    have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
    have hnhalf : (-(2⁻¹ : ℂ)) + -(2⁻¹ : ℂ) = -1 := by norm_num
    by_cases hyx : y = x
    · subst hyx
      simp only [and_self, ↓reduceIte, Fintype.sum_bool]
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2b : y 2 <;>
        simp [inv_sqrt_two_mul_self_pr, hhalf, hnhalf]
    · simp only [hyx, ↓reduceIte]
      split_ifs with h01
      · have h2ne : y 2 ≠ x 2 := by
          intro h2e; apply hyx; funext i; fin_cases i
          · exact h01.1
          · exact h01.2
          · exact h2e
        simp only [Fintype.sum_bool]
        cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2x : x 2 <;> cases h2y : y 2
        all_goals
          first | exact absurd (h2y.trans h2x.symm) h2ne
                | simp [inv_sqrt_two_mul_self_pr]
      · rfl
  let perm3 : Equiv.Perm (Fin 3 → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  have hperm_apply (y x : Fin 3 → Bool) :
      (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
        if y = perm3 x then 1 else 0 := by
    rw [wirePermGate, Gate.ofPerm_apply]
  have hstar_apply (y x : Fin 3 → Bool) :
      (star (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) y x =
        if x = perm3 y then 1 else 0 := by
    simp only [star_apply, hperm_apply]
    split_ifs <;> simp
  let ccz : Gate 3 := h2 * Gate.toffoli * h2
  change wirePermGate σ * ccz * star (wirePermGate σ) = ccz
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  have hstep1 (z : Fin 3 → Bool) :
      ∑ w : Fin 3 → Bool, (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y w *
        (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) w z =
        (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (perm3.symm y) z := by
    rw [Finset.sum_eq_single (perm3.symm y)]
    · rw [hperm_apply, Equiv.apply_symm_apply]; simp
    · intro w _ hne; rw [hperm_apply]
      have hne' : y ≠ perm3 w := fun h => hne (by rw [h, Equiv.symm_apply_apply])
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep1]
  rw [Finset.sum_eq_single (perm3.symm x)]
  · change (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (perm3.symm y) (perm3.symm x) *
      (star (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) (perm3.symm x) x = _
    rw [hstar_apply, Equiv.apply_symm_apply]
    simp only [↓reduceIte, mul_one]
    change ((h2 * Gate.toffoli * h2 : Gate 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
        (perm3.symm y) (perm3.symm x) =
      ((h2 * Gate.toffoli * h2 : Gate 3) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x
    rw [hccz, hccz]
    have heq_iff : perm3.symm y = perm3.symm x ↔ y = x := perm3.symm.injective.eq_iff
    have hand : (perm3.symm x 0 && perm3.symm x 1 && perm3.symm x 2) =
        (x 0 && x 1 && x 2) := by
      have hperm : ∀ τ : Equiv.Perm (Fin 3), ∀ b0 b1 b2 : Bool,
          ((fun k : Fin 3 => match k with | 0 => b0 | 1 => b1 | 2 => b2) (τ 0) &&
           (fun k : Fin 3 => match k with | 0 => b0 | 1 => b1 | 2 => b2) (τ 1) &&
           (fun k : Fin 3 => match k with | 0 => b0 | 1 => b1 | 2 => b2) (τ 2)) =
          (b0 && b1 && b2) := by decide
      have hx (k : Fin 3) : (match k with | 0 => x 0 | 1 => x 1 | 2 => x 2) = x k := by
        fin_cases k <;> rfl
      have h := hperm σ (x 0) (x 1) (x 2)
      simp only [hx] at h
      simpa [perm3] using h
    rw [if_congr heq_iff (by rw [hand]) rfl]
  · intro z _ hne
    change (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (perm3.symm y) z *
      (star (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) z x = 0
    rw [hstar_apply]
    have hne' : x ≠ perm3 z := fun h => hne (by rw [h, Equiv.symm_apply_apply])
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Qubit rearrangement conjugates `Gate.toffoli` to itself up to single-qubit Hadamards. -/
private lemma wirePermGate_conj_toffoli (σ : Equiv.Perm (Fin 3)) :
    let Hσ := place (wire1 (2 : Fin 3)) Gate.hadamard *
      place (wire1 (σ 2)) Gate.hadamard
    Hσ * (wirePermGate σ * Gate.toffoli * star (wirePermGate σ)) * star Hσ = Gate.toffoli := by
  intro Hσ
  let h2 := place (wire1 (2 : Fin 3)) Gate.hadamard
  have hh2 : h2 * h2 = 1 := by
    dsimp only [h2]; rw [← map_mul, hadamard_mul_self, map_one]
  have hunit : star (wirePermGate σ) * wirePermGate σ = 1 :=
    Subtype.ext (mem_unitaryGroup_iff'.mp (wirePermGate σ).2)
  have hconj_h2 : wirePermGate σ * h2 * star (wirePermGate σ) =
      place (wire1 (σ 2)) Gate.hadamard := by
    dsimp only [h2]; rw [wirePermGate_conj_place]
    refine congrArg (fun e => place e Gate.hadamard) ?_
    ext i; fin_cases i; simp [wire1_apply]
  have hccz := wirePermGate_conj_ccz σ
  have hstar_H : star Gate.hadamard = Gate.hadamard := by
    apply Subtype.ext; ext y x
    change (starRingEnd ℂ) ((Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) x y) =
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
    rw [Gate.hadamard_apply, Gate.hadamard_apply]
    cases x 0 <;> cases y 0 <;> simp
  have hstar_Hσ : star Hσ = place (wire1 (σ 2)) Gate.hadamard * h2 := by
    simp only [Hσ, h2, star_mul, place_star, hstar_H]
  calc
    Hσ * (wirePermGate σ * Gate.toffoli * star (wirePermGate σ)) * star Hσ
        = h2 * ((wirePermGate σ * h2 * star (wirePermGate σ)) *
            (wirePermGate σ * Gate.toffoli * star (wirePermGate σ)) *
            (wirePermGate σ * h2 * star (wirePermGate σ))) * h2 := by
              rw [hstar_Hσ, hconj_h2]; dsimp only [Hσ, h2]; simp only [mul_assoc]
    _ = h2 * (wirePermGate σ * (h2 * Gate.toffoli * h2) * star (wirePermGate σ)) * h2 := by
          simp only [mul_assoc, ← mul_assoc (star (wirePermGate σ)), hunit, one_mul]
    _ = h2 * (h2 * Gate.toffoli * h2) * h2 := by rw [hccz]
    _ = (h2 * h2) * Gate.toffoli * (h2 * h2) := by simp only [mul_assoc]
    _ = Gate.toffoli := by rw [hh2, one_mul, mul_one]

/-- Exact error preservation for `Gate.toffoli` under any `PruningEquiv` transformation
(Algorithm 1, `main.tex:1074, 1081`). -/
theorem errorEquiv_toffoli_of_pruningEquiv {N : ℕ} {S₁ S₂ : CircuitStructure N}
    (h : PruningEquiv S₁ S₂) : ErrorEquiv {Gate.toffoli} S₁ S₂ := by
  have hstep : ∀ {A B : CircuitStructure N}, PruningStep A B →
      ∀ ε, ApproxRealizableByStructure A Gate.toffoli ε →
        ApproxRealizableByStructure B Gate.toffoli ε := by
    intro A B hs ε ⟨θ, hθ⟩
    cases hs with
    | rearrange σ _ =>
      let Hσ : Gate 3 := place (wire1 (2 : Fin 3)) Gate.hadamard *
        place (wire1 (σ 2)) Gate.hadamard
      have hL1 : ∃ L₁, Hσ = layerGate L₁ := by
        rw [show Hσ = layerGate (fun r => if r = 2 then Gate.hadamard else 1) *
            layerGate (fun r => if r = σ 2 then Gate.hadamard else 1) by
          simp only [Hσ, place_wire1_eq_layerGate]]
        exact ⟨_, layerGate_mul _ _⟩
      obtain ⟨L₁, hL₁⟩ := hL1
      have hL₂ : star Hσ = layerGate (fun q => star (L₁ q)) := by rw [hL₁, layerGate_star]
      have hconj := wirePermGate_conj_structureGate σ A θ
      obtain ⟨θ1, hθ1⟩ := structureGate_mul_left (rearrangeStructure σ A)
        (fun i q => θ i (σ.symm q)) L₁
      obtain ⟨θ2, hθ2⟩ := structureGate_mul_right (rearrangeStructure σ A) θ1
        (fun q => star (L₁ q))
      refine ⟨θ2, ?_⟩
      rw [← hθ2, ← hθ1, ← hL₁, ← hL₂, ← hconj, ← wirePermGate_conj_toffoli σ]
      rw [circuitError_mul_right, circuitError_mul_left, circuitError_mul_right,
        circuitError_mul_left]
      exact hθ
    | reverse _ =>
      obtain ⟨θ', hθ'⟩ := exists_star_structureGate A θ
      refine ⟨θ', ?_⟩
      rw [← hθ', ← star_toffoli_eq_self, circuitError_star]
      exact hθ
  have hdir : ∀ {A B : CircuitStructure N}, PruningEquiv A B →
      ∀ ε, ApproxRealizableByStructure A Gate.toffoli ε →
        ApproxRealizableByStructure B Gate.toffoli ε := by
    intro A B heq ε hA
    rcases (pruningEquiv_iff_orbit A B).mp heq with ⟨⟨σ, a⟩, rfl⟩
    rcases z2_eq_one_or_rev a with rfl | rfl
    · rw [smul_one_right]; exact hstep (PruningStep.rearrange σ A) ε hA
    · rw [smul_rev_right]
      exact hstep (PruningStep.rearrange σ _) ε (hstep (PruningStep.reverse A) ε hA)
  intro ε
  constructor
  · intro h1 U hU; rcases Set.mem_singleton_iff.mp hU with rfl; exact hdir h ε (h1 _ rfl)
  · intro h2 U hU; rcases Set.mem_singleton_iff.mp hU with rfl
    exact hdir (Relation.EqvGen.symm _ _ h) ε (h2 _ rfl)

/-- Numerical equivalence for `{Gate.toffoli}` under `PruningEquiv` (`main.tex:1074, 1081`). -/
theorem numericallyEquiv_toffoli_of_pruningEquiv {N : ℕ} {S₁ S₂ : CircuitStructure N}
    (h : PruningEquiv S₁ S₂) : NumericallyEquiv {Gate.toffoli} S₁ S₂ := by
  have hstep : ∀ {A B : CircuitStructure N}, PruningStep A B →
      RealizableByStructure A Gate.toffoli → RealizableByStructure B Gate.toffoli := by
    intro A B hs ⟨θ, hθ⟩
    cases hs with
    | rearrange σ _ =>
      let Hσ : Gate 3 := place (wire1 (2 : Fin 3)) Gate.hadamard *
        place (wire1 (σ 2)) Gate.hadamard
      have hL1 : ∃ L₁, Hσ = layerGate L₁ := by
        rw [show Hσ = layerGate (fun r => if r = 2 then Gate.hadamard else 1) *
            layerGate (fun r => if r = σ 2 then Gate.hadamard else 1) by
          simp only [Hσ, place_wire1_eq_layerGate]]
        exact ⟨_, layerGate_mul _ _⟩
      obtain ⟨L₁, hL₁⟩ := hL1
      have hL₂ : star Hσ = layerGate (fun q => star (L₁ q)) := by rw [hL₁, layerGate_star]
      obtain ⟨θ1, hθ1⟩ := structureGate_mul_left (rearrangeStructure σ A)
        (fun i q => θ i (σ.symm q)) L₁
      obtain ⟨θ2, hθ2⟩ := structureGate_mul_right (rearrangeStructure σ A) θ1
        (fun q => star (L₁ q))
      refine ⟨θ2, ?_⟩
      rw [← hθ2, ← hθ1, ← hL₁, ← hL₂, ← wirePermGate_conj_structureGate σ A θ, hθ]
      exact wirePermGate_conj_toffoli σ
    | reverse _ =>
      obtain ⟨θ', hθ'⟩ := exists_star_structureGate A θ
      exact ⟨θ', by rw [← hθ', hθ, star_toffoli_eq_self]⟩
  have hdir : ∀ {A B : CircuitStructure N}, PruningEquiv A B →
      RealizableByStructure A Gate.toffoli → RealizableByStructure B Gate.toffoli := by
    intro A B heq hA
    rcases (pruningEquiv_iff_orbit A B).mp heq with ⟨⟨σ, a⟩, rfl⟩
    rcases z2_eq_one_or_rev a with rfl | rfl
    · rw [smul_one_right]; exact hstep (PruningStep.rearrange σ A) hA
    · rw [smul_rev_right]
      exact hstep (PruningStep.rearrange σ _) (hstep (PruningStep.reverse A) hA)
  constructor
  · intro h1 U hU; rcases Set.mem_singleton_iff.mp hU with rfl; exact hdir h (h1 _ rfl)
  · intro h2 U hU; rcases Set.mem_singleton_iff.mp hU with rfl
    exact hdir (Relation.EqvGen.symm _ _ h) (h2 _ rfl)

/-- The target set `SU(8)` of 3-qubit gates with determinant `1` (`main.tex:1074`). -/
def targetSU8 : Set (Gate 3) := {U : Gate 3 | (U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ).det = 1}

private lemma mem_targetSU8_star {U : Gate 3} (hU : U ∈ targetSU8) : star U ∈ targetSU8 := by
  change (U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)ᴴ.det = 1
  rw [Matrix.det_conjTranspose, hU, star_one]

private lemma mem_targetSU8_conj {U : Gate 3} (σ : Equiv.Perm (Fin 3)) (hU : U ∈ targetSU8) :
    star (wirePermGate σ) * U * wirePermGate σ ∈ targetSU8 := by
  change (star (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
    (U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
    (wirePermGate σ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)).det = 1
  rw [Matrix.det_mul, Matrix.det_mul, hU, mul_one, mul_comm, ← Matrix.det_mul,
    mem_unitaryGroup_iff.mp (wirePermGate σ).2, Matrix.det_one]

/-- Exact error equivalence for `SU(8)` under `PruningEquiv` (Algorithm 2,
`main.tex:1074, 1081`). -/
theorem errorEquiv_su8_of_pruningEquiv {N : ℕ} {S₁ S₂ : CircuitStructure N}
    (h : PruningEquiv S₁ S₂) : ErrorEquiv targetSU8 S₁ S₂ := by
  have hdir : ∀ {A B : CircuitStructure N}, PruningEquiv A B →
      ∀ ε, (∀ U ∈ targetSU8, ApproxRealizableByStructure A U ε) →
        (∀ U ∈ targetSU8, ApproxRealizableByStructure B U ε) := by
    intro A B heq ε hA U hU
    rcases (pruningEquiv_iff_orbit A B).mp heq with ⟨⟨σ, a⟩, rfl⟩
    rcases z2_eq_one_or_rev a with rfl | rfl
    · rw [smul_one_right]
      obtain ⟨θ, hθ⟩ := hA (star (wirePermGate σ) * U * wirePermGate σ) (mem_targetSU8_conj σ hU)
      refine ⟨fun i q => θ i (σ.symm q), ?_⟩
      rw [← wirePermGate_conj_structureGate σ A θ]
      have hUeq : U = wirePermGate σ * (star (wirePermGate σ) * U * wirePermGate σ) *
          star (wirePermGate σ) := by
        have h1 : wirePermGate σ * star (wirePermGate σ) = 1 :=
          Subtype.ext (mem_unitaryGroup_iff.mp (wirePermGate σ).2)
        simp only [mul_assoc, ← mul_assoc (wirePermGate σ), h1, one_mul, mul_one]
      conv_lhs => rw [hUeq]
      rw [circuitError_mul_right, circuitError_mul_left]
      exact hθ
    · rw [smul_rev_right]
      let V : Gate 3 := star (star (wirePermGate σ) * U * wirePermGate σ)
      have hV : V ∈ targetSU8 := mem_targetSU8_star (mem_targetSU8_conj σ hU)
      obtain ⟨θ, hθ⟩ := hA V hV
      obtain ⟨θ', hθ'⟩ := exists_star_structureGate A θ
      refine ⟨fun i q => θ' i (σ.symm q), ?_⟩
      rw [← wirePermGate_conj_structureGate σ (reverseStructure A) θ', ← hθ']
      have hUeq : U = wirePermGate σ * star V * star (wirePermGate σ) := by
        dsimp only [V]; rw [star_star]
        have h1 : wirePermGate σ * star (wirePermGate σ) = 1 :=
          Subtype.ext (mem_unitaryGroup_iff.mp (wirePermGate σ).2)
        simp only [mul_assoc, ← mul_assoc (wirePermGate σ), h1, one_mul, mul_one]
      conv_lhs => rw [hUeq]
      rw [circuitError_mul_right, circuitError_mul_left, circuitError_star]
      exact hθ
  intro ε
  exact ⟨hdir h ε, hdir (Relation.EqvGen.symm _ _ h) ε⟩

/-- Numerical equivalence for `SU(8)` under `PruningEquiv` (`main.tex:1074, 1081`). -/
theorem numericallyEquiv_su8_of_pruningEquiv {N : ℕ} {S₁ S₂ : CircuitStructure N}
    (h : PruningEquiv S₁ S₂) : NumericallyEquiv targetSU8 S₁ S₂ := by
  have hdir : ∀ {A B : CircuitStructure N}, PruningEquiv A B →
      (∀ U ∈ targetSU8, RealizableByStructure A U) →
      (∀ U ∈ targetSU8, RealizableByStructure B U) := by
    intro A B heq hA U hU
    rcases (pruningEquiv_iff_orbit A B).mp heq with ⟨⟨σ, a⟩, rfl⟩
    rcases z2_eq_one_or_rev a with rfl | rfl
    · rw [smul_one_right]
      obtain ⟨θ, hθ⟩ := hA (star (wirePermGate σ) * U * wirePermGate σ) (mem_targetSU8_conj σ hU)
      refine ⟨fun i q => θ i (σ.symm q), ?_⟩
      rw [← wirePermGate_conj_structureGate σ A θ, hθ]
      have h1 : wirePermGate σ * star (wirePermGate σ) = 1 :=
        Subtype.ext (mem_unitaryGroup_iff.mp (wirePermGate σ).2)
      simp only [mul_assoc, ← mul_assoc (wirePermGate σ), h1, one_mul, mul_one]
    · rw [smul_rev_right]
      let V : Gate 3 := star (star (wirePermGate σ) * U * wirePermGate σ)
      obtain ⟨θ, hθ⟩ := hA V (mem_targetSU8_star (mem_targetSU8_conj σ hU))
      obtain ⟨θ', hθ'⟩ := exists_star_structureGate A θ
      refine ⟨fun i q => θ' i (σ.symm q), ?_⟩
      rw [← wirePermGate_conj_structureGate σ (reverseStructure A) θ', ← hθ', hθ]
      dsimp only [V]; rw [star_star]
      have h1 : wirePermGate σ * star (wirePermGate σ) = 1 :=
        Subtype.ext (mem_unitaryGroup_iff.mp (wirePermGate σ).2)
      simp only [mul_assoc, ← mul_assoc (wirePermGate σ), h1, one_mul, mul_one]
  exact ⟨hdir h, hdir (Relation.EqvGen.symm _ _ h)⟩

attribute [nolint defsWithUnderscore] circuitError instDecidableEqQubitPair3
  instFintypeQubitPair3 QubitPair3.wires CircuitStructure layerGate structureGate
  RealizableByStructure ApproxRealizableByStructure NumericallyEquiv ErrorEquiv rearrangePair
  rearrangeStructure reverseStructure PruningEquiv PruningGroup z2Rev pruningAct
  instMulActionPruningGroup pruningClosure prunedSpaceCard wirePermGate targetSU8

end Papers.arxiv_2412_14828
