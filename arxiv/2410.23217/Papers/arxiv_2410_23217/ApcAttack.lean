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

public import Papers.arxiv_2410_23217.Gates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposed Attack 3 — Alternate Phase Change (APC) (`arXiv:2410.23217`, §II.C)

This module formalizes the Alternate Phase Change (APC) crosstalk attack of Bhaskar Gaur and
Himanshu Thapliyal, *Crosstalk Attack Resilient RNS Quantum Addition* (`arXiv:2410.23217`,
Section II.C, Figure 1(d), and Equations (4)–(5) `\label{equation:APC1}`,
`main.tex:98-110, 178-183, 217-228`).

Because Figure 1(d) (`\attackAPC` / `\attackAPCtwo`, `main.tex:98-110`) labels the controlled
gates `R_Y(π)` and `R_Z(π)` while the prose (`main.tex:218`) refers to Controlled-`Y` (`CY`) and
Controlled-`Z` (`CZ`), we formalize **both** circuits faithfully:

1. **Diagram-literal rotation APC (`apcRotCircuit`)**: odd slices apply
   `[cnot01, cry10 π, crz01 π]` and even slices apply `[cnot10, cry01 π, crz10 π]`. We prove
   `Circuit.matrix apcRotEvenLayer * Circuit.matrix apcRotOddLayer = 1` (exact period `2`), give
   the closed-form output state for all `x : Bool` and `n : ℕ`, and prove that every slice is
   unentangled (`entanglementEntropy = 0`, explaining the `4.805e-16` / `2.73e-15` floating-point
   values reported at `main.tex:218` as numerical rounding noise around zero).
2. **Prose-literal Pauli APC (`apcPauliCircuit`)**: odd slices apply `[cnot01, cy10, cz01]` and
   even slices apply `[cnot10, cy01, cz10]`. We prove that `apcPauliEvenLayer ∘ apcPauliOddLayer`
   is the diagonal unitary `diag(1, -1, -i, -i)` of exact order `4` (period `8` across slices),
   give the exact closed-form state for all `x : Bool` and `n : ℕ`, prove that slice `n = 1` for
   `x = false` matches Equation (4) at `k = 1`, and compute the exact entanglement entropy (`0`
   for `n % 4 ∈ {0, 1}`, and `Real.log 2` for `n % 4 ∈ {2, 3}`).
3. **Refutation of Equations (4)–(5) and the entanglement-entropy claim** (`main.tex:218-228`):
   under **both** circuit interpretations, **both** inputs `x ∈ {false, true}`, **both**
   endiannesses, and **even up to arbitrary global phase `c : ℂ`**, Equations (4) and (5) fail to
   match the APC circuit. Independently of gate conventions, Equation (5) is maximally entangled
   (`entanglementEntropy = Real.log 2 > 2.73e-15`) for every even `j = 2n` (`n ≥ 1`), directly
   contradicting the `4.805e-16` / `2.73e-15` range stated at `main.tex:218`.

## Main definitions

* `Papers.arxiv_2410_23217.apcRotCircuit`, `apcPauliCircuit`: diagram-literal and prose-literal
  `n`-slice APC circuits from Figure 1(d) and Section II.C.
* `Papers.arxiv_2410_23217.apcEq4State`, `apcEq5State` (and big-endian `apcEq4StateBE`,
  `apcEq5StateBE`): literal right-hand sides of Equations (4) and (5).

## Main results

* `Papers.arxiv_2410_23217.apcRot_even_mul_odd`, `apcRot_entanglementEntropy_eq_zero`: exact
  period-`2` cancellation and zero entanglement entropy of the diagram-literal APC circuit.
* `Papers.arxiv_2410_23217.apcPauli_period_eight`, `apcPauli_step1_eq_eq4`,
  `apcPauli_entanglementEntropy`: exact period-`8` closed form and entropy of the Pauli APC
  circuit.
* `Papers.arxiv_2410_23217.apcRot_not_eq_eq4_up_to_phase`, `apcRot_not_eq_eq5_up_to_phase`,
  `apcPauli_not_eq_eq5_up_to_phase`, `apcPauli_not_eq_eq4_step3_up_to_phase`: complete
  refutations of Equations (4)–(5) under both circuit interpretations and both endiannesses.
* `Papers.arxiv_2410_23217.apcEq5_entanglementEntropy_eq_log_two`,
  `apcEq5_entanglementEntropy_gt_claimed`: intrinsic proof that Equation (5) is maximally
  entangled (`Real.log 2 > 2.73e-15`) for every even `j = 2n`.
-/

public section

namespace Papers.arxiv_2410_23217

open Cslib.Quantum

/-! ### 1. Diagram-literal APC circuit (`R_Y(π)`, `R_Z(π)`), Figure 1(d) -/

/-- Odd slice (`n = 1, 3, 5, …`) of the diagram-literal APC circuit (`main.tex:98-110`):
`CNOT(0 → 1)`, `CR_Y(π)(1 → 0)`, `CR_Z(π)(0 → 1)`. -/
noncomputable def apcRotOddLayer : Circuit 2 :=
  [cnot01, cry10 Real.pi, crz01 Real.pi]

/-- Even slice (`n = 2, 4, 6, …`) of the diagram-literal APC circuit (`main.tex:98-110`):
`CNOT(1 → 0)`, `CR_Y(π)(0 → 1)`, `CR_Z(π)(1 → 0)`. -/
noncomputable def apcRotEvenLayer : Circuit 2 :=
  [cnot10, cry01 Real.pi, crz10 Real.pi]

/-- Diagram-literal `n`-slice APC circuit (`main.tex:98-110`, Figure 1(d)): `H ⊗ H` followed by
alternating odd (`apcRotOddLayer`) and even (`apcRotEvenLayer`) slices. -/
noncomputable def apcRotCircuit : ℕ → Circuit 2
  | 0 => [h0, h1]
  | n + 1 => apcRotCircuit n ++ if (n + 1) % 2 = 1 then apcRotOddLayer else apcRotEvenLayer

/-- Exact amplitude action of `apcRotOddLayer` on any two-qubit state `ψ`. -/
theorem eval_apcRotOddLayer_ofLp (ψ : Qubits 2) (a b : Bool) :
    (Circuit.eval apcRotOddLayer ψ).ofLp (bitPair a b) =
      match a, b with
      | false, false => ψ.ofLp (bitPair false false)
      | true, false => -Complex.I * ψ.ofLp (bitPair true true)
      | false, true => -ψ.ofLp (bitPair true false)
      | true, true => Complex.I * ψ.ofLp (bitPair false true) := by
  rw [apcRotOddLayer, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_crz01_pi_ofLp, eval_cry10_pi_ofLp]
  cases a <;> cases b <;> simp [eval_cnot01_ofLp]

/-- Exact amplitude action of `apcRotEvenLayer` on any two-qubit state `ψ`. -/
theorem eval_apcRotEvenLayer_ofLp (ψ : Qubits 2) (a b : Bool) :
    (Circuit.eval apcRotEvenLayer ψ).ofLp (bitPair a b) =
      match a, b with
      | false, false => ψ.ofLp (bitPair false false)
      | true, false => -ψ.ofLp (bitPair false true)
      | false, true => -Complex.I * ψ.ofLp (bitPair true true)
      | true, true => Complex.I * ψ.ofLp (bitPair true false) := by
  rw [apcRotEvenLayer, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_crz10_pi_ofLp, eval_cry01_pi_ofLp]
  cases a <;> cases b <;> simp [eval_cnot10_ofLp]

/-- The even rotation slice is the exact inverse of the odd rotation slice on every two-qubit
state. -/
theorem eval_apcRotEven_odd (ψ : Qubits 2) :
    Circuit.eval apcRotEvenLayer (Circuit.eval apcRotOddLayer ψ) = ψ := by
  apply qubits2_ext
  intro a b
  rw [eval_apcRotEvenLayer_ofLp]
  cases a <;> cases b <;> simp [eval_apcRotOddLayer_ofLp, ← mul_assoc]

/-- Exact unitary cancellation: `matrix apcRotEvenLayer * matrix apcRotOddLayer = 1` (period `2`
across slices). -/
theorem apcRot_even_mul_odd :
    Circuit.matrix apcRotEvenLayer * Circuit.matrix apcRotOddLayer = 1 := by
  apply unitary_eq_one_of_eval_eq_id
  intro ψ
  rw [unitaryEquiv_mul]
  exact eval_apcRotEven_odd ψ

/-- Exact period-`2` closed form of `apcRotCircuit n` for every `x : Bool` and `n : ℕ`. -/
theorem apcRot_run_ofLp (x : Bool) (n : ℕ) (a b : Bool) :
    ((apcRotCircuit n).run (bitPair true x)).ofLp (bitPair a b) =
      if n % 2 = 0 then
        ((if a then (-1 : ℂ) else 1) * (if b && x then (-1 : ℂ) else 1)) / 2
      else
        match x, a, b with
        | false, false, false => 1 / 2
        | false, true, false => Complex.I / 2
        | false, false, true => 1 / 2
        | false, true, true => Complex.I / 2
        | true, false, false => 1 / 2
        | true, true, false => -Complex.I / 2
        | true, false, true => 1 / 2
        | true, true, true => -Complex.I / 2 := by
  induction n generalizing a b with
  | zero =>
    rw [circuit_run_bitPair, apcRotCircuit, eval_h0_h1_ketPair]
    cases a <;> cases b <;> cases x <;> simp
  | succ k ih =>
    rw [circuit_run_bitPair, apcRotCircuit, Circuit.eval_append, ← circuit_run_bitPair]
    by_cases hk : (k + 1) % 2 = 1
    · have hk0 : k % 2 = 0 := by omega
      simp only [hk, ↓reduceIte]
      rw [eval_apcRotOddLayer_ofLp]
      cases x <;> cases a <;> cases b <;> simp [ih, hk0] <;> ring
    · have hk1 : k % 2 ≠ 0 := by omega
      have h0 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ↓reduceIte]
      simp only [h0, ↓reduceIte]
      rw [eval_apcRotEvenLayer_ofLp]
      cases x <;> cases a <;> cases b <;>
        simp [ih, hk1, mul_div_assoc'] <;> ring

/-- Every basis amplitude of `apcRotCircuit n` has modulus `1 / 2` with phase in
`{0, π / 2, π, 3 π / 2}`. -/
theorem apcRot_amplitudes_quarter_phases (x : Bool) (n : ℕ) (a b : Bool) :
    ((apcRotCircuit n).run (bitPair true x)).ofLp (bitPair a b) = 1 / 2 ∨
    ((apcRotCircuit n).run (bitPair true x)).ofLp (bitPair a b) = -(1 / 2) ∨
    ((apcRotCircuit n).run (bitPair true x)).ofLp (bitPair a b) = Complex.I / 2 ∨
    ((apcRotCircuit n).run (bitPair true x)).ofLp (bitPair a b) = -Complex.I / 2 := by
  rw [apcRot_run_ofLp]
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    cases x <;> cases a <;> cases b <;> simp [neg_div]
  · simp only [hn, ↓reduceIte]
    cases x <;> cases a <;> cases b <;> simp

/-- Every state of the diagram-literal APC circuit (`R_Y(π)`, `R_Z(π)`) is separable and has
exact von Neumann entanglement entropy `0` (explaining the floating-point values `4.805e-16` and
`2.73e-15` in `main.tex:218` as IEEE-754 rounding noise around zero). -/
theorem apcRot_entanglementEntropy_eq_zero (x : Bool) (n : ℕ) :
    entanglementEntropy ((apcRotCircuit n).run (bitPair true x)) = 0 := by
  apply entanglementEntropy_eq_zero_of_idempotent
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [reducedDensity_apply, apcRot_run_ofLp]
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    cases x <;> cases u <;> cases v <;> simp <;> ring
  · simp only [hn, ↓reduceIte]
    cases x <;> cases u <;> cases v <;> (apply Complex.ext <;> norm_num [Complex.star_def])

/-! ### 2. Prose-literal Pauli APC circuit (`CY`, `CZ`), Section II.C -/

/-- Odd slice (`n = 1, 3, 5, …`) of the prose-literal Pauli APC circuit (`main.tex:218`):
`CNOT(0 → 1)`, `CY(1 → 0)`, `CZ(0 → 1)`. -/
noncomputable def apcPauliOddLayer : Circuit 2 :=
  [cnot01, cy10, cz01]

/-- Even slice (`n = 2, 4, 6, …`) of the prose-literal Pauli APC circuit (`main.tex:218`):
`CNOT(1 → 0)`, `CY(0 → 1)`, `CZ(1 → 0)`. -/
noncomputable def apcPauliEvenLayer : Circuit 2 :=
  [cnot10, cy01, cz10]

/-- Prose-literal `n`-slice Pauli APC circuit (`main.tex:218`): `H ⊗ H` followed by alternating
`apcPauliOddLayer` and `apcPauliEvenLayer`. -/
noncomputable def apcPauliCircuit : ℕ → Circuit 2
  | 0 => [h0, h1]
  | n + 1 => apcPauliCircuit n ++ if (n + 1) % 2 = 1 then apcPauliOddLayer else apcPauliEvenLayer

/-- Exact amplitude action of `apcPauliOddLayer` on any two-qubit state `ψ`. -/
theorem eval_apcPauliOddLayer_ofLp (ψ : Qubits 2) (a b : Bool) :
    (Circuit.eval apcPauliOddLayer ψ).ofLp (bitPair a b) =
      match a, b with
      | false, false => ψ.ofLp (bitPair false false)
      | true, false => ψ.ofLp (bitPair true true)
      | false, true => -Complex.I * ψ.ofLp (bitPair true false)
      | true, true => -Complex.I * ψ.ofLp (bitPair false true) := by
  rw [apcPauliOddLayer, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_cz01_ofLp, eval_cy10_ofLp]
  cases a <;> cases b <;> simp [eval_cnot01_ofLp]

/-- Exact amplitude action of `apcPauliEvenLayer` on any two-qubit state `ψ`. -/
theorem eval_apcPauliEvenLayer_ofLp (ψ : Qubits 2) (a b : Bool) :
    (Circuit.eval apcPauliEvenLayer ψ).ofLp (bitPair a b) =
      match a, b with
      | false, false => ψ.ofLp (bitPair false false)
      | true, false => -Complex.I * ψ.ofLp (bitPair false true)
      | false, true => ψ.ofLp (bitPair true true)
      | true, true => -Complex.I * ψ.ofLp (bitPair true false) := by
  rw [apcPauliEvenLayer, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    eval_cz10_ofLp, eval_cy01_ofLp]
  cases a <;> cases b <;> simp [eval_cnot10_ofLp]

/-- One odd–even pair `apcPauliEvenLayer ∘ apcPauliOddLayer` acts as the diagonal phase unitary
`diag(1, -1, -i, -i)` in the `(00, 10, 01, 11)` wire basis. -/
theorem eval_apcPauliEven_odd_ofLp (ψ : Qubits 2) (a b : Bool) :
    (Circuit.eval apcPauliEvenLayer (Circuit.eval apcPauliOddLayer ψ)).ofLp (bitPair a b) =
      (match a, b with
      | false, false => (1 : ℂ)
      | true, false => -1
      | false, true => -Complex.I
      | true, true => -Complex.I) * ψ.ofLp (bitPair a b) := by
  rw [eval_apcPauliEvenLayer_ofLp]
  cases a <;> cases b <;> simp [eval_apcPauliOddLayer_ofLp, ← mul_assoc]

/-- Exact unitary order `4` of one odd–even Pauli APC block (period `8` across slices):
`(matrix apcPauliEvenLayer * matrix apcPauliOddLayer)^4 = 1`. -/
theorem apcPauli_period_eight :
    (Circuit.matrix apcPauliEvenLayer * Circuit.matrix apcPauliOddLayer) ^ 4 = 1 := by
  have hstep (φ : Qubits 2) (a b : Bool) :
      (unitaryEquiv (Circuit.matrix apcPauliEvenLayer * Circuit.matrix apcPauliOddLayer) φ).ofLp
        (bitPair a b) =
        (match a, b with
        | false, false => (1 : ℂ)
        | true, false => -1
        | false, true => -Complex.I
        | true, true => -Complex.I) * φ.ofLp (bitPair a b) := by
    rw [unitaryEquiv_mul]
    exact eval_apcPauliEven_odd_ofLp φ a b
  generalize Circuit.matrix apcPauliEvenLayer * Circuit.matrix apcPauliOddLayer = U at hstep ⊢
  apply unitary_eq_one_of_eval_eq_id
  intro ψ
  apply qubits2_ext
  intro a b
  have hpow : U ^ 4 = U * (U * (U * U)) := by simp [pow_succ, mul_assoc]
  rw [hpow, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul, hstep, hstep, hstep, hstep]
  cases a <;> cases b <;> simp [← mul_assoc]

/-- Exact `8`-periodic closed form of `apcPauliCircuit n` for `x = false` (`|1⟩ ⊗ |0⟩`). -/
theorem apcPauli_run_false_ofLp (n : ℕ) (a b : Bool) :
    ((apcPauliCircuit n).run (bitPair true false)).ofLp (bitPair a b) =
      match n % 8, a, b with
      | 0, false, false => 1 / 2
      | 0, true, false => -(1 / 2)
      | 0, false, true => 1 / 2
      | 0, true, true => -(1 / 2)
      | 1, false, false => 1 / 2
      | 1, true, false => -(1 / 2)
      | 1, false, true => Complex.I / 2
      | 1, true, true => -Complex.I / 2
      | 2, false, false => 1 / 2
      | 2, true, false => 1 / 2
      | 2, false, true => -Complex.I / 2
      | 2, true, true => Complex.I / 2
      | 3, false, false => 1 / 2
      | 3, true, false => Complex.I / 2
      | 3, false, true => -Complex.I / 2
      | 3, true, true => -(1 / 2)
      | 4, false, false => 1 / 2
      | 4, true, false => -(1 / 2)
      | 4, false, true => -(1 / 2)
      | 4, true, true => 1 / 2
      | 5, false, false => 1 / 2
      | 5, true, false => 1 / 2
      | 5, false, true => Complex.I / 2
      | 5, true, true => Complex.I / 2
      | 6, false, false => 1 / 2
      | 6, true, false => 1 / 2
      | 6, false, true => Complex.I / 2
      | 6, true, true => -Complex.I / 2
      | _, false, false => 1 / 2
      | _, true, false => -Complex.I / 2
      | _, false, true => -Complex.I / 2
      | _, true, true => 1 / 2 := by
  induction n generalizing a b with
  | zero =>
    rw [circuit_run_bitPair, apcPauliCircuit, eval_h0_h1_ketPair]
    cases a <;> cases b <;> simp <;> ring
  | succ k ih =>
    rw [circuit_run_bitPair, apcPauliCircuit, Circuit.eval_append, ← circuit_run_bitPair]
    have hmod : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
    rcases hmod with h | h | h | h | h | h | h | h
    · have hp : (k + 1) % 2 = 1 := by omega
      have h' : (k + 1) % 8 = 1 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliOddLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h'] <;> ring
    · have hp : (k + 1) % 2 ≠ 1 := by omega
      have h' : (k + 1) % 8 = 2 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliEvenLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h', mul_div_assoc']; ring
    · have hp : (k + 1) % 2 = 1 := by omega
      have h' : (k + 1) % 8 = 3 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliOddLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h', mul_div_assoc'] <;> ring
    · have hp : (k + 1) % 2 ≠ 1 := by omega
      have h' : (k + 1) % 8 = 4 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliEvenLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h', mul_div_assoc']; ring
    · have hp : (k + 1) % 2 = 1 := by omega
      have h' : (k + 1) % 8 = 5 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliOddLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h'] <;> ring
    · have hp : (k + 1) % 2 ≠ 1 := by omega
      have h' : (k + 1) % 8 = 6 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliEvenLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h', mul_div_assoc']; ring
    · have hp : (k + 1) % 2 = 1 := by omega
      have h' : (k + 1) % 8 = 7 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliOddLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h', mul_div_assoc']; ring
    · have hp : (k + 1) % 2 ≠ 1 := by omega
      have h' : (k + 1) % 8 = 0 := by omega
      simp only [hp, ↓reduceIte]
      rw [eval_apcPauliEvenLayer_ofLp]
      cases a <;> cases b <;> simp [ih, h, h', mul_div_assoc'] <;> ring

/-- Exact `8`-periodic closed form of `apcPauliCircuit n` for `x = true`: it is shifted by `4`
slices relative to `x = false` (`(apcPauliCircuit n).run (1, 1) = (apcPauliCircuit (n + 4)).run
(1, 0)`). -/
theorem apcPauli_run_true_eq_shift (n : ℕ) :
    (apcPauliCircuit n).run (bitPair true true) =
      (apcPauliCircuit (n + 4)).run (bitPair true false) := by
  induction n with
  | zero =>
    apply qubits2_ext
    intro a b
    rw [circuit_run_bitPair, apcPauliCircuit, eval_h0_h1_ketPair, apcPauli_run_false_ofLp]
    cases a <;> cases b <;> simp <;> ring
  | succ k ih =>
    rw [circuit_run_bitPair, circuit_run_bitPair, apcPauliCircuit, apcPauliCircuit,
      Circuit.eval_append, Circuit.eval_append, ← circuit_run_bitPair, ← circuit_run_bitPair]
    have hpar : (k + 4 + 1) % 2 = (k + 1) % 2 := by omega
    rw [hpar, ih]

private theorem reducedDensity_idem_of_table {ψ : Qubits 2} {a b c d : ℂ}
    (hall : ∀ u v, ψ.ofLp (bitPair u v) = match u, v with
      | false, false => a | true, false => b | false, true => c | true, true => d)
    (h1 : (a * star a + c * star c) * (a * star a + c * star c) +
        (a * star b + c * star d) * (b * star a + d * star c) = a * star a + c * star c)
    (h2 : (a * star a + c * star c) * (a * star b + c * star d) +
        (a * star b + c * star d) * (b * star b + d * star d) = a * star b + c * star d)
    (h3 : (b * star a + d * star c) * (a * star a + c * star c) +
        (b * star b + d * star d) * (b * star a + d * star c) = b * star a + d * star c)
    (h4 : (b * star a + d * star c) * (a * star b + c * star d) +
        (b * star b + d * star d) * (b * star b + d * star d) = b * star b + d * star d) :
    entanglementEntropy ψ = 0 := by
  apply entanglementEntropy_eq_zero_of_idempotent
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases u <;> cases v <;> simp only [reducedDensity_apply, hall]
  · exact (add_comm _ _).trans h1
  · exact (add_comm _ _).trans h2
  · exact (add_comm _ _).trans h3
  · exact (add_comm _ _).trans h4

private theorem reducedDensity_half_one_of_table {ψ : Qubits 2} {a b c d : ℂ}
    (hall : ∀ u v, ψ.ofLp (bitPair u v) = match u, v with
      | false, false => a | true, false => b | false, true => c | true, true => d)
    (h1 : a * star a + c * star c = 1 / 2) (h2 : a * star b + c * star d = 0)
    (h3 : b * star a + d * star c = 0) (h4 : b * star b + d * star d = 1 / 2) :
    entanglementEntropy ψ = Real.log 2 := by
  apply entanglementEntropy_eq_log_two_of_half_one
  ext u v
  cases u <;> cases v <;>
    simp only [reducedDensity_apply, hall, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4

private theorem apcPauli_entropy_false_zero {m : ℕ}
    (hm : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 4 ∨ m % 8 = 5) :
    entanglementEntropy ((apcPauliCircuit m).run (bitPair true false)) = 0 := by
  have hreal (s : ℂ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) :
      (1 / 2 * star (1 / 2 : ℂ) + s * star s) * (1 / 2 * star (1 / 2 : ℂ) + s * star s) +
        (1 / 2 * star (-(1 / 2 : ℂ)) + s * star (-s)) *
          (-(1 / 2 : ℂ) * star (1 / 2 : ℂ) + (-s) * star s) =
        1 / 2 * star (1 / 2 : ℂ) + s * star s := by
    rcases hs with rfl | rfl <;> norm_num
  rcases hm with h | h | h | h
  · refine reducedDensity_idem_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> rfl)
      (hreal (1 / 2) (Or.inl rfl)) (by norm_num) (by norm_num) (by norm_num)
  · refine reducedDensity_idem_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> rfl)
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
  · refine reducedDensity_idem_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> simp)
      (hreal (-(1 / 2)) (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num)
  · refine reducedDensity_idem_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> rfl)
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])

private theorem apcPauli_entropy_false_log_two {m : ℕ}
    (hm : m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 6 ∨ m % 8 = 7) :
    entanglementEntropy ((apcPauliCircuit m).run (bitPair true false)) = Real.log 2 := by
  have hnorm (z : ℂ) (hz : z = 1 / 2 ∨ z = -(1 / 2) ∨ z = Complex.I / 2 ∨ z = -Complex.I / 2) :
      z * star z = 1 / 4 := by
    rcases hz with rfl | rfl | rfl | rfl <;> apply Complex.ext <;> norm_num [Complex.star_def]
  have hhalf (u v : ℂ)
      (hu : u = 1 / 2 ∨ u = -(1 / 2) ∨ u = Complex.I / 2 ∨ u = -Complex.I / 2)
      (hv : v = 1 / 2 ∨ v = -(1 / 2) ∨ v = Complex.I / 2 ∨ v = -Complex.I / 2) :
      u * star u + v * star v = 1 / 2 := by
    rw [hnorm u hu, hnorm v hv]; norm_num
  rcases hm with h | h | h | h
  · exact reducedDensity_half_one_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> rfl)
      (hhalf _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (hhalf _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
  · exact reducedDensity_half_one_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> rfl)
      (hhalf _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (hhalf _ _ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)))
  · exact reducedDensity_half_one_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> rfl)
      (hhalf _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (hhalf _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))
  · exact reducedDensity_half_one_of_table
      (fun u v ↦ by rw [apcPauli_run_false_ofLp, h]; cases u <;> cases v <;> rfl)
      (hhalf _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (by apply Complex.ext <;> norm_num [Complex.star_def])
      (hhalf _ _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl))

private theorem apcPauli_entanglementEntropy_false_mod (m : ℕ) :
    entanglementEntropy ((apcPauliCircuit m).run (bitPair true false)) =
      if m % 4 = 0 ∨ m % 4 = 1 then 0 else Real.log 2 := by
  by_cases h4 : m % 4 = 0 ∨ m % 4 = 1
  · simp only [h4, ↓reduceIte]
    exact apcPauli_entropy_false_zero (by omega)
  · simp only [h4, ↓reduceIte]
    exact apcPauli_entropy_false_log_two (by omega)

/-- Exact bipartite von Neumann entanglement entropy of the prose-literal Pauli APC circuit:
`0` on slices `n % 4 ∈ {0, 1}`, and `Real.log 2` (maximally entangled) on slices
`n % 4 ∈ {2, 3}`, for both `x = false` and `x = true`. -/
theorem apcPauli_entanglementEntropy (x : Bool) (n : ℕ) :
    entanglementEntropy ((apcPauliCircuit n).run (bitPair true x)) =
      if n % 4 = 0 ∨ n % 4 = 1 then 0 else Real.log 2 := by
  cases x
  · exact apcPauli_entanglementEntropy_false_mod n
  · rw [apcPauli_run_true_eq_shift, apcPauli_entanglementEntropy_false_mod (n + 4)]
    have h4 : (n + 4) % 4 = n % 4 := by omega
    rw [h4]

/-! ### 3. Literal Equations (4) & (5) (`main.tex:220-228`) and refutations -/

/-- Literal right-hand side of Equation (4) (`main.tex:220-223`) in
Qiskit little-endian ket order `|q₁ q₀⟩` (`ketLE`), for odd `k = 2n + 1`. -/
noncomputable def apcEq4State (k : ℕ) : Qubits 2 :=
  (1 / 2 : ℂ) • ketLE false false +
  ((-Complex.I) ^ (k + 1) / 2) • ketLE false true -
  (Complex.I / 2 * (-1 : ℂ) ^ k) • ketLE true false +
  ((-Complex.I) ^ k / 2) • ketLE true true

/-- Literal right-hand side of Equation (4) (`main.tex:220-223`) in big-endian ket order
`|q₀ q₁⟩` (`ketPair`). -/
noncomputable def apcEq4StateBE (k : ℕ) : Qubits 2 :=
  (1 / 2 : ℂ) • ketPair false false +
  ((-Complex.I) ^ (k + 1) / 2) • ketPair false true -
  (Complex.I / 2 * (-1 : ℂ) ^ k) • ketPair true false +
  ((-Complex.I) ^ k / 2) • ketPair true true

/-- Literal right-hand side of Equation (5) (`main.tex:225-228`) in
Qiskit little-endian ket order `|q₁ q₀⟩` (`ketLE`), for even `j = 2n`. -/
noncomputable def apcEq5State (j : ℕ) : Qubits 2 :=
  (1 / 2 : ℂ) • ketLE false false +
  ((-1 : ℂ) ^ (j + 1) / 2) • ketLE false true -
  (Complex.I ^ j / 2) • ketLE true false -
  ((-Complex.I) ^ j / 2) • ketLE true true

/-- Literal right-hand side of Equation (5) (`main.tex:225-228`) in big-endian ket order
`|q₀ q₁⟩` (`ketPair`). -/
noncomputable def apcEq5StateBE (j : ℕ) : Qubits 2 :=
  (1 / 2 : ℂ) • ketPair false false +
  ((-1 : ℂ) ^ (j + 1) / 2) • ketPair false true -
  (Complex.I ^ j / 2) • ketPair true false -
  ((-Complex.I) ^ j / 2) • ketPair true true

/-- Slice `n = 1` of the prose-literal Pauli APC circuit on `x = false` matches Equation (4) at
`k = 1` in Qiskit little-endian ket order. -/
theorem apcPauli_step1_eq_eq4 :
    (apcPauliCircuit 1).run (bitPair true false) = apcEq4State 1 := by
  apply qubits2_ext
  intro a b
  rw [apcPauli_run_false_ofLp]
  simp only [apcEq4State, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ketLE_ofLp]
  cases a <;> cases b <;> simp [pow_succ]
  ring

private theorem ne_smul_of_amps {ψ φ : Qubits 2} {c : ℂ}
    (h00 : ψ.ofLp (bitPair false false) = 1 / 2)
    (h00' : φ.ofLp (bitPair false false) = 1 / 2)
    {a b : Bool}
    (hne : ψ.ofLp (bitPair a b) ≠ φ.ofLp (bitPair a b)) :
    ψ ≠ c • φ := by
  intro heq
  have h1 := congrArg (fun v : Qubits 2 ↦ v.ofLp (bitPair false false)) heq
  simp only [PiLp.smul_apply, smul_eq_mul, h00, h00'] at h1
  have hc : c = 1 := by
    have : (1 / 2 : ℂ) * (1 - c) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with hhalf | hsub
    · norm_num at hhalf
    · exact (sub_eq_zero.mp hsub).symm
  subst hc
  rw [one_smul] at heq
  exact hne (congrArg (fun v : Qubits 2 ↦ v.ofLp (bitPair a b)) heq)

private theorem apcEq4State_1_tf : (apcEq4State 1).ofLp (bitPair true false) = -(1 / 2) := by
  simp [apcEq4State, ketLE_ofLp, pow_succ]; ring

private theorem apcEq4StateBE_1_ft : (apcEq4StateBE 1).ofLp (bitPair false true) = -(1 / 2) := by
  simp [apcEq4StateBE, ketPair_ofLp, pow_succ]; ring

private theorem apcEq4State_3_tf : (apcEq4State 3).ofLp (bitPair true false) = 1 / 2 := by
  simp [apcEq4State, ketLE_ofLp, pow_succ]

private theorem apcEq4StateBE_3_ft : (apcEq4StateBE 3).ofLp (bitPair false true) = 1 / 2 := by
  simp [apcEq4StateBE, ketPair_ofLp, pow_succ]

private theorem apcEq5State_2_tf : (apcEq5State 2).ofLp (bitPair true false) = -(1 / 2) := by
  simp [apcEq5State, ketLE_ofLp, pow_succ]; ring

private theorem apcEq5State_2_ft : (apcEq5State 2).ofLp (bitPair false true) = 1 / 2 := by
  simp [apcEq5State, ketLE_ofLp, pow_succ]; ring

private theorem apcEq5State_2_tt : (apcEq5State 2).ofLp (bitPair true true) = 1 / 2 := by
  simp [apcEq5State, ketLE_ofLp, pow_succ]; ring

private theorem apcEq5StateBE_2_tf : (apcEq5StateBE 2).ofLp (bitPair true false) = 1 / 2 := by
  simp [apcEq5StateBE, ketPair_ofLp, pow_succ]; ring

private theorem apcEq5StateBE_2_ft : (apcEq5StateBE 2).ofLp (bitPair false true) = -(1 / 2) := by
  simp [apcEq5StateBE, ketPair_ofLp, pow_succ]; ring

/-- **Refutation of Equation (4) under the diagram-literal `R_Y(π)/R_Z(π)` APC circuit**
(`main.tex:98-110, 220-223`): at slice `k = 1`, for every input `x : Bool` and every global phase
`c : ℂ`, `apcRotCircuit 1` disagrees with both `apcEq4State 1` and `apcEq4StateBE 1`. -/
theorem apcRot_not_eq_eq4_up_to_phase (x : Bool) (c : ℂ) :
    (apcRotCircuit 1).run (bitPair true x) ≠ c • apcEq4State 1 ∧
      (apcRotCircuit 1).run (bitPair true x) ≠ c • apcEq4StateBE 1 := by
  have h00 : ((apcRotCircuit 1).run (bitPair true x)).ofLp (bitPair false false) = 1 / 2 := by
    rw [apcRot_run_ofLp]; cases x <;> simp
  refine ⟨ne_smul_of_amps h00 ?_ (a := true) (b := false) ?_,
    ne_smul_of_amps h00 ?_ (a := false) (b := true) ?_⟩
  · simp [apcEq4State, ketLE_ofLp]
  · rw [apcRot_run_ofLp, apcEq4State_1_tf]
    cases x <;> intro h <;> (have hre := congrArg Complex.re h; norm_num at hre)
  · simp [apcEq4StateBE, ketPair_ofLp]
  · rw [apcRot_run_ofLp, apcEq4StateBE_1_ft]
    cases x <;> norm_num

/-- **Refutation of Equation (5) under the diagram-literal `R_Y(π)/R_Z(π)` APC circuit**
(`main.tex:98-110, 225-228`): at slice `j = 2`, for every input `x : Bool` and every global phase
`c : ℂ`, `apcRotCircuit 2` disagrees with both `apcEq5State 2` and `apcEq5StateBE 2`. -/
theorem apcRot_not_eq_eq5_up_to_phase (x : Bool) (c : ℂ) :
    (apcRotCircuit 2).run (bitPair true x) ≠ c • apcEq5State 2 ∧
      (apcRotCircuit 2).run (bitPair true x) ≠ c • apcEq5StateBE 2 := by
  have h00 : ((apcRotCircuit 2).run (bitPair true x)).ofLp (bitPair false false) = 1 / 2 := by
    rw [apcRot_run_ofLp]; cases x <;> simp
  have h00_le : (apcEq5State 2).ofLp (bitPair false false) = 1 / 2 := by
    simp [apcEq5State, ketLE_ofLp]
  have h00_be : (apcEq5StateBE 2).ofLp (bitPair false false) = 1 / 2 := by
    simp [apcEq5StateBE, ketPair_ofLp]
  refine ⟨?_, ne_smul_of_amps h00 h00_be (a := true) (b := false) ?_⟩
  · cases x
    · refine ne_smul_of_amps h00 h00_le (a := true) (b := true) ?_
      rw [apcRot_run_ofLp, apcEq5State_2_tt]
      norm_num
    · refine ne_smul_of_amps h00 h00_le (a := false) (b := true) ?_
      rw [apcRot_run_ofLp, apcEq5State_2_ft]
      norm_num
  · rw [apcRot_run_ofLp, apcEq5StateBE_2_tf]
    cases x <;> norm_num

/-- **Refutation of Equation (5) under the prose-literal `CY/CZ` APC circuit**
(`main.tex:218, 225-228`): at slice `j = 2`, for every input `x : Bool` and every global phase
`c : ℂ`, `apcPauliCircuit 2` disagrees with both `apcEq5State 2` and `apcEq5StateBE 2`. -/
theorem apcPauli_not_eq_eq5_up_to_phase (x : Bool) (c : ℂ) :
    (apcPauliCircuit 2).run (bitPair true x) ≠ c • apcEq5State 2 ∧
      (apcPauliCircuit 2).run (bitPair true x) ≠ c • apcEq5StateBE 2 := by
  have h00 : ((apcPauliCircuit 2).run (bitPair true x)).ofLp (bitPair false false) = 1 / 2 := by
    cases x
    · rw [apcPauli_run_false_ofLp]; simp
    · rw [apcPauli_run_true_eq_shift, apcPauli_run_false_ofLp]; simp
  refine ⟨ne_smul_of_amps h00 ?_ (a := true) (b := false) ?_,
    ne_smul_of_amps h00 ?_ (a := false) (b := true) ?_⟩
  · simp [apcEq5State, ketLE_ofLp]
  · cases x
    · rw [apcPauli_run_false_ofLp, apcEq5State_2_tf]; norm_num
    · rw [apcPauli_run_true_eq_shift, apcPauli_run_false_ofLp, apcEq5State_2_tf]; norm_num
  · simp [apcEq5StateBE, ketPair_ofLp]
  · cases x
    · rw [apcPauli_run_false_ofLp, apcEq5StateBE_2_ft]
      intro h; have hre := congrArg Complex.re h; norm_num at hre
    · rw [apcPauli_run_true_eq_shift, apcPauli_run_false_ofLp, apcEq5StateBE_2_ft]
      intro h; have hre := congrArg Complex.re h; norm_num at hre

/-- **Refutation of Equation (4) at slice `k = 3` under the prose-literal `CY/CZ` APC circuit**
(`main.tex:218, 220-223`): for every input `x : Bool` and every global phase `c : ℂ`,
`apcPauliCircuit 3` disagrees with both `apcEq4State 3` and `apcEq4StateBE 3`. -/
theorem apcPauli_not_eq_eq4_step3_up_to_phase (x : Bool) (c : ℂ) :
    (apcPauliCircuit 3).run (bitPair true x) ≠ c • apcEq4State 3 ∧
      (apcPauliCircuit 3).run (bitPair true x) ≠ c • apcEq4StateBE 3 := by
  have h00 : ((apcPauliCircuit 3).run (bitPair true x)).ofLp (bitPair false false) = 1 / 2 := by
    cases x
    · rw [apcPauli_run_false_ofLp]; simp
    · rw [apcPauli_run_true_eq_shift, apcPauli_run_false_ofLp]; simp
  refine ⟨ne_smul_of_amps h00 ?_ (a := true) (b := false) ?_,
    ne_smul_of_amps h00 ?_ (a := false) (b := true) ?_⟩
  · simp [apcEq4State, ketLE_ofLp]
  · cases x
    · rw [apcPauli_run_false_ofLp, apcEq4State_3_tf]
      intro h; have hre := congrArg Complex.re h; norm_num at hre
    · rw [apcPauli_run_true_eq_shift, apcPauli_run_false_ofLp, apcEq4State_3_tf]
      intro h; have hre := congrArg Complex.re h; norm_num at hre
  · simp [apcEq4StateBE, ketPair_ofLp]
  · cases x
    · rw [apcPauli_run_false_ofLp, apcEq4StateBE_3_ft]
      intro h; have hre := congrArg Complex.re h; norm_num at hre
    · rw [apcPauli_run_true_eq_shift, apcPauli_run_false_ofLp, apcEq4StateBE_3_ft]
      intro h; have hre := congrArg Complex.re h; norm_num at hre

/-! ### 4. Intrinsic entanglement entropy of Equations (4) & (5) -/

private theorem neg_I_pow_odd (n : ℕ) :
    (-Complex.I) ^ (2 * n + 1) = if n % 2 = 0 then -Complex.I else Complex.I := by
  have hpow : (-Complex.I) ^ (2 * n + 1) = ((-Complex.I) ^ 2) ^ n * (-Complex.I) := by
    rw [pow_succ, pow_mul]
  have hsq : (-Complex.I) ^ 2 = -1 := by simp [sq]
  rw [hpow, hsq]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte, pow_mul]
    norm_num
  · have hm : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte, pow_add, pow_mul]
    norm_num

private theorem I_pow_even (n : ℕ) :
    Complex.I ^ (2 * n) = if n % 2 = 0 then 1 else -1 := by
  rw [pow_mul, Complex.I_sq]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte, pow_mul]
    norm_num
  · have hm : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte, pow_add, pow_mul]
    norm_num

private theorem neg_I_pow_even (n : ℕ) :
    (-Complex.I) ^ (2 * n) = if n % 2 = 0 then 1 else -1 := by
  have hsq : (-Complex.I) ^ 2 = -1 := by simp [sq]
  rw [pow_mul, hsq]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte, pow_mul]
    norm_num
  · have hm : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte, pow_add, pow_mul]
    norm_num

/-- Every odd-indexed Equation (4) state `apcEq4State (2 * n + 1)` is separable (`S = 0`). -/
theorem apcEq4_entanglementEntropy_eq_zero (n : ℕ) :
    entanglementEntropy (apcEq4State (2 * n + 1)) = 0 := by
  have h1 : (-Complex.I) ^ (2 * n + 1 + 1) = if (n + 1) % 2 = 0 then 1 else -1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, neg_I_pow_even]
  have h2 : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  apply entanglementEntropy_eq_zero_of_idempotent
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [reducedDensity_apply, apcEq4State, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, ketLE_ofLp, h1, h2, neg_I_pow_odd]
  have hI4 : Complex.I ^ 4 = 1 := by norm_num
  by_cases hn : n % 2 = 0
  · have hn1 : (n + 1) % 2 ≠ 0 := by omega
    cases u <;> cases v <;>
      (simp only [hn, hn1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
        false_and, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub, mul_neg, neg_neg,
        star_div₀, star_neg, star_one, Complex.star_def, Complex.conj_I, map_ofNat];
        ring_nf; norm_num [hI4])
  · have hn1 : (n + 1) % 2 = 0 := by omega
    cases u <;> cases v <;>
      (simp only [hn, hn1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
        false_and, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub, mul_neg, neg_neg,
        star_div₀, star_one, Complex.star_def, Complex.conj_I, map_ofNat];
        ring_nf; norm_num [hI4])

/-- Every even-indexed Equation (5) state `apcEq5State (2 * n)` is **maximally entangled**: its
reduced density matrix is `(1 / 2) • I₂` and its exact von Neumann entanglement entropy is
`Real.log 2` (`1` ebit in base `2`). -/
theorem apcEq5_entanglementEntropy_eq_log_two (n : ℕ) :
    entanglementEntropy (apcEq5State (2 * n)) = Real.log 2 := by
  have hneg1 : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  apply entanglementEntropy_eq_log_two_of_half_one
  ext u v
  simp only [reducedDensity_apply, apcEq5State, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, ketLE_ofLp, hneg1, I_pow_even, neg_I_pow_even, Matrix.smul_apply,
    Matrix.one_apply, Complex.real_smul]
  by_cases hn : n % 2 = 0 <;> cases u <;> cases v <;> simp [hn] <;> ring

/-- **Intrinsic entanglement-entropy contradiction of Equation (5)** (`main.tex:218, 225-228`):
for every even `j = 2 * n`, the exact von Neumann entanglement entropy of Equation (5) is
`Real.log 2 > 0.693 > 2.73e-15`, contradicting the `4.805e-16` to `2.73e-15` range reported in
Section II.C (`main.tex:218`) independently of gate conventions. -/
theorem apcEq5_entanglementEntropy_gt_claimed (n : ℕ) :
    (2.73e-15 : ℝ) < entanglementEntropy (apcEq5State (2 * n)) := by
  rw [apcEq5_entanglementEntropy_eq_log_two]
  linarith [Real.log_two_gt_d9]

end Papers.arxiv_2410_23217

end
