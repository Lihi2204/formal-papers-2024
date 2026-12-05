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
import Mathlib.Tactic.NormNum

/-!
# Existing CNOT Attack and Proposed Attack 1 (Alternate CNOT) (`arXiv:2410.23217`, §§I–II.A)

This module formalizes the two computational-basis crosstalk attack circuits of Bhaskar Gaur and
Himanshu Thapliyal, *Crosstalk Attack Resilient RNS Quantum Addition* (`arXiv:2410.23217`):

1. **Existing Crosstalk Attack (CNOT)** (`main.tex:69-74, 164-167, 188-192`, Figure 1(a) and
   Equation (1) `\label{equation:CNOT}`): `n` repeated `CNOT(0 → 1)` gates starting from
   `|1⟩ ⊗ |x⟩` produce `|1⟩ ⊗ |(~)^n x⟩` for every `x : Bool` and `n : ℕ`.
2. **Proposed Attack 1 — Alternate CNOT** (`main.tex:77-82, 169-172, 199-204`, Figure 1(b) and
   Equation (2) `\label{equation:AltCNOT}`):
   - When `x = false` (`|x⟩ = |0⟩`), the circuit of Figure 1(b) matches Equation (2),
     `|(~)^(n-1) 1⟩ ⊗ |(~)^(n-1) 0⟩`, for every `n ≥ 1`, switching both qubits at every layer.
   - When `x = true` (`|x⟩ = |1⟩`), Equation (2) fails already at `n = 1`: Figure 1(b) outputs
     `|00⟩` whereas Equation (2) predicts `|11⟩`, and the actual circuit follows a `6`-periodic
     orbit `(|00⟩, |11⟩, |01⟩, |00⟩, |11⟩, |10⟩)` across slices `n ≥ 1`.

## Main definitions

* `Papers.arxiv_2410_23217.existingAttackCircuit`: Figure 1(a) CNOT chain of depth `n`.
* `Papers.arxiv_2410_23217.altCnotCircuit`: Figure 1(b) Alternate CNOT circuit of `n` slices.
* `Papers.arxiv_2410_23217.altCnotEq2State`: literal right-hand side of Equation (2).

## Main results

* `Papers.arxiv_2410_23217.existingAttack_eq`: exact proof of Equation (1) for all `x` and `n`.
* `Papers.arxiv_2410_23217.altCnot_eq_eq2_of_false`: sharp proof of Equation (2) for `x = false`
  and all `n ≥ 1`.
* `Papers.arxiv_2410_23217.altCnot_not_eq_eq2_of_true`: counterexample to unrestricted
  Equation (2) at `x = true, n = 1`.
* `Papers.arxiv_2410_23217.altCnot_orbit_true`: exact `6`-periodic closed form of Figure 1(b)
  for `x = true` and all `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2410_23217

open Cslib.Quantum

/-! ### Classical reversible gate actions on `ketPair` -/

/-- `x0` flips the top qubit of `ketPair a b`. -/
theorem eval_x0_ketPair (a b : Bool) : x0.eval (ketPair a b) = ketPair (!a) b := by
  apply qubits2_ext
  intro c d
  rw [eval_x0_ofLp, ketPair_ofLp, ketPair_ofLp]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- `x1` flips the bottom qubit of `ketPair a b`. -/
theorem eval_x1_ketPair (a b : Bool) : x1.eval (ketPair a b) = ketPair a (!b) := by
  apply qubits2_ext
  intro c d
  rw [eval_x1_ofLp, ketPair_ofLp, ketPair_ofLp]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- `cnot01` maps `ketPair a b` to `ketPair a (b ^^ a)`. -/
theorem eval_cnot01_ketPair (a b : Bool) : cnot01.eval (ketPair a b) = ketPair a (b ^^ a) := by
  apply qubits2_ext
  intro c d
  rw [eval_cnot01_ofLp, ketPair_ofLp, ketPair_ofLp]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- `cnot10` maps `ketPair a b` to `ketPair (a ^^ b) b`. -/
theorem eval_cnot10_ketPair (a b : Bool) : cnot10.eval (ketPair a b) = ketPair (a ^^ b) b := by
  apply qubits2_ext
  intro c d
  rw [eval_cnot10_ofLp, ketPair_ofLp, ketPair_ofLp]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

private theorem iterate_not_eq (n : ℕ) (b : Bool) :
    Nat.iterate (!·) n b = if n % 2 = 0 then b else !b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1]

/-! ### Existing Crosstalk Attack (CNOT), Figure 1(a) & Equation (1) -/

/-- Existing crosstalk attack circuit (`main.tex:69-74`, Figure 1(a)): `n` consecutive `CNOT(0 → 1)`
gates. -/
noncomputable def existingAttackCircuit (n : ℕ) : Circuit 2 :=
  List.replicate n cnot01

/-- **Equation (1)** (`main.tex:190-192`): running `n` consecutive
`CNOT(0 → 1)` gates on `|1⟩ ⊗ |x⟩` yields `|1⟩ ⊗ |(~)^n x⟩` for every `x : Bool` and `n : ℕ`
(in particular for all `n ≥ 1`). -/
theorem existingAttack_eq (x : Bool) (n : ℕ) :
    (existingAttackCircuit n).run (bitPair true x) = ketPair true (Nat.iterate (!·) n x) := by
  induction n with
  | zero =>
    rw [circuit_run_bitPair, existingAttackCircuit, List.replicate_zero, Circuit.eval_nil]
    rfl
  | succ k ih =>
    rw [circuit_run_bitPair, existingAttackCircuit, List.replicate_succ', Circuit.eval_append,
      ← existingAttackCircuit, ← circuit_run_bitPair, ih, Circuit.eval_cons, Circuit.eval_nil,
      eval_cnot01_ketPair, Function.iterate_succ_apply']
    simp

/-- In the existing CNOT attack, each successive layer flips the target qubit while keeping the
control qubit fixed at `|1⟩` (`main.tex:188`). -/
theorem existingAttack_step (x : Bool) (n : ℕ) :
    (existingAttackCircuit (n + 1)).run (bitPair true x) =
      ketPair true (!(Nat.iterate (!·) n x)) := by
  rw [existingAttack_eq, Function.iterate_succ_apply']

/-- Every state of the existing CNOT attack is a computational basis state and hence has zero
entanglement entropy. -/
theorem existingAttack_entanglementEntropy (x : Bool) (n : ℕ) :
    entanglementEntropy ((existingAttackCircuit n).run (bitPair true x)) = 0 := by
  rw [existingAttack_eq]
  exact entanglementEntropy_ketPair _ _

/-! ### Proposed Attack 1 (Alternate CNOT), Figure 1(b) & Equation (2) -/

/-- Proposed Attack 1 (Alternate CNOT) circuit through slice `n` (`main.tex:77-82`, Figure 1(b)):
slice `n = 1` applies `CNOT(0→1), CNOT(1→0), X₀, CNOT(0→1)`; each subsequent even slice appends
`X₁, CNOT(1→0)` and each subsequent odd slice appends `X₀, CNOT(0→1)`. -/
noncomputable def altCnotCircuit : ℕ → Circuit 2
  | 0 => []
  | 1 => [cnot01, cnot10, x0, cnot01]
  | n + 2 => altCnotCircuit (n + 1) ++ if (n + 2) % 2 = 0 then [x1, cnot10] else [x0, cnot01]

/-- Literal right-hand side of Equation (2) (`main.tex:202-204`):
`|(~)^(n - 1) 1⟩ ⊗ |(~)^(n - 1) x⟩`. -/
noncomputable def altCnotEq2State (x : Bool) (n : ℕ) : Qubits 2 :=
  ketPair (Nat.iterate (!·) (n - 1) true) (Nat.iterate (!·) (n - 1) x)

/-- Exact closed form of Figure 1(b) for `x = false`: odd slices output `|10⟩` and even slices
output `|01⟩`. -/
theorem altCnot_run_false {n : ℕ} (hn : 1 ≤ n) :
    (altCnotCircuit n).run (bitPair true false) =
      if n % 2 = 1 then ketPair true false else ketPair false true := by
  match n with
  | 0 => omega
  | 1 =>
    rw [circuit_run_bitPair, altCnotCircuit]
    simp [eval_cnot01_ketPair, eval_cnot10_ketPair, eval_x0_ketPair]
  | m + 2 =>
    have ih := altCnot_run_false (n := m + 1) (by omega)
    rw [circuit_run_bitPair, altCnotCircuit, Circuit.eval_append, ← circuit_run_bitPair, ih]
    by_cases he : (m + 2) % 2 = 0
    · have ho : (m + 1) % 2 = 1 := by omega
      simp [he, ho, eval_x1_ketPair, eval_cnot10_ketPair]
    · have ho : (m + 1) % 2 ≠ 1 := by omega
      have h1 : (m + 2) % 2 = 1 := by omega
      simp [ho, h1, eval_x0_ketPair, eval_cnot01_ketPair]

/-- **Equation (2) (sharp form, `x = false`)** (`main.tex:202-204`):
when the bottom qubit is initialized to `|0⟩`, Figure 1(b) satisfies Equation (2) for every
`n ≥ 1`. -/
theorem altCnot_eq_eq2_of_false {n : ℕ} (hn : 1 ≤ n) :
    (altCnotCircuit n).run (bitPair true false) = altCnotEq2State false n := by
  rw [altCnot_run_false hn, altCnotEq2State, iterate_not_eq, iterate_not_eq]
  by_cases h : n % 2 = 1
  · have h0 : (n - 1) % 2 = 0 := by omega
    simp [h, h0]
  · have h1 : (n - 1) % 2 ≠ 0 := by omega
    simp [h, h1]

/-- For `x = false`, every step from slice `n` to `n + 1` (`n ≥ 1`) flips **both** qubits
(`main.tex:200`). -/
theorem altCnot_switches_both_qubits_of_false {n : ℕ} (hn : 1 ≤ n) :
    (altCnotCircuit (n + 1)).run (bitPair true false) =
      ketPair (!(Nat.iterate (!·) (n - 1) true)) (!(Nat.iterate (!·) (n - 1) false)) := by
  rw [altCnot_eq_eq2_of_false (by omega), altCnotEq2State]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Exact `6`-periodic orbit of Figure 1(b) when `x = true` (`|x⟩ = |1⟩`) for all `n ≥ 1`:
states cycle through `|00⟩, |11⟩, |01⟩, |00⟩, |11⟩, |10⟩` according to `n % 6`. -/
theorem altCnot_orbit_true {n : ℕ} (hn : 1 ≤ n) :
    (altCnotCircuit n).run (bitPair true true) =
      match n % 6 with
      | 1 => ketPair false false
      | 2 => ketPair true true
      | 3 => ketPair false true
      | 4 => ketPair false false
      | 5 => ketPair true true
      | _ => ketPair true false := by
  match n with
  | 0 => omega
  | 1 =>
    rw [circuit_run_bitPair, altCnotCircuit]
    simp [eval_cnot01_ketPair, eval_cnot10_ketPair, eval_x0_ketPair]
  | m + 2 =>
    have ih := altCnot_orbit_true (n := m + 1) (by omega)
    rw [circuit_run_bitPair, altCnotCircuit, Circuit.eval_append, ← circuit_run_bitPair, ih]
    have hmod : (m + 1) % 6 = 0 ∨ (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 2 ∨
        (m + 1) % 6 = 3 ∨ (m + 1) % 6 = 4 ∨ (m + 1) % 6 = 5 := by omega
    rcases hmod with h | h | h | h | h | h
    · have h2 : (m + 2) % 6 = 1 := by omega
      have hp : m % 2 ≠ 0 := by omega
      simp [h, h2, hp, eval_x0_ketPair, eval_cnot01_ketPair]
    · have h2 : (m + 2) % 6 = 2 := by omega
      have hp : m % 2 = 0 := by omega
      simp [h, h2, hp, eval_x1_ketPair, eval_cnot10_ketPair]
    · have h2 : (m + 2) % 6 = 3 := by omega
      have hp : m % 2 ≠ 0 := by omega
      simp [h, h2, hp, eval_x0_ketPair, eval_cnot01_ketPair]
    · have h2 : (m + 2) % 6 = 4 := by omega
      have hp : m % 2 = 0 := by omega
      simp [h, h2, hp, eval_x1_ketPair, eval_cnot10_ketPair]
    · have h2 : (m + 2) % 6 = 5 := by omega
      have hp : m % 2 ≠ 0 := by omega
      simp [h, h2, hp, eval_x0_ketPair, eval_cnot01_ketPair]
    · have h2 : (m + 2) % 6 = 0 := by omega
      have hp : m % 2 = 0 := by omega
      simp [h, h2, hp, eval_x1_ketPair, eval_cnot10_ketPair]

/-- **Counterexample to unrestricted Equation (2)** (`main.tex:202-204`): at `x = true` (`|1⟩`)
and `n = 1`, Figure 1(b) produces `|00⟩`, whereas Equation (2) evaluates to `|11⟩`. -/
theorem altCnot_not_eq_eq2_of_true :
    (altCnotCircuit 1).run (bitPair true true) = ketPair false false ∧
      (altCnotCircuit 1).run (bitPair true true) ≠ altCnotEq2State true 1 := by
  have h1 : (altCnotCircuit 1).run (bitPair true true) = ketPair false false :=
    altCnot_orbit_true (n := 1) (by omega)
  refine ⟨h1, ?_⟩
  intro heq
  rw [h1, altCnotEq2State] at heq
  have hamp := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp (bitPair false false)) heq
  simp [ketPair_ofLp] at hamp

/-- Every state produced by Figure 1(b) is a computational basis state and hence has zero
entanglement entropy. -/
theorem altCnot_entanglementEntropy (x : Bool) {n : ℕ} (hn : 1 ≤ n) :
    entanglementEntropy ((altCnotCircuit n).run (bitPair true x)) = 0 := by
  cases x
  · rw [altCnot_run_false hn]
    split_ifs <;> exact entanglementEntropy_ketPair _ _
  · rw [altCnot_orbit_true hn]
    split <;> exact entanglementEntropy_ketPair _ _

end Papers.arxiv_2410_23217

end
