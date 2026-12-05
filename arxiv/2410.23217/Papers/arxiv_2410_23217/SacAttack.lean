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
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposed Attack 2 — Superposition Alternate CNOT (SAC) (`arXiv:2410.23217`, §II.B)

This module formalizes the Superposition Alternate CNOT (SAC) crosstalk attack of Bhaskar Gaur
and Himanshu Thapliyal, *Crosstalk Attack Resilient RNS Quantum Addition* (`arXiv:2410.23217`,
Section II.B, Figure 1(c), and Equation (3) `\label{equation:SAC}`, `main.tex:91-96, 174-177,
206-215`).

The circuit initializes `|1⟩` on wire `0` and `|x⟩` on wire `1`, applies `H ⊗ H`, and then
repeats `n` copies of the two-gate layer `[CNOT(0 → 1), CNOT(1 → 0)]`.

## Main definitions

* `Papers.arxiv_2410_23217.sacLayer`: single SAC layer `[cnot01, cnot10]`.
* `Papers.arxiv_2410_23217.sacCircuit`: `n`-layer SAC circuit from Figure 1(c).
* `Papers.arxiv_2410_23217.sacEq3State`: Equation (3) state in Qiskit little-endian ket order
  `|q₁ q₀⟩` (`ketLE`).
* `Papers.arxiv_2410_23217.sacEq3StateBE`: Equation (3) state in big-endian ket order
  `|q₀ q₁⟩` (`ketPair`).

## Main results

* `Papers.arxiv_2410_23217.sacLayer_matrix_pow_three`: `(Circuit.matrix sacLayer) ^ 3 = 1`
  (exact period `3`).
* `Papers.arxiv_2410_23217.sac_eq_eq3_of_false`: exact proof of Equation (3) for `x = false`
  and all `n ≥ 1` under Qiskit little-endian ket ordering.
* `Papers.arxiv_2410_23217.sac_eq_eq3_succ_of_true`: exact closed form for `x = true`
  (shifted by one step in the `3`-cycle), together with `sac_not_eq_eq3_of_true` at `n = 1`.
* `Papers.arxiv_2410_23217.sac_not_eq_eq3_bigEndian`: counterexample showing big-endian ket
  ordering disagrees with Equation (3) at `x = false, n = 2`.
* `Papers.arxiv_2410_23217.sac_amplitudes_phase_zero_or_pi`: all four basis amplitudes equal
  `± 1 / 2` (phases `0` and `π`).
* `Papers.arxiv_2410_23217.sac_entanglementEntropy_eq_zero`: every SAC state is a separable
  product state with zero von Neumann entanglement entropy.
-/

public section

namespace Papers.arxiv_2410_23217

open Cslib.Quantum

/-! ### SAC circuit and layer periodicity -/

/-- One layer of the Superposition Alternate CNOT (SAC) attack (`main.tex:91-96`, Figure 1(c)):
`CNOT(0 → 1)` followed by `CNOT(1 → 0)`. -/
noncomputable def sacLayer : Circuit 2 :=
  [cnot01, cnot10]

/-- The `n`-layer SAC circuit (`main.tex:91-96`, Figure 1(c)): `H ⊗ H` followed by `n` copies of
`sacLayer`. -/
noncomputable def sacCircuit (n : ℕ) : Circuit 2 :=
  [h0, h1] ++ (List.replicate n sacLayer).flatten

/-- Exact amplitude action of a single SAC layer:
`(sacLayer.eval ψ)(a, b) = ψ(a ⊕ b, a)`. -/
theorem eval_sacLayer_ofLp (ψ : Qubits 2) (a b : Bool) :
    (Circuit.eval sacLayer ψ).ofLp (bitPair a b) = ψ.ofLp (bitPair (a ^^ b) a) := by
  rw [sacLayer, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil, eval_cnot10_ofLp,
    eval_cnot01_ofLp]
  cases a <;> cases b <;> rfl

/-- Applying `sacLayer` three times acts as the identity on every two-qubit state. -/
theorem eval_sacLayer_three (ψ : Qubits 2) :
    Circuit.eval sacLayer (Circuit.eval sacLayer (Circuit.eval sacLayer ψ)) = ψ := by
  apply qubits2_ext
  intro a b
  rw [eval_sacLayer_ofLp, eval_sacLayer_ofLp, eval_sacLayer_ofLp]
  cases a <;> cases b <;> rfl

/-- The unitary matrix of one SAC layer has order dividing `3`: `(matrix sacLayer)^3 = 1`. -/
theorem sacLayer_matrix_pow_three : (Circuit.matrix sacLayer) ^ 3 = 1 := by
  apply unitary_eq_one_of_eval_eq_id
  intro ψ
  have hcomp :
      unitaryEquiv ((Circuit.matrix sacLayer) ^ 3) ψ =
        Circuit.eval sacLayer (Circuit.eval sacLayer (Circuit.eval sacLayer ψ)) := by
    simp [Circuit.eval, pow_succ, unitaryEquiv_mul]
  rw [hcomp, eval_sacLayer_three]

/-! ### Equation (3) state and exact closed-form characterization -/

/-- Right-hand side of Equation (3) (`main.tex:209-215`) in Qiskit
little-endian ket ordering `|q₁ q₀⟩` (`ketLE`). -/
noncomputable def sacEq3State (n : ℕ) : Qubits 2 :=
  (1 / 2 : ℂ) • ketLE false false +
  ((-1 : ℂ) ^ (n + 1 + (n + 2) / 3) / 2) • ketLE false true +
  ((-1 : ℂ) ^ (n + (n + 1) / 3) / 2) • ketLE true false +
  ((-1 : ℂ) ^ (n - 1 + n / 3) / 2) • ketLE true true

/-- Right-hand side of Equation (3) (`main.tex:209-215`) in big-endian ket ordering `|q₀ q₁⟩`
(`ketPair`). -/
noncomputable def sacEq3StateBE (n : ℕ) : Qubits 2 :=
  (1 / 2 : ℂ) • ketPair false false +
  ((-1 : ℂ) ^ (n + 1 + (n + 2) / 3) / 2) • ketPair false true +
  ((-1 : ℂ) ^ (n + (n + 1) / 3) / 2) • ketPair true false +
  ((-1 : ℂ) ^ (n - 1 + n / 3) / 2) • ketPair true true

private theorem neg_one_pow_mod_two (k : ℕ) :
    ((-1 : ℂ) ^ k) = if k % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hmod : (2 * m) % 2 = 0 := by omega
    rw [hmod]
    simp only [↓reduceIte, pow_mul]
    norm_num
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte, pow_add, pow_mul]
    norm_num

/-- Amplitudes of `sacEq3State n` in terms of `n % 3` for `n ≥ 1`. -/
theorem sacEq3State_ofLp {n : ℕ} (hn : 1 ≤ n) (a b : Bool) :
    (sacEq3State n).ofLp (bitPair a b) =
      match n % 3, a, b with
      | 1, false, false => 1 / 2
      | 1, true, false => -(1 / 2)
      | 1, false, true => -(1 / 2)
      | 1, true, true => 1 / 2
      | 2, false, false => 1 / 2
      | 2, true, false => 1 / 2
      | 2, false, true => -(1 / 2)
      | 2, true, true => -(1 / 2)
      | _, false, false => 1 / 2
      | _, true, false => -(1 / 2)
      | _, false, true => 1 / 2
      | _, true, true => -(1 / 2) := by
  simp only [sacEq3State, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ketLE_ofLp,
    neg_one_pow_mod_two]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have h1 : (n + 1 + (n + 2) / 3) % 2 = 1 := by omega
    have h2 : (n + (n + 1) / 3) % 2 = 0 := by omega
    have h3 : (n - 1 + n / 3) % 2 = 1 := by omega
    cases a <;> cases b <;> simp [hm, h1, h2, h3] <;> ring
  · have h1 : (n + 1 + (n + 2) / 3) % 2 = 1 := by omega
    have h2 : (n + (n + 1) / 3) % 2 = 1 := by omega
    have h3 : (n - 1 + n / 3) % 2 = 0 := by omega
    cases a <;> cases b <;> simp [hm, h1, h2, h3] <;> ring
  · have h1 : (n + 1 + (n + 2) / 3) % 2 = 0 := by omega
    have h2 : (n + (n + 1) / 3) % 2 = 1 := by omega
    have h3 : (n - 1 + n / 3) % 2 = 1 := by omega
    cases a <;> cases b <;> simp [hm, h1, h2, h3] <;> ring

private theorem sacCircuit_run_succ (x : Bool) (n : ℕ) :
    (sacCircuit (n + 1)).run (bitPair true x) =
      Circuit.eval sacLayer ((sacCircuit n).run (bitPair true x)) := by
  rw [circuit_run_bitPair, sacCircuit, List.replicate_succ', List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc,
    Circuit.eval_append, ← sacCircuit, ← circuit_run_bitPair]

/-- Exact amplitudes of `(sacCircuit n).run (bitPair true false)` for all `n : ℕ`. -/
theorem sac_run_false_ofLp (n : ℕ) (a b : Bool) :
    ((sacCircuit n).run (bitPair true false)).ofLp (bitPair a b) =
      match n % 3, a, b with
      | 1, false, false => 1 / 2
      | 1, true, false => -(1 / 2)
      | 1, false, true => -(1 / 2)
      | 1, true, true => 1 / 2
      | 2, false, false => 1 / 2
      | 2, true, false => 1 / 2
      | 2, false, true => -(1 / 2)
      | 2, true, true => -(1 / 2)
      | _, false, false => 1 / 2
      | _, true, false => -(1 / 2)
      | _, false, true => 1 / 2
      | _, true, true => -(1 / 2) := by
  induction n generalizing a b with
  | zero =>
    rw [circuit_run_bitPair, sacCircuit, List.replicate_zero, List.flatten_nil, List.append_nil,
      eval_h0_h1_ketPair]
    cases a <;> cases b <;> simp <;> ring
  | succ k ih =>
    rw [sacCircuit_run_succ, eval_sacLayer_ofLp, ih]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have hm' : (k + 1) % 3 = 1 := by omega
      cases a <;> cases b <;> simp [hm, hm']
    · have hm' : (k + 1) % 3 = 2 := by omega
      cases a <;> cases b <;> simp [hm, hm']
    · have hm' : (k + 1) % 3 = 0 := by omega
      cases a <;> cases b <;> simp [hm, hm']

/-- **Equation (3) (Qiskit little-endian ket order, `x = false`)** (`main.tex:209-215`): for
every `n ≥ 1`, running `sacCircuit n` on `|1⟩ ⊗ |0⟩` produces
`sacEq3State n` identically. -/
theorem sac_eq_eq3_of_false {n : ℕ} (hn : 1 ≤ n) :
    (sacCircuit n).run (bitPair true false) = sacEq3State n := by
  apply qubits2_ext
  intro a b
  rw [sac_run_false_ofLp, sacEq3State_ofLp hn]

/-- Exact closed form of the SAC attack for `x = true` (`|x⟩ = |1⟩`): for every `n : ℕ`, the
output equals `sacEq3State (n + 1)` (shifted by one step in the `3`-cycle). -/
theorem sac_eq_eq3_succ_of_true (n : ℕ) :
    (sacCircuit n).run (bitPair true true) = sacEq3State (n + 1) := by
  induction n with
  | zero =>
    apply qubits2_ext
    intro a b
    rw [circuit_run_bitPair, sacCircuit, List.replicate_zero, List.flatten_nil, List.append_nil,
      eval_h0_h1_ketPair, sacEq3State_ofLp (by omega)]
    cases a <;> cases b <;> simp <;> ring
  | succ k ih =>
    rw [sacCircuit_run_succ, ih]
    apply qubits2_ext
    intro a b
    rw [eval_sacLayer_ofLp, sacEq3State_ofLp (by omega), sacEq3State_ofLp (by omega)]
    have hmod : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have hm' : (k + 2) % 3 = 1 := by omega
      cases a <;> cases b <;> simp [hm, hm']
    · have hm' : (k + 2) % 3 = 2 := by omega
      cases a <;> cases b <;> simp [hm, hm']
    · have hm' : (k + 2) % 3 = 0 := by omega
      cases a <;> cases b <;> simp [hm, hm']

/-- **Counterexample to unrestricted Equation (3) (`x = true`)** (`main.tex:209-215`): at
`x = true` and `n = 1`, `(sacCircuit 1).run (bitPair true true)` disagrees with `sacEq3State 1`
on the `|01⟩` (`bitPair true false`) amplitude (`+1/2` vs `-1/2`). -/
theorem sac_not_eq_eq3_of_true :
    (sacCircuit 1).run (bitPair true true) ≠ sacEq3State 1 := by
  intro heq
  rw [sac_eq_eq3_succ_of_true] at heq
  have hamp := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp (bitPair true false)) heq
  rw [sacEq3State_ofLp (by omega), sacEq3State_ofLp (by omega)] at hamp
  norm_num at hamp

/-- **Counterexample under big-endian ket order** (`main.tex:209-215`): at `x = false` and `n = 2`,
`(sacCircuit 2).run (bitPair true false)` disagrees with `sacEq3StateBE 2` on the `bitPair true
false` amplitude (`+1/2` vs `-1/2`). -/
theorem sac_not_eq_eq3_bigEndian :
    (sacCircuit 2).run (bitPair true false) ≠ sacEq3StateBE 2 := by
  intro heq
  have hamp := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp (bitPair true false)) heq
  rw [sac_run_false_ofLp] at hamp
  simp only [sacEq3StateBE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ketPair_ofLp] at hamp
  norm_num at hamp

/-- Every basis amplitude of the SAC attack equals `1 / 2` or `-1 / 2` (uniform probability `1 / 4`
with phases alternating between `0` and `π`, `main.tex:207`). -/
theorem sac_amplitudes_phase_zero_or_pi (x : Bool) (n : ℕ) (a b : Bool) :
    ((sacCircuit n).run (bitPair true x)).ofLp (bitPair a b) = 1 / 2 ∨
      ((sacCircuit n).run (bitPair true x)).ofLp (bitPair a b) = -(1 / 2) := by
  cases x
  · rw [sac_run_false_ofLp]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> cases a <;> cases b <;> simp [hm]
  · rw [sac_eq_eq3_succ_of_true, sacEq3State_ofLp (by omega)]
    have hmod : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> cases a <;> cases b <;> simp [hm]

/-- Every state produced by the SAC attack is a separable product state with zero bipartite
von Neumann entanglement entropy. -/
theorem sac_entanglementEntropy_eq_zero (x : Bool) (n : ℕ) :
    entanglementEntropy ((sacCircuit n).run (bitPair true x)) = 0 := by
  apply entanglementEntropy_eq_zero_of_idempotent
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [reducedDensity_apply]
  cases x
  · simp only [sac_run_false_ofLp]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> cases u <;> cases v <;> simp [hm] <;> norm_num
  · simp only [sac_eq_eq3_succ_of_true, sacEq3State_ofLp (Nat.succ_pos n)]
    have hmod : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> cases u <;> cases v <;> simp [hm] <;> norm_num

end Papers.arxiv_2410_23217

end
