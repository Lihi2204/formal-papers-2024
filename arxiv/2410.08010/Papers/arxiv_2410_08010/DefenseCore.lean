module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuo Tan, Hrvoje Kukina, Jakub Szefer,
   "Securing HHL Quantum Algorithm against Quantum Computer Attacks", arXiv:2410.08010,
   https://arxiv.org/abs/2410.08010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08010.QutritModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Defended 5-Qutrit HHL Circuit Core: Parts 2, 7, Normalization, and HEA Invariance

This module defines the 5-qutrit defended HHL circuit components (Parts 2–11 of Fig. 5) from Tan,
Kukina, and Szefer (`arXiv:2410.08010`, Section 6), proves the exact CPTP+POVM execution and all
15 rows of Table 2 (Part 2 `b`-qubit defense), proves all 5 rows of Table 1 (Part 7 `ancilla`
defense) on arbitrary 5-qutrit states, proves full probability normalization over all 243 initial
qutrit configurations, and establishes higher-energy (`|2⟩`) support invariance on clock wires.

## Main definitions

* `Papers.arxiv_2410_08010.cfg5`: 5-qutrit computational configuration constructor
  `(a, na, c0, c1, b)`.
* `Papers.arxiv_2410_08010.part2CNOT_ba`, `part2BEntangle`, `part2Readout`, `part2PostConfig`:
  Part 2 (`b`-qubit defense) lifted unitaries, 3-bit classical readout `c_b_defense`, and
  post-reset computational configuration (`main.tex:375-384`, Table 2).
* `Papers.arxiv_2410_08010.parts3To6`, `part7Unitary`, `part7Branch`, `parts8To9`: lifted
  5-qutrit HHL core (Parts 3–6), ancilla defense (Part 7, Table 1), and QFT + inverse QPE
  (Parts 8–9).
* `Papers.arxiv_2410_08010.defendedHHLBranch`, `defendedHHLProb`, `defenseRegProb`,
  `clockDefenseProb`: exact joint post-measurement branches and Born probabilities for the full
  11-part defended HHL circuit (`main.tex:298-300, 396`).

## Main results

* `Papers.arxiv_2410_08010.part2_quantum_execution_exact`, `part2_table2_all_rows`,
  `part2_noAttack_iff`, `part2_neutralizes_iia_preserves_b`: exact CPTP+POVM execution of Part 2,
  verification of all 15 rows of Table 2, `000 ↔ (0, 0, 0)` across all 27 `(a, na, b)` states,
  and IIA reset neutralization.
* `Papers.arxiv_2410_08010.part7_table1_noAttack`, `part7_table1_hea_ancilla`,
  `part7_table1_hea_newAnc`, `part7_table1_hea_both`: exact verification of all 5 rows of Table 1
  for arbitrary 5-qutrit quantum states.
* `Papers.arxiv_2410_08010.sum_defendedHHLProb_eq_one`, `sum_clockDefenseProb_eq_one`: exact
  probability normalization for every initial 5-qutrit configuration.
* `Papers.arxiv_2410_08010.clockDefenseProb_clock0_hea_zero`,
  `clockDefenseProb_clock1_hea_zero`: higher-energy (`|2⟩`) clock wires always read `'1'`.
-/

public section

namespace Papers.arxiv_2410_08010

open Cslib.Quantum Matrix Complex
open scoped BigOperators

/-! ### 5-Qutrit Wire Layout and Configuration Helpers -/

/-- Wire `0`: HHL `ancilla` qutrit. -/
abbrev ancWire5 : Fin 5 := 0

/-- Wire `1`: extra `new_ancilla` qutrit (`main.tex:296, 367`). -/
abbrev newAncWire5 : Fin 5 := 1

/-- Wire `2`: LSB clock qutrit `clock0`. -/
abbrev clock0Wire5 : Fin 5 := 2

/-- Wire `3`: MSB clock qutrit `clock1`. -/
abbrev clock1Wire5 : Fin 5 := 3

/-- Wire `4`: solution/target qutrit `b`. -/
abbrev bWire5 : Fin 5 := 4

/-- Construct a 5-qutrit computational configuration `(ancilla, new_ancilla, clock0, clock1, b)`. -/
def cfg5 (a na c0 c1 b : QutritLevel) : Fin 5 → QutritLevel
  | 0 => a
  | 1 => na
  | 2 => c0
  | 3 => c1
  | 4 => b

@[simp] theorem cfg5_0 (a na c0 c1 b : QutritLevel) : cfg5 a na c0 c1 b 0 = a := by rfl
@[simp] theorem cfg5_1 (a na c0 c1 b : QutritLevel) : cfg5 a na c0 c1 b 1 = na := by rfl
@[simp] theorem cfg5_2 (a na c0 c1 b : QutritLevel) : cfg5 a na c0 c1 b 2 = c0 := by rfl
@[simp] theorem cfg5_3 (a na c0 c1 b : QutritLevel) : cfg5 a na c0 c1 b 3 = c1 := by rfl
@[simp] theorem cfg5_4 (a na c0 c1 b : QutritLevel) : cfg5 a na c0 c1 b 4 = b := by rfl

/-- Eta expansion for 5-qutrit computational configurations. -/
theorem cfg5_eta (x : Fin 5 → QutritLevel) : x = cfg5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
  funext i; fin_cases i <;> rfl

/-- Coordinatewise equality for `cfg5`. -/
theorem cfg5_eq_iff (a na c0 c1 b a' na' c0' c1' b' : QutritLevel) :
    cfg5 a na c0 c1 b = cfg5 a' na' c0' c1' b' ↔
      a = a' ∧ na = na' ∧ c0 = c0' ∧ c1 = c1' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Coordinate update of `cfg5` at wire `0`. -/
theorem update_cfg5_0 (a na c0 c1 b v : QutritLevel) :
    Function.update (cfg5 a na c0 c1 b) 0 v = cfg5 v na c0 c1 b := by
  funext i; fin_cases i <;> rfl

/-- Coordinate update of `cfg5` at wire `1`. -/
theorem update_cfg5_1 (a na c0 c1 b v : QutritLevel) :
    Function.update (cfg5 a na c0 c1 b) 1 v = cfg5 a v c0 c1 b := by
  funext i; fin_cases i <;> rfl

/-- Coordinate update of `cfg5` at wire `4`. -/
theorem update_cfg5_4 (a na c0 c1 b v : QutritLevel) :
    Function.update (cfg5 a na c0 c1 b) 4 v = cfg5 a na c0 c1 v := by
  funext i; fin_cases i <;> rfl

/-! ### Part 2: `b`-Qubit Defense (Subsection 6.4, Table 2) -/

/-- Part 2 first entangling gate: lifted `CNOT(b, ancilla)`. -/
noncomputable def part2CNOT_ba : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  qutritEval2 Gate.cnot bWire5 ancWire5 (by decide)

/-- Part 2 second entangling block: `X(b) ; X(new_ancilla) ; CNOT(b, new_ancilla) ; X(b)`
(`main.tex:378-380`). -/
noncomputable def part2BEntangle : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  (qutritEval1 Gate.not bWire5).trans
    ((qutritEval1 Gate.not newAncWire5).trans
      ((qutritEval2 Gate.cnot bWire5 newAncWire5 (by decide)).trans
        (qutritEval1 Gate.not bWire5)))

/-- Exact 3-bit classical register `c_b_defense = (m0, m1, m2)` produced by Part 2 on initial
levels `(a, na, b)` (`main.tex:380`, Table 2):
- `m0`: first measurement of `new_ancilla`;
- `m1`: second measurement of `new_ancilla`;
- `m2`: measurement of `ancilla`. -/
def part2Readout (a na b : QutritLevel) : Bool × Bool × Bool :=
  (toBit na, decide (na = 2 ∨ b ≠ 0),
    if a = 2 then true else xor (decide (a = 1)) (decide (b = 1)))

/-- Post-Part-2 computational configuration after the three resets on `new_ancilla`, `ancilla`,
and `new_ancilla`: resets IIA (`|1⟩ ↦ |0⟩`) on `ancilla` and `new_ancilla`, leaves `|2⟩` fixed,
and preserves `clock0`, `clock1`, `b` (`main.tex:378, 380`). -/
def part2PostConfig (x : Fin 5 → QutritLevel) : Fin 5 → QutritLevel :=
  cfg5 (resetLevel (x 0)) (resetLevel (x 1)) (x 2) (x 3) (x 4)

/-- Helper: single-wire readout probability on a computational ket is `1` iff outcome equals
`toBit (x w)`. -/
private theorem wireDiscriminatorPOVM_prob_ket {n : ℕ} (w : Fin n) (x : Fin n → QutritLevel)
    (b : Bool) :
    (wireDiscriminatorPOVM w).prob (ket x) b = if toBit (x w) = b then 1 else 0 := by
  rw [← norm_sq_projBranch_eq_prob, projBranch_ket]
  by_cases h : toBit (x w) = b
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      norm_ket, one_pow]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      norm_zero, zero_pow (by norm_num)]

/-- Exact CPTP+POVM execution of Part 2 on any 5-qutrit computational basis state `|x⟩`:
each of the three measurements deterministically yields the corresponding bit of
`part2Readout (x 0) (x 1) (x 4)` with probability `1`, and the three `resetChannel` operations
yield the exact pure state `|part2PostConfig x⟩⟨part2PostConfig x|`. -/
theorem part2_quantum_execution_exact (x : Fin 5 → QutritLevel) :
    let m := part2Readout (x 0) (x 1) (x 4)
    let x₁ := Function.update x newAncWire5 (resetLevel (x newAncWire5))
    let ψ₁ := part2CNOT_ba (ket x₁)
    let x₂ := Function.update x₁ ancWire5 (resetLevel (x₁ ancWire5))
    let ψ₂ := part2BEntangle (ket x₂)
    (wireDiscriminatorPOVM newAncWire5).prob (ket x) m.1 = 1 ∧
      resetChannel newAncWire5 (pureState (ket x)) = pureState (ket x₁) ∧
      (wireDiscriminatorPOVM ancWire5).prob ψ₁ m.2.2 = 1 ∧
      resetChannel ancWire5 (pureState ψ₁) = pureState (ket x₂) ∧
      (wireDiscriminatorPOVM newAncWire5).prob ψ₂ m.2.1 = 1 ∧
      resetChannel newAncWire5 (pureState ψ₂) = pureState (ket (part2PostConfig x)) := by
  rw [cfg5_eta x]
  generalize ha : x 0 = a
  generalize hna : x 1 = na
  generalize hc0 : x 2 = c0
  generalize hc1 : x 3 = c1
  generalize hb : x 4 = b
  dsimp only [part2Readout, part2PostConfig, part2CNOT_ba, part2BEntangle,
    LinearIsometryEquiv.trans_apply, cfg5_0, cfg5_1, cfg5_2, cfg5_3, cfg5_4]
  have hstep1 : resetChannel (1 : Fin 5) (pureState (ket (cfg5 a na c0 c1 b))) =
      pureState (ket (Function.update (cfg5 a na c0 c1 b) 1 (resetLevel na))) :=
    resetChannel_pureState_ket 1 (cfg5 a na c0 c1 b)
  refine ⟨by rw [wireDiscriminatorPOVM_prob_ket]; simp, hstep1, ?_, ?_, ?_, ?_⟩
  · rw [update_cfg5_1, qutritEval2_cnot_ket]
    simp only [cfg5_4, cfg5_0]
    rw [wireDiscriminatorPOVM_prob_ket]
    fin_cases a <;> fin_cases b <;> simp
  · rw [update_cfg5_1, qutritEval2_cnot_ket, resetChannel_pureState_ket]
    simp only [cfg5_4, cfg5_0]
    fin_cases a <;> fin_cases b <;> simp [update_cfg5_0]
  · rw [update_cfg5_1, update_cfg5_0, qutritEval1_not_ket, qutritEval1_not_ket,
      qutritEval2_cnot_ket, qutritEval1_not_ket]
    fin_cases na <;> fin_cases b <;>
      simp [update_cfg5_1, update_cfg5_4, wireDiscriminatorPOVM_prob_ket]
  · rw [update_cfg5_1, update_cfg5_0, qutritEval1_not_ket, qutritEval1_not_ket,
      qutritEval2_cnot_ket, qutritEval1_not_ket, resetChannel_pureState_ket]
    fin_cases na <;> fin_cases b <;>
      simp [update_cfg5_1, update_cfg5_4]

/-- Exact verification of all 15 rows of Table 2 (`tab:defense_b`, `main.tex:326-340`). -/
theorem part2_table2_all_rows :
    part2Readout 0 0 0 = (false, false, false) ∧
    part2Readout 0 0 2 = (false, true,  false) ∧
    part2Readout 0 0 1 = (false, true,  true)  ∧
    part2Readout 2 0 0 = (false, false, true)  ∧
    part2Readout 1 0 0 = (false, false, true)  ∧
    part2Readout 0 2 0 = (true,  true,  false) ∧
    part2Readout 0 1 0 = (true,  false, false) ∧
    part2Readout 2 0 2 = (false, true,  true)  ∧
    part2Readout 1 0 1 = (false, true,  false) ∧
    part2Readout 2 2 0 = (true,  true,  true)  ∧
    part2Readout 1 1 0 = (true,  false, true)  ∧
    part2Readout 0 2 2 = (true,  true,  false) ∧
    part2Readout 0 1 1 = (true,  true,  true)  ∧
    part2Readout 2 2 2 = (true,  true,  true)  ∧
    part2Readout 1 1 1 = (true,  true,  false) := by
  simp [part2Readout]

/-- Across all 27 initial `(a, na, b)` qutrit states, `c_b_defense = 000` if and only if none of
`ancilla`, `new_ancilla`, or `b` was attacked (`main.tex:384`). -/
theorem part2_noAttack_iff (a na b : QutritLevel) :
    part2Readout a na b = (false, false, false) ↔ a = 0 ∧ na = 0 ∧ b = 0 := by
  fin_cases a <;> fin_cases na <;> fin_cases b <;> simp [part2Readout]

/-- Part 2 neutralizes IIA (`|1⟩ ↦ |0⟩`) on `ancilla` and `new_ancilla`, leaves HEA (`|2⟩`)
intact on them, and leaves `clock0`, `clock1`, and `b` unchanged (`main.tex:378, 380`). -/
theorem part2_neutralizes_iia_preserves_b (x : Fin 5 → QutritLevel) :
    (x 0 ≠ 2 → part2PostConfig x 0 = 0) ∧
    (x 1 ≠ 2 → part2PostConfig x 1 = 0) ∧
    (x 0 = 2 → part2PostConfig x 0 = 2) ∧
    (x 1 = 2 → part2PostConfig x 1 = 2) ∧
    part2PostConfig x 2 = x 2 ∧
    part2PostConfig x 3 = x 3 ∧
    part2PostConfig x 4 = x 4 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro h
    match h0 : x 0 with
    | 0 => simp [part2PostConfig, h0]
    | 1 => simp [part2PostConfig, h0]
    | 2 => exact absurd h0 h
  · intro h
    match h1 : x 1 with
    | 0 => simp [part2PostConfig, h1]
    | 1 => simp [part2PostConfig, h1]
    | 2 => exact absurd h1 h
  · intro h; simp [part2PostConfig, h]
  · intro h; simp [part2PostConfig, h]

/-- Post-Part-2 configuration on `cfg5 a na c0 c1 b`. -/
@[simp] theorem part2PostConfig_cfg5 (a na c0 c1 b : QutritLevel) :
    part2PostConfig (cfg5 a na c0 c1 b) = cfg5 (resetLevel a) (resetLevel na) c0 c1 b := by
  rfl

/-! ### Parts 3–9: Lifted 5-Qutrit HHL Stages and Part 7 Ancilla Defense -/

/-- Part 3: lifted state preparation `X` on wire `b`. -/
noncomputable def part3StatePrep5 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  qutritEval1 Gate.not bWire5

/-- Application formula for `part3StatePrep5`. -/
theorem part3StatePrep5_apply (ψ : Qutrits 5) :
    part3StatePrep5 ψ = qutritEval1 Gate.not bWire5 ψ := by
  rfl

/-- Part 4: lifted QPE (`H(c0), H(c1), CU(c0, b), CNOT(c1, b)`). -/
noncomputable def part4QPE5 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  (qutritEval1 Gate.hadamard clock0Wire5).trans
    ((qutritEval1 Gate.hadamard clock1Wire5).trans
      ((qutritEval2 (Gate.controlled expPiAGate) clock0Wire5 bWire5 (by decide)).trans
        (qutritEval2 Gate.cnot clock1Wire5 bWire5 (by decide))))

/-- Composition formula for `part4QPE5`. -/
theorem part4QPE5_apply (ψ : Qutrits 5) :
    part4QPE5 ψ =
      qutritEval2 Gate.cnot clock1Wire5 bWire5 (by decide)
        (qutritEval2 (Gate.controlled expPiAGate) clock0Wire5 bWire5 (by decide)
          (qutritEval1 Gate.hadamard clock1Wire5 (qutritEval1 Gate.hadamard clock0Wire5 ψ))) := by
  rfl

/-- Part 5: lifted 2-qutrit inverse QFT on `(clock0, clock1)`. -/
noncomputable def part5InvQFT5 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  (qutritEval2 swapGate clock0Wire5 clock1Wire5 (by decide)).trans
    ((qutritEval1 Gate.hadamard clock0Wire5).trans
      ((qutritEval2 (Gate.controlled (phaseGate (-Real.pi / 2)))
          clock0Wire5 clock1Wire5 (by decide)).trans
        (qutritEval1 Gate.hadamard clock1Wire5)))

/-- Composition formula for `part5InvQFT5`. -/
theorem part5InvQFT5_apply (ψ : Qutrits 5) :
    part5InvQFT5 ψ =
      qutritEval1 Gate.hadamard clock1Wire5
        (qutritEval2 (Gate.controlled (phaseGate (-Real.pi / 2)))
            clock0Wire5 clock1Wire5 (by decide)
          (qutritEval1 Gate.hadamard clock0Wire5
            (qutritEval2 swapGate clock0Wire5 clock1Wire5 (by decide) ψ))) := by
  rfl

/-- Part 6: lifted controlled $R_y$ rotations (`R_y(π)` from `clock0`, `R_y(π/3)` from `clock1`)
targeting `ancilla`. -/
noncomputable def part6CtrlRot5 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  (qutritEval2 (Gate.controlled (ryGate Real.pi)) clock0Wire5 ancWire5 (by decide)).trans
    (qutritEval2 (Gate.controlled (ryGate (Real.pi / 3))) clock1Wire5 ancWire5 (by decide))

/-- Composition formula for `part6CtrlRot5`. -/
theorem part6CtrlRot5_apply (ψ : Qutrits 5) :
    part6CtrlRot5 ψ =
      qutritEval2 (Gate.controlled (ryGate (Real.pi / 3))) clock1Wire5 ancWire5 (by decide)
        (qutritEval2 (Gate.controlled (ryGate Real.pi)) clock0Wire5 ancWire5 (by decide) ψ) := by
  rfl

/-- Combined Parts 3–6 of the defended 5-qutrit HHL circuit. -/
noncomputable def parts3To6 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  part3StatePrep5.trans (part4QPE5.trans (part5InvQFT5.trans part6CtrlRot5))

/-- Composition formula for `parts3To6`. -/
theorem parts3To6_apply (ψ : Qutrits 5) :
    parts3To6 ψ = part6CtrlRot5 (part5InvQFT5 (part4QPE5 (part3StatePrep5 ψ))) := by
  rfl

/-- Part 7 unitary (`X(new_ancilla) ; CNOT(ancilla, new_ancilla)`,
Subsection 6.3 `main.tex:367`). -/
noncomputable def part7Unitary : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  (qutritEval1 Gate.not newAncWire5).trans
    (qutritEval2 Gate.cnot ancWire5 newAncWire5 (by decide))

/-- Part 7 unnormalized post-measurement branch for `c_ancilla_defense = (ma, mna)`
(`ma` = `ancilla` readout, `mna` = `new_ancilla` readout, `main.tex:367`). -/
noncomputable def part7Branch (ma mna : Bool) (ψ : Qutrits 5) : Qutrits 5 :=
  projBranch newAncWire5 mna (projBranch ancWire5 ma (part7Unitary ψ))

/-- Coordinate formula for `part7Branch`. -/
theorem part7Branch_apply (ma mna : Bool) (ψ : Qutrits 5) (y : Fin 5 → QutritLevel) :
    (part7Branch ma mna ψ).ofLp y =
      if toBit (y 1) = mna then
        if toBit (y 0) = ma then (part7Unitary ψ).ofLp y else 0
      else 0 := by
  simp [part7Branch]

/-- `part7Branch` is additive in the state vector. -/
theorem part7Branch_add (ma mna : Bool) (ψ₁ ψ₂ : Qutrits 5) :
    part7Branch ma mna (ψ₁ + ψ₂) = part7Branch ma mna ψ₁ + part7Branch ma mna ψ₂ := by
  simp [part7Branch, map_add, projBranch_add]

/-- `part7Branch` commutes with scalar multiplication. -/
theorem part7Branch_smul (ma mna : Bool) (c : ℂ) (ψ : Qutrits 5) :
    part7Branch ma mna (c • ψ) = c • part7Branch ma mna ψ := by
  simp [part7Branch, map_smul, projBranch_smul]

/-- Part 8: lifted 2-qutrit QFT on `(clock0, clock1)`. -/
noncomputable def part8QFT5 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  (qutritEval1 Gate.hadamard clock1Wire5).trans
    ((qutritEval2 (Gate.controlled (phaseGate (Real.pi / 2)))
        clock0Wire5 clock1Wire5 (by decide)).trans
      ((qutritEval1 Gate.hadamard clock0Wire5).trans
        (qutritEval2 swapGate clock0Wire5 clock1Wire5 (by decide))))

/-- Composition formula for `part8QFT5`. -/
theorem part8QFT5_apply (ψ : Qutrits 5) :
    part8QFT5 ψ =
      qutritEval2 swapGate clock0Wire5 clock1Wire5 (by decide)
        (qutritEval1 Gate.hadamard clock0Wire5
          (qutritEval2 (Gate.controlled (phaseGate (Real.pi / 2)))
              clock0Wire5 clock1Wire5 (by decide)
            (qutritEval1 Gate.hadamard clock1Wire5 ψ))) := by
  rfl

/-- Part 9: lifted inverse QPE (`CNOT(c1, b), CU†(c0, b), H(c1), H(c0)`). -/
noncomputable def part9InvQPE5 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  (qutritEval2 Gate.cnot clock1Wire5 bWire5 (by decide)).trans
    ((qutritEval2 (Gate.controlled (star expPiAGate)) clock0Wire5 bWire5 (by decide)).trans
      ((qutritEval1 Gate.hadamard clock1Wire5).trans
        (qutritEval1 Gate.hadamard clock0Wire5)))

/-- Composition formula for `part9InvQPE5`. -/
theorem part9InvQPE5_apply (ψ : Qutrits 5) :
    part9InvQPE5 ψ =
      qutritEval1 Gate.hadamard clock0Wire5
        (qutritEval1 Gate.hadamard clock1Wire5
          (qutritEval2 (Gate.controlled (star expPiAGate)) clock0Wire5 bWire5 (by decide)
            (qutritEval2 Gate.cnot clock1Wire5 bWire5 (by decide) ψ))) := by
  rfl

/-- Combined Parts 8–9 (exact uncomputation stage of the defended 5-qutrit HHL circuit). -/
noncomputable def parts8To9 : Qutrits 5 ≃ₗᵢ[ℂ] Qutrits 5 :=
  part8QFT5.trans part9InvQPE5

/-- Composition formula for `parts8To9`. -/
theorem parts8To9_apply (ψ : Qutrits 5) :
    parts8To9 ψ = part9InvQPE5 (part8QFT5 ψ) := by
  rfl

/-! ### Part 7 Exact Verification of All 5 Rows of Table 1 (`tab:defense_ancilla`) -/

/-- Exact coordinate formula for `part7Unitary`: applies `X(na)` then `CNOT(a, na)`. -/
theorem part7Unitary_apply (ψ : Qutrits 5) (y : Fin 5 → QutritLevel) :
    (part7Unitary ψ).ofLp y =
      if y 1 = 2 then ψ.ofLp y
      else if y 0 = 1 then ψ.ofLp y
      else ψ.ofLp (Function.update y 1 (if y 1 = 0 then 1 else 0)) := by
  simp only [part7Unitary, LinearIsometryEquiv.trans_apply]
  rw [qutritEval2_cnot_apply]
  by_cases hy1 : y 1 = 2
  · have hnot : ¬(y 0 = 1 ∧ y 1 ≠ 2) := fun h ↦ h.2 hy1
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hy1 hn), qutritEval1_not_apply,
      ite_eq_left_iff.mpr (fun hn ↦ absurd hy1 hn)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy1)]
    by_cases hy0 : y 0 = 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hy0, hy1⟩ hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hy0 hn), qutritEval1_not_apply]
      match h : y 1 with
      | 2 => exact absurd h hy1
      | 0 =>
        have hself : Function.update (Function.update y 1 1) 1 0 = y := by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr h.symm]
        simp [hself]
      | 1 =>
        have hself : Function.update (Function.update y 1 0) 1 1 = y := by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr h.symm]
        simp [hself]
    · have hnot : ¬(y 0 = 1 ∧ y 1 ≠ 2) := fun h ↦ hy0 h.1
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy0), qutritEval1_not_apply,
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy1)]

/-- Helper: `part7Unitary` acts as identity on any state supported on `new_ancilla = 2`. -/
private theorem part7Unitary_eq_self_of_na_two (ψ : Qutrits 5)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y 1 = 2) :
    part7Unitary ψ = ψ := by
  ext y
  rw [part7Unitary_apply]
  by_cases hy1 : y 1 = 2
  · simp [hy1]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy1)]
    have hrz : ψ.ofLp y = 0 := by by_contra hne; exact hy1 (hψ _ hne)
    by_cases hy0 : y 0 = 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy0 hn)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy0), hrz]
      by_contra hne
      have h2 := hψ _ hne
      rw [Function.update_self] at h2
      by_cases hy10 : y 1 = 0
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy10 hn)] at h2; exact absurd h2 (by decide)
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy10)] at h2; exact absurd h2 (by decide)

/-- Table 1 Rows 1–2 (No attack on `ancilla` or `new_ancilla`, `main.tex:310-311`):
for any state `ψ` supported on `ancilla ∈ {0, 1}` and `new_ancilla = 0`, outcomes `00` and `11`
have probability `0`, `10` (HHL converges) has probability `P(ancilla = 1)`, and `01` (HHL
continues to update) has probability `P(ancilla = 0)`. -/
theorem part7_table1_noAttack (ψ : Qutrits 5)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y 0 ≠ 2 ∧ y 1 = 0) :
    part7Branch false false ψ = 0 ∧
      part7Branch true true ψ = 0 ∧
      ‖part7Branch true false ψ‖ ^ 2 = (wireDiscriminatorPOVM ancWire5).prob ψ true ∧
      ‖part7Branch false true ψ‖ ^ 2 = (wireDiscriminatorPOVM ancWire5).prob ψ false := by
  have h00 : part7Branch false false ψ = 0 := by
    ext y
    simp only [part7Branch, projBranch_apply, part7Unitary_apply, WithLp.ofLp_zero, Pi.zero_apply]
    match hy1 : y 1, hy0 : y 0 with
    | 0, 0 =>
      simp only [toBit_zero, ↓reduceIte, Fin.isValue]
      by_contra hne
      have := (hψ _ hne).2; simp at this
    | 0, 1 => simp
    | 0, 2 => simp
    | 1, _ => simp
    | 2, _ => simp
  have h11 : part7Branch true true ψ = 0 := by
    ext y
    simp only [part7Branch, projBranch_apply, part7Unitary_apply, WithLp.ofLp_zero, Pi.zero_apply]
    match hy1 : y 1, hy0 : y 0 with
    | 0, _ => simp
    | 1, 0 => simp
    | 1, 1 =>
      simp only [toBit_one, ↓reduceIte, Fin.isValue]
      by_contra hne
      have := (hψ _ hne).2; rw [hy1] at this; exact absurd this (by decide)
    | 1, 2 =>
      simp only [toBit_one, toBit_two, ↓reduceIte, Fin.isValue]
      by_contra hne
      have hsub := (hψ _ hne).1
      rw [Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)] at hsub
      exact hsub hy0
    | 2, 0 => simp
    | 2, 1 =>
      simp only [toBit_one, toBit_two, ↓reduceIte, Fin.isValue]
      by_contra hne
      have := (hψ _ hne).2; rw [hy1] at this; exact absurd this (by decide)
    | 2, 2 =>
      simp only [toBit_two, ↓reduceIte, Fin.isValue]
      by_contra hne
      have := (hψ _ hne).2; rw [hy1] at this; exact absurd this (by decide)
  have h10 : ‖part7Branch true false ψ‖ ^ 2 = (wireDiscriminatorPOVM ancWire5).prob ψ true := by
    rw [← norm_sq_projBranch_eq_prob]
    congr 1; congr 1
    ext y
    simp only [part7Branch, projBranch_apply, part7Unitary_apply]
    match hy1 : y 1, hy0 : y 0 with
    | 0, 0 => simp
    | 0, 1 => simp
    | 0, 2 =>
      simp only [toBit_zero, toBit_two, ↓reduceIte, Fin.isValue]
      have hl : ψ.ofLp (Function.update y 1 1) = 0 := by
        by_contra hne; have := (hψ _ hne).2; simp at this
      have hr : ψ.ofLp y = 0 := by
        by_contra hne; exact (hψ _ hne).1 hy0
      rw [hl, hr]; simp
    | 1, 0 => simp
    | 1, 1 =>
      simp only [toBit_one, Bool.true_eq_false, ↓reduceIte, Fin.isValue]
      symm; by_contra hne; have := (hψ _ hne).2; rw [hy1] at this; exact absurd this (by decide)
    | 1, 2 =>
      simp only [toBit_one, toBit_two, Bool.true_eq_false, ↓reduceIte, Fin.isValue]
      symm; by_contra hne; exact (hψ _ hne).1 hy0
    | 2, 0 => simp
    | 2, 1 =>
      simp only [toBit_two, toBit_one, Bool.true_eq_false, ↓reduceIte, Fin.isValue]
      symm; by_contra hne; have := (hψ _ hne).2; rw [hy1] at this; exact absurd this (by decide)
    | 2, 2 =>
      simp only [toBit_two, Bool.true_eq_false, ↓reduceIte, Fin.isValue]
      symm; by_contra hne; exact (hψ _ hne).1 hy0
  have h01 : ‖part7Branch false true ψ‖ ^ 2 = (wireDiscriminatorPOVM ancWire5).prob ψ false := by
    have hsum1 : ‖part7Branch false false ψ‖ ^ 2 + ‖part7Branch false true ψ‖ ^ 2 +
        (‖part7Branch true false ψ‖ ^ 2 + ‖part7Branch true true ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
      simp only [part7Branch]
      rw [norm_sq_projBranch_add, norm_sq_projBranch_add, norm_sq_projBranch_add,
        LinearIsometryEquiv.norm_map]
    have hsum2 : (wireDiscriminatorPOVM ancWire5).prob ψ false +
        (wireDiscriminatorPOVM ancWire5).prob ψ true = ‖ψ‖ ^ 2 := by
      rw [← norm_sq_projBranch_eq_prob, ← norm_sq_projBranch_eq_prob, norm_sq_projBranch_add]
    rw [h00, h11, h10] at hsum1
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero] at hsum1
    linarith
  exact ⟨h00, h11, h10, h01⟩

/-- Table 1 Row 3 (`HEA on ancilla`, `main.tex:312`): for any state `ψ` supported on `ancilla = 2`
and `new_ancilla = 0`, `c_ancilla_defense = 11` with probability `‖ψ‖²` (`1` for unit states) and
all other outcomes have probability `0`. -/
theorem part7_table1_hea_ancilla (ψ : Qutrits 5)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y 0 = 2 ∧ y 1 = 0) :
    part7Branch false false ψ = 0 ∧
      part7Branch false true ψ = 0 ∧
      part7Branch true false ψ = 0 ∧
      ‖part7Branch true true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hzero : ∀ ma mna : Bool, (ma, mna) ≠ (true, true) → part7Branch ma mna ψ = 0 := by
    intro ma mna hne
    ext y
    simp only [part7Branch, projBranch_apply, part7Unitary_apply, WithLp.ofLp_zero, Pi.zero_apply]
    match hy1 : y 1, hy0 : y 0 with
    | 0, 0 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_zero, ↓reduceIte, Fin.reduceEq, zero_ne_one,
          Bool.false_eq_true]
      · by_contra hz; have := (hψ _ hz).2; simp at this
    | 0, 1 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_zero, toBit_one, ↓reduceIte, Fin.reduceEq,
          Bool.false_eq_true, Bool.true_eq_false]
      · by_contra hz; have := (hψ _ hz).1; rw [hy0] at this; exact absurd this (by decide)
    | 0, 2 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_zero, toBit_two, ↓reduceIte, Fin.reduceEq,
          Bool.false_eq_true, Bool.true_eq_false]
      · by_contra hz; have := (hψ _ hz).2; simp at this
    | 1, 0 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_one, toBit_zero, ↓reduceIte, Fin.reduceEq, zero_ne_one,
          one_ne_zero, Bool.false_eq_true, Bool.true_eq_false]
      · by_contra hz; have := (hψ _ hz).1
        rw [Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1), hy0] at this
        exact absurd this (by decide)
    | 1, 1 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_one, ↓reduceIte, Fin.reduceEq, Bool.true_eq_false]
      · exact absurd rfl hne
    | 1, 2 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_one, toBit_two, ↓reduceIte, Fin.reduceEq, one_ne_zero,
          Bool.true_eq_false]
      · exact absurd rfl hne
    | 2, 0 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_two, toBit_zero, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false]
      · by_contra hz; have := (hψ _ hz).2; rw [hy1] at this; exact absurd this (by decide)
    | 2, 1 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_two, toBit_one, ↓reduceIte, Bool.true_eq_false]
      · exact absurd rfl hne
    | 2, 2 =>
      cases ma <;> cases mna <;>
        simp only [Fin.isValue, toBit_two, ↓reduceIte, Bool.true_eq_false]
      · exact absurd rfl hne
  have h00 := hzero false false (by decide)
  have h01 := hzero false true (by decide)
  have h10 := hzero true false (by decide)
  have hsum : ‖part7Branch false false ψ‖ ^ 2 + ‖part7Branch false true ψ‖ ^ 2 +
      (‖part7Branch true false ψ‖ ^ 2 + ‖part7Branch true true ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
    simp only [part7Branch]
    rw [norm_sq_projBranch_add, norm_sq_projBranch_add, norm_sq_projBranch_add,
      LinearIsometryEquiv.norm_map]
  rw [h00, h01, h10] at hsum
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hsum
  exact ⟨h00, h01, h10, hsum⟩

/-- Table 1 Row 4 (`HEA on new_ancilla`, `main.tex:313`): for any state `ψ` supported on
`ancilla ∈ {0, 1}` and `new_ancilla = 2`, outcomes `00` and `10` have probability `0`, while
`01` and `11` occur with probabilities `P(ancilla = 0)` and `P(ancilla = 1)`. -/
theorem part7_table1_hea_newAnc (ψ : Qutrits 5)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y 0 ≠ 2 ∧ y 1 = 2) :
    part7Branch false false ψ = 0 ∧
      part7Branch true false ψ = 0 ∧
      ‖part7Branch false true ψ‖ ^ 2 = (wireDiscriminatorPOVM ancWire5).prob ψ false ∧
      ‖part7Branch true true ψ‖ ^ 2 = (wireDiscriminatorPOVM ancWire5).prob ψ true := by
  have hunit := part7Unitary_eq_self_of_na_two ψ (fun y hy ↦ (hψ y hy).2)
  have hfalse : ∀ ma : Bool, part7Branch ma false ψ = 0 := by
    intro ma; ext y
    simp only [part7Branch, hunit, projBranch_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with h1 h0
    · by_contra hne; have := (hψ _ hne).2; rw [this] at h1; simp at h1
    · rfl
    · rfl
  have htrue : ∀ ma : Bool, part7Branch ma true ψ = projBranch ancWire5 ma ψ := by
    intro ma; ext y
    simp only [part7Branch, hunit, projBranch_apply]
    by_cases h1 : toBit (y 1) = true
    · simp [h1]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1)]
      split_ifs
      · symm; by_contra hne; have := (hψ _ hne).2; rw [this] at h1; exact h1 toBit_two
      · rfl
  refine ⟨hfalse false, hfalse true, ?_, ?_⟩
  · rw [htrue false, norm_sq_projBranch_eq_prob]
  · rw [htrue true, norm_sq_projBranch_eq_prob]

/-- Table 1 Row 5 (`HEA on both ancilla and new_ancilla`, `main.tex:314`): for any state `ψ`
supported on `ancilla = 2` and `new_ancilla = 2`, `c_ancilla_defense = 11` with probability `‖ψ‖²`
(`1` for unit states) and all other outcomes have probability `0`. -/
theorem part7_table1_hea_both (ψ : Qutrits 5)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y 0 = 2 ∧ y 1 = 2) :
    part7Branch false false ψ = 0 ∧
      part7Branch false true ψ = 0 ∧
      part7Branch true false ψ = 0 ∧
      ‖part7Branch true true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hunit := part7Unitary_eq_self_of_na_two ψ (fun y hy ↦ (hψ y hy).2)
  have hzero : ∀ ma mna : Bool, (ma, mna) ≠ (true, true) → part7Branch ma mna ψ = 0 := by
    intro ma mna hne; ext y
    simp only [part7Branch, hunit, projBranch_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with h1 h0
    · by_contra hz
      have hsub := hψ _ hz
      rw [hsub.1, toBit_two] at h0
      rw [hsub.2, toBit_two] at h1
      exact hne (Prod.ext h0.symm h1.symm)
    · rfl
    · rfl
  have h00 := hzero false false (by decide)
  have h01 := hzero false true (by decide)
  have h10 := hzero true false (by decide)
  have hsum : ‖part7Branch false false ψ‖ ^ 2 + ‖part7Branch false true ψ‖ ^ 2 +
      (‖part7Branch true false ψ‖ ^ 2 + ‖part7Branch true true ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
    simp only [part7Branch]
    rw [norm_sq_projBranch_add, norm_sq_projBranch_add, norm_sq_projBranch_add,
      LinearIsometryEquiv.norm_map]
  rw [h00, h01, h10] at hsum
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hsum
  exact ⟨h00, h01, h10, hsum⟩

/-! ### Full 11-Part Defended HHL Distribution and Normalization -/

/-- Exact unnormalized post-measurement state branch after executing all 11 parts of the defended
5-qutrit HHL circuit from initial qutrit state `init : Fin 5 → QutritLevel` and observing
`c_ancilla_defense = cAnc`, `c_b_defense = cB`, `c_clock_defense = cClock`, and final `b = bOut`. -/
noncomputable def defendedHHLBranch (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) (bOut : Bool) :
    Qutrits 5 :=
  if cB = part2Readout (init 0) (init 1) (init 4) then
    let ψ₇ := part7Branch cAnc.1 cAnc.2 (parts3To6 (ket (part2PostConfig init)))
    let ψ₉ := parts8To9 ψ₇
    projBranch clock1Wire5 cClock.2 (projBranch clock0Wire5 cClock.1 (projBranch bWire5 bOut ψ₉))
  else 0

/-- Exact joint Born probability of `(cAnc, cB, cClock, bOut)` for the defended 5-qutrit HHL
circuit on initial qutrit state `init`. -/
noncomputable def defendedHHLProb (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) (bOut : Bool) : ℝ :=
  ‖defendedHHLBranch init cAnc cB cClock bOut‖ ^ 2

/-- Marginal probability of the 7-bit defense register `(cAnc, cB, cClock)` (summed over `bOut`,
Subsection 6.6 `main.tex:396, 715`). -/
noncomputable def defenseRegProb (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) : ℝ :=
  defendedHHLProb init cAnc cB cClock false + defendedHHLProb init cAnc cB cClock true

/-- Marginal probability of the 2-bit clock defense register `c_clock_defense = cClock`
(Subsection 6.5, Table 3 `main.tex:345-361`). -/
noncomputable def clockDefenseProb (init : Fin 5 → QutritLevel) (cClock : Bool × Bool) : ℝ :=
  ∑ cAnc : Bool × Bool, ∑ cB : Bool × Bool × Bool, defenseRegProb init cAnc cB cClock

/-- Joint probability formula when `cB` matches `part2Readout`. -/
theorem defendedHHLProb_eq_norm_sq (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) (bOut : Bool)
    (hcb : cB = part2Readout (init 0) (init 1) (init 4)) :
    defendedHHLProb init cAnc cB cClock bOut =
      ‖projBranch clock1Wire5 cClock.2 (projBranch clock0Wire5 cClock.1
        (projBranch bWire5 bOut
          (parts8To9 (part7Branch cAnc.1 cAnc.2
            (parts3To6 (ket (part2PostConfig init)))))))‖ ^ 2 := by
  simp [defendedHHLProb, defendedHHLBranch, hcb]

/-- Marginal 7-bit register probability equals the sum over `bOut ∈ {false, true}`. -/
theorem defenseRegProb_eq_add (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) :
    defenseRegProb init cAnc cB cClock =
      defendedHHLProb init cAnc cB cClock false + defendedHHLProb init cAnc cB cClock true := by
  rfl

/-- `clockDefenseProb` equals the sum of `defenseRegProb` over `cAnc` and `cB`. -/
theorem clockDefenseProb_eq_sum_reg (init : Fin 5 → QutritLevel) (cClock : Bool × Bool) :
    clockDefenseProb init cClock =
      ∑ cAnc : Bool × Bool, ∑ cB : Bool × Bool × Bool, defenseRegProb init cAnc cB cClock := by
  rfl

/-- Non-negativity of `defendedHHLProb`. -/
theorem defendedHHLProb_nonneg (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) (bOut : Bool) :
    0 ≤ defendedHHLProb init cAnc cB cClock bOut :=
  sq_nonneg _

/-- Non-negativity of `defenseRegProb`. -/
theorem defenseRegProb_nonneg (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) :
    0 ≤ defenseRegProb init cAnc cB cClock :=
  add_nonneg (defendedHHLProb_nonneg _ _ _ _ _) (defendedHHLProb_nonneg _ _ _ _ _)

/-- `projBranch` on any two wires commutes. -/
theorem projBranch_comm {n : ℕ} (w₁ w₂ : Fin n) (b₁ b₂ : Bool) (ψ : Qutrits n) :
    projBranch w₁ b₁ (projBranch w₂ b₂ ψ) = projBranch w₂ b₂ (projBranch w₁ b₁ ψ) := by
  ext x; simp only [projBranch_apply]; split_ifs <;> rfl

/-- Exact probability normalization: for every initial 5-qutrit configuration `init`, the joint
probabilities over all `(cAnc, cB, cClock, bOut)` sum to `1`. -/
theorem sum_defendedHHLProb_eq_one (init : Fin 5 → QutritLevel) :
    ∑ cAnc : Bool × Bool, ∑ cB : Bool × Bool × Bool, ∑ cClock : Bool × Bool,
      ∑ bOut : Bool, defendedHHLProb init cAnc cB cClock bOut = 1 := by
  have hinner : ∀ (cAnc : Bool × Bool) (cB : Bool × Bool × Bool),
      ∑ cClock : Bool × Bool, ∑ bOut : Bool, defendedHHLProb init cAnc cB cClock bOut =
        if cB = part2Readout (init 0) (init 1) (init 4) then
          ‖part7Branch cAnc.1 cAnc.2 (parts3To6 (ket (part2PostConfig init)))‖ ^ 2
        else 0 := by
    intro cAnc cB
    by_cases hcb : cB = part2Readout (init 0) (init 1) (init 4)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcb hn)]
      simp only [defendedHHLProb, defendedHHLBranch, hcb, ↓reduceIte, Fintype.sum_prod_type,
        Fintype.sum_bool]
      set ψ₉ := parts8To9 (part7Branch cAnc.1 cAnc.2 (parts3To6 (ket (part2PostConfig init))))
      have hstep : ∀ c0 c1 : Bool,
          ‖projBranch clock1Wire5 c1 (projBranch clock0Wire5 c0
              (projBranch bWire5 true ψ₉))‖ ^ 2 +
            ‖projBranch clock1Wire5 c1 (projBranch clock0Wire5 c0
              (projBranch bWire5 false ψ₉))‖ ^ 2 =
            ‖projBranch clock1Wire5 c1 (projBranch clock0Wire5 c0 ψ₉)‖ ^ 2 := by
        intro c0 c1
        rw [projBranch_comm clock0Wire5 bWire5, projBranch_comm clock1Wire5 bWire5,
          projBranch_comm clock0Wire5 bWire5, projBranch_comm clock1Wire5 bWire5, add_comm,
          norm_sq_projBranch_add]
      rw [hstep true true, hstep true false, hstep false true, hstep false false,
        add_comm (‖projBranch clock1Wire5 true _‖ ^ 2), norm_sq_projBranch_add,
        add_comm (‖projBranch clock1Wire5 true _‖ ^ 2), norm_sq_projBranch_add,
        add_comm (‖projBranch clock0Wire5 true _‖ ^ 2), norm_sq_projBranch_add,
        LinearIsometryEquiv.norm_map]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcb)]
      simp [defendedHHLProb, defendedHHLBranch, hcb]
  simp_rw [hinner]
  have hsum_cB : ∀ cAnc : Bool × Bool,
      ∑ cB : Bool × Bool × Bool,
        (if cB = part2Readout (init 0) (init 1) (init 4) then
          ‖part7Branch cAnc.1 cAnc.2 (parts3To6 (ket (part2PostConfig init)))‖ ^ 2 else 0) =
        ‖part7Branch cAnc.1 cAnc.2 (parts3To6 (ket (part2PostConfig init)))‖ ^ 2 := by
    intro cAnc
    rw [Finset.sum_eq_single (part2Readout (init 0) (init 1) (init 4))
      (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  simp_rw [hsum_cB]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, part7Branch]
  rw [add_comm (‖projBranch newAncWire5 true _‖ ^ 2), norm_sq_projBranch_add,
    add_comm (‖projBranch newAncWire5 true _‖ ^ 2), norm_sq_projBranch_add,
    add_comm (‖projBranch ancWire5 true _‖ ^ 2), norm_sq_projBranch_add,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, norm_ket, one_pow]

/-- Corollary: `clockDefenseProb init` sums to `1` over all 4 clock outcomes. -/
theorem sum_clockDefenseProb_eq_one (init : Fin 5 → QutritLevel) :
    clockDefenseProb init (false, false) + clockDefenseProb init (false, true) +
      clockDefenseProb init (true, false) + clockDefenseProb init (true, true) = 1 := by
  have h := sum_defendedHHLProb_eq_one init
  simp only [clockDefenseProb, defenseRegProb]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h ⊢
  linarith

/-- `defenseRegProb` expressed directly in terms of the squared norm of the `(c0, c1)` projection
of `parts8To9 ψ₇` (summing out `bOut`). -/
theorem defenseRegProb_eq_norm_sq (init : Fin 5 → QutritLevel)
    (cAnc : Bool × Bool) (cB : Bool × Bool × Bool) (cClock : Bool × Bool) :
    defenseRegProb init cAnc cB cClock =
      if cB = part2Readout (init 0) (init 1) (init 4) then
        ‖projBranch clock1Wire5 cClock.2
          (projBranch clock0Wire5 cClock.1
            (parts8To9 (part7Branch cAnc.1 cAnc.2 (parts3To6 (ket (part2PostConfig init))))))‖ ^ 2
      else 0 := by
  by_cases hcb : cB = part2Readout (init 0) (init 1) (init 4)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcb hn)]
    simp only [defenseRegProb, defendedHHLProb, defendedHHLBranch, hcb, ↓reduceIte]
    rw [projBranch_comm clock0Wire5 bWire5, projBranch_comm clock1Wire5 bWire5,
      projBranch_comm clock0Wire5 bWire5, projBranch_comm clock1Wire5 bWire5,
      norm_sq_projBranch_add]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcb)]
    simp [defenseRegProb, defendedHHLProb, defendedHHLBranch, hcb]

/-- Exact simplification of `clockDefenseProb` after collapsing the unique `cB` summand. -/
theorem clockDefenseProb_eq_sum_cAnc (init : Fin 5 → QutritLevel) (cClock : Bool × Bool) :
    clockDefenseProb init cClock =
      ∑ cAnc : Bool × Bool,
        ‖projBranch clock1Wire5 cClock.2 (projBranch clock0Wire5 cClock.1
          (parts8To9 (part7Branch cAnc.1 cAnc.2
            (parts3To6 (ket (part2PostConfig init))))))‖ ^ 2 := by
  simp only [clockDefenseProb, defenseRegProb_eq_norm_sq]
  refine Finset.sum_congr rfl fun cAnc _ ↦ ?_
  rw [Finset.sum_eq_single (part2Readout (init 0) (init 1) (init 4))
    (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-! ### Higher-Energy (`|2⟩`) Support Invariance on Wires -/

/-- Any lifted 1-qubit gate preserves support on `y w = 2` for every wire `w`. -/
theorem qutritEval1_preserves_two {n : ℕ} (U : Gate 1) (w₀ w : Fin n) (ψ : Qutrits n)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y w = 2) :
    ∀ y, (qutritEval1 U w₀ ψ).ofLp y ≠ 0 → y w = 2 := by
  intro y hy
  rw [qutritEval1_apply] at hy
  by_cases hww : w₀ = w
  · subst hww
    by_cases hy2 : y w₀ = 2
    · exact hy2
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy2)] at hy
      have h0 : ψ.ofLp (Function.update y w₀ 0) = 0 := by
        by_contra hne; have := hψ _ hne; simp at this
      have h1 : ψ.ofLp (Function.update y w₀ 1) = 0 := by
        by_contra hne; have := hψ _ hne; simp at this
      simp [h0, h1] at hy
  · by_cases hy2 : y w₀ = 2
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy2 hn)] at hy; exact hψ y hy
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy2)] at hy
      by_contra hne2
      have h0 : ψ.ofLp (Function.update y w₀ 0) = 0 := by
        by_contra hne; have := hψ _ hne; rw [Function.update_of_ne (Ne.symm hww)] at this
        exact hne2 this
      have h1 : ψ.ofLp (Function.update y w₀ 1) = 0 := by
        by_contra hne; have := hψ _ hne; rw [Function.update_of_ne (Ne.symm hww)] at this
        exact hne2 this
      simp [h0, h1] at hy

/-- Any lifted 2-qubit gate preserves support on `y w = 2` for every wire `w`. -/
theorem qutritEval2_preserves_two {n : ℕ} (V : Gate 2) (w₀ w₁ w : Fin n) (h : w₀ ≠ w₁)
    (ψ : Qutrits n) (hψ : ∀ y, ψ.ofLp y ≠ 0 → y w = 2) :
    ∀ y, (qutritEval2 V w₀ w₁ h ψ).ofLp y ≠ 0 → y w = 2 := by
  intro y hy
  rw [qutritEval2_apply] at hy
  by_cases h2 : y w₀ = 2 ∨ y w₁ = 2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)] at hy; exact hψ y hy
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)] at hy
    by_contra hne2
    apply hy
    refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
    have hz : ψ.ofLp (Function.update (Function.update y w₀ (embedBit b₀))
        w₁ (embedBit b₁)) = 0 := by
      by_contra hne
      have h2' := hψ _ hne
      by_cases hw1 : w = w₁
      · subst hw1; rw [Function.update_self] at h2'; cases b₁ <;> simp at h2'
      · by_cases hw0 : w = w₀
        · subst hw0; rw [Function.update_of_ne hw1, Function.update_self] at h2'
          cases b₀ <;> simp at h2'
        · rw [Function.update_of_ne hw1, Function.update_of_ne hw0] at h2'; exact hne2 h2'
    rw [hz, mul_zero]

/-- `projBranch` preserves support on `y w = 2`. -/
theorem projBranch_preserves_two {n : ℕ} (w₀ w : Fin n) (b : Bool) (ψ : Qutrits n)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → y w = 2) :
    ∀ y, (projBranch w₀ b ψ).ofLp y ≠ 0 → y w = 2 := by
  intro y hy
  rw [projBranch_apply] at hy
  split_ifs at hy
  · exact hψ y hy
  · exact absurd rfl hy

/-- `parts3To6` preserves `y w = 2` on any wire `w`. -/
theorem parts3To6_preserves_two (w : Fin 5) (x : Fin 5 → QutritLevel) (hxw : x w = 2) :
    ∀ y, (parts3To6 (ket x)).ofLp y ≠ 0 → y w = 2 := by
  have hket : ∀ y, (ket x).ofLp y ≠ 0 → y w = 2 := by
    intro y hy; rw [ket_apply] at hy
    have hyx : y = x := by by_contra hne; simp [hne] at hy
    rw [hyx, hxw]
  simp only [parts3To6, part3StatePrep5, part4QPE5, part5InvQFT5, part6CtrlRot5,
    LinearIsometryEquiv.trans_apply]
  exact qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval1_preserves_two _ _ w _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval1_preserves_two _ _ w _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval1_preserves_two _ _ w _
    (qutritEval1_preserves_two _ _ w _
    (qutritEval1_preserves_two _ _ w _ hket))))))))))

/-- Helper: `parts3To6`, `part7Branch`, and `parts8To9` all preserve `y w = 2`. -/
theorem parts3To9_preserves_two (w : Fin 5) (x : Fin 5 → QutritLevel) (hxw : x w = 2)
    (ma mna : Bool) :
    ∀ y, (parts8To9 (part7Branch ma mna (parts3To6 (ket x)))).ofLp y ≠ 0 → y w = 2 := by
  have h36 := parts3To6_preserves_two w x hxw
  have h7 : ∀ y, (part7Branch ma mna (parts3To6 (ket x))).ofLp y ≠ 0 → y w = 2 := by
    simp only [part7Branch, part7Unitary, LinearIsometryEquiv.trans_apply]
    exact projBranch_preserves_two _ w _ _
      (projBranch_preserves_two _ w _ _
      (qutritEval2_preserves_two _ _ _ w _ _
      (qutritEval1_preserves_two _ _ w _ h36)))
  simp only [parts8To9, part8QFT5, part9InvQPE5, LinearIsometryEquiv.trans_apply]
  exact qutritEval1_preserves_two _ _ w _
    (qutritEval1_preserves_two _ _ w _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval1_preserves_two _ _ w _
    (qutritEval2_preserves_two _ _ _ w _ _
    (qutritEval1_preserves_two _ _ w _ h7)))))))

/-- If wire `clock0` starts in `|2⟩`, then `c_clock_defense` can never read `0` on `clock0`
(covers HEA on `clock0`, HEA on `clock0 + clock1`, and mixed `(2, 1)`). -/
theorem clockDefenseProb_clock0_hea_zero (init : Fin 5 → QutritLevel) (hc0 : init 2 = 2)
    (c1 : Bool) :
    clockDefenseProb init (false, c1) = 0 := by
  have hbranch : ∀ cAnc cB bOut, defendedHHLBranch init cAnc cB (false, c1) bOut = 0 := by
    intro cAnc cB bOut
    simp only [defendedHHLBranch]
    split_ifs
    · have h89 := parts3To9_preserves_two 2 (part2PostConfig init)
        (by simp [part2PostConfig, hc0]) cAnc.1 cAnc.2
      ext y
      simp only [projBranch_apply, WithLp.ofLp_zero, Pi.zero_apply]
      split_ifs with h1 h0 _
      · by_contra hne; have := h89 y hne; rw [this] at h0; simp at h0
      all_goals rfl
    · rfl
  simp [clockDefenseProb, defenseRegProb, defendedHHLProb, hbranch]

/-- If wire `clock1` starts in `|2⟩`, then `c_clock_defense` can never read `0` on `clock1`
(covers HEA on `clock1`, HEA on `clock0 + clock1`, and mixed `(1, 2)`). -/
theorem clockDefenseProb_clock1_hea_zero (init : Fin 5 → QutritLevel) (hc1 : init 3 = 2)
    (c0 : Bool) :
    clockDefenseProb init (c0, false) = 0 := by
  have hbranch : ∀ cAnc cB bOut, defendedHHLBranch init cAnc cB (c0, false) bOut = 0 := by
    intro cAnc cB bOut
    simp only [defendedHHLBranch]
    split_ifs
    · have h89 := parts3To9_preserves_two 3 (part2PostConfig init)
        (by simp [part2PostConfig, hc1]) cAnc.1 cAnc.2
      ext y
      simp only [projBranch_apply, WithLp.ofLp_zero, Pi.zero_apply]
      split_ifs with h1 _ _
      · by_contra hne; have := h89 y hne; rw [this] at h1; simp at h1
      all_goals rfl
    · rfl
  simp [clockDefenseProb, defenseRegProb, defendedHHLProb, hbranch]

end Papers.arxiv_2410_08010
