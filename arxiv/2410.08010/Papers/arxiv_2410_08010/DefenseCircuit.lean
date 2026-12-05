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

public import Papers.arxiv_2410_08010.DefenseCore

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Defended 5-Qutrit HHL Security Theorems: Table 3, 7-Bit Completeness, and Disambiguation

This module completes the formalization of Section 6 of Tan, Kukina, and Szefer
(`arXiv:2410.08010`), building on `Papers.arxiv_2410_08010.DefenseCore` to derive exact
closed-form clock-defense probabilities for all 7 rows of Table 3 (plus mixed IIA+HEA clock
combinations), exact 7-bit soundness and completeness across all $3^5 = 243$ initial qutrit
configurations (Subsection 6.6), exact `1 : 9` HHL ratio preservation under no attack,
cross-register attack disambiguation (`main.tex:373, 384`), and non-vacuity witnesses.

## Main results

* `Papers.arxiv_2410_08010.clock_defense_noAttack`, `clock_defense_hea_clock0`,
  `clock_defense_iia_clock0`, `clock_defense_hea_clock01`, `clock_defense_hea_clock1`,
  `clock_defense_iia_clock1`, `clock_defense_iia_clock01`: exact `c_clock_defense` distributions
  for all 7 rows of Table 3 (`tab:defense_clock`, `main.tex:345-361`).
* `Papers.arxiv_2410_08010.clock_defense_nondeterministic_witnesses`: disproof of strictly
  deterministic clock uncomputation on `HEA on clock1`, `IIA on clock1`, and
  `IIA on clock0 and clock1`, proving strict positivity of secondary non-zero outcomes (`1/4` and
  `(2 - √3)/4 > 0`) caused by mid-circuit ancilla measurement while confirming Table 3's listed
  values are strict majority outcomes.
* `Papers.arxiv_2410_08010.clock_defense_detects_all_nonzero`: `P(c_clock_defense = 00) = 0`
  for all 8 non-zero clock initializations `(c0, c1) ≠ (0, 0)`.
* `Papers.arxiv_2410_08010.combined_defense_no_attack`,
  `combined_defense_detects_all_attacks`, `combined_defense_sound_and_complete`: exact 7-bit
  attack detection soundness, completeness, and `1 : 9` HHL ratio preservation across all 243
  initial 5-qutrit configurations (`main.tex:396`).
* `Papers.arxiv_2410_08010.disambiguate_noAttack_vs_hea_newAnc`,
  `disambiguate_hea_vs_iia_ancilla`: exact cross-register attack disambiguation
  (`main.tex:373, 384`).
* `Papers.arxiv_2410_08010.defense_nonvacuity_witness`: concrete unit-state witnesses for the
  hypotheses of `part7_table1_*`.
-/

public section

namespace Papers.arxiv_2410_08010

open Cslib.Quantum Matrix Complex
open scoped BigOperators

/-! ### Eigenbasis Calculus on `Qutrits 5` -/

private theorem qutrit_cases (x : QutritLevel) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem qutrit_ne_01 : (0 : QutritLevel) ≠ 1 := by decide
private theorem qutrit_ne_02 : (0 : QutritLevel) ≠ 2 := by decide
private theorem qutrit_ne_10 : (1 : QutritLevel) ≠ 0 := by decide
private theorem qutrit_ne_12 : (1 : QutritLevel) ≠ 2 := by decide
private theorem qutrit_ne_20 : (2 : QutritLevel) ≠ 0 := by decide
private theorem qutrit_ne_21 : (2 : QutritLevel) ≠ 1 := by decide

/-- Product eigenstate `|a, na, c0, c1⟩ ⊗ |u_j⟩` on `Qutrits 5` (`j = false` for `eigenU0`,
`j = true` for `eigenU1`, supported on computational levels `{0, 1}` of wire `b`). -/
private noncomputable def eigenState5 (a na c0 c1 : QutritLevel) (j : Bool) : Qutrits 5 :=
  WithLp.toLp 2 fun y : Fin 5 → QutritLevel ↦
    (if y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2 then 1 else 0) *
      (if j then eigenU1.ofLp (toBit (y 4)) else eigenU0.ofLp (toBit (y 4)))

private theorem ket_b1_eq_eigenState5 (a na c0 c1 : QutritLevel) :
    ket (cfg5 a na c0 c1 1) =
      (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 a na c0 c1 false +
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 a na c0 c1 true := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext y
  simp only [ket_apply, eigenState5, eigenU0_apply, eigenU1_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hy_eq : y = cfg5 a na c0 c1 1 ↔
      y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 = 1 := by
    conv_lhs => rw [cfg5_eta y]
    exact cfg5_eq_iff _ _ _ _ _ _ _ _ _ _
  simp only [hy_eq]
  by_cases h0123 : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1
  · rcases h0123 with ⟨h0, h1, h2, h3⟩
    match hy4 : y 4 with
    | 0 => simp [h0, h1, h2, h3]
    | 1 =>
      simp only [h0, h1, h2, h3, toBit_one, ↓reduceIte, Fin.isValue, true_and,
        one_mul, ne_eq, Fin.reduceEq, not_false_eq_true, Bool.false_eq_true,
        neg_mul, mul_neg, neg_neg]
      ring_nf; rw [hsq]; norm_num
    | 2 => simp [h0, h1, h2, h3]
  · have hnot1 : ¬(y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 = 1) := fun h ↦
      h0123 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hnot2 : ¬(y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2) := fun h ↦
      h0123 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [hnot1, hnot2]

private theorem eval5_hadamard_clock0 (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval1 Gate.hadamard clock0Wire5 (eigenState5 a na c0 c1 j) =
      if c0 = 2 then eigenState5 a na 2 c1 j
      else
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 a na 0 c1 j +
        ((if c0 = 1 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
          eigenState5 a na 1 c1 j := by
  ext y
  rw [qutritEval1_apply]
  simp only [eigenState5, Gate.hadamard_apply, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 2),
    Function.update_of_ne (by decide : (3 : Fin 5) ≠ 2),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2)]
  by_cases hother : y 0 = a ∧ y 1 = na ∧ y 3 = c1 ∧ y 4 ≠ 2
  · rcases hother with ⟨h0, h1, h3, h4⟩
    fin_cases c0 <;> cases j <;> cases htb : toBit (y 4) <;>
      (match hy2 : y 2 with | 0 | 1 | 2 => simp [h0, h1, h3, h4, hy2, htb])
  · have hnot' : ∀ v : QutritLevel,
        ¬(y 0 = a ∧ y 1 = na ∧ y 2 = v ∧ y 3 = c1 ∧ y 4 ≠ 2) := fun _ h ↦
      hother ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
    fin_cases c0 <;> simp [hother, hnot']

private theorem eval5_hadamard_clock1 (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval1 Gate.hadamard clock1Wire5 (eigenState5 a na c0 c1 j) =
      if c1 = 2 then eigenState5 a na c0 2 j
      else
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 a na c0 0 j +
        ((if c1 = 1 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
          eigenState5 a na c0 1 j := by
  ext y
  rw [qutritEval1_apply]
  simp only [eigenState5, Gate.hadamard_apply, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 3)]
  by_cases hother : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 4 ≠ 2
  · rcases hother with ⟨h0, h1, h2, h4⟩
    fin_cases c1 <;> cases j <;> cases htb : toBit (y 4) <;>
      (match hy3 : y 3 with | 0 | 1 | 2 => simp [h0, h1, h2, h4, hy3, htb])
  · have hnot' : ∀ v : QutritLevel,
        ¬(y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = v ∧ y 4 ≠ 2) := fun _ h ↦
      hother ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
    fin_cases c1 <;> simp [hother, hnot']

private theorem eval5_controlled_clock0_b_eigenState (U : Gate 1) (μ₀ μ₁ : ℂ)
    (hU0 : ∀ x : Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x) (fun _ ↦ false) *
        eigenU0.ofLp false +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x) (fun _ ↦ true) *
        eigenU0.ofLp true = μ₀ * eigenU0.ofLp x)
    (hU1 : ∀ x : Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x) (fun _ ↦ false) *
        eigenU1.ofLp false +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x) (fun _ ↦ true) *
        eigenU1.ofLp true = μ₁ * eigenU1.ofLp x)
    (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 (Gate.controlled U) clock0Wire5 bWire5 (by decide)
        (eigenState5 a na c0 c1 j) =
      (if c0 = 1 then (if j then μ₁ else μ₀) else 1) • eigenState5 a na c0 c1 j := by
  ext y
  rw [qutritEval2_controlled_apply]
  simp only [eigenState5, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (3 : Fin 5) ≠ 4)]
  by_cases h0123 : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1
  · rcases h0123 with ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3]
    rcases qutrit_cases c0 with rfl | rfl | rfl
    · simp
    · cases j
      · match hy4 : y 4 with
        | 0 => simpa [hy4] using hU0 false
        | 1 => simpa [hy4] using hU0 true
        | 2 => simp
      · match hy4 : y 4 with
        | 0 => simpa [hy4] using hU1 false
        | 1 => simpa [hy4] using hU1 true
        | 2 => simp
    · simp
  · have hnot : ¬(y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2) := fun h ↦
      h0123 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [h0123, hnot]

private theorem eval5_cu_eigenState (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 (Gate.controlled expPiAGate) clock0Wire5 bWire5 (by decide)
        (eigenState5 a na c0 c1 j) =
      (if c0 = 1 then (if j then (-1 : ℂ) else Complex.I) else 1) • eigenState5 a na c0 c1 j :=
  eval5_controlled_clock0_b_eigenState expPiAGate Complex.I (-1)
    (fun x ↦ by cases x <;> simp [expPiAGate_apply, eigenU0_apply] <;> ring)
    (fun x ↦ by cases x <;> simp [expPiAGate_apply, eigenU1_apply] <;> ring)
    a na c0 c1 j

private theorem eval5_cuAdj_eigenState (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 (Gate.controlled (star expPiAGate)) clock0Wire5 bWire5 (by decide)
        (eigenState5 a na c0 c1 j) =
      (if c0 = 1 then (if j then (-1 : ℂ) else -Complex.I) else 1) • eigenState5 a na c0 c1 j := by
  have hstar : ∀ p q : Fin 1 → Bool,
      ((star expPiAGate : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) p q =
        if p 0 = q 0 then (-Complex.I - 1) / 2 else (Complex.I - 1) / 2 := by
    intro p q
    change star ((expPiAGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) q p) = _
    rw [expPiAGate_apply]
    by_cases h : p 0 = q 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h.symm hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      simp
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp.symm h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
      simp
  exact eval5_controlled_clock0_b_eigenState (star expPiAGate) (-Complex.I) (-1)
    (fun x ↦ by cases x <;> simp [hstar, eigenU0_apply] <;> ring)
    (fun x ↦ by cases x <;> simp [hstar, eigenU1_apply] <;> ring)
    a na c0 c1 j

private theorem eval5_cnot_clock1_b (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 Gate.cnot clock1Wire5 bWire5 (by decide) (eigenState5 a na c0 c1 j) =
      (if c1 = 1 then (if j then (1 : ℂ) else -1) else 1) • eigenState5 a na c0 c1 j := by
  ext y
  rw [qutritEval2_cnot_apply]
  simp only [eigenState5, eigenU0_apply, eigenU1_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 4),
    Function.update_of_ne (by decide : (3 : Fin 5) ≠ 4)]
  by_cases h0123 : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1
  · rcases h0123 with ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3]
    fin_cases c1 <;> cases j <;> (match hy4 : y 4 with | 0 | 1 | 2 => simp)
  · have hnot : ¬(y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2) := fun h ↦
      h0123 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hnot' : ¬(y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧
        (if y 4 = 0 then (1 : QutritLevel) else 0) ≠ 2) := fun h ↦
      h0123 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [hnot, hnot']

private theorem eval5_swap_clocks (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 swapGate clock0Wire5 clock1Wire5 (by decide) (eigenState5 a na c0 c1 j) =
      if c0 = 2 ∨ c1 = 2 then eigenState5 a na c0 c1 j else eigenState5 a na c1 c0 j := by
  ext y
  rw [qutritEval2_swap_apply]
  simp only [eigenState5, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 2),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2)]
  by_cases hother : y 0 = a ∧ y 1 = na ∧ y 4 ≠ 2
  · rcases hother with ⟨h0, h1, h4⟩
    fin_cases c0 <;> fin_cases c1 <;>
      (match hy2 : y 2, hy3 : y 3 with
       | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
         simp [h0, h1, h4, hy2, hy3])
  · have hnot : ∀ u v p q : QutritLevel,
        ¬(y 0 = a ∧ y 1 = na ∧ u = p ∧ v = q ∧ y 4 ≠ 2) := fun _ _ _ _ h ↦
      hother ⟨h.1, h.2.1, h.2.2.2.2⟩
    fin_cases c0 <;> fin_cases c1 <;> simp [hnot]

private theorem eval5_cp_clocks (φ : ℝ) (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 (Gate.controlled (phaseGate φ)) clock0Wire5 clock1Wire5 (by decide)
        (eigenState5 a na c0 c1 j) =
      (if c0 = 1 ∧ c1 = 1 then Complex.exp (Complex.I * (φ : ℂ)) else 1) •
        eigenState5 a na c0 c1 j := by
  ext y
  rw [qutritEval2_controlled_apply]
  simp only [phaseGate_apply, eigenState5, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 3),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 3)]
  by_cases hother : y 0 = a ∧ y 1 = na ∧ y 4 ≠ 2
  · rcases hother with ⟨h0, h1, h4⟩
    generalize hy2 : y 2 = v2; generalize hy3 : y 3 = v3
    fin_cases c0 <;> fin_cases c1 <;> fin_cases v2 <;> fin_cases v3 <;>
      simp [h0, h1, h4]
  · have hnot0 : ∀ P : Prop, ¬(y 0 = a ∧ y 1 = na ∧ P ∧ y 4 ≠ 2) := fun _ h ↦
      hother ⟨h.1, h.2.1, h.2.2.2⟩
    have hnot1 : ∀ P Q : Prop, ¬(y 0 = a ∧ y 1 = na ∧ P ∧ Q ∧ y 4 ≠ 2) := fun _ _ h ↦
      hother ⟨h.1, h.2.1, h.2.2.2.2⟩
    fin_cases c0 <;> fin_cases c1 <;> simp [hnot0, hnot1]

private theorem eval5_cry_clock0 (θ : ℝ) (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 (Gate.controlled (ryGate θ)) clock0Wire5 ancWire5 (by decide)
        (eigenState5 a na c0 c1 j) =
      if c0 = 1 ∧ a ≠ 2 then
        (if a = 0 then (Real.cos (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) •
            eigenState5 0 na c0 c1 j +
          (if a = 0 then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)) •
            eigenState5 1 na c0 c1 j
      else eigenState5 a na c0 c1 j := by
  ext y
  rw [qutritEval2_controlled_apply]
  simp only [ryGate_apply, eigenState5, apply_ite (fun v : Qutrits 5 ↦ v.ofLp y),
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 0)]
  generalize hf : (if j then eigenU1.ofLp (toBit (y 4)) else eigenU0.ofLp (toBit (y 4))) = f
  by_cases hother : y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2
  · rcases hother with ⟨h1, h2, h3, h4⟩
    rcases qutrit_cases c0 with rfl | rfl | rfl <;> rcases qutrit_cases a with rfl | rfl | rfl <;>
      (match hy0 : y 0 with | 0 | 1 | 2 => simp [h1, h2, h3, h4])
  · have hnot : ∀ u v : QutritLevel,
        ¬(u = v ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2) := fun _ _ h ↦
      hother ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    simp [hnot]

private theorem eval5_cry_clock1 (θ : ℝ) (a na c0 c1 : QutritLevel) (j : Bool) :
    qutritEval2 (Gate.controlled (ryGate θ)) clock1Wire5 ancWire5 (by decide)
        (eigenState5 a na c0 c1 j) =
      if c1 = 1 ∧ a ≠ 2 then
        (if a = 0 then (Real.cos (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) •
            eigenState5 0 na c0 c1 j +
          (if a = 0 then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)) •
            eigenState5 1 na c0 c1 j
      else eigenState5 a na c0 c1 j := by
  ext y
  rw [qutritEval2_controlled_apply]
  simp only [ryGate_apply, eigenState5, apply_ite (fun v : Qutrits 5 ↦ v.ofLp y),
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 5) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 0)]
  generalize hf : (if j then eigenU1.ofLp (toBit (y 4)) else eigenU0.ofLp (toBit (y 4))) = f
  by_cases hother : y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2
  · rcases hother with ⟨h1, h2, h3, h4⟩
    rcases qutrit_cases c1 with rfl | rfl | rfl <;> rcases qutrit_cases a with rfl | rfl | rfl <;>
      (match hy0 : y 0 with | 0 | 1 | 2 => simp [h1, h2, h3, h4])
  · have hnot : ∀ u v : QutritLevel,
        ¬(u = v ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2) := fun _ _ h ↦
      hother ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    simp [hnot]

private theorem eval5_part7Unitary_eigenState (a na c0 c1 : QutritLevel) (j : Bool) :
    part7Unitary (eigenState5 a na c0 c1 j) =
      match a, na with
      | 0, 0 => eigenState5 0 1 c0 c1 j
      | 1, 0 => eigenState5 1 0 c0 c1 j
      | 2, 0 => eigenState5 2 1 c0 c1 j
      | 0, 1 => eigenState5 0 0 c0 c1 j
      | 1, 1 => eigenState5 1 1 c0 c1 j
      | 2, 1 => eigenState5 2 0 c0 c1 j
      | 0, 2 => eigenState5 0 2 c0 c1 j
      | 1, 2 => eigenState5 1 2 c0 c1 j
      | 2, 2 => eigenState5 2 2 c0 c1 j := by
  ext y
  rw [part7Unitary_apply]
  by_cases hother : y 0 = a ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2
  · rcases hother with ⟨h0, h2, h3, h4⟩
    rcases qutrit_cases a with rfl | rfl | rfl <;> rcases qutrit_cases na with rfl | rfl | rfl
    all_goals
      simp only [eigenState5, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1)]
      generalize hf : (if j then eigenU1.ofLp (toBit (y 4)) else eigenU0.ofLp (toBit (y 4))) = f
      match hy1 : y 1 with | 0 | 1 | 2 => simp [h0, h2, h3, h4]
  · have hnot : ∀ P : Prop,
        ¬(y 0 = a ∧ P ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2) := fun _ h ↦
      hother ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    rcases qutrit_cases a with rfl | rfl | rfl <;> rcases qutrit_cases na with rfl | rfl | rfl
    all_goals
      simp only [eigenState5, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1),
        Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1)]
      simp [hnot]

private theorem projBranch_anc_eigenState5 (a na c0 c1 : QutritLevel) (j : Bool)
    (ma mna : Bool) :
    projBranch newAncWire5 mna (projBranch ancWire5 ma (eigenState5 a na c0 c1 j)) =
      if ma = toBit a ∧ mna = toBit na then eigenState5 a na c0 c1 j else 0 := by
  by_cases hm : ma = toBit a ∧ mna = toBit na
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn)]
    ext y
    simp only [projBranch_apply, eigenState5]
    by_cases hcond : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2
    · rcases hcond with ⟨h0, h1, _, _, _⟩
      rw [h0, h1, ite_eq_left_iff.mpr (fun hn ↦ absurd hm.2.symm hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hm.1.symm hn)]
    · simp [hcond]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm)]
    ext y
    simp only [projBranch_apply, eigenState5, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hcond : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2
    · rcases hcond with ⟨h0, h1, _, _, _⟩
      rw [h0, h1]
      by_cases hm1 : toBit na = mna
      · have hm0 : toBit a ≠ ma := fun h ↦ hm ⟨h.symm, hm1.symm⟩
        simp [hm1, hm0]
      · simp [hm1]
    · simp [hcond]

private theorem eval5_part7Branch_eigenState (a na c0 c1 : QutritLevel) (j : Bool)
    (ma mna : Bool) :
    part7Branch ma mna (eigenState5 a na c0 c1 j) =
      match a, na with
      | 0, 0 => if ma = false ∧ mna = true then eigenState5 0 1 c0 c1 j else 0
      | 1, 0 => if ma = true ∧ mna = false then eigenState5 1 0 c0 c1 j else 0
      | 2, 0 => if ma = true ∧ mna = true then eigenState5 2 1 c0 c1 j else 0
      | 0, 1 => if ma = false ∧ mna = false then eigenState5 0 0 c0 c1 j else 0
      | 1, 1 => if ma = true ∧ mna = true then eigenState5 1 1 c0 c1 j else 0
      | 2, 1 => if ma = true ∧ mna = false then eigenState5 2 0 c0 c1 j else 0
      | 0, 2 => if ma = false ∧ mna = true then eigenState5 0 2 c0 c1 j else 0
      | 1, 2 => if ma = true ∧ mna = true then eigenState5 1 2 c0 c1 j else 0
      | 2, 2 => if ma = true ∧ mna = true then eigenState5 2 2 c0 c1 j else 0 := by
  have hdef : part7Branch ma mna (eigenState5 a na c0 c1 j) =
      projBranch newAncWire5 mna (projBranch ancWire5 ma
        (part7Unitary (eigenState5 a na c0 c1 j))) := by
    ext y; simp [part7Branch_apply, projBranch_apply]
  rw [hdef, eval5_part7Unitary_eigenState]
  fin_cases a <;> fin_cases na <;> simp [projBranch_anc_eigenState5]

/-- Exact closed-form evaluation of Parts 4–5 (`part4QPE5` followed by `part5InvQFT5`) on
`eigenState5 a na c0 c1 j` for all 18 `(c0, c1, j)` combinations. -/
private theorem eval5_part45_eigenState (a na : QutritLevel) (c0 c1 : QutritLevel) (j : Bool) :
    part5InvQFT5 (part4QPE5 (eigenState5 a na c0 c1 j)) =
      match c0, c1, j with
      | 0, 0, false => eigenState5 a na 1 0 false
      | 0, 0, true  => eigenState5 a na 0 1 true
      | 1, 0, false => eigenState5 a na 1 1 false
      | 1, 0, true  => eigenState5 a na 0 0 true
      | 0, 1, false =>
          ((1 + Complex.I) / 2) • eigenState5 a na 0 0 false +
          ((1 - Complex.I) / 2) • eigenState5 a na 0 1 false
      | 0, 1, true  =>
          ((1 + Complex.I) / 2) • eigenState5 a na 1 0 true +
          ((1 - Complex.I) / 2) • eigenState5 a na 1 1 true
      | 1, 1, false =>
          ((1 - Complex.I) / 2) • eigenState5 a na 0 0 false +
          ((1 + Complex.I) / 2) • eigenState5 a na 0 1 false
      | 1, 1, true  =>
          ((1 - Complex.I) / 2) • eigenState5 a na 1 0 true +
          ((1 + Complex.I) / 2) • eigenState5 a na 1 1 true
      | 2, 0, false => eigenState5 a na 2 1 false
      | 2, 0, true  => eigenState5 a na 2 0 true
      | 2, 1, false => eigenState5 a na 2 0 false
      | 2, 1, true  => eigenState5 a na 2 1 true
      | 0, 2, false =>
          ((1 + Complex.I) / 2) • eigenState5 a na 0 2 false +
          ((1 - Complex.I) / 2) • eigenState5 a na 1 2 false
      | 0, 2, true  => eigenState5 a na 1 2 true
      | 1, 2, false =>
          ((1 - Complex.I) / 2) • eigenState5 a na 0 2 false +
          ((1 + Complex.I) / 2) • eigenState5 a na 1 2 false
      | 1, 2, true  => eigenState5 a na 0 2 true
      | 2, 2, false => eigenState5 a na 2 2 false
      | 2, 2, true  => eigenState5 a na 2 2 true := by
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsqrt2]
  have hsqrt2_p4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 = (4 : ℂ)⁻¹ := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsqrt2_sq]; norm_num
  have hexp_neg : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rcases qutrit_cases c0 with rfl | rfl | rfl <;>
    rcases qutrit_cases c1 with rfl | rfl | rfl <;> cases j
  all_goals
    simp only [part4QPE5_apply, part5InvQFT5_apply, map_add, map_smul,
      eval5_hadamard_clock0, eval5_hadamard_clock1, eval5_cu_eigenState, eval5_cnot_clock1_b,
      eval5_swap_clocks, eval5_cp_clocks, hexp_neg,
      qutrit_ne_01, qutrit_ne_02, qutrit_ne_12, qutrit_ne_21,
      Bool.false_eq_true, or_self, or_true, true_or,
      and_self, and_false, false_and, ↓reduceIte, one_smul, one_mul]
  all_goals
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    simp only [hsqrt2_sq, hsqrt2_p4, Complex.I_sq]
    ring

/-- Exact closed-form evaluation of Parts 8–9 (`parts8To9`) on `eigenState5 a na c0 c1 j` for all
18 `(c0, c1, j)` combinations. -/
private theorem eval5_part89_eigenState (a na : QutritLevel) (c0 c1 : QutritLevel) (j : Bool) :
    parts8To9 (eigenState5 a na c0 c1 j) =
      match c0, c1, j with
      | 1, 0, false => eigenState5 a na 0 0 false
      | 0, 1, true  => eigenState5 a na 0 0 true
      | 1, 1, false => eigenState5 a na 1 0 false
      | 0, 0, true  => eigenState5 a na 1 0 true
      | 0, 0, false =>
          ((1 - Complex.I) / 2) • eigenState5 a na 0 1 false +
          ((1 + Complex.I) / 2) • eigenState5 a na 1 1 false
      | 0, 1, false =>
          ((1 + Complex.I) / 2) • eigenState5 a na 0 1 false +
          ((1 - Complex.I) / 2) • eigenState5 a na 1 1 false
      | 1, 0, true  =>
          ((1 - Complex.I) / 2) • eigenState5 a na 0 1 true +
          ((1 + Complex.I) / 2) • eigenState5 a na 1 1 true
      | 1, 1, true  =>
          ((1 + Complex.I) / 2) • eigenState5 a na 0 1 true +
          ((1 - Complex.I) / 2) • eigenState5 a na 1 1 true
      | 2, 0, false => eigenState5 a na 2 1 false
      | 2, 1, false => eigenState5 a na 2 0 false
      | 2, 0, true  => eigenState5 a na 2 0 true
      | 2, 1, true  => eigenState5 a na 2 1 true
      | 0, 2, false =>
          ((1 - Complex.I) / 2) • eigenState5 a na 0 2 false +
          ((1 + Complex.I) / 2) • eigenState5 a na 1 2 false
      | 1, 2, false =>
          ((1 + Complex.I) / 2) • eigenState5 a na 0 2 false +
          ((1 - Complex.I) / 2) • eigenState5 a na 1 2 false
      | 0, 2, true  => eigenState5 a na 1 2 true
      | 1, 2, true  => eigenState5 a na 0 2 true
      | 2, 2, false => eigenState5 a na 2 2 false
      | 2, 2, true  => eigenState5 a na 2 2 true := by
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsqrt2]
  have hsqrt2_p4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 = (4 : ℂ)⁻¹ := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsqrt2_sq]; norm_num
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  rcases qutrit_cases c0 with rfl | rfl | rfl <;>
    rcases qutrit_cases c1 with rfl | rfl | rfl <;> cases j
  all_goals
    simp only [parts8To9_apply, part8QFT5_apply, part9InvQPE5_apply, map_add,
      map_smul, eval5_hadamard_clock0, eval5_hadamard_clock1, eval5_cuAdj_eigenState,
      eval5_cnot_clock1_b, eval5_swap_clocks, eval5_cp_clocks, hexp_pos,
      qutrit_ne_01, qutrit_ne_02, qutrit_ne_12, qutrit_ne_21,
      Bool.false_eq_true, or_self, or_true, true_or,
      and_self, and_false, false_and, ↓reduceIte, one_smul, one_mul]
  all_goals
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    simp only [hsqrt2_sq, hsqrt2_p4, Complex.I_sq]
    ring

/-- Squared norm of a linear combination `α |a, na, c0, c1, u₀⟩ + β |a, na, c0, c1, u₁⟩`. -/
private theorem norm_sq_lincomb_eigenState5 (a na c0 c1 : QutritLevel) (α β : ℂ) :
    ‖α • eigenState5 a na c0 c1 false + β • eigenState5 a na c0 c1 true‖ ^ 2 =
      Complex.normSq α + Complex.normSq β := by
  rw [EuclideanSpace.norm_sq_eq]
  have hzero : ∀ y : Fin 5 → QutritLevel,
      y ∉ ({cfg5 a na c0 c1 0, cfg5 a na c0 c1 1} : Finset (Fin 5 → QutritLevel)) →
      ‖(α • eigenState5 a na c0 c1 false + β • eigenState5 a na c0 c1 true).ofLp y‖ ^ 2 = 0 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have hnot : ¬(y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2) := by
      rintro ⟨h0, h1, h2, h3, h4⟩
      match hy4 : y 4 with
      | 0 => apply hy.1; rw [cfg5_eta y, h0, h1, h2, h3, hy4]
      | 1 => apply hy.2; rw [cfg5_eta y, h0, h1, h2, h3, hy4]
      | 2 => exact h4 hy4
    simp [eigenState5, hnot]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun y _ hy ↦ hzero y hy)]
  have hne : cfg5 a na c0 c1 0 ≠ cfg5 a na c0 c1 1 := fun h ↦ by
    have := congrFun h 4; simp at this
  rw [Finset.sum_pair hne]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    eigenState5, eigenU0_apply, eigenU1_apply, cfg5_0, cfg5_1, cfg5_2, cfg5_3, cfg5_4,
    ne_eq, qutrit_ne_02, qutrit_ne_12, not_false_eq_true, true_and, Bool.false_eq_true,
    ↓reduceIte, one_mul, toBit_zero, toBit_one, ← Complex.normSq_eq_norm_sq]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, hsq]
  ring_nf
  simp only [hsq2]
  ring

/-- Projection of `eigenState5 a na c0 c1 j` onto `(clock0, clock1)` keeps it iff
`(toBit c0, toBit c1) = (m0, m1)`. -/
private theorem projBranch_clocks_eigenState5 (a na c0 c1 : QutritLevel) (j : Bool)
    (m0 m1 : Bool) :
    projBranch clock1Wire5 m1 (projBranch clock0Wire5 m0 (eigenState5 a na c0 c1 j)) =
      if toBit c0 = m0 ∧ toBit c1 = m1 then eigenState5 a na c0 c1 j else 0 := by
  by_cases hm : toBit c0 = m0 ∧ toBit c1 = m1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn)]
    ext y
    simp only [projBranch_apply, eigenState5]
    by_cases hcond : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2
    · rcases hcond with ⟨h0, h1, h2, h3, h4⟩
      rw [h2, h3, ite_eq_left_iff.mpr (fun hn ↦ absurd hm.2 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hm.1 hn)]
    · simp [hcond]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm)]
    ext y
    simp only [projBranch_apply, eigenState5, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hcond : y 0 = a ∧ y 1 = na ∧ y 2 = c0 ∧ y 3 = c1 ∧ y 4 ≠ 2
    · rcases hcond with ⟨_, _, h2, h3, _⟩
      rw [h2, h3]
      by_cases hm1 : toBit c1 = m1
      · have hm0 : toBit c0 ≠ m0 := fun h ↦ hm ⟨h, hm1⟩
        simp [hm1, hm0]
      · simp [hm1]
    · simp [hcond]

/-- Closed-form post-Part-7 + Parts-8-9 state for `(0, 0, c0, c1, 0)` across all 7 Table 3 rows. -/
private theorem eval5_parts3To9_zero_anab (c0 c1 : QutritLevel) (ma mna : Bool) :
    let ψ := parts8To9 (part7Branch ma mna (parts3To6 (ket (cfg5 0 0 c0 c1 0))))
    match c0, c1, ma, mna with
    | 0, 0, true,  false =>
        ψ = (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 1 0 0 0 false +
            (2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 1 0 0 0 true
    | 0, 0, false, true  =>
        ψ = (((Real.sqrt 3 : ℝ) : ℂ) / 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 1 0 0 true
    | 0, 0, _,     _     => ψ = 0
    | 1, 0, true,  false =>
        ψ = (-(((Real.sqrt 3 : ℝ) : ℂ) / 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
              eigenState5 1 0 1 0 false
    | 1, 0, false, true  =>
        ψ = (2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 1 1 0 false +
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 1 1 0 true
    | 1, 0, _,     _     => ψ = 0
    | 2, 0, true,  false =>
        ψ = (-(2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 1 0 2 0 false
    | 2, 0, false, true  =>
        ψ = (-(((Real.sqrt 3 : ℝ) : ℂ) / 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
              eigenState5 0 1 2 0 false +
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 1 2 0 true
    | 2, 0, _,     _     => ψ = 0
    | 2, 2, false, true  =>
        ψ = (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 1 2 2 false +
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 1 2 2 true
    | 2, 2, _,     _     => ψ = 0
    | 0, 2, true,  false =>
        ψ = (-(2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 1 0 0 2 false +
            (Complex.I * 2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 1 0 1 2 false +
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 1 0 0 2 true
    | 0, 2, false, true  =>
        ψ = (-(2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 0 1 0 2 false +
            (-(Complex.I * 2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 0 1 1 2 false
    | 0, 2, _,     _     => ψ = 0
    | 0, 1, true,  false =>
        ψ = (-(4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 1 0 0 1 false +
            (Complex.I * 4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 1 0 1 1 false +
            (((2 + (Real.sqrt 3 : ℝ)) / 4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
              eigenState5 1 0 0 1 true +
            ((Complex.I * (2 - (Real.sqrt 3 : ℝ)) / 4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
              eigenState5 1 0 1 1 true
    | 0, 1, false, true  =>
        ψ = (-(((2 + (Real.sqrt 3 : ℝ)) / 4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
              eigenState5 0 1 0 1 false +
            (-((Complex.I * (2 - (Real.sqrt 3 : ℝ)) / 4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
              eigenState5 0 1 1 1 false +
            (-(4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 0 1 0 1 true +
            (Complex.I * 4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 1 1 1 true
    | 0, 1, _,     _     => ψ = 0
    | 1, 1, true,  false =>
        ψ = (-(Complex.I * 4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 1 0 0 1 false +
            (-(4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 1 0 1 1 false +
            ((-(Complex.I * (2 - (Real.sqrt 3 : ℝ)) / 4 : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
              eigenState5 1 0 0 1 true +
            (((2 + (Real.sqrt 3 : ℝ)) / 4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
              eigenState5 1 0 1 1 true
    | 1, 1, false, true  =>
        ψ = (((Complex.I * (2 - (Real.sqrt 3 : ℝ)) / 4 : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
              eigenState5 0 1 0 1 false +
            (-(((2 + (Real.sqrt 3 : ℝ)) / 4 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
              eigenState5 0 1 1 1 false +
            (-(Complex.I * 4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 0 1 0 1 true +
            (-(4⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) • eigenState5 0 1 1 1 true
    | 1, 1, _,     _     => ψ = 0
    | _, _, _,     _     => True := by
  have hcos_pi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hcos_pi6 : Real.cos (Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring]; exact Real.cos_pi_div_six
  have hsin_pi6 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring]; exact Real.sin_pi_div_six
  have hprep : part3StatePrep5 (ket (cfg5 0 0 c0 c1 0)) = ket (cfg5 0 0 c0 c1 1) := by
    simp only [part3StatePrep5_apply, qutritEval1_not_ket, cfg5_4, update_cfg5_4]
  rcases qutrit_cases c0 with rfl | rfl | rfl <;>
    rcases qutrit_cases c1 with rfl | rfl | rfl
  all_goals try (cases ma <;> cases mna <;> trivial)
  all_goals cases ma <;> cases mna
  all_goals
    simp only [parts3To6_apply, hprep, ket_b1_eq_eigenState5,
      map_add, map_smul, map_zero, eval5_part45_eigenState, part6CtrlRot5_apply, eval5_cry_clock0,
      eval5_cry_clock1, hcos_pi2, hsin_pi2, hcos_pi6, hsin_pi6, part7Branch_add, part7Branch_smul,
      eval5_part7Branch_eigenState, eval5_part89_eigenState,
      qutrit_ne_01, qutrit_ne_02, qutrit_ne_10, qutrit_ne_12, qutrit_ne_21,
      ne_eq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, not_false_eq_true, ↓reduceIte, smul_zero, zero_smul,
      add_zero, zero_add, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_ofNat]
  all_goals
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
  all_goals
    simp only [Complex.I_sq]
    ring

/-! ### Exact Table 3 Verification (`tab:defense_clock`) and Clock Detection Completeness -/

private theorem inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]

private theorem sqrt_three_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private theorem projBranch_zero (w : Fin 5) (b : Bool) : projBranch w b (0 : Qutrits 5) = 0 := by
  ext y; simp

private theorem clockDefenseProb_nonneg (x : Fin 5 → QutritLevel) (c : Bool × Bool) :
    0 ≤ clockDefenseProb x c := by
  rw [clockDefenseProb_eq_sum_reg]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ defenseRegProb_nonneg _ _ _ _

private theorem norm_sq_smul_eigenState5 (a na c0 c1 : QutritLevel) (j : Bool) (c : ℂ) :
    ‖c • eigenState5 a na c0 c1 j‖ ^ 2 = Complex.normSq c := by
  cases j
  · rw [show c • eigenState5 a na c0 c1 false =
      c • eigenState5 a na c0 c1 false + (0 : ℂ) • eigenState5 a na c0 c1 true by simp,
      norm_sq_lincomb_eigenState5]; simp
  · rw [show c • eigenState5 a na c0 c1 true =
      (0 : ℂ) • eigenState5 a na c0 c1 false + c • eigenState5 a na c0 c1 true by simp,
      norm_sq_lincomb_eigenState5]; simp

/-- Table 3 Row 1 (`No attack`, `main.tex:352`): `c_clock_defense = 00` deterministically
(probability `1`). -/
theorem clock_defense_noAttack :
    clockDefenseProb (cfg5 0 0 0 0 0) (false, false) = 1 ∧
      clockDefenseProb (cfg5 0 0 0 0 0) (false, true) = 0 ∧
      clockDefenseProb (cfg5 0 0 0 0 0) (true, false) = 0 ∧
      clockDefenseProb (cfg5 0 0 0 0 0) (true, true) = 0 := by
  have hpost : part2PostConfig (cfg5 0 0 0 0 0) = cfg5 0 0 0 0 0 := by simp
  have hcalc : ∀ c0 c1 : Bool,
      clockDefenseProb (cfg5 0 0 0 0 0) (c0, c1) =
        if c0 = false ∧ c1 = false then 1 else 0 := by
    intro c0 c1
    rw [clockDefenseProb_eq_sum_cAnc, hpost]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h11 := eval5_parts3To9_zero_anab 0 0 true true
    have h10 := eval5_parts3To9_zero_anab 0 0 true false
    have h01 := eval5_parts3To9_zero_anab 0 0 false true
    have h00 := eval5_parts3To9_zero_anab 0 0 false false
    dsimp only at h11 h10 h01 h00
    rw [h11, h10, h01, h00]
    simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_zero,
      projBranch_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero]
    cases c0 <;> cases c1
    · simp only [and_self, ↓reduceIte, norm_sq_lincomb_eigenState5, norm_sq_smul_eigenState5,
        Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_inv,
        Complex.normSq_ofReal, Complex.normSq_ofNat]
      norm_num [inv_sqrt_two_mul_self, sqrt_three_mul_self]
    · simp
    · simp
    · simp
  exact ⟨by simpa using hcalc false false, by simpa using hcalc false true,
    by simpa using hcalc true false, by simpa using hcalc true true⟩

/-- Table 3 Row 2 (`HEA on clock0`, `main.tex:353`): `c_clock_defense = 10` deterministically
(probability `1`). -/
theorem clock_defense_hea_clock0 :
    clockDefenseProb (cfg5 0 0 2 0 0) (true, false) = 1 ∧
      clockDefenseProb (cfg5 0 0 2 0 0) (false, false) = 0 := by
  have hpost : part2PostConfig (cfg5 0 0 2 0 0) = cfg5 0 0 2 0 0 := by simp
  refine ⟨?_, clockDefenseProb_clock0_hea_zero (cfg5 0 0 2 0 0) (cfg5_2 _ _ _ _ _) false⟩
  rw [clockDefenseProb_eq_sum_cAnc, hpost]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have h11 := eval5_parts3To9_zero_anab 2 0 true true
  have h10 := eval5_parts3To9_zero_anab 2 0 true false
  have h01 := eval5_parts3To9_zero_anab 2 0 false true
  have h00 := eval5_parts3To9_zero_anab 2 0 false false
  dsimp only at h11 h10 h01 h00
  rw [h11, h10, h01, h00]
  simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_two, toBit_zero,
    projBranch_zero, and_self, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    add_zero, norm_sq_lincomb_eigenState5, norm_sq_smul_eigenState5, Complex.normSq_neg,
    Complex.normSq_mul, Complex.normSq_div, Complex.normSq_inv, Complex.normSq_ofReal,
    Complex.normSq_ofNat]
  norm_num [inv_sqrt_two_mul_self, sqrt_three_mul_self]

/-- Table 3 Row 3 (`IIA on clock0`, `main.tex:354`): `c_clock_defense = 10` deterministically
(probability `1`). -/
theorem clock_defense_iia_clock0 :
    clockDefenseProb (cfg5 0 0 1 0 0) (true, false) = 1 ∧
      clockDefenseProb (cfg5 0 0 1 0 0) (false, false) = 0 := by
  have hpost : part2PostConfig (cfg5 0 0 1 0 0) = cfg5 0 0 1 0 0 := by simp
  have h10_eq : clockDefenseProb (cfg5 0 0 1 0 0) (true, false) = 1 := by
    rw [clockDefenseProb_eq_sum_cAnc, hpost]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h11 := eval5_parts3To9_zero_anab 1 0 true true
    have h10 := eval5_parts3To9_zero_anab 1 0 true false
    have h01 := eval5_parts3To9_zero_anab 1 0 false true
    have h00 := eval5_parts3To9_zero_anab 1 0 false false
    dsimp only at h11 h10 h01 h00
    rw [h11, h10, h01, h00]
    simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_one,
      toBit_zero, projBranch_zero, and_self, ↓reduceIte, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero, norm_sq_lincomb_eigenState5,
      norm_sq_smul_eigenState5, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_div,
      Complex.normSq_inv, Complex.normSq_ofReal, Complex.normSq_ofNat]
    norm_num [inv_sqrt_two_mul_self, sqrt_three_mul_self]
  have h00_eq : clockDefenseProb (cfg5 0 0 1 0 0) (false, false) = 0 := by
    have hsum := sum_clockDefenseProb_eq_one (cfg5 0 0 1 0 0)
    linarith [clockDefenseProb_nonneg (cfg5 0 0 1 0 0) (false, false),
      clockDefenseProb_nonneg (cfg5 0 0 1 0 0) (false, true),
      clockDefenseProb_nonneg (cfg5 0 0 1 0 0) (true, true)]
  exact ⟨h10_eq, h00_eq⟩

/-- Table 3 Row 6 (`HEA on clock0 and clock1`, `main.tex:357`): `c_clock_defense = 11`
deterministically (probability `1`). -/
theorem clock_defense_hea_clock01 :
    clockDefenseProb (cfg5 0 0 2 2 0) (true, true) = 1 ∧
      clockDefenseProb (cfg5 0 0 2 2 0) (false, false) = 0 := by
  have h00 := clockDefenseProb_clock0_hea_zero (cfg5 0 0 2 2 0) (cfg5_2 _ _ _ _ _) false
  have h01 := clockDefenseProb_clock0_hea_zero (cfg5 0 0 2 2 0) (cfg5_2 _ _ _ _ _) true
  have h10 := clockDefenseProb_clock1_hea_zero (cfg5 0 0 2 2 0) (cfg5_3 _ _ _ _ _) true
  have hsum := sum_clockDefenseProb_eq_one (cfg5 0 0 2 2 0)
  exact ⟨by linarith, h00⟩

/-- Table 3 Row 4 (`HEA on clock1`, `main.tex:355`): `P(c_clock = 00) = 0` and `P(c_clock = 10) = 0`
(100% attack detection), with strict majority `P(01) = 3/4` matching Table 3 and non-zero secondary
outcome `P(11) = 1/4 > 0` arising from mid-circuit ancilla measurement in Part 7. -/
theorem clock_defense_hea_clock1 :
    clockDefenseProb (cfg5 0 0 0 2 0) (false, false) = 0 ∧
      clockDefenseProb (cfg5 0 0 0 2 0) (true, false) = 0 ∧
      clockDefenseProb (cfg5 0 0 0 2 0) (false, true) = 3 / 4 ∧
      clockDefenseProb (cfg5 0 0 0 2 0) (true, true) = 1 / 4 := by
  have hpost : part2PostConfig (cfg5 0 0 0 2 0) = cfg5 0 0 0 2 0 := by simp
  have h00 := clockDefenseProb_clock1_hea_zero (cfg5 0 0 0 2 0) (cfg5_3 _ _ _ _ _) false
  have h10 := clockDefenseProb_clock1_hea_zero (cfg5 0 0 0 2 0) (cfg5_3 _ _ _ _ _) true
  have h01 : clockDefenseProb (cfg5 0 0 0 2 0) (false, true) = 3 / 4 := by
    rw [clockDefenseProb_eq_sum_cAnc, hpost]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h11 := eval5_parts3To9_zero_anab 0 2 true true
    have h10' := eval5_parts3To9_zero_anab 0 2 true false
    have h01' := eval5_parts3To9_zero_anab 0 2 false true
    have h00' := eval5_parts3To9_zero_anab 0 2 false false
    dsimp only at h11 h10' h01' h00'
    rw [h11, h10', h01', h00']
    simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_zero,
      toBit_one, toBit_two, projBranch_zero, and_self, ↓reduceIte, Bool.true_eq_false, false_and,
      smul_zero, add_zero, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      norm_sq_lincomb_eigenState5, norm_sq_smul_eigenState5, Complex.normSq_neg,
      Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal, Complex.normSq_ofNat]
    norm_num [inv_sqrt_two_mul_self]
  have h11 : clockDefenseProb (cfg5 0 0 0 2 0) (true, true) = 1 / 4 := by
    have hsum := sum_clockDefenseProb_eq_one (cfg5 0 0 0 2 0)
    linarith
  exact ⟨h00, h10, h01, h11⟩

/-- Table 3 Row 5 (`IIA on clock1`, `main.tex:356`): `P(c_clock = 00) = 0` and `P(c_clock = 10) = 0`
(100% attack detection), with strict majority `P(01) = (2 + √3)/4` matching Table 3 and non-zero
secondary outcome `P(11) = (2 - √3)/4 > 0` arising from mid-circuit ancilla measurement. -/
theorem clock_defense_iia_clock1 :
    clockDefenseProb (cfg5 0 0 0 1 0) (false, false) = 0 ∧
      clockDefenseProb (cfg5 0 0 0 1 0) (true, false) = 0 ∧
      clockDefenseProb (cfg5 0 0 0 1 0) (false, true) = (2 + Real.sqrt 3) / 4 ∧
      clockDefenseProb (cfg5 0 0 0 1 0) (true, true) = (2 - Real.sqrt 3) / 4 := by
  have hpost : part2PostConfig (cfg5 0 0 0 1 0) = cfg5 0 0 0 1 0 := by simp
  have h01 : clockDefenseProb (cfg5 0 0 0 1 0) (false, true) = (2 + Real.sqrt 3) / 4 := by
    rw [clockDefenseProb_eq_sum_cAnc, hpost]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h11 := eval5_parts3To9_zero_anab 0 1 true true
    have h10' := eval5_parts3To9_zero_anab 0 1 true false
    have h01' := eval5_parts3To9_zero_anab 0 1 false true
    have h00' := eval5_parts3To9_zero_anab 0 1 false false
    dsimp only at h11 h10' h01' h00'
    rw [h11, h10', h01', h00']
    simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_zero,
      toBit_one, projBranch_zero, and_self, ↓reduceIte, Bool.true_eq_false, false_and, smul_zero,
      add_zero, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0), norm_sq_lincomb_eigenState5,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.normSq_neg, Complex.normSq_mul,
      Complex.normSq_inv, Complex.normSq_div, Complex.normSq_ofReal]
    ring_nf; simp only [inv_sqrt_two_sq, sqrt_three_sq]; ring
  have h11 : clockDefenseProb (cfg5 0 0 0 1 0) (true, true) = (2 - Real.sqrt 3) / 4 := by
    rw [clockDefenseProb_eq_sum_cAnc, hpost]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h11' := eval5_parts3To9_zero_anab 0 1 true true
    have h10' := eval5_parts3To9_zero_anab 0 1 true false
    have h01' := eval5_parts3To9_zero_anab 0 1 false true
    have h00' := eval5_parts3To9_zero_anab 0 1 false false
    dsimp only at h11' h10' h01' h00'
    rw [h11', h10', h01', h00']
    simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_zero,
      toBit_one, projBranch_zero, and_self, ↓reduceIte, Bool.false_eq_true, false_and, smul_zero,
      add_zero, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0), norm_sq_lincomb_eigenState5,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.normSq_neg, Complex.normSq_mul,
      Complex.normSq_inv, Complex.normSq_div, Complex.normSq_I, Complex.normSq_ofReal]
    ring_nf; simp only [inv_sqrt_two_sq, sqrt_three_sq]; ring
  have hsum := sum_clockDefenseProb_eq_one (cfg5 0 0 0 1 0)
  have h00 : clockDefenseProb (cfg5 0 0 0 1 0) (false, false) = 0 := by
    linarith [clockDefenseProb_nonneg (cfg5 0 0 0 1 0) (false, false),
      clockDefenseProb_nonneg (cfg5 0 0 0 1 0) (true, false)]
  have h10 : clockDefenseProb (cfg5 0 0 0 1 0) (true, false) = 0 := by
    linarith [clockDefenseProb_nonneg (cfg5 0 0 0 1 0) (false, false),
      clockDefenseProb_nonneg (cfg5 0 0 0 1 0) (true, false)]
  exact ⟨h00, h10, h01, h11⟩

/-- Table 3 Row 7 (`IIA on clock0 and clock1`, `main.tex:358`): `P(c_clock = 00) = 0` and
`P(c_clock = 10) = 0` (100% attack detection), with strict majority `P(11) = (2 + √3)/4` matching
Table 3 and non-zero secondary outcome `P(01) = (2 - √3)/4 > 0`. -/
theorem clock_defense_iia_clock01 :
    clockDefenseProb (cfg5 0 0 1 1 0) (false, false) = 0 ∧
      clockDefenseProb (cfg5 0 0 1 1 0) (true, false) = 0 ∧
      clockDefenseProb (cfg5 0 0 1 1 0) (false, true) = (2 - Real.sqrt 3) / 4 ∧
      clockDefenseProb (cfg5 0 0 1 1 0) (true, true) = (2 + Real.sqrt 3) / 4 := by
  have hpost : part2PostConfig (cfg5 0 0 1 1 0) = cfg5 0 0 1 1 0 := by simp
  have h01 : clockDefenseProb (cfg5 0 0 1 1 0) (false, true) = (2 - Real.sqrt 3) / 4 := by
    rw [clockDefenseProb_eq_sum_cAnc, hpost]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h11 := eval5_parts3To9_zero_anab 1 1 true true
    have h10' := eval5_parts3To9_zero_anab 1 1 true false
    have h01' := eval5_parts3To9_zero_anab 1 1 false true
    have h00' := eval5_parts3To9_zero_anab 1 1 false false
    dsimp only at h11 h10' h01' h00'
    rw [h11, h10', h01', h00']
    simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_zero,
      toBit_one, projBranch_zero, and_self, ↓reduceIte, Bool.true_eq_false, false_and, smul_zero,
      add_zero, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0), norm_sq_lincomb_eigenState5,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.normSq_neg, Complex.normSq_mul,
      Complex.normSq_inv, Complex.normSq_div, Complex.normSq_I, Complex.normSq_ofReal]
    ring_nf; simp only [inv_sqrt_two_sq, sqrt_three_sq]; ring
  have h11 : clockDefenseProb (cfg5 0 0 1 1 0) (true, true) = (2 + Real.sqrt 3) / 4 := by
    rw [clockDefenseProb_eq_sum_cAnc, hpost]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h11' := eval5_parts3To9_zero_anab 1 1 true true
    have h10' := eval5_parts3To9_zero_anab 1 1 true false
    have h01' := eval5_parts3To9_zero_anab 1 1 false true
    have h00' := eval5_parts3To9_zero_anab 1 1 false false
    dsimp only at h11' h10' h01' h00'
    rw [h11', h10', h01', h00']
    simp only [projBranch_add, projBranch_smul, projBranch_clocks_eigenState5, toBit_zero,
      toBit_one, projBranch_zero, and_self, ↓reduceIte, Bool.false_eq_true, false_and, smul_zero,
      add_zero, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0), norm_sq_lincomb_eigenState5,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.normSq_neg, Complex.normSq_mul,
      Complex.normSq_inv, Complex.normSq_div, Complex.normSq_ofReal]
    ring_nf; simp only [inv_sqrt_two_sq, sqrt_three_sq]; ring
  have hsum := sum_clockDefenseProb_eq_one (cfg5 0 0 1 1 0)
  have h00 : clockDefenseProb (cfg5 0 0 1 1 0) (false, false) = 0 := by
    linarith [clockDefenseProb_nonneg (cfg5 0 0 1 1 0) (false, false),
      clockDefenseProb_nonneg (cfg5 0 0 1 1 0) (true, false)]
  have h10 : clockDefenseProb (cfg5 0 0 1 1 0) (true, false) = 0 := by
    linarith [clockDefenseProb_nonneg (cfg5 0 0 1 1 0) (false, false),
      clockDefenseProb_nonneg (cfg5 0 0 1 1 0) (true, false)]
  exact ⟨h00, h10, h01, h11⟩

/-- Explicit disproof of strictly deterministic clock uncomputation (`main.tex:355-358, 389-390`)
for `HEA on clock1`, `IIA on clock1`, and `IIA on clock0 and clock1`: while Table 3's listed
outcomes are the strict majority outcomes and `P(00) = 0` holds, the secondary non-zero outcomes
occur with strictly positive probability (`1/4` and `(2 - √3)/4 > 0`). -/
theorem clock_defense_nondeterministic_witnesses :
    0 < clockDefenseProb (cfg5 0 0 0 2 0) (true, true) ∧
      clockDefenseProb (cfg5 0 0 0 2 0) (true, true) <
        clockDefenseProb (cfg5 0 0 0 2 0) (false, true) ∧
      0 < clockDefenseProb (cfg5 0 0 0 1 0) (true, true) ∧
      clockDefenseProb (cfg5 0 0 0 1 0) (true, true) <
        clockDefenseProb (cfg5 0 0 0 1 0) (false, true) ∧
      0 < clockDefenseProb (cfg5 0 0 1 1 0) (false, true) ∧
      clockDefenseProb (cfg5 0 0 1 1 0) (false, true) <
        clockDefenseProb (cfg5 0 0 1 1 0) (true, true) := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rcases clock_defense_hea_clock1 with ⟨_, _, h1a, h1b⟩
  rcases clock_defense_iia_clock1 with ⟨_, _, h2a, h2b⟩
  rcases clock_defense_iia_clock01 with ⟨_, _, h3a, h3b⟩
  rw [h1a, h1b, h2a, h2b, h3a, h3b]
  refine ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩

/-- Across ALL 8 non-zero clock initializations `(c0, c1) ≠ (0, 0)` (including mixed IIA+HEA
combinations `(2, 1)` and `(1, 2)`), `P(c_clock_defense = 00) = 0` (`main.tex:392`). -/
theorem clock_defense_detects_all_nonzero (c0 c1 : QutritLevel) (hne : c0 ≠ 0 ∨ c1 ≠ 0) :
    clockDefenseProb (cfg5 0 0 c0 c1 0) (false, false) = 0 := by
  fin_cases c0 <;> fin_cases c1
  · exfalso; rcases hne with h | h <;> exact h rfl
  · exact clock_defense_iia_clock1.1
  · exact clockDefenseProb_clock1_hea_zero (cfg5 0 0 0 2 0) (cfg5_3 _ _ _ _ _) false
  · exact clock_defense_iia_clock0.2
  · exact clock_defense_iia_clock01.1
  · exact clockDefenseProb_clock1_hea_zero (cfg5 0 0 1 2 0) (cfg5_3 _ _ _ _ _) false
  · exact clockDefenseProb_clock0_hea_zero (cfg5 0 0 2 0 0) (cfg5_2 _ _ _ _ _) false
  · exact clockDefenseProb_clock0_hea_zero (cfg5 0 0 2 1 0) (cfg5_2 _ _ _ _ _) false
  · exact clockDefenseProb_clock0_hea_zero (cfg5 0 0 2 2 0) (cfg5_2 _ _ _ _ _) false

/-! ### Subsection 6.6: Combined 7-Bit Defense Soundness, Completeness & Disambiguation -/

/-- Exact no-attack behavior of the full 11-part defended HHL circuit (`main.tex:300, 396`):
- `10 000 00` (no attack, HHL converges) occurs with probability `5/8`;
- `01 000 00` (no attack, HHL continues updating) occurs with probability `3/8`;
- every other 7-bit register value has probability `0` (zero false positives);
- conditioned on `10 000 00`, `P(b = 0) = 1/16` and `P(b = 1) = 9/16`, preserving the exact
  `1 : 9` HHL benchmark solution ratio (`benchmarkX_ratio_one_to_nine`). -/
theorem combined_defense_no_attack :
    defendedHHLProb (cfg5 0 0 0 0 0) (true, false) (false, false, false) (false, false) false =
        1 / 16 ∧
      defendedHHLProb (cfg5 0 0 0 0 0) (true, false) (false, false, false) (false, false) true =
        9 / 16 ∧
      defenseRegProb (cfg5 0 0 0 0 0) (true, false) (false, false, false) (false, false) =
        5 / 8 ∧
      defenseRegProb (cfg5 0 0 0 0 0) (false, true) (false, false, false) (false, false) =
        3 / 8 ∧
      (∀ cAnc cB cClock,
        (cAnc, cB, cClock) ≠ ((true, false), (false, false, false), (false, false)) →
        (cAnc, cB, cClock) ≠ ((false, true), (false, false, false), (false, false)) →
        defenseRegProb (cfg5 0 0 0 0 0) cAnc cB cClock = 0) := by
  have hpost : part2PostConfig (cfg5 0 0 0 0 0) = cfg5 0 0 0 0 0 := by simp
  have hcb0 : part2Readout 0 0 0 = (false, false, false) := part2_table2_all_rows.1
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h10_state := eval5_parts3To9_zero_anab 0 0 true false
  have h01_state := eval5_parts3To9_zero_anab 0 0 false true
  dsimp only at h10_state h01_state
  have hb0 : defendedHHLProb (cfg5 0 0 0 0 0) (true, false) (false, false, false)
      (false, false) false = 1 / 16 := by
    rw [defendedHHLProb_eq_norm_sq _ _ _ _ _ (by simpa using hcb0.symm), hpost, h10_state,
      EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single (cfg5 1 0 0 0 0) (fun y _ hy ↦ by
      by_cases hsup : y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 ≠ 2
      · rcases hsup with ⟨h0, h1, h2', h3', h4'⟩
        have htb : toBit (y 4) ≠ false := by
          match hy4 : y 4 with
          | 0 => exfalso; apply hy; rw [cfg5_eta y, h0, h1, h2', h3', hy4]
          | 1 => simp
          | 2 => exact absurd hy4 h4'
        simp [projBranch_apply, htb]
      · simp [projBranch_apply, eigenState5, hsup]) (by simp)]
    simp only [projBranch_apply, cfg5_0, cfg5_1, cfg5_2, cfg5_3, cfg5_4, toBit_zero,
      ne_eq, qutrit_ne_02, not_false_eq_true, Bool.false_eq_true, and_self, ↓reduceIte,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eigenState5,
      eigenU0_apply, eigenU1_apply, one_mul, ← Complex.normSq_eq_norm_sq]
    have heq : -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (-1 / 4 : ℂ) := by
      have h2c : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
            2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = -(1 : ℂ) / 2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
        _ = (-1 / 4 : ℂ) := by rw [h2c]; norm_num
    rw [heq]; norm_num [Complex.normSq_div]
  have hb1 : defendedHHLProb (cfg5 0 0 0 0 0) (true, false) (false, false, false)
      (false, false) true = 9 / 16 := by
    rw [defendedHHLProb_eq_norm_sq _ _ _ _ _ (by simpa using hcb0.symm), hpost, h10_state,
      EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single (cfg5 1 0 0 0 1) (fun y _ hy ↦ by
      by_cases hsup : y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 ≠ 2
      · rcases hsup with ⟨h0, h1, h2', h3', h4'⟩
        have htb : toBit (y 4) ≠ true := by
          match hy4 : y 4 with
          | 0 => simp
          | 1 => exfalso; apply hy; rw [cfg5_eta y, h0, h1, h2', h3', hy4]
          | 2 => exact absurd hy4 h4'
        simp [projBranch_apply, htb]
      · simp [projBranch_apply, eigenState5, hsup]) (by simp)]
    simp only [projBranch_apply, cfg5_0, cfg5_1, cfg5_2, cfg5_3, cfg5_4, toBit_zero, toBit_one,
      ne_eq, qutrit_ne_12, not_false_eq_true, Bool.false_eq_true, and_self, ↓reduceIte,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eigenState5, eigenU0_apply, eigenU1_apply, one_mul, neg_one_mul, ← Complex.normSq_eq_norm_sq]
    have heq : -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (3 / 4 : ℂ) := by
      have h2c : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
            2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = (3 : ℂ) / 2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
        _ = (3 / 4 : ℂ) := by rw [h2c]; norm_num
    rw [heq]; norm_num [Complex.normSq_div]
  have hreg10 : defenseRegProb (cfg5 0 0 0 0 0) (true, false) (false, false, false)
      (false, false) = 5 / 8 := by
    rw [defenseRegProb_eq_add, hb0, hb1]; norm_num
  have hreg01 : defenseRegProb (cfg5 0 0 0 0 0) (false, true) (false, false, false)
      (false, false) = 3 / 8 := by
    rw [defenseRegProb_eq_norm_sq, cfg5_0, cfg5_1, cfg5_4, hcb0,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hpost, h01_state, projBranch_smul,
      projBranch_smul, projBranch_clocks_eigenState5]
    simp only [toBit_zero, and_self, ↓reduceIte]
    rw [show ∀ (c : ℂ), c • eigenState5 0 1 0 0 true =
        (0 : ℂ) • eigenState5 0 1 0 0 false + c • eigenState5 0 1 0 0 true from fun _ ↦ by simp,
      norm_sq_lincomb_eigenState5]
    simp only [Complex.normSq_zero, zero_add, Complex.normSq_mul, Complex.normSq_div,
      Complex.normSq_inv, Complex.normSq_ofReal, Complex.normSq_ofNat]
    norm_num [h2, h3]
  have hother : ∀ cAnc cB cClock,
      (cAnc, cB, cClock) ≠ ((true, false), (false, false, false), (false, false)) →
      (cAnc, cB, cClock) ≠ ((false, true), (false, false, false), (false, false)) →
      defenseRegProb (cfg5 0 0 0 0 0) cAnc cB cClock = 0 := by
    intro cAnc cB cClock hne1 hne2
    have hsum := sum_defendedHHLProb_eq_one (cfg5 0 0 0 0 0)
    have hsum_reg : ∑ p : (Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool),
        defenseRegProb (cfg5 0 0 0 0 0) p.1 p.2.1 p.2.2 = 1 := by
      rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext a; rw [Fintype.sum_prod_type]
      simp only [defenseRegProb_eq_add]
      simp only [Fintype.sum_bool, add_comm (defendedHHLProb _ _ _ _ true)] at hsum
      exact hsum
    set p₁ : (Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool) :=
      ((true, false), (false, false, false), (false, false))
    set p₂ : (Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool) :=
      ((false, true), (false, false, false), (false, false))
    have hp12 : p₁ ≠ p₂ := by decide
    have hmem : (cAnc, cB, cClock) ∈ (Finset.univ.erase p₁).erase p₂ := by
      simp [p₁, p₂, hne1, hne2]
    have hrest : ∑ p ∈ (Finset.univ.erase p₁).erase p₂,
        defenseRegProb (cfg5 0 0 0 0 0) p.1 p.2.1 p.2.2 = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun p : (Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool) ↦
          defenseRegProb (cfg5 0 0 0 0 0) p.1 p.2.1 p.2.2) (Finset.mem_univ p₁)
      have h2' := Finset.add_sum_erase (Finset.univ.erase p₁)
        (fun p : (Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool) ↦
          defenseRegProb (cfg5 0 0 0 0 0) p.1 p.2.1 p.2.2)
        (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p₂⟩)
      rw [hsum_reg, hreg10] at h1
      rw [hreg01] at h2'
      linarith
    have hle := Finset.single_le_sum (f := fun p : (Bool × Bool) × (Bool × Bool × Bool) ×
      (Bool × Bool) ↦ defenseRegProb (cfg5 0 0 0 0 0) p.1 p.2.1 p.2.2)
      (fun p _ ↦ defenseRegProb_nonneg _ _ _ _) hmem
    linarith [defenseRegProb_nonneg (cfg5 0 0 0 0 0) cAnc cB cClock]
  exact ⟨hb0, hb1, hreg10, hreg01, hother⟩

/-- Complete attack detection across ALL 242 non-zero initial 5-qutrit attack configurations
(arbitrary single- or multi-qutrit IIA, HEA, or mixed attacks, Subsection 6.6 `main.tex:396`):
both accepted no-attack 7-bit signatures (`10 000 00` and `01 000 00`) have probability `0`. -/
theorem combined_defense_detects_all_attacks (init : Fin 5 → QutritLevel)
    (hattack : init ≠ fun _ ↦ 0) :
    defenseRegProb init (true, false) (false, false, false) (false, false) = 0 ∧
      defenseRegProb init (false, true) (false, false, false) (false, false) = 0 := by
  by_cases hab : init 0 = 0 ∧ init 1 = 0 ∧ init 4 = 0
  · rcases hab with ⟨h0, h1, h4⟩
    have hclk : init 2 ≠ 0 ∨ init 3 ≠ 0 := by
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨h2, h3⟩
      apply hattack; funext i; fin_cases i <;> assumption
    have hcfg : init = cfg5 0 0 (init 2) (init 3) 0 := by
      conv_lhs => rw [cfg5_eta init, h0, h1, h4]
    have hcz : clockDefenseProb init (false, false) = 0 := by
      rw [hcfg]; exact clock_defense_detects_all_nonzero (init 2) (init 3) hclk
    have hle : ∀ cAnc cB, defenseRegProb init cAnc cB (false, false) ≤
        clockDefenseProb init (false, false) := fun cAnc cB ↦ by
      rw [clockDefenseProb_eq_sum_reg]
      have h1 := Finset.single_le_sum (f := fun b ↦ defenseRegProb init cAnc b (false, false))
        (fun b _ ↦ defenseRegProb_nonneg _ _ _ _) (Finset.mem_univ cB)
      have h2 := Finset.single_le_sum
        (f := fun a ↦ ∑ b, defenseRegProb init a b (false, false))
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ defenseRegProb_nonneg _ _ _ _)
        (Finset.mem_univ cAnc)
      linarith
    exact ⟨le_antisymm (by linarith [hle (true, false) (false, false, false)])
        (defenseRegProb_nonneg _ _ _ _),
      le_antisymm (by linarith [hle (false, true) (false, false, false)])
        (defenseRegProb_nonneg _ _ _ _)⟩
  · have hcb : part2Readout (init 0) (init 1) (init 4) ≠ (false, false, false) := fun heq ↦
      hab ((part2_noAttack_iff (init 0) (init 1) (init 4)).mp heq)
    have hzero : ∀ cAnc, defenseRegProb init cAnc (false, false, false) (false, false) = 0 := by
      intro cAnc
      rw [defenseRegProb_eq_norm_sq, ite_eq_right_iff.mpr (fun hp ↦ absurd hp.symm hcb)]
    exact ⟨hzero (true, false), hzero (false, true)⟩

/-- Exact soundness and completeness of the 7-bit combined defense across all 243 initial
5-qutrit states `init : Fin 5 → QutritLevel` (`main.tex:396`): the accepted no-attack probability
equals `1` iff `init = 0`, and equals `0` iff `init ≠ 0`. -/
theorem combined_defense_sound_and_complete (init : Fin 5 → QutritLevel) :
    (init = (fun _ ↦ 0) ↔
      defenseRegProb init (true, false) (false, false, false) (false, false) +
        defenseRegProb init (false, true) (false, false, false) (false, false) = 1) ∧
    (init ≠ (fun _ ↦ 0) ↔
      defenseRegProb init (true, false) (false, false, false) (false, false) = 0 ∧
        defenseRegProb init (false, true) (false, false, false) (false, false) = 0) := by
  have hzero_eq : (fun _ : Fin 5 ↦ (0 : QutritLevel)) = cfg5 0 0 0 0 0 := by
    funext i; fin_cases i <;> simp
  rcases combined_defense_no_attack with ⟨_, _, h10, h01, _⟩
  constructor
  · constructor
    · intro h; rw [h, hzero_eq, h10, h01]; norm_num
    · intro hsum
      by_contra hne
      rcases combined_defense_detects_all_attacks init hne with ⟨z1, z2⟩
      linarith
  · constructor
    · exact combined_defense_detects_all_attacks init
    · rintro ⟨z1, z2⟩ h0
      rw [h0, hzero_eq, h10] at z1
      norm_num at z1

/-- Cross-register disambiguation 1 (`main.tex:373`): although both `No attack` and
`HEA on new_ancilla` can produce `c_ancilla_defense = 01`, their `c_b_defense` values are disjoint
(`000` vs. `110`). -/
theorem disambiguate_noAttack_vs_hea_newAnc :
    part2Readout 0 0 0 = (false, false, false) ∧
      part2Readout 0 2 0 = (true, true, false) ∧
      part2Readout 0 0 0 ≠ part2Readout 0 2 0 ∧
      0 < defenseRegProb (cfg5 0 0 0 0 0) (false, true) (false, false, false) (false, false) ∧
      0 < defenseRegProb (cfg5 0 2 0 0 0) (false, true) (true, true, false) (false, false) := by
  have hcb0 : part2Readout 0 0 0 = (false, false, false) := part2_table2_all_rows.1
  have hcb2 : part2Readout 0 2 0 = (true, true, false) := part2_table2_all_rows.2.2.2.2.2.1
  have hna01 : defenseRegProb (cfg5 0 2 0 0 0) (false, true) (true, true, false) (false, false) =
      3 / 8 := by
    have hpost : part2PostConfig (cfg5 0 2 0 0 0) = cfg5 0 2 0 0 0 := by simp
    have hprep : part3StatePrep5 (ket (cfg5 0 2 0 0 0)) = ket (cfg5 0 2 0 0 1) := by
      simp only [part3StatePrep5_apply, qutritEval1_not_ket, cfg5_4, update_cfg5_4]
    have hcos_pi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hcos_pi6 : Real.cos (Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
      rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring]; exact Real.cos_pi_div_six
    have hsin_pi6 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
      rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring]; exact Real.sin_pi_div_six
    have hstate : parts8To9 (part7Branch false true (parts3To6 (ket (cfg5 0 2 0 0 0)))) =
        (((Real.sqrt 3 : ℝ) : ℂ) / 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 0 2 0 0 true := by
      simp only [parts3To6_apply, hprep, ket_b1_eq_eigenState5,
        map_add, map_smul, eval5_part45_eigenState, part6CtrlRot5_apply, eval5_cry_clock0,
        eval5_cry_clock1, hcos_pi2, hsin_pi2, hcos_pi6, hsin_pi6, part7Branch_add, part7Branch_smul,
        eval5_part7Branch_eigenState, eval5_part89_eigenState,
        qutrit_ne_01, qutrit_ne_02, qutrit_ne_12, ne_eq,
        Bool.false_eq_true, and_self, false_and, not_false_eq_true,
        ↓reduceIte, smul_zero, zero_smul, add_zero, zero_add, Complex.ofReal_zero,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [defenseRegProb_eq_norm_sq, cfg5_0, cfg5_1, cfg5_4, hcb2,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hpost, hstate, projBranch_smul,
      projBranch_smul, projBranch_clocks_eigenState5]
    simp only [toBit_zero, and_self, ↓reduceIte]
    rw [show ∀ (c : ℂ), c • eigenState5 0 2 0 0 true =
        (0 : ℂ) • eigenState5 0 2 0 0 false + c • eigenState5 0 2 0 0 true from fun _ ↦ by simp,
      norm_sq_lincomb_eigenState5]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp only [Complex.normSq_zero, zero_add, Complex.normSq_mul, Complex.normSq_div,
      Complex.normSq_inv, Complex.normSq_ofReal, Complex.normSq_ofNat]
    norm_num [h2, h3]
  refine ⟨hcb0, hcb2, by rw [hcb0, hcb2]; decide, ?_, ?_⟩
  · rw [combined_defense_no_attack.2.2.2.1]; norm_num
  · rw [hna01]; norm_num

/-- Cross-register disambiguation 2 (`main.tex:384`): although `HEA on ancilla` and `IIA on ancilla`
yield the same `c_b_defense = 001` (Table 2, `main.tex:329-330`), `HEA on ancilla` yields
`c_ancilla_defense = 11` with probability `1` while `IIA on ancilla` is reset by Part 2 and
yields `c_ancilla_defense ∈ {10, 01}` with probability `1` (`P(11) = 0`). -/
theorem disambiguate_hea_vs_iia_ancilla :
    part2Readout 2 0 0 = (false, false, true) ∧
      part2Readout 1 0 0 = (false, false, true) ∧
      defenseRegProb (cfg5 2 0 0 0 0) (true, true) (false, false, true) (false, false) = 1 ∧
      defenseRegProb (cfg5 1 0 0 0 0) (true, true) (false, false, true) (false, false) = 0 ∧
      defenseRegProb (cfg5 1 0 0 0 0) (true, false) (false, false, true) (false, false) +
        defenseRegProb (cfg5 1 0 0 0 0) (false, true) (false, false, true) (false, false) = 1 := by
  have hcb2 : part2Readout 2 0 0 = (false, false, true) := part2_table2_all_rows.2.2.2.1
  have hcb1 : part2Readout 1 0 0 = (false, false, true) := part2_table2_all_rows.2.2.2.2.1
  have hcb0 : part2Readout 0 0 0 = (false, false, false) := part2_table2_all_rows.1
  have hpost1 : part2PostConfig (cfg5 1 0 0 0 0) = cfg5 0 0 0 0 0 := by simp
  have hpost2 : part2PostConfig (cfg5 2 0 0 0 0) = cfg5 2 0 0 0 0 := by simp
  have hsame1 : ∀ cAnc cClock,
      defenseRegProb (cfg5 1 0 0 0 0) cAnc (false, false, true) cClock =
        defenseRegProb (cfg5 0 0 0 0 0) cAnc (false, false, false) cClock := by
    intro cAnc cClock
    simp only [defenseRegProb_eq_norm_sq, cfg5_0, cfg5_1, cfg5_4, hcb1, hcb0, hpost1,
      part2PostConfig_cfg5, resetLevel_zero, ↓reduceIte]
  have hhea : defenseRegProb (cfg5 2 0 0 0 0) (true, true) (false, false, true) (false, false) =
      1 := by
    have hprep : part3StatePrep5 (ket (cfg5 2 0 0 0 0)) = ket (cfg5 2 0 0 0 1) := by
      simp only [part3StatePrep5_apply, qutritEval1_not_ket, cfg5_4, update_cfg5_4]
    have hstate : parts8To9 (part7Branch true true (parts3To6 (ket (cfg5 2 0 0 0 0)))) =
        (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 2 1 0 0 false +
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 2 1 0 0 true := by
      simp [-neg_smul, parts3To6_apply, hprep, ket_b1_eq_eigenState5, eval5_part45_eigenState,
        part6CtrlRot5_apply, eval5_cry_clock0, eval5_cry_clock1, part7Branch_add,
        part7Branch_smul, eval5_part7Branch_eigenState, eval5_part89_eigenState]
    rw [defenseRegProb_eq_norm_sq, cfg5_0, cfg5_1, cfg5_4, hcb2,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hpost2, hstate, projBranch_add, projBranch_add,
      projBranch_smul, projBranch_smul, projBranch_smul, projBranch_smul,
      projBranch_clocks_eigenState5, projBranch_clocks_eigenState5]
    simp only [toBit_zero, and_self, ↓reduceIte, norm_sq_lincomb_eigenState5]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp only [Complex.normSq_neg, Complex.normSq_inv, Complex.normSq_ofReal]
    norm_num [h2]
  refine ⟨hcb2, hcb1, hhea, ?_, ?_⟩
  · rw [hsame1]
    exact combined_defense_no_attack.2.2.2.2 (true, true) (false, false, false) (false, false)
      (by decide) (by decide)
  · rw [hsame1, hsame1, combined_defense_no_attack.2.2.1, combined_defense_no_attack.2.2.2.1]
    norm_num

/-- Non-vacuity witness on concrete non-trivial 5-qutrit states verifying that the hypotheses of
`part7_table1_noAttack`, `part7_table1_hea_ancilla`, `part7_table1_hea_newAnc`, and
`part7_table1_hea_both` are jointly satisfiable on genuine unit states. -/
theorem defense_nonvacuity_witness :
    let ψ₀ := parts3To6 (ket (cfg5 0 0 0 0 0))
    let ψ_a := parts3To6 (ket (cfg5 2 0 0 0 0))
    let ψ_na := parts3To6 (ket (cfg5 0 2 0 0 0))
    let ψ_both := parts3To6 (ket (cfg5 2 2 0 0 0))
    ‖ψ₀‖ = 1 ∧ ‖ψ_a‖ = 1 ∧ ‖ψ_na‖ = 1 ∧ ‖ψ_both‖ = 1 ∧
      (∀ y, ψ₀.ofLp y ≠ 0 → y 0 ≠ 2 ∧ y 1 = 0) ∧
      (∀ y, ψ_a.ofLp y ≠ 0 → y 0 = 2 ∧ y 1 = 0) ∧
      (∀ y, ψ_na.ofLp y ≠ 0 → y 0 ≠ 2 ∧ y 1 = 2) ∧
      (∀ y, ψ_both.ofLp y ≠ 0 → y 0 = 2 ∧ y 1 = 2) := by
  have hnorm : ∀ x : Fin 5 → QutritLevel, ‖parts3To6 (ket x)‖ = 1 := fun x ↦ by
    rw [LinearIsometryEquiv.norm_map, norm_ket]
  have hkeep_a0_na : ∀ (na : QutritLevel) (y : Fin 5 → QutritLevel),
      (parts3To6 (ket (cfg5 0 na 0 0 0))).ofLp y ≠ 0 → y 0 ≠ 2 ∧ y 1 = na := by
    intro na y hy
    have hprep : part3StatePrep5 (ket (cfg5 0 na 0 0 0)) = ket (cfg5 0 na 0 0 1) := by
      simp only [part3StatePrep5_apply, qutritEval1_not_ket, cfg5_4, update_cfg5_4]
    have hst : parts3To6 (ket (cfg5 0 na 0 0 0)) =
        (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
            ((Real.cos (Real.pi / 2) : ℂ) • eigenState5 0 na 1 0 false +
              (Real.sin (Real.pi / 2) : ℂ) • eigenState5 1 na 1 0 false) +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
            ((Real.cos (Real.pi / 3 / 2) : ℂ) • eigenState5 0 na 0 1 true +
              (Real.sin (Real.pi / 3 / 2) : ℂ) • eigenState5 1 na 0 1 true) := by
      simp [-neg_smul, parts3To6_apply, hprep, ket_b1_eq_eigenState5, eval5_part45_eigenState,
        part6CtrlRot5_apply, eval5_cry_clock0, eval5_cry_clock1]
    rw [hst] at hy
    constructor
    · intro h2; apply hy; simp [eigenState5, h2]
    · by_contra hne; apply hy; simp [eigenState5, hne]
  have hkeep_a2_na0 : ∀ y : Fin 5 → QutritLevel,
      (parts3To6 (ket (cfg5 2 0 0 0 0))).ofLp y ≠ 0 → y 1 = 0 := by
    intro y hy
    have hprep : part3StatePrep5 (ket (cfg5 2 0 0 0 0)) = ket (cfg5 2 0 0 0 1) := by
      simp only [part3StatePrep5_apply, qutritEval1_not_ket, cfg5_4, update_cfg5_4]
    have hst : parts3To6 (ket (cfg5 2 0 0 0 0)) =
        (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 2 0 1 0 false +
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState5 2 0 0 1 true := by
      simp [-neg_smul, parts3To6_apply, hprep, ket_b1_eq_eigenState5, eval5_part45_eigenState,
        part6CtrlRot5_apply, eval5_cry_clock0, eval5_cry_clock1]
    rw [hst] at hy
    by_contra hne; apply hy; simp [eigenState5, hne]
  exact ⟨hnorm _, hnorm _, hnorm _, hnorm _,
    fun y hy ↦ hkeep_a0_na 0 y hy,
    fun y hy ↦ ⟨parts3To6_preserves_two 0 _ (cfg5_0 _ _ _ _ _) y hy, hkeep_a2_na0 y hy⟩,
    fun y hy ↦ hkeep_a0_na 2 y hy,
    fun y hy ↦ ⟨parts3To6_preserves_two 0 _ (cfg5_0 _ _ _ _ _) y hy,
      parts3To6_preserves_two 1 _ (cfg5_1 _ _ _ _ _) y hy⟩⟩

end Papers.arxiv_2410_08010
