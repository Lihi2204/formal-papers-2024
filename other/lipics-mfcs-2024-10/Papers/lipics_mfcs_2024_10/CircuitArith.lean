module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CircuitCombinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carry-Lookahead Addition `+` and Truncated Subtraction `-` in Uniform `FAC⁰`

Constructs `FO(≤, +, ×, BIT)`-uniform pure-`AC⁰` circuit families for addition (`inFAC0_add`)
via carry-lookahead + `twinFam`, and truncated subtraction (`inFAC0_sub`) via `flipArg0Fam`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Part 2: Carry-Lookahead Addition `+` and Truncated Subtraction `-` in `FAC⁰` -/

/-- Auxiliary depth-3 pure-AC family computing carries `c_0 .. c_n` (wires `0 .. n`) and passing
through inputs `x_0 .. x_{n-1}` (wires `n + 1 .. 2 * n`) and `y_0 .. y_{n-1}`
(wires `2 * n + 1 .. 3 * n`). -/
@[expose] def addCarryFam : LayeredCircuitFam 2 where
  depth := 3
  deg := 2
  circ n :=
    { depth := 3
      width := (n + 2) ^ 2
      outWidth := 3 * n + 1
      hout_le := by nlinarith
      gate0 a :=
        if a.1 < n then .input a.1
        else if a.1 < 2 * n then .input a.1
        else .const false
      hgate0 a := by
        split_ifs with h1 h2
        · exact Or.inl ⟨a.1, by omega, Or.inl rfl⟩
        · exact Or.inl ⟨a.1, by omega, Or.inl rfl⟩
        · exact Or.inr ⟨false, rfl⟩
      gateLayer e b :=
        if e.1 = 0 then (if b.1 < n then .and else .or)
        else if e.1 = 1 then .and
        else .or
      hgateLayer e b := by
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      edge e a b :=
        if e.1 = 0 then
          -- Layer 1: `0..n-1`: `G_r = x_r ∧ y_r`; `n..2n-1`: `P_r = x_r ∨ y_r`;
          -- `2n..4n-1`: pass-through of `x_0..x_{n-1}, y_0..y_{n-1}`.
          decide ((b.1 < n ∧ (a.1 = b.1 ∨ a.1 = n + b.1)) ∨
            (n ≤ b.1 ∧ b.1 < 2 * n ∧ (a.1 + n = b.1 ∨ a.1 = b.1)) ∨
            (2 * n ≤ b.1 ∧ b.1 < 4 * n ∧ a.1 + 2 * n = b.1))
        else if e.1 = 1 then
          -- Layer 2: `t * (n + 1) + j` for `j < t ≤ n`: `Gen(t, j) = G_j ∧ ⋀_{j < k < t} P_k`;
          -- `(n + 1)^2 .. (n + 1)^2 + 2n - 1`: pass-through `x_0..x_{n-1}, y_0..y_{n-1}`.
          decide ((∃ t ≤ n, ∃ j < t, b.1 = t * (n + 1) + j ∧
              (a.1 = j ∨ (n + j < a.1 ∧ a.1 < n + t))) ∨
            ((n + 1) ^ 2 ≤ b.1 ∧ b.1 < (n + 1) ^ 2 + 2 * n ∧
              a.1 + (n + 1) ^ 2 = b.1 + 2 * n))
        else
          -- Layer 3: `0..n`: `c_t = ⋁_{j < t} Gen(t, j)`;
          -- `n+1..3n`: pass-through `x_0..x_{n-1}, y_0..y_{n-1}`.
          decide ((b.1 ≤ n ∧ ∃ j < b.1, a.1 = b.1 * (n + 1) + j) ∨
            (n + 1 ≤ b.1 ∧ b.1 < 3 * n + 1 ∧
              a.1 + (n + 1) = b.1 + (n + 1) ^ 2)) }
  hdepth _ := rfl
  hwidth _ := rfl

private theorem addCarryFam_isPureAC : addCarryFam.IsPureAC := by
  intro n e b; dsimp only [addCarryFam]; split_ifs <;> intro h <;> cases h

private theorem addCarryFam_isFOUniform : addCarryFam.IsFOUniform := by
  let np1 : ∀ {k}, ArithTerm k := .add .nParam (.const 1)
  let np1sq : ∀ {k}, ArithTerm k := .mul np1 np1
  refine
    { outLt := ⟨.lt (.var 0) (.add (.mul (.const 3) .nParam) (.const 1)),
        fun _ _ ↦ by simp [addCarryFam, ArithFormula.eval_lt, ArithTerm.eval]⟩
      gate0In := ⟨.and (.lt (.var 0) (.mul (.const 2) .nParam)) (.eq (.var 1) (.var 0)),
        fun n a pos ↦ by
          rcases a with ⟨a, ha⟩; rcases pos with ⟨pos, hpos⟩
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval,
            Bool.and_eq_true, decide_eq_true_eq]
          simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
          dsimp only [addCarryFam]
          by_cases h1 : a < n
          · simp only [h1, ↓reduceIte]
            constructor
            · rintro ⟨_, heq⟩; rw [heq]
            · intro h; injection h with h'; exact ⟨by omega, h'.symm⟩
          · by_cases h2 : a < 2 * n
            · simp only [h1, h2, ↓reduceIte]
              constructor
              · rintro ⟨_, heq⟩; rw [heq]
              · intro h; injection h with h'; exact ⟨trivial, h'.symm⟩
            · simp only [h1, h2, false_and, false_iff, ↓reduceIte]
              intro h; cases h⟩
      gate0Not := ⟨.falsum, fun _ a _ ↦ by
        rcases a with ⟨a, ha⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
        dsimp only [addCarryFam]
        split_ifs <;> intro h <;> cases h⟩
      gate0ConstTrue := ⟨.falsum, fun _ a ↦ by
        rcases a with ⟨a, ha⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
        dsimp only [addCarryFam]
        split_ifs <;> intro h <;> cases h⟩
      gateLayerIsAnd := fun e ↦ if h0 : e.1 = 0 then
          ⟨.lt (.var 0) .nParam, fun n b ↦ by
            rcases b with ⟨b, hb⟩
            rw [Bool.eq_iff_iff]
            simp only [ArithFormula.eval_lt, decide_eq_true_eq]
            simp only [ArithTerm.eval]
            dsimp only [addCarryFam]; simp only [h0, ↓reduceIte]
            by_cases hb' : b < n <;> simp [hb']⟩
        else if h1 : e.1 = 1 then ⟨.verum, fun _ _ ↦ by simp [addCarryFam, h1]⟩
        else ⟨.falsum, fun _ _ ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [addCarryFam]; simp only [h0, h1, ↓reduceIte]
          intro h; cases h⟩
      gateLayerIsOr := fun e ↦ if h0 : e.1 = 0 then
          ⟨.le .nParam (.var 0), fun n b ↦ by
            rcases b with ⟨b, hb⟩
            rw [Bool.eq_iff_iff]
            simp only [ArithFormula.eval, decide_eq_true_eq]
            simp only [ArithTerm.eval]
            dsimp only [addCarryFam]; simp only [h0, ↓reduceIte]
            by_cases hb' : b < n
            · have hnot : ¬(n ≤ b) := by omega
              simp [hb', hnot]
            · have hge : n ≤ b := by omega
              simp [hb', hge]⟩
        else if h1 : e.1 = 1 then ⟨.falsum, fun _ _ ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [addCarryFam]; simp only [h1, ↓reduceIte]
          intro h; cases h⟩
        else ⟨.verum, fun _ _ ↦ by simp [addCarryFam, h0, h1]⟩
      edgeFormula := fun e ↦ if h0 : e.1 = 0 then
          ⟨.or (.and (.lt (.var 1) .nParam)
              (.or (.eq (.var 0) (.var 1)) (.eq (.var 0) (.add .nParam (.var 1)))))
            (.or (.and (.le .nParam (.var 1)) (.and (.lt (.var 1) (.mul (.const 2) .nParam))
                (.or (.eq (.add (.var 0) .nParam) (.var 1)) (.eq (.var 0) (.var 1)))))
              (.and (.le (.mul (.const 2) .nParam) (.var 1))
                (.and (.lt (.var 1) (.mul (.const 4) .nParam))
                  (.eq (.add (.var 0) (.mul (.const 2) .nParam)) (.var 1))))),
            fun n a b ↦ by
              rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
              rw [Bool.eq_iff_iff]
              simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
              dsimp only [addCarryFam]; simp only [h0, ↓reduceIte, decide_eq_true_eq]⟩
        else if h1 : e.1 = 1 then
          ⟨.or (.ex np1 (.ex (.var 0)
              (.and (.eq (.var 3) (.add (.mul (.var 1) np1) (.var 0)))
                (.or (.eq (.var 2) (.var 0))
                  (.and (.lt (.add .nParam (.var 0)) (.var 2))
                    (.lt (.var 2) (.add .nParam (.var 1))))))))
            (.and (.le np1sq (.var 1))
              (.and (.lt (.var 1) (.add np1sq (.mul (.const 2) .nParam)))
                (.eq (.add (.var 0) np1sq) (.add (.var 1) (.mul (.const 2) .nParam))))),
            fun n a b ↦ by
              rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
              have h2_4 : ∀ x y : ℕ,
                  @Fin.cons 3 (fun _ ↦ ℕ) x (@Fin.cons 2 (fun _ ↦ ℕ) y ![a, b]) 2 = a :=
                fun _ _ ↦ rfl
              have h3_4 : ∀ x y : ℕ,
                  @Fin.cons 3 (fun _ ↦ ℕ) x (@Fin.cons 2 (fun _ ↦ ℕ) y ![a, b]) 3 = b :=
                fun _ _ ↦ rfl
              rw [Bool.eq_iff_iff]
              simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              simp only [ArithTerm.eval, np1, np1sq, Fin.cons_zero, Fin.cons_one,
                Matrix.cons_val_zero, Matrix.cons_val_one, h2_4, h3_4]
              dsimp only [addCarryFam]
              simp only [h0, ↓reduceIte]
              simp only [h1, ↓reduceIte, decide_eq_true_eq]
              constructor
              · rintro (⟨t, ht, j, hj, hbeq, hor⟩ | ⟨hlo, hhi, heq⟩)
                · exact Or.inl ⟨t, by omega, j, hj, hbeq, hor⟩
                · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩
              · rintro (⟨t, ht, j, hj, hbeq, hor⟩ | ⟨hlo, hhi, heq⟩)
                · exact Or.inl ⟨t, by omega, j, hj, hbeq, hor⟩
                · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
        else
          ⟨.or (.and (.le (.var 1) .nParam)
              (.ex (.var 1) (.eq (.var 1) (.add (.mul (.var 2) np1) (.var 0)))))
            (.and (.le np1 (.var 1))
              (.and (.lt (.var 1) (.add (.mul (.const 3) .nParam) (.const 1)))
                (.eq (.add (.var 0) np1) (.add (.var 1) np1sq)))),
            fun n a b ↦ by
              rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
              have h2_3 : ∀ j : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) j ![a, b] 2 = b := fun _ ↦ rfl
              rw [Bool.eq_iff_iff]
              simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              simp only [ArithTerm.eval, np1, np1sq, Fin.cons_zero, Fin.cons_one,
                Matrix.cons_val_zero, Matrix.cons_val_one, h2_3]
              dsimp only [addCarryFam]
              simp only [h0, h1, ↓reduceIte, decide_eq_true_eq]
              constructor
              · rintro (⟨hbn, j, hj, haeq⟩ | ⟨hlo, hhi, heq⟩)
                · exact Or.inl ⟨hbn, j, hj, haeq⟩
                · exact Or.inr ⟨hlo, hhi, by nlinarith⟩
              · rintro (⟨hbn, j, hj, haeq⟩ | ⟨hlo, hhi, heq⟩)
                · exact Or.inl ⟨hbn, j, hj, haeq⟩
                · exact Or.inr ⟨hlo, hhi, by nlinarith⟩⟩ }

private theorem addCarryFam_evalLayer3 (n : ℕ) (v : Fin 2 → ℕ) :
    (∀ t (ht : t ≤ n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 3 ⟨t, by dsimp [addCarryFam]; nlinarith⟩ =
        decide (∃ j < t, (bitOf (v 0) j = 1 ∧ bitOf (v 1) j = 1) ∧
          ∀ k < t, j < k → bitOf (v 0) k = 1 ∨ bitOf (v 1) k = 1)) ∧
    (∀ r (hr : r < n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨n + 1 + r, by dsimp [addCarryFam]; nlinarith⟩ =
        decide (bitOf (v 0) r = 1) ∧
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨2 * n + 1 + r, by dsimp [addCarryFam]; nlinarith⟩ =
        decide (bitOf (v 1) r = 1)) := by
  have hl0_x : ∀ r (hr : r < n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 0 ⟨r, by dsimp [addCarryFam]; nlinarith⟩ =
        decide (bitOf (v 0) r = 1) := by
    intro r hr
    dsimp only [addCarryFam, LayeredCircuit.evalLayer]
    have hp : r < 2 * n := by omega
    simp only [hr, hp, ↓reduceIte, ↓reduceDIte]
    have he := encodeArgs_apply v 0 ⟨r, hr⟩
    simpa only [Fin.val_zero, zero_mul, zero_add] using he
  have hl0_y : ∀ r (hr : r < n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 0
          ⟨n + r, by dsimp [addCarryFam]; nlinarith⟩ =
        decide (bitOf (v 1) r = 1) := by
    intro r hr
    dsimp only [addCarryFam, LayeredCircuit.evalLayer]
    have h1 : ¬(n + r < n) := by omega
    have h2 : n + r < 2 * n := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
    have he := encodeArgs_apply v 1 ⟨r, hr⟩
    simpa only [Fin.val_one, one_mul] using he
  have hl1_G : ∀ r (hr : r < n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 1 ⟨r, by dsimp [addCarryFam]; nlinarith⟩ =
        decide (bitOf (v 0) r = 1 ∧ bitOf (v 1) r = 1) := by
    intro r hr
    rw [Bool.eq_iff_iff]
    conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
    have hd : 0 < (addCarryFam.circ n).depth := by dsimp [addCarryFam]; omega
    have hgl : (addCarryFam.circ n).gateLayer ⟨0, hd⟩ ⟨r, by dsimp [addCarryFam]; nlinarith⟩ =
        .and := by dsimp [addCarryFam]; simp [hr]
    simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
    have hed : ∀ a : Fin (addCarryFam.circ n).width,
        ((addCarryFam.circ n).edge ⟨0, hd⟩ a ⟨r, by dsimp [addCarryFam]; nlinarith⟩ = true) ↔
          (a.1 = r ∨ a.1 = n + r) := by
      intro a; dsimp [addCarryFam]; simp only [decide_eq_true_eq]; omega
    constructor
    · intro hall
      have h1 := hall ⟨r, by dsimp [addCarryFam]; nlinarith⟩ ((hed _).mpr (Or.inl rfl))
      have h2 := hall ⟨n + r, by dsimp [addCarryFam]; nlinarith⟩ ((hed _).mpr (Or.inr rfl))
      rw [hl0_x r hr, decide_eq_true_eq] at h1
      rw [hl0_y r hr, decide_eq_true_eq] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩ a ha
      rcases (hed a).mp ha with h | h
      · have : a = ⟨r, by dsimp [addCarryFam]; nlinarith⟩ := by ext; exact h
        rw [this, hl0_x r hr, hx]; decide
      · have : a = ⟨n + r, by dsimp [addCarryFam]; nlinarith⟩ := by ext; exact h
        rw [this, hl0_y r hr, hy]; decide
  have hl1_P : ∀ r (hr : r < n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 1
          ⟨n + r, by dsimp [addCarryFam]; nlinarith⟩ =
        decide (bitOf (v 0) r = 1 ∨ bitOf (v 1) r = 1) := by
    intro r hr
    rw [Bool.eq_iff_iff]
    conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
    have hd : 0 < (addCarryFam.circ n).depth := by dsimp [addCarryFam]; omega
    have hgl : (addCarryFam.circ n).gateLayer ⟨0, hd⟩
        ⟨n + r, by dsimp [addCarryFam]; nlinarith⟩ = .or := by
      dsimp only [addCarryFam]; simp [show ¬(n + r < n) by omega]
    simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
    have hed : ∀ a : Fin (addCarryFam.circ n).width,
        ((addCarryFam.circ n).edge ⟨0, hd⟩ a ⟨n + r, by dsimp [addCarryFam]; nlinarith⟩ = true) ↔
          (a.1 = r ∨ a.1 = n + r) := by
      intro a; dsimp [addCarryFam]; simp only [decide_eq_true_eq]; omega
    constructor
    · rintro ⟨a, ha, hev⟩
      rcases (hed a).mp ha with h | h
      · have : a = ⟨r, by dsimp [addCarryFam]; nlinarith⟩ := by ext; exact h
        rw [this, hl0_x r hr, decide_eq_true_eq] at hev; exact Or.inl hev
      · have : a = ⟨n + r, by dsimp [addCarryFam]; nlinarith⟩ := by ext; exact h
        rw [this, hl0_y r hr, decide_eq_true_eq] at hev; exact Or.inr hev
    · rintro (hx | hy)
      · refine ⟨⟨r, by dsimp [addCarryFam]; nlinarith⟩, (hed _).mpr (Or.inl rfl), ?_⟩
        rw [hl0_x r hr, hx]; decide
      · refine ⟨⟨n + r, by dsimp [addCarryFam]; nlinarith⟩, (hed _).mpr (Or.inr rfl), ?_⟩
        rw [hl0_y r hr, hy]; decide
  have hl1_pass : ∀ i (hi : i < 2 * n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 1
          ⟨2 * n + i, by dsimp [addCarryFam]; nlinarith⟩ =
        (addCarryFam.circ n).evalLayer (encodeArgs n v) 0
          ⟨i, by dsimp [addCarryFam]; nlinarith⟩ := by
    intro i hi
    rw [Bool.eq_iff_iff]
    conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
    have hd : 0 < (addCarryFam.circ n).depth := by dsimp [addCarryFam]; omega
    have hgl : (addCarryFam.circ n).gateLayer ⟨0, hd⟩
        ⟨2 * n + i, by dsimp [addCarryFam]; nlinarith⟩ = .or := by
      dsimp only [addCarryFam]; simp [show ¬(2 * n + i < n) by omega]
    simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
    have hed : ∀ a : Fin (addCarryFam.circ n).width,
        ((addCarryFam.circ n).edge ⟨0, hd⟩ a
          ⟨2 * n + i, by dsimp [addCarryFam]; nlinarith⟩ = true) ↔ a.1 = i := by
      intro a; dsimp [addCarryFam]; simp only [decide_eq_true_eq]; omega
    constructor
    · rintro ⟨a, ha, hev⟩
      have haeq : a = ⟨i, by dsimp [addCarryFam]; nlinarith⟩ := by ext; exact (hed a).mp ha
      rw [← haeq]; exact hev
    · intro hev
      exact ⟨⟨i, by dsimp [addCarryFam]; nlinarith⟩, (hed _).mpr rfl, hev⟩
  have hl2_gen : ∀ t (ht : t ≤ n) j (hj : j < t),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 2
          ⟨t * (n + 1) + j, by dsimp [addCarryFam]; nlinarith⟩ =
        decide ((bitOf (v 0) j = 1 ∧ bitOf (v 1) j = 1) ∧
          ∀ k < t, j < k → bitOf (v 0) k = 1 ∨ bitOf (v 1) k = 1) := by
    intro t ht j hj
    rw [Bool.eq_iff_iff]
    conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
    have hd : 1 < (addCarryFam.circ n).depth := by dsimp [addCarryFam]; omega
    have hgl : (addCarryFam.circ n).gateLayer ⟨1, hd⟩
        ⟨t * (n + 1) + j, by dsimp [addCarryFam]; nlinarith⟩ = .and := rfl
    simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
    have hlt_sq : t * (n + 1) + j < (n + 1) ^ 2 := by nlinarith
    have huniq : ∀ t' ≤ n, ∀ j' < t', t * (n + 1) + j = t' * (n + 1) + j' →
        t' = t ∧ j' = j := by
      intro t' _ j' hj' heq
      have hdiv : (t * (n + 1) + j) / (n + 1) = t := by
        rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
      have hdiv' : (t' * (n + 1) + j') / (n + 1) = t' := by
        rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
      have hteq : t' = t := by rw [← hdiv', ← heq, hdiv]
      subst hteq; exact ⟨rfl, by omega⟩
    have hed : ∀ a : Fin (addCarryFam.circ n).width,
        ((addCarryFam.circ n).edge ⟨1, hd⟩ a
          ⟨t * (n + 1) + j, by dsimp [addCarryFam]; nlinarith⟩ = true) ↔
          (a.1 = j ∨ (n + j < a.1 ∧ a.1 < n + t)) := by
      intro a; dsimp [addCarryFam]; simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨t', ht', j', hj', heq, hor⟩ | ⟨hge, _, _⟩)
        · obtain ⟨rfl, rfl⟩ := huniq t' ht' j' hj' heq; exact hor
        · omega
      · intro hor; exact Or.inl ⟨t, ht, j, hj, rfl, hor⟩
    constructor
    · intro hall
      refine ⟨?_, fun k hk1 hk2 ↦ ?_⟩
      · have h1 := hall ⟨j, by dsimp [addCarryFam]; nlinarith⟩ ((hed _).mpr (Or.inl rfl))
        rw [hl1_G j (by omega), decide_eq_true_eq] at h1; exact h1
      · have h1 := hall ⟨n + k, by dsimp [addCarryFam]; nlinarith [show k < n by omega]⟩
          ((hed _).mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩))
        rw [hl1_P k (by omega), decide_eq_true_eq] at h1; exact h1
    · rintro ⟨hG, hP⟩ a ha
      rcases (hed a).mp ha with h | ⟨hlo, hhi⟩
      · have : a = ⟨j, by dsimp [addCarryFam]; nlinarith⟩ := by ext; exact h
        rw [this, hl1_G j (by omega)]; simpa using hG
      · have hsub : a = ⟨n + (a.1 - n),
            by dsimp [addCarryFam]; nlinarith [show a.1 - n < n by omega]⟩ := by
          ext; dsimp; omega
        rw [hsub, hl1_P (a.1 - n) (by omega), decide_eq_true_eq]
        exact hP (a.1 - n) (by omega) (by omega)
  have hl2_pass : ∀ i (hi : i < 2 * n),
      (addCarryFam.circ n).evalLayer (encodeArgs n v) 2
          ⟨(n + 1) ^ 2 + i, by dsimp [addCarryFam]; nlinarith⟩ =
        (addCarryFam.circ n).evalLayer (encodeArgs n v) 0
          ⟨i, by dsimp [addCarryFam]; nlinarith⟩ := by
    intro i hi
    rw [Bool.eq_iff_iff]
    conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
    have hd : 1 < (addCarryFam.circ n).depth := by dsimp [addCarryFam]; omega
    have hgl : (addCarryFam.circ n).gateLayer ⟨1, hd⟩
        ⟨(n + 1) ^ 2 + i, by dsimp [addCarryFam]; nlinarith⟩ = .and := rfl
    simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
    have hed : ∀ a : Fin (addCarryFam.circ n).width,
        ((addCarryFam.circ n).edge ⟨1, hd⟩ a
          ⟨(n + 1) ^ 2 + i, by dsimp [addCarryFam]; nlinarith⟩ = true) ↔ a.1 = 2 * n + i := by
      intro a; dsimp [addCarryFam]; simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨t', ht', j', hj', heq, _⟩ | ⟨_, _, heq⟩)
        · exfalso; nlinarith
        · omega
      · intro h; exact Or.inr ⟨by omega, by omega, by omega⟩
    constructor
    · intro hall
      have h1 := hall ⟨2 * n + i, by dsimp [addCarryFam]; nlinarith⟩ ((hed _).mpr rfl)
      rw [hl1_pass i hi] at h1; exact h1
    · intro hev a ha
      have haeq : a = ⟨2 * n + i, by dsimp [addCarryFam]; nlinarith⟩ := by
        ext; exact (hed a).mp ha
      rw [haeq, hl1_pass i hi]; exact hev
  constructor
  · intro t ht
    rw [Bool.eq_iff_iff]
    conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
    have hd : 2 < (addCarryFam.circ n).depth := by dsimp [addCarryFam]; omega
    have hgl : (addCarryFam.circ n).gateLayer ⟨2, hd⟩
        ⟨t, by dsimp [addCarryFam]; nlinarith⟩ = .or := rfl
    simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
    have hed : ∀ a : Fin (addCarryFam.circ n).width,
        ((addCarryFam.circ n).edge ⟨2, hd⟩ a ⟨t, by dsimp [addCarryFam]; nlinarith⟩ = true) ↔
          ∃ j < t, a.1 = t * (n + 1) + j := by
      intro a; dsimp [addCarryFam]; simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨_, h⟩ | ⟨hge, _, _⟩)
        · exact h
        · omega
      · intro h; exact Or.inl ⟨ht, h⟩
    constructor
    · rintro ⟨a, ha, hev⟩
      obtain ⟨j, hj, haeq⟩ := (hed a).mp ha
      have ha' : a = ⟨t * (n + 1) + j, by dsimp [addCarryFam]; nlinarith⟩ := by ext; exact haeq
      rw [ha', hl2_gen t ht j hj, decide_eq_true_eq] at hev
      exact ⟨j, hj, hev⟩
    · rintro ⟨j, hj, hG, hP⟩
      refine ⟨⟨t * (n + 1) + j, by dsimp [addCarryFam]; nlinarith⟩, (hed _).mpr ⟨j, hj, rfl⟩, ?_⟩
      rw [hl2_gen t ht j hj, decide_eq_true_eq]; exact ⟨hG, hP⟩
  · intro r hr
    have hpass3 : ∀ i (hi : i < 2 * n),
        (addCarryFam.circ n).evalLayer (encodeArgs n v) 3
            ⟨n + 1 + i, by dsimp [addCarryFam]; nlinarith⟩ =
          (addCarryFam.circ n).evalLayer (encodeArgs n v) 0
          ⟨i, by dsimp [addCarryFam]; nlinarith⟩ := by
      intro i hi
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 2 < (addCarryFam.circ n).depth := by dsimp [addCarryFam]; omega
      have hgl : (addCarryFam.circ n).gateLayer ⟨2, hd⟩
          ⟨n + 1 + i, by dsimp [addCarryFam]; nlinarith⟩ = .or := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (addCarryFam.circ n).width,
          ((addCarryFam.circ n).edge ⟨2, hd⟩ a
            ⟨n + 1 + i, by dsimp [addCarryFam]; nlinarith⟩ = true) ↔ a.1 = (n + 1) ^ 2 + i := by
        intro a; dsimp [addCarryFam]; simp only [decide_eq_true_eq]
        constructor
        · rintro (⟨hle, _⟩ | ⟨_, _, haeq⟩)
          · omega
          · omega
        · intro h; exact Or.inr ⟨by omega, by omega, by omega⟩
      constructor
      · rintro ⟨a, ha, hev⟩
        have ha' : a = ⟨(n + 1) ^ 2 + i, by dsimp [addCarryFam]; nlinarith⟩ := by
          ext; exact (hed a).mp ha
        rw [ha', hl2_pass i hi] at hev; exact hev
      · intro hev
        refine ⟨⟨(n + 1) ^ 2 + i, by dsimp [addCarryFam]; nlinarith⟩, (hed _).mpr rfl, ?_⟩
        rw [hl2_pass i hi]; exact hev
    refine ⟨?_, ?_⟩
    · rw [hpass3 r (by omega), hl0_x r hr]
    · have heq1 : (⟨2 * n + 1 + r, by dsimp [addCarryFam]; nlinarith⟩ :
          Fin (addCarryFam.circ n).width) =
          ⟨n + 1 + (n + r), by dsimp [addCarryFam]; nlinarith⟩ := by ext; dsimp; omega
      rw [heq1, hpass3 (n + r) (by omega), hl0_y r hr]

/-- Explicit uniform pure-AC family computing `v ↦ v 0 + v 1` (depth 5, deg 4), obtained by
appending 2 XOR layers on top of `addCarryFam.twinFam`. -/
@[expose] def addFam : LayeredCircuitFam 2 where
  depth := 5
  deg := 4
  circ n :=
    let T := addCarryFam.twinFam.circ n
    { depth := 5
      width := (n + 2) ^ 4
      outWidth := n + 1
      hout_le := by
        have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      gate0 := T.gate0
      hgate0 := T.hgate0
      gateLayer e b :=
        if he : e.1 < 3 then T.gateLayer ⟨e.1, he⟩ b
        else if e.1 = 3 then .and
        else .or
      hgateLayer e b := by
        split_ifs with h1 h2
        · exact T.hgateLayer ⟨e.1, h1⟩ b
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      edge e a b :=
        if he : e.1 < 3 then T.edge ⟨e.1, he⟩ a b
        else if e.1 = 3 then
          -- Layer 4: for `t < n`, 4 minterms `4*t + 0..3` of `x_t ⊕ y_t ⊕ c_t`;
          -- for `t = n`, minterm `4*n` is `c_n` (since `x_n = y_n = 0`).
          decide ((∃ t < n,
              (b.1 = 4 * t ∧
                (a.1 = 2 * (n + 1 + t) ∨ a.1 = 2 * (2 * n + 1 + t) ∨ a.1 = 2 * t)) ∨
              (b.1 = 4 * t + 1 ∧
                (a.1 = 2 * (n + 1 + t) ∨ a.1 = 2 * (2 * n + 1 + t) + 1 ∨ a.1 = 2 * t + 1)) ∨
              (b.1 = 4 * t + 2 ∧
                (a.1 = 2 * (n + 1 + t) + 1 ∨ a.1 = 2 * (2 * n + 1 + t) ∨ a.1 = 2 * t + 1)) ∨
              (b.1 = 4 * t + 3 ∧
                (a.1 = 2 * (n + 1 + t) + 1 ∨ a.1 = 2 * (2 * n + 1 + t) + 1 ∨ a.1 = 2 * t))) ∨
            (b.1 = 4 * n ∧ a.1 = 2 * n))
        else
          -- Layer 5: for `t < n`, OR of `4*t .. 4*t + 3`; for `t = n`, wire `4*n`.
          decide ((b.1 < n ∧ 4 * b.1 ≤ a.1 ∧ a.1 < 4 * b.1 + 4) ∨
            (b.1 = n ∧ a.1 = 4 * n)) }
  hdepth _ := rfl
  hwidth _ := rfl

theorem addFam_isPureAC : addFam.IsPureAC := by
  intro n e b
  dsimp only [addFam]
  split_ifs with h1 h2
  · exact addCarryFam.twinFam_isPureAC addCarryFam_isPureAC n ⟨e.1, h1⟩ b
  · intro h; cases h
  · intro h; cases h

theorem addFam_isFOUniform : addFam.IsFOUniform := by
  have hU := addCarryFam.twinFam_isFOUniform addCarryFam_isFOUniform
  obtain ⟨φin, hφin⟩ := hU.gate0In
  obtain ⟨φnot, hφnot⟩ := hU.gate0Not
  obtain ⟨φct, hφct⟩ := hU.gate0ConstTrue
  let m0 : ArithTerm 3 := .mul (.const 4) (.var 0)
  let xPos : ArithTerm 3 := .mul (.const 2) (.add (.add .nParam (.const 1)) (.var 0))
  let yPos : ArithTerm 3 :=
    .mul (.const 2) (.add (.add (.mul (.const 2) .nParam) (.const 1)) (.var 0))
  let cPos : ArithTerm 3 := .mul (.const 2) (.var 0)
  let xNeg : ArithTerm 3 := .add xPos (.const 1)
  let yNeg : ArithTerm 3 := .add yPos (.const 1)
  let cNeg : ArithTerm 3 := .add cPos (.const 1)
  refine
    { outLt := ⟨.lt (.var 0) (.add .nParam (.const 1)),
        fun _ _ ↦ by simp [addFam, ArithFormula.eval_lt, ArithTerm.eval]⟩
      gate0In := ⟨φin, fun n a pos ↦ hφin n a pos⟩
      gate0Not := ⟨φnot, fun n a pos ↦ hφnot n a pos⟩
      gate0ConstTrue := ⟨φct, fun n a ↦ hφct n a⟩
      gateLayerIsAnd := fun e ↦ if h1 : e.1 < 3 then
          let ⟨φ, hφ⟩ := hU.gateLayerIsAnd ⟨e.1, h1⟩
          ⟨φ, fun n b ↦ by dsimp only [addFam]; simp only [h1, ↓reduceDIte]; exact hφ n b⟩
        else if h2 : e.1 = 3 then ⟨.verum, fun _ _ ↦ by simp [addFam, h2]⟩
        else ⟨.falsum, fun _ _ ↦ by
          rw [Bool.eq_iff_iff]; dsimp only [addFam]
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true,
            false_iff, decide_eq_true_eq]
          intro h; cases h⟩
      gateLayerIsOr := fun e ↦ if h1 : e.1 < 3 then
          let ⟨φ, hφ⟩ := hU.gateLayerIsOr ⟨e.1, h1⟩
          ⟨φ, fun n b ↦ by dsimp only [addFam]; simp only [h1, ↓reduceDIte]; exact hφ n b⟩
        else if h2 : e.1 = 3 then ⟨.falsum, fun _ _ ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [addFam]
          simp only [h1, ↓reduceDIte]
          simp only [h2, ↓reduceIte]
          intro h; cases h⟩
        else ⟨.verum, fun _ _ ↦ by simp [addFam, h1, h2]⟩
      edgeFormula := fun e ↦ if h1 : e.1 < 3 then
          let ⟨φ, hφ⟩ := hU.edgeFormula ⟨e.1, h1⟩
          ⟨φ, fun n a b ↦ by dsimp only [addFam]; simp only [h1, ↓reduceDIte]; exact hφ n a b⟩
        else if h2 : e.1 = 3 then
          ⟨.or (.ex .nParam
              (.or (.and (.eq (.var 2) m0)
                  (.or (.eq (.var 1) xPos) (.or (.eq (.var 1) yPos) (.eq (.var 1) cPos))))
              (.or (.and (.eq (.var 2) (.add m0 (.const 1)))
                  (.or (.eq (.var 1) xPos) (.or (.eq (.var 1) yNeg) (.eq (.var 1) cNeg))))
              (.or (.and (.eq (.var 2) (.add m0 (.const 2)))
                  (.or (.eq (.var 1) xNeg) (.or (.eq (.var 1) yPos) (.eq (.var 1) cNeg))))
                   (.and (.eq (.var 2) (.add m0 (.const 3)))
                  (.or (.eq (.var 1) xNeg) (.or (.eq (.var 1) yNeg) (.eq (.var 1) cPos))))))))
            (.and (.eq (.var 1) (.mul (.const 4) .nParam))
              (.eq (.var 0) (.mul (.const 2) .nParam))),
            fun n a b ↦ by
              rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
              have h2_3 : ∀ t : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) t ![a, b] 2 = b := fun _ ↦ rfl
              rw [Bool.eq_iff_iff]
              simp only [ArithFormula.eval, ArithFormula.eval_and,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              simp only [ArithTerm.eval, m0, xPos, yPos, cPos, xNeg, yNeg, cNeg,
                Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one, h2_3]
              dsimp only [addFam]
              simp only [h1, ↓reduceDIte]
              simp only [h2, ↓reduceIte, decide_eq_true_eq]⟩
        else
          ⟨.or (.and (.lt (.var 1) .nParam)
              (.and (.le (.mul (.const 4) (.var 1)) (.var 0))
                (.lt (.var 0) (.add (.mul (.const 4) (.var 1)) (.const 4)))))
            (.and (.eq (.var 1) .nParam) (.eq (.var 0) (.mul (.const 4) .nParam))),
            fun n a b ↦ by
              rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
              rw [Bool.eq_iff_iff]
              simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
              dsimp only [addFam]
              simp only [h1, ↓reduceDIte]
              simp only [h2, ↓reduceIte, decide_eq_true_eq]⟩ }

theorem addFam_computes : addFam.Computes (fun v : Fin 2 → ℕ ↦ v 0 + v 1) := by
  intro n v hv
  have hAC : addCarryFam.twinFam.IsPureAC := addCarryFam.twinFam_isPureAC addCarryFam_isPureAC
  have hprefix : ∀ ℓ ≤ 3, ∀ (b : ℕ) (hb : b < (addFam.circ n).width),
      (addFam.circ n).evalLayer (encodeArgs n v) ℓ ⟨b, hb⟩ =
        (addCarryFam.twinFam.circ n).evalLayer (encodeArgs n v) ℓ ⟨b, hb⟩ := by
    intro ℓ hℓ
    induction ℓ with
    | zero => intro b hb; rfl
    | succ ℓ ih =>
      intro b hb
      have hlt3 : ℓ < 3 := hℓ
      have hlt5 : ℓ < 5 := by omega
      have hb2 : b < (addCarryFam.twinFam.circ n).width := hb
      have hgl : (addFam.circ n).gateLayer ⟨ℓ, hlt5⟩ ⟨b, hb⟩ =
          (addCarryFam.twinFam.circ n).gateLayer ⟨ℓ, hlt3⟩ ⟨b, hb2⟩ := by
        dsimp only [addFam]; simp only [hlt3, ↓reduceDIte]; rfl
      have hed : ∀ (a : ℕ) (ha : a < (addFam.circ n).width),
          (addFam.circ n).edge ⟨ℓ, hlt5⟩ ⟨a, ha⟩ ⟨b, hb⟩ =
            (addCarryFam.twinFam.circ n).edge ⟨ℓ, hlt3⟩ ⟨a, ha⟩ ⟨b, hb2⟩ := fun a ha ↦ by
        dsimp only [addFam]; simp only [hlt3, ↓reduceDIte]; rfl
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      conv_rhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd1 : ℓ < (addFam.circ n).depth := hlt5
      have hd2 : ℓ < (addCarryFam.twinFam.circ n).depth := hlt3
      simp only [hd1, hd2, ↓reduceDIte, hgl]
      have ih' := ih (Nat.le_of_lt hlt3)
      rcases (addCarryFam.twinFam.circ n).hgateLayer ⟨ℓ, hd2⟩ ⟨b, hb2⟩ with hg | hg | hg
      · rw [hg]; simp only [decide_eq_decide]
        constructor
        · intro h ⟨a, ha⟩; have := h ⟨a, ha⟩; rwa [hed a ha, ih' a ha] at this
        · intro h ⟨a, ha⟩; have := h ⟨a, ha⟩; rwa [← hed a ha, ← ih' a ha] at this
      · rw [hg]; simp only [decide_eq_decide]
        constructor
        · rintro ⟨⟨a, ha⟩, h1, h2⟩; exact ⟨⟨a, ha⟩, hed a ha ▸ h1, ih' a ha ▸ h2⟩
        · rintro ⟨⟨a, ha⟩, h1, h2⟩; exact ⟨⟨a, ha⟩, (hed a ha).symm ▸ h1, (ih' a ha).symm ▸ h2⟩
      · exact (hAC n ⟨ℓ, hd2⟩ ⟨b, hb2⟩ hg).elim
  have htwin := addCarryFam.twinFam_evalLayer n (encodeArgs n v) 3 le_rfl
  dsimp only at htwin
  have hc3 := addCarryFam_evalLayer3 n v
  have hw4 : ∀ k ≤ 6 * n + 4, k < (n + 2) ^ 4 := by
    intro k hk
    have hpow : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    nlinarith [sq_nonneg n]
  have hcarry_w : ∀ t (ht : t ≤ n),
      (addFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨2 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
        decide (∃ j < t, (bitOf (v 0) j = 1 ∧ bitOf (v 1) j = 1) ∧
          ∀ k < t, j < k → bitOf (v 0) k = 1 ∨ bitOf (v 1) k = 1) ∧
      (addFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨2 * t + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
        !decide (∃ j < t, (bitOf (v 0) j = 1 ∧ bitOf (v 1) j = 1) ∧
          ∀ k < t, j < k → bitOf (v 0) k = 1 ∨ bitOf (v 1) k = 1) := by
    intro t ht
    rw [hprefix 3 le_rfl, hprefix 3 le_rfl]
    have h1 := htwin.1 ⟨t, by dsimp [addCarryFam]; nlinarith⟩
    rw [hc3.1 t ht] at h1
    exact h1
  have hxy_w : ∀ t (ht : t < n),
      (addFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨2 * (n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
        decide (bitOf (v 0) t = 1) ∧
      (addFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨2 * (n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
        !decide (bitOf (v 0) t = 1) ∧
      (addFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨2 * (2 * n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
        decide (bitOf (v 1) t = 1) ∧
      (addFam.circ n).evalLayer (encodeArgs n v) 3
          ⟨2 * (2 * n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
        !decide (bitOf (v 1) t = 1) := by
    intro t ht
    rw [hprefix 3 le_rfl, hprefix 3 le_rfl, hprefix 3 le_rfl, hprefix 3 le_rfl]
    have hx1 := htwin.1 ⟨n + 1 + t, by dsimp [addCarryFam]; nlinarith⟩
    have hy1 := htwin.1 ⟨2 * n + 1 + t, by dsimp [addCarryFam]; nlinarith⟩
    rw [(hc3.2 t ht).1] at hx1
    rw [(hc3.2 t ht).2] at hy1
    exact ⟨hx1.1, hx1.2, hy1.1, hy1.2⟩
  have hbl_sum : binLen (v 0 + v 1) ≤ n + 1 := by
    have h0 : v 0 < 2 ^ n := binLen_le_iff.mp (hv 0)
    have h1 : v 1 < 2 ^ n := binLen_le_iff.mp (hv 1)
    apply binLen_le_iff.mpr; rw [pow_succ']; omega
  dsimp only
  rw [← sum_bitOf_mul_two_pow_of_le hbl_sum]
  dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
  change ∑ t ∈ Finset.range (n + 1), _ = _
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htn : t < n + 1 := Finset.mem_range.mp ht
  congr 1
  let carryB : Bool := decide (∃ j < t, (bitOf (v 0) j = 1 ∧ bitOf (v 1) j = 1) ∧
    ∀ k < t, j < k → bitOf (v 0) k = 1 ∨ bitOf (v 1) k = 1)
  have hbit_eq := (bitOf_add_carry (v 0) (v 1) t).2
  change bitOf (v 0 + v 1) t =
    (bitOf (v 0) t + bitOf (v 1) t + if carryB then 1 else 0) % 2 at hbit_eq
  have hl5 : (addFam.circ n).evalLayer (encodeArgs n v) 5
      ⟨t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
      decide (bitOf (v 0 + v 1) t = 1) := by
    by_cases ht_lt : t < n
    · have hl4 : ∀ r (hr : r < 4),
          (addFam.circ n).evalLayer (encodeArgs n v) 4
              ⟨4 * t + r, by dsimp [addFam]; exact hw4 _ (by omega)⟩ =
            match r with
            | 0 => decide (bitOf (v 0) t = 1) && decide (bitOf (v 1) t = 1) && carryB
            | 1 => decide (bitOf (v 0) t = 1) && !decide (bitOf (v 1) t = 1) && !carryB
            | 2 => !decide (bitOf (v 0) t = 1) && decide (bitOf (v 1) t = 1) && !carryB
            | _ => !decide (bitOf (v 0) t = 1) && !decide (bitOf (v 1) t = 1) && carryB := by
        intro r hr
        have ⟨hxP, hxN, hyP, hyN⟩ := hxy_w t ht_lt
        have ⟨hcP, hcN⟩ := hcarry_w t (Nat.le_of_lt ht_lt)
        rw [Bool.eq_iff_iff]
        conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
        have hd : 3 < (addFam.circ n).depth := by dsimp [addFam]; omega
        have hgl : (addFam.circ n).gateLayer ⟨3, hd⟩
            ⟨4 * t + r, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = .and := rfl
        simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
        have hed : ∀ a : Fin (addFam.circ n).width,
            ((addFam.circ n).edge ⟨3, hd⟩ a
              ⟨4 * t + r, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = true) ↔
              match r with
              | 0 => a.1 = 2 * (n + 1 + t) ∨ a.1 = 2 * (2 * n + 1 + t) ∨ a.1 = 2 * t
              | 1 => a.1 = 2 * (n + 1 + t) ∨ a.1 = 2 * (2 * n + 1 + t) + 1 ∨ a.1 = 2 * t + 1
              | 2 => a.1 = 2 * (n + 1 + t) + 1 ∨ a.1 = 2 * (2 * n + 1 + t) ∨ a.1 = 2 * t + 1
              | _ => a.1 = 2 * (n + 1 + t) + 1 ∨ a.1 = 2 * (2 * n + 1 + t) + 1 ∨ a.1 = 2 * t := by
          rintro ⟨a, ha⟩
          have he3 : ((addFam.circ n).edge ⟨3, hd⟩ ⟨a, ha⟩
                ⟨4 * t + r, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = true) ↔
              ((∃ t' < n,
                (4 * t + r = 4 * t' ∧
                  (a = 2 * (n + 1 + t') ∨ a = 2 * (2 * n + 1 + t') ∨ a = 2 * t')) ∨
                (4 * t + r = 4 * t' + 1 ∧
                  (a = 2 * (n + 1 + t') ∨ a = 2 * (2 * n + 1 + t') + 1 ∨ a = 2 * t' + 1)) ∨
                (4 * t + r = 4 * t' + 2 ∧
                  (a = 2 * (n + 1 + t') + 1 ∨ a = 2 * (2 * n + 1 + t') ∨ a = 2 * t' + 1)) ∨
                (4 * t + r = 4 * t' + 3 ∧
                  (a = 2 * (n + 1 + t') + 1 ∨ a = 2 * (2 * n + 1 + t') + 1 ∨ a = 2 * t'))) ∨
                (4 * t + r = 4 * n ∧ a = 2 * n)) := by
            dsimp only [addFam]
            simp only [show ¬((3 : ℕ) < 3) by omega, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq]
          rw [he3]
          interval_cases r <;> dsimp only <;> constructor
          · rintro (⟨t', _, ⟨h, hor⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩)
            · have : t' = t := by omega
              subst this; exact hor
            all_goals omega
          · intro h; exact Or.inl ⟨t, ht_lt, Or.inl ⟨by omega, h⟩⟩
          · rintro (⟨t', _, ⟨h, _⟩ | ⟨h, hor⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩)
            · omega
            · have : t' = t := by omega
              subst this; exact hor
            all_goals omega
          · intro h; exact Or.inl ⟨t, ht_lt, Or.inr (Or.inl ⟨by omega, h⟩)⟩
          · rintro (⟨t', _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hor⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩)
            · omega
            · omega
            · have : t' = t := by omega
              subst this; exact hor
            all_goals omega
          · intro h; exact Or.inl ⟨t, ht_lt, Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))⟩
          · rintro (⟨t', _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hor⟩⟩ | ⟨h, _⟩)
            · omega
            · omega
            · omega
            · have : t' = t := by omega
              subst this; exact hor
            · omega
          · intro h; exact Or.inl ⟨t, ht_lt, Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))⟩
        interval_cases r
        · simp only [Bool.and_eq_true]
          constructor
          · intro hall
            have h1 := hall ⟨2 * (n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inl rfl))
            have h2 := hall ⟨2 * (2 * n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inl rfl)))
            have h3 := hall ⟨2 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inr rfl)))
            rw [hxP] at h1; rw [hyP] at h2; rw [hcP] at h3
            exact ⟨⟨h1, h2⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩ a ha
            rcases (hed a).mp ha with h | h | h
            · have : a = ⟨2 * (n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hxP]; exact h1
            · have : a = ⟨2 * (2 * n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hyP]; exact h2
            · have : a = ⟨2 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by ext; exact h
              rw [this, hcP]; exact h3
        · simp only [Bool.and_eq_true]
          constructor
          · intro hall
            have h1 := hall ⟨2 * (n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inl rfl))
            have h2 := hall ⟨2 * (2 * n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inl rfl)))
            have h3 := hall ⟨2 * t + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inr rfl)))
            rw [hxP] at h1; rw [hyN] at h2; rw [hcN] at h3
            exact ⟨⟨h1, h2⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩ a ha
            rcases (hed a).mp ha with h | h | h
            · have : a = ⟨2 * (n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hxP]; exact h1
            · have : a = ⟨2 * (2 * n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hyN]; exact h2
            · have : a = ⟨2 * t + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by ext; exact h
              rw [this, hcN]; exact h3
        · simp only [Bool.and_eq_true]
          constructor
          · intro hall
            have h1 := hall ⟨2 * (n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inl rfl))
            have h2 := hall ⟨2 * (2 * n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inl rfl)))
            have h3 := hall ⟨2 * t + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inr rfl)))
            rw [hxN] at h1; rw [hyP] at h2; rw [hcN] at h3
            exact ⟨⟨h1, h2⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩ a ha
            rcases (hed a).mp ha with h | h | h
            · have : a = ⟨2 * (n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hxN]; exact h1
            · have : a = ⟨2 * (2 * n + 1 + t), by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hyP]; exact h2
            · have : a = ⟨2 * t + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by ext; exact h
              rw [this, hcN]; exact h3
        · simp only [Bool.and_eq_true]
          constructor
          · intro hall
            have h1 := hall ⟨2 * (n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inl rfl))
            have h2 := hall ⟨2 * (2 * n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inl rfl)))
            have h3 := hall ⟨2 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩
              ((hed _).mpr (Or.inr (Or.inr rfl)))
            rw [hxN] at h1; rw [hyN] at h2; rw [hcP] at h3
            exact ⟨⟨h1, h2⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩ a ha
            rcases (hed a).mp ha with h | h | h
            · have : a = ⟨2 * (n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hxN]; exact h1
            · have : a = ⟨2 * (2 * n + 1 + t) + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
                ext; exact h
              rw [this, hyN]; exact h2
            · have : a = ⟨2 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by ext; exact h
              rw [this, hcP]; exact h3
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 4 < (addFam.circ n).depth := by dsimp [addFam]; omega
      have hgl : (addFam.circ n).gateLayer ⟨4, hd⟩
          ⟨t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = .or := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq, hbit_eq]
      have hed : ∀ a : Fin (addFam.circ n).width,
          ((addFam.circ n).edge ⟨4, hd⟩ a ⟨t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = true) ↔
            (4 * t ≤ a.1 ∧ a.1 < 4 * t + 4) := by
        intro a; dsimp [addFam]; simp only [decide_eq_true_eq]; omega
      have hbx := bitOf_le_one (v 0) t
      have hby := bitOf_le_one (v 1) t
      constructor
      · rintro ⟨a, ha, hev⟩
        have hbounds := (hed a).mp ha
        let r := a.1 - 4 * t
        have hr : r < 4 := by omega
        have haeq : a = ⟨4 * t + r, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
          ext; dsimp [r]; omega
        rw [haeq, hl4 r hr] at hev
        clear haeq
        have htruth : ∀ (r' bx by_ : ℕ) (cb : Bool), r' < 4 → bx ≤ 1 → by_ ≤ 1 →
            (match r' with
              | 0 => decide (bx = 1) && decide (by_ = 1) && cb
              | 1 => decide (bx = 1) && !decide (by_ = 1) && !cb
              | 2 => !decide (bx = 1) && decide (by_ = 1) && !cb
              | _ => !decide (bx = 1) && !decide (by_ = 1) && cb) = true →
            (bx + by_ + if cb = true then 1 else 0) % 2 = 1 := by
          intro r' bx by_ cb hr' hbx' hby'
          interval_cases r' <;> interval_cases bx <;> interval_cases by_ <;> cases cb <;> decide
        interval_cases r
        · exact htruth 0 (bitOf (v 0) t) (bitOf (v 1) t) carryB (by omega) hbx hby hev
        · exact htruth 1 (bitOf (v 0) t) (bitOf (v 1) t) carryB (by omega) hbx hby hev
        · exact htruth 2 (bitOf (v 0) t) (bitOf (v 1) t) carryB (by omega) hbx hby hev
        · exact htruth 3 (bitOf (v 0) t) (bitOf (v 1) t) carryB (by omega) hbx hby hev
      · intro hodd
        interval_cases h1 : bitOf (v 0) t <;> interval_cases h2 : bitOf (v 1) t <;>
          cases h3 : carryB <;> rw [h3] at hodd
        all_goals simp only [Bool.false_eq_true, ↓reduceIte] at hodd
        all_goals try omega
        · exact ⟨⟨4 * t + 3, by dsimp [addFam]; exact hw4 _ (by omega)⟩,
            (hed _).mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            by rw [hl4 3 (by omega), h3]; rfl⟩
        · exact ⟨⟨4 * t + 2, by dsimp [addFam]; exact hw4 _ (by omega)⟩,
            (hed _).mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            by rw [hl4 2 (by omega), h3]; rfl⟩
        · exact ⟨⟨4 * t + 1, by dsimp [addFam]; exact hw4 _ (by omega)⟩,
            (hed _).mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            by rw [hl4 1 (by omega), h3]; rfl⟩
        · exact ⟨⟨4 * t + 0, by dsimp [addFam]; exact hw4 _ (by omega)⟩,
            (hed _).mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            by rw [hl4 0 (by omega), h3]; rfl⟩
    · have hteq : t = n := by omega
      subst hteq
      have hx0 : bitOf (v 0) t = 0 := bitOf_eq_zero_of_ge (hv 0)
      have hy0 : bitOf (v 1) t = 0 := bitOf_eq_zero_of_ge (hv 1)
      have hl4n : (addFam.circ t).evalLayer (encodeArgs t v) 4
            ⟨4 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = carryB := by
        rw [Bool.eq_iff_iff]
        conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
        have hd : 3 < (addFam.circ t).depth := by dsimp [addFam]; omega
        have hgl : (addFam.circ t).gateLayer ⟨3, hd⟩
            ⟨4 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = .and := rfl
        simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
        have hed : ∀ a : Fin (addFam.circ t).width,
            ((addFam.circ t).edge ⟨3, hd⟩ a
              ⟨4 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = true) ↔ a.1 = 2 * t := by
          intro a; dsimp [addFam]; simp only [decide_eq_true_eq]
          constructor
          · rintro (⟨t', _, h | h | h | h⟩ | ⟨_, h⟩) <;> omega
          · intro h; exact Or.inr ⟨trivial, h⟩
        constructor
        · intro hall
          have h1 := hall ⟨2 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ ((hed _).mpr rfl)
          rw [(hcarry_w t le_rfl).1] at h1; exact h1
        · intro hc a ha
          have haeq : a = ⟨2 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
            ext; exact (hed a).mp ha
          rw [haeq, (hcarry_w t le_rfl).1]; exact hc
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 4 < (addFam.circ t).depth := by dsimp [addFam]; omega
      have hgl : (addFam.circ t).gateLayer ⟨4, hd⟩
          ⟨t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = .or := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq, hbit_eq, hx0, hy0, zero_add]
      have hed : ∀ a : Fin (addFam.circ t).width,
          ((addFam.circ t).edge ⟨4, hd⟩ a ⟨t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ = true) ↔
            a.1 = 4 * t := by
        intro a; dsimp [addFam]; simp only [decide_eq_true_eq, lt_self_iff_false, false_and,
          false_or, true_and]
      constructor
      · rintro ⟨a, ha, hev⟩
        have haeq : a = ⟨4 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩ := by
          ext; exact (hed a).mp ha
        rw [haeq, hl4n] at hev; simp [hev]
      · intro h1
        refine ⟨⟨4 * t, by dsimp [addFam]; exact hw4 _ (by omega)⟩, (hed _).mpr rfl, ?_⟩
        rw [hl4n]; cases hc : carryB <;> simp [hc] at h1 ⊢
  simp only [addFam, htn, ↓reduceDIte] at hl5 ⊢
  rw [hl5]
  have hb := bitOf_le_one (v 0 + v 1) t
  interval_cases bitOf (v 0 + v 1) t <;> simp

/-- Addition `v ↦ v 0 + v 1` is in `FO`-uniform `FAC⁰`. -/
theorem inFOUniformFAC0_add : InFOUniformFAC0 (fun v : Fin 2 → ℕ ↦ v 0 + v 1) :=
  ⟨addFam, addFam_isPureAC, addFam_isFOUniform, addFam_computes⟩

/-- Truncated subtraction `v ↦ v 0 - v 1` is in `FO`-uniform `FAC⁰`:
apply `flipArg0Fam` to `addFam` (computing `z = (2^n - 1 - x) + y`), dualize via `twinFam`,
and append one `.and` layer outputting `!bit_n(z) ∧ !bit_t(z)` for `t < n`. -/
theorem inFOUniformFAC0_sub : InFOUniformFAC0 (fun v : Fin 2 → ℕ ↦ v 0 - v 1) := by
  let B : LayeredCircuitFam 2 := (addFam.flipArg0Fam).twinFam
  have hBAC : B.IsPureAC := (addFam.flipArg0Fam).twinFam_isPureAC
    (addFam.flipArg0Fam_isPureAC addFam_isPureAC)
  have hBU : B.IsFOUniform := (addFam.flipArg0Fam).twinFam_isFOUniform
    (addFam.flipArg0Fam_isFOUniform addFam_isFOUniform)
  obtain ⟨φBin, hφBin⟩ := hBU.gate0In
  obtain ⟨φBnot, hφBnot⟩ := hBU.gate0Not
  obtain ⟨φBct, hφBct⟩ := hBU.gate0ConstTrue
  let F : LayeredCircuitFam 2 :=
    { depth := 6
      deg := 6
      circ n :=
        let T := B.circ n
        { depth := 6
          width := (n + 2) ^ 6
          outWidth := n
          hout_le := by
            have h1 : n + 2 ≤ (n + 2) ^ 6 := le_self_pow₀ (by omega) (by omega)
            omega
          gate0 := T.gate0
          hgate0 := T.hgate0
          gateLayer e b := if he : e.1 < 5 then T.gateLayer ⟨e.1, he⟩ b else .and
          hgateLayer e b := by
            split_ifs with h1
            · exact T.hgateLayer ⟨e.1, h1⟩ b
            · exact Or.inl rfl
          edge e a b :=
            if he : e.1 < 5 then T.edge ⟨e.1, he⟩ a b
            else decide (b.1 < n ∧ (a.1 = 2 * n + 1 ∨ a.1 = 2 * b.1 + 1)) }
      hdepth _ := rfl
      hwidth _ := rfl }
  refine ⟨F, fun n e b ↦ ?_, ?_, ?_⟩
  · dsimp only [F]; split_ifs with h1
    · exact hBAC n ⟨e.1, h1⟩ b
    · intro h; cases h
  · refine
      { outLt := ⟨.lt (.var 0) .nParam, fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; simp only [ArithFormula.eval_lt, decide_eq_true_eq]
          simp only [ArithTerm.eval]; dsimp only [F]; exact Iff.rfl⟩
        gate0In := ⟨φBin, fun n a pos ↦ hφBin n a pos⟩
        gate0Not := ⟨φBnot, fun n a pos ↦ hφBnot n a pos⟩
        gate0ConstTrue := ⟨φBct, fun n a ↦ hφBct n a⟩
        gateLayerIsAnd := fun e ↦ if h1 : e.1 < 5 then
            let ⟨φ, hφ⟩ := hBU.gateLayerIsAnd ⟨e.1, h1⟩
            ⟨φ, fun n b ↦ by dsimp only [F]; simp only [h1, ↓reduceDIte]; exact hφ n b⟩
          else ⟨.verum, fun _ _ ↦ by simp [F, h1]⟩
        gateLayerIsOr := fun e ↦ if h1 : e.1 < 5 then
            let ⟨φ, hφ⟩ := hBU.gateLayerIsOr ⟨e.1, h1⟩
            ⟨φ, fun n b ↦ by dsimp only [F]; simp only [h1, ↓reduceDIte]; exact hφ n b⟩
          else ⟨.falsum, fun _ _ ↦ by
            rw [Bool.eq_iff_iff]
            simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
            dsimp only [F]; simp only [h1, ↓reduceDIte]
            intro h; cases h⟩
        edgeFormula := fun e ↦ if h1 : e.1 < 5 then
            let ⟨φ, hφ⟩ := hBU.edgeFormula ⟨e.1, h1⟩
            ⟨φ, fun n a b ↦ by dsimp only [F]; simp only [h1, ↓reduceDIte]; exact hφ n a b⟩
          else
            ⟨.and (.lt (.var 1) .nParam)
              (.or (.eq (.var 0) (.add (.mul (.const 2) .nParam) (.const 1)))
                (.eq (.var 0) (.add (.mul (.const 2) (.var 1)) (.const 1)))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]
                simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
                  Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
                dsimp only [F]; simp only [h1, ↓reduceDIte, decide_eq_true_eq]⟩ }
  · intro n v hv
    have hprefix : ∀ ℓ ≤ 5, ∀ (b : ℕ) (hb : b < (F.circ n).width),
        (F.circ n).evalLayer (encodeArgs n v) ℓ ⟨b, hb⟩ =
          (B.circ n).evalLayer (encodeArgs n v) ℓ ⟨b, hb⟩ := by
      intro ℓ hℓ
      induction ℓ with
      | zero => intro b hb; rfl
      | succ ℓ ih =>
        intro b hb
        have hlt5 : ℓ < 5 := hℓ
        have hlt6 : ℓ < 6 := by omega
        have hb2 : b < (B.circ n).width := hb
        have hgl : (F.circ n).gateLayer ⟨ℓ, hlt6⟩ ⟨b, hb⟩ =
            (B.circ n).gateLayer ⟨ℓ, hlt5⟩ ⟨b, hb2⟩ := by
          dsimp only [F]; simp only [hlt5, ↓reduceDIte]; rfl
        have hed : ∀ (a : ℕ) (ha : a < (F.circ n).width),
            (F.circ n).edge ⟨ℓ, hlt6⟩ ⟨a, ha⟩ ⟨b, hb⟩ =
              (B.circ n).edge ⟨ℓ, hlt5⟩ ⟨a, ha⟩ ⟨b, hb2⟩ := fun a ha ↦ by
          dsimp only [F]; simp only [hlt5, ↓reduceDIte]; rfl
        conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
        conv_rhs => rw [LayeredCircuit.evalLayer.eq_def]
        have hd1 : ℓ < (F.circ n).depth := hlt6
        have hd2 : ℓ < (B.circ n).depth := hlt5
        simp only [hd1, hd2, ↓reduceDIte, hgl]
        have ih' := ih (Nat.le_of_lt hlt5)
        rcases (B.circ n).hgateLayer ⟨ℓ, hd2⟩ ⟨b, hb2⟩ with hg | hg | hg
        · rw [hg]; simp only [decide_eq_decide]
          constructor
          · intro h ⟨a, ha⟩; have := h ⟨a, ha⟩; rwa [hed a ha, ih' a ha] at this
          · intro h ⟨a, ha⟩; have := h ⟨a, ha⟩; rwa [← hed a ha, ← ih' a ha] at this
        · rw [hg]; simp only [decide_eq_decide]
          constructor
          · rintro ⟨⟨a, ha⟩, h1, h2⟩; exact ⟨⟨a, ha⟩, hed a ha ▸ h1, ih' a ha ▸ h2⟩
          · rintro ⟨⟨a, ha⟩, h1, h2⟩; exact ⟨⟨a, ha⟩, (hed a ha).symm ▸ h1, (ih' a ha).symm ▸ h2⟩
        · exact (hBAC n ⟨ℓ, hd2⟩ ⟨b, hb2⟩ hg).elim
    let x := v 0
    let y := v 1
    have hv_eq : v = ![x, y] := by funext i; fin_cases i <;> rfl
    have hx : binLen x ≤ n := hv 0
    have hy : binLen y ≤ n := hv 1
    have hx_lt : x < 2 ^ n := binLen_le_iff.mp hx
    have hy_lt : y < 2 ^ n := binLen_le_iff.mp hy
    let z := (2 ^ n - 1 - x) + y
    have hcomp_len : binLen (2 ^ n - 1 - x) ≤ n := binLen_le_iff.mpr (by omega)
    have hadd_z : (addFam.circ n).evalNat (encodeArgs n ![2 ^ n - 1 - x, y]) = z := by
      have h := addFam_computes n ![2 ^ n - 1 - x, y] (fun i ↦ by fin_cases i <;> assumption)
      simpa [z] using h
    have hw6 : ∀ k ≤ 2 * n + 2, k < (n + 2) ^ 6 := by
      intro k hk
      have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hB_bit : ∀ t (ht : t ≤ n),
        (F.circ n).evalLayer (encodeArgs n v) 5 ⟨2 * t + 1, by dsimp [F]; exact hw6 _ (by omega)⟩ =
          decide (bitOf z t = 0) := by
      intro t ht
      rw [hprefix 5 le_rfl]
      have htw := (addFam.flipArg0Fam).twinFam_evalLayer n (encodeArgs n v) 5 le_rfl
      dsimp only at htw
      have hto : t < (addFam.circ n).outWidth := by dsimp [addFam]; omega
      have ht_w : t < (addFam.circ n).width := lt_of_lt_of_le hto (addFam.circ n).hout_le
      have h1 := (htw.1 ⟨t, ht_w⟩).2
      rw [hv_eq, congrFun (addFam.flipArg0Fam_evalLayer n x y hx hy 5) ⟨t, ht_w⟩] at h1
      have hbit := LayeredCircuit.evalOutBit_eq_bitOf_evalNat (addFam.circ n)
        (encodeArgs n ![2 ^ n - 1 - x, y]) t
      rw [hadd_z] at hbit
      simp only [LayeredCircuit.evalOutBit, addFam.hdepth n, show addFam.depth = 5 from rfl,
        hto, ↓reduceDIte] at hbit
      change (addFam.flipArg0Fam.twinFam.circ n).evalLayer (encodeArgs n v) 5 ⟨2 * t + 1, _⟩ = _
      rw [hv_eq, h1]
      change (!(addFam.circ n).evalLayer (encodeArgs n ![2 ^ n - 1 - x, y]) 5 ⟨t, ht_w⟩) =
        decide (bitOf z t = 0)
      cases hval : (addFam.circ n).evalLayer (encodeArgs n ![2 ^ n - 1 - x, y]) 5 ⟨t, ht_w⟩
      · rw [hval] at hbit; simp only [Bool.false_eq_true, ↓reduceIte] at hbit
        rw [← hbit]; decide
      · rw [hval] at hbit; simp only [↓reduceIte] at hbit
        rw [← hbit]; decide
    have hbl_sub : binLen (x - y) ≤ n := (binLen_mono (Nat.sub_le x y)).trans hx
    change (F.circ n).evalNat (encodeArgs n v) = x - y
    rw [← sum_bitOf_mul_two_pow_of_le hbl_sub]
    dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
    change ∑ t ∈ Finset.range n, _ = _
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n := Finset.mem_range.mp ht
    congr 1
    have hl6 : (F.circ n).evalLayer (encodeArgs n v) 6 ⟨t, by dsimp [F]; exact hw6 _ (by omega)⟩ =
        decide (bitOf (x - y) t = 1) := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 5 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨5, hd⟩
          ⟨t, by dsimp [F]; exact hw6 _ (by omega)⟩ = .and := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨5, hd⟩ a ⟨t, by dsimp [F]; exact hw6 _ (by omega)⟩ = true) ↔
            (a.1 = 2 * n + 1 ∨ a.1 = 2 * t + 1) := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq]; omega
      have hiff_z : (bitOf z n = 0 ∧ bitOf z t = 0) ↔ bitOf (x - y) t = 1 := by
        by_cases hle : y ≤ x
        · have hz_lt : z < 2 ^ n := by dsimp [z]; omega
          have hzn : bitOf z n = 0 := bitOf_eq_zero_of_ge (binLen_le_iff.mpr hz_lt)
          have hcomp_sum : x - y = ∑ k ∈ Finset.range n, (1 - bitOf z k) * 2 ^ k := by
            have htot : ∑ k ∈ Finset.range n, (1 - bitOf z k) * 2 ^ k +
                ∑ k ∈ Finset.range n, bitOf z k * 2 ^ k = ∑ k ∈ Finset.range n, 2 ^ k := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hb := bitOf_le_one z k; interval_cases bitOf z k <;> simp
            have hgeom : ∀ m, ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ih =>
                rw [Finset.sum_range_succ, ih, pow_succ']
                have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
            rw [sum_bitOf_mul_two_pow_of_le (binLen_le_iff.mpr hz_lt), hgeom n] at htot
            dsimp [z] at htot ⊢; omega
          have hbt : bitOf (x - y) t = 1 - bitOf z t := by
            rw [hcomp_sum, LayeredCircuit.bitOf_sum_mul_two_pow n (fun k ↦ 1 - bitOf z k)
              (fun k ↦ by omega)]
            simp [htn]
          rw [hzn, hbt]; have := bitOf_le_one z t; omega
        · have hsub0 : x - y = 0 := by omega
          have hz_ge : 2 ^ n ≤ z := by dsimp [z]; omega
          have hz_lt2 : z < 2 * 2 ^ n := by dsimp [z]; omega
          have hdiv : z / 2 ^ n = 1 := by
            apply Nat.div_eq_of_lt_le
            · simpa using hz_ge
            · simpa [mul_comm] using hz_lt2
          have hzn : bitOf z n = 1 := by rw [bitOf_eq_div_mod, hdiv]
          have hb0 : bitOf 0 t = 0 := by simp [bitOf]
          rw [hsub0, hb0, hzn]; omega
      rw [← hiff_z]
      constructor
      · intro hall
        have h1 := hall ⟨2 * n + 1, by dsimp [F]; exact hw6 _ (by omega)⟩ ((hed _).mpr (Or.inl rfl))
        have h2 := hall ⟨2 * t + 1, by dsimp [F]; exact hw6 _ (by omega)⟩ ((hed _).mpr (Or.inr rfl))
        rw [hB_bit n le_rfl, decide_eq_true_eq] at h1
        rw [hB_bit t (Nat.le_of_lt htn), decide_eq_true_eq] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩ a ha
        rcases (hed a).mp ha with ha1 | ha2
        · have : a = ⟨2 * n + 1, by dsimp [F]; exact hw6 _ (by omega)⟩ := by ext; exact ha1
          rw [this, hB_bit n le_rfl, h1]; decide
        · have : a = ⟨2 * t + 1, by dsimp [F]; exact hw6 _ (by omega)⟩ := by ext; exact ha2
          rw [this, hB_bit t (Nat.le_of_lt htn), h2]; decide
    simp only [F, htn, ↓reduceDIte] at hl6 ⊢
    rw [hl6]
    have hb := bitOf_le_one (x - y) t
    interval_cases bitOf (x - y) t <;> simp

end Papers.lipics_mfcs_2024_10
