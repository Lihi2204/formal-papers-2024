module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and Juha
   Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential
   Equations", lipics-mfcs-2024-10, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CircuitCombinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform `FAC⁰` / `FTC⁰` Base Circuits (`0`, `1`, `πᵢᵖ`, `÷2`, `sg`, `ℓ`, `if`, `bcount`)

Constructs `FO(≤, +, ×, BIT)`-uniform constant-depth polynomial-size circuit families for the
elementary generators of `ACDL` and `TCDL*` as well as `bcount ∈ FTC⁰` (Example 24).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Part 1: Uniform `FAC⁰` Families for `ACDL` Base Generators and `if` -/

/-- Helper constructing a depth-0 `LayeredCircuitFam` from layer-0 gate specifications. -/
private def depth0Fam (p deg : ℕ) (outW : ℕ → ℕ) (hout : ∀ n, outW n ≤ (n + 2) ^ deg)
    (g0 : ∀ n, Fin ((n + 2) ^ deg) → LayeredGateKind)
    (hg0 : ∀ n a, (∃ pos < p * n, g0 n a = .input pos ∨ g0 n a = .not pos) ∨
      (∃ val : Bool, g0 n a = .const val)) : LayeredCircuitFam p where
  depth := 0
  deg := deg
  circ n :=
    { depth := 0
      width := (n + 2) ^ deg
      outWidth := outW n
      hout_le := hout n
      gate0 := g0 n
      hgate0 := hg0 n
      gateLayer e := e.elim0
      hgateLayer e := e.elim0
      edge e := e.elim0 }
  hdepth _ := rfl
  hwidth _ := rfl

/-- `0 : (Fin p → ℕ) → ℕ` is in `FO`-uniform `FAC⁰`. -/
theorem inFOUniformFAC0_constZero (p : ℕ) : InFOUniformFAC0 (fun (_ : Fin p → ℕ) ↦ 0) := by
  let F : LayeredCircuitFam p :=
    depth0Fam p 0 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)
      (fun _ _ ↦ .const false) (fun _ _ ↦ Or.inr ⟨false, rfl⟩)
  refine ⟨F, fun _ e ↦ e.elim0, ?_, fun _ _ _ ↦ by simp [F, depth0Fam, LayeredCircuit.evalNat]⟩
  exact
    { outLt := ⟨.falsum, fun _ _ ↦ by simp [F, depth0Fam, ArithFormula.eval]⟩
      gate0In := ⟨.falsum, fun _ _ _ ↦ by simp [F, depth0Fam, ArithFormula.eval]⟩
      gate0Not := ⟨.falsum, fun _ _ _ ↦ by simp [F, depth0Fam, ArithFormula.eval]⟩
      gate0ConstTrue := ⟨.falsum, fun _ _ ↦ by simp [F, depth0Fam, ArithFormula.eval]⟩
      gateLayerIsAnd := fun e ↦ e.elim0
      gateLayerIsOr := fun e ↦ e.elim0
      edgeFormula := fun e ↦ e.elim0 }

/-- `1 : (Fin p → ℕ) → ℕ` is in `FO`-uniform `FAC⁰`. -/
theorem inFOUniformFAC0_constOne (p : ℕ) : InFOUniformFAC0 (fun (_ : Fin p → ℕ) ↦ 1) := by
  let F : LayeredCircuitFam p :=
    depth0Fam p 0 (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun _ _ ↦ .const true) (fun _ _ ↦ Or.inr ⟨true, rfl⟩)
  refine ⟨F, fun _ e ↦ e.elim0, ?_, fun _ _ _ ↦ by
    simp [F, depth0Fam, LayeredCircuit.evalNat, LayeredCircuit.evalOutBit,
      LayeredCircuit.evalLayer]⟩
  exact
    { outLt := ⟨.verum, fun _ a ↦ by
        have := a.2; rw [Bool.eq_iff_iff]; dsimp [F, depth0Fam] at this ⊢; simp [this]⟩
      gate0In := ⟨.falsum, fun _ _ _ ↦ by simp [F, depth0Fam, ArithFormula.eval]⟩
      gate0Not := ⟨.falsum, fun _ _ _ ↦ by simp [F, depth0Fam, ArithFormula.eval]⟩
      gate0ConstTrue := ⟨.verum, fun _ _ ↦ by simp [F, depth0Fam]⟩
      gateLayerIsAnd := fun e ↦ e.elim0
      gateLayerIsOr := fun e ↦ e.elim0
      edgeFormula := fun e ↦ e.elim0 }

/-- Helper proving uniformity of an input-or-false layer-0 gate specification. -/
private theorem eval_and_lt_eq_input (t₁ t₂ : ArithTerm 2) (n a pos : ℕ) :
    (ArithFormula.and (.lt t₁ .nParam) (.eq (.var 1) t₂)).eval n ![a, pos] = true ↔
      (if t₁.eval n ![a, pos] < n then LayeredGateKind.input (t₂.eval n ![a, pos])
        else .const false) = .input pos := by
  simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval,
    Bool.and_eq_true, decide_eq_true_eq]
  simp only [ArithTerm.eval, Matrix.cons_val_one, Matrix.cons_val_zero]
  by_cases h : t₁.eval n ![a, pos] < n
  · simp only [h, ↓reduceIte, true_and]
    exact ⟨fun heq ↦ congrArg LayeredGateKind.input heq.symm,
      fun heq ↦ by injection heq with h'; exact h'.symm⟩
  · simp [h]

/-- Helper proving uniformity of a `.not (a - n)` band on `n ≤ a < 2 * n`. -/
private theorem eval_not_band (n a pos : ℕ) (g : LayeredGateKind) (hg : ∀ p, g ≠ .not p) :
    (ArithFormula.and (.le .nParam (.var 0))
      (.and (.lt (.var 0) (.mul (.const 2) .nParam))
        (.eq (.var 0) (.add .nParam (.var 1))))).eval n ![a, pos] = true ↔
      (if a < n then LayeredGateKind.input a
        else if a < 2 * n then .not (a - n) else g) = .not pos := by
  simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval,
    Bool.and_eq_true, decide_eq_true_eq]
  simp only [ArithTerm.eval, Matrix.cons_val_one, Matrix.cons_val_zero]
  by_cases h1 : a < n
  · have hnot : ¬(n ≤ a) := by omega
    simp only [h1, hnot, ↓reduceIte, false_and, false_iff]
    intro h; cases h
  · by_cases h2 : a < 2 * n
    · have hge : n ≤ a := by omega
      simp only [h1, h2, hge, ↓reduceIte, true_and]
      exact ⟨fun h ↦ by congr 1; omega, fun h ↦ by injection h with h'; omega⟩
    · simp only [h1, h2, ↓reduceIte, and_false, false_and, false_iff]
      exact hg pos

/-- Projection `v ↦ v i` is in `FO`-uniform `FAC⁰`. -/
theorem inFOUniformFAC0_proj (p : ℕ) (i : Fin p) : InFOUniformFAC0 (fun v : Fin p → ℕ ↦ v i) := by
  let F : LayeredCircuitFam p :=
    depth0Fam p 1 (fun n ↦ n) (fun _ ↦ by simp)
      (fun n a ↦ if a.1 < n then .input (i.1 * n + a.1) else .const false)
      (fun n a ↦ by
        split_ifs with h
        · exact Or.inl ⟨i.1 * n + a.1, by nlinarith [i.isLt], Or.inl rfl⟩
        · exact Or.inr ⟨false, rfl⟩)
  refine ⟨F, fun _ e ↦ e.elim0, ?_, ?_⟩
  · refine
      { outLt := ⟨.lt (.var 0) .nParam, fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; simp only [ArithFormula.eval_lt, decide_eq_true_eq]
          simp only [ArithTerm.eval]; dsimp only [F, depth0Fam]; exact Iff.rfl⟩
        gate0In := ⟨.and (.lt (.var 0) .nParam)
          (.eq (.var 1) (.add (.mul (.const i.1) .nParam) (.var 0))),
          fun n a pos ↦ by
            rw [Bool.eq_iff_iff, decide_eq_true_eq]
            have h := eval_and_lt_eq_input (.var 0)
              (.add (.mul (.const i.1) .nParam) (.var 0)) n a.1 pos.1
            simp only [ArithTerm.eval, Matrix.cons_val_zero] at h
            exact h⟩
        gate0Not := ⟨.falsum, fun _ a _ ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [F, depth0Fam]; split_ifs <;> intro h <;> cases h⟩
        gate0ConstTrue := ⟨.falsum, fun _ a ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [F, depth0Fam]; split_ifs <;> intro h <;> cases h⟩
        gateLayerIsAnd := fun e ↦ e.elim0
        gateLayerIsOr := fun e ↦ e.elim0
        edgeFormula := fun e ↦ e.elim0 }
  · intro n v hv
    dsimp only [F, depth0Fam, LayeredCircuit.evalNat, LayeredCircuit.evalOutBit,
      LayeredCircuit.evalLayer]
    rw [← sum_bitOf_mul_two_pow_of_le (hv i)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n := Finset.mem_range.mp ht
    have hpos_lt : i.1 * n + t < p * n := by nlinarith [i.isLt]
    simp only [htn, hpos_lt, ↓reduceDIte, ↓reduceIte]
    rw [encodeArgs_apply v i ⟨t, htn⟩]
    have hb := bitOf_le_one (v i) t
    interval_cases bitOf (v i) t <;> simp

/-- `div2 : v ↦ v 0 / 2` is in `FO`-uniform `FAC⁰`. -/
theorem inFOUniformFAC0_div2 : InFOUniformFAC0 (fun v : Fin 1 → ℕ ↦ div2 (v 0)) := by
  let F : LayeredCircuitFam 1 :=
    depth0Fam 1 1 (fun n ↦ n) (fun _ ↦ by simp)
      (fun n a ↦ if a.1 + 1 < n then .input (a.1 + 1) else .const false)
      (fun n a ↦ by
        split_ifs with h
        · exact Or.inl ⟨a.1 + 1, by simp; omega, Or.inl rfl⟩
        · exact Or.inr ⟨false, rfl⟩)
  refine ⟨F, fun _ e ↦ e.elim0, ?_, ?_⟩
  · refine
      { outLt := ⟨.lt (.var 0) .nParam, fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; simp only [ArithFormula.eval_lt, decide_eq_true_eq]
          simp only [ArithTerm.eval]; dsimp only [F, depth0Fam]; exact Iff.rfl⟩
        gate0In := ⟨.and (.lt (.add (.var 0) (.const 1)) .nParam)
          (.eq (.var 1) (.add (.var 0) (.const 1))),
          fun n a pos ↦ by
            rw [Bool.eq_iff_iff, decide_eq_true_eq]
            have h := eval_and_lt_eq_input (.add (.var 0) (.const 1))
              (.add (.var 0) (.const 1)) n a.1 pos.1
            simp only [ArithTerm.eval, Matrix.cons_val_zero] at h
            exact h⟩
        gate0Not := ⟨.falsum, fun _ a _ ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [F, depth0Fam]; split_ifs <;> intro h <;> cases h⟩
        gate0ConstTrue := ⟨.falsum, fun _ a ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [F, depth0Fam]; split_ifs <;> intro h <;> cases h⟩
        gateLayerIsAnd := fun e ↦ e.elim0
        gateLayerIsOr := fun e ↦ e.elim0
        edgeFormula := fun e ↦ e.elim0 }
  · intro n v hv
    dsimp only [F, depth0Fam, div2, LayeredCircuit.evalNat, LayeredCircuit.evalOutBit,
      LayeredCircuit.evalLayer]
    have hle : binLen (v 0 / 2) ≤ n := (binLen_mono (Nat.div_le_self _ _)).trans (hv 0)
    rw [← sum_bitOf_mul_two_pow_of_le hle]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n := Finset.mem_range.mp ht
    have hbit : bitOf (v 0 / 2) t = bitOf (v 0) (t + 1) := by
      rw [bitOf_eq_div_mod, bitOf_eq_div_mod, Nat.div_div_eq_div_mul, pow_succ']
    rw [hbit]
    by_cases ht1 : t + 1 < n
    · have hp1 : t + 1 < 1 * n := by omega
      simp only [htn, ht1, hp1, ↓reduceDIte, ↓reduceIte]
      have he := encodeArgs_apply v 0 ⟨t + 1, ht1⟩
      simp only [Fin.val_zero, zero_mul, zero_add] at he
      rw [he]
      have hb := bitOf_le_one (v 0) (t + 1)
      interval_cases bitOf (v 0) (t + 1) <;> simp
    · simp only [htn, ht1, ↓reduceDIte, ↓reduceIte]
      rw [bitOf_eq_zero_of_ge (by have := hv 0; omega)]
      simp

/-- `sg : v ↦ sgNat (v 0)` is in `FO`-uniform `FAC⁰`. -/
theorem inFOUniformFAC0_sg : InFOUniformFAC0 (fun v : Fin 1 → ℕ ↦ sgNat (v 0)) := by
  let F : LayeredCircuitFam 1 :=
    { depth := 1
      deg := 1
      circ n :=
        { depth := 1
          width := (n + 2) ^ 1
          outWidth := 1
          hout_le := by simp
          gate0 a := if a.1 < n then .input a.1 else .const false
          hgate0 a := by
            split_ifs with h
            · exact Or.inl ⟨a.1, by simp; omega, Or.inl rfl⟩
            · exact Or.inr ⟨false, rfl⟩
          gateLayer _ _ := .or
          hgateLayer _ _ := Or.inr (Or.inl rfl)
          edge _ a b := decide (b.1 = 0 ∧ a.1 < n) }
      hdepth _ := rfl
      hwidth _ := rfl }
  refine ⟨F, (fun _ _ _ ↦ by dsimp only [F]; intro h; cases h), ?_, ?_⟩
  · refine
      { outLt := ⟨.eq (.var 0) (.const 0), fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; simp only [ArithFormula.eval, decide_eq_true_eq]
          simp only [ArithTerm.eval]; dsimp only [F]; omega⟩
        gate0In := ⟨.and (.lt (.var 0) .nParam) (.eq (.var 1) (.var 0)), fun n a pos ↦ by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          have h := eval_and_lt_eq_input (.var 0) (.var 0) n a.1 pos.1
          simp only [ArithTerm.eval, Matrix.cons_val_zero] at h
          exact h⟩
        gate0Not := ⟨.falsum, fun _ a _ ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [F]; split_ifs <;> intro h <;> cases h⟩
        gate0ConstTrue := ⟨.falsum, fun _ a ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [F]; split_ifs <;> intro h <;> cases h⟩
        gateLayerIsAnd := fun _ ↦ ⟨.falsum, fun _ _ ↦ by
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          dsimp only [F]; intro h; cases h⟩
        gateLayerIsOr := fun _ ↦ ⟨.verum, fun _ _ ↦ by simp [F]⟩
        edgeFormula := fun _ ↦ ⟨.and (.eq (.var 1) (.const 0)) (.lt (.var 0) .nParam),
          fun _ a b ↦ by
            rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
            rw [Bool.eq_iff_iff]
            simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval,
              Bool.and_eq_true, decide_eq_true_eq]
            simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
            dsimp only [F]; simp only [decide_eq_true_eq]⟩ }
  · intro n v hv
    dsimp only [F, sgNat, LayeredCircuit.evalNat, LayeredCircuit.evalOutBit,
      LayeredCircuit.evalLayer]
    simp only [Finset.sum_range_one, pow_zero, mul_one, zero_lt_one, ↓reduceDIte,
      decide_eq_true_eq, true_and]
    by_cases h0 : v 0 = 0
    · simp only [h0, lt_self_iff_false, ↓reduceIte]
      split_ifs with hex
      · exfalso
        rcases hex with ⟨a, ha, hev⟩
        have hp : a.1 < 1 * n := by omega
        simp only [ha, hp, ↓reduceIte, ↓reduceDIte] at hev
        have he := encodeArgs_apply (n := n) v 0 ⟨a.1, ha⟩
        simp only [Fin.val_zero, zero_mul, zero_add, h0] at he
        have hb0 : bitOf 0 a.1 = 0 := by simp [bitOf]
        rw [he, hb0] at hev; simp at hev
      · rfl
    · have hpos : 0 < v 0 := Nat.pos_of_ne_zero h0
      simp only [hpos, ↓reduceIte]
      split_ifs with hex
      · rfl
      · exfalso; apply hex
        have hbl1 : 1 ≤ binLen (v 0) := binLen_pos_iff.mpr hpos
        have hlt : binLen (v 0) - 1 < n := by have := hv 0; omega
        refine ⟨⟨binLen (v 0) - 1, by simp; omega⟩, hlt, ?_⟩
        have hp : binLen (v 0) - 1 < 1 * n := by omega
        simp only [hlt, hp, ↓reduceIte, ↓reduceDIte]
        have he := encodeArgs_apply (n := n) v 0 ⟨binLen (v 0) - 1, hlt⟩
        simp only [Fin.val_zero, zero_mul, zero_add] at he
        rw [he, bitOf_top_eq_one hpos]; decide

/-- `binLen : v ↦ binLen (v 0)` is in `FO`-uniform `FAC⁰` (depth 2, width `(n + 2)^2`). -/
theorem inFOUniformFAC0_binLen : InFOUniformFAC0 (fun v : Fin 1 → ℕ ↦ binLen (v 0)) := by
  let F : LayeredCircuitFam 1 :=
    { depth := 2
      deg := 2
      circ n :=
        { depth := 2
          width := (n + 2) ^ 2
          outWidth := n + 1
          hout_le := by nlinarith
          gate0 a :=
            if a.1 < n then .input a.1
            else if a.1 < 2 * n then .not (a.1 - n)
            else .const false
          hgate0 a := by
            split_ifs with h1 h2
            · exact Or.inl ⟨a.1, by omega, Or.inl rfl⟩
            · exact Or.inl ⟨a.1 - n, by omega, Or.inr rfl⟩
            · exact Or.inr ⟨false, rfl⟩
          gateLayer e _ := if e.1 = 0 then .and else .or
          hgateLayer e _ := by split_ifs <;> simp
          edge e a b :=
            if e.1 = 0 then
              decide ((1 ≤ b.1 ∧ b.1 ≤ n) ∧ (a.1 + 1 = b.1 ∨ (n + b.1 ≤ a.1 ∧ a.1 < 2 * n)))
            else
              decide (1 ≤ a.1 ∧ a.1 ≤ n ∧ b.1 < n + 1 ∧ a.1.testBit b.1 = true) }
      hdepth _ := rfl
      hwidth _ := rfl }
  refine ⟨F, (fun _ e _ ↦ by dsimp only [F]; split_ifs <;> intro h <;> cases h), ?_, ?_⟩
  · refine
      { outLt := ⟨.lt (.var 0) (.add .nParam (.const 1)), fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; simp only [ArithFormula.eval_lt, decide_eq_true_eq]
          simp only [ArithTerm.eval]; dsimp only [F]; exact Iff.rfl⟩
        gate0In := ⟨.and (.lt (.var 0) .nParam) (.eq (.var 1) (.var 0)), fun n a pos ↦ by
          rcases a with ⟨a, ha⟩; rcases pos with ⟨pos, hpos⟩
          rw [Bool.eq_iff_iff]; dsimp only [F]
          simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval,
            Bool.and_eq_true, decide_eq_true_eq]
          simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases h1 : a < n
          · simp only [h1, ↓reduceIte, true_and]
            constructor
            · intro h; rw [h]
            · intro h; injection h with h'; exact h'.symm
          · simp only [h1, false_and, false_iff, ↓reduceIte]
            split_ifs <;> intro h <;> cases h⟩
        gate0Not := ⟨.and (.le .nParam (.var 0))
          (.and (.lt (.var 0) (.mul (.const 2) .nParam))
                (.eq (.var 0) (.add .nParam (.var 1)))), fun n a pos ↦ by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          simpa [F] using eval_not_band n a.1 pos.1 (.const false) (fun _ h ↦ by cases h)⟩
        gate0ConstTrue := ⟨.falsum, fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; dsimp only [F]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          split_ifs <;> intro h <;> cases h⟩
        gateLayerIsAnd := fun e ↦ if he : e.1 = 0 then
            ⟨.verum, fun _ _ ↦ by simp [F, he]⟩
          else ⟨.falsum, fun _ _ ↦ by
            rw [Bool.eq_iff_iff]; dsimp only [F]
            simp only [he, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
              decide_eq_true_eq]
            intro h; cases h⟩
        gateLayerIsOr := fun e ↦ if he : e.1 = 0 then
            ⟨.falsum, fun _ _ ↦ by
              rw [Bool.eq_iff_iff]; dsimp only [F]
              simp only [he, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
                decide_eq_true_eq]
              intro h; cases h⟩
          else ⟨.verum, fun _ _ ↦ by simp [F, he]⟩
        edgeFormula := fun e ↦ if he : e.1 = 0 then
            ⟨.and (.and (.le (.const 1) (.var 1)) (.le (.var 1) .nParam))
              (.or (.eq (.add (.var 0) (.const 1)) (.var 1))
                (.and (.le (.add .nParam (.var 1)) (.var 0))
                  (.lt (.var 0) (.mul (.const 2) .nParam)))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [he, ↓reduceIte, ArithFormula.eval_and,
                  ArithFormula.eval_lt, ArithFormula.eval,
                  Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
          else
            ⟨.and (.le (.const 1) (.var 0))
              (.and (.le (.var 0) .nParam)
                (.and (.lt (.var 1) (.add .nParam (.const 1)))
                  (.bit (.var 0) (.var 1)))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [he, ↓reduceIte, ArithFormula.eval_and,
                  ArithFormula.eval_lt, ArithFormula.eval,
                  Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩ }
  · intro n v hv
    have hl1 : ∀ k (hk1 : 1 ≤ k) (hkn : k ≤ n),
        (F.circ n).evalLayer (encodeArgs n v) 1 ⟨k, by dsimp [F]; nlinarith⟩ =
          decide (binLen (v 0) = k) := by
      intro k hk1 hkn
      rw [Bool.eq_iff_iff]
      dsimp only [F, LayeredCircuit.evalLayer]
      simp only [Nat.zero_lt_two, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hall
        have htop_b : bitOf (v 0) (k - 1) = 1 := by
          have h1 := hall ⟨k - 1, by nlinarith [Nat.sub_le k 1]⟩
            ⟨⟨hk1, hkn⟩, Or.inl (by dsimp; omega)⟩
          have hlt : k - 1 < n := by omega
          have hp : k - 1 < 1 * n := by omega
          simp only [hlt, hp, ↓reduceIte, ↓reduceDIte] at h1
          have he := encodeArgs_apply (n := n) v 0 ⟨k - 1, hlt⟩
          simp only [Fin.val_zero, zero_mul, zero_add] at he
          rw [he] at h1; simpa using h1
        have hge_k : k ≤ binLen (v 0) := by
          by_contra hlt
          have := bitOf_eq_zero_of_ge (x := v 0) (by omega : binLen (v 0) ≤ k - 1)
          omega
        have hle_k : binLen (v 0) ≤ k := by
          apply binLen_lt_add_one_of_bitOf_zero
          intro r hr
          by_cases hrn : r < n
          · have h1 := hall ⟨n + r, by nlinarith⟩
              ⟨⟨hk1, hkn⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩
            have hnot : ¬(n + r < n) := by omega
            have hlt2 : n + r < 2 * n := by omega
            have hp : n + r - n < 1 * n := by omega
            simp only [hnot, hlt2, hp, ↓reduceIte, ↓reduceDIte] at h1
            have he := encodeArgs_apply (n := n) v 0 ⟨r, hrn⟩
            simp only [Fin.val_zero, zero_mul, zero_add] at he
            have hfin : (⟨n + r - n, hp⟩ : Fin (1 * n)) = ⟨r, by omega⟩ := by ext; dsimp; omega
            rw [hfin, he] at h1
            have hb := bitOf_le_one (v 0) r
            interval_cases bitOf (v 0) r
            · rfl
            · simp at h1
          · exact bitOf_eq_zero_of_ge (by have := hv 0; omega)
        omega
      · intro hbl a ha
        rcases ha.2 with hpred | ⟨hlo, hhi⟩
        · have hlt : a.1 < n := by omega
          have hp : a.1 < 1 * n := by omega
          simp only [hlt, hp, ↓reduceIte, ↓reduceDIte]
          have he := encodeArgs_apply (n := n) v 0 ⟨a.1, hlt⟩
          simp only [Fin.val_zero, zero_mul, zero_add] at he
          rw [he, show a.1 = binLen (v 0) - 1 by omega,
            bitOf_top_eq_one (binLen_pos_iff.mp (by omega))]
          decide
        · have hnot : ¬(a.1 < n) := by omega
          have hp : a.1 - n < 1 * n := by omega
          have hsub : a.1 - n < n := by omega
          simp only [hnot, hhi, hp, ↓reduceIte, ↓reduceDIte]
          have he := encodeArgs_apply (n := n) v 0 ⟨a.1 - n, hsub⟩
          simp only [Fin.val_zero, zero_mul, zero_add] at he
          rw [he, bitOf_eq_zero_of_ge (by omega)]
          decide
    have hbl_le : binLen (binLen (v 0)) ≤ n + 1 := by
      have h1 : binLen (v 0) < 2 ^ (n + 1) := by
        calc binLen (v 0) ≤ n := hv 0
          _ < 2 ^ n := Nat.lt_two_pow_self
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
      exact binLen_le_iff.mpr h1
    change (F.circ n).evalNat (encodeArgs n v) = binLen (v 0)
    rw [← sum_bitOf_mul_two_pow_of_le hbl_le]
    dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
    change ∑ t ∈ Finset.range (n + 1), _ = _
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n + 1 := Finset.mem_range.mp ht
    congr 1
    have hout : (F.circ n).evalLayer (encodeArgs n v) 2 ⟨t, by dsimp [F]; nlinarith⟩ =
        (binLen (v 0)).testBit t := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 1 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨1, hd⟩ ⟨t, by dsimp [F]; nlinarith⟩ = .or := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨1, hd⟩ a ⟨t, by dsimp [F]; nlinarith⟩ = true) ↔
            (1 ≤ a.1 ∧ a.1 ≤ n ∧ a.1.testBit t = true) := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq, htn, true_and]
      constructor
      · rintro ⟨a, ha, hev⟩
        obtain ⟨ha1, han, htb⟩ := (hed a).mp ha
        have h1 := hl1 a.1 ha1 han
        have haeq : (⟨a.1, by dsimp [F]; nlinarith⟩ : Fin (F.circ n).width) = a := by ext; rfl
        rw [haeq, hev] at h1
        have hbe : binLen (v 0) = a.1 := of_decide_eq_true h1.symm
        rw [hbe]; exact htb
      · intro htb
        have hpos : 1 ≤ binLen (v 0) := by
          by_contra h0
          have hz : binLen (v 0) = 0 := by omega
          rw [hz, Nat.zero_testBit] at htb; cases htb
        refine ⟨⟨binLen (v 0), by dsimp [F]; have := hv 0; nlinarith⟩,
          (hed _).mpr ⟨hpos, hv 0, htb⟩, ?_⟩
        rw [hl1 (binLen (v 0)) hpos (hv 0)]; simp
    simp only [F, htn, ↓reduceDIte] at hout ⊢
    rw [hout, bitOf]

/-- Conditional `v ↦ if v 0 = 0 then v 1 else v 2` is in `FO`-uniform `FAC⁰`. -/
theorem inFOUniformFAC0_ifFn :
    InFOUniformFAC0 (fun v : Fin 3 → ℕ ↦ if v 0 = 0 then v 1 else v 2) := by
  let F : LayeredCircuitFam 3 :=
    { depth := 3
      deg := 2
      circ n :=
        { depth := 3
          width := (n + 2) ^ 2
          outWidth := n
          hout_le := by nlinarith
          gate0 a :=
            if a.1 < n then .input a.1
            else if a.1 < 2 * n then .not (a.1 - n)
            else if a.1 < 3 * n then .input (a.1 - n)
            else if a.1 < 4 * n then .input (a.1 - n)
            else .const false
          hgate0 a := by
            split_ifs with h1 h2 h3 h4
            · exact Or.inl ⟨a.1, by omega, Or.inl rfl⟩
            · exact Or.inl ⟨a.1 - n, by omega, Or.inr rfl⟩
            · exact Or.inl ⟨a.1 - n, by omega, Or.inl rfl⟩
            · exact Or.inl ⟨a.1 - n, by omega, Or.inl rfl⟩
            · exact Or.inr ⟨false, rfl⟩
          gateLayer e b :=
            if e.1 = 0 then (if b.1 = 1 then .and else .or)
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
              decide ((b.1 = 0 ∧ a.1 < n) ∨
                (b.1 = 1 ∧ n ≤ a.1 ∧ a.1 < 2 * n) ∨
                (2 * n ≤ b.1 ∧ b.1 < 4 * n ∧ a.1 = b.1))
            else if e.1 = 1 then
              decide ((b.1 < n ∧ (a.1 = 1 ∨ a.1 = 2 * n + b.1)) ∨
                (n ≤ b.1 ∧ b.1 < 2 * n ∧ (a.1 = 0 ∨ a.1 = 2 * n + b.1)))
            else
              decide (b.1 < n ∧ (a.1 = b.1 ∨ a.1 = n + b.1)) }
      hdepth _ := rfl
      hwidth _ := rfl }
  refine ⟨F, (fun _ e _ ↦ by dsimp only [F]; split_ifs <;> intro h <;> cases h), ?_, ?_⟩
  · refine
      { outLt := ⟨.lt (.var 0) .nParam, fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; simp only [ArithFormula.eval_lt, decide_eq_true_eq]
          simp only [ArithTerm.eval]; dsimp only [F]; exact Iff.rfl⟩
        gate0In := ⟨.or
          (.and (.lt (.var 0) .nParam) (.eq (.var 1) (.var 0)))
          (.and (.le (.mul (.const 2) .nParam) (.var 0))
            (.and (.lt (.var 0) (.mul (.const 4) .nParam))
              (.eq (.var 0) (.add .nParam (.var 1))))), fun n a pos ↦ by
          rcases a with ⟨a, ha⟩; rcases pos with ⟨pos, hpos⟩
          rw [Bool.eq_iff_iff]; dsimp only [F]
          simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases h1 : a < n
          · have hnot : ¬(2 * n ≤ a) := by omega
            simp only [h1, hnot, ↓reduceIte, true_and, false_and, or_false]
            constructor
            · intro h; rw [h]
            · intro h; injection h with h'; exact h'.symm
          · by_cases h2 : a < 2 * n
            · have hnot : ¬(2 * n ≤ a) := by omega
              simp only [h1, h2, hnot, ↓reduceIte, false_and, or_false, false_iff]
              intro h; cases h
            · by_cases h3 : a < 3 * n
              · have hge : 2 * n ≤ a := by omega
                have h4 : a < 4 * n := by omega
                simp only [h1, h2, h3, hge, h4, ↓reduceIte, false_and, true_and, false_or]
                constructor
                · intro h; congr 1; omega
                · intro h; injection h with h'; omega
              · by_cases h4 : a < 4 * n
                · have hge : 2 * n ≤ a := by omega
                  simp only [h1, h2, h3, hge, h4, ↓reduceIte, false_and, true_and, false_or]
                  constructor
                  · intro h; congr 1; omega
                  · intro h; injection h with h'; omega
                · simp only [h1, h2, h3, h4, ↓reduceIte, false_and, and_false, or_false, false_iff]
                  intro h; cases h⟩
        gate0Not := ⟨.and (.le .nParam (.var 0))
          (.and (.lt (.var 0) (.mul (.const 2) .nParam))
            (.eq (.var 0) (.add .nParam (.var 1)))), fun n a pos ↦ by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          simpa [F] using eval_not_band n a.1 pos.1
            (if a.1 < 3 * n then .input (a.1 - n)
              else if a.1 < 4 * n then .input (a.1 - n) else .const false)
            (fun _ ↦ by split_ifs <;> intro h <;> cases h)⟩
        gate0ConstTrue := ⟨.falsum, fun _ a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; dsimp only [F]
          simp only [ArithFormula.eval, Bool.false_eq_true, false_iff, decide_eq_true_eq]
          split_ifs <;> intro h <;> cases h⟩
        gateLayerIsAnd := fun e ↦ if h0 : e.1 = 0 then
            ⟨.eq (.var 0) (.const 1), fun _ a ↦ by
              rcases a with ⟨a, ha⟩
              rw [Bool.eq_iff_iff]; dsimp only [F]
              simp only [h0, ↓reduceIte, ArithFormula.eval, decide_eq_true_eq]
              simp only [ArithTerm.eval]
              by_cases ha' : a = 1 <;> simp [ha']⟩
          else if h1 : e.1 = 1 then ⟨.verum, fun _ _ ↦ by simp [F, h1]⟩
          else ⟨.falsum, fun _ _ ↦ by
            rw [Bool.eq_iff_iff]; dsimp only [F]
            simp only [h0, h1, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
              decide_eq_true_eq]
            intro h; cases h⟩
        gateLayerIsOr := fun e ↦ if h0 : e.1 = 0 then
            ⟨.not (.eq (.var 0) (.const 1)), fun _ a ↦ by
              rcases a with ⟨a, ha⟩
              rw [Bool.eq_iff_iff]; dsimp only [F]
              simp only [h0, ↓reduceIte, ArithFormula.eval, Bool.not_eq_true',
                decide_eq_false_iff_not, decide_eq_true_eq]
              simp only [ArithTerm.eval]
              by_cases ha' : a = 1 <;> simp [ha']⟩
          else if h1 : e.1 = 1 then ⟨.falsum, fun _ _ ↦ by
            rw [Bool.eq_iff_iff]; dsimp only [F]
            simp only [h0, ↓reduceIte]
            simp only [h1, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
              decide_eq_true_eq]
            intro h; cases h⟩
          else ⟨.verum, fun _ _ ↦ by simp [F, h0, h1]⟩
        edgeFormula := fun e ↦ if h0 : e.1 = 0 then
            ⟨.or (.and (.eq (.var 1) (.const 0)) (.lt (.var 0) .nParam))
              (.or (.and (.eq (.var 1) (.const 1))
                  (.and (.le .nParam (.var 0)) (.lt (.var 0) (.mul (.const 2) .nParam))))
                (.and (.le (.mul (.const 2) .nParam) (.var 1))
                  (.and (.lt (.var 1) (.mul (.const 4) .nParam)) (.eq (.var 0) (.var 1))))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [h0, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  ArithFormula.eval_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
          else if h1 : e.1 = 1 then
            ⟨.or (.and (.lt (.var 1) .nParam)
                (.or (.eq (.var 0) (.const 1))
                  (.eq (.var 0) (.add (.mul (.const 2) .nParam) (.var 1)))))
              (.and (.le .nParam (.var 1))
                (.and (.lt (.var 1) (.mul (.const 2) .nParam))
                  (.or (.eq (.var 0) (.const 0))
                    (.eq (.var 0) (.add (.mul (.const 2) .nParam) (.var 1)))))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [h0, ↓reduceIte]
                simp only [h1, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  ArithFormula.eval_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
          else
            ⟨.and (.lt (.var 1) .nParam)
              (.or (.eq (.var 0) (.var 1)) (.eq (.var 0) (.add .nParam (.var 1)))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [h0, h1, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  ArithFormula.eval_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩ }
  · intro n v hv
    have hw3 : ∀ {k}, k ≤ 4 * n + 2 → k < (n + 2) ^ 2 := fun hk ↦ by nlinarith
    have hl1_0 : (F.circ n).evalLayer (encodeArgs n v) 1 ⟨0, by dsimp [F]; exact hw3 (by omega)⟩ =
        decide (v 0 ≠ 0) := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 0 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨0, hd⟩ ⟨0, by dsimp [F]; exact hw3 (by omega)⟩ = .or := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨0, hd⟩ a ⟨0, by dsimp [F]; exact hw3 (by omega)⟩ = true) ↔
            a.1 < n := by
        intro a; dsimp [F]; simp; omega
      constructor
      · rintro ⟨a, ha, hev⟩
        have han : a.1 < n := (hed a).mp ha
        have hp : a.1 < 3 * n := by omega
        dsimp only [F, LayeredCircuit.evalLayer] at hev
        simp only [han, hp, ↓reduceIte, ↓reduceDIte] at hev
        have he := encodeArgs_apply (n := n) v 0 ⟨a.1, han⟩
        simp only [Fin.val_zero, zero_mul, zero_add] at he
        rw [he] at hev
        intro hz; have hb0 : bitOf 0 a.1 = 0 := by simp [bitOf]
        rw [hz, hb0] at hev; simp at hev
      · intro hne
        have hpos : 0 < v 0 := Nat.pos_of_ne_zero hne
        have hlt : binLen (v 0) - 1 < n := by have := hv 0; have := binLen_pos_iff.mpr hpos; omega
        refine ⟨⟨binLen (v 0) - 1, by dsimp [F]; exact hw3 (by omega)⟩, (hed _).mpr hlt, ?_⟩
        dsimp only [F, LayeredCircuit.evalLayer]
        have hp : binLen (v 0) - 1 < 3 * n := by omega
        simp only [hlt, hp, ↓reduceIte, ↓reduceDIte]
        have he := encodeArgs_apply (n := n) v 0 ⟨binLen (v 0) - 1, hlt⟩
        simp only [Fin.val_zero, zero_mul, zero_add] at he
        rw [he, bitOf_top_eq_one hpos]; decide
    have hl1_1 : (F.circ n).evalLayer (encodeArgs n v) 1 ⟨1, by dsimp [F]; exact hw3 (by omega)⟩ =
        decide (v 0 = 0) := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 0 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨0, hd⟩ ⟨1, by dsimp [F]; exact hw3 (by omega)⟩ = .and := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨0, hd⟩ a ⟨1, by dsimp [F]; exact hw3 (by omega)⟩ = true) ↔
            (n ≤ a.1 ∧ a.1 < 2 * n) := by
        intro a; dsimp [F]; simp; omega
      constructor
      · intro hall
        by_contra hne
        have hpos : 0 < v 0 := Nat.pos_of_ne_zero hne
        have hlt : binLen (v 0) - 1 < n := by have := hv 0; have := binLen_pos_iff.mpr hpos; omega
        have h1 := hall ⟨n + (binLen (v 0) - 1), by dsimp [F]; exact hw3 (by omega)⟩
          ((hed _).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
        dsimp only [F, LayeredCircuit.evalLayer] at h1
        have hnot : ¬(n + (binLen (v 0) - 1) < n) := by omega
        have hlt2 : n + (binLen (v 0) - 1) < 2 * n := by omega
        have hp : n + (binLen (v 0) - 1) - n < 3 * n := by omega
        simp only [hnot, hlt2, hp, ↓reduceIte, ↓reduceDIte] at h1
        have he := encodeArgs_apply (n := n) v 0 ⟨binLen (v 0) - 1, hlt⟩
        simp only [Fin.val_zero, zero_mul, zero_add] at he
        have hfin : (⟨n + (binLen (v 0) - 1) - n, hp⟩ : Fin (3 * n)) =
            ⟨binLen (v 0) - 1, by omega⟩ := by ext; dsimp; omega
        rw [hfin, he, bitOf_top_eq_one hpos] at h1; simp at h1
      · intro hz a ha
        obtain ⟨hlo, hhi⟩ := (hed a).mp ha
        dsimp only [F, LayeredCircuit.evalLayer]
        have hnot : ¬(a.1 < n) := by omega
        have hp : a.1 - n < 3 * n := by omega
        simp only [hnot, hhi, hp, ↓reduceIte, ↓reduceDIte]
        have he := encodeArgs_apply (n := n) v 0 ⟨a.1 - n, by omega⟩
        have hb0 : bitOf 0 (a.1 - n) = 0 := by simp [bitOf]
        simp only [Fin.val_zero, zero_mul, zero_add, hz, hb0] at he
        rw [he]; decide
    have hl1_arg1 : ∀ t (ht : t < n),
        (F.circ n).evalLayer (encodeArgs n v) 1 ⟨2 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ =
          decide (bitOf (v 1) t = 1) := by
      intro t ht
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 0 < (F.circ n).depth := by dsimp [F]; omega
      have hne1 : 2 * n + t ≠ 1 := by omega
      have hgl : (F.circ n).gateLayer ⟨0, hd⟩
          ⟨2 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ = .or := by
        dsimp [F]; simp [hne1]
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨0, hd⟩ a ⟨2 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ = true) ↔
            a.1 = 2 * n + t := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq]; omega
      constructor
      · rintro ⟨a, ha, hev⟩
        have haeq : a.1 = 2 * n + t := (hed a).mp ha
        dsimp only [F, LayeredCircuit.evalLayer] at hev
        have h1 : ¬(a.1 < n) := by omega
        have h2 : ¬(a.1 < 2 * n) := by omega
        have h3 : a.1 < 3 * n := by omega
        have hp : a.1 - n < 3 * n := by omega
        simp only [h1, h2, h3, hp, ↓reduceIte, ↓reduceDIte] at hev
        have he := encodeArgs_apply (n := n) v 1 ⟨t, ht⟩
        simp only [Fin.val_one, one_mul] at he
        have hsub : a.1 - n = n + t := by omega
        rw [show (⟨a.1 - n, hp⟩ : Fin (3 * n)) = ⟨n + t, by omega⟩ by ext; exact hsub, he] at hev
        simpa using hev
      · intro hb
        refine ⟨⟨2 * n + t, by dsimp [F]; exact hw3 (by omega)⟩, (hed _).mpr rfl, ?_⟩
        dsimp only [F, LayeredCircuit.evalLayer]
        have h1 : ¬(2 * n + t < n) := by omega
        have h2 : ¬(2 * n + t < 2 * n) := by omega
        have h3 : 2 * n + t < 3 * n := by omega
        have hp : 2 * n + t - n < 3 * n := by omega
        simp only [h1, h2, h3, hp, ↓reduceIte, ↓reduceDIte]
        have he := encodeArgs_apply (n := n) v 1 ⟨t, ht⟩
        simp only [Fin.val_one, one_mul] at he
        have hsub : 2 * n + t - n = n + t := by omega
        rw [show (⟨2 * n + t - n, hp⟩ : Fin (3 * n)) = ⟨n + t, by omega⟩ by ext; exact hsub, he, hb]
        decide
    have hl1_arg2 : ∀ t (ht : t < n),
        (F.circ n).evalLayer (encodeArgs n v) 1 ⟨3 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ =
          decide (bitOf (v 2) t = 1) := by
      intro t ht
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 0 < (F.circ n).depth := by dsimp [F]; omega
      have hne1 : 3 * n + t ≠ 1 := by omega
      have hgl : (F.circ n).gateLayer ⟨0, hd⟩
          ⟨3 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ = .or := by
        dsimp [F]; simp [hne1]
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨0, hd⟩ a ⟨3 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ = true) ↔
            a.1 = 3 * n + t := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq]; omega
      constructor
      · rintro ⟨a, ha, hev⟩
        have haeq : a.1 = 3 * n + t := (hed a).mp ha
        dsimp only [F, LayeredCircuit.evalLayer] at hev
        have h1 : ¬(a.1 < n) := by omega
        have h2 : ¬(a.1 < 2 * n) := by omega
        have h3 : ¬(a.1 < 3 * n) := by omega
        have h4 : a.1 < 4 * n := by omega
        have hp : a.1 - n < 3 * n := by omega
        simp only [h1, h2, h3, h4, hp, ↓reduceIte, ↓reduceDIte] at hev
        have he := encodeArgs_apply (n := n) v 2 ⟨t, ht⟩
        simp only [Fin.val_two] at he
        have hsub : a.1 - n = 2 * n + t := by omega
        rw [show (⟨a.1 - n, hp⟩ : Fin (3 * n)) = ⟨2 * n + t, by omega⟩ by ext; exact hsub,
          he] at hev
        simpa using hev
      · intro hb
        refine ⟨⟨3 * n + t, by dsimp [F]; exact hw3 (by omega)⟩, (hed _).mpr rfl, ?_⟩
        dsimp only [F, LayeredCircuit.evalLayer]
        have h1 : ¬(3 * n + t < n) := by omega
        have h2 : ¬(3 * n + t < 2 * n) := by omega
        have h3 : ¬(3 * n + t < 3 * n) := by omega
        have h4 : 3 * n + t < 4 * n := by omega
        have hp : 3 * n + t - n < 3 * n := by omega
        simp only [h1, h2, h3, h4, hp, ↓reduceIte, ↓reduceDIte]
        have he := encodeArgs_apply (n := n) v 2 ⟨t, ht⟩
        simp only [Fin.val_two] at he
        have hsub : 3 * n + t - n = 2 * n + t := by omega
        rw [show (⟨3 * n + t - n, hp⟩ : Fin (3 * n)) = ⟨2 * n + t, by omega⟩ by ext; exact hsub,
          he, hb]
        decide
    have hbl : binLen (if v 0 = 0 then v 1 else v 2) ≤ n := by
      split_ifs
      · exact hv 1
      · exact hv 2
    change (F.circ n).evalNat (encodeArgs n v) = if v 0 = 0 then v 1 else v 2
    rw [← sum_bitOf_mul_two_pow_of_le hbl]
    dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
    change ∑ t ∈ Finset.range n, _ = _
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n := Finset.mem_range.mp ht
    congr 1
    have hl2_1 : (F.circ n).evalLayer (encodeArgs n v) 2 ⟨t, by dsimp [F]; exact hw3 (by omega)⟩ =
        decide (v 0 = 0 ∧ bitOf (v 1) t = 1) := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 1 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨1, hd⟩
          ⟨t, by dsimp [F]; exact hw3 (by omega)⟩ = .and := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨1, hd⟩ a ⟨t, by dsimp [F]; exact hw3 (by omega)⟩ = true) ↔
            (a.1 = 1 ∨ a.1 = 2 * n + t) := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq]; omega
      constructor
      · intro hall
        have h1 := hall ⟨1, by dsimp [F]; exact hw3 (by omega)⟩ ((hed _).mpr (Or.inl rfl))
        have h2 := hall ⟨2 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ ((hed _).mpr (Or.inr rfl))
        rw [hl1_1] at h1; rw [hl1_arg1 t htn] at h2
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      · rintro ⟨hz, hb⟩ a ha
        rcases (hed a).mp ha with ha1 | ha2
        · have : a = ⟨1, by dsimp [F]; exact hw3 (by omega)⟩ := by ext; exact ha1
          rw [this, hl1_1, hz]; decide
        · have : a = ⟨2 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ := by ext; exact ha2
          rw [this, hl1_arg1 t htn, hb]; decide
    have hl2_2 : (F.circ n).evalLayer (encodeArgs n v) 2
          ⟨n + t, by dsimp [F]; exact hw3 (by omega)⟩ =
        decide (v 0 ≠ 0 ∧ bitOf (v 2) t = 1) := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 1 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨1, hd⟩
          ⟨n + t, by dsimp [F]; exact hw3 (by omega)⟩ = .and := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨1, hd⟩ a ⟨n + t, by dsimp [F]; exact hw3 (by omega)⟩ = true) ↔
            (a.1 = 0 ∨ a.1 = 3 * n + t) := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq]; omega
      constructor
      · intro hall
        have h1 := hall ⟨0, by dsimp [F]; exact hw3 (by omega)⟩ ((hed _).mpr (Or.inl rfl))
        have h2 := hall ⟨3 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ ((hed _).mpr (Or.inr rfl))
        rw [hl1_0] at h1; rw [hl1_arg2 t htn] at h2
        exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      · rintro ⟨hne, hb⟩ a ha
        rcases (hed a).mp ha with ha0 | ha3
        · have : a = ⟨0, by dsimp [F]; exact hw3 (by omega)⟩ := by ext; exact ha0
          rw [this, hl1_0]; simpa using hne
        · have : a = ⟨3 * n + t, by dsimp [F]; exact hw3 (by omega)⟩ := by ext; exact ha3
          rw [this, hl1_arg2 t htn, hb]; decide
    have hl3 : (F.circ n).evalLayer (encodeArgs n v) 3 ⟨t, by dsimp [F]; exact hw3 (by omega)⟩ =
        decide (bitOf (if v 0 = 0 then v 1 else v 2) t = 1) := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 2 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨2, hd⟩
          ⟨t, by dsimp [F]; exact hw3 (by omega)⟩ = .or := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨2, hd⟩ a ⟨t, by dsimp [F]; exact hw3 (by omega)⟩ = true) ↔
            (a.1 = t ∨ a.1 = n + t) := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq]; omega
      constructor
      · rintro ⟨a, ha, hev⟩
        rcases (hed a).mp ha with ha1 | ha2
        · have : a = ⟨t, by dsimp [F]; exact hw3 (by omega)⟩ := by ext; exact ha1
          rw [this, hl2_1, decide_eq_true_eq] at hev
          simp [hev.1, hev.2]
        · have : a = ⟨n + t, by dsimp [F]; exact hw3 (by omega)⟩ := by ext; exact ha2
          rw [this, hl2_2, decide_eq_true_eq] at hev
          simp [hev.1, hev.2]
      · intro hb
        by_cases hz : v 0 = 0
        · simp only [hz, ↓reduceIte] at hb
          refine ⟨⟨t, by dsimp [F]; exact hw3 (by omega)⟩, (hed _).mpr (Or.inl rfl), ?_⟩
          rw [hl2_1]; simp [hz, hb]
        · simp only [hz, ↓reduceIte] at hb
          refine ⟨⟨n + t, by dsimp [F]; exact hw3 (by omega)⟩, (hed _).mpr (Or.inr rfl), ?_⟩
          rw [hl2_2]; simp [hz, hb]
    simp only [F, htn, ↓reduceDIte] at hl3 ⊢
    rw [hl3]
    have hb := bitOf_le_one (if v 0 = 0 then v 1 else v 2) t
    interval_cases bitOf (if v 0 = 0 then v 1 else v 2) t <;> simp

/-! ### Part 3: Uniform Depth-3 Threshold Circuit for `bcount` in `FTC⁰` -/

/-- `bcount : v ↦ bcount (v 0)` is in `FO`-uniform `FTC⁰` (depth 3, width `(n + 2)^2`). -/
theorem inFOUniformFTC0_bcount : InFOUniformFTC0 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) := by
  let F : LayeredCircuitFam 1 :=
    { depth := 3
      deg := 2
      circ n :=
        { depth := 3
          width := (n + 2) ^ 2
          outWidth := n + 1
          hout_le := by nlinarith
          gate0 a :=
            if a.1 < n then .input a.1
            else if a.1 < 2 * n then .not (a.1 - n)
            else if a.1 < 3 * n + 2 then .const true
            else .const false
          hgate0 a := by
            split_ifs with h1 h2 h3
            · exact Or.inl ⟨a.1, by omega, Or.inl rfl⟩
            · exact Or.inl ⟨a.1 - n, by omega, Or.inr rfl⟩
            · exact Or.inr ⟨true, rfl⟩
            · exact Or.inr ⟨false, rfl⟩
          gateLayer e _ :=
            if e.1 = 0 then .maj
            else if e.1 = 1 then .and
            else .or
          hgateLayer e _ := by
            split_ifs
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          edge e a b :=
            if e.1 = 0 then
              -- Layer 1 (`.maj`): `0..n` compute `Th_k` (`k ≤ weight`);
              -- `n+1..2n+1` compute `Le_k` (`weight ≤ k`).
              decide ((b.1 ≤ n ∧
                  (a.1 < n ∨ (2 * n ≤ a.1 ∧ a.1 + b.1 < 3 * n + 2) ∨
                    (3 * n + 2 ≤ a.1 ∧ a.1 < 3 * n + 2 + b.1))) ∨
                (n + 1 ≤ b.1 ∧ b.1 ≤ 2 * n + 1 ∧
                  ((n ≤ a.1 ∧ a.1 < 2 * n) ∨
                    (2 * n ≤ a.1 ∧ a.1 < n + 1 + b.1) ∨
                    (3 * n + 2 ≤ a.1 ∧ a.1 + b.1 < 5 * n + 3))))
            else if e.1 = 1 then
              decide (b.1 ≤ n ∧ (a.1 = b.1 ∨ a.1 = n + 1 + b.1))
            else
              decide (b.1 < n + 1 ∧ a.1 ≤ n ∧ a.1.testBit b.1 = true) }
      hdepth _ := rfl
      hwidth _ := rfl }
  refine ⟨F, ?_, ?_⟩
  · refine
      { outLt := ⟨.lt (.var 0) (.add .nParam (.const 1)), fun _ a ↦ by
          rcases a with ⟨a, ha⟩; dsimp only [F]; simp [ArithFormula.eval_lt, ArithTerm.eval]⟩
        gate0In := ⟨.and (.lt (.var 0) .nParam) (.eq (.var 1) (.var 0)), fun n a pos ↦ by
          rcases a with ⟨a, ha⟩; rcases pos with ⟨pos, hpos⟩
          rw [Bool.eq_iff_iff]; dsimp only [F]
          simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval,
            Bool.and_eq_true, decide_eq_true_eq]
          simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases h1 : a < n
          · simp only [h1, ↓reduceIte, true_and]
            constructor
            · intro h; rw [h]
            · intro h; injection h with h'; exact h'.symm
          · simp only [h1, false_and, false_iff, ↓reduceIte]
            split_ifs <;> intro h <;> cases h⟩
        gate0Not := ⟨.and (.le .nParam (.var 0))
          (.and (.lt (.var 0) (.mul (.const 2) .nParam))
            (.eq (.var 0) (.add .nParam (.var 1)))), fun n a pos ↦ by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          simpa [F] using eval_not_band n a.1 pos.1
            (if a.1 < 3 * n + 2 then .const true else .const false)
            (fun _ ↦ by split_ifs <;> intro h <;> cases h)⟩
        gate0ConstTrue := ⟨.and (.le (.mul (.const 2) .nParam) (.var 0))
          (.lt (.var 0) (.add (.mul (.const 3) .nParam) (.const 2))), fun n a ↦ by
          rcases a with ⟨a, ha⟩
          rw [Bool.eq_iff_iff]; dsimp only [F]
          simp only [ArithFormula.eval_and, ArithFormula.eval_lt,
            ArithFormula.eval, Bool.and_eq_true, decide_eq_true_eq]
          simp only [ArithTerm.eval]
          by_cases h1 : a < n
          · have : ¬(2 * n ≤ a) := by omega
            simp [h1, this]
          · by_cases h2 : a < 2 * n
            · have : ¬(2 * n ≤ a) := by omega
              simp [h1, h2, this]
            · by_cases h3 : a < 3 * n + 2
              · have : 2 * n ≤ a := by omega
                simp [h1, h2, h3, this]
              · simp [h1, h2, h3]⟩
        gateLayerIsAnd := fun e ↦ if h0 : e.1 = 0 then
            ⟨.falsum, fun _ _ ↦ by
              rw [Bool.eq_iff_iff]; dsimp only [F]
              simp only [h0, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
                decide_eq_true_eq]
              intro h; cases h⟩
          else if h1 : e.1 = 1 then ⟨.verum, fun _ _ ↦ by simp [F, h1]⟩
          else ⟨.falsum, fun _ _ ↦ by
            rw [Bool.eq_iff_iff]; dsimp only [F]
            simp only [h0, h1, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
              decide_eq_true_eq]
            intro h; cases h⟩
        gateLayerIsOr := fun e ↦ if h0 : e.1 = 0 then
            ⟨.falsum, fun _ _ ↦ by
              rw [Bool.eq_iff_iff]; dsimp only [F]
              simp only [h0, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
                decide_eq_true_eq]
              intro h; cases h⟩
          else if h1 : e.1 = 1 then ⟨.falsum, fun _ _ ↦ by
            rw [Bool.eq_iff_iff]; dsimp only [F]
            simp only [h0, ↓reduceIte]
            simp only [h1, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true, false_iff,
              decide_eq_true_eq]
            intro h; cases h⟩
          else ⟨.verum, fun _ _ ↦ by simp [F, h0, h1]⟩
        edgeFormula := fun e ↦ if h0 : e.1 = 0 then
            ⟨.or
              (.and (.le (.var 1) .nParam)
                (.or (.lt (.var 0) .nParam)
                  (.or (.and (.le (.mul (.const 2) .nParam) (.var 0))
                      (.lt (.add (.var 0) (.var 1)) (.add (.mul (.const 3) .nParam) (.const 2))))
                    (.and (.le (.add (.mul (.const 3) .nParam) (.const 2)) (.var 0))
                      (.lt (.var 0)
                        (.add (.add (.mul (.const 3) .nParam) (.const 2)) (.var 1)))))))
              (.and (.le (.add .nParam (.const 1)) (.var 1))
                (.and (.le (.var 1) (.add (.mul (.const 2) .nParam) (.const 1)))
                  (.or (.and (.le .nParam (.var 0)) (.lt (.var 0) (.mul (.const 2) .nParam)))
                    (.or (.and (.le (.mul (.const 2) .nParam) (.var 0))
                        (.lt (.var 0) (.add (.add .nParam (.const 1)) (.var 1))))
                      (.and (.le (.add (.mul (.const 3) .nParam) (.const 2)) (.var 0))
                        (.lt (.add (.var 0) (.var 1))
                          (.add (.mul (.const 5) .nParam) (.const 3)))))))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [h0, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  ArithFormula.eval_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
          else if h1 : e.1 = 1 then
            ⟨.and (.le (.var 1) .nParam)
              (.or (.eq (.var 0) (.var 1))
                (.eq (.var 0) (.add (.add .nParam (.const 1)) (.var 1)))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [h0, ↓reduceIte]
                simp only [h1, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩
          else
            ⟨.and (.lt (.var 1) (.add .nParam (.const 1)))
              (.and (.le (.var 0) .nParam) (.bit (.var 0) (.var 1))),
              fun _ a b ↦ by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                rw [Bool.eq_iff_iff]; dsimp only [F]
                simp only [h0, h1, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  ArithFormula.eval_lt, Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, Matrix.cons_val_zero, Matrix.cons_val_one]⟩ }
  · intro n v hv
    let x := v 0
    have hxn : binLen x ≤ n := hv 0
    let w := bcount x
    have hw_card : w = (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 1).card := by
      dsimp only [w, bcount]
      have hsub := Finset.sum_subset (Finset.range_mono hxn)
        (f := fun r ↦ bitOf x r) (fun r hr hnot ↦ by
          rw [Finset.mem_range] at hr hnot
          exact bitOf_eq_zero_of_ge (by omega))
      rw [hsub, ← Fin.sum_univ_eq_sum_range]
      calc ∑ i : Fin n, bitOf x i.1
          = ∑ i : Fin n, if bitOf x i.1 = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hb := bitOf_le_one x i.1; interval_cases bitOf x i.1 <;> simp
        _ = (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 1).card := by
            simp [Finset.sum_boole]
    have hwn : w ≤ n := by
      rw [hw_card]
      exact (Finset.card_le_univ _).trans (by simp)
    have hcard_range_fin : ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ (n + 2) ^ 2 →
        (Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦ lo ≤ a.1 ∧ a.1 < hi).card = hi - lo := by
      intro lo hi hlo hhi
      let emb : Fin (hi - lo) → Fin ((n + 2) ^ 2) := fun i ↦ ⟨lo + i.1, by omega⟩
      have hinj : Function.Injective emb := by
        intro i j h; ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
      have heq : (Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦ lo ≤ a.1 ∧ a.1 < hi) =
          Finset.univ.image emb := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨⟨a.1 - lo, by omega⟩, ?_⟩; ext; dsimp [emb]; omega
        · rintro ⟨i, rfl⟩; dsimp [emb]; omega
      rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hl0_in : ∀ a : Fin ((n + 2) ^ 2), a.1 < n →
        (F.circ n).evalLayer (encodeArgs n v) 0 a = decide (bitOf x a.1 = 1) := by
      intro a ha
      dsimp only [F, LayeredCircuit.evalLayer]
      have hp : a.1 < 1 * n := by omega
      simp only [ha, hp, ↓reduceIte, ↓reduceDIte]
      have he := encodeArgs_apply v 0 ⟨a.1, ha⟩
      simpa only [Fin.val_zero, zero_mul, zero_add] using he
    have hl0_not : ∀ a : Fin ((n + 2) ^ 2), n ≤ a.1 → a.1 < 2 * n →
        (F.circ n).evalLayer (encodeArgs n v) 0 a = decide (bitOf x (a.1 - n) = 0) := by
      intro a hlo hhi
      dsimp only [F, LayeredCircuit.evalLayer]
      have h1 : ¬(a.1 < n) := by omega
      have hp : a.1 - n < 1 * n := by omega
      simp only [h1, hhi, hp, ↓reduceIte, ↓reduceDIte]
      have he := encodeArgs_apply (n := n) v 0 ⟨a.1 - n, by omega⟩
      simp only [Fin.val_zero, zero_mul, zero_add] at he
      dsimp only [x]
      rw [he]
      have hb := bitOf_le_one (v 0) (a.1 - n)
      interval_cases bitOf (v 0) (a.1 - n) <;> decide
    have hl0_true : ∀ a : Fin ((n + 2) ^ 2), 2 * n ≤ a.1 → a.1 < 3 * n + 2 →
        (F.circ n).evalLayer (encodeArgs n v) 0 a = true := by
      intro a hlo hhi
      dsimp only [F, LayeredCircuit.evalLayer]
      have h1 : ¬(a.1 < n) := by omega
      have h2 : ¬(a.1 < 2 * n) := by omega
      simp [h1, h2, hhi]
    have hl0_false : ∀ a : Fin ((n + 2) ^ 2), 3 * n + 2 ≤ a.1 →
        (F.circ n).evalLayer (encodeArgs n v) 0 a = false := by
      intro a hlo
      dsimp only [F, LayeredCircuit.evalLayer]
      have h1 : ¬(a.1 < n) := by omega
      have h2 : ¬(a.1 < 2 * n) := by omega
      have h3 : ¬(a.1 < 3 * n + 2) := by omega
      simp [h1, h2, h3]
    have hl1_th : ∀ k (hk : k ≤ n),
        (F.circ n).evalLayer (encodeArgs n v) 1 ⟨k, by dsimp [F]; nlinarith⟩ =
          decide (k ≤ w) := by
      intro k hk
      dsimp only [F, LayeredCircuit.evalLayer]
      simp only [show (0 : ℕ) < 3 by omega, ↓reduceDIte, ↓reduceIte]
      let A := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦ a.1 < n
      let B := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦
        2 * n ≤ a.1 ∧ a.1 < 3 * n + 2 - k
      let C := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦
        3 * n + 2 ≤ a.1 ∧ a.1 < 3 * n + 2 + k
      let S := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦
        (F.circ n).edge ⟨0, by dsimp [F]; omega⟩ a ⟨k, by dsimp [F]; nlinarith⟩ = true
      have hS_eq : S = A ∪ (B ∪ C) := by
        ext a; simp only [S, A, B, C, F, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq]
        omega
      have hdisjBC : Disjoint B C := by
        rw [Finset.disjoint_left]; intro a haB haC
        simp only [B, C, Finset.mem_filter] at haB haC; omega
      have hdisjA : Disjoint A (B ∪ C) := by
        rw [Finset.disjoint_left]; intro a haA haBC
        simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at haA haBC; omega
      have hA_card : A.card = n := by
        have : A = Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦ 0 ≤ a.1 ∧ a.1 < n := by
          ext a; simp [A]
        rw [this, hcard_range_fin 0 n (by omega) (by nlinarith)]; omega
      have hB_card : B.card = n + 2 - k := by
        rw [hcard_range_fin (2 * n) (3 * n + 2 - k) (by omega)
          (by have : 3 * n + 2 - k ≤ 3 * n + 2 := Nat.sub_le _ _; nlinarith)]
        omega
      have hC_card : C.card = k := by
        rw [hcard_range_fin (3 * n + 2) (3 * n + 2 + k) (by omega) (by nlinarith)]; omega
      have hS_card : S.card = 2 * n + 2 := by
        rw [hS_eq, Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjBC,
          hA_card, hB_card, hC_card]; omega
      let S1 := S.filter fun a ↦ (F.circ n).evalLayer (encodeArgs n v) 0 a = true
      let A1 := A.filter fun a ↦ bitOf x a.1 = 1
      have hS1_eq : S1 = A1 ∪ B := by
        ext a; simp only [S1, A1, hS_eq, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨haA | haB | haC, hev⟩
          · left; refine ⟨haA, ?_⟩
            have han : a.1 < n := (Finset.mem_filter.mp haA).2
            rw [hl0_in a han, decide_eq_true_eq] at hev; exact hev
          · exact Or.inr haB
          · exfalso
            have hge : 3 * n + 2 ≤ a.1 := (Finset.mem_filter.mp haC).2.1
            rw [hl0_false a hge] at hev; cases hev
        · rintro (⟨haA, hb1⟩ | haB)
          · refine ⟨Or.inl haA, ?_⟩
            have han : a.1 < n := (Finset.mem_filter.mp haA).2
            rw [hl0_in a han, hb1]; decide
          · refine ⟨Or.inr (Or.inl haB), ?_⟩
            have hB := (Finset.mem_filter.mp haB).2
            exact hl0_true a hB.1 (by omega)
      have hA1_card : A1.card = w := by
        rw [hw_card]
        let emb : Fin n → Fin ((n + 2) ^ 2) := fun i ↦ ⟨i.1, by nlinarith [i.isLt]⟩
        have hinj : Function.Injective emb := by
          intro i j h; ext; exact congrArg (Fin.val : Fin ((n + 2) ^ 2) → ℕ) h
        have heq : A1 = (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 1).image emb := by
          ext a; simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨ha, hb⟩; exact ⟨⟨a.1, ha⟩, hb, by ext; rfl⟩
          · rintro ⟨i, hb, rfl⟩; exact ⟨i.isLt, hb⟩
        rw [heq, Finset.card_image_of_injective _ hinj]
      have hdisjA1B : Disjoint A1 B := by
        rw [Finset.disjoint_left]; intro a ha1 haB
        simp only [A1, A, B, Finset.mem_filter] at ha1 haB; omega
      have hS1_card : S1.card = w + (n + 2 - k) := by
        rw [hS1_eq, Finset.card_union_of_disjoint hdisjA1B, hA1_card, hB_card]
      change decide (S.card < 2 * S1.card) = decide (k ≤ w)
      rw [hS_card, hS1_card, decide_eq_decide]; omega
    have hl1_le : ∀ k (hk : k ≤ n),
        (F.circ n).evalLayer (encodeArgs n v) 1 ⟨n + 1 + k, by dsimp [F]; nlinarith⟩ =
          decide (w ≤ k) := by
      intro k hk
      dsimp only [F, LayeredCircuit.evalLayer]
      simp only [show (0 : ℕ) < 3 by omega, ↓reduceDIte, ↓reduceIte]
      let A := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦ n ≤ a.1 ∧ a.1 < 2 * n
      let B := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦
        2 * n ≤ a.1 ∧ a.1 < 2 * n + k + 2
      let C := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦
        3 * n + 2 ≤ a.1 ∧ a.1 < 4 * n + 2 - k
      let S := Finset.univ.filter fun a : Fin ((n + 2) ^ 2) ↦
        (F.circ n).edge ⟨0, by dsimp [F]; omega⟩ a ⟨n + 1 + k, by dsimp [F]; nlinarith⟩ = true
      have hS_eq : S = A ∪ (B ∪ C) := by
        ext a; simp only [S, A, B, C, F, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq]
        omega
      have hdisjBC : Disjoint B C := by
        rw [Finset.disjoint_left]; intro a haB haC
        simp only [B, C, Finset.mem_filter] at haB haC; omega
      have hdisjA : Disjoint A (B ∪ C) := by
        rw [Finset.disjoint_left]; intro a haA haBC
        simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at haA haBC; omega
      have hA_card : A.card = n := by
        rw [hcard_range_fin n (2 * n) (by omega) (by nlinarith)]; omega
      have hB_card : B.card = k + 2 := by
        rw [hcard_range_fin (2 * n) (2 * n + k + 2) (by omega) (by nlinarith)]; omega
      have hC_card : C.card = n - k := by
        rw [hcard_range_fin (3 * n + 2) (4 * n + 2 - k) (by omega)
          (by have : 4 * n + 2 - k ≤ 4 * n + 2 := Nat.sub_le _ _; nlinarith)]
        omega
      have hS_card : S.card = 2 * n + 2 := by
        rw [hS_eq, Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjBC,
          hA_card, hB_card, hC_card]; omega
      let S1 := S.filter fun a ↦ (F.circ n).evalLayer (encodeArgs n v) 0 a = true
      let A1 := A.filter fun a ↦ bitOf x (a.1 - n) = 0
      have hS1_eq : S1 = A1 ∪ B := by
        ext a; simp only [S1, A1, hS_eq, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨haA | haB | haC, hev⟩
          · left; refine ⟨haA, ?_⟩
            have hA := (Finset.mem_filter.mp haA).2
            rw [hl0_not a hA.1 hA.2, decide_eq_true_eq] at hev; exact hev
          · exact Or.inr haB
          · exfalso
            have hge : 3 * n + 2 ≤ a.1 := (Finset.mem_filter.mp haC).2.1
            rw [hl0_false a hge] at hev; cases hev
        · rintro (⟨haA, hb0⟩ | haB)
          · refine ⟨Or.inl haA, ?_⟩
            have hA := (Finset.mem_filter.mp haA).2
            rw [hl0_not a hA.1 hA.2, hb0]; decide
          · refine ⟨Or.inr (Or.inl haB), ?_⟩
            have hB := (Finset.mem_filter.mp haB).2
            exact hl0_true a hB.1 (by omega)
      have hA1_card : A1.card = n - w := by
        let emb : Fin n → Fin ((n + 2) ^ 2) := fun i ↦ ⟨n + i.1, by nlinarith [i.isLt]⟩
        have hinj : Function.Injective emb := by
          intro i j h; ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
        have heq : A1 = (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 0).image emb := by
          ext a; simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, hb⟩
            refine ⟨⟨a.1 - n, by omega⟩, hb, ?_⟩
            ext; dsimp [emb]; omega
          · rintro ⟨i, hb, rfl⟩
            refine ⟨⟨by dsimp [emb]; omega, by dsimp [emb]; omega⟩, ?_⟩
            simpa [emb] using hb
        rw [heq, Finset.card_image_of_injective _ hinj]
        have hpart : (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 1).card +
            (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 0).card = n := by
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 1)
              (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 0) := by
            rw [Finset.disjoint_left]; intro i h1 h0
            simp only [Finset.mem_filter] at h1 h0; omega
          rw [← Finset.card_union_of_disjoint hdisj]
          have hun : (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 1) ∪
              (Finset.univ.filter fun i : Fin n ↦ bitOf x i.1 = 0) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            have hb := bitOf_le_one x i.1; omega
          rw [hun, Finset.card_univ, Fintype.card_fin]
        rw [hw_card]; omega
      have hdisjA1B : Disjoint A1 B := by
        rw [Finset.disjoint_left]; intro a ha1 haB
        simp only [A1, A, B, Finset.mem_filter] at ha1 haB; omega
      have hS1_card : S1.card = (n - w) + (k + 2) := by
        rw [hS1_eq, Finset.card_union_of_disjoint hdisjA1B, hA1_card, hB_card]
      change decide (S.card < 2 * S1.card) = decide (w ≤ k)
      rw [hS_card, hS1_card, decide_eq_decide]; omega
    have hl2_eq : ∀ k (hk : k ≤ n),
        (F.circ n).evalLayer (encodeArgs n v) 2 ⟨k, by dsimp [F]; nlinarith⟩ =
          decide (w = k) := by
      intro k hk
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 1 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨1, hd⟩ ⟨k, by dsimp [F]; nlinarith⟩ = .and := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨1, hd⟩ a ⟨k, by dsimp [F]; nlinarith⟩ = true) ↔
            (a.1 = k ∨ a.1 = n + 1 + k) := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq]; omega
      constructor
      · intro hall
        have h1 := hall ⟨k, by dsimp [F]; nlinarith⟩ ((hed _).mpr (Or.inl rfl))
        have h2 := hall ⟨n + 1 + k, by dsimp [F]; nlinarith⟩ ((hed _).mpr (Or.inr rfl))
        rw [hl1_th k hk, decide_eq_true_eq] at h1
        rw [hl1_le k hk, decide_eq_true_eq] at h2
        omega
      · intro hwk a ha
        rcases (hed a).mp ha with ha1 | ha2
        · have : a = ⟨k, by dsimp [F]; nlinarith⟩ := by ext; exact ha1
          rw [this, hl1_th k hk, hwk]; simp
        · have : a = ⟨n + 1 + k, by dsimp [F]; nlinarith⟩ := by ext; exact ha2
          rw [this, hl1_le k hk, hwk]; simp
    have hbl_w : binLen w ≤ n + 1 := by
      apply binLen_le_iff.mpr
      calc w ≤ n := hwn
        _ < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
    change (F.circ n).evalNat (encodeArgs n v) = w
    rw [← sum_bitOf_mul_two_pow_of_le hbl_w]
    dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
    change ∑ t ∈ Finset.range (n + 1), _ = _
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n + 1 := Finset.mem_range.mp ht
    congr 1
    have hl3 : (F.circ n).evalLayer (encodeArgs n v) 3 ⟨t, by dsimp [F]; nlinarith⟩ =
        w.testBit t := by
      rw [Bool.eq_iff_iff]
      conv_lhs => rw [LayeredCircuit.evalLayer.eq_def]
      have hd : 2 < (F.circ n).depth := by dsimp [F]; omega
      have hgl : (F.circ n).gateLayer ⟨2, hd⟩ ⟨t, by dsimp [F]; nlinarith⟩ = .or := rfl
      simp only [hd, ↓reduceDIte, hgl, decide_eq_true_eq]
      have hed : ∀ a : Fin (F.circ n).width,
          ((F.circ n).edge ⟨2, hd⟩ a ⟨t, by dsimp [F]; nlinarith⟩ = true) ↔
            (a.1 ≤ n ∧ a.1.testBit t = true) := by
        intro a; dsimp [F]; simp only [decide_eq_true_eq, htn, true_and]
      constructor
      · rintro ⟨a, ha, hev⟩
        obtain ⟨han, htb⟩ := (hed a).mp ha
        have h1 := hl2_eq a.1 han
        have ha' : (⟨a.1, by dsimp [F]; nlinarith⟩ : Fin (F.circ n).width) = a := by ext; rfl
        rw [ha', hev] at h1
        have hweq : w = a.1 := of_decide_eq_true h1.symm
        rw [hweq]; exact htb
      · intro htb
        refine ⟨⟨w, by dsimp [F]; nlinarith⟩, (hed _).mpr ⟨hwn, htb⟩, ?_⟩
        rw [hl2_eq w hwn]; simp
    simp only [F, htn, ↓reduceDIte] at hl3 ⊢
    rw [hl3, bitOf]

end Papers.lipics_mfcs_2024_10
