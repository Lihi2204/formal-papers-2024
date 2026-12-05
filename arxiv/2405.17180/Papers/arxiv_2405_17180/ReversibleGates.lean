module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cavenaghi, Sandro Erba, Claudio
   Zandron, "Boolean Gates Based on Liquid Marbles", arXiv:2405.17180,
   https://arxiv.org/abs/2405.17180. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Simulation
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Papers.arxiv_2405_17180.InteractionGate
public import Papers.arxiv_2405_17180.StandardGates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Reversible and Conservative Liquid-Marble Gates: Toffoli and Fredkin

This module formalizes Section 4 of Luca Cavenaghi, Sandro Erba, and Claudio Zandron,
*"Boolean Gates Based on Liquid Marbles"* (`arXiv:2405.17180`, `main.tex:240-371`), covering
reversibility (`Function.Bijective`), conservativity (preservation of `Cslib.BitString.weight`),
the Toffoli gate (Table 1 and its `AND + XOR` LM realization), and the Fredkin gate (Table 2,
its non-internally-conservative realization from standard gates, and its direct, zero-waste,
internally conservative realization from two interaction gates).

## Main definitions

- `IsReversible`, `IsConservative`: bijectivity and Hamming-weight conservation on
  `Cslib.BitString n` (`main.tex:244,307`).
- `toffoliGate`, `lmToffoliGate`, `ToffoliOp`, `toffoliSignature`, `toffoliInterpretation`:
  the Toffoli gate (`Table 1`, `main.tex:253-299`) and its `Cslib.Circuits` basis.
- `fredkinGate`: the Fredkin conditional-crossover gate (`Table 2`, `main.tex:307-336`).
- `lmStandardFredkinGate`, `lmStandardFredkinWasteCount`: Fredkin realization via Section 3
  standard gates (`main.tex:340-348`).
- `DirectFredkinTrace`, `directFredkinTrace`, `directFredkinGate`: the direct two-interaction-gate
  Fredkin implementation (`main.tex:350-370`) with zero external sensors, syringes, or waste.

## Main results

- `toffoliGate_truthTable`, `toffoliGate_isReversible`, `toffoliGate_not_isConservative`,
  `lmToffoliGate_eq`, `lmToffoliGate_example_110`, `toffoliInterpretation_isComplete`.
- `fredkinGate_truthTable`, `fredkinGate_isReversible`, `fredkinGate_isConservative`,
  `fredkinGate_copy_and_not`, `fredkinGate_and`, `fredkinGate_or`.
- `lmStandardFredkinGate_eq`, `lmStandardFredkinGate_internal_waste_pos`.
- `directFredkinGate_eq`, `directFredkinGate_isReversible`, `directFredkinGate_isConservative`,
  `directFredkinTrace_clashFree`, `directFredkinTrace_zero_waste`,
  `directFredkinTrace_example_010`, `directFredkinTrace_example_101`.
-/

public section

namespace Papers.arxiv_2405_17180

/-! ### Reversibility and conservativity (`main.tex:244,307`) -/

/-- An `n`-bit gate is *reversible* if it defines a bijection between input and output states
(`main.tex:244`). -/
def IsReversible {n : ℕ} (f : Cslib.BitString n → Cslib.BitString n) : Prop :=
  Function.Bijective f

/-- Characterization of `IsReversible`. -/
theorem isReversible_iff {n : ℕ} (f : Cslib.BitString n → Cslib.BitString n) :
    IsReversible f ↔ Function.Bijective f := by
  rfl

/-- An `n`-bit gate is *conservative* if it preserves the number of `1`-bits (liquid marbles)
between input and output (`main.tex:307`), measured via `Cslib.BitString.weight`. -/
def IsConservative {n : ℕ} (f : Cslib.BitString n → Cslib.BitString n) : Prop :=
  ∀ x : Cslib.BitString n, Cslib.BitString.weight (f x) = Cslib.BitString.weight x

/-- Characterization of `IsConservative`. -/
theorem isConservative_iff {n : ℕ} (f : Cslib.BitString n → Cslib.BitString n) :
    IsConservative f ↔ ∀ x : Cslib.BitString n,
      Cslib.BitString.weight (f x) = Cslib.BitString.weight x := by
  rfl

/-- The identity transformation on `n`-bit strings is reversible. -/
theorem isReversible_id (n : ℕ) : IsReversible (id : Cslib.BitString n → Cslib.BitString n) :=
  Function.bijective_id

/-- Composition of reversible gates is reversible. -/
theorem IsReversible.comp {n : ℕ} {f g : Cslib.BitString n → Cslib.BitString n}
    (hf : IsReversible f) (hg : IsReversible g) : IsReversible (f ∘ g) :=
  Function.Bijective.comp hf hg

/-- Every involutive transformation on `n`-bit strings is reversible. -/
theorem isReversible_of_involutive {n : ℕ} {f : Cslib.BitString n → Cslib.BitString n}
    (hf : Function.Involutive f) : IsReversible f :=
  hf.bijective

/-- The identity transformation on `n`-bit strings is conservative. -/
theorem isConservative_id (n : ℕ) : IsConservative (id : Cslib.BitString n → Cslib.BitString n) :=
  fun _ ↦ rfl

/-- Composition of conservative gates is conservative. -/
theorem IsConservative.comp {n : ℕ} {f g : Cslib.BitString n → Cslib.BitString n}
    (hf : IsConservative f) (hg : IsConservative g) : IsConservative (f ∘ g) :=
  fun x ↦ (hf (g x)).trans (hg x)

private theorem weight_fin3 (x : Cslib.BitString 3) :
    Cslib.BitString.weight x = (x 0).toNat + (x 1).toNat + (x 2).toNat := by
  simp only [Cslib.BitString.weight_eq_sum_toNat, Fin.sum_univ_three]

private theorem bitString3_ext {x y : Cslib.BitString 3}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Toffoli gate (`main.tex:250-303`, Table `tab:ToffoliGate`) -/

/-- The 3-input/3-output Toffoli gate (`Table 1`, `main.tex:253-279`), mapping `(c, x₁, x₂)` to
`(y, g₁, g₂) = (c, x₁, (c ∧ x₁) ⊕ x₂)`. -/
def toffoliGate (x : Cslib.BitString 3) : Cslib.BitString 3 :=
  ![x 0, x 1, xor (x 0 && x 1) (x 2)]

/-- First output `y = c` of `toffoliGate`. -/
@[simp] theorem toffoliGate_zero (x : Cslib.BitString 3) : toffoliGate x 0 = x 0 := by
  rfl

/-- Second output `g₁ = x₁` of `toffoliGate`. -/
@[simp] theorem toffoliGate_one (x : Cslib.BitString 3) : toffoliGate x 1 = x 1 := by
  rfl

/-- Third output `g₂ = (c && x₁) ^^ x₂` of `toffoliGate`. -/
@[simp] theorem toffoliGate_two (x : Cslib.BitString 3) :
    toffoliGate x 2 = xor (x 0 && x 1) (x 2) := by
  rfl

/-- Complete 8-row truth-table verification of `toffoliGate` matching `Table 1`
(`main.tex:260-274`). -/
theorem toffoliGate_truthTable :
    toffoliGate ![false, false, false] = ![false, false, false] ∧
    toffoliGate ![false, false, true] = ![false, false, true] ∧
    toffoliGate ![false, true, false] = ![false, true, false] ∧
    toffoliGate ![false, true, true] = ![false, true, true] ∧
    toffoliGate ![true, false, false] = ![true, false, false] ∧
    toffoliGate ![true, false, true] = ![true, false, true] ∧
    toffoliGate ![true, true, false] = ![true, true, true] ∧
    toffoliGate ![true, true, true] = ![true, true, false] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact bitString3_ext (by simp) (by simp) (by simp)

/-- The Toffoli gate is self-inverse (`Function.Involutive`). -/
theorem toffoliGate_involutive : Function.Involutive toffoliGate := by
  intro x
  refine bitString3_ext (by simp) (by simp) ?_
  simp only [toffoliGate_zero, toffoliGate_one, toffoliGate_two]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- The Toffoli gate is reversible (`main.tex:250`). -/
theorem toffoliGate_isReversible : IsReversible toffoliGate :=
  isReversible_of_involutive toffoliGate_involutive

/-- The Toffoli gate is not conservative (`main.tex:302-304`): on `(1, 1, 0)` the number of
`1`-bits increases from `2` to `3`. -/
theorem toffoliGate_not_isConservative : ¬ IsConservative toffoliGate := by
  intro hcons
  have h := hcons ![true, true, false]
  rw [weight_fin3, weight_fin3] at h
  simp only [toffoliGate_zero, toffoliGate_one, toffoliGate_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  cases h

/-- Liquid-marble implementation of the Toffoli gate (`main.tex:282-299`, Fig. `fig:ToffoliUniti1`),
composing an interaction `AND` gate (mode `m₁`) and an interaction `XOR` gate (mode `m₂`) together
with copies of inputs `c` and `x₁`. -/
def lmToffoliGate (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) : Cslib.BitString 3 :=
  ![x 0, x 1, xorGate m₂ (andGate m₁ (x 0) (x 1)) (x 2)]

/-- The liquid-marble `AND + XOR` Toffoli implementation computes `toffoliGate` independently of
the collision modes `m₁, m₂`. -/
@[simp] theorem lmToffoliGate_eq (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    lmToffoliGate m₁ m₂ x = toffoliGate x := by
  refine bitString3_ext ?_ ?_ ?_
  · rfl
  · rfl
  · change xorGate m₂ (andGate m₁ (x 0) (x 1)) (x 2) = xor (x 0 && x 1) (x 2)
    simp only [andGate_eq, xorGate_eq]

/-- The liquid-marble Toffoli implementation is reversible for all collision modes. -/
theorem lmToffoliGate_isReversible (m₁ m₂ : CollisionMode) :
    IsReversible (lmToffoliGate m₁ m₂) := by
  have heq : lmToffoliGate m₁ m₂ = toffoliGate := funext (lmToffoliGate_eq m₁ m₂)
  rw [heq]
  exact toffoliGate_isReversible

/-- Worked example from `main.tex:291-292` (Fig. `fig:ToffoliUniti2`): for input
`(c = 1, x₁ = 1, x₂ = 0)`, the `AND` gate outputs `1`, the `XOR` gate outputs `1`, and the
copied channels yield `(y = 1, g₁ = 1, g₂ = 1)`. -/
theorem lmToffoliGate_example_110 (m₁ m₂ : CollisionMode) :
    andGate m₁ true true = true ∧
    xorGate m₂ (andGate m₁ true true) false = true ∧
    lmToffoliGate m₁ m₂ ![true, true, false] = ![true, true, true] := by
  refine ⟨by simp, by simp, ?_⟩
  rw [lmToffoliGate_eq]
  exact toffoliGate_truthTable.2.2.2.2.2.2.1

/-- Operation symbols for a `Cslib.Circuits` basis generated by the liquid-marble Toffoli gate's
target output `g₂` together with Boolean constants (`main.tex:250`). -/
inductive ToffoliOp where
  /-- Constant Boolean source (`0` or `1`). -/
  | const (value : Bool)
  /-- Target output `g₂ = (c ∧ x₁) ⊕ x₂` of the liquid-marble Toffoli gate. -/
  | toffoliTarget
  deriving DecidableEq

/-- `Cslib.Circuits.Signature` for the Toffoli circuit basis. -/
abbrev toffoliSignature : Cslib.Circuits.Signature where
  Op := ToffoliOp
  Arity
    | .const _ => 0
    | .toffoliTarget => 3

/-- Interpretation of `toffoliSignature` backed by `lmToffoliGate m₁ m₂`. -/
def toffoliInterpretation (m₁ m₂ : CollisionMode) :
    Cslib.Circuits.Interpretation toffoliSignature Bool
  | .const b, _ => b
  | .toffoliTarget, x => lmToffoliGate m₁ m₂ x 2

/-- The liquid-marble Toffoli basis simulates the canonical `Cslib.Circuits.Boolean` De Morgan
basis (realizing `NOT`, `AND`, and `OR` via De Morgan's law), independently of `m₁, m₂`. -/
theorem toffoliInterpretation_simulates_boolean (m₁ m₂ : CollisionMode) :
    (toffoliInterpretation m₁ m₂).Simulates Cslib.Circuits.Boolean.interpretation := by
  rw [Cslib.Circuits.Interpretation.simulates_iff]
  intro op
  cases op with
  | const b =>
    refine ⟨⟨.gate .empty ⟨.const b, fun i ↦ Fin.elim0 i⟩, fun _ ↦ .gate 0⟩, ?_⟩
    intro x
    funext i
    fin_cases i
    rfl
  | not =>
    -- g0 = const true; g1 = toffoliTarget(g0, g0, in0) = (true && true) ^^ in0 = !in0
    let p0 : Cslib.Circuits.Program toffoliSignature 1 1 :=
      .gate .empty ⟨.const true, fun i ↦ Fin.elim0 i⟩
    let p1 : Cslib.Circuits.Program toffoliSignature 1 2 :=
      .gate p0 ⟨.toffoliTarget, ![.gate 0, .gate 0, .input 0]⟩
    refine ⟨⟨p1, fun _ ↦ .gate 1⟩, ?_⟩
    intro x
    funext i
    fin_cases i
    change lmToffoliGate m₁ m₂ ![true, true, x 0] 2 = !(x 0)
    rw [lmToffoliGate_eq]
    simp only [toffoliGate_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases x 0 <;> rfl
  | and =>
    -- g0 = const false; g1 = toffoliTarget(in0, in1, g0) = (in0 && in1) ^^ false = in0 && in1
    let p0 : Cslib.Circuits.Program toffoliSignature 2 1 :=
      .gate .empty ⟨.const false, fun i ↦ Fin.elim0 i⟩
    let p1 : Cslib.Circuits.Program toffoliSignature 2 2 :=
      .gate p0 ⟨.toffoliTarget, ![.input 0, .input 1, .gate 0]⟩
    refine ⟨⟨p1, fun _ ↦ .gate 1⟩, ?_⟩
    intro x
    funext i
    fin_cases i
    change lmToffoliGate m₁ m₂ ![x 0, x 1, false] 2 = (x 0 && x 1)
    rw [lmToffoliGate_eq]
    simp only [toffoliGate_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases x 0 <;> cases x 1 <;> rfl
  | or =>
    -- g0 = const true
    -- g1 = toffoliTarget(g0, g0, in0) = !in0
    -- g2 = toffoliTarget(g0, g0, in1) = !in1
    -- g3 = toffoliTarget(g1, g2, g0) = (!in0 && !in1) ^^ true = in0 || in1
    let p0 : Cslib.Circuits.Program toffoliSignature 2 1 :=
      .gate .empty ⟨.const true, fun i ↦ Fin.elim0 i⟩
    let p1 : Cslib.Circuits.Program toffoliSignature 2 2 :=
      .gate p0 ⟨.toffoliTarget, ![.gate 0, .gate 0, .input 0]⟩
    let p2 : Cslib.Circuits.Program toffoliSignature 2 3 :=
      .gate p1 ⟨.toffoliTarget, ![.gate 0, .gate 0, .input 1]⟩
    let p3 : Cslib.Circuits.Program toffoliSignature 2 4 :=
      .gate p2 ⟨.toffoliTarget, ![.gate 1, .gate 2, .gate 0]⟩
    refine ⟨⟨p3, fun _ ↦ .gate 3⟩, ?_⟩
    intro x
    funext i
    fin_cases i
    change lmToffoliGate m₁ m₂
      ![lmToffoliGate m₁ m₂ ![true, true, x 0] 2,
        lmToffoliGate m₁ m₂ ![true, true, x 1] 2, true] 2 = (x 0 || x 1)
    simp only [lmToffoliGate_eq, toffoliGate_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases x 0 <;> cases x 1 <;> rfl

/-- The liquid-marble Toffoli gate is universal (`IsComplete` in `Cslib.Circuits`; `main.tex:250`).
-/
theorem toffoliInterpretation_isComplete (m₁ m₂ : CollisionMode) :
    (toffoliInterpretation m₁ m₂).IsComplete :=
  (toffoliInterpretation_simulates_boolean m₁ m₂).isComplete

/-! ### Fredkin gate (`main.tex:304-371`, Table `tab:FredkinGate`) -/

/-- The 3-input/3-output Fredkin conditional-crossover gate (`Table 2`, `main.tex:307-336`):
when `u = 1` the data signals `(x₁, x₂)` pass in parallel; when `u = 0` they cross. -/
def fredkinGate (x : Cslib.BitString 3) : Cslib.BitString 3 :=
  ![x 0, if x 0 then x 1 else x 2, if x 0 then x 2 else x 1]

/-- Control output `v = u` of `fredkinGate`. -/
@[simp] theorem fredkinGate_zero (x : Cslib.BitString 3) : fredkinGate x 0 = x 0 := by
  rfl

/-- First data output `y₁` of `fredkinGate`. -/
@[simp] theorem fredkinGate_one (x : Cslib.BitString 3) :
    fredkinGate x 1 = if x 0 then x 1 else x 2 := by
  rfl

/-- Second data output `y₂` of `fredkinGate`. -/
@[simp] theorem fredkinGate_two (x : Cslib.BitString 3) :
    fredkinGate x 2 = if x 0 then x 2 else x 1 := by
  rfl

/-- When the control signal is `true` (`1`), the two data signals travel in parallel
(`main.tex:307`). -/
theorem fredkinGate_parallel_of_control_true {x : Cslib.BitString 3} (hu : x 0 = true) :
    fredkinGate x = x := by
  refine bitString3_ext (by simp) ?_ ?_ <;> simp [hu]

/-- When the control signal is `false` (`0`), the two data signals cross (`main.tex:307`). -/
theorem fredkinGate_swap_of_control_false {x : Cslib.BitString 3} (hu : x 0 = false) :
    fredkinGate x = ![false, x 2, x 1] := by
  refine bitString3_ext (by simp [hu]) ?_ ?_ <;> simp [hu]

/-- Complete 8-row truth-table verification of `fredkinGate` matching `Table 2`
(`main.tex:317-331`). -/
theorem fredkinGate_truthTable :
    fredkinGate ![false, false, false] = ![false, false, false] ∧
    fredkinGate ![false, false, true] = ![false, true, false] ∧
    fredkinGate ![false, true, false] = ![false, false, true] ∧
    fredkinGate ![false, true, true] = ![false, true, true] ∧
    fredkinGate ![true, false, false] = ![true, false, false] ∧
    fredkinGate ![true, false, true] = ![true, false, true] ∧
    fredkinGate ![true, true, false] = ![true, true, false] ∧
    fredkinGate ![true, true, true] = ![true, true, true] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact bitString3_ext (by simp) (by simp) (by simp)

/-- The Fredkin gate is self-inverse (`Function.Involutive`). -/
theorem fredkinGate_involutive : Function.Involutive fredkinGate := by
  intro x
  refine bitString3_ext (by simp) ?_ ?_ <;>
    (simp only [fredkinGate_zero, fredkinGate_one, fredkinGate_two]; cases x 0 <;> rfl)

/-- The Fredkin gate is reversible (`main.tex:304`). -/
theorem fredkinGate_isReversible : IsReversible fredkinGate :=
  isReversible_of_involutive fredkinGate_involutive

/-- The Fredkin gate is conservative (`main.tex:304,307`): the number of `1`-bits (liquid marbles)
is strictly preserved between input and output. -/
theorem fredkinGate_isConservative : IsConservative fredkinGate := by
  intro x
  rw [weight_fin3, weight_fin3]
  simp only [fredkinGate_zero, fredkinGate_one, fredkinGate_two]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- Fan-out and negation gadget: `fredkinGate ![u, true, false] = ![u, u, !u]` simultaneously
preserves `u`, copies `u`, and computes `!u`. -/
theorem fredkinGate_copy_and_not (u : Bool) :
    fredkinGate ![u, true, false] = ![u, u, !u] := by
  refine bitString3_ext (by simp) ?_ ?_ <;> cases u <;> rfl

/-- Conjunction gadget: `fredkinGate ![u, x, false] = ![u, u && x, !u && x]` preserves `u` and
computes `u && x`. -/
theorem fredkinGate_and (u x : Bool) :
    fredkinGate ![u, x, false] = ![u, u && x, !u && x] := by
  refine bitString3_ext (by simp) ?_ ?_ <;> cases u <;> cases x <;> rfl

/-- Disjunction gadget: `fredkinGate ![u, true, x] = ![u, u || x, !u || x]` preserves `u` and
computes `u || x`. -/
theorem fredkinGate_or (u x : Bool) :
    fredkinGate ![u, true, x] = ![u, u || x, !u || x] := by
  refine bitString3_ext (by simp) ?_ ?_ <;> cases u <;> cases x <;> rfl

/-! ### First Fredkin realization using standard LM gates (`main.tex:340-348`) -/

/-- First implementation of the Fredkin gate built from Section 3 standard LM gates (`NOT`, `AND`,
`OR`) and signal copies (`main.tex:340-348`, Fig. `fig:FredkinGate`), computing
`y₁ = OR(AND(u, x₁), AND(NOT u, x₂))` and `y₂ = OR(AND(NOT u, x₁), AND(u, x₂))`. -/
def lmStandardFredkinGate (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) : Cslib.BitString 3 :=
  let u := x 0
  let x₁ := x 1
  let x₂ := x 2
  let nu := notInteractionGate m₁ u
  let y₁ := orGate m₂ (andGate m₁ u x₁) (andGate m₁ nu x₂)
  let y₂ := orGate m₂ (andGate m₁ nu x₁) (andGate m₁ u x₂)
  ![u, y₁, y₂]

/-- Total internal waste marble count generated by the standard-gate Fredkin implementation across
its constituent `NOT`, `AND`, and `OR` gates. -/
def lmStandardFredkinWasteCount (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) : ℕ :=
  let u := x 0
  let x₁ := x 1
  let x₂ := x 2
  let nu := notInteractionGate m₁ u
  notInteractionWasteCount m₁ u +
    andWasteCount m₁ u x₁ + andWasteCount m₁ nu x₂ +
    andWasteCount m₁ nu x₁ + andWasteCount m₁ u x₂ +
    orWasteCount m₂ (andGate m₁ u x₁) (andGate m₁ nu x₂) +
    orWasteCount m₂ (andGate m₁ nu x₁) (andGate m₁ u x₂)

/-- The standard-gate Fredkin implementation computes `fredkinGate` for all collision modes. -/
@[simp] theorem lmStandardFredkinGate_eq (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    lmStandardFredkinGate m₁ m₂ x = fredkinGate x := by
  refine bitString3_ext ?_ ?_ ?_
  · rfl
  · change orGate m₂ (andGate m₁ (x 0) (x 1))
        (andGate m₁ (notInteractionGate m₁ (x 0)) (x 2)) =
      if x 0 then x 1 else x 2
    simp only [orGate_eq, andGate_eq, notInteractionGate_eq]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  · change orGate m₂ (andGate m₁ (notInteractionGate m₁ (x 0)) (x 1))
        (andGate m₁ (x 0) (x 2)) =
      if x 0 then x 2 else x 1
    simp only [orGate_eq, andGate_eq, notInteractionGate_eq]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- As highlighted in `main.tex:341`, the standard-gate Fredkin implementation fails internal
conservativity: its internal sub-gates discard strictly positive waste marbles (e.g. on
`(1, 1, 1)`). -/
theorem lmStandardFredkinGate_internal_waste_pos (m₁ m₂ : CollisionMode) :
    0 < lmStandardFredkinWasteCount m₁ m₂ ![true, true, true] := by
  have hnot := notInteractionGate_marble_balance m₁ true
  simp only [notInteractionGate_eq, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at hnot
  unfold lmStandardFredkinWasteCount
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-! ### Direct two-interaction-gate Fredkin realization (`main.tex:350-370`) -/

/-- Complete internal channel trace of the direct two-interaction-gate liquid-marble Fredkin gate
(`main.tex:350-370`, Figs. `fig:FredkinUniti1`, `fig:FredkinUniti2`). Gate 1 interacts `(u, x₁)`,
routing `collLeft ∨ outerRight` forward as the control input `uMid` of Gate 2, which interacts
`(uMid, x₂)`. Every exit lane of both interaction gates is routed to an active output or
intermediate track with zero waste and zero sensors/syringes. -/
@[ext]
structure DirectFredkinTrace where
  /-- Post-scalpel six-lane output of the first (leftmost) interaction gate on `(u, x₁)`. -/
  g1 : InteractionOutput
  /-- Control marble routed from Gate 1 to Gate 2 (`g1.collLeft || g1.outerRight`). -/
  uMid : Bool
  /-- Post-scalpel six-lane output of the second (rightmost) interaction gate on `(uMid, x₂)`. -/
  g2 : InteractionOutput
  /-- Control output `v` (`g2.collLeft || g2.outerRight`). -/
  outV : Bool
  /-- First data output `y₁` (`g1.collRight || g2.outerLeft`). -/
  outY1 : Bool
  /-- Second data output `y₂` (`g1.outerLeft || g2.collRight`). -/
  outY2 : Bool
  /-- Whether a liquid-marble collision occurred in Gate 1. -/
  collisionG1 : Bool
  /-- Whether a liquid-marble collision occurred in Gate 2. -/
  collisionG2 : Bool
  deriving DecidableEq

/-- Execute the direct two-interaction-gate Fredkin circuit under independent collision modes
`m₁, m₂` on input `x = ![u, x₁, x₂]` (`main.tex:350-370`). -/
def directFredkinTrace (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) : DirectFredkinTrace :=
  let g1 := interactionGate m₁ (x 0) (x 1)
  let uMid := g1.collLeft || g1.outerRight
  let g2 := interactionGate m₂ uMid (x 2)
  { g1 := g1
    uMid := uMid
    g2 := g2
    outV := g2.collLeft || g2.outerRight
    outY1 := g1.collRight || g2.outerLeft
    outY2 := g1.outerLeft || g2.collRight
    collisionG1 := g1.collLeft
    collisionG2 := g2.collLeft }

/-- Output bitstring `![v, y₁, y₂]` of the direct two-interaction-gate Fredkin gate. -/
def directFredkinGate (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) : Cslib.BitString 3 :=
  let t := directFredkinTrace m₁ m₂ x
  ![t.outV, t.outY1, t.outY2]

/-- Evaluation of the intermediate control wire `uMid` in `directFredkinTrace`: it faithfully
transmits `u = x 0` regardless of `m₁` and `x 1`. -/
@[simp] theorem directFredkinTrace_uMid (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    (directFredkinTrace m₁ m₂ x).uMid = x 0 := by
  simp only [directFredkinTrace, interactionGate_collLeft, interactionGate_outerRight]
  cases x 0 <;> cases x 1 <;> rfl

/-- Collision indicator in Gate 1 of `directFredkinTrace`: collision occurs iff `u ∧ x₁`. -/
@[simp] theorem directFredkinTrace_collisionG1 (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    (directFredkinTrace m₁ m₂ x).collisionG1 = (x 0 && x 1) := by
  simp only [directFredkinTrace, interactionGate_collLeft]

/-- Collision indicator in Gate 2 of `directFredkinTrace`: collision occurs iff `u ∧ x₂`. -/
@[simp] theorem directFredkinTrace_collisionG2 (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    (directFredkinTrace m₁ m₂ x).collisionG2 = (x 0 && x 2) := by
  have hu : ((interactionGate m₁ (x 0) (x 1)).collLeft ||
      (interactionGate m₁ (x 0) (x 1)).outerRight) = x 0 :=
    directFredkinTrace_uMid m₁ m₂ x
  dsimp only [directFredkinTrace]
  rw [hu]
  exact interactionGate_collLeft m₂ (x 0) (x 2)

/-- **Correctness of the direct two-interaction-gate Fredkin gate (`main.tex:350-370`)**: for
every assignment of collision modes `m₁, m₂` (elastic rebound or coalescence + scalpel) and every
3-bit input `x`, `directFredkinGate m₁ m₂ x = fredkinGate x`. -/
@[simp] theorem directFredkinGate_eq (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    directFredkinGate m₁ m₂ x = fredkinGate x := by
  have hu : ((interactionGate m₁ (x 0) (x 1)).collLeft ||
      (interactionGate m₁ (x 0) (x 1)).outerRight) = x 0 :=
    directFredkinTrace_uMid m₁ m₂ x
  refine bitString3_ext ?_ ?_ ?_
  · change ((interactionGate m₂ _ (x 2)).collLeft ||
        (interactionGate m₂ _ (x 2)).outerRight) = x 0
    rw [hu]
    simp only [interactionGate_collLeft, interactionGate_outerRight]
    cases x 0 <;> cases x 2 <;> rfl
  · change ((interactionGate m₁ (x 0) (x 1)).collRight ||
        (interactionGate m₂ _ (x 2)).outerLeft) = if x 0 then x 1 else x 2
    rw [hu]
    simp only [interactionGate_collRight, interactionGate_outerLeft]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  · change ((interactionGate m₁ (x 0) (x 1)).outerLeft ||
        (interactionGate m₂ _ (x 2)).collRight) = if x 0 then x 2 else x 1
    rw [hu]
    simp only [interactionGate_outerLeft, interactionGate_collRight]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- The direct two-interaction-gate Fredkin gate is reversible for all collision modes. -/
theorem directFredkinGate_isReversible (m₁ m₂ : CollisionMode) :
    IsReversible (directFredkinGate m₁ m₂) := by
  have heq : directFredkinGate m₁ m₂ = fredkinGate := funext (directFredkinGate_eq m₁ m₂)
  rw [heq]
  exact fredkinGate_isReversible

/-- The direct two-interaction-gate Fredkin gate is conservative for all collision modes. -/
theorem directFredkinGate_isConservative (m₁ m₂ : CollisionMode) :
    IsConservative (directFredkinGate m₁ m₂) := by
  have heq : directFredkinGate m₁ m₂ = fredkinGate := funext (directFredkinGate_eq m₁ m₂)
  rw [heq]
  exact fredkinGate_isConservative

/-- **Clash-free channel joins in the direct Fredkin gate**: every merged track (`uMid`, `outV`,
`outY1`, `outY2`) combines strictly mutually exclusive exit lanes, so at most one marble ever
arrives at any join (exact unit-marble sum equals the single output bit's `.toNat`). -/
theorem directFredkinTrace_clashFree (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    let t := directFredkinTrace m₁ m₂ x
    (t.g1.innerLeft.toNat + t.g1.centerLeft.toNat + t.g1.outerRight.toNat = t.uMid.toNat) ∧
    (t.g2.innerLeft.toNat + t.g2.centerLeft.toNat + t.g2.outerRight.toNat = t.outV.toNat) ∧
    (t.g1.innerRight.toNat + t.g1.centerRight.toNat + t.g2.outerLeft.toNat = t.outY1.toNat) ∧
    (t.g1.outerLeft.toNat + t.g2.innerRight.toNat + t.g2.centerRight.toNat = t.outY2.toNat) := by
  have hu : ((interactionGate m₁ (x 0) (x 1)).collLeft ||
      (interactionGate m₁ (x 0) (x 1)).outerRight) = x 0 :=
    directFredkinTrace_uMid m₁ m₂ x
  dsimp only [directFredkinTrace]
  rw [hu]
  simp only [interactionGate_outerLeft, interactionGate_innerLeft, interactionGate_centerLeft,
    interactionGate_centerRight, interactionGate_innerRight, interactionGate_outerRight,
    interactionGate_collLeft, interactionGate_collRight]
  cases m₁ <;> cases m₂ <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- **Zero internal waste in the direct Fredkin gate (`main.tex:350`)**: all twelve post-scalpel
exit lanes of Gate 1 and Gate 2 are partitioned into the four active joins (`uMid`, `outV`,
`outY1`, `outY2`) with zero marbles discarded to waste. -/
theorem directFredkinTrace_zero_waste (m₁ m₂ : CollisionMode) (x : Cslib.BitString 3) :
    let t := directFredkinTrace m₁ m₂ x
    t.g1.marbleCount + t.g2.marbleCount =
      t.uMid.toNat + t.outV.toNat + t.outY1.toNat + t.outY2.toNat := by
  dsimp only
  have h1 := (directFredkinTrace m₁ m₂ x).g1.marbleCount_eq_sum
  have h2 := (directFredkinTrace m₁ m₂ x).g2.marbleCount_eq_sum
  have hcf := directFredkinTrace_clashFree m₁ m₂ x
  dsimp only at hcf
  omega

/-- Worked simulation example (a) from `main.tex:359` (Fig. `fig:FredkinUniti2`(a)): for input
`(u = 0, x₁ = 1, x₂ = 0)`, no collision occurs in either gate, the marble from `x₁` exits Gate 1
on `outerLeft` to `y₂`, and the output is `(v = 0, y₁ = 0, y₂ = 1)`. -/
theorem directFredkinTrace_example_010 (m₁ m₂ : CollisionMode) :
    let t := directFredkinTrace m₁ m₂ ![false, true, false]
    t.collisionG1 = false ∧
    t.collisionG2 = false ∧
    t.g1.outerLeft = true ∧
    directFredkinGate m₁ m₂ ![false, true, false] = ![false, false, true] := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [directFredkinTrace]
  · rw [directFredkinGate_eq]
    exact fredkinGate_truthTable.2.2.1

/-- Worked simulation example (b) from `main.tex:368` (Fig. `fig:FredkinUniti2`(b)): for input
`(u = 1, x₁ = 0, x₂ = 1)`, no collision occurs in Gate 1, the control marble passes into Gate 2
and collides with `x₂` in the rightmost gate, producing `(v = 1, y₁ = 0, y₂ = 1)`. -/
theorem directFredkinTrace_example_101 (m₁ m₂ : CollisionMode) :
    let t := directFredkinTrace m₁ m₂ ![true, false, true]
    t.collisionG1 = false ∧
    t.uMid = true ∧
    t.collisionG2 = true ∧
    directFredkinGate m₁ m₂ ![true, false, true] = ![true, false, true] := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  rw [directFredkinGate_eq]
  exact fredkinGate_truthTable.2.2.2.2.2.1

end Papers.arxiv_2405_17180
