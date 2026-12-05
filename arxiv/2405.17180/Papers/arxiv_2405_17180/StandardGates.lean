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
public import Papers.arxiv_2405_17180.InteractionGate

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Standard Liquid-Marble Boolean Logic Gates

This module formalizes Section 3 of Luca Cavenaghi, Sandro Erba, and Claudio Zandron,
*"Boolean Gates Based on Liquid Marbles"* (`arXiv:2405.17180`, `main.tex:126-238`), implementing
the standard Boolean gates `AND`, `XOR`, `OR`, `NOT` (both the motion-sensor/syringe realization
and the interaction-gate realization), `NAND`, and `NOR` (both the chained `OR+NOT` realization
and the alternative two-concatenated-`NOT` realization sharing a single control marble).

## Main definitions

- `andGate`, `andWasteCount`: single interaction-gate `AND` (`main.tex:140-155`).
- `xorGate`, `xorWasteCount`: single interaction-gate `XOR` (`main.tex:157-167`).
- `orGate`, `orWasteCount`: single interaction-gate `OR` (`main.tex:169-176`).
- `SensorNotOutput`, `notSensorGate`: motion-sensor and syringe `NOT` gate (`main.tex:178-188`).
- `notInteractionGate`, `notInteractionWasteCount`: interaction-gate `NOT` with a constant
  control marble (`main.tex:190-205`).
- `nandGate`, `nandWasteCount`: chained `AND` + interaction `NOT` gate (`main.tex:207,219-226`).
- `norChainedGate`, `norAltGate`: the two interaction-gate `NOR` implementations
  (`main.tex:209-210,228-236`).
- `LMStandardOp`, `lmStandardSignature`, `lmStandardInterpretation`: the `Cslib.Circuits` circuit
  basis formed by the liquid-marble standard gates.

## Main results

- Correctness, collision-mode independence, clash-free channel joining, and exact marble-balance
  identities for `AND`, `XOR`, `OR`, `NOT` (both variants), `NAND`, and `NOR` (both variants).
- `notInteraction_outerRight_false`: the rightmost exit path of the interaction `NOT` gate never
  receives a liquid marble (`main.tex:192`).
- `single_interactionGate_routing_false_false`: no lane routing of a single unassisted 2-input
  interaction gate can output `true` on `(false, false)` (`main.tex:207`).
- Irreversibility of the binary gates (`andGate_not_injective`, etc.) and non-conservativity of
  all standard gates (`main.tex:64-65,101`).
- `lmStandardInterpretation_simulates_boolean` and `lmStandardInterpretation_isComplete`: circuit
  universality of the Section 3 liquid-marble gate basis in `Cslib.Circuits`.
-/

public section

namespace Papers.arxiv_2405_17180

/-! ### AND gate (`main.tex:140-155`) -/

/-- Output of the liquid-marble `AND` gate (`main.tex:140-155`), joining the right scalpel half of
the central path (`centerRight`) and the fourth path (`innerRight`). -/
def andGate (mode : CollisionMode) (a b : Bool) : Bool :=
  (interactionGate mode a b).collRight

/-- Number of unit liquid marbles routed to the waste channel of the `AND` gate (`outerLeft`,
`innerLeft`, `centerLeft`, and `outerRight`; `main.tex:143-146`). -/
def andWasteCount (mode : CollisionMode) (a b : Bool) : ℕ :=
  let o := interactionGate mode a b
  o.outerLeft.toNat + o.innerLeft.toNat + o.centerLeft.toNat + o.outerRight.toNat

/-- The liquid-marble `AND` gate computes `a && b` independently of the collision mode. -/
@[simp] theorem andGate_eq (mode : CollisionMode) (a b : Bool) :
    andGate mode a b = (a && b) := by
  exact interactionGate_collRight mode a b

/-- The two joined output channels of the `AND` gate carry at most one marble, matching
`(a && b).toNat`. -/
theorem andGate_output_count (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).centerRight.toNat + (interactionGate mode a b).innerRight.toNat =
      (a && b).toNat := by
  have h := interactionGate_collRight_count mode a b
  omega

/-- Exact marble conservation for the `AND` gate (output + waste = inputs). -/
theorem andGate_marble_balance (mode : CollisionMode) (a b : Bool) :
    (andGate mode a b).toNat + andWasteCount mode a b = a.toNat + b.toNat := by
  simp only [andGate_eq, andWasteCount, interactionGate_outerLeft, interactionGate_innerLeft,
    interactionGate_centerLeft, interactionGate_outerRight]
  cases mode <;> cases a <;> cases b <;> rfl

/-- Case-by-case verification of the `AND` gate output and waste channels (`main.tex:146`). -/
theorem andGate_cases (mode : CollisionMode) :
    (andGate mode false false = false ∧ andWasteCount mode false false = 0) ∧
    (andGate mode false true = false ∧ andWasteCount mode false true = 1) ∧
    (andGate mode true false = false ∧ andWasteCount mode true false = 1) ∧
    (andGate mode true true = true ∧ andWasteCount mode true true = 1) := by
  simp only [andGate_eq, andWasteCount, interactionGate_outerLeft, interactionGate_innerLeft,
    interactionGate_centerLeft, interactionGate_outerRight]
  cases mode <;> decide

/-! ### XOR gate (`main.tex:157-167`) -/

/-- Output of the liquid-marble `XOR` gate (`main.tex:157-167`), joining the two outer exit paths
(`outerLeft` and `outerRight`). -/
def xorGate (mode : CollisionMode) (a b : Bool) : Bool :=
  let o := interactionGate mode a b
  o.outerLeft || o.outerRight

/-- Number of unit liquid marbles routed to the waste channel of the `XOR` gate (all four inner
collision lanes). -/
def xorWasteCount (mode : CollisionMode) (a b : Bool) : ℕ :=
  let o := interactionGate mode a b
  o.innerLeft.toNat + o.centerLeft.toNat + o.centerRight.toNat + o.innerRight.toNat

/-- The liquid-marble `XOR` gate computes `xor a b` independently of the collision mode. -/
@[simp] theorem xorGate_eq (mode : CollisionMode) (a b : Bool) :
    xorGate mode a b = xor a b := by
  simp only [xorGate, interactionGate_outerLeft, interactionGate_outerRight]
  cases a <;> cases b <;> rfl

/-- The two outer paths joined in the `XOR` gate are strictly mutually exclusive. -/
theorem xorGate_output_disjoint (mode : CollisionMode) (a b : Bool) :
    ¬ ((interactionGate mode a b).outerLeft = true ∧
      (interactionGate mode a b).outerRight = true) := by
  simp only [interactionGate_outerLeft, interactionGate_outerRight]
  cases a <;> cases b <;> decide

/-- Exact single-marble output count on the joined `XOR` channels. -/
theorem xorGate_output_count (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).outerLeft.toNat + (interactionGate mode a b).outerRight.toNat =
      (xor a b).toNat := by
  simp only [interactionGate_outerLeft, interactionGate_outerRight]
  cases a <;> cases b <;> rfl

/-- Exact marble conservation for the `XOR` gate (output + waste = inputs). -/
theorem xorGate_marble_balance (mode : CollisionMode) (a b : Bool) :
    (xorGate mode a b).toNat + xorWasteCount mode a b = a.toNat + b.toNat := by
  simp only [xorGate_eq, xorWasteCount, interactionGate_innerLeft, interactionGate_centerLeft,
    interactionGate_centerRight, interactionGate_innerRight]
  cases mode <;> cases a <;> cases b <;> rfl

/-! ### OR gate (`main.tex:169-176`) -/

/-- Output of the liquid-marble `OR` gate (`main.tex:169-176`), joining both outer paths
(`outerLeft`, `outerRight`) with one representative collision exit (`collRight`). -/
def orGate (mode : CollisionMode) (a b : Bool) : Bool :=
  let o := interactionGate mode a b
  o.outerLeft || o.collRight || o.outerRight

/-- Number of unit liquid marbles routed to waste in the `OR` gate (`innerLeft` and `centerLeft`,
i.e. one marble discarded when a collision occurs). -/
def orWasteCount (mode : CollisionMode) (a b : Bool) : ℕ :=
  let o := interactionGate mode a b
  o.innerLeft.toNat + o.centerLeft.toNat

/-- The liquid-marble `OR` gate computes `a || b` independently of the collision mode. -/
@[simp] theorem orGate_eq (mode : CollisionMode) (a b : Bool) :
    orGate mode a b = (a || b) := by
  simp only [orGate, interactionGate_outerLeft, interactionGate_collRight,
    interactionGate_outerRight]
  cases a <;> cases b <;> rfl

/-- Joining `outerLeft`, `centerRight`, `innerRight`, and `outerRight` in the `OR` gate is
clash-free: at most one marble exits the joined output channel, with exact count `(a || b).toNat`.
-/
theorem orGate_output_count (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).outerLeft.toNat +
      (interactionGate mode a b).centerRight.toNat +
      (interactionGate mode a b).innerRight.toNat +
      (interactionGate mode a b).outerRight.toNat = (a || b).toNat := by
  simp only [interactionGate_outerLeft, interactionGate_centerRight, interactionGate_innerRight,
    interactionGate_outerRight]
  cases mode <;> cases a <;> cases b <;> rfl

/-- Exact marble conservation for the `OR` gate (output + waste = inputs). -/
theorem orGate_marble_balance (mode : CollisionMode) (a b : Bool) :
    (orGate mode a b).toNat + orWasteCount mode a b = a.toNat + b.toNat := by
  simp only [orGate_eq, orWasteCount, interactionGate_innerLeft, interactionGate_centerLeft]
  cases mode <;> cases a <;> cases b <;> rfl

/-! ### NOT gate: motion-sensor/syringe and interaction-gate variants (`main.tex:178-205`) -/

/-- Outcome of the motion-sensor and syringe `NOT` gate (`main.tex:178-188`). -/
@[ext]
structure SensorNotOutput where
  /-- Whether the motion sensor detected an incoming liquid marble. -/
  sensorTriggered : Bool
  /-- Whether the synchronized syringe injected a fresh liquid marble. -/
  syringeFired : Bool
  /-- Output liquid marble signal. -/
  output : Bool
  /-- Whether an input liquid marble was routed to the waste channel. -/
  wasted : Bool
  deriving DecidableEq

/-- Motion-sensor and syringe implementation of the `NOT` gate (`main.tex:178-188`). -/
def notSensorGate (a : Bool) : SensorNotOutput where
  sensorTriggered := a
  syringeFired := !a
  output := !a
  wasted := a

/-- The sensor-and-syringe `NOT` gate computes `!a`. -/
@[simp] theorem notSensorGate_output (a : Bool) :
    (notSensorGate a).output = !a := by
  rfl

/-- Exact marble balance of the sensor-and-syringe `NOT` gate (input + injected = output + waste).
-/
theorem notSensorGate_marble_balance (a : Bool) :
    a.toNat + (notSensorGate a).syringeFired.toNat =
      (notSensorGate a).output.toNat + (notSensorGate a).wasted.toNat := by
  cases a <;> rfl

/-- Interaction-gate implementation of the `NOT` gate (`main.tex:190-205`): input `a` enters path
A, a synchronized syringe supplies a constant control marble `true` on path B, and the leftmost
exit (`outerLeft`) is the output. -/
def notInteractionGate (mode : CollisionMode) (a : Bool) : Bool :=
  (interactionGate mode a true).outerLeft

/-- Number of unit liquid marbles sent to waste in the interaction-gate `NOT` gate. -/
def notInteractionWasteCount (mode : CollisionMode) (a : Bool) : ℕ :=
  let o := interactionGate mode a true
  o.innerLeft.toNat + o.centerLeft.toNat + o.centerRight.toNat +
    o.innerRight.toNat + o.outerRight.toNat

/-- As noted in `main.tex:192`, because path B always carries a control marble, the rightmost exit
path (`outerRight`) of the interaction `NOT` gate can never receive a marble. -/
theorem notInteraction_outerRight_false (mode : CollisionMode) (a : Bool) :
    (interactionGate mode a true).outerRight = false := by
  simp only [interactionGate_outerRight]
  cases a <;> rfl

/-- The interaction-gate `NOT` gate computes `!a` independently of the collision mode. -/
@[simp] theorem notInteractionGate_eq (mode : CollisionMode) (a : Bool) :
    notInteractionGate mode a = !a := by
  simp only [notInteractionGate, interactionGate_outerLeft, Bool.and_true]

/-- Exact marble balance of the interaction-gate `NOT` gate (input + 1 control marble = output +
waste). -/
theorem notInteractionGate_marble_balance (mode : CollisionMode) (a : Bool) :
    (notInteractionGate mode a).toNat + notInteractionWasteCount mode a = a.toNat + 1 := by
  simp only [notInteractionGate_eq, notInteractionWasteCount, interactionGate_innerLeft,
    interactionGate_centerLeft, interactionGate_centerRight, interactionGate_innerRight,
    interactionGate_outerRight]
  cases mode <;> cases a <;> rfl

/-! ### NAND and NOR gates (`main.tex:207-236`) -/

/-- Chained liquid-marble `NAND` gate (`main.tex:207,219-226`), feeding the output of an
interaction `AND` gate (mode `m₁`) into an interaction `NOT` gate (mode `m₂`, control bit `C = 1`).
-/
def nandGate (m₁ m₂ : CollisionMode) (a b : Bool) : Bool :=
  notInteractionGate m₂ (andGate m₁ a b)

/-- Total waste marble count of the chained `NAND` gate across both interaction gates. -/
def nandWasteCount (m₁ m₂ : CollisionMode) (a b : Bool) : ℕ :=
  andWasteCount m₁ a b + notInteractionWasteCount m₂ (andGate m₁ a b)

/-- The chained liquid-marble `NAND` gate computes `!(a && b)` for all collision modes `m₁, m₂`.
-/
@[simp] theorem nandGate_eq (m₁ m₂ : CollisionMode) (a b : Bool) :
    nandGate m₁ m₂ a b = !(a && b) := by
  simp only [nandGate, andGate_eq, notInteractionGate_eq]

/-- Exact marble balance of the chained `NAND` gate (two inputs + 1 control marble = output +
waste). -/
theorem nandGate_marble_balance (m₁ m₂ : CollisionMode) (a b : Bool) :
    (nandGate m₁ m₂ a b).toNat + nandWasteCount m₁ m₂ a b = a.toNat + b.toNat + 1 := by
  have h1 := andGate_marble_balance m₁ a b
  have h2 := notInteractionGate_marble_balance m₂ (andGate m₁ a b)
  unfold nandGate nandWasteCount
  omega

/-- First liquid-marble `NOR` gate (`main.tex:209`), obtained by chaining the interaction `OR`
gate (mode `m₁`) with the interaction `NOT` gate (mode `m₂`). -/
def norChainedGate (m₁ m₂ : CollisionMode) (a b : Bool) : Bool :=
  notInteractionGate m₂ (orGate m₁ a b)

/-- Total waste marble count of the chained `OR + NOT` `NOR` gate. -/
def norChainedWasteCount (m₁ m₂ : CollisionMode) (a b : Bool) : ℕ :=
  orWasteCount m₁ a b + notInteractionWasteCount m₂ (orGate m₁ a b)

/-- The chained `NOR` gate computes `!(a || b)` for all collision modes `m₁, m₂`. -/
@[simp] theorem norChainedGate_eq (m₁ m₂ : CollisionMode) (a b : Bool) :
    norChainedGate m₁ m₂ a b = !(a || b) := by
  simp only [norChainedGate, orGate_eq, notInteractionGate_eq]

/-- Exact marble balance of the chained `NOR` gate (two inputs + 1 control marble = output +
waste). -/
theorem norChainedGate_marble_balance (m₁ m₂ : CollisionMode) (a b : Bool) :
    (norChainedGate m₁ m₂ a b).toNat + norChainedWasteCount m₁ m₂ a b = a.toNat + b.toNat + 1 := by
  have h1 := orGate_marble_balance m₁ a b
  have h2 := notInteractionGate_marble_balance m₂ (orGate m₁ a b)
  unfold norChainedGate norChainedWasteCount
  omega

/-- Alternative liquid-marble `NOR` gate (`main.tex:209-210,228-236`), built from two
concatenated interaction `NOT` gates sharing a single control marble `C = true`: gate 1 interacts
input `a` with `C`, passing the surviving control marble (`outerLeft`) into gate 2 to interact
with input `b`. -/
def norAltGate (m₁ m₂ : CollisionMode) (a b : Bool) : Bool :=
  let cMid := (interactionGate m₁ a true).outerLeft
  (interactionGate m₂ b cMid).outerLeft

/-- Total waste marble count of the alternative two-concatenated-`NOT` `NOR` gate. -/
def norAltWasteCount (m₁ m₂ : CollisionMode) (a b : Bool) : ℕ :=
  let g₁ := interactionGate m₁ a true
  let g₂ := interactionGate m₂ b g₁.outerLeft
  (g₁.innerLeft.toNat + g₁.centerLeft.toNat + g₁.centerRight.toNat +
      g₁.innerRight.toNat + g₁.outerRight.toNat) +
    (g₂.innerLeft.toNat + g₂.centerLeft.toNat + g₂.centerRight.toNat +
      g₂.innerRight.toNat + g₂.outerRight.toNat)

/-- The alternative concatenated-`NOT` `NOR` gate computes `!(a || b)` for all collision modes
`m₁, m₂`. -/
@[simp] theorem norAltGate_eq (m₁ m₂ : CollisionMode) (a b : Bool) :
    norAltGate m₁ m₂ a b = !(a || b) := by
  simp only [norAltGate, interactionGate_outerLeft]
  cases a <;> cases b <;> rfl

/-- Exact marble balance of the alternative `NOR` gate: only a single control marble `C` is
needed in total (`a + b + 1 = output + waste`). -/
theorem norAltGate_marble_balance (m₁ m₂ : CollisionMode) (a b : Bool) :
    (norAltGate m₁ m₂ a b).toNat + norAltWasteCount m₁ m₂ a b = a.toNat + b.toNat + 1 := by
  simp only [norAltGate_eq, norAltWasteCount, interactionGate_outerLeft, interactionGate_innerLeft,
    interactionGate_centerLeft, interactionGate_centerRight, interactionGate_innerRight,
    interactionGate_outerRight]
  cases m₁ <;> cases m₂ <;> cases a <;> cases b <;> rfl

/-- Both `NOR` implementations compute the exact same Boolean function. -/
theorem norAltGate_eq_norChainedGate (m₁ m₂ : CollisionMode) (a b : Bool) :
    norAltGate m₁ m₂ a b = norChainedGate m₁ m₂ a b := by
  simp only [norAltGate_eq, norChainedGate_eq]

/-- Any Boolean channel-selection mask on the six exit lanes of a single 2-input interaction gate
without an auxiliary control marble outputs `false` on input `(false, false)`. In particular,
neither `NAND` nor `NOR` can be realized by routing a single unassisted 2-input interaction gate
(`main.tex:207`). -/
theorem single_interactionGate_routing_false_false
    (mode : CollisionMode) (mask : Fin 6 → Bool) :
    (∃ i : Fin 6, mask i = true ∧ (interactionGate mode false false).toBitString i = true) ↔
      False := by
  constructor
  · rintro ⟨i, _, hi⟩
    rw [interactionGate_false_false_toBitString] at hi
    cases hi
  · exact False.elim

/-! ### Irreversibility and non-conservativity of standard gates (`main.tex:64-65,101`) -/

/-- The binary `AND` gate is not injective (hence irreversible). -/
theorem andGate_not_injective (mode : CollisionMode) :
    ¬ Function.Injective (fun p : Bool × Bool ↦ andGate mode p.1 p.2) := by
  intro hinj
  have h := @hinj (false, false) (false, true) (by simp)
  cases h

/-- The binary `XOR` gate is not injective (hence irreversible). -/
theorem xorGate_not_injective (mode : CollisionMode) :
    ¬ Function.Injective (fun p : Bool × Bool ↦ xorGate mode p.1 p.2) := by
  intro hinj
  have h := @hinj (false, false) (true, true) (by simp)
  cases h

/-- The binary `OR` gate is not injective (hence irreversible). -/
theorem orGate_not_injective (mode : CollisionMode) :
    ¬ Function.Injective (fun p : Bool × Bool ↦ orGate mode p.1 p.2) := by
  intro hinj
  have h := @hinj (false, true) (true, true) (by simp)
  cases h

/-- The binary `NAND` gate is not injective (hence irreversible). -/
theorem nandGate_not_injective (m₁ m₂ : CollisionMode) :
    ¬ Function.Injective (fun p : Bool × Bool ↦ nandGate m₁ m₂ p.1 p.2) := by
  intro hinj
  have h := @hinj (false, false) (false, true) (by simp)
  cases h

/-- The binary `NOR` gate (both implementations) is not injective (hence irreversible). -/
theorem norAltGate_not_injective (m₁ m₂ : CollisionMode) :
    ¬ Function.Injective (fun p : Bool × Bool ↦ norAltGate m₁ m₂ p.1 p.2) := by
  intro hinj
  have h := @hinj (false, true) (true, true) (by simp)
  cases h

/-- The unary `NOT` gate is bijective (reversible), in contrast to the 2-to-1 binary gates. -/
theorem notInteractionGate_bijective (mode : CollisionMode) :
    Function.Bijective (notInteractionGate mode) := by
  have hinv : Function.Involutive (notInteractionGate mode) := by
    intro a
    simp only [notInteractionGate_eq, Bool.not_not]
  exact hinv.bijective

/-- None of the six standard gates preserves the number of `1`-bits (liquid marbles) between
input and logical output (`main.tex:64-65,101`). -/
theorem standard_gates_not_conservative (m₁ m₂ : CollisionMode) :
    (∃ a b, (andGate m₁ a b).toNat ≠ a.toNat + b.toNat) ∧
    (∃ a b, (xorGate m₁ a b).toNat ≠ a.toNat + b.toNat) ∧
    (∃ a b, (orGate m₁ a b).toNat ≠ a.toNat + b.toNat) ∧
    (∃ a, (notInteractionGate m₁ a).toNat ≠ a.toNat) ∧
    (∃ a b, (nandGate m₁ m₂ a b).toNat ≠ a.toNat + b.toNat) ∧
    (∃ a b, (norAltGate m₁ m₂ a b).toNat ≠ a.toNat + b.toNat) := by
  refine ⟨⟨true, true, ?_⟩, ⟨true, true, ?_⟩, ⟨true, true, ?_⟩,
    ⟨false, ?_⟩, ⟨false, false, ?_⟩, ⟨false, false, ?_⟩⟩ <;> simp

/-! ### Circuit universality of the standard LM gates (`Cslib.Circuits`) -/

/-- Operation symbols of the Section 3 liquid-marble standard logic gate basis (together with
Boolean constants `0`/`1`, corresponding to absent/present initial marbles). -/
inductive LMStandardOp where
  /-- Constant Boolean marble source (`false` = no marble, `true` = injected marble). -/
  | const (value : Bool)
  /-- Interaction-gate `NOT`. -/
  | not
  /-- Interaction-gate `AND`. -/
  | and
  /-- Interaction-gate `OR`. -/
  | or
  /-- Interaction-gate `XOR`. -/
  | xor
  /-- Chained interaction-gate `NAND`. -/
  | nand
  /-- Chained interaction-gate `NOR`. -/
  | norChained
  /-- Concatenated-`NOT` interaction-gate `NOR`. -/
  | norAlt
  deriving DecidableEq

/-- `Cslib.Circuits.Signature` for the Section 3 liquid-marble gate basis. -/
abbrev lmStandardSignature : Cslib.Circuits.Signature where
  Op := LMStandardOp
  Arity
    | .const _ => 0
    | .not => 1
    | .and | .or | .xor | .nand | .norChained | .norAlt => 2

/-- Interpretation of `lmStandardSignature` via the Section 3 liquid-marble gates under collision
modes `m₁, m₂`. -/
def lmStandardInterpretation (m₁ m₂ : CollisionMode) :
    Cslib.Circuits.Interpretation lmStandardSignature Bool
  | .const b, _ => b
  | .not, x => notInteractionGate m₁ (x 0)
  | .and, x => andGate m₁ (x 0) (x 1)
  | .or, x => orGate m₁ (x 0) (x 1)
  | .xor, x => xorGate m₁ (x 0) (x 1)
  | .nand, x => nandGate m₁ m₂ (x 0) (x 1)
  | .norChained, x => norChainedGate m₁ m₂ (x 0) (x 1)
  | .norAlt, x => norAltGate m₁ m₂ (x 0) (x 1)

/-- The Section 3 liquid-marble gate basis simulates the canonical `Cslib.Circuits.Boolean` De
Morgan basis with cost `1` per gate, independently of the collision modes `m₁, m₂`. -/
theorem lmStandardInterpretation_simulates_boolean (m₁ m₂ : CollisionMode) :
    (lmStandardInterpretation m₁ m₂).SimulatesWithCost
      Cslib.Circuits.Boolean.interpretation (fun _ ↦ 1) := by
  intro op
  cases op with
  | const b =>
    refine ⟨⟨.gate .empty ⟨.const b, fun i ↦ Fin.elim0 i⟩, fun _ ↦ .gate 0⟩, ?_, le_rfl⟩
    intro x
    funext i
    fin_cases i
    rfl
  | not =>
    refine ⟨⟨.gate .empty ⟨.not, fun _ ↦ .input 0⟩, fun _ ↦ .gate 0⟩, ?_, le_rfl⟩
    intro x
    funext i
    fin_cases i
    change notInteractionGate m₁ (x 0) = !(x 0)
    exact notInteractionGate_eq m₁ (x 0)
  | and =>
    refine ⟨⟨.gate .empty ⟨.and, fun j ↦ .input j⟩, fun _ ↦ .gate 0⟩, ?_, le_rfl⟩
    intro x
    funext i
    fin_cases i
    change andGate m₁ (x 0) (x 1) = (x 0 && x 1)
    exact andGate_eq m₁ (x 0) (x 1)
  | or =>
    refine ⟨⟨.gate .empty ⟨.or, fun j ↦ .input j⟩, fun _ ↦ .gate 0⟩, ?_, le_rfl⟩
    intro x
    funext i
    fin_cases i
    change orGate m₁ (x 0) (x 1) = (x 0 || x 1)
    exact orGate_eq m₁ (x 0) (x 1)

/-- The Section 3 liquid-marble standard gate basis is functionally complete (`IsComplete`) for
all Boolean circuits (`main.tex:100,129`). -/
theorem lmStandardInterpretation_isComplete (m₁ m₂ : CollisionMode) :
    (lmStandardInterpretation m₁ m₂).IsComplete :=
  (lmStandardInterpretation_simulates_boolean m₁ m₂).simulates.isComplete

end Papers.arxiv_2405_17180
