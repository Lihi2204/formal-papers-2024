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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Liquid Marble Physics and the Interaction Gate

This module formalizes the physical collision regime and the five-channel Liquid Marble (LM)
interaction gate recalled in Sections 1 and 2 of Luca Cavenaghi, Sandro Erba, and Claudio Zandron,
*"Boolean Gates Based on Liquid Marbles"* (`arXiv:2405.17180`, `main.tex:75-125`).

## Main definitions

- `weberNumber`: the Weber number `We = r * D * v ^ 2 / s` governing LM collisions
  (`main.tex:87-89`).
- `coalescenceCondition`, `CollisionMode`, `collisionModeOfEnergy`: the 60% surface-energy
  threshold distinguishing elastic rebound from coalescence (`main.tex:91-96`).
- `RawChannel`, `rawInteractionMass`: the five physical exit channels of the interaction gate
  before hydrophobic-scalpel splitting, where coalescence produces a double-mass LM in the
  central channel (`main.tex:96,142-146`).
- `InteractionOutput`, `interactionGate`: the six unit-mass exit lanes obtained after splitting
  the central merged LM with a hydrophobic scalpel (`main.tex:96,143-148`), together with the
  mode-independent collision ports `collLeft` and `collRight`.
- `halfAdderSum`, `halfAdderCarry`, `fullAdderSum`, `fullAdderCarry`: the single-gate half-adder
  and two-gate cascaded 1-bit full-adder recalled in `main.tex:98`.

## Main results

- `weberNumber_strictMono_vel` and `weberNumber_experimental_velocities_lt`: strict monotonicity
  of the Weber number in nonnegative velocity, including the `0.21 m/s` vs `0.29 m/s` experimental
  velocities (`main.tex:96`).
- `sum_rawInteractionMass` and `interactionGate_weight_eq_input`: exact mass and unit-marble
  conservation of the interaction gate across both collision regimes.
- `interactionGate_collLeft`, `interactionGate_collRight`, `interactionGate_collLeft_disjoint`,
  `interactionGate_collRight_disjoint`: collision-mode independence and clash-freeness of joining
  rebound and post-scalpel merge channels.
- `halfAdder_spec`, `fullAdder_carries_disjoint`, `fullAdder_spec`: arithmetic correctness and
  clash-free carry merging for the interaction-gate half-adder and cascaded full-adder.
-/

public section

namespace Papers.arxiv_2405_17180

/-! ### Weber number and collision regimes (`main.tex:83-96`) -/

/-- The dimensionless Weber number `We = r D v² / s` of a colliding liquid marble, where `r`, `D`,
`v`, and `s` denote density, diameter, instantaneous velocity, and surface tension (`main.tex:87`).
-/
noncomputable def weberNumber (r D v s : ℝ) : ℝ :=
  r * D * v ^ 2 / s

/-- Nonnegativity of the Weber number for nonnegative density and diameter and positive surface
tension. -/
theorem weberNumber_nonneg {r D v s : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hs : 0 < s) :
    0 ≤ weberNumber r D v s := by
  unfold weberNumber
  positivity

/-- Positivity of the Weber number for positive density, diameter, surface tension, and nonzero
velocity. -/
theorem weberNumber_pos {r D v s : ℝ} (hr : 0 < r) (hD : 0 < D) (hv : v ≠ 0) (hs : 0 < s) :
    0 < weberNumber r D v s := by
  unfold weberNumber
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  positivity

/-- For fixed positive density, diameter, and surface tension, the Weber number is strictly
increasing in nonnegative velocity. -/
theorem weberNumber_strictMono_vel {r D s v₁ v₂ : ℝ}
    (hr : 0 < r) (hD : 0 < D) (hs : 0 < s) (hv₁ : 0 ≤ v₁) (h : v₁ < v₂) :
    weberNumber r D v₁ s < weberNumber r D v₂ s := by
  unfold weberNumber
  have hsq : v₁ ^ 2 < v₂ ^ 2 := by nlinarith
  have hnum : r * D * v₁ ^ 2 < r * D * v₂ ^ 2 := by
    have hrD : 0 < r * D := mul_pos hr hD
    nlinarith
  exact div_lt_div_of_pos_right hnum hs

/-- At the experimental velocities reported in `main.tex:96` (`0.21 m/s` for elastic rebound and
`0.29 m/s` for coalescence), the higher velocity strictly increases the Weber number. -/
theorem weberNumber_experimental_velocities_lt {r D s : ℝ}
    (hr : 0 < r) (hD : 0 < D) (hs : 0 < s) :
    weberNumber r D (21 / 100) s < weberNumber r D (29 / 100) s :=
  weberNumber_strictMono_vel hr hD hs (by norm_num) (by norm_num)

/-- Coalescence criterion from `main.tex:91-92`: coalescence occurs when the kinetic energy of an
individual liquid marble is at least 60% (`3 / 5`) of its initial surface energy. -/
def coalescenceCondition (kineticEnergy surfaceEnergy : ℝ) : Prop :=
  (3 / 5 : ℝ) * surfaceEnergy ≤ kineticEnergy

/-- Characterization of the 60% surface-energy coalescence condition. -/
theorem coalescenceCondition_iff (kineticEnergy surfaceEnergy : ℝ) :
    coalescenceCondition kineticEnergy surfaceEnergy ↔
      (3 / 5 : ℝ) * surfaceEnergy ≤ kineticEnergy := by
  rfl

/-- The two physical collision regimes of two colliding liquid marbles (`main.tex:91-98`):
elastic rebound (`rebound`) or coalescence/merger (`merge`). -/
inductive CollisionMode where
  /-- Elastic rebound sending the two marbles onto the 2nd and 4th exit paths. -/
  | rebound
  /-- Coalescence into a double-mass marble on the central (3rd) path, split by a scalpel. -/
  | merge
  deriving DecidableEq

/-- Equivalence between `CollisionMode` and `Fin 2`. -/
def CollisionMode.equivFin : CollisionMode ≃ Fin 2 where
  toFun
    | .rebound => 0
    | .merge => 1
  invFun
    | ⟨0, _⟩ => .rebound
    | ⟨1, _⟩ => .merge
  left_inv m := by cases m <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- `Fintype` instance on `CollisionMode` induced by `CollisionMode.equivFin`. -/
instance instFintypeCollisionMode : Fintype CollisionMode :=
  Fintype.ofEquiv (Fin 2) CollisionMode.equivFin.symm

/-- There are exactly two collision modes. -/
@[simp] theorem CollisionMode.card : Fintype.card CollisionMode = 2 := by
  simpa using Fintype.card_congr CollisionMode.equivFin

/-- The physical collision mode selected by the 60% surface-energy threshold (`main.tex:91-92`). -/
noncomputable def collisionModeOfEnergy (kineticEnergy surfaceEnergy : ℝ) : CollisionMode := by
  classical
  exact if coalescenceCondition kineticEnergy surfaceEnergy then .merge else .rebound

/-- `collisionModeOfEnergy` yields `.merge` if and only if the coalescence threshold is met. -/
theorem collisionModeOfEnergy_eq_merge_iff (kineticEnergy surfaceEnergy : ℝ) :
    collisionModeOfEnergy kineticEnergy surfaceEnergy = .merge ↔
      coalescenceCondition kineticEnergy surfaceEnergy := by
  classical
  simp only [collisionModeOfEnergy]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hc ↦ hc.elim, fun hc ↦ (h hc).elim⟩

/-- `collisionModeOfEnergy` yields `.rebound` if and only if the coalescence threshold is not met.
-/
theorem collisionModeOfEnergy_eq_rebound_iff (kineticEnergy surfaceEnergy : ℝ) :
    collisionModeOfEnergy kineticEnergy surfaceEnergy = .rebound ↔
      ¬ coalescenceCondition kineticEnergy surfaceEnergy := by
  classical
  simp only [collisionModeOfEnergy]
  split_ifs with h
  · exact ⟨fun hc ↦ hc.elim, fun hc ↦ (hc h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-! ### Five raw channels and mass conservation (`main.tex:96,142-146,192`) -/

/-- The five physical exit channels of the liquid-marble interaction gate, ordered from left to
right (`main.tex:143-146,192`). -/
inductive RawChannel where
  /-- First (leftmost) exit path: uncollided right input `b`. -/
  | outerLeft
  /-- Second exit path from left: left elastic-rebound marble. -/
  | innerLeft
  /-- Third (central) exit path: coalesced double-mass marble before scalpel splitting. -/
  | center
  /-- Fourth exit path from left: right elastic-rebound marble. -/
  | innerRight
  /-- Fifth (rightmost) exit path: uncollided left input `a`. -/
  | outerRight
  deriving DecidableEq

/-- Left-to-right numbering of the five raw channels of the interaction gate. -/
def RawChannel.equivFin : RawChannel ≃ Fin 5 where
  toFun
    | .outerLeft => 0
    | .innerLeft => 1
    | .center => 2
    | .innerRight => 3
    | .outerRight => 4
  invFun
    | ⟨0, _⟩ => .outerLeft
    | ⟨1, _⟩ => .innerLeft
    | ⟨2, _⟩ => .center
    | ⟨3, _⟩ => .innerRight
    | ⟨4, _⟩ => .outerRight
  left_inv c := by cases c <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl

/-- `Fintype` instance on `RawChannel` induced by `RawChannel.equivFin`. -/
instance instFintypeRawChannel : Fintype RawChannel :=
  Fintype.ofEquiv (Fin 5) RawChannel.equivFin.symm

/-- The interaction gate has five raw exit channels. -/
@[simp] theorem RawChannel.card : Fintype.card RawChannel = 5 := by
  simpa using Fintype.card_congr RawChannel.equivFin

/-- Pre-scalpel marble mass (in multiples of a single standard LM mass) exiting each raw channel
of the interaction gate for collision mode `mode` and synchronized inputs `(a, b)`
(`main.tex:96,142-146`). -/
def rawInteractionMass (mode : CollisionMode) (a b : Bool) : RawChannel → ℕ
  | .outerLeft => if !a && b then 1 else 0
  | .innerLeft => if a && b && mode == .rebound then 1 else 0
  | .center => if a && b && mode == .merge then 2 else 0
  | .innerRight => if a && b && mode == .rebound then 1 else 0
  | .outerRight => if a && !b then 1 else 0

/-- Under coalescence (`mode = .merge`), colliding inputs `(true, true)` form a merged marble of
twice the unit mass in the central channel (`main.tex:96`). -/
@[simp] theorem rawInteractionMass_center_merge :
    rawInteractionMass .merge true true .center = 2 := by
  rfl

/-- Exact pre-scalpel mass conservation: for every collision mode and Boolean input pair `(a, b)`,
the total LM mass summed across all five raw exit channels equals the number of input LMs. -/
theorem sum_rawInteractionMass (mode : CollisionMode) (a b : Bool) :
    ∑ c : RawChannel, rawInteractionMass mode a b c = a.toNat + b.toNat := by
  have hsum :
      ∑ c : RawChannel, rawInteractionMass mode a b c =
        rawInteractionMass mode a b .outerLeft +
        rawInteractionMass mode a b .innerLeft +
        rawInteractionMass mode a b .center +
        rawInteractionMass mode a b .innerRight +
        rawInteractionMass mode a b .outerRight := by
    rw [← Equiv.sum_comp RawChannel.equivFin.symm]
    simp only [Fin.sum_univ_five, RawChannel.equivFin, Equiv.coe_fn_symm_mk]
  rw [hsum]
  cases mode <;> cases a <;> cases b <;> rfl

/-! ### Post-scalpel six-lane interaction gate (`main.tex:96,143-148`) -/

/-- The six unit-mass exit lanes of the interaction gate after the hydrophobic scalpel divides any
coalesced double-mass central marble into two equal unit-mass marbles (`centerLeft` and
`centerRight`; `main.tex:96,143`). -/
@[ext]
structure InteractionOutput where
  /-- Leftmost path (path 1): uncollided right input `b`. -/
  outerLeft : Bool
  /-- Second path from left (path 2): left elastic-rebound marble. -/
  innerLeft : Bool
  /-- Left half of the central path (path 3) after hydrophobic-scalpel division. -/
  centerLeft : Bool
  /-- Right half of the central path (path 3) after hydrophobic-scalpel division. -/
  centerRight : Bool
  /-- Fourth path from left (path 4): right elastic-rebound marble. -/
  innerRight : Bool
  /-- Rightmost path (path 5): uncollided left input `a`. -/
  outerRight : Bool
  deriving DecidableEq

/-- View the six unit-mass exit lanes of an `InteractionOutput` as a `Cslib.BitString 6`. -/
def InteractionOutput.toBitString (o : InteractionOutput) : Cslib.BitString 6 :=
  ![o.outerLeft, o.innerLeft, o.centerLeft, o.centerRight, o.innerRight, o.outerRight]

/-- Total number of unit-mass liquid marbles present across the six exit lanes, defined via the
canonical `Cslib.BitString.weight`. -/
def InteractionOutput.marbleCount (o : InteractionOutput) : ℕ :=
  Cslib.BitString.weight o.toBitString

/-- Explicit sum formula for `InteractionOutput.marbleCount`. -/
theorem InteractionOutput.marbleCount_eq_sum (o : InteractionOutput) :
    o.marbleCount =
      o.outerLeft.toNat + o.innerLeft.toNat + o.centerLeft.toNat +
      o.centerRight.toNat + o.innerRight.toNat + o.outerRight.toNat := by
  simp only [marbleCount, toBitString, Cslib.BitString.weight_eq_sum_toNat, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The mode-independent left collision output, joining path 2 (`innerLeft`) with the left scalpel
half of path 3 (`centerLeft`; `main.tex:143-148`). -/
def InteractionOutput.collLeft (o : InteractionOutput) : Bool :=
  o.innerLeft || o.centerLeft

/-- The mode-independent right collision output, joining path 4 (`innerRight`) with the right
scalpel half of path 3 (`centerRight`; `main.tex:143-148`). -/
def InteractionOutput.collRight (o : InteractionOutput) : Bool :=
  o.innerRight || o.centerRight

/-- Semantic evaluation of `collLeft`. -/
theorem InteractionOutput.collLeft_eq (o : InteractionOutput) :
    o.collLeft = (o.innerLeft || o.centerLeft) := by
  rfl

/-- Semantic evaluation of `collRight`. -/
theorem InteractionOutput.collRight_eq (o : InteractionOutput) :
    o.collRight = (o.innerRight || o.centerRight) := by
  rfl

/-- The liquid-marble interaction gate (`main.tex:107-125,142-148`) with collision regime `mode`
and synchronized left/right Boolean inputs `a` and `b`. -/
def interactionGate (mode : CollisionMode) (a b : Bool) : InteractionOutput where
  outerLeft := !a && b
  innerLeft := a && b && (mode == .rebound)
  centerLeft := a && b && (mode == .merge)
  centerRight := a && b && (mode == .merge)
  innerRight := a && b && (mode == .rebound)
  outerRight := a && !b

/-- Leftmost exit lane (`outerLeft`) of `interactionGate`. -/
@[simp] theorem interactionGate_outerLeft (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).outerLeft = (!a && b) := by
  rfl

/-- Second exit lane (`innerLeft`) of `interactionGate`. -/
@[simp] theorem interactionGate_innerLeft (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).innerLeft = (a && b && (mode == .rebound)) := by
  rfl

/-- Left central post-scalpel lane (`centerLeft`) of `interactionGate`. -/
@[simp] theorem interactionGate_centerLeft (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).centerLeft = (a && b && (mode == .merge)) := by
  rfl

/-- Right central post-scalpel lane (`centerRight`) of `interactionGate`. -/
@[simp] theorem interactionGate_centerRight (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).centerRight = (a && b && (mode == .merge)) := by
  rfl

/-- Fourth exit lane (`innerRight`) of `interactionGate`. -/
@[simp] theorem interactionGate_innerRight (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).innerRight = (a && b && (mode == .rebound)) := by
  rfl

/-- Rightmost exit lane (`outerRight`) of `interactionGate`. -/
@[simp] theorem interactionGate_outerRight (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).outerRight = (a && !b) := by
  rfl

/-- Joining path 2 (`innerLeft`) and the left scalpel half of path 3 (`centerLeft`) is always
clash-free (at most one lane carries a marble). -/
theorem interactionGate_collLeft_disjoint (mode : CollisionMode) (a b : Bool) :
    ¬ ((interactionGate mode a b).innerLeft = true ∧
      (interactionGate mode a b).centerLeft = true) := by
  cases mode <;> cases a <;> cases b <;> decide

/-- Joining path 4 (`innerRight`) and the right scalpel half of path 3 (`centerRight`) is always
clash-free (at most one lane carries a marble). -/
theorem interactionGate_collRight_disjoint (mode : CollisionMode) (a b : Bool) :
    ¬ ((interactionGate mode a b).innerRight = true ∧
      (interactionGate mode a b).centerRight = true) := by
  cases mode <;> cases a <;> cases b <;> decide

/-- The left collision port equals `a && b` independently of the collision mode. -/
@[simp] theorem interactionGate_collLeft (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).collLeft = (a && b) := by
  cases mode <;> cases a <;> cases b <;> rfl

/-- The right collision port equals `a && b` independently of the collision mode. -/
@[simp] theorem interactionGate_collRight (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).collRight = (a && b) := by
  cases mode <;> cases a <;> cases b <;> rfl

/-- Exact single-marble count on `collLeft` (clash-free sum equals `(a && b).toNat`). -/
theorem interactionGate_collLeft_count (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).innerLeft.toNat + (interactionGate mode a b).centerLeft.toNat =
      (a && b).toNat := by
  cases mode <;> cases a <;> cases b <;> rfl

/-- Exact single-marble count on `collRight` (clash-free sum equals `(a && b).toNat`). -/
theorem interactionGate_collRight_count (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).innerRight.toNat + (interactionGate mode a b).centerRight.toNat =
      (a && b).toNat := by
  cases mode <;> cases a <;> cases b <;> rfl

/-- Exact post-scalpel unit-marble conservation of the interaction gate: the number of exiting
unit marbles equals `a.toNat + b.toNat` in both collision regimes. -/
theorem interactionGate_marbleCount (mode : CollisionMode) (a b : Bool) :
    (interactionGate mode a b).marbleCount = a.toNat + b.toNat := by
  rw [InteractionOutput.marbleCount_eq_sum]
  cases mode <;> cases a <;> cases b <;> rfl

/-- Exact Hamming-weight conservation (`Cslib.BitString.weight`) of the interaction gate. -/
theorem interactionGate_weight_eq_input (mode : CollisionMode) (a b : Bool) :
    Cslib.BitString.weight (interactionGate mode a b).toBitString =
      Cslib.BitString.weight ![a, b] := by
  have hin : Cslib.BitString.weight ![a, b] = a.toNat + b.toNat := by
    simp only [Cslib.BitString.weight_eq_sum_toNat, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hin]
  exact interactionGate_marbleCount mode a b

/-- On input `(false, false)` (no input marbles), all six exit lanes are empty. -/
theorem interactionGate_false_false (mode : CollisionMode) :
    interactionGate mode false false =
      ⟨false, false, false, false, false, false⟩ := by
  cases mode <;> rfl

/-- Every lane of `(interactionGate mode false false).toBitString` is `false`. -/
@[simp] theorem interactionGate_false_false_toBitString (mode : CollisionMode) (i : Fin 6) :
    (interactionGate mode false false).toBitString i = false := by
  fin_cases i <;> cases mode <;> rfl

/-- A collision occurs inside the interaction gate (i.e. some inner/center lane is occupied) if and
only if both inputs are `true`. -/
theorem interactionGate_collision_iff (mode : CollisionMode) (a b : Bool) :
    ((interactionGate mode a b).collLeft = true ∨ (interactionGate mode a b).collRight = true) ↔
      (a = true ∧ b = true) := by
  cases mode <;> cases a <;> cases b <;> decide

/-! ### Half-adder and cascaded 1-bit full-adder (`main.tex:98`) -/

/-- Sum bit of the single-interaction-gate half-adder (`main.tex:98`), formed by joining the two
outer paths (`outerLeft` and `outerRight`). -/
def halfAdderSum (mode : CollisionMode) (a b : Bool) : Bool :=
  let o := interactionGate mode a b
  o.outerLeft || o.outerRight

/-- Carry bit of the single-interaction-gate half-adder (`main.tex:98`), taken from `collRight`. -/
def halfAdderCarry (mode : CollisionMode) (a b : Bool) : Bool :=
  (interactionGate mode a b).collRight

/-- The half-adder sum bit equals `xor a b` independently of `mode`. -/
@[simp] theorem halfAdderSum_eq (mode : CollisionMode) (a b : Bool) :
    halfAdderSum mode a b = xor a b := by
  cases mode <;> cases a <;> cases b <;> rfl

/-- The half-adder carry bit equals `a && b` independently of `mode`. -/
@[simp] theorem halfAdderCarry_eq (mode : CollisionMode) (a b : Bool) :
    halfAdderCarry mode a b = (a && b) := by
  cases mode <;> cases a <;> cases b <;> rfl

/-- Arithmetic specification of the single-interaction-gate half-adder (`main.tex:98`). -/
theorem halfAdder_spec (mode : CollisionMode) (a b : Bool) :
    (halfAdderSum mode a b).toNat + 2 * (halfAdderCarry mode a b).toNat = a.toNat + b.toNat := by
  cases mode <;> cases a <;> cases b <;> rfl

/-- Sum bit of the two-interaction-gate cascaded 1-bit full-adder (`main.tex:98`). -/
def fullAdderSum (m₁ m₂ : CollisionMode) (a b cin : Bool) : Bool :=
  halfAdderSum m₂ (halfAdderSum m₁ a b) cin

/-- Carry-out bit of the two-interaction-gate cascaded 1-bit full-adder (`main.tex:98`), obtained
by directly joining the carry channels of the two cascaded interaction gates. -/
def fullAdderCarry (m₁ m₂ : CollisionMode) (a b cin : Bool) : Bool :=
  halfAdderCarry m₁ a b || halfAdderCarry m₂ (halfAdderSum m₁ a b) cin

/-- The two carry channels in the cascaded 1-bit full-adder are strictly mutually exclusive, so
joining them never causes a two-marble collision. -/
theorem fullAdder_carries_disjoint (m₁ m₂ : CollisionMode) (a b cin : Bool) :
    ¬ (halfAdderCarry m₁ a b = true ∧ halfAdderCarry m₂ (halfAdderSum m₁ a b) cin = true) := by
  cases m₁ <;> cases m₂ <;> cases a <;> cases b <;> cases cin <;> decide

/-- Arithmetic specification of the cascaded two-interaction-gate 1-bit full-adder
(`main.tex:98`). -/
theorem fullAdder_spec (m₁ m₂ : CollisionMode) (a b cin : Bool) :
    (fullAdderSum m₁ m₂ a b cin).toNat + 2 * (fullAdderCarry m₁ m₂ a b cin).toNat =
      a.toNat + b.toNat + cin.toNat := by
  simp only [fullAdderSum, fullAdderCarry, halfAdderSum_eq, halfAdderCarry_eq]
  cases a <;> cases b <;> cases cin <;> rfl

end Papers.arxiv_2405_17180
