module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straight-Line Programs and Sum-of-Squares Decision Problems

Core definitions for the formalization of *PosSLP and Sum of Squares*
(Markus Bläser, Julian Dörfler, Gorav Jindal, `arXiv:2403.00115`):

- Constant-free, division-free straight-line programs (SLPs) computing integers (`IntSLP`),
  univariate integer polynomials (`PolySLP`), and multivariate integer polynomials (`MvSLP`).
- Canonical binary encodings (`encIntSLP`, `encPolySLP`, `encMvSLP`), polynomial-time decoders,
  modular evaluation (`IntSLP.evalMod`), degree and coefficient bounds, and polynomial-time
  SLP constructors (`IntSLP.ofNatBinary`, `IntSLP.ofIntBinary`, `IntSLP.powTwo`,
  `IntSLP.powTwoPow`, `IntSLP.add`, `IntSLP.sub`, `IntSLP.mul`, `IntSLP.sq`,
  `PolySLP.substIntSLP`).
- Decision problems (`PosSLP`, `EquSLP`, `BitSLP`, `DegSLP`, `OrdSLP`, `ThreeSoSSLP`,
  `TwoSoSSLP`, `Div2SLP`, `PosPolySLP`, `SqSLP`, `SqPolySLP`, `MDegSLP`), the counting
  hierarchy (`CH`), and the Generalized Cramér Conjecture A (`GeneralizedCramerConjectureA`).
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Operations and Gates -/

/-- Binary arithmetic operations permitted in a division-free straight-line program. -/
inductive SLPOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

namespace SLPOp

/-- Evaluate an SLP operation in an arbitrary ring `R`. -/
@[expose]
def eval {R : Type*} [Ring R] : SLPOp → R → R → R
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

@[simp] theorem eval_add {R : Type*} [Ring R] (a b : R) : eval .add a b = a + b := by rfl
@[simp] theorem eval_sub {R : Type*} [Ring R] (a b : R) : eval .sub a b = a - b := by rfl
@[simp] theorem eval_mul {R : Type*} [Ring R] (a b : R) : eval .mul a b = a * b := by rfl

/-- Ring homomorphisms commute with `SLPOp.eval`. -/
theorem map_eval {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (op : SLPOp) (a b : R) :
    φ (op.eval a b) = op.eval (φ a) (φ b) := by
  cases op <;> simp [eval]

/-- Evaluate an SLP operation modulo `m : ℕ` (returning `0` when `m = 0`). -/
@[expose]
def evalMod (m : ℕ) (op : SLPOp) (a b : ℕ) : ℕ :=
  if m = 0 then 0
  else match op with
    | .add => (a + b) % m
    | .sub => (a % m + (m - b % m)) % m
    | .mul => (a * b) % m

/-- `evalMod m` is bounded by `m` whenever `0 < m`. -/
theorem evalMod_lt {m : ℕ} (hm : 0 < m) (op : SLPOp) (a b : ℕ) :
    op.evalMod m a b < m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  simp only [evalMod, hm0, ↓reduceIte]
  cases op <;> exact Nat.mod_lt _ hm

@[simp]
theorem evalMod_zero (op : SLPOp) (a b : ℕ) : op.evalMod 0 a b = 0 := by
  simp [evalMod]

/-- Casting `evalMod m` to `ZMod m` agrees with `SLPOp.eval` in `ZMod m` for `0 < m`. -/
theorem evalMod_cast {m : ℕ} (hm : 0 < m) (op : SLPOp) (a b : ℕ) :
    (op.evalMod m a b : ZMod m) = op.eval (a : ZMod m) (b : ZMod m) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  simp only [evalMod, hm0, ↓reduceIte]
  cases op with
  | add => simp [eval]
  | mul => simp [eval]
  | sub =>
    have hlt : b % m ≤ m := Nat.le_of_lt (Nat.mod_lt b hm)
    simp only [eval, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt,
      ZMod.natCast_self]
    ring

/-- Pair-of-Booleans representation of `SLPOp`. -/
@[expose]
def toBoolPair : SLPOp → Bool × Bool
  | .add => (false, false)
  | .sub => (false, true)
  | .mul => (true, false)

/-- Left inverse of `SLPOp.toBoolPair`. -/
@[expose]
def ofBoolPair : Bool × Bool → SLPOp
  | (false, false) => .add
  | (false, true) => .sub
  | (true, _) => .mul

@[simp] theorem toBoolPair_add : toBoolPair .add = (false, false) := rfl
@[simp] theorem toBoolPair_sub : toBoolPair .sub = (false, true) := rfl
@[simp] theorem toBoolPair_mul : toBoolPair .mul = (true, false) := rfl

@[simp] theorem ofBoolPair_toBoolPair (op : SLPOp) : ofBoolPair (toBoolPair op) = op := by
  cases op <;> rfl

theorem toBoolPair_injective : Function.Injective toBoolPair :=
  Function.LeftInverse.injective ofBoolPair_toBoolPair

/-- Canonical finite instance on `SLPOp`. -/
instance : Finite SLPOp :=
  Finite.of_injective toBoolPair toBoolPair_injective

end SLPOp

/-- Binary encoding of `SLPOp` via `encPair encBool encBool`. -/
@[expose]
def encSLPOp : SLPOp ↪ List Bool :=
  ⟨fun op => encPair encBool encBool op.toBoolPair,
    (encPair encBool encBool).injective.comp SLPOp.toBoolPair_injective⟩

theorem encSLPOp_apply (op : SLPOp) :
    encSLPOp op = encPair encBool encBool op.toBoolPair := by rfl

/-- Total polynomial-time decoder for `encSLPOp`. -/
def decoderSLPOp : Decoder encSLPOp where
  decode w := SLPOp.ofBoolPair ((Decoder.pair Decoder.bool Decoder.bool).decode w)
  decode_enc op := by
    simp only [encSLPOp_apply, Decoder.decode_enc, SLPOp.ofBoolPair_toBoolPair]
  computable := by
    have h1 := (Decoder.pair Decoder.bool Decoder.bool).computableInPolyTime
    have h2 : ComputableInPolyTime SLPOp.ofBoolPair (encPair encBool encBool) encSLPOp :=
      ComputableInPolyTime.of_finite _
    exact (h2.comp h1).exists_degree

@[fun_prop]
theorem computableInPolyTime_slpOp_evalMod :
    ComputableInPolyTime (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => p.1.2.evalMod p.1.1 p.2.1 p.2.2)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encNat := by
  have htoPair : ComputableInPolyTime
      (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => p.1.2.toBoolPair)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat))
      (encPair encBool encBool) :=
    (ComputableInPolyTime.of_eq fun op => (encSLPOp_apply op).symm).comp (by fun_prop)
  have hf1 : ComputableInPolyTime
      (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => p.1.2.toBoolPair.1)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp htoPair
  have hf2 : ComputableInPolyTime
      (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => p.1.2.toBoolPair.2)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp htoPair
  have hm : ComputableInPolyTime (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => p.1.1)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encNat := by fun_prop
  have ha : ComputableInPolyTime (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => p.2.1)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encNat := by fun_prop
  have hb : ComputableInPolyTime (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => p.2.2)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encNat := by fun_prop
  have hadd : ComputableInPolyTime
      (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => (p.2.1 + p.2.2) % p.1.1)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encNat :=
    (ha.binary_add' hb).binary_mod' hm
  have hsub : ComputableInPolyTime
      (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => (p.2.1 % p.1.1 + (p.1.1 - p.2.2 % p.1.1)) % p.1.1)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encNat :=
    ((ha.binary_mod' hm).binary_add' (hm.binary_sub' (hb.binary_mod' hm))).binary_mod' hm
  have hmul : ComputableInPolyTime
      (fun p : (ℕ × SLPOp) × (ℕ × ℕ) => (p.2.1 * p.2.2) % p.1.1)
      (encPair (encPair encNat encSLPOp) (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.binary_mul.comp (ha.prod hb)).binary_mod' hm
  have hite := ComputableInPolyTime.ite (ComputableInPolyTime.binary_pos.comp hm)
    (ComputableInPolyTime.ite hf1 hmul (ComputableInPolyTime.ite hf2 hsub hadd))
    (ComputableInPolyTime.const 0)
  convert hite using 1
  funext ⟨⟨m, op⟩, ⟨a, b⟩⟩
  by_cases hm0 : m = 0
  · subst hm0; simp [SLPOp.evalMod]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    cases op <;> simp [SLPOp.evalMod, SLPOp.toBoolPair, hm0, hpos]

/-- A single gate `(op, lhs, rhs)` in a straight-line program. -/
@[ext]
structure SLPGate where
  /-- Binary ring operation performed by the gate. -/
  op : SLPOp
  /-- Register index of the left operand. -/
  lhs : ℕ
  /-- Register index of the right operand. -/
  rhs : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `SLPGate` as `(op, (lhs, rhs))`. -/
@[expose]
def encSLPGate : SLPGate ↪ List Bool :=
  ⟨fun g => encPair encSLPOp (encPair encNat encNat) (g.op, (g.lhs, g.rhs)), by
    intro g₁ g₂ h
    have h' := (encPair encSLPOp (encPair encNat encNat)).injective h
    exact SLPGate.ext (congrArg Prod.fst h') (congrArg (Prod.fst ∘ Prod.snd) h')
      (congrArg (Prod.snd ∘ Prod.snd) h')⟩

theorem encSLPGate_apply (g : SLPGate) :
    encSLPGate g = encPair encSLPOp (encPair encNat encNat) (g.op, (g.lhs, g.rhs)) := by rfl

/-- Total polynomial-time decoder for `encSLPGate`. -/
def decoderSLPGate : Decoder encSLPGate :=
  let D := Decoder.pair decoderSLPOp (Decoder.pair Decoder.nat Decoder.nat)
  D.map (fun t => ⟨t.1, t.2.1, t.2.2⟩) (fun g => (g.op, (g.lhs, g.rhs)))
    (fun _ => rfl) (fun _ => rfl)

private theorem computableInPolyTime_slpGate_toTuple :
    ComputableInPolyTime (fun g : SLPGate => (g.op, (g.lhs, g.rhs)))
      encSLPGate (encPair encSLPOp (encPair encNat encNat)) :=
  ComputableInPolyTime.of_eq fun g => (encSLPGate_apply g).symm

@[fun_prop]
theorem computableInPolyTime_slpGate_op :
    ComputableInPolyTime SLPGate.op encSLPGate encSLPOp :=
  (ComputableInPolyTime.fst encSLPOp (encPair encNat encNat)).comp
    computableInPolyTime_slpGate_toTuple

@[fun_prop]
theorem computableInPolyTime_slpGate_lhs :
    ComputableInPolyTime SLPGate.lhs encSLPGate encNat :=
  ((ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd encSLPOp (encPair encNat encNat))).comp
    computableInPolyTime_slpGate_toTuple

@[fun_prop]
theorem computableInPolyTime_slpGate_rhs :
    ComputableInPolyTime SLPGate.rhs encSLPGate encNat :=
  ((ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.snd encSLPOp (encPair encNat encNat))).comp
    computableInPolyTime_slpGate_toTuple

@[fun_prop]
theorem computableInPolyTime_slpGate_mk {α : Type} {enc : α ↪ List Bool}
    {op : α → SLPOp} {lhs rhs : α → ℕ}
    (hop : ComputableInPolyTime op enc encSLPOp)
    (hlhs : ComputableInPolyTime lhs enc encNat)
    (hrhs : ComputableInPolyTime rhs enc encNat) :
    ComputableInPolyTime (fun a => SLPGate.mk (op a) (lhs a) (rhs a)) enc encSLPGate := by
  have h1 := hop.prod (hlhs.prod hrhs)
  have h2 : ComputableInPolyTime (fun t : SLPOp × (ℕ × ℕ) => SLPGate.mk t.1 t.2.1 t.2.2)
      (encPair encSLPOp (encPair encNat encNat)) encSLPGate :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h2.comp h1

/-! ### Acyclicity / Well-Formedness of Gate Sequences -/

/-- A sequence of gates is valid with `nInit` initial registers when gate `i` reads only from
registers strictly preceding `nInit + i`. -/
@[expose]
def IsValidGates (nInit : ℕ) (gates : List SLPGate) : Prop :=
  ∀ i (hi : i < gates.length), gates[i].lhs < nInit + i ∧ gates[i].rhs < nInit + i

/-- Boolean decision procedure for `IsValidGates`. -/
@[expose]
def validGatesBool (nInit : ℕ) (gates : List SLPGate) : Bool :=
  gates.zipIdx.all fun p => decide (p.1.lhs < nInit + p.2 ∧ p.1.rhs < nInit + p.2)

/-- `validGatesBool` reflects `IsValidGates`. -/
theorem validGatesBool_eq_true_iff (nInit : ℕ) (gates : List SLPGate) :
    validGatesBool nInit gates = true ↔ IsValidGates nInit gates := by
  simp only [validGatesBool, List.all_eq_true, decide_eq_true_eq, IsValidGates]
  constructor
  · intro h i hi
    have hmem : (gates[i], i) ∈ gates.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]
    exact h (gates[i], i) hmem
  · intro h p hp
    rw [List.mem_zipIdx_iff_getElem?] at hp
    have hget : gates[p.2]? = some p.1 := by simpa using hp
    have hi : p.2 < gates.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      simp at hget
    rw [List.getElem?_eq_getElem hi] at hget
    have heq := Option.some.inj hget
    rw [← heq]
    exact h p.2 hi

/-- Empty gate list is always valid. -/
theorem isValidGates_nil (nInit : ℕ) : IsValidGates nInit [] := by
  intro i hi; simp at hi

/-- Appending two valid gate lists preserves validity. -/
theorem isValidGates_append {nInit : ℕ} {g₁ g₂ : List SLPGate}
    (h₁ : IsValidGates nInit g₁) (h₂ : IsValidGates (nInit + g₁.length) g₂) :
    IsValidGates nInit (g₁ ++ g₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < g₁.length
  · rw [List.getElem_append_left hlt]
    exact h₁ i hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hsub : i - g₁.length < g₂.length := by omega
    have h := h₂ (i - g₁.length) hsub
    omega

/-- Appending a single gate preserves validity. -/
theorem isValidGates_append_singleton {nInit : ℕ} {gs : List SLPGate} {g : SLPGate}
    (hgs : IsValidGates nInit gs) (hl : g.lhs < nInit + gs.length)
    (hr : g.rhs < nInit + gs.length) :
    IsValidGates nInit (gs ++ [g]) := by
  refine isValidGates_append hgs ?_
  intro i hi
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  simpa using ⟨hl, hr⟩

/-- `validGatesBool` is computable in polynomial time (with `nInit` in unary). -/
@[fun_prop]
theorem computableInPolyTime_validGatesBool :
    ComputableInPolyTime (fun p : ℕ × List SLPGate => validGatesBool p.1 p.2)
      (encPair encUnary (encList encSLPGate)) encBool := by
  have hzip : ComputableInPolyTime (fun p : ℕ × List SLPGate => p.2.zipIdx)
      (encPair encUnary (encList encSLPGate)) (encList (encPair encSLPGate encUnary)) :=
    (ComputableInPolyTime.zipIdx encSLPGate).comp (ComputableInPolyTime.snd _ _)
  have hpred : ComputableInPolyTime
      (fun q : (ℕ × List SLPGate) × (SLPGate × ℕ) =>
        decide (q.2.1.lhs < q.1.1 + q.2.2 ∧ q.2.1.rhs < q.1.1 + q.2.2))
      (encPair (encPair encUnary (encList encSLPGate)) (encPair encSLPGate encUnary)) encBool := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List SLPGate) × (SLPGate × ℕ) => q.1.1)
        (encPair (encPair encUnary (encList encSLPGate)) (encPair encSLPGate encUnary))
        encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun q : (ℕ × List SLPGate) × (SLPGate × ℕ) => q.2.2)
        (encPair (encPair encUnary (encList encSLPGate)) (encPair encSLPGate encUnary))
        encUnary := by fun_prop
    have hsum : ComputableInPolyTime (fun q : (ℕ × List SLPGate) × (SLPGate × ℕ) => q.1.1 + q.2.2)
        (encPair (encPair encUnary (encList encSLPGate)) (encPair encSLPGate encUnary)) encNat :=
      (ComputableInPolyTime.unary_to_binary.comp h1).binary_add'
        (ComputableInPolyTime.unary_to_binary.comp h2)
    have hlhs : ComputableInPolyTime (fun q : (ℕ × List SLPGate) × (SLPGate × ℕ) => q.2.1.lhs)
        (encPair (encPair encUnary (encList encSLPGate)) (encPair encSLPGate encUnary)) encNat := by
      fun_prop
    have hrhs : ComputableInPolyTime (fun q : (ℕ × List SLPGate) × (SLPGate × ℕ) => q.2.1.rhs)
        (encPair (encPair encUnary (encList encSLPGate)) (encPair encSLPGate encUnary)) encNat := by
      fun_prop
    have hlt1 := hlhs.binary_lt' hsum
    have hlt2 := hrhs.binary_lt' hsum
    exact (hlt1.bool_and' hlt2).of_enc_eq fun q => congrArg encBool (by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq])
  exact ComputableInPolyTime.allWithInput hzip hpred

/-! ### Generic Ring Evaluation of Gate Sequences -/

/-- Evaluate a gate list sequentially starting from initial register values `init`. -/
@[expose]
def evalRegs {R : Type*} [Ring R] (init : List R) (gates : List SLPGate) : List R :=
  gates.foldl (fun vals g => vals ++ [g.op.eval (vals.getD g.lhs 0) (vals.getD g.rhs 0)]) init

/-- Output value (last register) of evaluating `gates` on initial registers `init`. -/
@[expose]
def evalOutput {R : Type*} [Ring R] (init : List R) (gates : List SLPGate) : R :=
  (evalRegs init gates).getLastD 0

@[simp]
theorem evalRegs_nil {R : Type*} [Ring R] (init : List R) : evalRegs init [] = init := by rfl

/-- Step equation for `evalRegs` on a nonempty gate list `g :: gs`. -/
theorem evalRegs_cons {R : Type*} [Ring R] (init : List R) (g : SLPGate) (gs : List SLPGate) :
    evalRegs init (g :: gs) =
      evalRegs (init ++ [g.op.eval (init.getD g.lhs 0) (init.getD g.rhs 0)]) gs := by rfl

/-- Characterization of `evalOutput` as the last register of `evalRegs`. -/
theorem evalOutput_eq_getLastD {R : Type*} [Ring R] (init : List R) (gs : List SLPGate) :
    evalOutput init gs = (evalRegs init gs).getLastD 0 := by rfl

@[simp]
theorem evalOutput_nil {R : Type*} [Ring R] (init : List R) :
    evalOutput init [] = init.getLastD 0 := by rfl

theorem evalRegs_append {R : Type*} [Ring R] (init : List R) (g₁ g₂ : List SLPGate) :
    evalRegs init (g₁ ++ g₂) = evalRegs (evalRegs init g₁) g₂ := by
  simp [evalRegs, List.foldl_append]

theorem evalRegs_append_singleton {R : Type*} [Ring R] (init : List R) (gs : List SLPGate)
    (g : SLPGate) :
    evalRegs init (gs ++ [g]) =
      evalRegs init gs ++ [g.op.eval ((evalRegs init gs).getD g.lhs 0)
        ((evalRegs init gs).getD g.rhs 0)] := by
  simp [evalRegs, List.foldl_append]

@[simp]
theorem length_evalRegs {R : Type*} [Ring R] (init : List R) (gates : List SLPGate) :
    (evalRegs init gates).length = init.length + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [evalRegs_append_singleton, List.length_append, List.length_singleton, ih,
      List.length_append, List.length_singleton, Nat.add_assoc]

/-- Evaluating a prefix `gs` produces a prefix of evaluating `gs ++ gs'`. -/
theorem evalRegs_prefix {R : Type*} [Ring R] (init : List R) (g₁ g₂ : List SLPGate) :
    evalRegs init g₁ <+: evalRegs init (g₁ ++ g₂) := by
  induction g₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [← List.append_assoc, evalRegs_append_singleton]
    exact ih.trans (List.prefix_append _ _)

/-- Reading register `j < init.length + g₁.length` is unchanged by appending more gates. -/
theorem getD_evalRegs_append_left {R : Type*} [Ring R] (init : List R) (g₁ g₂ : List SLPGate)
    {j : ℕ} (hj : j < init.length + g₁.length) :
    (evalRegs init (g₁ ++ g₂)).getD j 0 = (evalRegs init g₁).getD j 0 := by
  obtain ⟨t, ht⟩ := evalRegs_prefix init g₁ g₂
  have hj' : j < (evalRegs init g₁).length := by simpa using hj
  rw [← ht, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hj', List.getD_eq_getElem _ _ hj']

private theorem getLastD_map_eq {α β : Type*} (f : α → β) (l : List α) (d : α) :
    (l.map f).getLastD (f d) = f (l.getLastD d) := by
  induction l generalizing d with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.getLastD_cons]
    exact ih a

private theorem getLastD_mem_of_ne_nil {α : Type*} :
    ∀ {l : List α}, l ≠ [] → ∀ d : α, l.getLastD d ∈ l
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp
  | a :: b :: bs, _, _ => by
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem a (getLastD_mem_of_ne_nil (List.cons_ne_nil b bs) a)

private theorem getLastD_eq_getElem_sub_one {α : Type*} :
    ∀ (l : List α) (h : 0 < l.length) (d : α), l.getLastD d = l[l.length - 1]
  | [], h, _ => by simp at h
  | [a], _, _ => by simp
  | a :: b :: bs, _, _ => by
    rw [List.getLastD_cons]
    exact getLastD_eq_getElem_sub_one (b :: bs) (by simp) a

private theorem headD_reverse_eq_getLastD {α : Type*} (l : List α) (d : α) :
    l.reverse.headD d = l.getLastD d := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton as a _ => simp

/-- Every ring homomorphism commutes with `evalRegs`. -/
theorem evalRegs_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (init : List R)
    (gates : List SLPGate) :
    evalRegs (init.map φ) gates = (evalRegs init gates).map φ := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [evalRegs_append_singleton, evalRegs_append_singleton, ih, List.map_append,
      List.map_singleton, SLPOp.map_eval]
    have hget : ∀ idx, ((evalRegs init gs).map φ).getD idx 0 =
        φ ((evalRegs init gs).getD idx 0) := by
      intro idx
      by_cases hlt : idx < (evalRegs init gs).length
      · rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
          List.getD_eq_getElem _ _ hlt]
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hlt),
          List.getD_eq_default _ _ (Nat.le_of_not_lt hlt), map_zero]
    rw [hget g.lhs, hget g.rhs]

/-- Every ring homomorphism commutes with `evalOutput`. -/
theorem evalOutput_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (init : List R)
    (gates : List SLPGate) :
    evalOutput (init.map φ) gates = φ (evalOutput init gates) := by
  unfold evalOutput
  rw [evalRegs_map, ← map_zero φ, getLastD_map_eq]

theorem evalOutput_append_singleton {R : Type*} [Ring R] (init : List R) (gs : List SLPGate)
    (g : SLPGate) :
    evalOutput init (gs ++ [g]) =
      g.op.eval ((evalRegs init gs).getD g.lhs 0) ((evalRegs init gs).getD g.rhs 0) := by
  simp [evalOutput, evalRegs_append_singleton]

/-- Index of the output register after evaluating `gates` on `init` (when `init ≠ []`). -/
theorem evalOutput_eq_getD_last {R : Type*} [Ring R] {init : List R} (hinit : init ≠ [])
    (gates : List SLPGate) :
    evalOutput init gates = (evalRegs init gates).getD (init.length + gates.length - 1) 0 := by
  have hlen : 0 < (evalRegs init gates).length := by
    rw [length_evalRegs]
    exact Nat.add_pos_left (List.length_pos_iff.mpr hinit) _
  have hlen' : 0 < init.length + gates.length := by
    rw [← length_evalRegs]; exact hlen
  unfold evalOutput
  rw [getLastD_eq_getElem_sub_one _ hlen,
    List.getD_eq_getElem _ _ (by rw [length_evalRegs]; omega)]
  simp [length_evalRegs]

/-- Shift every operand index in a gate by `offset`. -/
@[expose]
def SLPGate.shift (offset : ℕ) (g : SLPGate) : SLPGate :=
  ⟨g.op, g.lhs + offset, g.rhs + offset⟩

/-- Shift every operand index `> 0` by `offset` (leaving index `0`, i.e., constant `1`, fixed). -/
@[expose]
def SLPGate.shiftNonzero (offset : ℕ) (g : SLPGate) : SLPGate :=
  ⟨g.op, if g.lhs = 0 then 0 else g.lhs + offset, if g.rhs = 0 then 0 else g.rhs + offset⟩

@[simp] theorem SLPGate.shiftNonzero_op (off : ℕ) (g : SLPGate) :
    (g.shiftNonzero off).op = g.op := by rfl
@[simp] theorem SLPGate.shiftNonzero_lhs (off : ℕ) (g : SLPGate) :
    (g.shiftNonzero off).lhs = if g.lhs = 0 then 0 else g.lhs + off := by rfl
@[simp] theorem SLPGate.shiftNonzero_rhs (off : ℕ) (g : SLPGate) :
    (g.shiftNonzero off).rhs = if g.rhs = 0 then 0 else g.rhs + off := by rfl

/-- Appending a `shiftNonzero`-shifted gate list `gs₂` (valid for `1` initial register `[1]`)
after `gs₁` evaluates `gs₂` with the same constant `1` at register `0`. -/
theorem evalRegs_append_shiftNonzero {R : Type*} [Ring R] (c : R) (gs₁ gs₂ : List SLPGate)
    (hvalid : IsValidGates 1 gs₂) :
    evalRegs (evalRegs [c] gs₁) (gs₂.map (SLPGate.shiftNonzero gs₁.length)) =
      evalRegs [c] gs₁ ++ (evalRegs [c] gs₂).tail := by
  induction gs₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    have hgs : IsValidGates 1 gs := fun i hi => by
      have := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using this
    have hg : g.lhs < 1 + gs.length ∧ g.rhs < 1 + gs.length := by
      have := hvalid gs.length (by simp)
      simpa using this
    rw [List.map_append, List.map_singleton, evalRegs_append_singleton, ih hgs,
      evalRegs_append_singleton]
    have htail : (evalRegs [c] gs ++
        [g.op.eval ((evalRegs [c] gs).getD g.lhs 0) ((evalRegs [c] gs).getD g.rhs 0)]).tail =
        (evalRegs [c] gs).tail ++
          [g.op.eval ((evalRegs [c] gs).getD g.lhs 0) ((evalRegs [c] gs).getD g.rhs 0)] := by
      cases h : evalRegs [c] gs with
      | nil => have := congrArg List.length h; simp at this
      | cons a as => simp
    rw [htail, ← List.append_assoc]
    congr 2
    have hget : ∀ idx < 1 + gs.length,
        (evalRegs [c] gs₁ ++ (evalRegs [c] gs).tail).getD
          (if idx = 0 then 0 else idx + gs₁.length) 0 =
        (evalRegs [c] gs).getD idx 0 := by
      intro idx hidx
      have hlen_sub : (evalRegs [c] gs).length = 1 + gs.length := by simp
      have hlen_tail : (evalRegs [c] gs).tail.length = gs.length := by simp [hlen_sub]
      cases idx with
      | zero =>
        simp only [↓reduceIte]
        have h1 : (evalRegs [c] gs₁).getD 0 0 = c := by
          have := getD_evalRegs_append_left [c] [] gs₁ (j := 0) (by simp)
          simpa using this
        have h2 : (evalRegs [c] gs).getD 0 0 = c := by
          have := getD_evalRegs_append_left [c] [] gs (j := 0) (by simp)
          simpa using this
        rw [List.getD_eq_getElem _ _ (by
          rw [List.length_append, length_evalRegs]; simp),
          List.getElem_append_left (by rw [length_evalRegs]; simp),
          ← List.getD_eq_getElem _ _ (by rw [length_evalRegs]; simp), h1, h2]
      | succ k =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        have hk : k < gs.length := by omega
        rw [List.getD_eq_getElem _ _ (by
          rw [List.length_append, length_evalRegs, List.length_singleton, hlen_tail]; omega),
          List.getElem_append_right (by rw [length_evalRegs, List.length_singleton]; omega)]
        have heq_idx : k + 1 + gs₁.length - (evalRegs [c] gs₁).length = k := by
          rw [length_evalRegs]; simp; omega
        simp only [heq_idx]
        rw [List.getD_eq_getElem _ _ (by rw [hlen_sub]; omega)]
        exact List.getElem_tail _
    simp only [SLPGate.shiftNonzero, hget g.lhs hg.1, hget g.rhs hg.2]

/-- Validity of `gs₁ ++ gs₂.map (SLPGate.shiftNonzero gs₁.length)` for `nInit = 1`. -/
theorem isValidGates_append_shiftNonzero {gs₁ gs₂ : List SLPGate}
    (h₁ : IsValidGates 1 gs₁) (h₂ : IsValidGates 1 gs₂) :
    IsValidGates 1 (gs₁ ++ gs₂.map (SLPGate.shiftNonzero gs₁.length)) := by
  refine isValidGates_append h₁ ?_
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem_map]
  have h := h₂ i hi
  simp only [SLPGate.shiftNonzero]
  constructor <;> split_ifs <;> omega

/-! ### Integer Straight-Line Programs (`IntSLP`) -/

/-- A division-free straight-line program computing an integer from `b_0 = 1`. -/
@[ext]
structure IntSLP where
  /-- Sequence of arithmetic gates `(b_1, ..., b_s)`. -/
  gates : List SLPGate
  /-- Acyclicity invariant: gate `i` reads only from indices `< 1 + i`. -/
  valid : IsValidGates 1 gates
  deriving DecidableEq, Repr

namespace IntSLP

/-- Number of gates (size) of an integer SLP. -/
@[expose]
def size (P : IntSLP) : ℕ := P.gates.length

/-- Gate-list length characterization of `IntSLP.size`. -/
theorem size_eq_length (P : IntSLP) : P.size = P.gates.length := by rfl

/-- Integer computed by an `IntSLP` (`b_0 = 1`, `b_{i+1} = b_j ∘ b_k`, output `b_s`). -/
@[expose]
def eval (P : IntSLP) : ℤ := evalOutput [1] P.gates

/-- Output evaluation characterization of `IntSLP.eval`. -/
theorem eval_eq_evalOutput (P : IntSLP) : P.eval = evalOutput [1] P.gates := by rfl

/-- All intermediate register values computed by `P`. -/
@[expose]
def regs (P : IntSLP) : List ℤ := evalRegs [1] P.gates

theorem eval_eq_getLastD (P : IntSLP) : P.eval = P.regs.getLastD 0 := by rfl

/-- Constant-1 SLP (zero gates). -/
@[expose]
def one : IntSLP := ⟨[], isValidGates_nil 1⟩

@[simp] theorem eval_one : one.eval = 1 := by rfl
@[simp] theorem size_one : one.size = 0 := by rfl

/-- Constant-0 SLP (`1 - 1`, one gate). -/
@[expose]
def zero : IntSLP :=
  ⟨[⟨.sub, 0, 0⟩], isValidGates_append_singleton (isValidGates_nil 1) (by simp) (by simp)⟩

@[simp] theorem eval_zero : zero.eval = 0 := by
  simp [zero, eval, evalOutput, evalRegs]

@[simp] theorem size_zero : zero.size = 1 := by rfl

/-- Canonical binary encoding of `IntSLP`. -/
@[expose]
def encIntSLP : IntSLP ↪ List Bool :=
  ⟨fun P => encList encSLPGate P.gates, fun _ _ h =>
    IntSLP.ext ((encList encSLPGate).injective h)⟩

theorem encIntSLP_apply (P : IntSLP) : encIntSLP P = encList encSLPGate P.gates := by rfl

@[fun_prop]
theorem computableInPolyTime_gates :
    ComputableInPolyTime IntSLP.gates encIntSLP (encList encSLPGate) :=
  ComputableInPolyTime.of_eq fun P => (encIntSLP_apply P).symm

@[fun_prop]
theorem computableInPolyTime_size :
    ComputableInPolyTime IntSLP.size encIntSLP encUnary :=
  (ComputableInPolyTime.length encSLPGate).comp computableInPolyTime_gates

/-- Helper constructing an `IntSLP` from a gate list, falling back to `one` when invalid. -/
@[expose]
def ofGates (gs : List SLPGate) : IntSLP :=
  if h : validGatesBool 1 gs = true then
    ⟨gs, (validGatesBool_eq_true_iff 1 gs).mp h⟩
  else one

theorem ofGates_gates_of_valid {gs : List SLPGate} (h : IsValidGates 1 gs) :
    (ofGates gs).gates = gs := by
  have hv : validGatesBool 1 gs = true := (validGatesBool_eq_true_iff 1 gs).mpr h
  simp [ofGates, hv]

@[fun_prop]
theorem computableInPolyTime_ofGates :
    ComputableInPolyTime ofGates (encList encSLPGate) encIntSLP := by
  have hcond : ComputableInPolyTime (fun gs => validGatesBool 1 gs)
      (encList encSLPGate) encBool :=
    computableInPolyTime_validGatesBool.comp
      ((ComputableInPolyTime.const 1).prod ComputableInPolyTime.id')
  have hraw : ComputableInPolyTime
      (fun gs => if validGatesBool 1 gs = true then gs else [])
      (encList encSLPGate) (encList encSLPGate) :=
    ComputableInPolyTime.ite hcond ComputableInPolyTime.id' (ComputableInPolyTime.const [])
  have hcast : ComputableInPolyTime
      (fun gs => (ofGates gs).gates) (encList encSLPGate) (encList encSLPGate) := by
    convert hraw using 1
    funext gs
    unfold ofGates
    split_ifs <;> rfl
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hcast

/-- Total polynomial-time decoder for `encIntSLP`. -/
def decoderIntSLP : Decoder encIntSLP where
  decode w := ofGates ((Decoder.list decoderSLPGate).decode w)
  decode_enc P := by
    have hdec : (Decoder.list decoderSLPGate).decode (encIntSLP P) = P.gates :=
      (Decoder.list decoderSLPGate).decode_enc P.gates
    ext
    rw [hdec, ofGates_gates_of_valid P.valid]
  computable :=
    (computableInPolyTime_ofGates.comp
      (Decoder.list decoderSLPGate).computableInPolyTime).exists_degree

/-- Double-exponential magnitude bound: every register `k` of `evalRegs [1] gates` has
absolute value at most `2 ^ (2 ^ k)`. -/
private theorem abs_evalRegs_le_aux (gates : List SLPGate) (hvalid : IsValidGates 1 gates) :
    ∀ k (hk : k < (evalRegs ([1] : List ℤ) gates).length),
      |(evalRegs ([1] : List ℤ) gates)[k]| ≤ (2 : ℤ) ^ (2 ^ k) := by
  induction gates using List.reverseRecOn with
  | nil =>
    intro k hk
    simp only [evalRegs_nil, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    norm_num
  | append_singleton gs g ih =>
    have hgs : IsValidGates 1 gs := fun i hi => by
      have := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using this
    have hg : g.lhs < 1 + gs.length ∧ g.rhs < 1 + gs.length := by
      have := hvalid gs.length (by simp)
      simpa using this
    have ih' := ih hgs
    intro k hk
    simp only [evalRegs_append_singleton] at hk ⊢
    by_cases hlt : k < (evalRegs ([1] : List ℤ) gs).length
    · rw [List.getElem_append_left hlt]
      exact ih' k hlt
    · have hlen : (evalRegs ([1] : List ℤ) gs).length = 1 + gs.length := by simp
      have hk_eq : k = 1 + gs.length := by
        rw [List.length_append, List.length_singleton, hlen] at hk
        omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hsub : k - (evalRegs ([1] : List ℤ) gs).length = 0 := by omega
      simp only [hsub, List.getElem_singleton]
      have hl_lt : g.lhs < (evalRegs ([1] : List ℤ) gs).length := by omega
      have hr_lt : g.rhs < (evalRegs ([1] : List ℤ) gs).length := by omega
      rw [List.getD_eq_getElem _ _ hl_lt, List.getD_eq_getElem _ _ hr_lt]
      have hl_bd : |(evalRegs ([1] : List ℤ) gs)[g.lhs]| ≤ (2 : ℤ) ^ (2 ^ gs.length) := by
        refine (ih' g.lhs hl_lt).trans ?_
        exact pow_le_pow_right₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hr_bd : |(evalRegs ([1] : List ℤ) gs)[g.rhs]| ≤ (2 : ℤ) ^ (2 ^ gs.length) := by
        refine (ih' g.rhs hr_lt).trans ?_
        exact pow_le_pow_right₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hpow : (2 : ℤ) ^ (2 ^ gs.length) * (2 : ℤ) ^ (2 ^ gs.length) = (2 : ℤ) ^ (2 ^ k) := by
        rw [← pow_add, hk_eq, show 1 + gs.length = gs.length + 1 by omega, pow_succ, mul_two]
      have hpos : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ gs.length) := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ (2 : ℤ) ^ (2 ^ gs.length) := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
      cases g.op with
      | add =>
        simp only [SLPOp.eval_add]
        calc |(evalRegs ([1] : List ℤ) gs)[g.lhs] + (evalRegs ([1] : List ℤ) gs)[g.rhs]|
            ≤ |(evalRegs ([1] : List ℤ) gs)[g.lhs]| + |(evalRegs ([1] : List ℤ) gs)[g.rhs]| :=
              abs_add_le _ _
          _ ≤ (2 : ℤ) ^ (2 ^ gs.length) + (2 : ℤ) ^ (2 ^ gs.length) := add_le_add hl_bd hr_bd
          _ ≤ (2 : ℤ) ^ (2 ^ gs.length) * (2 : ℤ) ^ (2 ^ gs.length) := by nlinarith
          _ = (2 : ℤ) ^ (2 ^ k) := hpow
      | sub =>
        simp only [SLPOp.eval_sub]
        calc |(evalRegs ([1] : List ℤ) gs)[g.lhs] - (evalRegs ([1] : List ℤ) gs)[g.rhs]|
            ≤ |(evalRegs ([1] : List ℤ) gs)[g.lhs]| + |(evalRegs ([1] : List ℤ) gs)[g.rhs]| :=
              abs_sub _ _
          _ ≤ (2 : ℤ) ^ (2 ^ gs.length) + (2 : ℤ) ^ (2 ^ gs.length) := add_le_add hl_bd hr_bd
          _ ≤ (2 : ℤ) ^ (2 ^ gs.length) * (2 : ℤ) ^ (2 ^ gs.length) := by nlinarith
          _ = (2 : ℤ) ^ (2 ^ k) := hpow
      | mul =>
        simp only [SLPOp.eval_mul, abs_mul]
        calc |(evalRegs ([1] : List ℤ) gs)[g.lhs]| * |(evalRegs ([1] : List ℤ) gs)[g.rhs]|
            ≤ (2 : ℤ) ^ (2 ^ gs.length) * (2 : ℤ) ^ (2 ^ gs.length) :=
              mul_le_mul hl_bd hr_bd (abs_nonneg _) (by positivity)
          _ = (2 : ℤ) ^ (2 ^ k) := hpow

/-- Every integer computed by an `IntSLP` of size `s` satisfies `|P.eval| ≤ 2 ^ (2 ^ s)`. -/
theorem abs_eval_le (P : IntSLP) : |P.eval| ≤ (2 : ℤ) ^ (2 ^ P.size) := by
  have h := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) P.gates
  simp only [List.length_singleton, Nat.add_sub_cancel_left] at h
  have hlt : P.gates.length < (evalRegs ([1] : List ℤ) P.gates).length := by simp
  rw [eval, h, List.getD_eq_getElem _ _ hlt]
  exact abs_evalRegs_le_aux P.gates P.valid P.gates.length hlt

/-- Natural-number form of the double-exponential magnitude bound. -/
theorem natAbs_eval_le (P : IntSLP) : P.eval.natAbs ≤ 2 ^ (2 ^ P.size) := by
  have h := P.abs_eval_le
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-! ### Modular Evaluation of `IntSLP` -/

/-- Evaluate `P.gates` modulo `m : ℕ` (returning `[1 % m]` followed by gate residues `< m`). -/
@[expose]
def evalModRegs (m : ℕ) (gates : List SLPGate) : List ℕ :=
  gates.foldl
    (fun vals g => vals ++ [g.op.evalMod m (vals.getD g.lhs 0) (vals.getD g.rhs 0)])
    [1 % m]

/-- Evaluate `P.eval` modulo `m : ℕ` (returning `0` when `m = 0`). -/
@[expose]
def evalMod (P : IntSLP) (m : ℕ) : ℕ :=
  (evalModRegs m P.gates).getLastD 0

private theorem evalModRegs_append_singleton (m : ℕ) (gs : List SLPGate) (g : SLPGate) :
    evalModRegs m (gs ++ [g]) =
      evalModRegs m gs ++ [g.op.evalMod m ((evalModRegs m gs).getD g.lhs 0)
        ((evalModRegs m gs).getD g.rhs 0)] := by
  simp [evalModRegs, List.foldl_append]

private theorem evalModRegs_cast {m : ℕ} (hm : 0 < m) (gates : List SLPGate) :
    (evalModRegs m gates).map (Nat.cast : ℕ → ZMod m) =
      (evalRegs ([1] : List ℤ) gates).map (Int.castRingHom (ZMod m)) := by
  rw [← evalRegs_map]
  induction gates using List.reverseRecOn with
  | nil => simp [evalModRegs]
  | append_singleton gs g ih =>
    rw [evalModRegs_append_singleton, List.map_append, List.map_singleton, ih,
      evalRegs_append_singleton]
    congr 2
    rw [SLPOp.evalMod_cast hm]
    have hlen : (evalModRegs m gs).length =
        (evalRegs (List.map (Int.castRingHom (ZMod m)) [1]) gs).length := by
      have := congrArg List.length ih
      simpa using this
    have hget : ∀ idx, ((evalModRegs m gs).getD idx 0 : ZMod m) =
        (evalRegs (List.map (Int.castRingHom (ZMod m)) [1]) gs).getD idx 0 := by
      intro idx
      by_cases hlt : idx < (evalModRegs m gs).length
      · rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (hlen ▸ hlt)]
        have hidx := congrArg (fun l => l[idx]?) ih
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (hlen ▸ hlt)] at hidx
        exact Option.some.inj hidx
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt),
          List.getD_eq_default _ _ (hlen ▸ Nat.le_of_not_lt hlt), Nat.cast_zero]
    rw [hget g.lhs, hget g.rhs]

/-- Every entry in `evalModRegs m gates` is strictly less than `m` (when `0 < m`). -/
private theorem evalModRegs_lt {m : ℕ} (hm : 0 < m) (gates : List SLPGate) :
    ∀ x ∈ evalModRegs m gates, x < m := by
  induction gates using List.reverseRecOn with
  | nil =>
    intro x hx
    simp only [evalModRegs, List.foldl_nil, List.mem_singleton] at hx
    subst hx
    exact Nat.mod_lt _ hm
  | append_singleton gs g ih =>
    intro x hx
    rw [evalModRegs_append_singleton, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact SLPOp.evalMod_lt hm _ _ _

private theorem evalModRegs_ne_nil (m : ℕ) (gates : List SLPGate) :
    evalModRegs m gates ≠ [] := by
  induction gates using List.reverseRecOn with
  | nil => simp [evalModRegs]
  | append_singleton gs g _ =>
    rw [evalModRegs_append_singleton]
    simp

/-- `P.evalMod m < m` whenever `0 < m`. -/
theorem evalMod_lt (P : IntSLP) {m : ℕ} (hm : 0 < m) : P.evalMod m < m := by
  unfold evalMod
  exact evalModRegs_lt hm P.gates _ (getLastD_mem_of_ne_nil (evalModRegs_ne_nil m P.gates) 0)

/-- `P.evalMod m` agrees with `P.eval` in `ZMod m` for `0 < m`. -/
theorem evalMod_cast (P : IntSLP) {m : ℕ} (hm : 0 < m) :
    (P.evalMod m : ZMod m) = (P.eval : ZMod m) := by
  have h := evalModRegs_cast hm P.gates
  unfold evalMod eval evalOutput
  have hlast := congrArg (fun l => l.getLastD (0 : ZMod m)) h
  have hL : ((evalModRegs m P.gates).map (Nat.cast : ℕ → ZMod m)).getLastD 0 =
      ((evalModRegs m P.gates).getLastD 0 : ZMod m) := by
    simpa only [Nat.cast_zero] using
      getLastD_map_eq (Nat.cast : ℕ → ZMod m) (evalModRegs m P.gates) 0
  have hR : ((evalRegs ([1] : List ℤ) P.gates).map (Int.castRingHom (ZMod m))).getLastD 0 =
      ((evalRegs ([1] : List ℤ) P.gates).getLastD 0 : ZMod m) := by
    simpa only [map_zero, Int.coe_castRingHom] using
      getLastD_map_eq (Int.castRingHom (ZMod m)) (evalRegs ([1] : List ℤ) P.gates) 0
  rw [hL, hR] at hlast
  exact hlast

/-- Congruence form: `(P.evalMod m : ℤ) ≡ P.eval [ZMOD m]` for `0 < m`. -/
theorem evalMod_modEq (P : IntSLP) {m : ℕ} (hm : 0 < m) :
    (P.evalMod m : ℤ) ≡ P.eval [ZMOD (m : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa using P.evalMod_cast hm

/-- `IntSLP.evalMod` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evalMod :
    ComputableInPolyTime (fun p : IntSLP × ℕ => p.1.evalMod p.2)
      (encPair encIntSLP encNat) encNat := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × SLPGate =>
        q.1.2 ++ [q.2.op.evalMod q.1.1 (q.1.2.getD q.2.lhs 0) (q.1.2.getD q.2.rhs 0)])
      (encPair (encPair encNat (encList encNat)) encSLPGate) (encList encNat) := by
    have hvals : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate => q.1.2)
        (encPair (encPair encNat (encList encNat)) encSLPGate) (encList encNat) := by fun_prop
    have hm : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate => q.1.1)
        (encPair (encPair encNat (encList encNat)) encSLPGate) encNat := by fun_prop
    have hop : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate => q.2.op)
        (encPair (encPair encNat (encList encNat)) encSLPGate) encSLPOp := by fun_prop
    have hlhs : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate => q.2.lhs)
        (encPair (encPair encNat (encList encNat)) encSLPGate) encNat := by fun_prop
    have hrhs : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate => q.2.rhs)
        (encPair (encPair encNat (encList encNat)) encSLPGate) encNat := by fun_prop
    have hgetL : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate => q.1.2.getD q.2.lhs 0)
        (encPair (encPair encNat (encList encNat)) encSLPGate) encNat :=
      ComputableInPolyTime.listGetD_binary 0 hvals hlhs
    have hgetR : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate => q.1.2.getD q.2.rhs 0)
        (encPair (encPair encNat (encList encNat)) encSLPGate) encNat :=
      ComputableInPolyTime.listGetD_binary 0 hvals hrhs
    have hnew : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate =>
          q.2.op.evalMod q.1.1 (q.1.2.getD q.2.lhs 0) (q.1.2.getD q.2.rhs 0))
        (encPair (encPair encNat (encList encNat)) encSLPGate) encNat :=
      computableInPolyTime_slpOp_evalMod.comp ((hm.prod hop).prod (hgetL.prod hgetR))
    have hsing : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × SLPGate =>
          [q.2.op.evalMod q.1.1 (q.1.2.getD q.2.lhs 0) (q.1.2.getD q.2.rhs 0)])
        (encPair (encPair encNat (encList encNat)) encSLPGate) (encList encNat) :=
      ComputableInPolyTime.cons' hnew (ComputableInPolyTime.const [])
    exact (ComputableInPolyTime.listAppend encNat).comp (hvals.prod hsing)
  have hinit : ComputableInPolyTime (fun p : IntSLP × ℕ => [1 % p.2])
      (encPair encIntSLP encNat) (encList encNat) := by
    have hmod : ComputableInPolyTime (fun p : IntSLP × ℕ => 1 % p.2)
        (encPair encIntSLP encNat) encNat :=
      (ComputableInPolyTime.const 1).binary_mod' (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.cons' hmod (ComputableInPolyTime.const [])
  have hpoly : PolyBounded (fun p : IntSLP × ℕ => (encPair encIntSLP encNat p).length)
      (fun p => (1 + (encPair encIntSLP encNat p).length) *
        (2 * ((encPair encIntSLP encNat p).length + 1) + 1)) :=
    ((PolyBounded.const 1).add PolyBounded.self).mul
      (((PolyBounded.const 2).mul (PolyBounded.self.add (PolyBounded.const 1))).add
        (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (par := fun p : IntSLP × ℕ => p.2)
    (list := fun p : IntSLP × ℕ => p.1.gates)
    (init := fun p : IntSLP × ℕ => [1 % p.2])
    (step := fun m vals g => vals ++ [g.op.evalMod m (vals.getD g.lhs 0) (vals.getD g.rhs 0)])
    (by fun_prop) (by fun_prop) hinit hstep
    (invariant := fun p consumed state =>
      state.length = 1 + consumed.length ∧
      ∀ v ∈ state, (encNat v).length ≤ (encNat p.2).length + 1)
    (fun p => by
      refine ⟨rfl, fun v hv => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      by_cases hm : p.2 = 0
      · rw [hm]; simp [encNat_apply]
      · have hle : 1 % p.2 ≤ p.2 := Nat.le_of_lt (Nat.mod_lt 1 (Nat.pos_of_ne_zero hm))
        have hs : (1 % p.2).size ≤ p.2.size := Nat.size_le_size hle
        simp only [encNat_apply, Nat.size_eq_bits_len] at hs ⊢
        omega)
    (fun p consumed state g _ ⟨hlen, hbd⟩ => by
      refine ⟨by simp [hlen]; omega, fun v hv => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hbd v hv
      · by_cases hm : p.2 = 0
        · rw [hm]
          simp [SLPOp.evalMod_zero, encNat_apply]
        · have hle : g.op.evalMod p.2 (state.getD g.lhs 0) (state.getD g.rhs 0) ≤ p.2 :=
            Nat.le_of_lt (SLPOp.evalMod_lt (Nat.pos_of_ne_zero hm) _ _ _)
          have hs := Nat.size_le_size hle
          simp only [encNat_apply, Nat.size_eq_bits_len] at hs ⊢
          omega)
    (size := fun p => (1 + (encPair encIntSLP encNat p).length) *
      (2 * ((encPair encIntSLP encNat p).length + 1) + 1))
    hpoly
    (fun p consumed state hpref ⟨hlen, hbd⟩ => by
      have hlen_le : state.length ≤ 1 + (encPair encIntSLP encNat p).length := by
        have h1 : consumed.length ≤ p.1.gates.length := hpref.length_le
        have h2 : p.1.gates.length ≤ (encIntSLP p.1).length :=
          SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) p.1.gates
        have h3 := length_le_encPair_left encIntSLP encNat p
        omega
      have hlen_m : (encNat p.2).length ≤ (encPair encIntSLP encNat p).length :=
        length_le_encPair_right encIntSLP encNat p
      have hle := length_encList_le encNat state (b := (encPair encIntSLP encNat p).length + 1)
        (fun v hv => (hbd v hv).trans (by omega))
      exact hle.trans (Nat.mul_le_mul_right _ hlen_le))
  have hregs : ComputableInPolyTime (fun p : IntSLP × ℕ => evalModRegs p.2 p.1.gates)
      (encPair encIntSLP encNat) (encList encNat) := hfold.1
  have hrev := (ComputableInPolyTime.listReverse encNat).comp hregs
  have hlast : ComputableInPolyTime (fun p : IntSLP × ℕ => (evalModRegs p.2 p.1.gates).getLastD 0)
      (encPair encIntSLP encNat) encNat := by
    have hhd := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hrev
    convert hhd using 1
    funext p
    exact (headD_reverse_eq_getLastD _ _).symm
  exact hlast

end IntSLP

/-! ### Univariate Polynomial Straight-Line Programs (`PolySLP`) -/

/-- A division-free straight-line program computing a univariate integer polynomial from
initial registers `b_0 = 1` and `b_1 = X`. -/
@[ext]
structure PolySLP where
  /-- Sequence of arithmetic gates `(b_2, ..., b_{s+1})`. -/
  gates : List SLPGate
  /-- Acyclicity invariant: gate `i` reads only from indices `< 2 + i`. -/
  valid : IsValidGates 2 gates
  deriving DecidableEq, Repr

namespace PolySLP

/-- Number of gates (size) of a univariate polynomial SLP. -/
@[expose]
def size (P : PolySLP) : ℕ := P.gates.length

/-- Gate-list length characterization of `PolySLP.size`. -/
theorem size_eq_length (P : PolySLP) : P.size = P.gates.length := by rfl

/-- Univariate integer polynomial computed by `P`. -/
@[expose]
noncomputable def eval (P : PolySLP) : Polynomial ℤ :=
  evalOutput [1, Polynomial.X] P.gates

/-- Output evaluation characterization of `PolySLP.eval`. -/
theorem eval_eq_evalOutput (P : PolySLP) :
    P.eval = evalOutput [1, Polynomial.X] P.gates := by rfl

/-- Evaluation of `P` at an arbitrary ring element `r : R`. -/
@[expose]
def evalAt {R : Type*} [Ring R] (P : PolySLP) (r : R) : R :=
  evalOutput [1, r] P.gates

/-- Output evaluation characterization of `PolySLP.evalAt`. -/
theorem evalAt_eq_evalOutput {R : Type*} [Ring R] (P : PolySLP) (r : R) :
    P.evalAt r = evalOutput [1, r] P.gates := by rfl

/-- Evaluating `P` at an integer `t` agrees with `Polynomial.eval t P.eval`. -/
theorem evalAt_eq_eval (P : PolySLP) (t : ℤ) : P.evalAt t = P.eval.eval t := by
  have h := evalOutput_map (Polynomial.evalRingHom t) [1, Polynomial.X] P.gates
  simpa [evalAt, eval] using h

/-- Evaluating `P` in any commutative ring `R` agrees with `Polynomial.aeval r P.eval`. -/
theorem evalAt_eq_aeval {R : Type*} [CommRing R] (P : PolySLP) (r : R) :
    P.evalAt r = Polynomial.aeval r P.eval := by
  have h := evalOutput_map (Polynomial.eval₂RingHom (Int.castRingHom R) r)
    [1, Polynomial.X] P.gates
  simpa [evalAt, eval, Polynomial.aeval_def] using h

/-- Identity SLP computing `X` (zero gates). -/
@[expose]
def varX : PolySLP := ⟨[], isValidGates_nil 2⟩

@[simp] theorem eval_varX : varX.eval = Polynomial.X := by
  simp [varX, eval, evalOutput, evalRegs]

@[simp] theorem size_varX : varX.size = 0 := by rfl
@[simp] theorem gates_varX : varX.gates = [] := by rfl

/-- Constant-1 polynomial SLP (one gate: `1 * 1`). -/
@[expose]
def one : PolySLP :=
  ⟨[⟨.mul, 0, 0⟩], isValidGates_append_singleton (isValidGates_nil 2) (by simp) (by simp)⟩

@[simp] theorem eval_one : one.eval = 1 := by
  simp [one, eval, evalOutput, evalRegs]

/-- Constant-0 polynomial SLP (one gate: `1 - 1`). -/
@[expose]
def zero : PolySLP :=
  ⟨[⟨.sub, 0, 0⟩], isValidGates_append_singleton (isValidGates_nil 2) (by simp) (by simp)⟩

@[simp] theorem eval_zero : zero.eval = 0 := by
  simp [zero, eval, evalOutput, evalRegs]

/-- Canonical binary encoding of `PolySLP`. -/
@[expose]
def encPolySLP : PolySLP ↪ List Bool :=
  ⟨fun P => encList encSLPGate P.gates, fun _ _ h =>
    PolySLP.ext ((encList encSLPGate).injective h)⟩

theorem encPolySLP_apply (P : PolySLP) : encPolySLP P = encList encSLPGate P.gates := by rfl

@[fun_prop]
theorem computableInPolyTime_gates :
    ComputableInPolyTime PolySLP.gates encPolySLP (encList encSLPGate) :=
  ComputableInPolyTime.of_eq fun P => (encPolySLP_apply P).symm

@[fun_prop]
theorem computableInPolyTime_size :
    ComputableInPolyTime PolySLP.size encPolySLP encUnary :=
  (ComputableInPolyTime.length encSLPGate).comp computableInPolyTime_gates

/-- Helper constructing a `PolySLP` from a gate list, falling back to `varX` when invalid. -/
@[expose]
def ofGates (gs : List SLPGate) : PolySLP :=
  if h : validGatesBool 2 gs = true then
    ⟨gs, (validGatesBool_eq_true_iff 2 gs).mp h⟩
  else varX

theorem ofGates_gates_of_valid {gs : List SLPGate} (h : IsValidGates 2 gs) :
    (ofGates gs).gates = gs := by
  have hv : validGatesBool 2 gs = true := (validGatesBool_eq_true_iff 2 gs).mpr h
  simp [ofGates, hv]

@[fun_prop]
theorem computableInPolyTime_ofGates :
    ComputableInPolyTime ofGates (encList encSLPGate) encPolySLP := by
  have hcond : ComputableInPolyTime (fun gs => validGatesBool 2 gs)
      (encList encSLPGate) encBool :=
    computableInPolyTime_validGatesBool.comp
      ((ComputableInPolyTime.const 2).prod ComputableInPolyTime.id')
  have hraw : ComputableInPolyTime
      (fun gs => if validGatesBool 2 gs = true then gs else [])
      (encList encSLPGate) (encList encSLPGate) :=
    ComputableInPolyTime.ite hcond ComputableInPolyTime.id' (ComputableInPolyTime.const [])
  have hcast : ComputableInPolyTime
      (fun gs => (ofGates gs).gates) (encList encSLPGate) (encList encSLPGate) := by
    convert hraw using 1
    funext gs
    unfold ofGates
    split_ifs <;> rfl
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hcast

/-- Total polynomial-time decoder for `encPolySLP`. -/
def decoderPolySLP : Decoder encPolySLP where
  decode w := ofGates ((Decoder.list decoderSLPGate).decode w)
  decode_enc P := by
    have hdec : (Decoder.list decoderSLPGate).decode (encPolySLP P) = P.gates :=
      (Decoder.list decoderSLPGate).decode_enc P.gates
    ext
    rw [hdec, ofGates_gates_of_valid P.valid]
  computable :=
    (computableInPolyTime_ofGates.comp
      (Decoder.list decoderSLPGate).computableInPolyTime).exists_degree

/-- Register-wise degree and `ℓ₁`-norm bounds for univariate polynomial SLPs. -/
private theorem degree_and_norm_evalRegs_aux (gates : List SLPGate)
    (hvalid : IsValidGates 2 gates) :
    ∀ k (hk : k < (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gates).length),
      (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gates)[k].natDegree ≤ 2 ^ (k - 1) ∧
      (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gates)[k].coeffNorm1 ≤
        2 ^ (2 ^ (k - 1)) := by
  induction gates using List.reverseRecOn with
  | nil =>
    intro k hk
    simp only [evalRegs_nil, List.length_cons, List.length_nil] at hk
    match k with
    | 0 => simp [Polynomial.coeffNorm1_one]
    | 1 => simp [Polynomial.coeffNorm1_X]
    | k + 2 => omega
  | append_singleton gs g ih =>
    have hgs : IsValidGates 2 gs := fun i hi => by
      have := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using this
    have hg : g.lhs < 2 + gs.length ∧ g.rhs < 2 + gs.length := by
      have := hvalid gs.length (by simp)
      simpa using this
    have ih' := ih hgs
    intro k hk
    simp only [evalRegs_append_singleton] at hk ⊢
    by_cases hlt : k < (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).length
    · rw [List.getElem_append_left hlt]
      exact ih' k hlt
    · have hlen : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).length = 2 + gs.length :=
        by simp
      have hk_eq : k = 2 + gs.length := by
        rw [List.length_append, List.length_singleton, hlen] at hk
        omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hsub : k - (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).length = 0 := by omega
      simp only [hsub, List.getElem_singleton]
      have hl_lt : g.lhs < (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).length := by
        omega
      have hr_lt : g.rhs < (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).length := by
        omega
      rw [List.getD_eq_getElem _ _ hl_lt, List.getD_eq_getElem _ _ hr_lt]
      set a := (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs)[g.lhs]
      set b := (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs)[g.rhs]
      have ha_deg : a.natDegree ≤ 2 ^ gs.length :=
        (ih' g.lhs hl_lt).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hb_deg : b.natDegree ≤ 2 ^ gs.length :=
        (ih' g.rhs hr_lt).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have ha_nrm : a.coeffNorm1 ≤ 2 ^ (2 ^ gs.length) :=
        (ih' g.lhs hl_lt).2.trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hb_nrm : b.coeffNorm1 ≤ 2 ^ (2 ^ gs.length) :=
        (ih' g.rhs hr_lt).2.trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hkm1 : k - 1 = gs.length + 1 := by omega
      have h2m : 2 ^ gs.length + 2 ^ gs.length = 2 ^ (k - 1) := by
        rw [hkm1, pow_succ, mul_two]
      have hpow2 : 2 ^ (2 ^ gs.length) * 2 ^ (2 ^ gs.length) = 2 ^ (2 ^ (k - 1)) := by
        rw [← pow_add, h2m]
      have htwo_le : 2 ≤ 2 ^ (2 ^ gs.length) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 ^ gs.length) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
      cases g.op with
      | add =>
        simp only [SLPOp.eval_add]
        refine ⟨?_, ?_⟩
        · exact (Polynomial.natDegree_add_le a b).trans
            (max_le ha_deg hb_deg |>.trans (by omega))
        · calc (a + b).coeffNorm1 ≤ a.coeffNorm1 + b.coeffNorm1 := Polynomial.coeffNorm1_add_le a b
            _ ≤ 2 ^ (2 ^ gs.length) + 2 ^ (2 ^ gs.length) := Nat.add_le_add ha_nrm hb_nrm
            _ ≤ 2 ^ (2 ^ gs.length) * 2 ^ (2 ^ gs.length) := by nlinarith
            _ = 2 ^ (2 ^ (k - 1)) := hpow2
      | sub =>
        simp only [SLPOp.eval_sub]
        refine ⟨?_, ?_⟩
        · exact (Polynomial.natDegree_sub_le a b).trans
            (max_le ha_deg hb_deg |>.trans (by omega))
        · calc (a - b).coeffNorm1 ≤ a.coeffNorm1 + b.coeffNorm1 := Polynomial.coeffNorm1_sub_le a b
            _ ≤ 2 ^ (2 ^ gs.length) + 2 ^ (2 ^ gs.length) := Nat.add_le_add ha_nrm hb_nrm
            _ ≤ 2 ^ (2 ^ gs.length) * 2 ^ (2 ^ gs.length) := by nlinarith
            _ = 2 ^ (2 ^ (k - 1)) := hpow2
      | mul =>
        simp only [SLPOp.eval_mul]
        refine ⟨?_, ?_⟩
        · exact (Polynomial.natDegree_mul_le (p := a) (q := b)).trans (by omega)
        · calc (a * b).coeffNorm1 ≤ a.coeffNorm1 * b.coeffNorm1 := Polynomial.coeffNorm1_mul_le a b
            _ ≤ 2 ^ (2 ^ gs.length) * 2 ^ (2 ^ gs.length) := Nat.mul_le_mul ha_nrm hb_nrm
            _ = 2 ^ (2 ^ (k - 1)) := hpow2

/-- Degree bound for a univariate polynomial SLP of size `s`: `deg(P.eval) ≤ 2 ^ s`. -/
theorem natDegree_eval_le (P : PolySLP) : P.eval.natDegree ≤ 2 ^ P.size := by
  have h := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
    (by simp) P.gates
  have hlt : 1 + P.gates.length <
      (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates).length := by simp
  rw [eval, h]
  have heq : ([1, Polynomial.X] : List (Polynomial ℤ)).length + P.gates.length - 1 =
      1 + P.gates.length := by simp
  rw [heq, List.getD_eq_getElem _ _ hlt]
  simpa [size] using (degree_and_norm_evalRegs_aux P.gates P.valid (1 + P.gates.length) hlt).1

/-- Coefficient `ℓ₁`-norm bound for a univariate polynomial SLP of size `s`:
`‖P.eval‖₁ ≤ 2 ^ (2 ^ s)`. -/
theorem coeffNorm1_eval_le (P : PolySLP) : P.eval.coeffNorm1 ≤ 2 ^ (2 ^ P.size) := by
  have h := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
    (by simp) P.gates
  have hlt : 1 + P.gates.length <
      (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates).length := by simp
  rw [eval, h]
  have heq : ([1, Polynomial.X] : List (Polynomial ℤ)).length + P.gates.length - 1 =
      1 + P.gates.length := by simp
  rw [heq, List.getD_eq_getElem _ _ hlt]
  simpa [size] using (degree_and_norm_evalRegs_aux P.gates P.valid (1 + P.gates.length) hlt).2

/-- Coefficient height bound: every coefficient of `P.eval` has `natAbs ≤ 2 ^ (2 ^ P.size)`. -/
theorem natAbs_coeff_eval_le (P : PolySLP) (n : ℕ) :
    (P.eval.coeff n).natAbs ≤ 2 ^ (2 ^ P.size) :=
  (Polynomial.natAbs_coeff_le_coeffNorm1 P.eval n).trans P.coeffNorm1_eval_le

end PolySLP

/-! ### Multivariate Polynomial Straight-Line Programs (`MvSLP`) -/

/-- A division-free straight-line program computing a multivariate integer polynomial in
`numVars` variables from initial registers `[1, X_0, ..., X_{numVars - 1}]`. -/
@[ext]
structure MvSLP where
  /-- Number of variables. -/
  numVars : ℕ
  /-- Sequence of arithmetic gates. -/
  gates : List SLPGate
  /-- Acyclicity invariant: gate `i` reads only from indices `< (numVars + 1) + i`. -/
  valid : IsValidGates (numVars + 1) gates
  deriving DecidableEq, Repr

namespace MvSLP

/-- Number of gates (size) of a multivariate polynomial SLP. -/
@[expose]
def size (P : MvSLP) : ℕ := P.gates.length

/-- Gate-list length characterization of `MvSLP.size`. -/
theorem size_eq_length (P : MvSLP) : P.size = P.gates.length := by rfl

/-- Initial register list `[1, X_0, ..., X_{n - 1}]` in `MvPolynomial (Fin n) ℤ`. -/
@[expose]
noncomputable def initRegs (n : ℕ) : List (MvPolynomial (Fin n) ℤ) :=
  1 :: (List.finRange n).map MvPolynomial.X

/-- Explicit list representation of `MvSLP.initRegs`. -/
theorem initRegs_eq (n : ℕ) :
    initRegs n = 1 :: (List.finRange n).map MvPolynomial.X := by rfl

@[simp]
theorem initRegs_ne_nil (n : ℕ) : initRegs n ≠ [] := by simp [initRegs]

@[simp]
theorem length_initRegs (n : ℕ) : (initRegs n).length = n + 1 := by
  simp [initRegs]

/-- Multivariate integer polynomial computed by `P`. -/
@[expose]
noncomputable def eval (P : MvSLP) : MvPolynomial (Fin P.numVars) ℤ :=
  evalOutput (initRegs P.numVars) P.gates

/-- Output evaluation characterization of `MvSLP.eval`. -/
theorem eval_eq_evalOutput (P : MvSLP) :
    P.eval = evalOutput (initRegs P.numVars) P.gates := by rfl

/-- Canonical binary encoding of `MvSLP` with `numVars` in unary and `gates` as a list. -/
@[expose]
def encMvSLP : MvSLP ↪ List Bool :=
  ⟨fun P => encPair encUnary (encList encSLPGate) (P.numVars, P.gates), fun _ _ h => by
    have h' := (encPair encUnary (encList encSLPGate)).injective h
    exact MvSLP.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

theorem encMvSLP_apply (P : MvSLP) :
    encMvSLP P = encPair encUnary (encList encSLPGate) (P.numVars, P.gates) := by rfl

@[fun_prop]
theorem computableInPolyTime_numVars :
    ComputableInPolyTime MvSLP.numVars encMvSLP encUnary :=
  (ComputableInPolyTime.fst encUnary (encList encSLPGate)).comp
    (ComputableInPolyTime.of_eq fun P => (encMvSLP_apply P).symm)

@[fun_prop]
theorem computableInPolyTime_gates :
    ComputableInPolyTime MvSLP.gates encMvSLP (encList encSLPGate) :=
  (ComputableInPolyTime.snd encUnary (encList encSLPGate)).comp
    (ComputableInPolyTime.of_eq fun P => (encMvSLP_apply P).symm)

end MvSLP

/-! ### Sum-of-Squares Predicates and Decision Problems -/

/-- `IsThreeSoS N` asserts that `N : ℤ` is a sum of three integer squares. -/
@[expose]
def IsThreeSoS (N : ℤ) : Prop :=
  ∃ a b c : ℤ, N = a ^ 2 + b ^ 2 + c ^ 2

/-- `IsTwoSoS N` asserts that `N : ℤ` is a sum of two integer squares. -/
@[expose]
def IsTwoSoS (N : ℤ) : Prop :=
  ∃ a b : ℤ, N = a ^ 2 + b ^ 2

/-- `IsSquareInt N` asserts that `N : ℤ` is the square of an integer. -/
@[expose]
def IsSquareInt (N : ℤ) : Prop :=
  ∃ a : ℤ, N = a ^ 2

/-- The `i`-th bit of the `n`-bit sign-magnitude binary representation of `N : ℤ`:
for `i < n`, the `i`-th bit of `|N|`; for `i = n`, the sign bit `N < 0`; otherwise `false`. -/
@[expose]
def intSignMagBit (N : ℤ) (n i : ℕ) : Bool :=
  if i < n then N.natAbs.testBit i else if i = n then decide (N < 0) else false

/-- For `i < n`, `intSignMagBit N n i` is the `i`-th bit of `N.natAbs`. -/
@[simp]
theorem intSignMagBit_lt {N : ℤ} {n i : ℕ} (hi : i < n) :
    intSignMagBit N n i = N.natAbs.testBit i := by
  simp [intSignMagBit, hi]

/-- `PosSLP`: decide whether an integer SLP evaluates to a strictly positive integer (`N > 0`). -/
@[expose]
def PosSLP : Set IntSLP := {P | 0 < P.eval}

/-- `EquSLP`: decide whether an integer SLP evaluates to zero (`N = 0`). -/
@[expose]
def EquSLP : Set IntSLP := {P | P.eval = 0}

/-- `BitSLP`: given `(P, n, i)` with `n, i` in binary, decide whether bit `i` of the
`n`-bit binary representation of `P.eval` is `1`. -/
@[expose]
def BitSLP : Set (IntSLP × ℕ × ℕ) := {q | intSignMagBit q.1.eval q.2.1 q.2.2 = true}

/-- `DegSLP`: given `(P, d)` with `d` in binary, decide whether `deg(P.eval) ≤ d`. -/
@[expose]
def DegSLP : Set (PolySLP × ℕ) := {q | q.1.eval.natDegree ≤ q.2}

/-- `OrdSLP`: given `(P, ℓ)` with `ℓ` in binary, decide whether `X ^ ℓ ∣ P.eval`
(i.e. `ord(P.eval) ≥ ℓ`, with `ord(0) = ∞`). -/
@[expose]
def OrdSLP : Set (PolySLP × ℕ) := {q | Polynomial.X ^ q.2 ∣ q.1.eval}

/-- `MDegSLP`: multivariate `DegSLP`, deciding `totalDegree(P.eval) ≤ d` for `d` in binary. -/
@[expose]
def MDegSLP : Set (MvSLP × ℕ) := {q | q.1.eval.totalDegree ≤ q.2}

/-- `ThreeSoSSLP`: decide whether `P.eval` is a sum of three integer squares. -/
@[expose]
def ThreeSoSSLP : Set IntSLP := {P | IsThreeSoS P.eval}

/-- `TwoSoSSLP`: decide whether `P.eval` is a sum of two integer squares. -/
@[expose]
def TwoSoSSLP : Set IntSLP := {P | IsTwoSoS P.eval}

/-- `Div2SLP`: given `(P, ℓ)` with `ℓ` in binary, decide whether `2 ^ ℓ ∣ |P.eval|`. -/
@[expose]
def Div2SLP : Set (IntSLP × ℕ) := {q | 2 ^ q.2 ∣ q.1.eval.natAbs}

/-- `PosPolySLP`: decide whether a univariate integer polynomial SLP is nonnegative on `ℝ`. -/
@[expose]
def PosPolySLP : Set PolySLP := {P | ∀ x : ℝ, 0 ≤ Polynomial.aeval x P.eval}

/-- `SqSLP`: decide whether an integer SLP computes a perfect square (`∃ a : ℤ, N = a ^ 2`). -/
@[expose]
def SqSLP : Set IntSLP := {P | IsSquareInt P.eval}

/-- `SqPolySLP`: decide whether a univariate integer polynomial SLP computes a square in `ℤ[X]`. -/
@[expose]
def SqPolySLP : Set PolySLP := {P | ∃ g : Polynomial ℤ, P.eval = g ^ 2}

/-- The Counting Hierarchy `CH = ⋃_{a : ℕ} CountingLevel a enc`. -/
@[expose]
def CH {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ a : ℕ, L ∈ CountingLevel a enc}

/-- Maximum prime gap `G_{q,r}(x)` among primes `p ≤ x` satisfying `p ≡ r [MOD q]`:
the supremum over consecutive primes `p₁ < p₂ ≤ x` in the arithmetic progression `r mod q`
of `p₂ - p₁`. -/
@[expose]
noncomputable def primeGapAP (q r x : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = r % q ∧ p₂ % q = r % q ∧
    p₁ < p₂ ∧ p₂ ≤ x ∧ (∀ p, p₁ < p → p < p₂ → p.Prime → p % q ≠ r % q) ∧ d = p₂ - p₁}

/-- Generalized Cramér Conjecture A (Kourbatov–Wolf 2018, Conjecture `conj:gencramconj`):
for every `q > r ≥ 1` with `gcd(q, r) = 1`, `G_{q,r}(x) = O(φ(q) (log x)^2)` as `x → ∞`. -/
@[expose]
def GeneralizedCramerConjectureA : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q → Nat.Coprime q r →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      (primeGapAP q r x : ℝ) ≤ C * (Nat.totient q : ℝ) * (Real.log (x : ℝ)) ^ 2

/-- Membership characterization of `PosSLP`. -/
theorem mem_PosSLP {P : IntSLP} : P ∈ PosSLP ↔ 0 < P.eval := Iff.rfl

/-- Membership characterization of `ThreeSoSSLP`. -/
theorem mem_ThreeSoSSLP {P : IntSLP} : P ∈ ThreeSoSSLP ↔ IsThreeSoS P.eval := Iff.rfl

/-- Membership characterization of `Div2SLP`. -/
theorem mem_Div2SLP {q : IntSLP × ℕ} : q ∈ Div2SLP ↔ 2 ^ q.2 ∣ q.1.eval.natAbs := Iff.rfl

/-- Membership characterization of `PosPolySLP`. -/
theorem mem_PosPolySLP {P : PolySLP} :
    P ∈ PosPolySLP ↔ ∀ x : ℝ, 0 ≤ Polynomial.aeval x P.eval := Iff.rfl

/-- Membership characterization of `SqSLP`. -/
theorem mem_SqSLP {P : IntSLP} : P ∈ SqSLP ↔ IsSquareInt P.eval := Iff.rfl

/-- Membership characterization of `SqPolySLP`. -/
theorem mem_SqPolySLP {P : PolySLP} :
    P ∈ SqPolySLP ↔ ∃ g : Polynomial ℤ, P.eval = g ^ 2 := Iff.rfl

/-- Any consecutive pair of primes in the arithmetic progression `r mod q` up to `x` gives a
lower bound on `primeGapAP q r x`. -/
theorem le_primeGapAP {q r x p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hm₁ : p₁ % q = r % q) (hm₂ : p₂ % q = r % q)
    (hlt : p₁ < p₂) (hle : p₂ ≤ x)
    (hno : ∀ p, p₁ < p → p < p₂ → p.Prime → p % q ≠ r % q) :
    p₂ - p₁ ≤ primeGapAP q r x := by
  unfold primeGapAP
  apply le_csSup
  · refine ⟨x, ?_⟩
    rintro d ⟨a, b, _, _, _, _, _, hb, _, rfl⟩
    omega
  · exact ⟨p₁, p₂, hp₁, hp₂, hm₁, hm₂, hlt, hle, hno, rfl⟩

end Papers.arxiv_2403_00115
