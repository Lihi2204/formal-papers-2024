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

public import Papers.arxiv_2403_00115.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Straight-Line Program Constructors

Polynomial-time algebraic combinators for integer SLPs (`IntSLP`) and univariate polynomial SLPs
(`PolySLP`), used throughout the reductions of *PosSLP and Sum of Squares* (`arXiv:2403.00115`):

- Binary operations `IntSLP.combine`, `IntSLP.add`, `IntSLP.sub`, `IntSLP.mul`, `IntSLP.sq`,
  `IntSLP.neg`.
- Binary-to-SLP constant compilers `IntSLP.ofNatBinary`, `IntSLP.ofIntBinary`, and power-of-two
  compilers `IntSLP.powTwo` (`e ↦ 2^e` for binary `e`) and `IntSLP.powTwoPow`
  (`k ↦ 2^(2^k)` for unary `k`).
- Polynomial SLP combinators `PolySLP.combine`, `PolySLP.add`, `PolySLP.sub`, `PolySLP.mul`,
  `PolySLP.sq`, `PolySLP.mulX`, `PolySLP.ofIntSLP`, and substitution `PolySLP.substIntSLP`.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoding-Length Bounds and Gate-Shifting Helpers -/

/-- Upper bound on the encoded length of an `SLPGate` in terms of an upper bound on its operand
indices. -/
theorem length_encSLPGate_le (g : SLPGate) {B : ℕ} (hl : g.lhs ≤ B) (hr : g.rhs ≤ B) :
    (encSLPGate g).length ≤ 8 * B + 40 := by
  have hop : (encSLPOp g.op).length ≤ 10 := by
    cases g.op <;> decide
  have h1 : (encNat g.lhs).length ≤ B := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_self _).trans hl
  have h2 : (encNat g.rhs).length ≤ B := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_self _).trans hr
  rw [encSLPGate_apply]
  enc_len

@[fun_prop]
theorem computableInPolyTime_shiftNonzero :
    ComputableInPolyTime (fun p : ℕ × SLPGate => p.2.shiftNonzero p.1)
      (encPair encNat encSLPGate) encSLPGate := by
  have hoff : ComputableInPolyTime (fun p : ℕ × SLPGate => p.1)
      (encPair encNat encSLPGate) encNat := by fun_prop
  have hop : ComputableInPolyTime (fun p : ℕ × SLPGate => p.2.op)
      (encPair encNat encSLPGate) encSLPOp := by fun_prop
  have hlhs : ComputableInPolyTime (fun p : ℕ × SLPGate => p.2.lhs)
      (encPair encNat encSLPGate) encNat := by fun_prop
  have hrhs : ComputableInPolyTime (fun p : ℕ × SLPGate => p.2.rhs)
      (encPair encNat encSLPGate) encNat := by fun_prop
  have hlhs' : ComputableInPolyTime
      (fun p : ℕ × SLPGate => if p.2.lhs = 0 then 0 else p.2.lhs + p.1)
      (encPair encNat encSLPGate) encNat := by
    have hcond : ComputableInPolyTime (fun p : ℕ × SLPGate => decide (p.2.lhs = 0))
        (encPair encNat encSLPGate) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hlhs)).of_enc_eq
        fun p => congrArg encBool (by
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not]
          omega)
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0) (hlhs.binary_add' hoff)
  have hrhs' : ComputableInPolyTime
      (fun p : ℕ × SLPGate => if p.2.rhs = 0 then 0 else p.2.rhs + p.1)
      (encPair encNat encSLPGate) encNat := by
    have hcond : ComputableInPolyTime (fun p : ℕ × SLPGate => decide (p.2.rhs = 0))
        (encPair encNat encSLPGate) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hrhs)).of_enc_eq
        fun p => congrArg encBool (by
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not]
          omega)
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0) (hrhs.binary_add' hoff)
  exact computableInPolyTime_slpGate_mk hop hlhs' hrhs'

/-! ### Integer SLP Combinators -/

namespace IntSLP

/-- Combine two `IntSLP`s with a binary ring operation `op`. -/
def combine (op : SLPOp) (P Q : IntSLP) : IntSLP :=
  let outQ := if Q.gates.length = 0 then 0 else P.gates.length + Q.gates.length
  let gs := P.gates ++ Q.gates.map (SLPGate.shiftNonzero P.gates.length)
  ⟨gs ++ [⟨op, P.gates.length, outQ⟩], by
    refine isValidGates_append_singleton (isValidGates_append_shiftNonzero P.valid Q.valid) ?_ ?_
    · simp [gs]; omega
    · simp only [gs, outQ, List.length_append, List.length_map]
      split_ifs <;> omega⟩

/-- `combine op P Q` evaluates to `op.eval P.eval Q.eval`. -/
@[simp]
theorem eval_combine (op : SLPOp) (P Q : IntSLP) :
    (combine op P Q).eval = op.eval P.eval Q.eval := by
  unfold combine eval
  simp only [evalOutput_append_singleton]
  set gs₂ := Q.gates.map (SLPGate.shiftNonzero P.gates.length)
  have hregs : evalRegs ([1] : List ℤ) (P.gates ++ gs₂) =
      evalRegs ([1] : List ℤ) P.gates ++ (evalRegs ([1] : List ℤ) Q.gates).tail := by
    rw [evalRegs_append]
    exact evalRegs_append_shiftNonzero (1 : ℤ) P.gates Q.gates Q.valid
  have hleft : (evalRegs ([1] : List ℤ) (P.gates ++ gs₂)).getD P.gates.length 0 = P.eval := by
    rw [getD_evalRegs_append_left [1] P.gates gs₂ (by simp)]
    have h := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) P.gates
    simpa [eval] using h.symm
  have hright : (evalRegs ([1] : List ℤ) (P.gates ++ gs₂)).getD
      (if Q.gates.length = 0 then 0 else P.gates.length + Q.gates.length) 0 = Q.eval := by
    rw [hregs]
    by_cases hq : Q.gates.length = 0
    · have hnil : Q.gates = [] := List.eq_nil_of_length_eq_zero hq
      simp only [hnil, List.length_nil, ↓reduceIte, eval_eq_evalOutput, evalOutput_nil,
        List.getLastD_cons, List.getLastD_nil]
      have h0 := getD_evalRegs_append_left ([1] : List ℤ) [] P.gates (j := 0) (by simp)
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_append, length_evalRegs]; simp),
        List.getElem_append_left (by rw [length_evalRegs]; simp),
        ← List.getD_eq_getElem _ 0 (by rw [length_evalRegs]; simp)]
      simpa using h0
    · simp only [hq, ↓reduceIte]
      have hlenP : (evalRegs ([1] : List ℤ) P.gates).length = 1 + P.gates.length := by simp
      have hlenQ : (evalRegs ([1] : List ℤ) Q.gates).length = 1 + Q.gates.length := by simp
      have hlenT : (evalRegs ([1] : List ℤ) Q.gates).tail.length = Q.gates.length := by
        simp [hlenQ]
      have hidx_lt : P.gates.length + Q.gates.length <
          (evalRegs ([1] : List ℤ) P.gates ++ (evalRegs ([1] : List ℤ) Q.gates).tail).length := by
        rw [List.length_append, hlenP, hlenT]; omega
      rw [List.getD_eq_getElem _ _ hidx_lt,
        List.getElem_append_right (by rw [hlenP]; omega)]
      have hsub : P.gates.length + Q.gates.length - (evalRegs ([1] : List ℤ) P.gates).length =
          Q.gates.length - 1 := by rw [hlenP]; omega
      simp only [hsub]
      have hQ := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) Q.gates
      simp only [List.length_singleton, Nat.add_sub_cancel_left] at hQ
      rw [eval, hQ, List.getD_eq_getElem _ _ (by rw [hlenQ]; omega), List.getElem_tail _]
      congr 1; omega
  rw [hleft, hright]
  rfl

@[simp]
theorem size_combine (op : SLPOp) (P Q : IntSLP) :
    (combine op P Q).size = P.size + Q.size + 1 := by
  simp [combine, size]; omega

@[fun_prop]
theorem computableInPolyTime_combine (op : SLPOp) :
    ComputableInPolyTime (fun p : IntSLP × IntSLP => combine op p.1 p.2)
      (encPair encIntSLP encIntSLP) encIntSLP := by
  have hP : ComputableInPolyTime (fun p : IntSLP × IntSLP => p.1.gates)
      (encPair encIntSLP encIntSLP) (encList encSLPGate) := by fun_prop
  have hQ : ComputableInPolyTime (fun p : IntSLP × IntSLP => p.2.gates)
      (encPair encIntSLP encIntSLP) (encList encSLPGate) := by fun_prop
  have hlenP : ComputableInPolyTime (fun p : IntSLP × IntSLP => p.1.gates.length)
      (encPair encIntSLP encIntSLP) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encSLPGate).comp hP)
  have hlenQ : ComputableInPolyTime (fun p : IntSLP × IntSLP => p.2.gates.length)
      (encPair encIntSLP encIntSLP) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encSLPGate).comp hQ)
  have hmapped : ComputableInPolyTime
      (fun p : IntSLP × IntSLP => p.2.gates.map (SLPGate.shiftNonzero p.1.gates.length))
      (encPair encIntSLP encIntSLP) (encList encSLPGate) :=
    ComputableInPolyTime.mapWith computableInPolyTime_shiftNonzero hlenP hQ
  have hgs : ComputableInPolyTime
      (fun p : IntSLP × IntSLP =>
        p.1.gates ++ p.2.gates.map (SLPGate.shiftNonzero p.1.gates.length))
      (encPair encIntSLP encIntSLP) (encList encSLPGate) :=
    (ComputableInPolyTime.listAppend encSLPGate).comp (hP.prod hmapped)
  have houtQ : ComputableInPolyTime
      (fun p : IntSLP × IntSLP =>
        if p.2.gates.length = 0 then 0 else p.1.gates.length + p.2.gates.length)
      (encPair encIntSLP encIntSLP) encNat := by
    have hcond : ComputableInPolyTime (fun p : IntSLP × IntSLP => decide (p.2.gates.length = 0))
        (encPair encIntSLP encIntSLP) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hlenQ)).of_enc_eq
        fun p => congrArg encBool (by
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not]
          omega)
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0) (hlenP.binary_add' hlenQ)
  have hlast : ComputableInPolyTime
      (fun p : IntSLP × IntSLP =>
        [SLPGate.mk op p.1.gates.length
          (if p.2.gates.length = 0 then 0 else p.1.gates.length + p.2.gates.length)])
      (encPair encIntSLP encIntSLP) (encList encSLPGate) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const op) hlenP houtQ)
      (ComputableInPolyTime.const [])
  have hall : ComputableInPolyTime (fun p : IntSLP × IntSLP => (combine op p.1 p.2).gates)
      (encPair encIntSLP encIntSLP) (encList encSLPGate) :=
    (ComputableInPolyTime.listAppend encSLPGate).comp (hgs.prod hlast)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

/-- Addition of two integer SLPs. -/
def add (P Q : IntSLP) : IntSLP := combine .add P Q

/-- Subtraction of two integer SLPs. -/
def sub (P Q : IntSLP) : IntSLP := combine .sub P Q

/-- Multiplication of two integer SLPs. -/
def mul (P Q : IntSLP) : IntSLP := combine .mul P Q

@[simp] theorem eval_add (P Q : IntSLP) : (add P Q).eval = P.eval + Q.eval := eval_combine .add P Q
@[simp] theorem eval_sub (P Q : IntSLP) : (sub P Q).eval = P.eval - Q.eval := eval_combine .sub P Q
@[simp] theorem eval_mul (P Q : IntSLP) : (mul P Q).eval = P.eval * Q.eval := eval_combine .mul P Q

@[fun_prop]
theorem computableInPolyTime_add :
    ComputableInPolyTime (fun p : IntSLP × IntSLP => add p.1 p.2)
      (encPair encIntSLP encIntSLP) encIntSLP :=
  computableInPolyTime_combine .add

@[fun_prop]
theorem computableInPolyTime_sub :
    ComputableInPolyTime (fun p : IntSLP × IntSLP => sub p.1 p.2)
      (encPair encIntSLP encIntSLP) encIntSLP :=
  computableInPolyTime_combine .sub

@[fun_prop]
theorem computableInPolyTime_mul :
    ComputableInPolyTime (fun p : IntSLP × IntSLP => mul p.1 p.2)
      (encPair encIntSLP encIntSLP) encIntSLP :=
  computableInPolyTime_combine .mul

/-- Squaring an integer SLP in a single extra gate. -/
def sq (P : IntSLP) : IntSLP :=
  ⟨P.gates ++ [⟨.mul, P.gates.length, P.gates.length⟩],
    isValidGates_append_singleton P.valid (by simp) (by simp)⟩

@[simp]
theorem eval_sq (P : IntSLP) : P.sq.eval = P.eval ^ 2 := by
  unfold sq eval
  rw [evalOutput_append_singleton, SLPOp.eval_mul, _root_.sq]
  have h := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) P.gates
  simp only [List.length_singleton, Nat.add_sub_cancel_left] at h
  rw [← h]

@[simp]
theorem size_sq (P : IntSLP) : P.sq.size = P.size + 1 := by
  simp [sq, size]

@[fun_prop]
theorem computableInPolyTime_sq :
    ComputableInPolyTime IntSLP.sq encIntSLP encIntSLP := by
  have hgs : ComputableInPolyTime IntSLP.gates encIntSLP (encList encSLPGate) := by fun_prop
  have hlen : ComputableInPolyTime (fun P : IntSLP => P.gates.length) encIntSLP encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encSLPGate).comp hgs)
  have hsing : ComputableInPolyTime
      (fun P : IntSLP => [SLPGate.mk .mul P.gates.length P.gates.length])
      encIntSLP (encList encSLPGate) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hlen hlen)
      (ComputableInPolyTime.const [])
  have hall : ComputableInPolyTime (fun P : IntSLP => P.sq.gates) encIntSLP (encList encSLPGate) :=
    (ComputableInPolyTime.listAppend encSLPGate).comp (hgs.prod hsing)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

/-- Negating an integer SLP (`0 - P`). -/
def neg (P : IntSLP) : IntSLP := sub zero P

@[simp]
theorem eval_neg (P : IntSLP) : P.neg.eval = -P.eval := by
  simp [neg]

@[fun_prop]
theorem computableInPolyTime_neg :
    ComputableInPolyTime IntSLP.neg encIntSLP encIntSLP :=
  computableInPolyTime_sub.comp
    ((ComputableInPolyTime.const zero).prod ComputableInPolyTime.id')

/-! #### Binary Constant Compiler (`ofNatBinary`, `ofIntBinary`) -/

/-- One MSB-first Horner doubling step for `ofNatBinary`. -/
def ofNatBinaryStep (gs : List SLPGate) (b : Bool) : List SLPGate :=
  if b then
    gs ++ [⟨.add, gs.length, gs.length⟩, ⟨.add, gs.length + 1, 0⟩]
  else
    gs ++ [⟨.add, gs.length, gs.length⟩]

/-- Gate list computing a natural number `n` given in binary via MSB-first Horner's rule. -/
def ofNatBinaryGates (n : ℕ) : List SLPGate :=
  n.bits.reverse.foldl ofNatBinaryStep [⟨.sub, 0, 0⟩]

private theorem ofNatBinaryStep_valid {gs : List SLPGate} (h : IsValidGates 1 gs) (b : Bool) :
    IsValidGates 1 (ofNatBinaryStep gs b) := by
  unfold ofNatBinaryStep
  cases b with
  | false =>
    exact isValidGates_append_singleton h (by simp) (by simp)
  | true =>
    have h1 := isValidGates_append_singleton h (g := ⟨.add, gs.length, gs.length⟩) (by simp)
      (by simp)
    have h2 := isValidGates_append_singleton h1 (g := ⟨.add, gs.length + 1, 0⟩) (by simp)
      (by simp)
    simpa [List.append_assoc] using h2

private theorem ofNatBinaryStep_eval (gs : List SLPGate) (b : Bool) :
    evalOutput ([1] : List ℤ) (ofNatBinaryStep gs b) =
      2 * evalOutput ([1] : List ℤ) gs + (b.toNat : ℤ) := by
  have hlast := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) gs
  simp only [List.length_singleton, Nat.add_sub_cancel_left] at hlast
  unfold ofNatBinaryStep
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalOutput_append_singleton, SLPOp.eval_add, ← hlast]
    simp; ring
  | true =>
    simp only [↓reduceIte]
    have hrew : gs ++ [⟨.add, gs.length, gs.length⟩, ⟨.add, gs.length + 1, 0⟩] =
        (gs ++ [⟨.add, gs.length, gs.length⟩]) ++ [⟨.add, gs.length + 1, 0⟩] := by simp
    rw [hrew, evalOutput_append_singleton, SLPOp.eval_add]
    have h1 := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp)
      (gs ++ [⟨.add, gs.length, gs.length⟩])
    simp only [List.length_singleton, List.length_append, Nat.add_sub_cancel_left] at h1
    have h0 := getD_evalRegs_append_left ([1] : List ℤ) [] (gs ++ [⟨.add, gs.length, gs.length⟩])
      (j := 0) (by simp)
    rw [← h1, evalOutput_append_singleton, SLPOp.eval_add, ← hlast]
    have h0' : (evalRegs ([1] : List ℤ) (gs ++ [⟨.add, gs.length, gs.length⟩])).getD 0 0 = 1 := by
      simpa using h0
    rw [h0']
    simp; ring

private theorem foldl_ofNatBinaryStep (bs : List Bool) (gs : List SLPGate)
    (hvalid : IsValidGates 1 gs) :
    IsValidGates 1 (bs.foldl ofNatBinaryStep gs) ∧
      evalOutput ([1] : List ℤ) (bs.foldl ofNatBinaryStep gs) =
        (bs.foldl (fun acc b => 2 * acc + (b.toNat : ℤ)) (evalOutput ([1] : List ℤ) gs)) := by
  induction bs generalizing gs with
  | nil => exact ⟨hvalid, rfl⟩
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have hv' := ofNatBinaryStep_valid hvalid b
    obtain ⟨hv, hev⟩ := ih (ofNatBinaryStep gs b) hv'
    rw [ofNatBinaryStep_eval] at hev
    exact ⟨hv, hev⟩

private theorem foldl_horner_bits_reverse (n : ℕ) :
    n.bits.reverse.foldl (fun acc (b : Bool) => 2 * acc + (b.toNat : ℤ)) 0 = (n : ℤ) := by
  have hcast : ∀ (bs : List Bool) (acc : ℕ),
      bs.foldl (fun (a : ℤ) (b : Bool) => 2 * a + (b.toNat : ℤ)) (acc : ℤ) =
        ((bs.foldl (fun (a : ℕ) (b : Bool) => 2 * a + b.toNat) acc : ℕ) : ℤ) := by
    intro bs
    induction bs with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hstep : 2 * (acc : ℤ) + (b.toNat : ℤ) = ((2 * acc + b.toNat : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hstep, ih]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hcast]
  exact_mod_cast Cslib.BitString.binaryValue_reverse_bits n

/-- Construct an `IntSLP` computing a binary natural number `n` in `≤ 2 * n.size + 1` gates. -/
def ofNatBinary (n : ℕ) : IntSLP :=
  ⟨ofNatBinaryGates n,
    (foldl_ofNatBinaryStep n.bits.reverse [⟨.sub, 0, 0⟩] zero.valid).1⟩

@[simp]
theorem eval_ofNatBinary (n : ℕ) : (ofNatBinary n).eval = (n : ℤ) := by
  unfold ofNatBinary eval ofNatBinaryGates
  rw [(foldl_ofNatBinaryStep n.bits.reverse [⟨.sub, 0, 0⟩] zero.valid).2]
  have h0 : evalOutput ([1] : List ℤ) [⟨.sub, 0, 0⟩] = 0 := eval_zero
  rw [h0]
  exact foldl_horner_bits_reverse n

theorem size_ofNatBinary_le (n : ℕ) : (ofNatBinary n).size ≤ 2 * n.size + 1 := by
  have hstep : ∀ (bs : List Bool) (gs : List SLPGate),
      (bs.foldl ofNatBinaryStep gs).length ≤ gs.length + 2 * bs.length := by
    intro bs
    induction bs with
    | nil => intro gs; simp
    | cons b bs ih =>
      intro gs
      simp only [List.foldl_cons, List.length_cons]
      have hlen : (ofNatBinaryStep gs b).length ≤ gs.length + 2 := by
        unfold ofNatBinaryStep; cases b <;> simp
      exact (ih _).trans (by omega)
  have h := hstep n.bits.reverse [⟨.sub, 0, 0⟩]
  simp only [List.length_reverse, List.length_singleton, Nat.size_eq_bits_len] at h
  change (ofNatBinaryGates n).length ≤ 2 * n.size + 1
  unfold ofNatBinaryGates
  omega

@[fun_prop]
theorem computableInPolyTime_ofNatBinary :
    ComputableInPolyTime ofNatBinary encNat encIntSLP := by
  have hstep : ComputableInPolyTime (fun p : List SLPGate × Bool => ofNatBinaryStep p.1 p.2)
      (encPair (encList encSLPGate) encBool) (encList encSLPGate) := by
    have hgs : ComputableInPolyTime (fun p : List SLPGate × Bool => p.1)
        (encPair (encList encSLPGate) encBool) (encList encSLPGate) := by fun_prop
    have hb : ComputableInPolyTime (fun p : List SLPGate × Bool => p.2)
        (encPair (encList encSLPGate) encBool) encBool := by fun_prop
    have hlen : ComputableInPolyTime (fun p : List SLPGate × Bool => p.1.length)
        (encPair (encList encSLPGate) encBool) encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length encSLPGate).comp hgs)
    have hlen1 : ComputableInPolyTime (fun p : List SLPGate × Bool => p.1.length + 1)
        (encPair (encList encSLPGate) encBool) encNat :=
      hlen.binary_add' (ComputableInPolyTime.const 1)
    have hg1 : ComputableInPolyTime
        (fun p : List SLPGate × Bool => SLPGate.mk .add p.1.length p.1.length)
        (encPair (encList encSLPGate) encBool) encSLPGate :=
      computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.add) hlen hlen
    have hg2 : ComputableInPolyTime
        (fun p : List SLPGate × Bool => SLPGate.mk .add (p.1.length + 1) 0)
        (encPair (encList encSLPGate) encBool) encSLPGate :=
      computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.add) hlen1
        (ComputableInPolyTime.const 0)
    have htrue : ComputableInPolyTime
        (fun p : List SLPGate × Bool =>
          p.1 ++ [SLPGate.mk .add p.1.length p.1.length, SLPGate.mk .add (p.1.length + 1) 0])
        (encPair (encList encSLPGate) encBool) (encList encSLPGate) :=
      (ComputableInPolyTime.listAppend encSLPGate).comp
        (hgs.prod (ComputableInPolyTime.cons' hg1
          (ComputableInPolyTime.cons' hg2 (ComputableInPolyTime.const []))))
    have hfalse : ComputableInPolyTime
        (fun p : List SLPGate × Bool => p.1 ++ [SLPGate.mk .add p.1.length p.1.length])
        (encPair (encList encSLPGate) encBool) (encList encSLPGate) :=
      (ComputableInPolyTime.listAppend encSLPGate).comp
        (hgs.prod (ComputableInPolyTime.cons' hg1 (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.ite hb htrue hfalse
  have hrev : ComputableInPolyTime (fun n : ℕ => n.bits.reverse) encNat encBits :=
    ComputableInPolyTime.bitsReverse.comp ComputableInPolyTime.natBits
  have hpoly : PolyBounded (fun n : ℕ => (encNat n).length)
      (fun n => (2 * (encNat n).length + 1) * (2 * (8 * (2 * (encNat n).length + 2) + 40) + 1)) :=
    (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul
        (((PolyBounded.const 8).mul
          (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 2))).add
          (PolyBounded.const 40))).add (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldl_spec
    (encA := encBool) (encL := encBits) (encB := encList encSLPGate)
    (list := fun n : ℕ => n.bits.reverse)
    (init := fun _ => [SLPGate.mk .sub 0 0])
    (step := ofNatBinaryStep)
    hrev (ComputableInPolyTime.const [SLPGate.mk .sub 0 0]) hstep
    (invariant := fun _ consumed state =>
      state.length ≤ 2 * consumed.length + 1 ∧
      ∀ g ∈ state, g.lhs ≤ 2 * consumed.length + 2 ∧ g.rhs ≤ 2 * consumed.length + 2)
    (fun _ => ⟨by simp, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; simp⟩)
    (fun _ consumed state b _ ⟨hlen, hbd⟩ => by
      unfold ofNatBinaryStep
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp; omega, fun g hg => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · have := hbd g hg; simp only [List.length_append, List.length_singleton]; omega
        · simp; omega
      | true =>
        simp only [↓reduceIte]
        refine ⟨by simp; omega, fun g hg => ?_⟩
        rw [List.mem_append, List.mem_cons, List.mem_singleton] at hg
        rcases hg with hg | rfl | rfl
        · have := hbd g hg; simp only [List.length_append, List.length_singleton]; omega
        · simp; omega
        · simp; omega)
    (size := fun n => (2 * (encNat n).length + 1) *
      (2 * (8 * (2 * (encNat n).length + 2) + 40) + 1))
    hpoly
    (fun n consumed state hpref ⟨hlen, hbd⟩ => by
      have hc : consumed.length ≤ (encNat n).length := by
        have := hpref.length_le
        simpa [encNat_apply] using this
      have hle := length_encList_le encSLPGate state
        (b := 8 * (2 * (encNat n).length + 2) + 40) (fun g hg => by
          have ⟨h1, h2⟩ := hbd g hg
          exact length_encSLPGate_le g (by omega) (by omega))
      exact hle.trans (Nat.mul_le_mul_right _ (by omega)))
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hfold.1

/-- Construct an `IntSLP` computing a binary integer `z : ℤ`. -/
def ofIntBinary (z : ℤ) : IntSLP :=
  if z < 0 then neg (ofNatBinary z.natAbs) else ofNatBinary z.natAbs

@[simp]
theorem eval_ofIntBinary (z : ℤ) : (ofIntBinary z).eval = z := by
  unfold ofIntBinary
  split_ifs with h
  · simp [abs_of_neg h]
  · simp [abs_of_nonneg (not_lt.mp h)]

@[fun_prop]
theorem computableInPolyTime_ofIntBinary :
    ComputableInPolyTime ofIntBinary encIntBin encIntSLP := by
  have h := ComputableInPolyTime.ite ComputableInPolyTime.intBin_isNeg
    (computableInPolyTime_neg.comp
      (computableInPolyTime_ofNatBinary.comp ComputableInPolyTime.intBin_natAbs))
    (computableInPolyTime_ofNatBinary.comp ComputableInPolyTime.intBin_natAbs)
  convert h using 1
  funext z
  simp [ofIntBinary, decide_eq_true_eq]

/-! #### Power-of-Two Compilers (`powTwoPow`, `powTwo`) -/

/-- Gate list computing `2 ^ (2 ^ k)` by `k` iterated squarings starting from `1 + 1 = 2`. -/
def powTwoPowGates (k : ℕ) : List SLPGate :=
  ⟨.add, 0, 0⟩ :: (List.range k).map (fun i => ⟨.mul, i + 1, i + 1⟩)

private theorem powTwoPowGates_succ (k : ℕ) :
    powTwoPowGates (k + 1) = powTwoPowGates k ++ [⟨.mul, k + 1, k + 1⟩] := by
  simp [powTwoPowGates, List.range_succ]

private theorem powTwoPowGates_spec (k : ℕ) :
    IsValidGates 1 (powTwoPowGates k) ∧
      (powTwoPowGates k).length = k + 1 ∧
      evalOutput ([1] : List ℤ) (powTwoPowGates k) = (2 : ℤ) ^ (2 ^ k) := by
  induction k with
  | zero =>
    refine ⟨isValidGates_append_singleton (isValidGates_nil 1) (by simp) (by simp), rfl, ?_⟩
    simp [powTwoPowGates, evalOutput_eq_getLastD, evalRegs_cons]
  | succ k ih =>
    obtain ⟨hv, hlen, hev⟩ := ih
    rw [powTwoPowGates_succ]
    refine ⟨isValidGates_append_singleton hv (by simp [hlen]) (by simp [hlen]),
      by simp [hlen], ?_⟩
    rw [evalOutput_append_singleton, SLPOp.eval_mul]
    have hlast := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) (powTwoPowGates k)
    simp only [List.length_singleton, Nat.add_sub_cancel_left, hlen] at hlast
    rw [← hlast, hev, ← pow_add, pow_succ, mul_two]

/-- Construct an `IntSLP` computing `2 ^ (2 ^ k)` in `k + 1` gates (with `k` in unary). -/
def powTwoPow (k : ℕ) : IntSLP :=
  ⟨powTwoPowGates k, (powTwoPowGates_spec k).1⟩

@[simp]
theorem eval_powTwoPow (k : ℕ) : (powTwoPow k).eval = (2 : ℤ) ^ (2 ^ k) :=
  (powTwoPowGates_spec k).2.2

@[simp]
theorem size_powTwoPow (k : ℕ) : (powTwoPow k).size = k + 1 :=
  (powTwoPowGates_spec k).2.1

@[fun_prop]
theorem computableInPolyTime_powTwoPow :
    ComputableInPolyTime powTwoPow encUnary encIntSLP := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  have hmap : ComputableInPolyTime
      (fun k : ℕ => (List.range k).map (fun i => SLPGate.mk .mul (i + 1) (i + 1)))
      encUnary (encList encSLPGate) := by
    have hgate : ComputableInPolyTime (fun i : ℕ => SLPGate.mk .mul (i + 1) (i + 1))
        encUnary encSLPGate := by
      have hi : ComputableInPolyTime (fun i : ℕ => i + 1) encUnary encNat :=
        (ComputableInPolyTime.unary_to_binary).binary_add' (ComputableInPolyTime.const 1)
      exact computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hi hi
    exact (ComputableInPolyTime.map hgate).comp hrange
  have hall : ComputableInPolyTime (fun k : ℕ => (powTwoPow k).gates)
      encUnary (encList encSLPGate) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const (SLPGate.mk .add 0 0)) hmap
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

/-- One MSB-first repeated-squaring step for `powTwo` (register `1` holds `2`). -/
def powTwoStep (gs : List SLPGate) (b : Bool) : List SLPGate :=
  if b then
    gs ++ [⟨.mul, gs.length, gs.length⟩, ⟨.mul, gs.length + 1, 1⟩]
  else
    gs ++ [⟨.mul, gs.length, gs.length⟩]

/-- Initial gates `[1+1, 1*1]`: register `0 = 1`, register `1 = 2`, register `2 = 1 = 2^0`. -/
def powTwoInit : List SLPGate := [⟨.add, 0, 0⟩, ⟨.mul, 0, 0⟩]

/-- Gate list computing `2 ^ e` for binary `e : ℕ` via repeated squaring. -/
def powTwoGates (e : ℕ) : List SLPGate :=
  e.bits.reverse.foldl powTwoStep powTwoInit

private theorem powTwoInit_valid : IsValidGates 1 powTwoInit := by
  have h1 := isValidGates_append_singleton (isValidGates_nil 1) (g := ⟨.add, 0, 0⟩) (by simp)
    (by simp)
  have h2 := isValidGates_append_singleton h1 (g := ⟨.mul, 0, 0⟩) (by simp) (by simp)
  simpa [powTwoInit] using h2

private theorem powTwoStep_valid {gs : List SLPGate} (h : IsValidGates 1 gs) (_hlen : 2 ≤ gs.length)
    (b : Bool) : IsValidGates 1 (powTwoStep gs b) := by
  unfold powTwoStep
  cases b with
  | false =>
    exact isValidGates_append_singleton h (by simp) (by simp)
  | true =>
    have h1 := isValidGates_append_singleton h (g := ⟨.mul, gs.length, gs.length⟩) (by simp)
      (by simp)
    have h2 := isValidGates_append_singleton h1 (g := ⟨.mul, gs.length + 1, 1⟩) (by simp)
      (by simp)
    simpa [List.append_assoc] using h2

private theorem powTwoStep_eval {gs : List SLPGate} (hpre : powTwoInit <+: gs) (b : Bool) :
    evalOutput ([1] : List ℤ) (powTwoStep gs b) =
      (evalOutput ([1] : List ℤ) gs) ^ 2 * (2 : ℤ) ^ b.toNat := by
  obtain ⟨rest, rfl⟩ := hpre
  have hlast := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) (powTwoInit ++ rest)
  simp only [List.length_singleton, Nat.add_sub_cancel_left] at hlast
  unfold powTwoStep
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalOutput_append_singleton, SLPOp.eval_mul, ← hlast]
    simp [_root_.sq]
  | true =>
    simp only [↓reduceIte]
    set base := powTwoInit ++ rest
    have hrew : base ++ [⟨.mul, base.length, base.length⟩, ⟨.mul, base.length + 1, 1⟩] =
        (base ++ [⟨.mul, base.length, base.length⟩]) ++ [⟨.mul, base.length + 1, 1⟩] := by simp
    rw [hrew, evalOutput_append_singleton, SLPOp.eval_mul]
    have h1 := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp)
      (base ++ [⟨.mul, base.length, base.length⟩])
    simp only [List.length_singleton, List.length_append, Nat.add_sub_cancel_left] at h1
    have hreg1 : (evalRegs ([1] : List ℤ) (base ++ [⟨.mul, base.length, base.length⟩])).getD 1 0 =
        2 := by
      have hp := getD_evalRegs_append_left ([1] : List ℤ) powTwoInit
        (rest ++ [⟨.mul, base.length, base.length⟩]) (j := 1) (by simp [powTwoInit])
      rw [show base ++ [⟨.mul, base.length, base.length⟩] =
        powTwoInit ++ (rest ++ [⟨.mul, base.length, base.length⟩]) by
          simp [base, List.append_assoc]]
      rw [hp]
      simp [powTwoInit, evalRegs_cons]
    rw [← h1, evalOutput_append_singleton, SLPOp.eval_mul, ← hlast, hreg1]
    simp [_root_.sq]

private theorem foldl_powTwoStep (bs : List Bool) (gs : List SLPGate)
    (hvalid : IsValidGates 1 gs) (hpre : powTwoInit <+: gs) (acc : ℕ)
    (hacc : evalOutput ([1] : List ℤ) gs = (2 : ℤ) ^ acc) :
    IsValidGates 1 (bs.foldl powTwoStep gs) ∧
      evalOutput ([1] : List ℤ) (bs.foldl powTwoStep gs) =
        (2 : ℤ) ^ (bs.foldl (fun a b => 2 * a + b.toNat) acc) := by
  induction bs generalizing gs acc with
  | nil => exact ⟨hvalid, hacc⟩
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have hlen : 2 ≤ gs.length := by
      have := hpre.length_le; simpa [powTwoInit] using this
    have hv' := powTwoStep_valid hvalid hlen b
    have hpre' : powTwoInit <+: powTwoStep gs b := by
      unfold powTwoStep
      cases b <;> exact hpre.trans (List.prefix_append _ _)
    have hev' : evalOutput ([1] : List ℤ) (powTwoStep gs b) = (2 : ℤ) ^ (2 * acc + b.toNat) := by
      rw [powTwoStep_eval hpre b, hacc, ← pow_mul, ← pow_add, mul_comm acc 2]
    exact ih (powTwoStep gs b) hv' hpre' (2 * acc + b.toNat) hev'

/-- Construct an `IntSLP` computing `2 ^ e` for a binary natural number `e : ℕ`. -/
def powTwo (e : ℕ) : IntSLP :=
  ⟨powTwoGates e,
    (foldl_powTwoStep e.bits.reverse powTwoInit powTwoInit_valid (List.prefix_refl _) 0 (by
      simp [powTwoInit, evalOutput_eq_getLastD, evalRegs_cons])).1⟩

@[simp]
theorem eval_powTwo (e : ℕ) : (powTwo e).eval = (2 : ℤ) ^ e := by
  unfold powTwo eval powTwoGates
  rw [(foldl_powTwoStep e.bits.reverse powTwoInit powTwoInit_valid (List.prefix_refl _) 0 (by
    simp [powTwoInit, evalOutput_eq_getLastD, evalRegs_cons])).2]
  change (2 : ℤ) ^ Cslib.BitString.binaryValue e.bits.reverse = (2 : ℤ) ^ e
  rw [Cslib.BitString.binaryValue_reverse_bits]

@[fun_prop]
theorem computableInPolyTime_powTwo :
    ComputableInPolyTime powTwo encNat encIntSLP := by
  have hstep : ComputableInPolyTime (fun p : List SLPGate × Bool => powTwoStep p.1 p.2)
      (encPair (encList encSLPGate) encBool) (encList encSLPGate) := by
    have hgs : ComputableInPolyTime (fun p : List SLPGate × Bool => p.1)
        (encPair (encList encSLPGate) encBool) (encList encSLPGate) := by fun_prop
    have hb : ComputableInPolyTime (fun p : List SLPGate × Bool => p.2)
        (encPair (encList encSLPGate) encBool) encBool := by fun_prop
    have hlen : ComputableInPolyTime (fun p : List SLPGate × Bool => p.1.length)
        (encPair (encList encSLPGate) encBool) encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length encSLPGate).comp hgs)
    have hlen1 : ComputableInPolyTime (fun p : List SLPGate × Bool => p.1.length + 1)
        (encPair (encList encSLPGate) encBool) encNat :=
      hlen.binary_add' (ComputableInPolyTime.const 1)
    have hg1 : ComputableInPolyTime
        (fun p : List SLPGate × Bool => SLPGate.mk .mul p.1.length p.1.length)
        (encPair (encList encSLPGate) encBool) encSLPGate :=
      computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hlen hlen
    have hg2 : ComputableInPolyTime
        (fun p : List SLPGate × Bool => SLPGate.mk .mul (p.1.length + 1) 1)
        (encPair (encList encSLPGate) encBool) encSLPGate :=
      computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hlen1
        (ComputableInPolyTime.const 1)
    have htrue : ComputableInPolyTime
        (fun p : List SLPGate × Bool =>
          p.1 ++ [SLPGate.mk .mul p.1.length p.1.length, SLPGate.mk .mul (p.1.length + 1) 1])
        (encPair (encList encSLPGate) encBool) (encList encSLPGate) :=
      (ComputableInPolyTime.listAppend encSLPGate).comp
        (hgs.prod (ComputableInPolyTime.cons' hg1
          (ComputableInPolyTime.cons' hg2 (ComputableInPolyTime.const []))))
    have hfalse : ComputableInPolyTime
        (fun p : List SLPGate × Bool => p.1 ++ [SLPGate.mk .mul p.1.length p.1.length])
        (encPair (encList encSLPGate) encBool) (encList encSLPGate) :=
      (ComputableInPolyTime.listAppend encSLPGate).comp
        (hgs.prod (ComputableInPolyTime.cons' hg1 (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.ite hb htrue hfalse
  have hrev : ComputableInPolyTime (fun n : ℕ => n.bits.reverse) encNat encBits :=
    ComputableInPolyTime.bitsReverse.comp ComputableInPolyTime.natBits
  have hpoly : PolyBounded (fun n : ℕ => (encNat n).length)
      (fun n => (2 * (encNat n).length + 2) * (2 * (8 * (2 * (encNat n).length + 3) + 40) + 1)) :=
    (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 2)).mul
      (((PolyBounded.const 2).mul
        (((PolyBounded.const 8).mul
          (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 3))).add
          (PolyBounded.const 40))).add (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldl_spec
    (encA := encBool) (encL := encBits) (encB := encList encSLPGate)
    (list := fun n : ℕ => n.bits.reverse)
    (init := fun _ => powTwoInit)
    (step := powTwoStep)
    hrev (ComputableInPolyTime.const powTwoInit) hstep
    (invariant := fun _ consumed state =>
      state.length ≤ 2 * consumed.length + 2 ∧
      ∀ g ∈ state, g.lhs ≤ 2 * consumed.length + 3 ∧ g.rhs ≤ 2 * consumed.length + 3)
    (fun _ => ⟨by simp [powTwoInit], fun g hg => by
      simp only [powTwoInit, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp⟩)
    (fun _ consumed state b _ ⟨hlen, hbd⟩ => by
      unfold powTwoStep
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp; omega, fun g hg => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · have := hbd g hg; simp only [List.length_append, List.length_singleton]; omega
        · simp; omega
      | true =>
        simp only [↓reduceIte]
        refine ⟨by simp; omega, fun g hg => ?_⟩
        rw [List.mem_append, List.mem_cons, List.mem_singleton] at hg
        rcases hg with hg | rfl | rfl
        · have := hbd g hg; simp only [List.length_append, List.length_singleton]; omega
        · simp; omega
        · simp; omega)
    (size := fun n => (2 * (encNat n).length + 2) *
      (2 * (8 * (2 * (encNat n).length + 3) + 40) + 1))
    hpoly
    (fun n consumed state hpref ⟨hlen, hbd⟩ => by
      have hc : consumed.length ≤ (encNat n).length := by
        have := hpref.length_le
        simpa [encNat_apply] using this
      have hle := length_encList_le encSLPGate state
        (b := 8 * (2 * (encNat n).length + 3) + 40) (fun g hg => by
          have ⟨h1, h2⟩ := hbd g hg
          exact length_encSLPGate_le g (by omega) (by omega))
      exact hle.trans (Nat.mul_le_mul_right _ (by omega)))
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hfold.1

end IntSLP

/-! ### Polynomial SLP Combinators and Integer Substitution -/

namespace PolySLP

/-- Shift operand indices `≥ 2` by `offset`, leaving registers `0` (`1`) and `1` (`X`) fixed. -/
@[expose]
def shiftTwo (offset : ℕ) (g : SLPGate) : SLPGate :=
  ⟨g.op, if g.lhs < 2 then g.lhs else g.lhs + offset,
    if g.rhs < 2 then g.rhs else g.rhs + offset⟩

@[simp] theorem shiftTwo_op (off : ℕ) (g : SLPGate) :
    (shiftTwo off g).op = g.op := by rfl
@[simp] theorem shiftTwo_lhs (off : ℕ) (g : SLPGate) :
    (shiftTwo off g).lhs = if g.lhs < 2 then g.lhs else g.lhs + off := by rfl
@[simp] theorem shiftTwo_rhs (off : ℕ) (g : SLPGate) :
    (shiftTwo off g).rhs = if g.rhs < 2 then g.rhs else g.rhs + off := by rfl

/-- Multiply a univariate polynomial SLP by `X` in a single gate. -/
def mulX (P : PolySLP) : PolySLP :=
  ⟨P.gates ++ [⟨.mul, 1, 1 + P.gates.length⟩],
    isValidGates_append_singleton P.valid (by dsimp; omega) (by dsimp; omega)⟩

@[simp]
theorem eval_mulX (P : PolySLP) : P.mulX.eval = Polynomial.X * P.eval := by
  unfold mulX eval
  rw [evalOutput_append_singleton, SLPOp.eval_mul]
  have hX := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] P.gates
    (j := 1) (by simp)
  have hlast := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
    (by simp) P.gates
  have heq : ([1, Polynomial.X] : List (Polynomial ℤ)).length + P.gates.length - 1 =
      1 + P.gates.length := by simp
  rw [heq] at hlast
  rw [← hlast]
  have hX' : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates).getD 1 0 =
      Polynomial.X := by simpa using hX
  rw [hX']

@[fun_prop]
theorem computableInPolyTime_mulX :
    ComputableInPolyTime PolySLP.mulX encPolySLP encPolySLP := by
  have hgs : ComputableInPolyTime PolySLP.gates encPolySLP (encList encSLPGate) := by fun_prop
  have hlen : ComputableInPolyTime (fun P : PolySLP => 1 + P.gates.length) encPolySLP encNat :=
    (ComputableInPolyTime.const 1).binary_add'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length encSLPGate).comp hgs))
  have hsing : ComputableInPolyTime
      (fun P : PolySLP => [SLPGate.mk .mul 1 (1 + P.gates.length)])
      encPolySLP (encList encSLPGate) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
        (ComputableInPolyTime.const 1) hlen)
      (ComputableInPolyTime.const [])
  have hall : ComputableInPolyTime (fun P : PolySLP => P.mulX.gates)
      encPolySLP (encList encSLPGate) :=
    (ComputableInPolyTime.listAppend encSLPGate).comp (hgs.prod hsing)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

/-- Helper lemma for substituting `Q.eval` into `P : PolySLP` via `SLPGate.shiftNonzero`. -/
private theorem evalRegs_substIntSLP_aux {R : Type*} [Ring R] (c : R) (gsQ gsP : List SLPGate)
    (hP : IsValidGates 2 gsP) :
    let pref := gsQ ++ [⟨.mul, 0, gsQ.length⟩]
    let xVal := evalOutput [c] gsQ
    evalRegs (evalRegs [c] pref) (gsP.map (SLPGate.shiftNonzero gsQ.length)) =
      evalRegs [c] pref ++ (evalRegs [c, c * xVal] gsP).drop 2 := by
  intro pref xVal
  have hlenPref : pref.length = gsQ.length + 1 := by simp [pref]
  have hreg0 : (evalRegs [c] pref).getD 0 0 = c := by
    have := getD_evalRegs_append_left [c] [] pref (j := 0) (by simp)
    simpa using this
  have hregLast : (evalRegs [c] pref).getD (1 + gsQ.length) 0 = c * xVal := by
    have hlast := evalOutput_eq_getD_last (init := [c]) (by simp) pref
    simp only [List.length_singleton, hlenPref, Nat.add_sub_cancel_left] at hlast
    rw [show 1 + gsQ.length = gsQ.length + 1 by omega, ← hlast]
    unfold pref
    rw [evalOutput_append_singleton, SLPOp.eval_mul]
    have h0 := getD_evalRegs_append_left [c] [] gsQ (j := 0) (by simp)
    have hQ := evalOutput_eq_getD_last (init := [c]) (by simp) gsQ
    simp only [List.length_singleton, Nat.add_sub_cancel_left] at hQ
    rw [← hQ]
    simpa [xVal] using congrArg (· * xVal) (by simpa using h0 : (evalRegs [c] gsQ).getD 0 0 = c)
  induction gsP using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    have hgs : IsValidGates 2 gs := fun i hi => by
      have := hP i (by simp; omega)
      simpa [List.getElem_append_left hi] using this
    have hg : g.lhs < 2 + gs.length ∧ g.rhs < 2 + gs.length := by
      have := hP gs.length (by simp)
      simpa using this
    rw [List.map_append, List.map_singleton,
      evalRegs_append_singleton (evalRegs [c] pref), ih hgs,
      evalRegs_append_singleton [c, c * xVal],
      List.drop_append_of_le_length (by simp), ← List.append_assoc]
    congr 2
    have hget : ∀ idx < 2 + gs.length,
        (evalRegs [c] pref ++ (evalRegs [c, c * xVal] gs).drop 2).getD
          (if idx = 0 then 0 else idx + gsQ.length) 0 =
        (evalRegs [c, c * xVal] gs).getD idx 0 := by
      intro idx hidx
      have hlen1 : (evalRegs [c] pref).length = gsQ.length + 2 := by
        rw [length_evalRegs]; simp [hlenPref]; omega
      have hlen2 : (evalRegs [c, c * xVal] gs).length = 2 + gs.length := by simp
      have hlenD : ((evalRegs [c, c * xVal] gs).drop 2).length = gs.length := by
        simp [hlen2]
      match idx with
      | 0 =>
        simp only [↓reduceIte]
        have h0P := getD_evalRegs_append_left [c, c * xVal] [] gs (j := 0) (by simp)
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1]; omega),
          List.getElem_append_left (by rw [hlen1]; omega),
          ← List.getD_eq_getElem _ _ (by rw [hlen1]; omega), hreg0]
        simpa using h0P.symm
      | 1 =>
        simp only [Nat.one_ne_zero, ↓reduceIte]
        have h1P := getD_evalRegs_append_left [c, c * xVal] [] gs (j := 1) (by simp)
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1]; omega),
          List.getElem_append_left (by rw [hlen1]; omega),
          ← List.getD_eq_getElem _ _ (by rw [hlen1]; omega), hregLast]
        simpa using h1P.symm
      | k + 2 =>
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1, hlenD]; omega),
          List.getElem_append_right (by rw [hlen1]; omega)]
        have hsub : k + 2 + gsQ.length - (evalRegs [c] pref).length = k := by rw [hlen1]; omega
        simp only [hsub, List.getElem_drop]
        rw [List.getD_eq_getElem _ _ (by rw [hlen2]; omega)]
        congr 1; omega
    simp only [SLPGate.shiftNonzero_op, SLPGate.shiftNonzero_lhs, SLPGate.shiftNonzero_rhs,
      hget g.lhs hg.1, hget g.rhs hg.2]

/-- Substitute an integer SLP `Q` for the variable `X` in a univariate polynomial SLP `P`. -/
def substIntSLP (P : PolySLP) (Q : IntSLP) : IntSLP :=
  ⟨(Q.gates ++ [⟨.mul, 0, Q.gates.length⟩]) ++ P.gates.map (SLPGate.shiftNonzero Q.gates.length), by
    refine isValidGates_append (isValidGates_append_singleton Q.valid (by simp) (by simp)) ?_
    intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map]
    have h := P.valid i hi
    simp only [SLPGate.shiftNonzero_lhs, SLPGate.shiftNonzero_rhs,
      List.length_append, List.length_singleton]
    constructor <;> split_ifs <;> omega⟩

/-- Substituting `Q` into `P` evaluates to `P.eval.eval Q.eval`. -/
@[simp]
theorem eval_substIntSLP (P : PolySLP) (Q : IntSLP) :
    (P.substIntSLP Q).eval = P.eval.eval Q.eval := by
  rw [← P.evalAt_eq_eval Q.eval, IntSLP.eval_eq_evalOutput, PolySLP.evalAt_eq_evalOutput,
    evalOutput_eq_getLastD, evalOutput_eq_getLastD]
  dsimp only [substIntSLP]
  rw [evalRegs_append, evalRegs_substIntSLP_aux (1 : ℤ) Q.gates P.gates P.valid]
  simp only [one_mul]
  change (evalRegs ([1] : List ℤ) (Q.gates ++ [⟨.mul, 0, Q.gates.length⟩]) ++
      (evalRegs ([1, Q.eval] : List ℤ) P.gates).drop 2).getLastD 0 =
    (evalRegs ([1, Q.eval] : List ℤ) P.gates).getLastD 0
  cases hP : P.gates with
  | nil =>
    simp only [evalRegs_nil, List.drop_succ_cons, List.drop_zero, List.append_nil,
      List.getLastD_cons, List.getLastD_nil]
    have hlast := evalOutput_append_singleton ([1] : List ℤ) Q.gates ⟨.mul, 0, Q.gates.length⟩
    have h0 := getD_evalRegs_append_left ([1] : List ℤ) [] Q.gates (j := 0) (by simp)
    have hQ := evalOutput_eq_getD_last (init := ([1] : List ℤ)) (by simp) Q.gates
    simp only [List.length_singleton, Nat.add_sub_cancel_left] at hQ
    change evalOutput ([1] : List ℤ) (Q.gates ++ [⟨.mul, 0, Q.gates.length⟩]) = Q.eval
    rw [hlast, SLPOp.eval_mul, ← hQ]
    have h0' : (evalRegs ([1] : List ℤ) Q.gates).getD 0 0 = 1 := by simpa using h0
    rw [h0', one_mul]
    rfl
  | cons g gs =>
    have hgetLastD_append : ∀ (l₁ : List ℤ) (x : ℤ) (l₂ : List ℤ) (d : ℤ),
        (l₁ ++ x :: l₂).getLastD d = (x :: l₂).getLastD d := by
      intro l₁ x l₂ d
      have hne : (x :: l₂).getLast? ≠ none := by simp
      cases h : (x :: l₂).getLast? with
      | none => exact absurd h hne
      | some v => simp [h]
    cases h : evalRegs ([1, Q.eval] : List ℤ) (g :: gs) with
    | nil =>
      have := congrArg List.length h; simp at this
    | cons x₀ xs₀ =>
      cases xs₀ with
      | nil =>
        have := congrArg List.length h; simp at this; omega
      | cons x₁ xs₁ =>
        cases xs₁ with
        | nil =>
          have := congrArg List.length h; simp at this
        | cons x₂ xs₂ =>
          simp only [List.drop_succ_cons, List.drop_zero, hgetLastD_append, List.getLastD_cons]

@[simp]
theorem size_substIntSLP (P : PolySLP) (Q : IntSLP) :
    (P.substIntSLP Q).size = Q.size + 1 + P.size := by
  simp [substIntSLP, IntSLP.size_eq_length, PolySLP.size_eq_length]; omega

@[fun_prop]
theorem computableInPolyTime_substIntSLP :
    ComputableInPolyTime (fun p : PolySLP × IntSLP => p.1.substIntSLP p.2)
      (encPair encPolySLP IntSLP.encIntSLP) IntSLP.encIntSLP := by
  have hP : ComputableInPolyTime (fun p : PolySLP × IntSLP => p.1.gates)
      (encPair encPolySLP IntSLP.encIntSLP) (encList encSLPGate) := by fun_prop
  have hQ : ComputableInPolyTime (fun p : PolySLP × IntSLP => p.2.gates)
      (encPair encPolySLP IntSLP.encIntSLP) (encList encSLPGate) := by fun_prop
  have hlenQ : ComputableInPolyTime (fun p : PolySLP × IntSLP => p.2.gates.length)
      (encPair encPolySLP IntSLP.encIntSLP) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encSLPGate).comp hQ)
  have hpref : ComputableInPolyTime
      (fun p : PolySLP × IntSLP => p.2.gates ++ [SLPGate.mk .mul 0 p.2.gates.length])
      (encPair encPolySLP IntSLP.encIntSLP) (encList encSLPGate) :=
    (ComputableInPolyTime.listAppend encSLPGate).comp
      (hQ.prod (ComputableInPolyTime.cons'
        (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
          (ComputableInPolyTime.const 0) hlenQ)
        (ComputableInPolyTime.const [])))
  have hmapped : ComputableInPolyTime
      (fun p : PolySLP × IntSLP => p.1.gates.map (SLPGate.shiftNonzero p.2.gates.length))
      (encPair encPolySLP IntSLP.encIntSLP) (encList encSLPGate) :=
    ComputableInPolyTime.mapWith computableInPolyTime_shiftNonzero hlenQ hP
  have hall : ComputableInPolyTime (fun p : PolySLP × IntSLP => (p.1.substIntSLP p.2).gates)
      (encPair encPolySLP IntSLP.encIntSLP) (encList encSLPGate) :=
    (ComputableInPolyTime.listAppend encSLPGate).comp (hpref.prod hmapped)
  exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall

end PolySLP

end Papers.arxiv_2403_00115
