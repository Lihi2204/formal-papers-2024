module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Dual-Oracle Quantum Gate Codes and Coherent Proof Compilers

Dual-oracle quantum circuit instructions (`DualOracleGateCode`) extending `Cslib.Quantum.GateCode`
with variable-width external oracle XOR queries and binary-addressed classical proof XOR queries,
together with exact `{NOT, CNOT, Toffoli}` reversible compilers (`copyBlockCodes`, `frameCopyCodes`,
`matchAddrCodes`, `compileSparseProofQuery`, `compileExplicitProofQuery`).

## Main definitions

* `Papers.arxiv_2411_00946.DualOracleGateCode`: elementary gates, external oracle queries, and
  classical proof queries.
* `Papers.arxiv_2411_00946.DualOracleGateCode.toCircuit`: circuit semantics via `xorQuery`.
* `Papers.arxiv_2411_00946.compileSparseProofQuery`, `compileExplicitProofQuery`: exact coherent
  compilers for proof queries.

## Main results

* `Papers.arxiv_2411_00946.DualOracleGateCode.eval_toCircuit_map_shift`: block shifting commutes
  with circuit interpretation.
* `Papers.arxiv_2411_00946.readBit_classicalRun_compileSparseProofQuery`,
  `Papers.arxiv_2411_00946.readBit_classicalRun_compileExplicitProofQuery`: exact ancilla-clean
  proof query simulation.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators

/-! ### Dual-Oracle Quantum Gate Codes -/

/-- A finite quantum circuit instruction supporting elementary gates (`{H, NOT, CNOT, Toffoli}`),
coherent XOR queries to an external oracle `O : Set (List Bool)`, and coherent XOR queries to a
classical proof string `y : List Bool` indexed in binary. -/
inductive DualOracleGateCode where
  /-- An elementary Hadamard, NOT, CNOT, or Toffoli gate code. -/
  | elem (code : GateCode)
  /-- Coherent XOR query to the external oracle `O`: flips `targetWire` iff the bits on
  `addrWires` form a word in `O`. -/
  | extQuery (addrWires : List ℕ) (targetWire : ℕ)
  /-- Coherent XOR query to the proof `y`: flips `targetWire` iff bit `binaryValue(addrWires)`
  of `y` is `true`. -/
  | proofQuery (addrWires : List ℕ) (targetWire : ℕ)
  deriving DecidableEq

namespace DualOracleGateCode

/-- Equivalence identifying `DualOracleGateCode` with `(isOracle, subFlag, target, wires)`. -/
@[expose] def toTupleEquiv : DualOracleGateCode ≃ Bool × Bool × ℕ × List ℕ where
  toFun
    | .elem (h, t, cs) => (false, h, t, cs)
    | .extQuery as t => (true, false, t, as)
    | .proofQuery as t => (true, true, t, as)
  invFun
    | (false, h, t, cs) => .elem (h, t, cs)
    | (true, false, t, as) => .extQuery as t
    | (true, true, t, as) => .proofQuery as t
  left_inv g := by
    rcases g with ⟨h, t, cs⟩ | ⟨as, t⟩ | ⟨as, t⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨_ | _, _ | _, t, ws⟩ <;> rfl

/-- `toTupleEquiv` on an elementary gate code. -/
@[simp] theorem toTupleEquiv_elem (g : GateCode) :
    toTupleEquiv (.elem g) = (false, g.1, g.2.1, g.2.2) := rfl

/-- `toTupleEquiv` on an external oracle query. -/
@[simp] theorem toTupleEquiv_extQuery (as : List ℕ) (t : ℕ) :
    toTupleEquiv (.extQuery as t) = (true, false, t, as) := rfl

/-- `toTupleEquiv` on a proof oracle query. -/
@[simp] theorem toTupleEquiv_proofQuery (as : List ℕ) (t : ℕ) :
    toTupleEquiv (.proofQuery as t) = (true, true, t, as) := rfl

/-- Polynomial-time binary/unary encoding of `DualOracleGateCode`. -/
@[expose] def enc : DualOracleGateCode ↪ List Bool :=
  encOfEquiv toTupleEquiv (encPair encBool (encPair encBool (encPair encUnary (encList encUnary))))

/-- `enc` factors through `toTupleEquiv` and the pair/list unary encoding. -/
theorem enc_eq_comp_toTupleEquiv (g : DualOracleGateCode) :
    enc g =
      encPair encBool (encPair encBool (encPair encUnary (encList encUnary))) (toTupleEquiv g) :=
  rfl

/-- Well-formedness of a `DualOracleGateCode` on an `m`-qubit register. -/
@[expose] def WellFormed (m : ℕ) : DualOracleGateCode → Prop
  | .elem g => g.WellFormed m
  | .extQuery as t => (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m
  | .proofQuery as t => (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m

/-- Well-formedness of an elementary gate code reduces to `GateCode.WellFormed`. -/
@[simp] theorem wellFormed_elem_iff (m : ℕ) (g : GateCode) :
    WellFormed m (.elem g) ↔ g.WellFormed m := Iff.rfl

/-- Well-formedness characterization of an external oracle query. -/
theorem wellFormed_extQuery_iff (m : ℕ) (as : List ℕ) (t : ℕ) :
    WellFormed m (.extQuery as t) ↔ (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m := Iff.rfl

/-- Well-formedness characterization of a proof oracle query. -/
theorem wellFormed_proofQuery_iff (m : ℕ) (as : List ℕ) (t : ℕ) :
    WellFormed m (.proofQuery as t) ↔ (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m := Iff.rfl

instance (m : ℕ) : DecidablePred (WellFormed m)
  | .elem _ => inferInstanceAs (Decidable (GateCode.WellFormed _ _))
  | .extQuery _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .proofQuery _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Whether an instruction is an external oracle query. -/
@[expose] def isExtQuery : DualOracleGateCode → Bool
  | .extQuery _ _ => true
  | _ => false

/-- Elementary gates are not external oracle queries. -/
@[simp] theorem isExtQuery_elem (g : GateCode) : isExtQuery (.elem g) = false := rfl

/-- External oracle queries satisfy `isExtQuery = true`. -/
@[simp] theorem isExtQuery_extQuery (as : List ℕ) (t : ℕ) : isExtQuery (.extQuery as t) = true :=
  rfl

/-- Proof oracle queries are not external oracle queries. -/
@[simp] theorem isExtQuery_proofQuery (as : List ℕ) (t : ℕ) :
    isExtQuery (.proofQuery as t) = false := rfl

/-- Whether an instruction is a proof oracle query. -/
@[expose] def isProofQuery : DualOracleGateCode → Bool
  | .proofQuery _ _ => true
  | _ => false

/-- Elementary gates are not proof oracle queries. -/
@[simp] theorem isProofQuery_elem (g : GateCode) : isProofQuery (.elem g) = false := rfl

/-- External oracle queries are not proof oracle queries. -/
@[simp] theorem isProofQuery_extQuery (as : List ℕ) (t : ℕ) :
    isProofQuery (.extQuery as t) = false := rfl

/-- Proof oracle queries satisfy `isProofQuery = true`. -/
@[simp] theorem isProofQuery_proofQuery (as : List ℕ) (t : ℕ) :
    isProofQuery (.proofQuery as t) = true := rfl

/-- Number of external oracle queries in an instruction list. -/
@[expose] def extQueryCount (cs : List DualOracleGateCode) : ℕ := cs.countP isExtQuery

/-- Number of proof oracle queries in an instruction list. -/
@[expose] def proofQueryCount (cs : List DualOracleGateCode) : ℕ := cs.countP isProofQuery

/-- `extQueryCount` equals `List.countP isExtQuery`. -/
theorem extQueryCount_eq_countP (cs : List DualOracleGateCode) :
    extQueryCount cs = cs.countP isExtQuery := rfl

/-- `proofQueryCount` equals `List.countP isProofQuery`. -/
theorem proofQueryCount_eq_countP (cs : List DualOracleGateCode) :
    proofQueryCount cs = cs.countP isProofQuery := rfl

/-- Empty instruction list has zero external queries. -/
@[simp] theorem extQueryCount_nil : extQueryCount [] = 0 := rfl

/-- Empty instruction list has zero proof queries. -/
@[simp] theorem proofQueryCount_nil : proofQueryCount [] = 0 := rfl

/-- Cons step for `extQueryCount`. -/
@[simp] theorem extQueryCount_cons (g : DualOracleGateCode) (cs : List DualOracleGateCode) :
    extQueryCount (g :: cs) = (if g.isExtQuery then 1 else 0) + extQueryCount cs := by
  simp only [extQueryCount, List.countP_cons]; split_ifs <;> omega

/-- Cons step for `proofQueryCount`. -/
@[simp] theorem proofQueryCount_cons (g : DualOracleGateCode) (cs : List DualOracleGateCode) :
    proofQueryCount (g :: cs) = (if g.isProofQuery then 1 else 0) + proofQueryCount cs := by
  simp only [proofQueryCount, List.countP_cons]; split_ifs <;> omega

/-- `extQueryCount cs = 0` iff no gate in `cs` is an external query. -/
theorem extQueryCount_eq_zero_iff (cs : List DualOracleGateCode) :
    extQueryCount cs = 0 ↔ ∀ g ∈ cs, g.isExtQuery = false := by
  simp only [extQueryCount, List.countP_eq_zero, Bool.not_eq_true]

/-- `proofQueryCount cs = 0` iff no gate in `cs` is a proof query. -/
theorem proofQueryCount_eq_zero_iff (cs : List DualOracleGateCode) :
    proofQueryCount cs = 0 ↔ ∀ g ∈ cs, g.isProofQuery = false := by
  simp only [proofQueryCount, List.countP_eq_zero, Bool.not_eq_true]

@[simp] theorem extQueryCount_append (cs₁ cs₂ : List DualOracleGateCode) :
    extQueryCount (cs₁ ++ cs₂) = extQueryCount cs₁ + extQueryCount cs₂ :=
  List.countP_append

@[simp] theorem proofQueryCount_append (cs₁ cs₂ : List DualOracleGateCode) :
    proofQueryCount (cs₁ ++ cs₂) = proofQueryCount cs₁ + proofQueryCount cs₂ :=
  List.countP_append

@[simp] theorem extQueryCount_map_elem (gs : List GateCode) :
    extQueryCount (gs.map .elem) = 0 := by
  simp [extQueryCount, isExtQuery]

@[simp] theorem proofQueryCount_map_elem (gs : List GateCode) :
    proofQueryCount (gs.map .elem) = 0 := by
  simp [proofQueryCount, isProofQuery]

/-- Maximum address length of any external oracle query in `cs`. -/
def maxExtQueryLen (cs : List DualOracleGateCode) : ℕ :=
  cs.foldl (fun acc g => match g with | .extQuery as _ => max acc as.length | _ => acc) 0

/-- Shift every qubit index in a `DualOracleGateCode` by `o`. -/
@[expose] def shift (o : ℕ) : DualOracleGateCode → DualOracleGateCode
  | .elem g => .elem (g.shift o)
  | .extQuery as t => .extQuery (as.map (· + o)) (t + o)
  | .proofQuery as t => .proofQuery (as.map (· + o)) (t + o)

/-- Shifting an elementary gate code shifts its underlying `GateCode`. -/
@[simp] theorem shift_elem (o : ℕ) (g : GateCode) :
    shift o (.elem g) = .elem (g.shift o) := rfl

/-- Shifting an external oracle query shifts all address and target wires by `o`. -/
@[simp] theorem shift_extQuery (o : ℕ) (as : List ℕ) (t : ℕ) :
    shift o (.extQuery as t) = .extQuery (as.map (· + o)) (t + o) := rfl

/-- Shifting a proof oracle query shifts all address and target wires by `o`. -/
@[simp] theorem shift_proofQuery (o : ℕ) (as : List ℕ) (t : ℕ) :
    shift o (.proofQuery as t) = .proofQuery (as.map (· + o)) (t + o) := rfl

/-- Shifting preserves `isExtQuery`. -/
@[simp] theorem isExtQuery_shift (o : ℕ) (g : DualOracleGateCode) :
    (g.shift o).isExtQuery = g.isExtQuery := by
  cases g <;> rfl

/-- Shifting preserves `isProofQuery`. -/
@[simp] theorem isProofQuery_shift (o : ℕ) (g : DualOracleGateCode) :
    (g.shift o).isProofQuery = g.isProofQuery := by
  cases g <;> rfl

@[simp] theorem shift_zero (g : DualOracleGateCode) : g.shift 0 = g := by
  cases g <;> simp [shift]

@[simp] theorem extQueryCount_map_shift (o : ℕ) (cs : List DualOracleGateCode) :
    extQueryCount (cs.map (shift o)) = extQueryCount cs := by
  unfold extQueryCount
  rw [List.countP_map]
  refine List.countP_congr fun g _ => ?_
  cases g <;> rfl

@[simp] theorem proofQueryCount_map_shift (o : ℕ) (cs : List DualOracleGateCode) :
    proofQueryCount (cs.map (shift o)) = proofQueryCount cs := by
  unfold proofQueryCount
  rw [List.countP_map]
  refine List.countP_congr fun g _ => ?_
  cases g <;> rfl

/-- Shifting a well-formed `DualOracleGateCode` by `o` keeps it well formed on `N ≥ o + m`. -/
theorem WellFormed.shift {o m N : ℕ} (h : o + m ≤ N) {g : DualOracleGateCode}
    (hg : WellFormed m g) : WellFormed N (g.shift o) := by
  cases g with
  | elem g => exact GateCode.WellFormed.shift h hg
  | extQuery as t =>
    obtain ⟨hnd, hlt⟩ := hg
    refine ⟨?_, ?_⟩
    · simpa [List.map_cons] using
        hnd.map (f := (· + o)) fun _ _ hab => Nat.add_right_cancel hab
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · have := hlt t (List.mem_cons_self ..); omega
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
        have := hlt a (List.mem_cons_of_mem _ ha); omega
  | proofQuery as t =>
    obtain ⟨hnd, hlt⟩ := hg
    refine ⟨?_, ?_⟩
    · simpa [List.map_cons] using
        hnd.map (f := (· + o)) fun _ _ hab => Nat.add_right_cancel hab
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · have := hlt t (List.mem_cons_self ..); omega
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
        have := hlt a (List.mem_cons_of_mem _ ha); omega

/-- Embedding of `as` followed by `t` into `Fin m` given distinct in-bounds wires. -/
def wireEmb (m : ℕ) (as : List ℕ) (t : ℕ)
    (h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m) : Fin (as.length + 1) ↪ Fin m where
  toFun i :=
    if hi : i.1 < as.length then
      ⟨as[i.1]'hi, h.2 _ (List.mem_cons_of_mem _ (List.getElem_mem hi))⟩
    else
      ⟨t, h.2 _ (List.mem_cons_self ..)⟩
  inj' i j hij := by
    have hval := congrArg Fin.val hij
    dsimp only at hval
    obtain ⟨htnot, hasnd⟩ := List.nodup_cons.mp h.1
    by_cases hi : i.1 < as.length <;> by_cases hj : j.1 < as.length <;>
      simp only [hi, hj, ↓reduceDIte] at hval
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hasnd).mp hval)
    · exact absurd (hval ▸ List.getElem_mem hi) htnot
    · exact absurd (hval.symm ▸ List.getElem_mem hj) htnot
    · exact Fin.ext (by omega)

@[simp] theorem wireEmb_castAdd {m : ℕ} (as : List ℕ) (t : ℕ)
    (h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m) (i : Fin as.length) :
    (wireEmb m as t h (Fin.castAdd 1 i) : ℕ) = as[i.1]'i.2 := by
  change (if hi : i.1 < as.length then
    (⟨as[i.1]'hi, h.2 _ (List.mem_cons_of_mem _ (List.getElem_mem hi))⟩ : Fin m)
    else ⟨t, h.2 _ (List.mem_cons_self ..)⟩).1 = _
  rw [dite_eq_left i.2]

@[simp] theorem wireEmb_natAdd {m : ℕ} (as : List ℕ) (t : ℕ)
    (h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m) :
    (wireEmb m as t h (Fin.natAdd as.length (0 : Fin 1)) : ℕ) = t := by
  change (if hi : as.length < as.length then
    (⟨as[as.length]'hi, h.2 _ (List.mem_cons_of_mem _ (List.getElem_mem hi))⟩ : Fin m)
    else ⟨t, h.2 _ (List.mem_cons_self ..)⟩).1 = _
  rw [dite_eq_right (Nat.lt_irrefl _)]

/-- Interpret a `DualOracleGateCode` as a placed gate on `m` qubits, relative to external oracle
`O : Set (List Bool)` and proof string `y : List Bool`. -/
noncomputable def toPlacedGate? (m : ℕ) (O : Set (List Bool)) (y : List Bool) :
    DualOracleGateCode → Option (PlacedGate m)
  | .elem g => g.toPlacedGate? m
  | .extQuery as t =>
    if h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m then
      let _ := Classical.decPred (· ∈ O)
      some (xorQuery (fun (a : Fin as.length → Bool) (_ : Fin 1) => decide (List.ofFn a ∈ O))
        (wireEmb m as t h))
    else none
  | .proofQuery as t =>
    if h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m then
      some (xorQuery (fun (a : Fin as.length → Bool) (_ : Fin 1) =>
        y.getD (binaryValue (List.ofFn a)) false) (wireEmb m as t h))
    else none

/-- Interpret a list of `DualOracleGateCode` instructions as a `Circuit m`. -/
noncomputable def toCircuit (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (cs : List DualOracleGateCode) : Circuit m :=
  cs.filterMap (toPlacedGate? m O y)

@[simp] theorem toCircuit_nil (m : ℕ) (O : Set (List Bool)) (y : List Bool) :
    toCircuit m O y [] = [] := by simp [toCircuit]

theorem toCircuit_append (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (cs₁ cs₂ : List DualOracleGateCode) :
    toCircuit m O y (cs₁ ++ cs₂) = toCircuit m O y cs₁ ++ toCircuit m O y cs₂ :=
  List.filterMap_append

theorem toCircuit_cons (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (c : DualOracleGateCode) (cs : List DualOracleGateCode) :
    toCircuit m O y (c :: cs) = toCircuit m O y [c] ++ toCircuit m O y cs := by
  rw [show c :: cs = [c] ++ cs from rfl, toCircuit_append]

theorem toCircuit_flatMap {β : Type*} (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (l : List β) (f : β → List DualOracleGateCode) :
    toCircuit m O y (l.flatMap f) = l.flatMap (fun b => toCircuit m O y (f b)) := by
  induction l with
  | nil => simp [toCircuit]
  | cons b l ih => rw [List.flatMap_cons, List.flatMap_cons, toCircuit_append, ih]

theorem toCircuit_map_elem (m : ℕ) (O : Set (List Bool)) (y : List Bool) (gs : List GateCode) :
    toCircuit m O y (gs.map .elem) = Circuit.ofCodes m gs := by
  rw [toCircuit, List.filterMap_map]
  rfl

theorem toCircuit_singleton_proofQuery {m : ℕ} (O : Set (List Bool)) (y : List Bool)
    (as : List ℕ) (t : ℕ) (h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m) :
    toCircuit m O y [.proofQuery as t] =
      [xorQuery (fun (a : Fin as.length → Bool) (_ : Fin 1) =>
        y.getD (binaryValue (List.ofFn a)) false) (wireEmb m as t h)] := by
  simp only [toCircuit, List.filterMap_cons, List.filterMap_nil, toPlacedGate?]
  rw [dite_eq_left h]

theorem toCircuit_singleton_extQuery {m : ℕ} (O : Set (List Bool)) (y : List Bool)
    (as : List ℕ) (t : ℕ) (h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m) :
    toCircuit m O y [.extQuery as t] =
      [let _ := Classical.decPred (· ∈ O)
       xorQuery (fun (a : Fin as.length → Bool) (_ : Fin 1) =>
        decide (List.ofFn a ∈ O)) (wireEmb m as t h)] := by
  simp only [toCircuit, List.filterMap_cons, List.filterMap_nil, toPlacedGate?]
  rw [dite_eq_left h]

/-- Action of a well-formed `xorQuery` gate on a computational basis state `|z⟩`. -/
theorem eval_xorQuery_wireEmb_ket {m : ℕ} (as : List ℕ) (t : ℕ)
    (h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m)
    (f : List Bool → Bool) (z : Fin m → Bool) :
    (xorQuery (fun (a : Fin as.length → Bool) (_ : Fin 1) => f (List.ofFn a))
        (wireEmb m as t h)).eval (ket z) =
      ket (Function.update z ⟨t, h.2 t (List.mem_cons_self ..)⟩
        (z ⟨t, h.2 t (List.mem_cons_self ..)⟩ ^^ f (as.map (readBit z)))) := by
  set A := wireEmb m as t h
  have hsplit : z = (queryRegisters A).symm (queryRegisters A z) :=
    ((queryRegisters A).symm_apply_apply z).symm
  conv_lhs => rw [hsplit]
  rw [queryRegisters_apply, xorQuery_eval_ket]
  congr 1
  funext j
  have haddr : List.ofFn (fun i : Fin as.length => z (A (Fin.castAdd 1 i))) =
      as.map (readBit z) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    have hi : i < as.length := by simpa using hi₂
    simp only [List.getElem_ofFn, List.getElem_map]
    have hAi : A (Fin.castAdd 1 ⟨i, hi⟩) = ⟨as[i]'hi, h.2 _ (List.mem_cons_of_mem _
        (List.getElem_mem hi))⟩ := by
      ext
      exact wireEmb_castAdd as t h ⟨i, hi⟩
    rw [hAi, readBit_of_lt _ (h.2 _ (List.mem_cons_of_mem _ (List.getElem_mem hi)))]
  by_cases hj : j = ⟨t, h.2 t (List.mem_cons_self ..)⟩
  · subst hj
    have ht_eq : A (Fin.natAdd as.length (0 : Fin 1)) = ⟨t, h.2 t (List.mem_cons_self ..)⟩ := by
      ext
      exact wireEmb_natAdd as t h
    rw [← ht_eq, queryRegisters_symm_response, Pi.add_apply, haddr, Function.update_self, ht_eq]
    rfl
  · rw [Function.update_of_ne hj]
    by_cases hmem : ∃ i : Fin as.length, A (Fin.castAdd 1 i) = j
    · obtain ⟨i, rfl⟩ := hmem
      rw [queryRegisters_symm_query]
    · have hnot : ¬ ∃ i : Fin (as.length + 1), A i = j := by
        rintro ⟨i, rfl⟩
        by_cases hi : i.1 < as.length
        · exact hmem ⟨⟨i.1, hi⟩, congrArg A (Fin.ext rfl)⟩
        · apply hj
          have hi_eq : i = Fin.natAdd as.length (0 : Fin 1) := Fin.ext (by simp; omega)
          rw [hi_eq]
          ext
          exact wireEmb_natAdd as t h
      rw [queryRegisters_symm_workspace A _ _ _ j hnot]

private theorem matrix_xorQuery_wireEmb_shift {o m N : ℕ} (h : o + m ≤ N) (as : List ℕ) (t : ℕ)
    (h1 : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m)
    (h2 : ((t + o) :: as.map (· + o)).Nodup ∧ ∀ i ∈ (t + o) :: as.map (· + o), i < N)
    (f : List Bool → Bool) :
    (xorQuery (fun (a : Fin (as.map (· + o)).length → Bool) (_ : Fin 1) => f (List.ofFn a))
      (wireEmb N (as.map (· + o)) (t + o) h2)).matrix =
    ((xorQuery (fun (a : Fin as.length → Bool) (_ : Fin 1) => f (List.ofFn a))
      (wireEmb m as t h1)).mapWires (blockEmb o h)).matrix := by
  apply Subtype.ext
  ext y x
  rw [← PlacedGate.eval_ket_apply, eval_xorQuery_wireEmb_ket, ket_apply, PlacedGate.matrix_mapWires,
    ← PlacedGate.eval_ket_apply, eval_xorQuery_wireEmb_ket, ket_apply]
  have ht_lt : t < m := h1.2 t (List.mem_cons_self ..)
  have ht_emb : (⟨t + o, h2.2 (t + o) (List.mem_cons_self ..)⟩ : Fin N) =
      blockEmb o h ⟨t, ht_lt⟩ := by
    ext; simp [blockEmb_apply_val]
  have hmap_eq : (as.map (· + o)).map (readBit x) = as.map (readBit (x ∘ blockEmb o h)) := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have ha_lt : a < m := h1.2 a (List.mem_cons_of_mem _ ha)
    simp only [Function.comp_apply]
    rw [readBit_of_lt _ (show a + o < N by omega), readBit_of_lt _ ha_lt]
    exact congrArg x (Fin.ext (by simp [blockEmb_apply_val]))
  have hbit : x ⟨t + o, h2.2 (t + o) (List.mem_cons_self ..)⟩ = (x ∘ blockEmb o h) ⟨t, ht_lt⟩ := by
    simp [ht_emb]
  have hiff : y = Function.update x ⟨t + o, h2.2 (t + o) (List.mem_cons_self ..)⟩
        (x ⟨t + o, h2.2 (t + o) (List.mem_cons_self ..)⟩ ^^ f ((as.map (· + o)).map (readBit x))) ↔
      AgreeOff (blockEmb o h) y x ∧
        y ∘ blockEmb o h = Function.update (x ∘ blockEmb o h) ⟨t, ht_lt⟩
          ((x ∘ blockEmb o h) ⟨t, ht_lt⟩ ^^ f (as.map (readBit (x ∘ blockEmb o h)))) := by
    rw [hmap_eq, hbit]
    constructor
    · intro hy
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hy, Function.update_of_ne (by rw [ht_emb]; exact Ne.symm (hj ⟨t, ht_lt⟩))]
      · funext i
        simp only [Function.comp_apply, hy]
        by_cases hi : i = ⟨t, ht_lt⟩
        · subst hi; rw [ht_emb, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne
              (by rw [ht_emb]; exact fun heq => hi ((blockEmb o h).injective heq)),
            Function.update_of_ne hi]
          rfl
    · rintro ⟨hag, hcomp⟩
      funext j
      by_cases hj : ∃ i : Fin m, blockEmb o h i = j
      · obtain ⟨i, rfl⟩ := hj
        have hi := congrFun hcomp i
        simp only [Function.comp_apply] at hi
        rw [hi]
        by_cases hit : i = ⟨t, ht_lt⟩
        · subst hit; rw [ht_emb, Function.update_self, Function.update_self]; rfl
        · rw [Function.update_of_ne hit,
            Function.update_of_ne
              (by rw [ht_emb]; exact fun heq => hit ((blockEmb o h).injective heq))]
          rfl
      · rw [hag j (forall_not_of_not_exists hj),
          Function.update_of_ne
            (by rw [ht_emb]; exact Ne.symm (forall_not_of_not_exists hj ⟨t, ht_lt⟩))]
  by_cases hcond : y = Function.update x ⟨t + o, h2.2 (t + o) (List.mem_cons_self ..)⟩
      (x ⟨t + o, h2.2 (t + o) (List.mem_cons_self ..)⟩ ^^ f ((as.map (· + o)).map (readBit x)))
  · have ⟨h1', h2'⟩ := hiff.mp hcond
    rw [ite_eq_left hcond, ite_eq_left h1', ite_eq_left h2']
  · rw [ite_eq_right hcond]
    by_cases h1' : AgreeOff (blockEmb o h) y x
    · rw [ite_eq_left h1', ite_eq_right (fun h2' => hcond (hiff.mpr ⟨h1', h2'⟩))]
    · rw [ite_eq_right h1']

/-- Shifted well-formed dual-oracle gate codes have the exact same unitary matrix as the circuit
mapped onto `blockEmb o h`. -/
theorem matrix_toCircuit_map_shift {o m N : ℕ} (h : o + m ≤ N) (O : Set (List Bool)) (y : List Bool)
    {cs : List DualOracleGateCode} (hcs : ∀ g ∈ cs, WellFormed m g) :
    Circuit.matrix (toCircuit N O y (cs.map (shift o))) =
      Circuit.matrix ((toCircuit m O y cs).mapWires (blockEmb o h)) := by
  induction cs with
  | nil => simp [toCircuit, Circuit.mapWires]
  | cons g cs ih =>
    have hg : WellFormed m g := hcs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ cs, WellFormed m g' := fun g' hg' => hcs g' (List.mem_cons_of_mem _ hg')
    have hstep : Circuit.matrix (toCircuit N O y [g.shift o]) =
        Circuit.matrix ((toCircuit m O y [g]).mapWires (blockEmb o h)) := by
      cases g with
      | elem c =>
        have h' := GateCode.toPlacedGate?_shift h hg
        cases hc : c.toPlacedGate? m with
        | none => simp [toCircuit, shift, toPlacedGate?, h', hc]
        | some pg => simp [toCircuit, shift, toPlacedGate?, h', hc]
      | extQuery as t =>
        have hg1 : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m := hg
        have hg2 : ((t + o) :: as.map (· + o)).Nodup ∧ ∀ i ∈ (t + o) :: as.map (· + o), i < N :=
          WellFormed.shift h hg
        classical
        simp only [toCircuit, List.filterMap_cons, List.filterMap_nil, shift, toPlacedGate?]
        rw [dite_eq_left hg1, dite_eq_left hg2]
        simp only [Circuit.mapWires_cons, Circuit.mapWires_nil, Circuit.matrix_cons,
          Circuit.matrix_nil, one_mul]
        exact matrix_xorQuery_wireEmb_shift h as t hg1 hg2 (fun l => decide (l ∈ O))
      | proofQuery as t =>
        have hg1 : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m := hg
        have hg2 : ((t + o) :: as.map (· + o)).Nodup ∧ ∀ i ∈ (t + o) :: as.map (· + o), i < N :=
          WellFormed.shift h hg
        simp only [toCircuit, List.filterMap_cons, List.filterMap_nil, shift, toPlacedGate?]
        rw [dite_eq_left hg1, dite_eq_left hg2]
        simp only [Circuit.mapWires_cons, Circuit.mapWires_nil, Circuit.matrix_cons,
          Circuit.matrix_nil, one_mul]
        exact matrix_xorQuery_wireEmb_shift h as t hg1 hg2 (fun l => y.getD (binaryValue l) false)
    rw [List.map_cons,
      show g.shift o :: cs.map (shift o) = [g.shift o] ++ cs.map (shift o) from rfl,
      toCircuit_append, Circuit.matrix_append, ih hrest, hstep,
      show g :: cs = [g] ++ cs from rfl, toCircuit_append]
    conv_rhs =>
      rw [Circuit.mapWires, List.map_append]
      rw [← Circuit.mapWires, ← Circuit.mapWires, Circuit.matrix_append]

/-- Shifted well-formed dual-oracle gate codes have the exact same state action as `mapWires`. -/
theorem eval_toCircuit_map_shift {o m N : ℕ} (h : o + m ≤ N) (O : Set (List Bool)) (y : List Bool)
    {cs : List DualOracleGateCode} (hcs : ∀ g ∈ cs, WellFormed m g) :
    (toCircuit N O y (cs.map (shift o))).eval =
      ((toCircuit m O y cs).mapWires (blockEmb o h)).eval := by
  simp only [Circuit.eval, matrix_toCircuit_map_shift h O y hcs]

/-- Matrix equality for flat-mapped shifted copies of a dual-oracle circuit. -/
theorem matrix_toCircuit_flatMap_shift {ι : Type*} {m N : ℕ} (O : Set (List Bool)) (y : List Bool)
    {cs : List DualOracleGateCode} (hcs : ∀ g ∈ cs, WellFormed m g)
    (l : List ι) (off : ι → ℕ) (hoff : ∀ j ∈ l, off j + m ≤ N) :
    Circuit.matrix (toCircuit N O y (l.flatMap fun j => cs.map (shift (off j)))) =
      Circuit.matrix (l.attach.flatMap fun j =>
        (toCircuit m O y cs).mapWires (blockEmb (off j.1) (hoff j.1 j.2))) := by
  induction l with
  | nil => simp [toCircuit]
  | cons a l ih =>
    rw [List.flatMap_cons, toCircuit_append, Circuit.matrix_append, List.attach_cons,
      List.flatMap_cons, Circuit.matrix_append,
      matrix_toCircuit_map_shift (hoff a (List.mem_cons_self ..)) O y hcs]
    congr 1
    rw [ih fun j hj => hoff j (List.mem_cons_of_mem _ hj)]
    simp only [List.flatMap_map]

/-- Circuits with `extQueryCount = 0` do not depend on the external oracle `O`. -/
theorem toCircuit_congr_of_extQueryCount_eq_zero (m : ℕ) (O₁ O₂ : Set (List Bool)) (y : List Bool)
    {cs : List DualOracleGateCode} (h : extQueryCount cs = 0) :
    toCircuit m O₁ y cs = toCircuit m O₂ y cs := by
  refine List.filterMap_congr fun g hg => ?_
  have hnot := List.countP_eq_zero.mp h g hg
  cases g with
  | elem _ => rfl
  | extQuery _ _ => simp [isExtQuery] at hnot
  | proofQuery _ _ => rfl

/-- Circuits with `proofQueryCount = 0` do not depend on the proof `y`. -/
theorem toCircuit_congr_of_proofQueryCount_eq_zero (m : ℕ) (O : Set (List Bool))
    (y₁ y₂ : List Bool) {cs : List DualOracleGateCode} (h : proofQueryCount cs = 0) :
    toCircuit m O y₁ cs = toCircuit m O y₂ cs := by
  refine List.filterMap_congr fun g hg => ?_
  have hnot := List.countP_eq_zero.mp h g hg
  cases g with
  | elem _ => rfl
  | extQuery _ _ => rfl
  | proofQuery _ _ => simp [isProofQuery] at hnot

/-- External oracles agreeing on all strings of length at most `maxExtQueryLen cs` induce identical
circuits. -/
theorem toCircuit_congr_oracle (m : ℕ) {O₁ O₂ : Set (List Bool)} (y : List Bool)
    {cs : List DualOracleGateCode}
    (hO : ∀ g ∈ cs, ∀ as t, g = .extQuery as t → ∀ w : List Bool, w.length = as.length →
      (w ∈ O₁ ↔ w ∈ O₂)) :
    toCircuit m O₁ y cs = toCircuit m O₂ y cs := by
  refine List.filterMap_congr fun g hg => ?_
  cases g with
  | elem _ => rfl
  | proofQuery _ _ => rfl
  | extQuery as t =>
    simp only [toPlacedGate?]
    split_ifs with hwf
    · congr 1
      have hfun : (fun (a : Fin as.length → Bool) (_ : Fin 1) =>
          by classical exact decide (List.ofFn a ∈ O₁)) =
          (fun (a : Fin as.length → Bool) (_ : Fin 1) =>
          by classical exact decide (List.ofFn a ∈ O₂)) := by
        funext a _
        classical
        exact decide_eq_decide.mpr (hO _ hg as t rfl (List.ofFn a) List.length_ofFn)
      rw [hfun]
    · rfl

/-! ### Polynomial-Time Encoding Rules for `DualOracleGateCode` -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem toTupleEquiv_polyTime :
    ComputableInPolyTime toTupleEquiv enc
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem toTupleEquiv_symm_polyTime :
    ComputableInPolyTime toTupleEquiv.symm
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) enc :=
  ComputableInPolyTime.of_eq fun _ => by simp [enc]

@[fun_prop] theorem computableInPolyTime_elem {g : γ → GateCode}
    (hg : ComputableInPolyTime g encIn encGateCode) :
    ComputableInPolyTime (fun x => DualOracleGateCode.elem (g x)) encIn enc := by
  have h : ComputableInPolyTime (fun x => (false, (g x).1, (g x).2.1, (g x).2.2)) encIn
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
    fun_prop
  exact (toTupleEquiv_symm_polyTime.comp h).of_enc_eq fun x => by
    rcases hgx : g x with ⟨h', t', cs'⟩
    simp [hgx, toTupleEquiv]

@[fun_prop] theorem computableInPolyTime_extQuery {as : γ → List ℕ} {t : γ → ℕ}
    (has : ComputableInPolyTime as encIn (encList encUnary))
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => DualOracleGateCode.extQuery (as x) (t x)) encIn enc := by
  have h : ComputableInPolyTime (fun x => (true, false, t x, as x)) encIn
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
    fun_prop
  exact (toTupleEquiv_symm_polyTime.comp h).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_proofQuery {as : γ → List ℕ} {t : γ → ℕ}
    (has : ComputableInPolyTime as encIn (encList encUnary))
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => DualOracleGateCode.proofQuery (as x) (t x)) encIn enc := by
  have h : ComputableInPolyTime (fun x => (true, true, t x, as x)) encIn
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
    fun_prop
  exact (toTupleEquiv_symm_polyTime.comp h).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_shift {o : γ → ℕ} {g : γ → DualOracleGateCode}
    (ho : ComputableInPolyTime o encIn encUnary)
    (hg : ComputableInPolyTime g encIn enc) :
    ComputableInPolyTime (fun x => (g x).shift (o x)) encIn enc := by
  have htup : ComputableInPolyTime (fun x => toTupleEquiv (g x)) encIn
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
    toTupleEquiv_polyTime.comp hg
  have hshifted : ComputableInPolyTime
      (fun x => let p := toTupleEquiv (g x); (p.1, p.2.1, p.2.2.1 + o x, p.2.2.2.map (· + o x)))
      encIn (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
    fun_prop
  exact (toTupleEquiv_symm_polyTime.comp hshifted).of_enc_eq fun x => by
    cases hgx : g x with
    | elem c =>
      rcases c with ⟨b, t, cs⟩
      simp [hgx, toTupleEquiv, DualOracleGateCode.shift, GateCode.shift]
    | extQuery as t => simp [hgx, toTupleEquiv, DualOracleGateCode.shift]
    | proofQuery as t => simp [hgx, toTupleEquiv, DualOracleGateCode.shift]

end PolyTime

end DualOracleGateCode

/-! ### Classical Reversible Subroutines & Coherent Proof-Lookup Compilers -/

/-- Copy `len` bits starting at `src` into fresh zeroed wires starting at `dst`. -/
def copyBlockCodes (src dst len : ℕ) : List GateCode :=
  (List.range len).map fun i => (false, dst + i, [src + i])

theorem mem_copyBlockCodes {src dst len : ℕ} {g : GateCode} :
    g ∈ copyBlockCodes src dst len ↔ ∃ i < len, g = (false, dst + i, [src + i]) := by
  simp [copyBlockCodes, eq_comm]

theorem copyBlockCodes_eq (src dst len : ℕ) :
    copyBlockCodes src dst len = (List.range len).map fun i => (false, dst + i, [src + i]) := by
  rw [copyBlockCodes]

@[fun_prop] theorem computableInPolyTime_copyBlockCodes {γ : Type} {encIn : γ ↪ List Bool}
    {src dst len : γ → ℕ}
    (hsrc : ComputableInPolyTime src encIn encUnary)
    (hdst : ComputableInPolyTime dst encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => copyBlockCodes (src x) (dst x) (len x))
      encIn (encList encGateCode) := by
  unfold copyBlockCodes
  fun_prop

/-- Prepare `frame (w)` on `2 * len + 1` zeroed wires starting at `dst`, where `w` sits on
`src .. src + len - 1` (leaving `dst + 2 * len` at `false`). -/
def frameCopyCodes (src dst len : ℕ) : List GateCode :=
  (List.range len).flatMap fun i => [(false, dst + 2 * i, []), (false, dst + 2 * i + 1, [src + i])]

@[fun_prop] theorem computableInPolyTime_frameCopyCodes {γ : Type} {encIn : γ ↪ List Bool}
    {src dst len : γ → ℕ}
    (hsrc : ComputableInPolyTime src encIn encUnary)
    (hdst : ComputableInPolyTime dst encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => frameCopyCodes (src x) (dst x) (len x))
      encIn (encList encGateCode) := by
  unfold frameCopyCodes
  fun_prop

/-- Running classical codes in reverse equals `classicalUnrun`. -/
theorem classicalRun_reverse_eq_classicalUnrun {m : ℕ} (gs : List GateCode) (x : Fin m → Bool) :
    GateCode.classicalRun gs.reverse x = GateCode.classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, GateCode.classicalRun_append, ih, GateCode.classicalUnrun_cons]
    rfl

theorem isClassical_reverse {m : ℕ} {gs : List GateCode} (h : GateCode.IsClassical m gs) :
    GateCode.IsClassical m gs.reverse :=
  fun g hg => h g (List.mem_reverse.mp hg)

/-- `IsClassical` for `copyBlockCodes` when `[src, src + len)` and `[dst, dst + len)` are disjoint
and below `W`. -/
theorem isClassical_copyBlockCodes {W src dst len : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (hsrc : src + len ≤ W) (hdst : dst + len ≤ W) :
    GateCode.IsClassical W (copyBlockCodes src dst len) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp; omega
  · simp; omega

/-- Action of `copyBlockCodes` on any bit `p`. -/
theorem readBit_classicalRun_copyBlockCodes {W src dst len : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (hsrc : src + len ≤ W) (hdst : dst + len ≤ W)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (copyBlockCodes src dst len) X) p =
      if dst ≤ p ∧ p < dst + len then readBit X p ^^ readBit X (src + (p - dst))
      else readBit X p := by
  have hread : ∀ g ∈ copyBlockCodes src dst len, ∀ g' ∈ copyBlockCodes src dst len,
      g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    simp; omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem (isClassical_copyBlockCodes hdisj hsrc hdst)
    hread, copyBlockCodes, List.foldl_map]
  by_cases hp : dst ≤ p ∧ p < dst + len
  · rw [ite_eq_left hp, GateCode.foldl_xor_range len (p - dst) _ _ fun i hi hne => by
      simp [show p ≠ dst + i by omega]]
    have hlt : p - dst < len := by omega
    have hpeq : decide (p = dst + (p - dst)) = true := decide_eq_true (by omega)
    simp only [hlt, GateCode.target_mk, GateCode.controls_mk, hpeq, decide_true, Bool.true_and,
      List.all_cons, List.all_nil, Bool.and_true]
  · rw [ite_eq_right hp, GateCode.foldl_xor_range len len _ _ fun i hi _ => by
      simp [show p ≠ dst + i by omega]]
    simp

/-- `IsClassical` for `frameCopyCodes`. -/
theorem isClassical_frameCopyCodes {W src dst len : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + 2 * len + 1 ≤ src)
    (hsrc : src + len ≤ W) (hdst : dst + 2 * len + 1 ≤ W) :
    GateCode.IsClassical W (frameCopyCodes src dst len) := by
  refine GateCode.IsClassical.flatMap fun i hi => ?_
  have hi' := List.mem_range.mp hi
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · refine ⟨rfl, by simp, ?_, ?_⟩
    · simp; omega
    · simp; omega

/-- Every gate in `frameCopyCodes src dst len` has target `≥ dst`. -/
theorem mem_frameCopyCodes_target_ge {src dst len : ℕ} {g : GateCode}
    (hg : g ∈ frameCopyCodes src dst len) : dst ≤ g.target := by
  obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp
  · simp; omega

/-- Every gate in `frameCopyCodes src dst len` has target `< dst + 2 * len + 1`. -/
theorem mem_frameCopyCodes_target_lt {src dst len : ℕ} {g : GateCode}
    (hg : g ∈ frameCopyCodes src dst len) : g.target < dst + 2 * len + 1 := by
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
  have := List.mem_range.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp; omega
  · simp; omega

/-- Every control wire of a gate in `frameCopyCodes src dst len` is `< src + len`. -/
theorem mem_frameCopyCodes_control_lt {src dst len : ℕ} {g : GateCode}
    (hg : g ∈ frameCopyCodes src dst len) {c : ℕ} (hc : c ∈ g.controls) : c < src + len := by
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
  have := List.mem_range.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · simp at hc
  · simp only [GateCode.controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hc
    omega

/-- Action of `frameCopyCodes` on any bit `p`, assuming `[dst, dst + 2*len]` starts at `false`. -/
theorem readBit_classicalRun_frameCopyCodes {W src dst len : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + 2 * len + 1 ≤ src)
    (hsrc : src + len ≤ W) (hdst : dst + 2 * len + 1 ≤ W)
    (X : Fin W → Bool) (hzero : ∀ j < 2 * len + 1, readBit X (dst + j) = false) (p : ℕ) :
    readBit (GateCode.classicalRun (frameCopyCodes src dst len) X) p =
      if dst ≤ p ∧ p < dst + 2 * len + 1 then
        (frame ((List.range len).map fun i => readBit X (src + i))).getD (p - dst) false
      else readBit X p := by
  have hread : ∀ g ∈ frameCopyCodes src dst len, ∀ g' ∈ frameCopyCodes src dst len,
      g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg'
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hg'
    rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;> simp <;> omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem (isClassical_frameCopyCodes hdisj hsrc hdst)
    hread, frameCopyCodes, List.foldl_flatMap]
  have hstep : ∀ (b : Bool) (i : ℕ),
      ([(false, dst + 2 * i, []), (false, dst + 2 * i + 1, [src + i])] : List GateCode).foldl
        (fun b g => b ^^ (decide (p = g.target) && g.controls.all (readBit X))) b =
      (b ^^ (decide (p = dst + 2 * i) ^^
        (decide (p = dst + 2 * i + 1) && readBit X (src + i)))) := by
    intro b i
    simp only [List.foldl_cons, List.foldl_nil, GateCode.target_mk, GateCode.controls_mk,
      List.all_nil, List.all_cons, Bool.and_true]
    exact Bool.xor_assoc _ _ _
  simp only [hstep]
  have hframe_getD (k : ℕ) (hk : k < 2 * len + 1) :
      (frame ((List.range len).map fun i => readBit X (src + i))).getD k false =
        if k = 2 * len then false
        else if k % 2 = 0 then true
        else readBit X (src + k / 2) := by
    have haux : ∀ (l : List Bool) (j : ℕ), j < 2 * l.length + 1 →
        (frame l).getD j false =
          if j = 2 * l.length then false
          else if j % 2 = 0 then true
          else l.getD (j / 2) false := by
      intro l
      induction l with
      | nil =>
        intro j hj
        have hj0 : j = 0 := by simp only [List.length_nil] at hj; omega
        subst hj0; simp
      | cons a l ih =>
        intro j hj
        rcases j with _ | _ | j'
        · simp
        · simp only [frame_cons, List.getD_cons_succ, List.getD_cons_zero, List.length_cons]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rfl
        · rw [frame_cons]
          have hlt : j' < 2 * l.length + 1 := by simp at hj; omega
          have h1 : (true :: a :: frame l).getD (j' + 2) false = (frame l).getD j' false := rfl
          rw [h1, ih j' hlt]
          have hdiv : (j' + 2) / 2 = j' / 2 + 1 := by omega
          have hmod : (j' + 2) % 2 = j' % 2 := by omega
          have hlen' : 2 * (a :: l).length = 2 * l.length + 2 := by simp; omega
          simp only [hdiv, hmod, hlen', show j' + 2 = 2 * l.length + 2 ↔ j' = 2 * l.length by omega]
          rfl
    have h := haux ((List.range len).map fun i => readBit X (src + i)) k (by simpa using hk)
    rw [List.length_map, List.length_range] at h
    rw [h]
    split_ifs with h1 h2
    · rfl
    · rfl
    · have hlt : k / 2 < len := by omega
      simp [List.getD_eq_getElem?_getD, hlt]
  by_cases hp : dst ≤ p ∧ p < dst + 2 * len + 1
  · rw [ite_eq_left hp, hframe_getD (p - dst) (by omega)]
    have hX0 : readBit X p = false := by
      simpa [show dst + (p - dst) = p by omega] using hzero (p - dst) (by omega)
    rw [hX0]
    by_cases hlast : p - dst = 2 * len
    · rw [ite_eq_left hlast, GateCode.foldl_xor_range len len _ _ fun i hi _ => by
        simp [show p ≠ dst + 2 * i by omega, show p ≠ dst + 2 * i + 1 by omega]]
      simp
    · rw [ite_eq_right hlast]
      set i₀ := (p - dst) / 2
      have hi₀ : i₀ < len := by omega
      rw [GateCode.foldl_xor_range len i₀ _ _ fun i hi hne => by
        simp [show p ≠ dst + 2 * i by omega, show p ≠ dst + 2 * i + 1 by omega]]
      by_cases heven : (p - dst) % 2 = 0
      · rw [ite_eq_left heven]
        simp [hi₀, show p = dst + 2 * i₀ by omega]
      · rw [ite_eq_right heven]
        simp [hi₀, show p = dst + 2 * i₀ + 1 by omega]
  · rw [ite_eq_right hp, GateCode.foldl_xor_range len len _ _ fun i hi _ => by
      simp [show p ≠ dst + 2 * i by omega, show p ≠ dst + 2 * i + 1 by omega]]
    simp

/-- Reversible address-matching circuit: using `addrWires.length + 1` ancillas starting at
`ancStart` (all initially `false`), sets wire `ancStart + addrWires.length` to
`decide (addrWires.map (readBit X) = bits)` while leaving all wires outside
`ancStart .. ancStart + addrWires.length` untouched. -/
@[expose] def matchAddrCodes (addrWires : List ℕ) (bits : List Bool) (ancStart : ℕ) :
    List GateCode :=
  (false, ancStart, []) ::
    (addrWires.zip bits).zipIdx.flatMap fun p =>
      if p.1.2 then
        [(false, ancStart + p.2 + 1, [ancStart + p.2, p.1.1])]
      else
        [(false, p.1.1, []),
         (false, ancStart + p.2 + 1, [ancStart + p.2, p.1.1]),
         (false, p.1.1, [])]

/-- Structural expansion of `matchAddrCodes`. -/
theorem matchAddrCodes_eq_cons_flatMap (addrWires : List ℕ) (bits : List Bool) (ancStart : ℕ) :
    matchAddrCodes addrWires bits ancStart =
      (false, ancStart, []) ::
        (addrWires.zip bits).zipIdx.flatMap fun p =>
          if p.1.2 then [(false, ancStart + p.2 + 1, [ancStart + p.2, p.1.1])]
          else [(false, p.1.1, []), (false, ancStart + p.2 + 1, [ancStart + p.2, p.1.1]),
            (false, p.1.1, [])] := rfl

/-- Every gate in `matchAddrCodes` is well-formed classical when `addrWires` are disjoint from
`ancStart .. ancStart + addrWires.length` and all wires are `< W`. -/
theorem isClassical_matchAddrCodes {W ancStart : ℕ} {addrWires : List ℕ} {bits : List Bool}
    (haddr : ∀ a ∈ addrWires, a < W)
    (hdisj : ∀ a ∈ addrWires, a < ancStart ∨ ancStart + addrWires.length < a)
    (hanc : ancStart + addrWires.length < W) :
    GateCode.IsClassical W (matchAddrCodes addrWires bits ancStart) := by
  rw [matchAddrCodes, GateCode.IsClassical.cons]
  refine ⟨⟨rfl, by simp [GateCode.WellFormed]; omega⟩, GateCode.IsClassical.flatMap fun p hp => ?_⟩
  have hp_lt : p.2 < (addrWires.zip bits).length := by
    simpa only [Nat.zero_add] using (List.mem_zipIdx hp).2.1
  have hp_mem : p.1 ∈ addrWires.zip bits := by
    have hget := (List.mem_zipIdx hp).2.2
    simp only [Nat.sub_zero] at hget
    rw [hget]
    exact List.getElem_mem hp_lt
  have ha_mem : p.1.1 ∈ addrWires := (List.of_mem_zip hp_mem).1
  have ha_lt : p.1.1 < W := haddr p.1.1 ha_mem
  have ha_disj := hdisj p.1.1 ha_mem
  have hzip_le : (addrWires.zip bits).length ≤ addrWires.length := by simp
  split_ifs
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp; omega
    · simp; omega
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨rfl, by simp [GateCode.WellFormed, ha_lt]⟩
    · refine ⟨rfl, by simp, ?_, ?_⟩
      · simp; omega
      · simp; omega
    · exact ⟨rfl, by simp [GateCode.WellFormed, ha_lt]⟩

/-- Action of `matchAddrCodes` on a basis string whose ancillas `ancStart .. ancStart + k` are
`false`: leaves every wire outside `[ancStart, ancStart + k]` unchanged, and writes the match flag
`decide (addrWires.map (readBit X) = bits)` onto wire `ancStart + addrWires.length`. -/
theorem readBit_classicalRun_matchAddrCodes {W ancStart : ℕ} {addrWires : List ℕ} {bits : List Bool}
    (hlen : bits.length = addrWires.length)
    (haddr : ∀ a ∈ addrWires, a < W)
    (hdisj : ∀ a ∈ addrWires, a < ancStart ∨ ancStart + addrWires.length < a)
    (hanc : ancStart + addrWires.length < W)
    (X : Fin W → Bool) (hzero : ∀ j ≤ addrWires.length, readBit X (ancStart + j) = false) :
    (∀ p, p < ancStart ∨ ancStart + addrWires.length < p →
      readBit (GateCode.classicalRun (matchAddrCodes addrWires bits ancStart) X) p = readBit X p) ∧
    readBit (GateCode.classicalRun (matchAddrCodes addrWires bits ancStart) X)
      (ancStart + addrWires.length) = decide (addrWires.map (readBit X) = bits) := by
  -- Prove by induction on the prefix length `k` of `addrWires.zip bits`.
  let stepCodes : (ℕ × Bool) × ℕ → List GateCode := fun p =>
    if p.1.2 then
      [(false, ancStart + p.2 + 1, [ancStart + p.2, p.1.1])]
    else
      [(false, p.1.1, []),
       (false, ancStart + p.2 + 1, [ancStart + p.2, p.1.1]),
       (false, p.1.1, [])]
  let X₀ := GateCode.classicalStep (false, ancStart, []) X
  have hX₀_ne (p : ℕ) (hp : p ≠ ancStart) : readBit X₀ p = readBit X p := by
    simp [X₀, GateCode.readBit_classicalStep, hp]
  have hX₀_self : readBit X₀ ancStart = true := by
    have h0 : readBit X ancStart = false := by simpa using hzero 0 (Nat.zero_le _)
    simp [X₀, GateCode.readBit_classicalStep, show ancStart < W by omega, h0]
  have hprefix : ∀ (l : List (ℕ × Bool)),
      (∀ pair ∈ l, pair.1 < W ∧ (pair.1 < ancStart ∨ ancStart + addrWires.length < pair.1)) →
      l.length ≤ addrWires.length →
      (∀ p, p < ancStart ∨ ancStart + l.length < p →
        readBit (GateCode.classicalRun (l.zipIdx.flatMap stepCodes) X₀) p = readBit X₀ p) ∧
      readBit (GateCode.classicalRun (l.zipIdx.flatMap stepCodes) X₀) (ancStart + l.length) =
        l.all (fun pair => decide (readBit X pair.1 = pair.2)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨fun _ _ => rfl, ?_⟩
      simpa using hX₀_self
    | append_singleton l pair ih =>
      intro hl hlen_l
      simp only [List.length_append, List.length_singleton] at hlen_l
      have hl' : ∀ q ∈ l, q.1 < W ∧ (q.1 < ancStart ∨ ancStart + addrWires.length < q.1) :=
        fun q hq => hl q (List.mem_append_left _ hq)
      have hpair := hl pair (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨ih_out, ih_flag⟩ := ih hl' (by omega)
      set Y := GateCode.classicalRun (l.zipIdx.flatMap stepCodes) X₀
      have hrun_eq : GateCode.classicalRun ((l ++ [pair]).zipIdx.flatMap stepCodes) X₀ =
          GateCode.classicalRun (stepCodes (pair, l.length)) Y := by
        rw [List.zipIdx_append, List.flatMap_append, GateCode.classicalRun_append]
        simp [Y]
      rw [hrun_eq]
      have hY_next : readBit Y (ancStart + l.length + 1) = false := by
        rw [ih_out _ (Or.inr (by omega)), hX₀_ne _ (by omega),
          show ancStart + l.length + 1 = ancStart + (l.length + 1) by omega]
        exact hzero (l.length + 1) (by omega)
      have hY_pair : readBit Y pair.1 = readBit X pair.1 := by
        have hdisj_p : pair.1 < ancStart ∨ ancStart + l.length < pair.1 := by
          rcases hpair.2 with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        rw [ih_out pair.1 hdisj_p, hX₀_ne _ (by rcases hpair.2 with h | h <;> omega)]
      have hlt_tgt : ancStart + l.length + 1 < W := by omega
      have hne_pa : pair.1 ≠ ancStart + l.length := by rcases hpair.2 with h | h <;> omega
      have hne_pt : pair.1 ≠ ancStart + l.length + 1 := by rcases hpair.2 with h | h <;> omega
      have hstep_read : ∀ p, readBit (GateCode.classicalRun (stepCodes (pair, l.length)) Y) p =
          if p = ancStart + l.length + 1 then
            readBit Y (ancStart + l.length) && decide (readBit Y pair.1 = pair.2)
          else readBit Y p := by
        intro p
        dsimp only [stepCodes]
        cases hpb : pair.2
        · simp only [Bool.false_eq_true, ↓reduceIte, GateCode.classicalRun_cons,
            GateCode.classicalRun_nil, GateCode.readBit_classicalStep, hpair.1, hlt_tgt,
            and_true, GateCode.target_mk, GateCode.controls_mk, List.all_nil, List.all_cons,
            Bool.and_true]
          by_cases hpt : p = ancStart + l.length + 1
          · subst hpt
            simp [hne_pt.symm, hne_pa.symm, hY_next]
          · by_cases hpp : p = pair.1
            · subst hpp
              simp [hpt]
            · simp [hpt, hpp]
        · simp only [↓reduceIte, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
            GateCode.readBit_classicalStep, hlt_tgt, and_true, GateCode.target_mk,
            GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
          by_cases hpt : p = ancStart + l.length + 1
          · subst hpt
            simp [hY_next]
          · simp [hpt]
      refine ⟨fun p hp => ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hp
        rw [hstep_read p, ite_eq_right (by omega), ih_out p (by omega)]
      · simp only [List.length_append, List.length_singleton, List.all_append, List.all_cons,
          List.all_nil, Bool.and_true]
        rw [← Nat.add_assoc, hstep_read, ite_eq_left rfl, ih_flag, hY_pair]
  have hzip_len : (addrWires.zip bits).length = addrWires.length := by simp [hlen]
  have hzip_ok : ∀ pair ∈ addrWires.zip bits,
      pair.1 < W ∧ (pair.1 < ancStart ∨ ancStart + addrWires.length < pair.1) := by
    intro pair hp
    have hm := (List.of_mem_zip hp).1
    exact ⟨haddr _ hm, hdisj _ hm⟩
  obtain ⟨hout, hflag⟩ := hprefix (addrWires.zip bits) hzip_ok hzip_len.le
  rw [hzip_len] at hout hflag
  have hall_iff : (addrWires.zip bits).all (fun pair => decide (readBit X pair.1 = pair.2)) =
      decide (addrWires.map (readBit X) = bits) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      apply List.ext_getElem (by simp [hlen])
      intro i hi₁ hi₂
      have hmem : (addrWires[i]'(by simpa using hi₁), bits[i]'hi₂) ∈ addrWires.zip bits := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hlen]; omega, by simp⟩
      simpa using hall _ hmem
    · intro heq pair hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hi1 : i < addrWires.length := by simp at hi; omega
      have hi2 : i < bits.length := by omega
      have hpair : pair = (addrWires[i]'hi1, bits[i]'hi2) := by
        simpa [List.getElem_zip] using hget.symm
      rw [hpair]
      have := congrArg (fun l => l[i]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        Option.map_some, Option.some.injEq] at this
      exact this
  refine ⟨fun p hp => ?_, ?_⟩
  · change readBit (GateCode.classicalRun ((addrWires.zip bits).zipIdx.flatMap stepCodes) X₀) p = _
    rw [hout p hp, hX₀_ne p (by omega)]
  · change readBit (GateCode.classicalRun ((addrWires.zip bits).zipIdx.flatMap stepCodes) X₀)
      (ancStart + addrWires.length) = _
    rw [hflag, hall_iff]

/-- Generic compute-act-uncompute lemma for a single classical gate `act` targeting `target`,
where `gs` never reads or writes `target`. -/
theorem readBit_classicalRun_compute_act_uncompute {W target : ℕ}
    {gs : List GateCode} {act : GateCode}
    (hgs : GateCode.IsClassical W gs)
    (hact : act.1 = false ∧ act.WellFormed W ∧ act.target = target)
    (hno_t : ∀ g ∈ gs, g.target ≠ target ∧ target ∉ g.controls)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (gs ++ [act] ++ gs.reverse) X) p =
      if p = target then
        readBit X target ^^ act.controls.all (readBit (GateCode.classicalRun gs X))
      else readBit X p := by
  have ht_lt : target < W := by
    rcases act with ⟨b, t, cs⟩
    obtain ⟨rfl, hwf, rfl⟩ := hact
    exact hwf.2.2 t (List.mem_cons_self ..)
  set Y := GateCode.classicalRun gs X
  set Z := GateCode.classicalStep act Y
  have hY_t : readBit Y target = readBit X target :=
    GateCode.readBit_classicalRun_of_forall_ne (fun g hg => (hno_t g hg).1) X
  have hZ_eq : Z = Function.update Y ⟨target, ht_lt⟩ (readBit Z target) := by
    apply funext_readBit
    intro c
    by_cases hc : c = target
    · rcases hc with rfl
      rw [readBit_of_lt _ ht_lt, readBit_of_lt _ ht_lt, Function.update_self]
    · have hZc : readBit Z c = readBit Y c := by
        simp [Z, GateCode.readBit_classicalStep, hact.2.2, hc]
      rw [hZc]
      by_cases hcW : c < W
      · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
          Function.update_of_ne (by simp [Fin.ext_iff, hc])]
      · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
  let e : Fin 1 ↪ Fin W := ⟨fun _ => ⟨target, ht_lt⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  have hZ_glue : Z = glue e (fun _ => readBit Z target) Y := by
    conv_lhs => rw [hZ_eq]
    funext j
    by_cases hj : j = ⟨target, ht_lt⟩
    · subst hj
      have : (⟨target, ht_lt⟩ : Fin W) = e 0 := rfl
      rw [Function.update_self, this, glue_apply_emb]
    · rw [Function.update_of_ne hj, glue_of_not _ _ _ fun i => by
        rw [Subsingleton.elim i 0]; exact Ne.symm hj]
  have hcomm : GateCode.classicalRun gs.reverse Z =
      glue e (fun _ => readBit Z target) (GateCode.classicalRun gs.reverse Y) := by
    conv_lhs => rw [hZ_glue]
    refine GateCode.classicalRun_glue e ?_ ?_ _ Y
    · intro g hg i
      exact (hno_t g (List.mem_reverse.mp hg)).1.symm
    · intro g hg i
      exact (hno_t g (List.mem_reverse.mp hg)).2
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append,
    show GateCode.classicalRun [act] Y = Z from rfl, hcomm,
    classicalRun_reverse_eq_classicalUnrun, GateCode.classicalUnrun_classicalRun hgs]
  by_cases hp : p = target
  · rcases hp.symm with rfl
    rw [ite_eq_left rfl,
      show readBit (glue e (fun _ => readBit Z target) X) target = readBit Z target by
        rw [show target = (e 0 : ℕ) from rfl, readBit_fin, glue_apply_emb]]
    simp [Z, GateCode.readBit_classicalStep, hact.2.2, ht_lt, hY_t]
  · rw [ite_eq_right hp, GateCode.readBit_glue_of_forall_ne e _ X fun i => Ne.symm hp]

/-- Coherent classical circuit compiling a `.proofQuery addrWires target` for a fixed sparse subset
`S : List ℕ` (with `y^S_j = decide (j ∈ S)`), using `addrWires.length + 1` ancillas at
`ancStart`. -/
@[expose] def compileSparseProofQuery (addrWires : List ℕ) (target ancStart : ℕ) (S : List ℕ) :
    List GateCode :=
  S.flatMap fun idx =>
    if idx < 2 ^ addrWires.length then
      let m := matchAddrCodes addrWires (binaryWord addrWires.length idx) ancStart
      m ++ [(false, target, [ancStart + addrWires.length])] ++ m.reverse
    else []

/-- Structural expansion of `compileSparseProofQuery`. -/
theorem compileSparseProofQuery_eq_flatMap (addrWires : List ℕ) (target ancStart : ℕ)
    (S : List ℕ) :
    compileSparseProofQuery addrWires target ancStart S =
      S.flatMap fun idx =>
        if idx < 2 ^ addrWires.length then
          let m := matchAddrCodes addrWires (binaryWord addrWires.length idx) ancStart
          m ++ [(false, target, [ancStart + addrWires.length])] ++ m.reverse
        else [] := rfl

/-- Coherent classical circuit compiling a `.proofQuery addrWires target` when the explicit proof of
length `proofLen` sits on wires `proofStart .. proofStart + proofLen - 1`. -/
@[expose] def compileExplicitProofQuery
    (addrWires : List ℕ) (target proofStart proofLen ancStart : ℕ) :
    List GateCode :=
  (List.range proofLen).flatMap fun j =>
    if j < 2 ^ addrWires.length then
      let m := matchAddrCodes addrWires (binaryWord addrWires.length j) ancStart
      m ++ [(false, target, [ancStart + addrWires.length, proofStart + j])] ++ m.reverse
    else []

/-- Structural expansion of `compileExplicitProofQuery`. -/
theorem compileExplicitProofQuery_eq_flatMap
    (addrWires : List ℕ) (target proofStart proofLen ancStart : ℕ) :
    compileExplicitProofQuery addrWires target proofStart proofLen ancStart =
      (List.range proofLen).flatMap fun j =>
        if j < 2 ^ addrWires.length then
          let m := matchAddrCodes addrWires (binaryWord addrWires.length j) ancStart
          m ++ [(false, target, [ancStart + addrWires.length, proofStart + j])] ++ m.reverse
        else [] := rfl

/-- `compileSparseProofQuery` is well-formed classical. -/
theorem isClassical_compileSparseProofQuery {W target ancStart : ℕ} {addrWires S : List ℕ}
    (ht : target < W)
    (ht_disj : target < ancStart ∨ ancStart + addrWires.length < target)
    (haddr : ∀ a ∈ addrWires, a < W)
    (hdisj : ∀ a ∈ addrWires, a < ancStart ∨ ancStart + addrWires.length < a)
    (hanc : ancStart + addrWires.length < W) :
    GateCode.IsClassical W (compileSparseProofQuery addrWires target ancStart S) := by
  refine GateCode.IsClassical.flatMap fun idx _ => ?_
  split_ifs
  · have hm := isClassical_matchAddrCodes (bits := binaryWord addrWires.length idx) haddr hdisj hanc
    refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨hm, ?_⟩,
      isClassical_reverse hm⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp; omega
    · simp; omega
  · intro _ hg; simp at hg

/-- Helper: gates of `matchAddrCodes` never touch a wire outside `addrWires` and
`[ancStart, ancStart + addrWires.length]`. -/
private theorem matchAddrCodes_disjoint_wire {ancStart target : ℕ} {addrWires : List ℕ}
    {bits : List Bool} (ht_not : target ∉ addrWires)
    (ht_disj : target < ancStart ∨ ancStart + addrWires.length < target) :
    ∀ g ∈ matchAddrCodes addrWires bits ancStart, g.target ≠ target ∧ target ∉ g.controls := by
  intro g hg
  rw [matchAddrCodes] at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · simp; omega
  · obtain ⟨p, hp, hg⟩ := List.mem_flatMap.mp hg
    have hp_lt : p.2 < (addrWires.zip bits).length := by
      simpa only [Nat.zero_add] using (List.mem_zipIdx hp).2.1
    have hp_mem : p.1 ∈ addrWires.zip bits := by
      have hget := (List.mem_zipIdx hp).2.2
      simp only [Nat.sub_zero] at hget
      rw [hget]
      exact List.getElem_mem hp_lt
    have ha_mem : p.1.1 ∈ addrWires := (List.of_mem_zip hp_mem).1
    have ha_ne : p.1.1 ≠ target := fun h => ht_not (h ▸ ha_mem)
    have hzip_le : (addrWires.zip bits).length ≤ addrWires.length := by simp
    split_ifs at hg
    · obtain rfl := List.mem_singleton.mp hg
      simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons, List.not_mem_nil,
        or_false, not_or]
      exact ⟨by omega, by omega, ha_ne.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨ha_ne, by simp⟩
      · simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons, List.not_mem_nil,
          or_false, not_or]
        exact ⟨by omega, by omega, ha_ne.symm⟩
      · exact ⟨ha_ne, by simp⟩

/-- **Exact coherent simulation of a sparse proof query**: for `S.Nodup`, running
`compileSparseProofQuery` on a basis state with zeroed ancillas flips `target` iff
`binaryValue (addrWires.map readBit) ∈ S` and restores all ancillas to `false`. -/
theorem readBit_classicalRun_compileSparseProofQuery {W target ancStart : ℕ}
    {addrWires S : List ℕ} (hS : S.Nodup)
    (ht : target < W) (ht_not : target ∉ addrWires)
    (ht_disj : target < ancStart ∨ ancStart + addrWires.length < target)
    (haddr : ∀ a ∈ addrWires, a < W)
    (hdisj : ∀ a ∈ addrWires, a < ancStart ∨ ancStart + addrWires.length < a)
    (hanc : ancStart + addrWires.length < W)
    (X : Fin W → Bool) (hzero : ∀ j ≤ addrWires.length, readBit X (ancStart + j) = false)
    (p : ℕ) :
    readBit (GateCode.classicalRun (compileSparseProofQuery addrWires target ancStart S) X) p =
      if p = target then
        readBit X target ^^ decide (binaryValue (addrWires.map (readBit X)) ∈ S)
      else readBit X p := by
  induction S generalizing X p with
  | nil => by_cases hpt : p = target <;> simp [compileSparseProofQuery, hpt]
  | cons idx S ih =>
    obtain ⟨hidx_not, hS'⟩ := List.nodup_cons.mp hS
    rw [compileSparseProofQuery, List.flatMap_cons, GateCode.classicalRun_append]
    set X₁ := GateCode.classicalRun (if idx < 2 ^ addrWires.length then
      let m := matchAddrCodes addrWires (binaryWord addrWires.length idx) ancStart
      m ++ [(false, target, [ancStart + addrWires.length])] ++ m.reverse else []) X
    have hX₁ : ∀ q, readBit X₁ q =
        if q = target then
          readBit X target ^^ decide (binaryValue (addrWires.map (readBit X)) = idx)
        else readBit X q := by
      intro q
      dsimp only [X₁]
      by_cases hlt : idx < 2 ^ addrWires.length
      · rw [ite_eq_left hlt]
        have hm := isClassical_matchAddrCodes
          (bits := binaryWord addrWires.length idx) haddr hdisj hanc
        have hact : ((false, target, [ancStart + addrWires.length]) : GateCode).1 = false ∧
            GateCode.WellFormed W (false, target, [ancStart + addrWires.length]) ∧
            GateCode.target (false, target, [ancStart + addrWires.length]) = target :=
          ⟨rfl, ⟨by simp, by simp; omega, by simp; omega⟩, rfl⟩
        rw [readBit_classicalRun_compute_act_uncompute hm hact
          (matchAddrCodes_disjoint_wire ht_not ht_disj) X q]
        by_cases hqt : q = target
        · rcases hqt with rfl
          rw [ite_eq_left rfl, ite_eq_left rfl]
          simp only [GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
          rw [(readBit_classicalRun_matchAddrCodes (length_binaryWord hlt) haddr hdisj hanc X
            hzero).2]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro h; rw [h, binaryValue_binaryWord]
          · intro h
            exact binaryValue_injective_of_length_eq (by simp [length_binaryWord hlt])
              (by rw [h, binaryValue_binaryWord])
        · rw [ite_eq_right hqt, ite_eq_right hqt]
      · rw [ite_eq_right hlt, GateCode.classicalRun_nil]
        have hne : binaryValue (addrWires.map (readBit X)) ≠ idx := by
          have := binaryValue_lt_two_pow (addrWires.map (readBit X))
          rw [List.length_map] at this
          omega
        by_cases hqt : q = target <;> simp [hqt, hne]
    have hX₁_zero : ∀ j ≤ addrWires.length, readBit X₁ (ancStart + j) = false := fun j hj => by
      rw [hX₁, ite_eq_right (by omega)]; exact hzero j hj
    have hX₁_addr : addrWires.map (readBit X₁) = addrWires.map (readBit X) := by
      refine List.map_congr_left fun a ha => ?_
      rw [hX₁, ite_eq_right (show a ≠ target from fun h => ht_not (h ▸ ha))]
    change readBit (GateCode.classicalRun
      (compileSparseProofQuery addrWires target ancStart S) X₁) p = _
    rw [ih hS' X₁ hX₁_zero p, hX₁_addr]
    by_cases hpt : p = target
    · rcases hpt.symm with rfl
      rw [ite_eq_left rfl, ite_eq_left rfl, hX₁ target, ite_eq_left rfl, Bool.xor_assoc]
      congr 1
      by_cases heq : binaryValue (addrWires.map (readBit X)) = idx
      · simp [heq, hidx_not]
      · simp [heq]
    · rw [ite_eq_right hpt, ite_eq_right hpt, hX₁ p, ite_eq_right hpt]

/-- `compileExplicitProofQuery` is well-formed classical. -/
theorem isClassical_compileExplicitProofQuery {W target proofStart proofLen ancStart : ℕ}
    {addrWires : List ℕ}
    (ht : target < W)
    (ht_disj : target < ancStart ∨ ancStart + addrWires.length < target)
    (ht_proof : target < proofStart ∨ proofStart + proofLen ≤ target)
    (hproof : proofStart + proofLen ≤ W)
    (hproof_anc : proofStart + proofLen ≤ ancStart ∨ ancStart + addrWires.length < proofStart)
    (haddr : ∀ a ∈ addrWires, a < W)
    (hdisj : ∀ a ∈ addrWires, a < ancStart ∨ ancStart + addrWires.length < a)
    (hanc : ancStart + addrWires.length < W) :
    GateCode.IsClassical W
      (compileExplicitProofQuery addrWires target proofStart proofLen ancStart) := by
  refine GateCode.IsClassical.flatMap fun j hj => ?_
  have hj' := List.mem_range.mp hj
  split_ifs
  · have hm := isClassical_matchAddrCodes
      (bits := binaryWord addrWires.length j) haddr hdisj hanc
    refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨hm, ?_⟩,
      isClassical_reverse hm⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp; omega
    · simp; omega
  · intro _ hg; simp at hg

/-- **Exact coherent simulation of a proof query from explicit proof wires**: when wires
`proofStart .. proofStart + proofLen - 1` hold `y` (disjoint from `target` and ancillas),
`compileExplicitProofQuery` flips `target` iff `y.getD (binaryValue (addrWires.map readBit)) false`
is `true`, and restores all ancillas to `false`. -/
theorem readBit_classicalRun_compileExplicitProofQuery {W target proofStart proofLen ancStart : ℕ}
    {addrWires : List ℕ}
    (ht : target < W) (ht_not : target ∉ addrWires)
    (ht_disj : target < ancStart ∨ ancStart + addrWires.length < target)
    (ht_proof : target < proofStart ∨ proofStart + proofLen ≤ target)
    (hproof : proofStart + proofLen ≤ W)
    (hproof_anc : proofStart + proofLen ≤ ancStart ∨ ancStart + addrWires.length < proofStart)
    (haddr : ∀ a ∈ addrWires, a < W)
    (hdisj : ∀ a ∈ addrWires, a < ancStart ∨ ancStart + addrWires.length < a)
    (hanc : ancStart + addrWires.length < W)
    (X : Fin W → Bool) (hzero : ∀ j ≤ addrWires.length, readBit X (ancStart + j) = false)
    (p : ℕ) :
    readBit (GateCode.classicalRun
        (compileExplicitProofQuery addrWires target proofStart proofLen ancStart) X) p =
      if p = target then
        readBit X target ^^
          (((List.range proofLen).map fun j => readBit X (proofStart + j)).getD
            (binaryValue (addrWires.map (readBit X))) false)
      else readBit X p := by
  have haux : ∀ k ≤ proofLen, ∀ (Y : Fin W → Bool),
      (∀ j ≤ addrWires.length, readBit Y (ancStart + j) = false) →
      ∀ q, readBit (GateCode.classicalRun ((List.range k).flatMap fun j =>
        if j < 2 ^ addrWires.length then
          let m := matchAddrCodes addrWires (binaryWord addrWires.length j) ancStart
          m ++ [(false, target, [ancStart + addrWires.length, proofStart + j])] ++ m.reverse
        else []) Y) q =
        if q = target then
          readBit Y target ^^
            (if binaryValue (addrWires.map (readBit Y)) < k then
              readBit Y (proofStart + binaryValue (addrWires.map (readBit Y)))
            else false)
        else readBit Y q := by
    intro k
    induction k with
    | zero => intro _ Y _ q; by_cases hqt : q = target <;> simp [hqt]
    | succ k ih =>
      intro hk Y hYzero q
      rw [List.range_succ, List.flatMap_append, GateCode.classicalRun_append]
      set Y₁ := GateCode.classicalRun ((List.range k).flatMap fun j =>
        if j < 2 ^ addrWires.length then
          let m := matchAddrCodes addrWires (binaryWord addrWires.length j) ancStart
          m ++ [(false, target, [ancStart + addrWires.length, proofStart + j])] ++ m.reverse
        else []) Y
      have hY₁ := ih (by omega) Y hYzero
      have hY₁_zero : ∀ j ≤ addrWires.length, readBit Y₁ (ancStart + j) = false := fun j hj => by
        rw [hY₁, ite_eq_right (by omega)]; exact hYzero j hj
      have hY₁_addr : addrWires.map (readBit Y₁) = addrWires.map (readBit Y) := by
        refine List.map_congr_left fun a ha => ?_
        rw [hY₁, ite_eq_right (show a ≠ target from fun h => ht_not (h ▸ ha))]
      have hY₁_proof : readBit Y₁ (proofStart + k) = readBit Y (proofStart + k) := by
        rw [hY₁, ite_eq_right (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hlt : k < 2 ^ addrWires.length
      · rw [ite_eq_left hlt]
        have hm := isClassical_matchAddrCodes
          (bits := binaryWord addrWires.length k) haddr hdisj hanc
        have hact : ((false, target, [ancStart + addrWires.length, proofStart + k]) : GateCode).1 =
              false ∧
            GateCode.WellFormed W (false, target, [ancStart + addrWires.length, proofStart + k]) ∧
            GateCode.target (false, target, [ancStart + addrWires.length, proofStart + k]) =
              target :=
          ⟨rfl, ⟨by simp, by simp; omega, by simp; omega⟩, rfl⟩
        rw [readBit_classicalRun_compute_act_uncompute hm hact
          (matchAddrCodes_disjoint_wire ht_not ht_disj) Y₁ q]
        by_cases hqt : q = target
        · rcases hqt.symm with rfl
          rw [ite_eq_left rfl, ite_eq_left rfl, hY₁ target, ite_eq_left rfl]
          simp only [GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
          have hmres := readBit_classicalRun_matchAddrCodes (length_binaryWord hlt)
            haddr hdisj hanc Y₁ hY₁_zero
          rw [hmres.2, hmres.1 (proofStart + k) (by omega), hY₁_addr, hY₁_proof, Bool.xor_assoc]
          congr 1
          have hdec : decide (addrWires.map (readBit Y) = binaryWord addrWires.length k) =
              decide (binaryValue (addrWires.map (readBit Y)) = k) := by
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            exact ⟨fun h => by rw [h, binaryValue_binaryWord],
              fun h => binaryValue_injective_of_length_eq (by simp [length_binaryWord hlt])
                (by rw [h, binaryValue_binaryWord])⟩
          rw [hdec]
          set v := binaryValue (addrWires.map (readBit Y))
          by_cases hvk : v < k
          · have hne : v ≠ k := by omega
            have hvlt : v < k + 1 := by omega
            simp [hvk, hne, hvlt]
          · by_cases hveq : v = k
            · subst hveq; simp
            · have hvge : ¬ v < k + 1 := by omega
              simp [hvk, hveq, hvge]
        · rw [ite_eq_right hqt, ite_eq_right hqt, hY₁ q, ite_eq_right hqt]
      · rw [ite_eq_right hlt, GateCode.classicalRun_nil, hY₁ q]
        have hvlt : binaryValue (addrWires.map (readBit Y)) < 2 ^ addrWires.length := by
          simpa [List.length_map] using binaryValue_lt_two_pow (addrWires.map (readBit Y))
        have hlt_iff : binaryValue (addrWires.map (readBit Y)) < k + 1 ↔
            binaryValue (addrWires.map (readBit Y)) < k := by omega
        by_cases hqt : q = target
        · subst hqt; simp [hlt_iff]
        · simp [hqt]
  unfold compileExplicitProofQuery
  rw [haux proofLen le_rfl X hzero p]
  by_cases hpt : p = target
  · subst hpt
    rw [ite_eq_left rfl, ite_eq_left rfl]
    congr 1
    by_cases hlt : binaryValue (addrWires.map (readBit X)) < proofLen
    · simp [hlt, List.getD_eq_getElem?_getD]
    · rw [ite_eq_right hlt, List.getD_eq_default _ _ (by simp; omega)]
  · rw [ite_eq_right hpt, ite_eq_right hpt]

end Papers.arxiv_2411_00946
