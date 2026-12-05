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

public import Papers.arxiv_2411_00946.BQOperator

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import Mathlib.Tactic.Linarith

/-!
# Oracle Containments and Complete-Problem Characterization of `BQ`

Formalization of `prop:prop_BQ` (iv) (`BQ · C ⊆ BQP^C`), the relativized containment
`(BQ · NP^O)^O ⊆ BQP^{NP^O}` (`lem:contwithA`, final step), and the equivalence between `def:BQ`
and `def:BQ_alt` (`BQOp_eq_BQOpComplete`) from `arXiv:2411.00946`.

## Main results

* `Papers.arxiv_2411_00946.BQOp_subset_BQPWithPromiseOracle`: `BQ · C ⊆ BQP^C`
  (`prop:prop_BQ` (iv)).
* `Papers.arxiv_2411_00946.taggedUnion_mem_NPWithOracle`: disjoint tagged union `O ⊕ B ∈ NP^O`.
* `Papers.arxiv_2411_00946.BQOpWithOracle_NP_subset_BQPWithNPOracle`,
  `.BQOpWithOracle_PromiseNP_subset_BQPWithNPOracle`: `(BQ · NP^O)^O ⊆ BQP^{NP^O}`.
* `Papers.arxiv_2411_00946.BQOp_eq_BQOpComplete`: equivalence of `def:BQ` and `def:BQ_alt`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Output-Register Slicing -/

/-- Restrict the measured output block of `G` to `[outStart + off, outStart + off + len)`
without changing the underlying circuit. -/
def UniformDualOracleCircuit.sliceOutput (G : UniformDualOracleCircuit) (off len : ℕ → ℕ)
    (hoff : ComputableInPolyTime off encUnary encUnary)
    (hlen : ComputableInPolyTime len encUnary encUnary)
    (hbound : ∀ n, off n + len n ≤ G.outLen n) : UniformDualOracleCircuit where
  width := G.width
  outStart n := G.outStart n + off n
  outLen := len
  gates := G.gates
  computableInPolyTime_width := G.computableInPolyTime_width
  computableInPolyTime_outStart :=
    ComputableInPolyTime.unary_add' G.computableInPolyTime_outStart hoff
  computableInPolyTime_outLen := hlen
  computableInPolyTime_gates := G.computableInPolyTime_gates
  le_width := G.le_width
  out_le_width n := by have := G.out_le_width n; have := hbound n; omega
  width_pos := G.width_pos
  wellFormed := G.wellFormed

theorem UniformDualOracleCircuit.isOracleFree_sliceOutput {G : UniformDualOracleCircuit}
    (hO : G.IsOracleFree) {off len : ℕ → ℕ}
    (hoff : ComputableInPolyTime off encUnary encUnary)
    (hlen : ComputableInPolyTime len encUnary encUnary)
    (hbound : ∀ n, off n + len n ≤ G.outLen n) :
    (G.sliceOutput off len hoff hlen hbound).IsOracleFree := hO

theorem UniformDualOracleCircuit.isProofFree_sliceOutput {G : UniformDualOracleCircuit}
    (hP : G.IsProofFree) {off len : ℕ → ℕ}
    (hoff : ComputableInPolyTime off encUnary encUnary)
    (hlen : ComputableInPolyTime len encUnary encUnary)
    (hbound : ∀ n, off n + len n ≤ G.outLen n) :
    (G.sliceOutput off len hoff hlen hbound).IsProofFree := hP

theorem UniformDualOracleCircuit.outputDist_sliceOutput (G : UniformDualOracleCircuit)
    (off len : ℕ → ℕ) (hoff : ComputableInPolyTime off encUnary encUnary)
    (hlen : ComputableInPolyTime len encUnary encUnary)
    (hbound : ∀ n, off n + len n ≤ G.outLen n) (O : Set (List Bool)) (y x : List Bool) :
    (G.sliceOutput off len hoff hlen hbound).outputDist O y x =
      (G.outputDist O y x).map fun s => (s.drop (off x.length)).take (len x.length) := by
  rw [UniformDualOracleCircuit.outputDist_eq_measureOut,
    UniformDualOracleCircuit.outputDist_eq_measureOut]
  unfold measureOut
  rw [PMF.map_comp]
  have hread : ∀ z : Fin (G.width x.length) → Bool,
      (G.sliceOutput off len hoff hlen hbound).readout x.length z =
        ((G.readout x.length z).drop (off x.length)).take (len x.length) := fun z => by
    have hb := hbound x.length
    dsimp only [sliceOutput]
    apply List.ext_getElem
    · simp only [UniformDualOracleCircuit.readout_eq_ofFn, List.length_ofFn, List.length_take,
        List.length_drop]
      omega
    · intro i hi₁ hi₂
      simp only [List.getElem_take, List.getElem_drop, UniformDualOracleCircuit.readout_eq_ofFn,
        List.getElem_ofFn, Nat.add_assoc]
  have hread_fun : (G.sliceOutput off len hoff hlen hbound).readout x.length =
      (fun s => (s.drop (off x.length)).take (len x.length)) ∘ G.readout x.length :=
    funext hread
  rw [← hread_fun]
  rfl

/-! ### Oracle-Query Attachment (`prop:prop_BQ` (iv) and `(BQ · NP^O)^O ⊆ BQP^{NP^O}`) -/

/-- Prefix every external-oracle query instruction with constant-`false` tag wire `zeroW`. -/
private def tagExtGate (zeroW : ℕ) : DualOracleGateCode → DualOracleGateCode
  | .elem g => .elem g
  | .extQuery as t => .extQuery (zeroW :: as) t
  | .proofQuery as t => .proofQuery as t

private def appendPairOracleQueryGates (F : UniformDualOracleCircuit) (tagOld : Bool) (n : ℕ) :
    List DualOracleGateCode :=
  let base := F.width n
  let qLen := 2 * n + 1 + F.outLen n
  let zeroW := base + qLen
  let oneW := base + qLen + 1
  let outW := base + qLen + 2
  let preFrame := (frameCopyCodes 0 base n).map DualOracleGateCode.elem
  let fGates := if tagOld then (F.gates n).map (tagExtGate zeroW) else F.gates n
  let postPrep := (copyBlockCodes (F.outStart n) (base + (2 * n + 1)) (F.outLen n) ++
    [(false, oneW, [])]).map DualOracleGateCode.elem
  let qWires := (List.range qLen).map (· + base)
  let finalQ := if tagOld then DualOracleGateCode.extQuery (oneW :: qWires) outW
    else DualOracleGateCode.extQuery qWires outW
  preFrame ++ fGates ++ postPrep ++ [finalQ]

private theorem computableInPolyTime_tagExtGate :
    ComputableInPolyTime (fun p : ℕ × DualOracleGateCode => tagExtGate p.1 p.2)
      (encPair encUnary DualOracleGateCode.enc) DualOracleGateCode.enc := by
  have hto : ComputableInPolyTime DualOracleGateCode.toTupleEquiv DualOracleGateCode.enc
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfrom : ComputableInPolyTime DualOracleGateCode.toTupleEquiv.symm
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary))))
      DualOracleGateCode.enc :=
    ComputableInPolyTime.of_eq fun _ => by simp [DualOracleGateCode.enc_eq_comp_toTupleEquiv]
  have htup : ComputableInPolyTime
      (fun p : ℕ × DualOracleGateCode => DualOracleGateCode.toTupleEquiv p.2)
      (encPair encUnary DualOracleGateCode.enc)
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
    hto.comp (.snd _ _)
  have hb1 : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      (DualOracleGateCode.toTupleEquiv p.2).1)
      (encPair encUnary DualOracleGateCode.enc) encBool :=
    (ComputableInPolyTime.fst _ _).comp htup
  have hb2 : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      (DualOracleGateCode.toTupleEquiv p.2).2.1)
      (encPair encUnary DualOracleGateCode.enc) encBool :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htup)
  have ht : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      (DualOracleGateCode.toTupleEquiv p.2).2.2.1)
      (encPair encUnary DualOracleGateCode.enc) encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))
  have has : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      (DualOracleGateCode.toTupleEquiv p.2).2.2.2)
      (encPair encUnary DualOracleGateCode.enc) (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))
  have hcond : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      (DualOracleGateCode.toTupleEquiv p.2).1 && !(DualOracleGateCode.toTupleEquiv p.2).2.1)
      (encPair encUnary DualOracleGateCode.enc) encBool :=
    ComputableInPolyTime.bool_and.comp (hb1.prod (ComputableInPolyTime.bool_not.comp hb2))
  have hcons : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      p.1 :: (DualOracleGateCode.toTupleEquiv p.2).2.2.2)
      (encPair encUnary DualOracleGateCode.enc) (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp ((ComputableInPolyTime.fst _ _).prod has)
  have hnewAs : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      if (DualOracleGateCode.toTupleEquiv p.2).1 && !(DualOracleGateCode.toTupleEquiv p.2).2.1
      then p.1 :: (DualOracleGateCode.toTupleEquiv p.2).2.2.2
      else (DualOracleGateCode.toTupleEquiv p.2).2.2.2)
      (encPair encUnary DualOracleGateCode.enc) (encList encUnary) :=
    hcond.ite' hcons has
  have hnewTup : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode =>
      ((DualOracleGateCode.toTupleEquiv p.2).1,
        (DualOracleGateCode.toTupleEquiv p.2).2.1,
        (DualOracleGateCode.toTupleEquiv p.2).2.2.1,
        if (DualOracleGateCode.toTupleEquiv p.2).1 && !(DualOracleGateCode.toTupleEquiv p.2).2.1
        then p.1 :: (DualOracleGateCode.toTupleEquiv p.2).2.2.2
        else (DualOracleGateCode.toTupleEquiv p.2).2.2.2))
      (encPair encUnary DualOracleGateCode.enc)
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
    hb1.prod (hb2.prod (ht.prod hnewAs))
  exact (hfrom.comp hnewTup).of_enc_eq fun p => congrArg DualOracleGateCode.enc (by
    rcases p with ⟨z, ⟨b, t, cs⟩ | ⟨as, t⟩ | ⟨as, t⟩⟩ <;>
      simp [tagExtGate, Equiv.eq_symm_apply])

private theorem computableInPolyTime_appendPairOracleQueryGates (F : UniformDualOracleCircuit)
    (tagOld : Bool) :
    ComputableInPolyTime (appendPairOracleQueryGates F tagOld) encUnary
      (encList DualOracleGateCode.enc) := by
  have := F.computableInPolyTime_width
  have := F.computableInPolyTime_outStart
  have := F.computableInPolyTime_outLen
  have := F.computableInPolyTime_gates
  have htag : ComputableInPolyTime (fun p : ℕ × DualOracleGateCode => tagExtGate p.1 p.2)
      (encPair encUnary DualOracleGateCode.enc) DualOracleGateCode.enc :=
    computableInPolyTime_tagExtGate
  unfold appendPairOracleQueryGates
  cases tagOld <;> dsimp only [Bool.false_eq_true, ↓reduceIte]
  · fun_prop
  · have hf : ComputableInPolyTime
        (fun n => (F.gates n).map (tagExtGate (F.width n + (2 * n + 1 + F.outLen n))))
        encUnary (encList DualOracleGateCode.enc) :=
      ComputableInPolyTime.mapWith htag (by fun_prop) F.computableInPolyTime_gates
    fun_prop

private theorem dualOracleGateCode_wf_mono {m m' : ℕ} (h : m ≤ m') {c : DualOracleGateCode}
    (hc : c.WellFormed m) : c.WellFormed m' := by
  cases c with
  | elem g =>
    rcases g with ⟨_ | _, t, cs⟩
    · exact ⟨hc.1, hc.2.1, fun i hi => lt_of_lt_of_le (hc.2.2 i hi) h⟩
    · exact ⟨lt_of_lt_of_le hc.1 h, hc.2⟩
  | extQuery as t => exact ⟨hc.1, fun i hi => lt_of_lt_of_le (hc.2 i hi) h⟩
  | proofQuery as t => exact ⟨hc.1, fun i hi => lt_of_lt_of_le (hc.2 i hi) h⟩

/-- Attach a single external oracle query on `encPair encBits encBits (x, z)` after a proof-free
`UniformDualOracleCircuit` `F`. `frameCopyCodes 0 base n` executes *before* `F` so `x` is
preserved even if `F` modifies input wires `0 .. n - 1`. When `tagOld = true`, existing external
oracle queries of `F` are prefixed by constant-`false` wire `zeroW` and the final query is
prefixed by constant-`true` wire `oneW`. -/
private def appendPairOracleQuery (F : UniformDualOracleCircuit) (tagOld : Bool) :
    UniformDualOracleCircuit where
  width n := F.width n + (2 * n + 1 + F.outLen n) + 3
  outStart n := F.width n + (2 * n + 1 + F.outLen n) + 2
  outLen _ := 1
  gates := appendPairOracleQueryGates F tagOld
  computableInPolyTime_width := by
    have hq := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) .id') (.const 1))
      F.computableInPolyTime_outLen
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' F.computableInPolyTime_width hq) (.const 3)
  computableInPolyTime_outStart := by
    have hq := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) .id') (.const 1))
      F.computableInPolyTime_outLen
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' F.computableInPolyTime_width hq) (.const 2)
  computableInPolyTime_outLen := ComputableInPolyTime.const 1
  computableInPolyTime_gates := computableInPolyTime_appendPairOracleQueryGates F tagOld
  le_width n := by have := F.le_width n; omega
  out_le_width n := by omega
  width_pos n := by omega
  wellFormed n c hc := by
    have hle := F.le_width n
    have hout := F.out_le_width n
    dsimp only [appendPairOracleQueryGates] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
          exact (isClassical_frameCopyCodes (W := F.width n + (2 * n + 1 + F.outLen n) + 3)
            (Or.inl (by omega)) (by omega) (by omega) e he).2
        · cases tagOld
          · exact dualOracleGateCode_wf_mono (by omega) (F.wellFormed n c hc)
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
            have hwf := F.wellFormed n g hg
            cases g with
            | elem e => exact dualOracleGateCode_wf_mono (c := .elem e) (by omega) hwf
            | extQuery as t =>
              dsimp only [tagExtGate]
              obtain ⟨hnd, hb⟩ := hwf
              refine ⟨?_, ?_⟩
              · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
                refine ⟨⟨by have := hb t (List.mem_cons_self ..); omega, hnd.1⟩, ?_, hnd.2⟩
                intro hm; have := hb _ (List.mem_cons_of_mem _ hm); omega
              · intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | rfl | hq
                · have := hb q (List.mem_cons_self ..); omega
                · omega
                · have := hb q (List.mem_cons_of_mem _ hq); omega
            | proofQuery as t =>
              exact dualOracleGateCode_wf_mono (c := .proofQuery as t) (by omega) hwf
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact (isClassical_copyBlockCodes (W := F.width n + (2 * n + 1 + F.outLen n) + 3)
            (Or.inl (by omega)) (by omega) (by omega) e he).2
        · exact ⟨by simp, by simp, fun i hi => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; omega⟩
    · obtain rfl := List.mem_singleton.mp hc
      cases tagOld
      · refine ⟨?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hm => ?_, (List.nodup_range).map fun _ _ h => by omega⟩
          obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
          have := List.mem_range.mp hi; omega
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · omega
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
            have := List.mem_range.mp hi; omega
      · refine ⟨?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨by omega, fun hm => ?_⟩, fun hm => ?_,
            (List.nodup_range).map fun _ _ h => by omega⟩
          · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm; have := List.mem_range.mp hi; omega
          · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm; have := List.mem_range.mp hi; omega
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · omega
          · omega
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
            have := List.mem_range.mp hi; omega

private theorem isProofFree_appendPairOracleQuery (F : UniformDualOracleCircuit)
    (hP : F.IsProofFree)
    (tagOld : Bool) : (appendPairOracleQuery F tagOld).IsProofFree := by
  intro n
  rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
  intro c hc
  dsimp only [appendPairOracleQuery, appendPairOracleQueryGates] at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
      · cases tagOld
        · exact List.countP_eq_zero.mp (hP n) c hc
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
          have hnp := List.countP_eq_zero.mp (hP n) g hg
          cases g <;> simp [tagExtGate] at hnp ⊢
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  · obtain rfl := List.mem_singleton.mp hc
    cases tagOld <;> simp

private theorem eval_tagExtQuery_embedState {wF W zeroW : ℕ} (hw : wF ≤ zeroW) (hzW : zeroW < W)
    {O_in O_ext : Set (List Bool)} (htag : ∀ w, (false :: w) ∈ O_ext ↔ w ∈ O_in)
    (baseZ : Fin W → Bool) (hzero : readBit baseZ zeroW = false)
    {cs : List DualOracleGateCode} (hwf : ∀ c ∈ cs, c.WellFormed wF)
    (hpf : DualOracleGateCode.proofQueryCount cs = 0) (ψ : Qubits wF) :
    Circuit.eval (DualOracleGateCode.toCircuit W O_ext [] (cs.map (tagExtGate zeroW)))
      (embedState (blockEmb 0 (by omega)) baseZ ψ) =
    embedState (blockEmb 0 (by omega)) baseZ
      (Circuit.eval (DualOracleGateCode.toCircuit wF O_in [] cs) ψ) := by
  classical
  let emb : Fin wF ↪ Fin W := blockEmb 0 (by omega)
  induction cs generalizing ψ with
  | nil => simp [DualOracleGateCode.toCircuit_nil, Circuit.eval_nil]
  | cons c cs ih =>
    have hc_wf : c.WellFormed wF := hwf c (List.mem_cons_self ..)
    have hcs_wf : ∀ c' ∈ cs, c'.WellFormed wF := fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc')
    have hc_pf : c.isProofQuery = false := by
      have h0 := List.countP_eq_zero.mp hpf c (List.mem_cons_self ..)
      exact Bool.eq_false_iff.mpr h0
    have hcs_pf : DualOracleGateCode.proofQueryCount cs = 0 := by
      rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
      exact fun c' hc' => List.countP_eq_zero.mp hpf c' (List.mem_cons_of_mem _ hc')
    have hstep : ∀ φ : Qubits wF,
        Circuit.eval (DualOracleGateCode.toCircuit W O_ext [] [tagExtGate zeroW c])
          (embedState emb baseZ φ) =
        embedState emb baseZ (Circuit.eval (DualOracleGateCode.toCircuit wF O_in [] [c]) φ) := by
      intro φ
      cases c with
      | elem g =>
        dsimp only [tagExtGate]
        have h1 : [DualOracleGateCode.elem g] = [DualOracleGateCode.elem g].map
            (DualOracleGateCode.shift 0) := by
          rcases g with ⟨b, t, l⟩; simp [GateCode.shift]
        conv_lhs => rw [h1]
        rw [DualOracleGateCode.eval_toCircuit_map_shift (show 0 + wF ≤ W by omega) O_ext []
            (cs := [.elem g]) (by simpa using hc_wf),
          Circuit.eval_mapWires_embedState,
          DualOracleGateCode.toCircuit_congr_of_extQueryCount_eq_zero _ O_ext O_in []
            (by simp)]
      | proofQuery _ _ => simp at hc_pf
      | extQuery as t =>
        dsimp only [tagExtGate]
        obtain ⟨hnd, hb⟩ := hc_wf
        have ht_lt : t < wF := hb t (List.mem_cons_self ..)
        have hnd' : (t :: zeroW :: as).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
          refine ⟨⟨by omega, hnd.1⟩, ?_, hnd.2⟩
          intro hm; have := hb _ (List.mem_cons_of_mem _ hm); omega
        have hb' : ∀ q ∈ t :: zeroW :: as, q < W := fun q hq => by
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · omega
          · exact hzW
          · have := hb q (List.mem_cons_of_mem _ hq); omega
        rw [← sum_smul_ket φ, map_sum, map_sum, map_sum, map_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [map_smul, map_smul, map_smul, map_smul]
        congr 1
        rw [embedState_ket,
          DualOracleGateCode.toCircuit_singleton_extQuery O_ext [] (zeroW :: as) t ⟨hnd', hb'⟩,
          DualOracleGateCode.toCircuit_singleton_extQuery O_in [] as t ⟨hnd, hb⟩,
          Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_cons, Circuit.eval_nil]
        have hL := DualOracleGateCode.eval_xorQuery_wireEmb_ket (m := W) (zeroW :: as) t ⟨hnd', hb'⟩
          (fun l => decide (l ∈ O_ext)) (glue emb z baseZ)
        have hR := DualOracleGateCode.eval_xorQuery_wireEmb_ket (m := wF) as t ⟨hnd, hb⟩
          (fun l => decide (l ∈ O_in)) z
        rw [hL, hR, embedState_ket]
        congr 1
        have hread_z : readBit (glue emb z baseZ) zeroW = false := by
          rw [GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
            simp only [emb, blockEmb_apply_val]; omega, hzero]
        have hread_as : as.map (readBit (glue emb z baseZ)) = as.map (readBit z) := by
          refine List.map_congr_left fun a ha => ?_
          have ha_lt : a < wF := hb a (List.mem_cons_of_mem _ ha)
          have hpos : a = ((emb ⟨a, ha_lt⟩ : Fin W) : ℕ) := by simp [emb, blockEmb_apply_val]
          rw [hpos, readBit_fin, glue_apply_emb, ← hpos, readBit_of_lt _ ha_lt]
        have hdec : decide (((zeroW :: as).map (readBit (glue emb z baseZ))) ∈ O_ext) =
            decide ((as.map (readBit z)) ∈ O_in) := by
          rw [List.map_cons, hread_z, hread_as, decide_eq_decide]
          exact htag _
        rw [hdec]
        apply funext_readBit
        intro p
        by_cases hp : p = t
        · rcases hp with rfl
          have hpos : (⟨p, by omega⟩ : Fin W) = emb ⟨p, ht_lt⟩ := by
            ext; simp [emb, blockEmb_apply_val]
          rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), hpos, Function.update_self,
            glue_apply_emb, glue_apply_emb, Function.update_self]
        · by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW,
              Function.update_of_ne (by simp [Fin.ext_iff, hp])]
            by_cases hpf' : p < wF
            · have hpos : (⟨p, hpW⟩ : Fin W) = emb ⟨p, hpf'⟩ := by
                ext; simp [emb, blockEmb_apply_val]
              rw [hpos, glue_apply_emb, glue_apply_emb,
                Function.update_of_ne (by simp [Fin.ext_iff, hp])]
            · have hnot : ∀ i : Fin wF, emb i ≠ ⟨p, hpW⟩ := fun i hi => by
                have hv := congrArg Fin.val hi
                simp only [emb, blockEmb_apply_val] at hv
                omega
              rw [glue_of_not _ _ _ hnot, glue_of_not _ _ _ hnot]
          · rw [readBit_of_le _ (not_lt.mp hpW), readBit_of_le _ (not_lt.mp hpW)]
    rw [List.map_cons]
    conv_lhs => rw [DualOracleGateCode.toCircuit_cons, Circuit.eval_append]
    conv_rhs => rw [DualOracleGateCode.toCircuit_cons, Circuit.eval_append]
    change Circuit.eval (DualOracleGateCode.toCircuit W O_ext [] (cs.map (tagExtGate zeroW)))
        (Circuit.eval (DualOracleGateCode.toCircuit W O_ext [] [tagExtGate zeroW c])
          (embedState emb baseZ ψ)) = _
    rw [hstep ψ]
    exact ih hcs_wf hcs_pf _

private theorem acceptProb_appendPairOracleQuery (F : UniformDualOracleCircuit) (hP : F.IsProofFree)
    (tagOld : Bool) (O_in O_ext target : Set (List Bool))
    (hcompat : tagOld = false → F.IsOracleFree ∨ O_ext = O_in)
    (htag_old : tagOld = true → ∀ w, (false :: w) ∈ O_ext ↔ w ∈ O_in)
    (htag_new : ∀ w, (if tagOld then true :: w else w) ∈ O_ext ↔ w ∈ target)
    (x : List Bool) :
    (appendPairOracleQuery F tagOld).acceptProb O_ext [] x =
      (((F.outputDist O_in [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        target).toReal := by
  classical
  let n := x.length
  let wF := F.width n
  have hnw : n ≤ wF := F.le_width n
  have how : F.outStart n + F.outLen n ≤ wF := F.out_le_width n
  let qLen := 2 * n + 1 + F.outLen n
  let zeroW := wF + qLen
  let oneW := wF + qLen + 1
  let outW := wF + qLen + 2
  let W := wF + qLen + 3
  let emb : Fin wF ↪ Fin W := blockEmb 0 (by dsimp only [W]; omega)
  let frameZ : Fin W → Bool := GateCode.classicalRun (frameCopyCodes 0 wF n) (inputState W x)
  have hfr_cl : GateCode.IsClassical W (frameCopyCodes 0 wF n) :=
    isClassical_frameCopyCodes (Or.inl (by omega))
      (by dsimp only [W]; omega) (by dsimp only [W, qLen]; omega)
  have hfr_read (p : ℕ) :
      readBit frameZ p = if wF ≤ p ∧ p < wF + 2 * n + 1 then (frame x).getD (p - wF) false
        else readBit (inputState W x) p := by
    have hnxW : x.length ≤ W := by dsimp only [W, qLen, n]; omega
    have hx_list : (List.range n).map (fun i => readBit (inputState W x) i) = x := by
      apply List.ext_getElem (by simp [n])
      intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range, readBit_inputState hnxW,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
    have h0 : ∀ j < 2 * n + 1, readBit (inputState W x) (wF + j) = false := fun j _ =>
      readBit_inputState_of_le (by dsimp only [n] at hnw ⊢; omega)
    simpa only [frameZ, Nat.zero_add, hx_list] using
      readBit_classicalRun_frameCopyCodes (W := W) (src := 0) (dst := wF) (len := n)
        (Or.inl (by omega))
        (by dsimp only [W]; omega) (by dsimp only [W, qLen]; omega)
        (inputState W x) h0 p
  have hinit_embed : ket frameZ = embedState emb frameZ (ket (inputState wF x)) := by
    rw [embedState_ket]; congr 1
    apply funext_readBit; intro p
    by_cases hp : p < wF
    · have hpos : p = ((emb ⟨p, hp⟩ : Fin W) : ℕ) := by simp [emb, blockEmb_apply_val]
      rw [hpos, readBit_fin, readBit_fin, glue_apply_emb, ← readBit_fin frameZ,
        ← readBit_fin (inputState wF x), readBit_inputState (F.le_width n), ← hpos, hfr_read p,
        ite_eq_right (by omega),
        readBit_inputState (by dsimp only [W, qLen, n] at hnw ⊢; omega)]
    · rw [GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
        simp only [emb, blockEmb_apply_val]; omega]
  set ψ := F.runState O_in [] x
  have hstage12 : Circuit.eval (DualOracleGateCode.toCircuit W O_ext []
      ((frameCopyCodes 0 wF n).map DualOracleGateCode.elem ++
        if tagOld then (F.gates n).map (tagExtGate zeroW) else F.gates n))
      (ket (inputState W x)) =
      embedState emb frameZ ψ := by
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
      Circuit.eval_append, Circuit.eval_ofCodes_ket hfr_cl]
    change Circuit.eval _ (ket frameZ) = _
    rw [hinit_embed]
    cases tagOld
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hshift : (F.gates n).map (DualOracleGateCode.shift 0) = F.gates n := by
        conv_rhs => rw [← List.map_id (F.gates n)]
        exact List.map_congr_left fun c _ => DualOracleGateCode.shift_zero c
      have hO_eq : DualOracleGateCode.toCircuit wF O_ext [] (F.gates n) =
          DualOracleGateCode.toCircuit wF O_in [] (F.gates n) := by
        rcases hcompat rfl with hOF | rfl
        · exact DualOracleGateCode.toCircuit_congr_of_extQueryCount_eq_zero _ O_ext O_in [] (hOF n)
        · rfl
      rw [← hshift, DualOracleGateCode.eval_toCircuit_map_shift (show 0 + wF ≤ W by
          dsimp only [W]; omega) O_ext [] (F.wellFormed n), Circuit.eval_mapWires_embedState, hO_eq]
      rfl
    · simp only [↓reduceIte]
      have hzero : readBit frameZ zeroW = false := by
        rw [hfr_read zeroW, ite_eq_right (by dsimp only [zeroW, qLen]; omega),
          readBit_inputState_of_le (by dsimp only [zeroW, qLen, n] at hnw ⊢; omega)]
      exact eval_tagExtQuery_embedState (by dsimp only [zeroW]; omega)
        (by dsimp only [W, zeroW]; omega) (htag_old rfl) frameZ hzero (F.wellFormed n) (hP n)
        (ket (inputState wF x))
  let postGs := copyBlockCodes (F.outStart n) (wF + (2 * n + 1)) (F.outLen n) ++ [(false, oneW, [])]
  have hpost_cl : GateCode.IsClassical W postGs :=
    GateCode.IsClassical.append.mpr
      ⟨isClassical_copyBlockCodes (Or.inl (by have := F.out_le_width n; dsimp only [wF]; omega))
          (by have := F.out_le_width n; dsimp only [W, wF]; omega) (by dsimp only [W, qLen]; omega),
       fun g hg => by
         obtain rfl := List.mem_singleton.mp hg
         exact ⟨rfl, by simp, by simp, by simp [W, oneW]⟩⟩
  let qWires := (List.range qLen).map (· + wF)
  let finalWires := if tagOld then oneW :: qWires else qWires
  have hfinal_wf : (outW :: finalWires).Nodup ∧ ∀ q ∈ outW :: finalWires, q < W := by
    have hq_nd : qWires.Nodup := (List.nodup_range).map fun _ _ h => by omega
    have hq_not (k : ℕ) (hk : wF + qLen ≤ k) : k ∉ qWires := fun hm => by
      obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm; have := List.mem_range.mp hi; omega
    cases tagOld
    · simp only [finalWires, Bool.false_eq_true, ↓reduceIte]
      refine ⟨List.nodup_cons.mpr ⟨hq_not outW (by dsimp only [outW]; omega), hq_nd⟩,
        fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · dsimp only [W, outW]; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; have := List.mem_range.mp hi
        dsimp only [W]; omega
    · simp only [finalWires, ↓reduceIte]
      refine ⟨?_, fun q hq => ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨by dsimp only [outW, oneW]; omega, hq_not outW (by dsimp only [outW]; omega)⟩,
          hq_not oneW (by dsimp only [oneW]; omega), hq_nd⟩
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · dsimp only [W, outW]; omega
        · dsimp only [W, oneW]; omega
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; have := List.mem_range.mp hi
          dsimp only [W]; omega
  let postState (z : Fin wF → Bool) : Fin W → Bool :=
    Function.update (GateCode.classicalRun postGs (glue emb z frameZ))
      ⟨outW, by dsimp only [W, outW]; omega⟩
      (decide (encPair encBits encBits (x, F.readout n z) ∈ target))
  have hpost_read (z : Fin wF → Bool) (p : ℕ) :
      readBit (GateCode.classicalRun postGs (glue emb z frameZ)) p =
        if p = oneW then !readBit (glue emb z frameZ) oneW
        else if wF + (2 * n + 1) ≤ p ∧ p < wF + qLen then
          readBit (glue emb z frameZ) p ^^
            readBit (glue emb z frameZ) (F.outStart n + (p - (wF + (2 * n + 1))))
        else readBit (glue emb z frameZ) p := by
    rw [GateCode.classicalRun_append]
    have hnot : readBit (GateCode.classicalRun [(false, oneW, [])]
        (GateCode.classicalRun (copyBlockCodes (F.outStart n) (wF + (2 * n + 1)) (F.outLen n))
          (glue emb z frameZ))) p =
        if p = oneW then
          !readBit (GateCode.classicalRun
            (copyBlockCodes (F.outStart n) (wF + (2 * n + 1)) (F.outLen n))
            (glue emb z frameZ)) oneW
        else readBit (GateCode.classicalRun
          (copyBlockCodes (F.outStart n) (wF + (2 * n + 1)) (F.outLen n))
          (glue emb z frameZ)) p := by
      have hcl1 : GateCode.IsClassical W [(false, oneW, [])] := fun g hg => by
        obtain rfl := List.mem_singleton.mp hg
        exact ⟨rfl, by simp, by simp, by simp [W, oneW]⟩
      rw [GateCode.readBit_classicalRun_of_forall_notMem hcl1 (fun _ _ _ hg' => by
        obtain rfl := List.mem_singleton.mp hg'; simp)]
      simp only [List.foldl_cons, List.foldl_nil, GateCode.target_mk, GateCode.controls_mk,
        List.all_nil, Bool.and_true]
      by_cases hp : p = oneW
      · subst hp; simp
      · simp [hp]
    rw [hnot]
    have hcb := readBit_classicalRun_copyBlockCodes (W := W)
      (src := F.outStart n) (dst := wF + (2 * n + 1)) (len := F.outLen n)
      (Or.inl (by omega)) (by dsimp only [W]; omega)
      (by dsimp only [W, qLen]; omega) (glue emb z frameZ)
    by_cases hp : p = oneW
    · subst hp
      rw [ite_eq_left rfl, ite_eq_left rfl, hcb oneW,
        ite_eq_right (by dsimp only [oneW, qLen]; omega)]
    · rw [ite_eq_right hp, ite_eq_right hp, hcb p]
      rw [show wF + qLen = wF + (2 * n + 1) + F.outLen n by dsimp only [qLen]; omega]
  have hstage3_basis (z : Fin wF → Bool) :
      Circuit.eval (DualOracleGateCode.toCircuit W O_ext []
        (postGs.map DualOracleGateCode.elem ++ [DualOracleGateCode.extQuery finalWires outW]))
        (ket (glue emb z frameZ)) = ket (postState z) := by
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
      Circuit.eval_append, Circuit.eval_ofCodes_ket hpost_cl,
      DualOracleGateCode.toCircuit_singleton_extQuery O_ext [] finalWires outW hfinal_wf,
      Circuit.eval_cons, Circuit.eval_nil]
    have hq := DualOracleGateCode.eval_xorQuery_wireEmb_ket (m := W) finalWires outW hfinal_wf
      (fun l => decide (l ∈ O_ext)) (GateCode.classicalRun postGs (glue emb z frameZ))
    rw [hq]
    congr 1
    have hout0 : (GateCode.classicalRun postGs (glue emb z frameZ))
        ⟨outW, by dsimp only [W, outW]; omega⟩ = false := by
      rw [← readBit_fin (GateCode.classicalRun postGs (glue emb z frameZ)), hpost_read,
        ite_eq_right (by dsimp only [outW, oneW]; omega),
        ite_eq_right (by dsimp only [outW, qLen]; omega),
        GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
          simp only [emb, blockEmb_apply_val]; dsimp only [outW]; omega,
        hfr_read outW, ite_eq_right (by dsimp only [outW, qLen]; omega),
        readBit_inputState_of_le (by have := F.le_width n; dsimp only [outW, qLen, wF]; omega)]
    have hqW_eq : qWires.map (readBit (GateCode.classicalRun postGs (glue emb z frameZ))) =
        encPair encBits encBits (x, F.readout n z) := by
      have hpair_eq : encPair encBits encBits (x, F.readout n z) = frame x ++ F.readout n z := rfl
      rw [hpair_eq]
      apply List.ext_getElem (by simp [qWires, qLen, n])
      intro i hi₁ hi₂
      simp only [qWires, List.getElem_map, List.getElem_range]
      have hi : i < qLen := by simpa [qWires] using hi₁
      rw [hpost_read, ite_eq_right (by dsimp only [oneW]; omega)]
      by_cases h1 : i < 2 * n + 1
      · rw [ite_eq_right (by omega),
          GateCode.readBit_glue_of_forall_ne emb _ _ fun j => by
            simp only [emb, blockEmb_apply_val]; omega,
          hfr_read (i + wF), ite_eq_left (by omega), Nat.add_sub_cancel,
          List.getElem_append_left (by simp; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
          Option.getD_some]
      · rw [ite_eq_left (by omega),
          GateCode.readBit_glue_of_forall_ne emb _ _ fun j => by
            simp only [emb, blockEmb_apply_val]; omega,
          hfr_read (i + wF), ite_eq_right (by omega),
          readBit_inputState_of_le (by dsimp only [n] at hnw ⊢; omega), Bool.false_xor]
        have hidx : F.outStart n + (i + wF - (wF + (2 * n + 1))) < wF := by
          have := F.out_le_width n; dsimp only [qLen, wF] at hi ⊢; omega
        have hpos : F.outStart n + (i + wF - (wF + (2 * n + 1))) =
            ((emb ⟨F.outStart n + (i + wF - (wF + (2 * n + 1))), hidx⟩ : Fin W) : ℕ) := by
          simp [emb, blockEmb_apply_val]
        rw [hpos, readBit_fin, glue_apply_emb,
          List.getElem_append_right (by simp; omega)]
        simp only [UniformDualOracleCircuit.readout_eq_ofFn, List.getElem_ofFn, length_frame, n]
        congr 1; ext; dsimp only [wF, n]; omega
    have hone1 : readBit (GateCode.classicalRun postGs (glue emb z frameZ)) oneW = true := by
      rw [hpost_read, ite_eq_left rfl,
        GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
          simp only [emb, blockEmb_apply_val]; dsimp only [oneW]; omega,
        hfr_read oneW, ite_eq_right (by dsimp only [oneW, qLen]; omega),
        readBit_inputState_of_le (by have := F.le_width n; dsimp only [oneW, qLen, wF]; omega)]
      rfl
    have hfinal_bit : decide ((finalWires.map
          (readBit (GateCode.classicalRun postGs (glue emb z frameZ)))) ∈ O_ext) =
        decide (encPair encBits encBits (x, F.readout n z) ∈ target) := by
      cases tagOld
      · simp only [finalWires, Bool.false_eq_true, ↓reduceIte, hqW_eq, decide_eq_decide]
        simpa using htag_new (encPair encBits encBits (x, F.readout n z))
      · simp only [finalWires, ↓reduceIte, List.map_cons, hone1, hqW_eq, decide_eq_decide]
        simpa using htag_new (encPair encBits encBits (x, F.readout n z))
    simp only [postState, hout0, Bool.false_xor, hfinal_bit]
  have hrun_full : (appendPairOracleQuery F tagOld).runState O_ext [] x =
      ∑ z : Fin wF → Bool, ψ.ofLp z • ket (postState z) := by
    rw [UniformDualOracleCircuit.runState_eq_run]
    unfold appendPairOracleQuery appendPairOracleQueryGates
    dsimp only
    have hfg_eq : (if tagOld then
          DualOracleGateCode.extQuery (oneW :: qWires) outW
        else DualOracleGateCode.extQuery qWires outW) =
        DualOracleGateCode.extQuery finalWires outW := by
      cases tagOld <;> rfl
    change (DualOracleGateCode.toCircuit W O_ext []
        (((frameCopyCodes 0 wF n).map DualOracleGateCode.elem ++
            if tagOld then (F.gates n).map (tagExtGate zeroW) else F.gates n) ++
          postGs.map DualOracleGateCode.elem ++
          [if tagOld then DualOracleGateCode.extQuery (oneW :: qWires) outW
           else DualOracleGateCode.extQuery qWires outW])).run (inputState W x) = _
    rw [hfg_eq, List.append_assoc, DualOracleGateCode.toCircuit_append, Circuit.run,
      Circuit.eval_append, hstage12, embedState_eq_sum, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [map_smul, hstage3_basis z]
  have hpost_inj : Function.Injective postState := by
    intro z₁ z₂ heq
    funext i
    have h1 := congrFun heq (emb i)
    have hne : emb i ≠ ⟨outW, by dsimp only [W, outW]; omega⟩ := by
      simp [Fin.ext_iff, emb, blockEmb_apply_val, outW]; omega
    simp only [postState, Function.update_of_ne hne] at h1
    have hread_eq (z : Fin wF → Bool) :
        (GateCode.classicalRun postGs (glue emb z frameZ)) (emb i) = z i := by
      rw [← readBit_fin (GateCode.classicalRun postGs (glue emb z frameZ)),
        show ((emb i : Fin W) : ℕ) = i.1 by simp [emb, blockEmb_apply_val],
        hpost_read, ite_eq_right (by dsimp only [oneW]; omega),
        ite_eq_right (by omega),
        show i.1 = ((emb i : Fin W) : ℕ) by simp [emb, blockEmb_apply_val],
        readBit_fin, glue_apply_emb]
    rwa [hread_eq, hread_eq] at h1
  rw [UniformDualOracleCircuit.acceptProb_eq_measureProb]
  rw [hrun_full]
  have hamp (Z : Fin W → Bool) :
      (∑ z : Fin wF → Bool, ψ.ofLp z • ket (postState z)).ofLp Z =
        ∑ z : Fin wF → Bool, if postState z = Z then ψ.ofLp z else 0 := by
    simp [ket_apply, eq_comm]
  have hS_eq : onesAt W [(appendPairOracleQuery F tagOld).outStart n] =
      Finset.univ.filter fun Z : Fin W →
        Bool => Z ⟨outW, by dsimp only [W, outW]; omega⟩ = true := by
    ext Z
    simp [onesAt, appendPairOracleQuery, W, outW, wF, qLen]
  change measureProb (∑ z : Fin wF → Bool, ψ.ofLp z • ket (postState z))
      (onesAt W [(appendPairOracleQuery F tagOld).outStart n]) = _
  rw [hS_eq]
  unfold measureProb
  have hsum_Z : ∑ Z ∈ Finset.univ.filter (fun Z : Fin W → Bool =>
        Z ⟨outW, by dsimp only [W, outW]; omega⟩ = true),
      ‖(∑ z : Fin wF → Bool, ψ.ofLp z • ket (postState z)).ofLp Z‖ ^ 2 =
      ∑ z ∈ Finset.univ.filter (fun z : Fin wF → Bool =>
        encPair encBits encBits (x, F.readout n z) ∈ target), ‖ψ.ofLp z‖ ^ 2 := by
    have hterm (Z : Fin W → Bool) :
        ‖(∑ z : Fin wF → Bool, ψ.ofLp z • ket (postState z)).ofLp Z‖ ^ 2 =
        ∑ z : Fin wF → Bool, if postState z = Z then ‖ψ.ofLp z‖ ^ 2 else 0 := by
      rw [hamp]
      by_cases hex : ∃ z₀, postState z₀ = Z
      · obtain ⟨z₀, rfl⟩ := hex
        rw [sum_eq_single z₀ (fun z _ hne => ite_eq_right fun h => hne (hpost_inj h))
            (fun h => absurd (mem_univ _) h),
          sum_eq_single z₀ (fun z _ hne => ite_eq_right fun h => hne (hpost_inj h))
            (fun h => absurd (mem_univ _) h),
          ite_eq_left rfl, ite_eq_left rfl]
      · push Not at hex
        simp [hex]
    simp_rw [hterm]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_filter, sum_eq_single (postState z)
      (fun Z _ hne => by
        split_ifs with h1 h2
        · exact absurd h2.symm hne
        · rfl
        · rfl)
      (fun h => absurd (mem_univ _) h)]
    simp only [postState, Function.update_self]
    by_cases hm : encPair encBits encBits (x, F.readout n z) ∈ target
    · rw [ite_eq_left hm, decide_eq_true hm]; simp
    · rw [ite_eq_right hm, decide_eq_false hm]; simp
  rw [hsum_Z, UniformDualOracleCircuit.outputDist_eq_measureOut, measureOut, PMF.map_comp,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ =>
      ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ a)]
  simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  rw [← sum_filter]
  refine sum_congr (by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Function.comp_apply]
    rfl) fun z _ => ?_
  simp [ψ]

/-- **`prop:prop_BQ` (iv)**: `BQ · C ⊆ BQP^C` (`main.tex:424`). -/
theorem BQOp_subset_BQPWithPromiseOracle (C : Set (PromiseProblem (List Bool))) :
    BQOp C ⊆ BQPWithPromiseOracle C := by
  rintro A ⟨B, hB, F, hFo, hFp, hyes, hno⟩
  refine ⟨B, hB, appendPairOracleQuery F false, isProofFree_appendPairOracleQuery F hFp false,
    fun _ => by simp [appendPairOracleQuery], fun O ⟨hOyes, hOno⟩ => ⟨fun x hx => ?_,
      fun x hx => ?_⟩⟩
  · rw [acceptProb_appendPairOracleQuery F hFp false ∅ O O (fun _ => Or.inl hFo) (by simp)
      (by simp)]
    exact (hyes x hx).trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
        hOyes))
  · rw [acceptProb_appendPairOracleQuery F hFp false ∅ O O (fun _ => Or.inl hFo) (by simp)
      (by simp)]
    have hcompl : O ⊆ B.noᶜ := Set.subset_compl_iff_disjoint_right.mpr hOno
    have hle : (((F.outputDist ∅ [] x).map fun z =>
          encPair encBits encBits (x, z)).toOuterMeasure O).toReal ≤
        (((F.outputDist ∅ [] x).map fun z =>
          encPair encBits encBits (x, z)).toOuterMeasure B.noᶜ).toReal :=
      ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
          hcompl)
    have h1 := pmf_toOuterMeasure_compl_toReal
      ((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)) B.no
    linarith [hno x hx]

/-- Disjoint tagged union `O ⊕ B := {false :: w | w ∈ O} ∪ {true :: w | w ∈ B}` lies in
`NPWithOracle O encBits` whenever `B ∈ NPWithOracle O encBits`. -/
theorem taggedUnion_mem_NPWithOracle {O B : Set (List Bool)} (hB : B ∈ NPWithOracle O encBits) :
    ({u : List Bool | match u with | false :: w => w ∈ O | true :: w => w ∈ B | [] => False}) ∈
      NPWithOracle O encBits := by
  classical
  obtain ⟨pB, VB, hVB, hVB_ver⟩ := mem_NPWithOracle.mp hB
  let L : Set (List Bool) :=
    {u : List Bool | match u with | false :: w => w ∈ O | true :: w => w ∈ B | [] => False}
  have hpB_mono : Monotone pB.eval := by
    clear hVB hVB_ver
    intro a b hab
    induction pB using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add hp₁ hp₂
    | monomial k c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)
  have htail_pt : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.drop 1)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput (.fst _ _) (.const 1)
  have hO_pt : ComputableInPolyTimeWithOracle O
      (fun p : List Bool × List Bool => decide (p.1.drop 1 ∈ O))
      (encPair encBits encBits) encBool :=
    (computableInPolyTimeWithOracle_mem O).preprocess htail_pt
  have harg_pt : ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1.drop 1, p.2.take (pB.eval (p.1.drop 1).length)))
      (encPair encBits encBits) (encPair encBits encBits) := by
    have htlen : ComputableInPolyTime (fun p : List Bool × List Bool => pB.eval (p.1.drop 1).length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval pB).comp
        ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp htail_pt))
    exact htail_pt.prod (ComputableInPolyTime.bitsTakeWithInput (.snd _ _) htlen)
  have hB_pt : ComputableInPolyTimeWithOracle O
      (fun p : List Bool × List Bool => VB (p.1.drop 1, p.2.take (pB.eval (p.1.drop 1).length)))
      (encPair encBits encBits) encBool :=
    hVB.preprocess harg_pt
  let combine (p : List Bool × List Bool) (bs : Bool × Bool) : Bool :=
    if p.1.isEmpty then false
    else if p.1.headD false then bs.2 else bs.1
  have hcomb_pt : ComputableInPolyTime (fun q : (List Bool × List Bool) × (Bool × Bool) =>
      combine q.1 q.2) (encPair (encPair encBits encBits) (encPair encBool encBool)) encBool := by
    have hu : ComputableInPolyTime (fun q : (List Bool × List Bool) × (Bool × Bool) => q.1.1)
        (encPair (encPair encBits encBits) (encPair encBool encBool)) encBits :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hemp : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × (Bool × Bool) => q.1.1.isEmpty)
        (encPair (encPair encBits encBits) (encPair encBool encBool)) encBool :=
      ComputableInPolyTime.bitsIsEmpty.comp hu
    have hhd : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × (Bool × Bool) => q.1.1.headD false)
        (encPair (encPair encBits encBits) (encPair encBool encBool)) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hu
    exact hemp.ite' (.const false)
      (hhd.ite' ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
  refine mem_NPWithOracle.mpr ⟨pB, _, (hO_pt.prod hB_pt).map_with hcomb_pt, fun u => ?_⟩
  cases u with
  | nil =>
    simp only [Set.mem_ofPred_eq, combine, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true,
      and_false, exists_false]
  | cons b w =>
    cases b with
    | false =>
      simp only [Set.mem_ofPred_eq, combine, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.drop_succ_cons, List.drop_zero, decide_eq_true_eq]
      exact ⟨fun h => ⟨List.replicate (pB.eval (false :: w).length) false, List.length_replicate,
        h⟩,
        fun ⟨_, _, h⟩ => h⟩
    | true =>
      have hle : pB.eval w.length ≤ pB.eval (true :: w).length := hpB_mono (by simp)
      simp only [Set.mem_ofPred_eq, combine, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.drop_succ_cons, List.drop_zero, encBits_apply]
      rw [hVB_ver w]
      simp only [encBits_apply]
      constructor
      · rintro ⟨c, hc, hacc⟩
        refine ⟨c ++ List.replicate (pB.eval (true :: w).length - pB.eval w.length) false, ?_, ?_⟩
        · rw [List.length_append, List.length_replicate, hc]
          exact Nat.add_sub_of_le hle
        · rw [List.take_append_of_le_length hc.ge, List.take_of_length_le hc.le]
          exact hacc
      · rintro ⟨c, hc, hacc⟩
        exact ⟨c.take (pB.eval w.length), by rw [List.length_take, hc, Nat.min_eq_left hle], hacc⟩

/-- **Relativized `(BQ · promiseClass (NP^O))^O ⊆ BQP^{NP^O}`** (`lem:contwithA`, final step). -/
theorem BQOpWithOracle_NP_subset_BQPWithNPOracle (O : Set (List Bool)) :
    BQOpWithOracle O (promiseClass (NPWithOracle O encBits)) ⊆ BQPWithNPOracle O := by
  rintro A ⟨B, ⟨L_B, hLB, hByes, hBno⟩, F, hFp, hyes, hno⟩
  let L_tag : Set (List Bool) :=
    {u : List Bool | match u with | false :: w => w ∈ O | true :: w => w ∈ L_B | [] => False}
  have hLtag : L_tag ∈ NPWithOracle O encBits := taggedUnion_mem_NPWithOracle hLB
  refine ⟨L_tag, hLtag, appendPairOracleQuery F true, isProofFree_appendPairOracleQuery F hFp true,
    fun _ => by simp [appendPairOracleQuery], fun x hx => ?_, fun x hx => ?_⟩
  · rw [acceptProb_appendPairOracleQuery F hFp true O L_tag L_B (by simp) (fun _ _ => Iff.rfl)
      (fun _ => Iff.rfl)]
    exact (hyes x hx).trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
        hByes))
  · rw [acceptProb_appendPairOracleQuery F hFp true O L_tag L_B (by simp) (fun _ _ => Iff.rfl)
      (fun _ => Iff.rfl)]
    have hcompl : L_B ⊆ B.noᶜ := Set.subset_compl_iff_disjoint_right.mpr hBno
    have hle : (((F.outputDist O [] x).map fun z =>
          encPair encBits encBits (x, z)).toOuterMeasure L_B).toReal ≤
        (((F.outputDist O [] x).map fun z =>
          encPair encBits encBits (x, z)).toOuterMeasure B.noᶜ).toReal :=
      ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
          hcompl)
    have hadd := pmf_toOuterMeasure_compl_toReal
      ((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)) B.no
    linarith [hno x hx]

/-- **Relativized `(BQ · PromiseNP)^O ⊆ BQP^{NP^O}`**. -/
theorem BQOpWithOracle_PromiseNP_subset_BQPWithNPOracle (O : Set (List Bool)) :
    BQOpWithOracle O (PromiseNP encBits) ⊆ BQPWithNPOracle O := by
  rintro A ⟨B, hB, F, hFp, hyes, hno⟩
  obtain ⟨pB, VB, hVB, hByes, hBno⟩ := mem_PromiseNP_iff.mp hB
  let L_B : Set (List Bool) := {w | ∃ c : List Bool, c.length = pB.eval w.length ∧ VB (w, c) = true}
  have hLB : L_B ∈ NPWithOracle O encBits :=
    NP_subset_NPWithOracle O encBits ⟨pB, VB, hVB, fun _ => Iff.rfl⟩
  refine BQOpWithOracle_NP_subset_BQPWithNPOracle O ⟨PromiseProblem.ofSet L_B,
    ⟨L_B, hLB, subset_rfl, disjoint_compl_right⟩,
    F, hFp, fun x hx => ?_, fun x hx => ?_⟩
  · refine (hyes x hx).trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
        fun w hw => hByes w hw))
  · refine (hno x hx).trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
        fun w hw ⟨c, hc, hacc⟩ => by
          rw [hBno w hw c hc] at hacc; exact Bool.false_ne_true hacc))

/-- Equivalence of `def:BQ` (`BQOpComplete`) and `def:BQ_alt` (`BQOp`) when `B ∈ C` is complete
under fixed-output-length `≤_p`-reductions and `C` is closed under `≤_p` (`main.tex:377`). -/
theorem BQOp_eq_BQOpComplete {C : Set (PromiseProblem (List Bool))}
    {B : PromiseProblem (List Bool)} (hB : B ∈ C)
    (hcomp : ∀ B' ∈ C, ∃ (g : List Bool → List Bool) (m : ℕ → ℕ),
      ComputableInPolyTime g encBits encBits ∧ ComputableInPolyTime m encUnary encUnary ∧
      (∀ w, (g w).length = m w.length) ∧
      (∀ w ∈ B'.yes, g w ∈ B.yes) ∧ (∀ w ∈ B'.no, g w ∈ B.no))
    (hclosed : ∀ A' B', PromiseProblem.PolyTimeReducible encBits encBits A' B' → B' ∈ C → A' ∈ C) :
    BQOp C = BQOpComplete B := by
  ext A
  simp only [mem_BQOp_iff, mem_BQOpComplete_iff, quantumReducible_iff]
  constructor
  · rintro ⟨B', hB', F, hFo, hFp, hyes, hno⟩
    obtain ⟨g, m, hg, hm, hlen, hgyes, hgno⟩ := hcomp B' hB'
    obtain ⟨Fg, hFgo, hFgp, hFglen, hFgdist⟩ :=
      UniformDualOracleCircuit.exists_ofPolyTimeList hg hm hlen
    let off (n : ℕ) : ℕ := 2 * F.outLen n + 1
    let len (n : ℕ) : ℕ := Fg.outLen (2 * n + 1 + F.outLen n)
    have hoff_pt : ComputableInPolyTime off encUnary encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) F.computableInPolyTime_outLen) (.const 1)
    have hlen_pt : ComputableInPolyTime len encUnary encUnary :=
      Fg.computableInPolyTime_outLen.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) .id')
            (.const 1))
          F.computableInPolyTime_outLen)
    have hbp_outLen (n : ℕ) : off n + len n ≤ (F.bindPair Fg).outLen n := by
      let x₀ := List.replicate n false
      obtain ⟨z₀, hz₀⟩ := (F.outputDist ∅ [] x₀).support_nonempty
      have hz₀_len : z₀.length = F.outLen n := by
        simpa [x₀] using F.length_of_mem_support_outputDist ∅ [] x₀ hz₀
      have hpair_mem : encPair encBits encBits (z₀, g (encPair encBits encBits (x₀, z₀))) ∈
          ((F.bindPair Fg).outputDist ∅ [] x₀).support := by
        rw [UniformDualOracleCircuit.outputDist_bindPair, PMF.mem_support_bind_iff]
        refine ⟨z₀, hz₀, ?_⟩
        rw [hFgdist, PMF.pure_map, PMF.mem_support_pure_iff]
      have hlen_bp := (F.bindPair Fg).length_of_mem_support_outputDist ∅ [] x₀ hpair_mem
      have hx₀_len : x₀.length = n := List.length_replicate
      have hglen : (g (encPair encBits encBits (x₀, z₀))).length = len n := by
        dsimp only [len]; rw [hlen, hFglen]; simp [hx₀_len, hz₀_len]
      rw [encPair_apply, encBits_apply, encBits_apply, List.length_append, length_frame,
        hz₀_len, hglen, hx₀_len] at hlen_bp
      dsimp only [off]
      omega
    let G := (F.bindPair Fg).sliceOutput off len hoff_pt hlen_pt hbp_outLen
    have hGo : G.IsOracleFree :=
      UniformDualOracleCircuit.isOracleFree_sliceOutput
        (UniformDualOracleCircuit.isOracleFree_bindPair hFo hFgo) _ _ _
    have hGp : G.IsProofFree :=
      UniformDualOracleCircuit.isProofFree_sliceOutput
        (UniformDualOracleCircuit.isProofFree_bindPair hFp hFgp) _ _ _
    have hGdist (x : List Bool) : G.outputDist ∅ [] x =
        (F.outputDist ∅ [] x).map fun z => g (encPair encBits encBits (x, z)) := by
      dsimp only [G]
      rw [UniformDualOracleCircuit.outputDist_sliceOutput,
        UniformDualOracleCircuit.outputDist_bindPair, PMF.map_bind]
      refine PMF.ext fun s => ?_
      rw [PMF.bind_apply, PMF.map_apply]
      refine tsum_congr fun z => ?_
      by_cases hsupp : z ∈ (F.outputDist ∅ [] x).support
      · have hzlen : z.length = F.outLen x.length := F.length_of_mem_support_outputDist ∅ [] x hsupp
        have hdrop_take : ((encPair encBits encBits (z, g (encPair encBits encBits (x, z)))).drop
            (off x.length)).take (len x.length) = g (encPair encBits encBits (x, z)) := by
          have hfr : (frame z).length = off x.length := by rw [length_frame, hzlen]
          have hgl : (g (encPair encBits encBits (x, z))).length = len x.length := by
            dsimp only [len]; rw [hlen, hFglen]; simp [hzlen]
          rw [encPair_apply, encBits_apply, encBits_apply, List.drop_append, hfr, Nat.sub_self,
            List.drop_zero, List.drop_eq_nil_of_le hfr.le, List.nil_append,
            List.take_of_length_le hgl.le]
        rw [hFgdist, PMF.pure_map, PMF.pure_map, hdrop_take, PMF.pure_apply]
        by_cases hs : s = g (encPair encBits encBits (x, z))
        · rw [ite_eq_left hs, ite_eq_left hs, mul_one]
        · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
      · have h0 : F.outputDist ∅ [] x z = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp [h0]
    refine ⟨G, hGo, hGp, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hGdist, PMF.toOuterMeasure_map_apply]
      refine (hyes x hx).trans ?_
      rw [PMF.toOuterMeasure_map_apply]
      exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((F.outputDist ∅ [] x).toOuterMeasure.mono fun z hz => hgyes _ hz)
    · rw [hGdist, PMF.toOuterMeasure_map_apply]
      refine (hno x hx).trans ?_
      rw [PMF.toOuterMeasure_map_apply]
      exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((F.outputDist ∅ [] x).toOuterMeasure.mono fun z hz => hgno _ hz)
  · rintro ⟨F, hFo, hFp, hyes, hno⟩
    let B' : PromiseProblem (List Bool) := {
      yes := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).2 ∈ B.yes}
      no := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).2 ∈ B.no}
      disjoint := Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp B.disjoint h1 h2
    }
    have hB' : B' ∈ C := hclosed B' B
      ⟨fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2,
        (ComputableInPolyTime.snd encBits encBits).comp
          (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime,
        fun _ h => h, fun _ h => h⟩ hB
    refine ⟨B', hB', F, hFo, hFp, fun x hx => ?_, fun x hx => ?_⟩
    · have hpre : (fun z => encPair encBits encBits (x, z)) ⁻¹' B'.yes = B.yes := by
        ext z
        simp only [Set.mem_preimage, B', Set.mem_ofPred_eq,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      rw [PMF.toOuterMeasure_map_apply, hpre]; exact hyes x hx
    · have hpre : (fun z => encPair encBits encBits (x, z)) ⁻¹' B'.no = B.no := by
        ext z
        simp only [Set.mem_preimage, B', Set.mem_ofPred_eq,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      rw [PMF.toOuterMeasure_map_apply, hpre]; exact hno x hx

end Papers.arxiv_2411_00946
