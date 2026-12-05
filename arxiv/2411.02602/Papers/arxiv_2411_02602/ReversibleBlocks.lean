module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Papers.arxiv_2411_02602.OracleCoupling
public import Papers.arxiv_2411_02602.DeferredMeasurement
public import Papers.arxiv_2411_02602.OracleReplay
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Multi-Output Reversible Blocks and Quantum Block Peeling

This module supplies the shifted multi-output reversible compilation (`shiftedReversibleBlock`) and
quantum block-peeling lemmas (`measureProb_unused_blocks`, `measureProb_active_slice`) for the
reverse Theorem 1 quantum simulator (`BPP^A ⊆ BQP`).

## Main definitions

* `Papers.arxiv_2411_02602.shiftedReversibleBlock`
* `Papers.arxiv_2411_02602.qBlockGates`

## Main results

* `Papers.arxiv_2411_02602.readBit_classicalRun_shiftedReversibleBlock`
* `Papers.arxiv_2411_02602.measureProb_unused_blocks`
* `Papers.arxiv_2411_02602.measureProb_active_slice`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeMachine Turing.MultiTapeTM
open Circuits Circuits.Boolean GateCode
open Finset

section ShiftedReversible

/-- Shifted multi-output reversible compilation of a De Morgan circuit `code` reading input bits
from
`srcs` (all `< base`), computing gates onto `[base, base + srcs.length + code.1.length + 1)`, and
writing its `m_out` outputs into `[base + srcs.length + code.1.length + 1, ... + m_out)`. -/
@[expose] def shiftedReversibleBlock (srcs : List ℕ) (base m_out : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let n_in := srcs.length
  let z := n_in + code.1.length
  let copyIn := (List.range n_in).map fun i => (false, base + i, [srcs.getD i 0])
  let body := (Reversible.codes n_in z code.1).map (GateCode.shift base)
  let copyOut := (List.range m_out).map fun j =>
    (false, base + z + 1 + j, [base + Reversible.outQubit z (code.2.getD j 0)])
  copyIn ++ body ++ copyOut

theorem isClassical_shiftedReversibleBlock {N base m_out : ℕ} {srcs : List ℕ}
    {code : List (Op × List ℕ) × List ℕ} (hsrcs : ∀ u ∈ srcs, u < base)
    (hN : base + srcs.length + code.1.length + 1 + m_out ≤ N) :
    IsClassical N (shiftedReversibleBlock srcs base m_out code) := by
  unfold shiftedReversibleBlock
  set n_in := srcs.length
  set z := n_in + code.1.length
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi := List.mem_range.mp hi
    have hsi : srcs.getD i 0 < base := by
      rw [List.getD_eq_getElem _ _ hi]; exact hsrcs _ (List.getElem_mem hi)
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [n_in] at hi; omega
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have hcl0 := Reversible.isClassical_codes (W := z + 1) le_rfl (by omega) g0 hg0
    exact ⟨hcl0.1, hcl0.2.shift (by dsimp only [z, n_in]; omega)⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj := List.mem_range.mp hj
    have ho : Reversible.outQubit z (code.2.getD j 0) ≤ z := Nat.min_le_left _ _
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]; dsimp only [z, n_in] at ho ⊢; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [z, n_in] at ho ⊢; omega

theorem wire_bounds_shiftedReversibleBlock {base m_out : ℕ} {srcs : List ℕ}
    {code : List (Op × List ℕ) × List ℕ} (g : GateCode)
    (hg : g ∈ shiftedReversibleBlock srcs base m_out code) :
    base ≤ g.2.1 ∧
      ∀ u ∈ g.2.2, u ∈ srcs ∨ (base ≤ u ∧ u < base + srcs.length + code.1.length + 1) := by
  unfold shiftedReversibleBlock at hg
  set n_in := srcs.length
  set z := n_in + code.1.length
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hi := List.mem_range.mp hi
      refine ⟨by dsimp only; omega, fun u hu => ?_⟩
      simp only [List.mem_singleton] at hu; subst hu
      rw [List.getD_eq_getElem _ _ hi]
      exact Or.inl (List.getElem_mem hi)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      have hwf := (Reversible.isClassical_codes (W := z + 1) le_rfl (by omega) g0 hg0).2
      have hcl := (Reversible.isClassical_codes (W := z + 1) le_rfl (by omega) g0 hg0).1
      rcases g0 with ⟨isH, tgt, ctrls⟩
      dsimp only at hcl; subst hcl
      refine ⟨by simp [GateCode.shift], fun u hu => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvlt : v < z + 1 := hwf.2.2 v (by simp [hv])
      exact Or.inr ⟨by omega, by dsimp only [z, n_in] at *; omega⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have ho : Reversible.outQubit z (code.2.getD j 0) ≤ z := Nat.min_le_left _ _
    refine ⟨by dsimp only; omega, fun u hu => ?_⟩
    simp only [List.mem_singleton] at hu; subst hu
    exact Or.inr ⟨by omega, by dsimp only [z, n_in] at *; omega⟩

theorem readBit_classicalRun_shiftedReversibleBlock {N base m_out : ℕ} {srcs : List ℕ}
    {code : List (Op × List ℕ) × List ℕ} (hsrcs : ∀ u ∈ srcs, u < base)
    (hN : base + srcs.length + code.1.length + 1 + m_out ≤ N)
    (x : Fin N → Bool) (hx : ∀ i : Fin N, base ≤ (i : ℕ) → x i = false) :
    let y := classicalRun (shiftedReversibleBlock srcs base m_out code) x
    let z := srcs.length + code.1.length
    (∀ p < base, readBit y p = readBit x p) ∧
    (∀ j < m_out, readBit y (base + z + 1 + j) =
      evalOutput (srcs.map (readBit x)) code.1 (code.2.getD j 0)) ∧
    (∀ p, base + z + 1 + m_out ≤ p → readBit y p = false) := by
  dsimp only
  set n_in := srcs.length
  set z := n_in + code.1.length
  set W := z + 1
  set copyIn : List GateCode := (List.range n_in).map fun i => (false, base + i, [srcs.getD i 0])
  set body : List GateCode := (Reversible.codes n_in z code.1).map (GateCode.shift base)
  set copyOut : List GateCode := (List.range m_out).map fun j =>
    (false, base + z + 1 + j, [base + Reversible.outQubit z (code.2.getD j 0)])
  have hcopyIn_eq : classicalRun copyIn x =
      glue (blockEmb base (by omega : base + W ≤ N))
        (inputState W (srcs.map (readBit x))) x := by
    have hnodup : (copyIn.map fun g => g.2.1).Nodup := by
      simp only [copyIn, List.map_map, Function.comp_def]
      exact List.nodup_range.map fun i j h => by omega
    have hdisj : ∀ g ∈ copyIn, ∀ g' ∈ copyIn, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
      have hj := List.mem_range.mp hj
      have hsj : srcs.getD j 0 < base := by
        rw [List.getD_eq_getElem _ _ hj]; exact hsrcs _ (List.getElem_mem hj)
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    refine funext_readBit fun c => ?_
    by_cases hc : c < N
    · by_cases hcn : base ≤ c ∧ c < base + n_in
      · have hmem : ((false, base + (c - base), [srcs.getD (c - base) 0]) : GateCode) ∈ copyIn :=
          List.mem_map.mpr ⟨c - base, List.mem_range.mpr (by omega), rfl⟩
        have hrun := readBit_classicalRun_of_mem (fun g hg => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
          simp only [GateCode.target_mk]; omega) hnodup hdisj x hmem
        rw [show base + (c - base) = c by omega] at hrun
        rw [hrun, readBit_of_lt _ hc, hx ⟨c, hc⟩ hcn.1, Bool.false_xor]
        simp only [GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
        rw [readBit_of_lt _ hc, glue_blockEmb_apply, dite_eq_left (by omega : base ≤ c ∧
          c < base + W)]
        simp only [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem (show c - base < srcs.length by omega)]
        rfl
      · have hne : ∀ g ∈ copyIn, g.2.1 ≠ c := by
          intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp hi; dsimp only; omega
        rw [readBit_classicalRun_of_forall_ne hne, readBit_of_lt _ hc, readBit_of_lt _ hc]
        by_cases hblk : base ≤ c ∧ c < base + W
        · rw [glue_blockEmb_apply, dite_eq_left hblk, hx ⟨c, hc⟩ hblk.1]
          simp only [inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show (srcs.map (readBit x)).length ≤ c - base by simp; omega)]
          rfl
        · rw [glue_blockEmb_apply, dite_eq_right hblk]
    · rw [readBit_of_le _ (not_lt.mp hc), readBit_of_le _ (not_lt.mp hc)]
  have hcl_body0 : IsClassical W (Reversible.codes n_in z code.1) :=
    Reversible.isClassical_codes le_rfl (by omega)
  have hcl_body : IsClassical N body := by
    intro g hg; obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hcl_body0 g0 hg0).1, (hcl_body0 g0 hg0).2.shift (by omega)⟩
  have hbody_eq : classicalRun body (classicalRun copyIn x) =
      glue (blockEmb base (by omega : base + W ≤ N))
        (classicalRun (Reversible.codes n_in z code.1)
          (inputState W (srcs.map (readBit x)))) x := by
    have hket : ket (classicalRun body (classicalRun copyIn x)) =
        ket (glue (blockEmb base (by omega : base + W ≤ N))
          (classicalRun (Reversible.codes n_in z code.1)
            (inputState W (srcs.map (readBit x)))) x) := by
      rw [← Circuit.eval_ofCodes_ket hcl_body, hcopyIn_eq, ← embedState_ket,
        Circuit.ofCodes_map_shift (by omega : base + W ≤ N) (fun g hg => (hcl_body0 g hg).2),
        Circuit.eval_mapWires_embedState, Circuit.eval_ofCodes_ket hcl_body0, embedState_ket]
    by_contra hne
    have := congrArg (fun φ : Qubits N => φ.ofLp (classicalRun body (classicalRun copyIn x))) hket
    simp [ket_apply, hne] at this
  set y1 := classicalRun body (classicalRun copyIn x)
  have hy_eq : classicalRun (shiftedReversibleBlock srcs base m_out code) x =
      classicalRun copyOut y1 := by
    unfold shiftedReversibleBlock
    rw [classicalRun_append, classicalRun_append]
  rw [hy_eq]
  have hcopyOut_nd : (copyOut.map fun g => g.2.1).Nodup := by
    simp only [copyOut, List.map_map, Function.comp_def]
    exact List.nodup_range.map fun i j h => by omega
  have hcopyOut_disj : ∀ g ∈ copyOut, ∀ g' ∈ copyOut, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have ho : Reversible.outQubit z (code.2.getD j 0) ≤ z := Nat.min_le_left _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; simp only [GateCode.target_mk]; omega)]
    rw [show y1 = _ from hbody_eq]
    by_cases hpN : p < N
    · rw [readBit_of_lt _ hpN, readBit_of_lt _ hpN, glue_blockEmb_apply]
      dsimp only
      rw [dite_eq_right (by omega)]
    · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
  · intro j hj
    have hmem : ((false, base + z + 1 + j,
        [base + Reversible.outQubit z (code.2.getD j 0)]) : GateCode) ∈ copyOut :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have hrun := readBit_classicalRun_of_mem (fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
      simp only [GateCode.target_mk]; omega) hcopyOut_nd hcopyOut_disj y1 hmem
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
      Bool.and_true] at hrun
    rw [hrun]
    have hdst0 : readBit y1 (base + z + 1 + j) = false := by
      rw [show y1 = _ from hbody_eq, readBit_of_lt _ (by omega), glue_blockEmb_apply]
      dsimp only
      rw [dite_eq_right (by omega), hx ⟨base + z + 1 + j, by omega⟩ (by dsimp only; omega)]
    rw [hdst0, Bool.false_xor]
    set o := code.2.getD j 0
    have ho_le : Reversible.outQubit z o ≤ z := Nat.min_le_left _ _
    rw [show y1 = _ from hbody_eq, readBit_of_lt _ (by omega), glue_blockEmb_apply]
    dsimp only
    rw [dite_eq_left (by omega : base ≤ base + Reversible.outQubit z o ∧
        base + Reversible.outQubit z o < base + W)]
    have hrb := readBit_of_lt (classicalRun (Reversible.codes n_in z code.1)
      (inputState W (srcs.map (readBit x)))) (c := base + Reversible.outQubit z o - base)
      (by dsimp only [W, z, n_in] at *; omega)
    rw [← hrb, Nat.add_sub_cancel_left]
    have hcodes := Reversible.readBit_classicalRun_codes (W := W) (gates := code.1) le_rfl
      (by omega) (by simp [n_in] : (srcs.map (readBit x)).length = n_in)
      (fun p => readBit_inputState (by simp [W, z, n_in]; omega) p) (Reversible.outQubit z o)
    rw [hcodes, evalOutput]
    unfold Reversible.outQubit
    have hlen : (evalCode interpretation false (srcs.map (readBit x)) code.1).length = z := by
      simp [z, n_in]
    rcases le_or_gt z o with h | h
    · rw [min_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [min_eq_right h.le]
  · intro p hp
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj
      simp only [GateCode.target_mk]; omega)]
    by_cases hpN : p < N
    · rw [show y1 = _ from hbody_eq, readBit_of_lt _ hpN, glue_blockEmb_apply]
      dsimp only
      rw [dite_eq_right (by omega), hx ⟨p, hpN⟩ (by dsimp only; omega)]
    · exact readBit_of_le _ (not_lt.mp hpN)

theorem computableInPolyTime_shiftedReversibleBlock {γ : Type} {enc : γ ↪ List Bool}
    {srcs : γ → List ℕ} {base m_out : γ → ℕ} {code : γ → List (Op × List ℕ) × List ℕ}
    (hsrcs : ComputableInPolyTime srcs enc (encList encUnary))
    (hbase : ComputableInPolyTime base enc encUnary)
    (hm : ComputableInPolyTime m_out enc encUnary)
    (hcode : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun c => shiftedReversibleBlock (srcs c) (base c) (m_out c) (code c))
      enc (encList encGateCode) := by
  have hn : ComputableInPolyTime (fun c => (srcs c).length) enc encUnary := by fun_prop
  have hz : ComputableInPolyTime (fun c => (srcs c).length + (code c).1.length) enc encUnary := by
    fun_prop
  have hcopyIn : ComputableInPolyTime
      (fun c => (List.range (srcs c).length).map fun i => (false, base c + i, [(srcs c).getD i 0]))
      enc (encList encGateCode) := by
    have hget : ComputableInPolyTime (fun p : γ × ℕ => (srcs p.1).getD p.2 0)
        (encPair enc encUnary) encUnary := by
      have hg := ComputableInPolyTime.getElem? (encA := encUnary)
        (hsrcs.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary)
      have hr := (ComputableInPolyTime.optionGetD (enc := encUnary)).comp
        (hg.prod (ComputableInPolyTime.const 0))
      simpa only [Function.comp_def, List.getD_eq_getElem?_getD] using hr
    have hf : ComputableInPolyTime
        (fun p : γ × ℕ => ((false, base p.1 + p.2, [(srcs p.1).getD p.2 0]) : GateCode))
        (encPair enc encUnary) encGateCode := by fun_prop
    exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hn)
  have hbody : ComputableInPolyTime
      (fun c => (Reversible.codes (srcs c).length ((srcs c).length + (code c).1.length)
        (code c).1).map (GateCode.shift (base c))) enc (encList encGateCode) :=
    computableInPolyTime_shiftGates hbase
      (Reversible.computableInPolyTime_codes hn hz (by fun_prop))
  have hcopyOut : ComputableInPolyTime
      (fun c => (List.range (m_out c)).map fun j =>
        (false, base c + ((srcs c).length + (code c).1.length) + 1 + j,
          [base c + Reversible.outQubit ((srcs c).length + (code c).1.length)
            ((code c).2.getD j 0)]))
      enc (encList encGateCode) := by
    have hout : ComputableInPolyTime
        (fun p : γ × ℕ => Reversible.outQubit ((srcs p.1).length + (code p.1).1.length)
          ((code p.1).2.getD p.2 0)) (encPair enc encUnary) encUnary := by
      have hget : ComputableInPolyTime (fun p : γ × ℕ => (code p.1).2.getD p.2 0)
          (encPair enc encUnary) encNat := by
        have houts : ComputableInPolyTime (fun p : γ × ℕ => (code p.1).2)
            (encPair enc encUnary) (encList encNat) :=
          (ComputableInPolyTime.snd _ _).comp (hcode.comp (ComputableInPolyTime.fst enc encUnary))
        have hg := ComputableInPolyTime.getElem? (encA := encNat)
          houts (ComputableInPolyTime.snd enc encUnary)
        have hr := (ComputableInPolyTime.optionGetD (enc := encNat)).comp
          (hg.prod (ComputableInPolyTime.const 0))
        simpa only [Function.comp_def, List.getD_eq_getElem?_getD] using hr
      unfold Reversible.outQubit
      exact ComputableInPolyTime.binary_min_unary'
        (hz.comp (ComputableInPolyTime.fst enc encUnary)) hget
    have hf : ComputableInPolyTime
        (fun p : γ × ℕ => ((false,
          base p.1 + ((srcs p.1).length + (code p.1).1.length) + 1 + p.2,
          [base p.1 + Reversible.outQubit ((srcs p.1).length + (code p.1).1.length)
            ((code p.1).2.getD p.2 0)]) : GateCode))
        (encPair enc encUnary) encGateCode := by fun_prop
    exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hm)
  unfold shiftedReversibleBlock
  have h12 := (ComputableInPolyTime.listAppend encGateCode).comp (hcopyIn.prod hbody)
  exact (ComputableInPolyTime.listAppend encGateCode).comp (h12.prod hcopyOut)

/-- One quantum block spec: copy `m` bits from `src`, run `G` of width `W` shifted to `off`. -/
@[expose] def qBlockGates (src m off : ℕ) (G : List GateCode) : List GateCode :=
  (List.range m).map (fun j => (false, off + j, [src + j])) ++ G.map (GateCode.shift off)

theorem qBlockGates_eq (src m off : ℕ) (G : List GateCode) :
    qBlockGates src m off G =
      (List.range m).map (fun j => (false, off + j, [src + j])) ++ G.map (GateCode.shift off) := rfl

/-- **Unused quantum block list elimination**: if a suffix `Rest` has constant acceptance
probability
`val` across every assignment to the output wires of a strictly ordered list of quantum blocks
`blks`, then prepending `blks` preserves acceptance probability `val`. -/
theorem measureProb_unused_blocks {N src : ℕ}
    (blks : List (ℕ × ℕ × ℕ × List GateCode)) (Rest : List GateCode)
    (Acc : Finset (Fin N → Bool)) (val : ℝ)
    (hord : blks.Pairwise fun a b => a.2.1 + a.2.2.1 ≤ b.2.1)
    (hsrc_lt : ∀ a ∈ blks, ∀ b ∈ blks, src + b.1 ≤ a.2.1)
    (hblks : ∀ b ∈ blks, src + b.1 ≤ b.2.1 ∧ b.1 ≤ b.2.2.1 ∧ 0 < b.2.2.1 ∧
      b.2.1 + b.2.2.1 ≤ N ∧ ∀ g ∈ b.2.2.2, GateCode.WellFormed b.2.2.1 g)
    (hRest_tgt : ∀ b ∈ blks, ∀ g ∈ Rest, b.2.1 + b.2.2.1 ≤ g.2.1)
    (hRest_ign : ∀ b ∈ blks, ∀ g ∈ Rest, ∀ u,
      b.2.1 + 1 ≤ u → u < b.2.1 + b.2.2.1 → g.2.1 ≠ u ∧ u ∉ g.2.2)
    (hAcc_ign : ∀ b ∈ blks, ∀ y₁ y₂ : Fin N → Bool,
      (∀ i : Fin N, ¬ (b.2.1 + 1 ≤ (i : ℕ) ∧ (i : ℕ) < b.2.1 + b.2.2.1) → y₁ i = y₂ i) →
      (y₁ ∈ Acc ↔ y₂ ∈ Acc))
    (x : Fin N → Bool)
    (hx : ∀ b ∈ blks, ∀ i : Fin N, b.2.1 ≤ (i : ℕ) → x i = false)
    (hconst : ∀ y : Fin N → Bool,
      (∀ i : Fin N, (∀ b ∈ blks, (i : ℕ) ≠ b.2.1) → y i = x i) →
      measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket y)) Acc = val) :
    measureProb (Circuit.eval (Circuit.ofCodes N
      (blks.flatMap (fun b => qBlockGates src b.1 b.2.1 b.2.2.2) ++ Rest)) (ket x)) Acc = val := by
  induction blks generalizing x with
  | nil => simp only [List.flatMap_nil, List.nil_append]; exact hconst x (fun _ _ => rfl)
  | cons b bs ih =>
    rcases b with ⟨m, off, W, G⟩
    obtain ⟨hpair_hd, hpair_tl⟩ := List.pairwise_cons.mp hord
    obtain ⟨hsrc, hmW, hW0, hoffW, hG⟩ := hblks (m, off, W, G) (by simp)
    dsimp only at hpair_hd hsrc hmW hW0 hoffW hG
    have hsplit : ((m, off, W, G) :: bs).flatMap
          (fun b => qBlockGates src b.1 b.2.1 b.2.2.2) ++ Rest =
        ((List.range m).map (fun j => (false, off + j, [src + j])) ++ G.map (GateCode.shift off)) ++
          (bs.flatMap (fun b => qBlockGates src b.1 b.2.1 b.2.2.2) ++ Rest) := by
      simp [qBlockGates, List.append_assoc]
    rw [hsplit]
    have hSuf_tgt : ∀ g ∈ bs.flatMap (fun b => qBlockGates src b.1 b.2.1 b.2.2.2) ++ Rest,
        off + W ≤ g.2.1 := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨b', hb', hg'⟩ := List.mem_flatMap.mp hg
        have hle := hpair_hd b' hb'
        rcases List.mem_append.mp hg' with hg' | hg'
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg'; dsimp only; omega
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg'; simp only [GateCode.shift]; omega
      · exact hRest_tgt (m, off, W, G) (by simp) g hg
    have hSuf_ign : ∀ g ∈ bs.flatMap (fun b => qBlockGates src b.1 b.2.1 b.2.2.2) ++ Rest,
        ∀ u, off + 1 ≤ u → u < off + W → g.2.1 ≠ u ∧ u ∉ g.2.2 := by
      intro g hg u hu1 hu2
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨b', hb', hg'⟩ := List.mem_flatMap.mp hg
        have hle := hpair_hd b' hb'
        have hsrc' : src + b'.1 ≤ off := hsrc_lt (m, off, W, G) (by simp) b' (by simp [hb'])
        rcases List.mem_append.mp hg' with hg' | hg'
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
          have hj := List.mem_range.mp hj
          refine ⟨by dsimp only; omega, by simp only [List.mem_singleton]; omega⟩
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg'
          refine ⟨by simp [GateCode.shift]; omega, fun hmem => ?_⟩
          obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem; omega
      · exact hRest_ign (m, off, W, G) (by simp) g hg u hu1 hu2
    rw [measureProb_quantum_block_step hsrc hmW hW0 hoffW G hG _ hSuf_tgt hSuf_ign Acc
        (hAcc_ign (m, off, W, G) (by simp)) x (hx (m, off, W, G) (by simp))]
    have hsrc_tl : ∀ a ∈ bs, ∀ b' ∈ bs, src + b'.1 ≤ a.2.1 :=
      fun a ha b' hb' => hsrc_lt a (by simp [ha]) b' (by simp [hb'])
    have h1 := ih hpair_tl hsrc_tl (fun b' hb' => hblks b' (by simp [hb']))
      (fun b' hb' => hRest_tgt b' (by simp [hb'])) (fun b' hb' => hRest_ign b' (by simp [hb']))
      (fun b' hb' => hAcc_ign b' (by simp [hb'])) (Function.update x ⟨off, by omega⟩ true)
      (fun b' hb' i hi => by
        have hle := hpair_hd b' hb'
        have hne : i ≠ ⟨off, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [Function.update_of_ne hne, hx b' (by simp [hb']) i hi])
      (fun y hy => hconst y fun i hi => by
        have hne : i ≠ ⟨off, by omega⟩ := fun h => hi (m, off, W, G) (by simp) (congrArg Fin.val h)
        rw [hy i (fun b' hb' => hi b' (by simp [hb'])), Function.update_of_ne hne])
    have h0 := ih hpair_tl hsrc_tl (fun b' hb' => hblks b' (by simp [hb']))
      (fun b' hb' => hRest_tgt b' (by simp [hb'])) (fun b' hb' => hRest_ign b' (by simp [hb']))
      (fun b' hb' => hAcc_ign b' (by simp [hb'])) x
      (fun b' hb' => hx b' (by simp [hb']))
      (fun y hy => hconst y fun i hi => hy i (fun b' hb' => hi b' (by simp [hb'])))
    rw [h1, h0]; ring

/-- **Active Bernoulli slice peeling**: running `S` identical quantum blocks
`(m, off0 + j * W, W, G)`
before `Rest` produces the exact expectation under `bernoulliTuplePMF S p` over the `S` output bits
`off0 + j * W`. -/
theorem measureProb_active_slice {N src m off0 W S : ℕ}
    (hsrc : src + m ≤ off0) (hmW : m ≤ W) (hW0 : 0 < W) (hoffW : off0 + S * W ≤ N)
    (G : List GateCode) (hG : ∀ g ∈ G, GateCode.WellFormed W g)
    (Rest : List GateCode)
    (hRest_tgt : ∀ g ∈ Rest, off0 + S * W ≤ g.2.1)
    (hRest_ign : ∀ j < S, ∀ g ∈ Rest, ∀ u,
      off0 + j * W + 1 ≤ u → u < off0 + j * W + W → g.2.1 ≠ u ∧ u ∉ g.2.2)
    (Acc : Finset (Fin N → Bool))
    (hAcc_ign : ∀ j < S, ∀ y₁ y₂ : Fin N → Bool,
      (∀ i : Fin N, ¬ (off0 + j * W + 1 ≤ (i : ℕ) ∧ (i : ℕ) < off0 + j * W + W) →
        y₁ i = y₂ i) → (y₁ ∈ Acc ↔ y₂ ∈ Acc))
    (x : Fin N → Bool) (hx : ∀ i : Fin N, off0 ≤ (i : ℕ) → x i = false) :
    let xIn : List Bool := List.ofFn fun j : Fin m => x ⟨src + j.1, by omega⟩
    let p := acceptProb W G xIn
    have hp := acceptProb_mem_Icc_codes W G xIn
    measureProb (Circuit.eval (Circuit.ofCodes N
        ((List.range S).flatMap (fun j => qBlockGates src m (off0 + j * W) G) ++ Rest))
        (ket x)) Acc =
      ∑ z : Fin S → Bool, (bernoulliTuplePMF S p hp.1 hp.2 z).toReal *
        measureProb (Circuit.eval (Circuit.ofCodes N Rest)
          (ket (fun i : Fin N =>
            if h : ∃ j : Fin S, (i : ℕ) = off0 + j.1 * W then
              z (Classical.choose h)
            else x i))) Acc := by
  dsimp only
  set xIn : List Bool := List.ofFn fun j : Fin m => x ⟨src + j.1, by omega⟩
  set p := acceptProb W G xIn
  have hp : 0 ≤ p ∧ p ≤ 1 := acceptProb_mem_Icc_codes W G xIn
  -- Prove by induction on `k ≤ S` peeling blocks `S - k .. S - 1`
  have hgen : ∀ (k : ℕ) (hk : k ≤ S) (y : Fin N → Bool),
      (∀ i : Fin N, (i : ℕ) < off0 → y i = x i) →
      (∀ i : Fin N, off0 + (S - k) * W ≤ (i : ℕ) → y i = false) →
      measureProb (Circuit.eval (Circuit.ofCodes N
          ((List.range k).flatMap
            (fun r => qBlockGates src m (off0 + (S - k + r) * W) G) ++ Rest))
          (ket y)) Acc =
        ∑ z : Fin k → Bool,
          (∏ r : Fin k, if z r then p else 1 - p) *
            measureProb (Circuit.eval (Circuit.ofCodes N Rest)
              (ket (fun i : Fin N =>
                if h : ∃ r : Fin k, (i : ℕ) = off0 + (S - k + r.1) * W then
                  z (Classical.choose h)
                else y i))) Acc := by
    intro k
    induction k with
    | zero =>
      intro _ y _ _
      simp only [List.range_zero, List.flatMap_nil, List.nil_append, Fintype.sum_unique,
        Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      refine congrArg (fun v => measureProb (Circuit.eval (Circuit.ofCodes N Rest) (ket v)) Acc) ?_
      funext i
      rw [dite_eq_right (fun h : ∃ r : Fin 0, _ => h.elim fun r _ => Fin.elim0 r)]
    | succ k ih =>
      intro hk y hy_pre hy_zero
      set j0 := S - (k + 1)
      set off := off0 + j0 * W
      have hj0 : j0 < S := by omega
      have hsucc : S - k = j0 + 1 := by omega
      have hlist : (List.range (k + 1)).flatMap
            (fun r => qBlockGates src m (off0 + (j0 + r) * W) G) ++ Rest =
          ((List.range m).map (fun i => (false, off + i, [src + i])) ++
            G.map (GateCode.shift off)) ++
          ((List.range k).flatMap (fun r => qBlockGates src m (off0 + (S - k + r) * W) G) ++
            Rest) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [qBlockGates, Nat.add_zero, List.append_assoc, off]
        congr 2
        refine congrArg (· ++ Rest) (List.flatMap_congr fun r _ => ?_)
        rw [show j0 + (r + 1) = S - k + r by omega]
      rw [hlist]
      have hoffW' : off + W ≤ N := by
        have : (j0 + 1) * W ≤ S * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.add_mul, one_mul] at this
        dsimp only [off]; omega
      have hSuf_tgt : ∀ g ∈ (List.range k).flatMap
          (fun r => qBlockGates src m (off0 + (S - k + r) * W) G) ++ Rest, off + W ≤ g.2.1 := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨r, _, hg'⟩ := List.mem_flatMap.mp hg
          have hle : (j0 + 1) * W ≤ (S - k + r) * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.add_mul, one_mul] at hle
          rcases List.mem_append.mp hg' with hg' | hg'
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg'; dsimp only [off]; omega
          · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg'; simp only [GateCode.shift, off]; omega
        · have hle : (j0 + 1) * W ≤ S * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.add_mul, one_mul] at hle
          have := hRest_tgt g hg; dsimp only [off]; omega
      have hSuf_ign : ∀ g ∈ (List.range k).flatMap
          (fun r => qBlockGates src m (off0 + (S - k + r) * W) G) ++ Rest,
          ∀ u, off + 1 ≤ u → u < off + W → g.2.1 ≠ u ∧ u ∉ g.2.2 := by
        intro g hg u hu1 hu2
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨r, _, hg'⟩ := List.mem_flatMap.mp hg
          have hle : (j0 + 1) * W ≤ (S - k + r) * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.add_mul, one_mul] at hle
          rcases List.mem_append.mp hg' with hg' | hg'
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'
            have hi := List.mem_range.mp hi
            refine ⟨by dsimp only [off]; omega, ?_⟩
            simp only [List.mem_singleton]; omega
          · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg'
            refine ⟨by simp [GateCode.shift]; omega, ?_⟩
            intro hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem; dsimp only [off] at *; omega
        · exact hRest_ign j0 hj0 g hg u hu1 hu2
      rw [measureProb_quantum_block_step (src := src) (by dsimp only [off]; omega) hmW hW0 hoffW' G
        hG _ hSuf_tgt hSuf_ign Acc (hAcc_ign j0 hj0) y hy_zero]
      have hxIn_eq : (List.ofFn fun i : Fin m => y ⟨src + i.1, by omega⟩) = xIn := by
        dsimp only [xIn]; congr 1; funext i
        exact hy_pre ⟨src + i.1, by omega⟩ (by dsimp only; omega)
      rw [hxIn_eq]
      set yT := Function.update y ⟨off, by omega⟩ true
      have hyT_pre : ∀ i : Fin N, (i : ℕ) < off0 → yT i = x i := fun i hi => by
        have hne : i ≠ ⟨off, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp only [off] at hv; omega
        dsimp only [yT]; rw [Function.update_of_ne hne, hy_pre i hi]
      have hyT_zero : ∀ i : Fin N, off0 + (S - k) * W ≤ (i : ℕ) → yT i = false := fun i hi => by
        have hne : i ≠ ⟨off, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp only [off] at hv; rw [hsucc, Nat.add_mul,
            one_mul] at hi
          omega
        dsimp only [yT]; rw [Function.update_of_ne hne, hy_zero i (by
          rw [hsucc, Nat.add_mul, one_mul] at hi; dsimp only [off]; omega)]
      have hyF_zero : ∀ i : Fin N, off0 + (S - k) * W ≤ (i : ℕ) → y i = false := fun i hi =>
        hy_zero i (by rw [hsucc, Nat.add_mul, one_mul] at hi; dsimp only [off]; omega)
      rw [ih (by omega) yT hyT_pre hyT_zero, ih (by omega) y hy_pre hyF_zero]
      rw [Finset.mul_sum, Finset.mul_sum]
      let hequiv := Fin.consEquiv (fun _ : Fin (k + 1) => Bool)
      rw [← Fintype.sum_equiv hequiv _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      have hbranch (b : Bool) (y' : Fin N → Bool)
          (hy'_off : y' ⟨off, by omega⟩ = b)
          (hy'_ne : ∀ i : Fin N, i ≠ ⟨off, by omega⟩ → y' i = y i) (z : Fin k → Bool) :
          (fun i : Fin N =>
            if h : ∃ r : Fin k, (i : ℕ) = off0 + (S - k + r.1) * W then
              z (Classical.choose h) else y' i) =
          (fun i : Fin N =>
            if h : ∃ r : Fin (k + 1), (i : ℕ) = off0 + (j0 + r.1) * W then
              Fin.cons (α := fun _ => Bool) b z (Classical.choose h) else y i) := by
        funext i
        by_cases hi : (i : ℕ) = off
        · have h1 : ∃ r : Fin (k + 1), (i : ℕ) = off0 + (j0 + r.1) * W := ⟨0, by simp [off, hi]⟩
          have h2 : ¬ ∃ r : Fin k, (i : ℕ) = off0 + (S - k + r.1) * W := by
            rintro ⟨r, hr⟩
            have : (j0 + 1) * W ≤ (S - k + r.1) * W := Nat.mul_le_mul_right W (by omega)
            rw [Nat.add_mul, one_mul] at this; dsimp only [off] at hi; omega
          rw [dite_eq_right h2, dite_eq_left h1]
          have hch0 : Classical.choose h1 = 0 := by
            have hspec := Classical.choose_spec h1
            have : (Classical.choose h1).1 = 0 := by
              by_contra hne
              have : (j0 + 1) * W ≤ (j0 + (Classical.choose h1).1) * W :=
                Nat.mul_le_mul_right W (by omega)
              rw [Nat.add_mul, one_mul] at this; dsimp only [off] at hi; omega
            exact Fin.ext this
          rw [hch0, Fin.cons_zero, show i = ⟨off, by omega⟩ from Fin.ext hi, hy'_off]
        · by_cases h2 : ∃ r : Fin k, (i : ℕ) = off0 + (S - k + r.1) * W
          · have h1 : ∃ r : Fin (k + 1), (i : ℕ) = off0 + (j0 + r.1) * W := by
              obtain ⟨r, hr⟩ := h2
              exact ⟨r.succ, by rw [hr, show j0 + r.succ.1 = S - k + r.1 by simp; omega]⟩
            rw [dite_eq_left h2, dite_eq_left h1]
            have hch : Classical.choose h1 = (Classical.choose h2).succ := by
              have hs1 := Classical.choose_spec h1
              have hs2 := Classical.choose_spec h2
              have hmul : (j0 + (Classical.choose h1).1) * W =
                  (S - k + (Classical.choose h2).1) * W := by omega
              have hval := Nat.eq_of_mul_eq_mul_right hW0 hmul
              exact Fin.ext (by simp; omega)
            rw [hch, Fin.cons_succ]
          · have h1 : ¬ ∃ r : Fin (k + 1), (i : ℕ) = off0 + (j0 + r.1) * W := by
              rintro ⟨r, hr⟩
              cases r using Fin.cases with
              | zero => exact hi (by simpa [off] using hr)
              | succ r => exact h2 ⟨r, by rw [hr, show j0 + r.succ.1 = S - k + r.1 by simp; omega]⟩
            rw [dite_eq_right h2, dite_eq_right h1]
            exact hy'_ne i (fun h => hi (congrArg Fin.val h))
      congr 1
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero]
        simp only [↓reduceIte, Fin.cons_succ, mul_assoc]
        rw [hbranch true yT (by simp [yT]) (fun i hne => Function.update_of_ne hne true y) z]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero]
        simp only [Bool.false_eq_true, ↓reduceIte, Fin.cons_succ, mul_assoc]
        rw [hbranch false y (hy_zero ⟨off, by omega⟩ (by dsimp only [off]; omega))
          (fun _ _ => rfl) z]
  have hS := hgen S le_rfl x (fun _ _ => rfl) (by simpa using hx)
  simp only [Nat.sub_self, Nat.zero_add] at hS
  rw [hS]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  exact (bernoulliTuplePMF_toReal_apply S p hp.1 hp.2 z).symm

end ShiftedReversible

end Papers.arxiv_2411_02602
