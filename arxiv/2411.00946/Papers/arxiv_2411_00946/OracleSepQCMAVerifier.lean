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

public import Papers.arxiv_2411_00946.OracleSepQCMAHelper

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `QCMA^O` Verifier for the OR ∘ Forrelation Problem

Assembles `qcmaForrVerifier := forrSampleCircuit.comp forrThreshCircuit` and proves that for every
oracle `O`, its acceptance probability on `(0^n, List.ofFn row)` (`n ≥ 15`) equals
`forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O n row)` exactly (and equals `0` on
malformed inputs), yielding `orForrProblem_mem_QCMA_O`.

## Main definitions

* `Papers.arxiv_2411_00946.qcmaForrVerifier`: explicit proof-free `QCMA^O` verifier circuit.

## Main results

* `Papers.arxiv_2411_00946.qcmaForrVerifier_acceptProb_eq`
* `Papers.arxiv_2411_00946.orForrProblem_mem_QCMA_O`
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

private theorem getD_eq_getElem_lt' {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem list_getElem_eq_of_eq {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Explicit proof-free `QCMA^O` verifier for the OR ∘ Forrelation problem. -/
noncomputable def qcmaForrVerifier : UniformDualOracleCircuit :=
  forrSampleCircuit.comp (UniformDualOracleCircuit.exists_ofPolyTimeBool
    computableInPolyTime_forrThreshBool).choose

theorem isProofFree_qcmaForrVerifier : qcmaForrVerifier.IsProofFree :=
  UniformDualOracleCircuit.isProofFree_comp isProofFree_forrSampleCircuit
    (UniformDualOracleCircuit.exists_ofPolyTimeBool
      computableInPolyTime_forrThreshBool).choose_spec.2.1

theorem outLen_pos_qcmaForrVerifier (n : ℕ) : 0 < qcmaForrVerifier.outLen n := by
  unfold qcmaForrVerifier
  rw [UniformDualOracleCircuit.outLen_comp,
    ((UniformDualOracleCircuit.exists_ofPolyTimeBool
      computableInPolyTime_forrThreshBool).choose_spec.2.2.1 _).2]
  norm_num

private theorem forrPhi_extractForrBlock_oracleForrRow (O : Set (List Bool))
    [DecidablePred (· ∈ O)] {n : ℕ} (hn : 15 ≤ n) (row : Fin (n ^ 2) → Bool)
    (b : Fin (forrNumBlocks (Nat.log 2 (2 ^ n ^ 2)))) :
    forrPhi (forrBlockDim (Nat.log 2 (2 ^ n ^ 2)))
      (extractForrBlock (orForr_hN hn) (oracleForrRow O n row) b) =
    forrPhi (forrBlockDim (n ^ 2))
      (fun p : ForrCoord (forrBlockDim (n ^ 2)) =>
        decide (List.ofFn row ++ binaryWord (forrNumBlocksExp (n ^ 2)) b.1 ++ [p.1] ++
          List.ofFn p.2 ∈ O)) := by
  have hN := orForr_hN hn
  have hlogN : Nat.log 2 (2 ^ n ^ 2) = n ^ 2 := Nat.log_pow (by omega) (n ^ 2)
  have hL'_ge : forrMinLogN ≤ Nat.log 2 (2 ^ n ^ 2) :=
    (Nat.le_log_iff_pow_le (by omega) (by positivity)).mpr hN
  have h2L : 2 ^ Nat.log 2 (2 ^ n ^ 2) ≤ 2 ^ n ^ 2 := by rw [hlogN]
  have hext : extractForrBlock hN (oracleForrRow O n row) b =
      fun p : ForrCoord (forrBlockDim (Nat.log 2 (2 ^ n ^ 2))) =>
        oracleForrRow O n row
          ⟨(forrCoordIndex hL'_ge b p).1, (forrCoordIndex hL'_ge b p).2.trans_le h2L⟩ :=
    funext fun p => extractForrBlock_apply hN (oracleForrRow O n row) b p hL'_ge h2L
  rw [hext]
  have haux : ∀ {L' : ℕ} (hL' : L' = n ^ 2) (hL'_ge : forrMinLogN ≤ L')
      (h2L' : 2 ^ L' ≤ 2 ^ n ^ 2) (b' : Fin (forrNumBlocks L')),
      forrPhi (forrBlockDim L')
        (fun p : ForrCoord (forrBlockDim L') =>
          oracleForrRow O n row
            ⟨(forrCoordIndex hL'_ge b' p).1, (forrCoordIndex hL'_ge b' p).2.trans_le h2L'⟩) =
      forrPhi (forrBlockDim (n ^ 2))
        (fun p : ForrCoord (forrBlockDim (n ^ 2)) =>
          decide (List.ofFn row ++ binaryWord (forrNumBlocksExp (n ^ 2)) b'.1 ++ [p.1] ++
            List.ofFn p.2 ∈ O)) := by
    intro L' hL' hL'_ge h2L' b'
    subst hL'
    refine congrArg (forrPhi (forrBlockDim (n ^ 2))) ?_
    funext p
    rw [oracleForrRow_apply]
    have hdim := forrBlockDim_ge_42 hL'_ge
    have hbits : binaryWord (n ^ 2) (forrCoordIndex hL'_ge b' p).1 =
        binaryWord (forrNumBlocksExp (n ^ 2)) b'.1 ++ [p.1] ++ List.ofFn p.2 := by
      rw [forrCoordIndex_val]
      let s := binaryWord (forrNumBlocksExp (n ^ 2)) b'.1 ++ [p.1] ++ List.ofFn p.2
      have hlen : s.length = n ^ 2 := by
        dsimp only [s]
        rw [List.length_append, List.length_append, length_binaryWord b'.2,
          List.length_singleton, List.length_ofFn]
        exact hdim.2
      have hlt : binaryValue s < 2 ^ n ^ 2 :=
        lt_of_lt_of_eq (binaryValue_lt_two_pow s) (congrArg (2 ^ ·) hlen)
      exact binaryValue_injective_of_length_eq (by rw [length_binaryWord hlt, hlen]) (by simp)
    simp only [hbits, List.append_assoc]
  exact haux hlogN hL'_ge h2L b

private theorem qcmaForrVerifier_acceptProb_eq_tsum (O : Set (List Bool)) (w : List Bool) :
    qcmaForrVerifier.acceptProb O [] w =
      ∑' raw : List Bool,
        (forrSampleCircuit.outputDist O [] w raw).toReal *
          if forrThreshBool raw then 1 else 0 := by
  let F2 := (UniformDualOracleCircuit.exists_ofPolyTimeBool
    computableInPolyTime_forrThreshBool).choose
  have hF2_spec := (UniformDualOracleCircuit.exists_ofPolyTimeBool
    computableInPolyTime_forrThreshBool).choose_spec
  have hF2_pos : ∀ m, 0 < F2.outLen m := fun m => by rw [(hF2_spec.2.2.1 m).2]; norm_num
  have hF2_acc : ∀ raw, F2.acceptProb O [] raw = if forrThreshBool raw then 1 else 0 :=
    fun raw => hF2_spec.2.2.2 O [] raw
  unfold qcmaForrVerifier
  rw [UniformDualOracleCircuit.acceptProb_comp forrSampleCircuit F2 hF2_pos O [] w]
  exact tsum_congr fun raw => by rw [hF2_acc raw]

private theorem forrSampleCircuit_supp_prefix (O : Set (List Bool)) (w raw : List Bool)
    (hraw : raw ∈ (forrSampleCircuit.outputDist O [] w).support) :
    ∃ sample : List Bool, raw = encPair encBits encBits (w, sample) := by
    rw [UniformDualOracleCircuit.outputDist_eq_measureOut, PMF.mem_support_iff,
      measureOut_eq_ofReal_measureProb] at hraw
    have hpos : 0 < measureProb (forrSampleCircuit.runState O [] w)
        (Finset.univ.filter fun z => forrSampleCircuit.readout w.length z = raw) := by
      by_contra hle; push Not at hle
      exact hraw (by rw [ENNReal.ofReal_eq_zero.mpr hle])
    have hex_z : ∃ z : Fin (forrSampleCircuit.width w.length) → Bool,
        forrSampleCircuit.readout w.length z = raw ∧
        (forrSampleCircuit.runState O [] w).ofLp z ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : measureProb (forrSampleCircuit.runState O [] w)
          (Finset.univ.filter fun z => forrSampleCircuit.readout w.length z = raw) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have := hall z (Finset.mem_filter.mp hz).2
          simp [this]
      linarith
    obtain ⟨z, hrz, hnz⟩ := hex_z
    let L_in := w.length
    have hframe_bits : ∀ j < 2 * L_in + 1,
        readBit z (forrSampleCircuit.outStart L_in + j) = (frame w).getD j false := by
      intro j hj
      let baseX := GateCode.classicalRun (frameCopyCodes 0 (forrSampleCircuit.outStart L_in) L_in)
        (inputState (forrSampleCircuit.width L_in) w)
      have hbase_frame : readBit baseX (forrSampleCircuit.outStart L_in + j) =
          (frame w).getD j false := by
        have hdisj : 0 + L_in ≤ forrSampleCircuit.outStart L_in := by
          rw [forrSampleCircuit_outStart, forrSampleOutStart_eq_ite]; split_ifs <;> omega
        have hle1 : 0 + L_in ≤ forrSampleCircuit.width L_in := by
          have := forrSampleCircuit.le_width L_in; omega
        have hle2 : forrSampleCircuit.outStart L_in + 2 * L_in + 1 ≤
            forrSampleCircuit.width L_in := by
          rw [forrSampleCircuit_width, forrSampleCircuit_outStart]
          rw [forrSampleWidth_eq_add, forrSampleOutStart_eq_ite, forrSampleOutLen_eq_ite]
          split_ifs <;> omega
        rw [readBit_classicalRun_frameCopyCodes (Or.inl hdisj) hle1 hle2 _
          (fun t _ => readBit_inputState_of_le (by dsimp only [L_in] at hdisj ⊢; omega))]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
        have hmap : ((List.range L_in).map fun i =>
            readBit (inputState (forrSampleCircuit.width L_in) w) (0 + i)) = w := by
          refine List.ext_getElem (by simp [L_in]) fun i hi _ => ?_
          simp only [List.getElem_map, List.getElem_range, zero_add]
          rw [readBit_inputState (forrSampleCircuit.le_width L_in),
            getD_eq_getElem_lt' _ _ _ (by omega)]
        rw [hmap]
      let pW : Fin (forrSampleCircuit.width L_in) :=
        ⟨forrSampleCircuit.outStart L_in + j, by
          rw [forrSampleCircuit_width, forrSampleCircuit_outStart]
          rw [forrSampleWidth_eq_add, forrSampleOutStart_eq_ite, forrSampleOutLen_eq_ite]
          split_ifs <;> omega⟩
      have hpres : ∀ (cs : List DualOracleGateCode) (ψ : Qubits (forrSampleCircuit.width L_in)),
          (∀ g ∈ cs, g.WellFormed (forrSampleCircuit.width L_in)) →
          (∀ g ∈ cs, match g with
            | .elem (_, t, _) => t ≠ pW.1
            | .proofQuery _ t => t ≠ pW.1
            | .extQuery _ t => t ≠ pW.1) →
          (∀ u, u pW ≠ baseX pW → ψ.ofLp u = 0) →
          ∀ u, u pW ≠ baseX pW →
            (Circuit.eval (DualOracleGateCode.toCircuit (forrSampleCircuit.width L_in) O [] cs)
              ψ).ofLp u = 0 := by
        intro cs
        induction cs with
        | nil => intro ψ _ _ hψ u hu; simpa using hψ u hu
        | cons g cs ih =>
          intro ψ hcs hne hψ
          rw [DualOracleGateCode.toCircuit_cons, Circuit.eval_append]
          have hg := hcs g (List.mem_cons_self ..)
          have hgn := hne g (List.mem_cons_self ..)
          refine ih _ (fun g' hg' => hcs g' (List.mem_cons_of_mem _ hg'))
            (fun g' hg' => hne g' (List.mem_cons_of_mem _ hg')) fun u hu => ?_
          have hdec : ψ = ∑ v ∈ Finset.univ.filter (fun v : Fin (forrSampleCircuit.width L_in) →
              Bool => v pW = baseX pW), (ψ.ofLp v) • ket v := by
            ext v
            simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
              ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            by_cases hv : v pW = baseX pW
            · rw [Finset.sum_eq_single v]
              · simp
              · intro x _ hxv; simp [Ne.symm hxv]
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) h
            · rw [hψ v hv]; symm
              exact Finset.sum_eq_zero fun x hx => by
                have hne_vx : v ≠ x := fun h => hv (h ▸ (Finset.mem_filter.mp hx).2)
                simp [hne_vx]
          rw [hdec, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun v hv => ?_
          rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply]
          have hvb : v pW = baseX pW := (Finset.mem_filter.mp hv).2
          have h0 :
              (Circuit.eval (DualOracleGateCode.toCircuit _ O [] [g]) (ket v)).ofLp u = 0 := by
            cases g with
            | elem c =>
              rcases c with ⟨isH, t, ctrls⟩
              have htn : t ≠ pW.1 := hgn
              rw [show [DualOracleGateCode.elem (isH, t, ctrls)] =
                  [(isH, t, ctrls)].map .elem from rfl, DualOracleGateCode.toCircuit_map_elem]
              obtain ⟨pg, hpg⟩ : ∃ pg, GateCode.toPlacedGate? _ (isH, t, ctrls) = some pg :=
                Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hg)
              have hC : Circuit.ofCodes _ [(isH, t, ctrls)] = [pg] := by simp [Circuit.ofCodes, hpg]
              rw [hC, Circuit.eval_cons, Circuit.eval_nil]
              cases isH
              · have ht_lt : t < forrSampleCircuit.width L_in := hg.2.2 t (List.mem_cons_self ..)
                rw [GateCode.eval_toPlacedGate_ket hpg ht_lt v, ket_apply]
                have hne_u : ∀ val : Bool, u ≠ Function.update v ⟨t, ht_lt⟩ val := fun val heq =>
                  hu (by
                    have := congrFun heq pW
                    rw [Function.update_of_ne (fun h => htn (congrArg Fin.val h.symm)), hvb] at this
                    exact this)
                simp [hne_u]
              · have ht_lt : t < forrSampleCircuit.width L_in := hg.1
                have hcn : ctrls = [] := hg.2; subst hcn
                rw [GateCode.eval_toPlacedGate_hadamard_ket hpg ht_lt v, WithLp.ofLp_sum,
                  Finset.sum_apply]
                refine Finset.sum_eq_zero fun c _ => ?_
                rw [WithLp.ofLp_smul, Pi.smul_apply, ket_apply]
                have hne_u : u ≠ Function.update v ⟨t, ht_lt⟩ c := fun heq =>
                  hu (by
                    have := congrFun heq pW
                    rw [Function.update_of_ne (fun h => htn (congrArg Fin.val h.symm)), hvb] at this
                    exact this)
                simp [hne_u]
            | proofQuery as t =>
              have hg' : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < forrSampleCircuit.width L_in := hg
              rw [DualOracleGateCode.toCircuit_singleton_proofQuery _ _ as t hg',
                Circuit.eval_cons, Circuit.eval_nil,
                DualOracleGateCode.eval_xorQuery_wireEmb_ket
                  (f := fun s => [].getD (binaryValue s) false), ket_apply]
              have hne_uv : u ≠ v := fun h => hu (h ▸ hvb)
              simp [hne_uv]
            | extQuery as t =>
              have htn : t ≠ pW.1 := hgn
              have hg' : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < forrSampleCircuit.width L_in := hg
              rw [DualOracleGateCode.toCircuit_singleton_extQuery _ _ as t hg',
                Circuit.eval_cons, Circuit.eval_nil,
                DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun s =>
                  let _ := Classical.decPred (· ∈ O); decide (s ∈ O)), ket_apply]
              have hne_u : ∀ val : Bool,
                  u ≠ Function.update v ⟨t, hg'.2 t (List.mem_cons_self ..)⟩ val := fun val heq =>
                hu (by
                  have := congrFun heq pW
                  rw [Function.update_of_ne (fun h => htn (congrArg Fin.val h.symm)), hvb] at this
                  exact this)
              simp [hne_u]
          rw [h0, smul_eq_mul, mul_zero]
      have hz_eq : z pW = baseX pW := by
        by_contra hne_p
        apply hnz
        rw [UniformDualOracleCircuit.runState_eq_run]
        dsimp only [Circuit.run]
        by_cases hact : forrSampleIsAct L_in = true
        · have hgates_eq : forrSampleCircuit.gates L_in =
              (frameCopyCodes 0 (forrSampleCircuit.outStart L_in) L_in).map .elem ++
                (List.range (forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in))).flatMap
                  (forrSampleBlockSeq L_in) := by
            rw [forrSampleCircuit_gates, forrSampleCircuit_outStart]
            rw [forrSampleGates_eq_ite]
            rw [ite_eq_left hact]
          rw [hgates_eq, DualOracleGateCode.toCircuit_append, Circuit.eval_append,
            DualOracleGateCode.toCircuit_map_elem]
          have hfc_cl : GateCode.IsClassical (forrSampleCircuit.width L_in)
              (frameCopyCodes 0 (forrSampleCircuit.outStart L_in) L_in) :=
            isClassical_frameCopyCodes
              (Or.inl (by
                rw [forrSampleCircuit_outStart, forrSampleOutStart_eq_ite]
                rw [ite_eq_left hact]; omega))
              (by have := forrSampleCircuit.le_width L_in; omega)
              (by
                rw [forrSampleCircuit_width, forrSampleCircuit_outStart]
                rw [forrSampleWidth_eq_add, forrSampleOutStart_eq_ite, forrSampleOutLen_eq_ite]
                rw [ite_eq_left hact, ite_eq_left hact]; omega)
          rw [Circuit.eval_ofCodes_ket hfc_cl]
          refine hpres _ (ket baseX)
            (fun g hg => forrSampleCircuit.wellFormed L_in g
              (by rw [hgates_eq]; exact List.mem_append_right _ hg))
            (fun g hg => ?_) (fun u hu => by
              rw [ket_apply, ite_eq_right (fun (h : u = baseX) => hu (congrFun h pW))]) z hne_p
          obtain ⟨b, _, hgb⟩ := List.mem_flatMap.mp hg
          have hpW_val : pW.1 = L_in + 2 +
              forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in) + j := by
            dsimp only [pW]
            rw [forrSampleCircuit_outStart, forrSampleOutStart_eq_ite]
            rw [ite_eq_left hact]
          rw [forrSampleBlockSeq_eq_append] at hgb
          rcases List.mem_append.mp hgb with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp h1
              have hi' := List.mem_range.mp hi
              split_ifs at hg'
              · rw [List.mem_singleton.mp hg']; dsimp only; omega
              · simp at hg'
            · simp only [forrBlockGates_eq_append, List.mem_append, List.mem_map, List.mem_cons,
                List.not_mem_nil, or_false] at h2
              rcases h2 with (((((((((⟨c, hc, rfl⟩ | (rfl | rfl)) | rfl) | ⟨c, hc, rfl⟩) | rfl) |
                rfl) | ⟨c, hc, rfl⟩) | (rfl | rfl)) | rfl))
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; dsimp only; omega
              · dsimp only; omega
              · dsimp only; omega
              · dsimp only; omega
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; dsimp only; omega
              · dsimp only; omega
              · dsimp only; omega
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; dsimp only; omega
              · dsimp only; omega
              · dsimp only; omega
              · dsimp only; omega
          · obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp h3
            have hi' := List.mem_range.mp hi
            split_ifs at hg'
            · rw [List.mem_singleton.mp hg']; dsimp only; omega
            · simp at hg'
        · have hgates_eq : forrSampleCircuit.gates L_in =
              (frameCopyCodes 0 (forrSampleCircuit.outStart L_in) L_in).map .elem := by
            rw [forrSampleCircuit_gates, forrSampleCircuit_outStart]
            rw [forrSampleGates_eq_ite, forrSampleOutStart_eq_ite]
            rw [ite_eq_right hact, ite_eq_right hact]
          rw [hgates_eq, DualOracleGateCode.toCircuit_map_elem]
          have hfc_cl : GateCode.IsClassical (forrSampleCircuit.width L_in)
              (frameCopyCodes 0 (forrSampleCircuit.outStart L_in) L_in) :=
            isClassical_frameCopyCodes
              (Or.inl (by
                rw [forrSampleCircuit_outStart, forrSampleOutStart_eq_ite]
                rw [ite_eq_right hact]; omega))
              (by have := forrSampleCircuit.le_width L_in; omega)
              (by
                rw [forrSampleCircuit_width, forrSampleCircuit_outStart]
                rw [forrSampleWidth_eq_add, forrSampleOutStart_eq_ite, forrSampleOutLen_eq_ite]
                rw [ite_eq_right hact, ite_eq_right hact]; omega)
          rw [Circuit.eval_ofCodes_ket hfc_cl, ket_apply,
            ite_eq_right (fun (h : z = baseX) => hne_p (congrFun h pW))]
      rw [readBit_of_lt _ pW.2, ← hbase_frame, readBit_of_lt _ pW.2]
      exact hz_eq
    refine ⟨raw.drop (2 * L_in + 1), ?_⟩
    rw [encPair_apply, encBits_apply, encBits_apply]
    have hlen_ge : 2 * L_in + 1 ≤ raw.length := by
      rw [← hrz, forrSampleCircuit.length_readout, forrSampleCircuit_outLen]
      rw [forrSampleOutLen_eq_ite]; split_ifs <;> omega
    have htake : raw.take (2 * L_in + 1) = frame w := by
      refine List.ext_getElem (by simp [hlen_ge, length_frame, L_in]) fun j hj _ => ?_
      have hj' : j < 2 * L_in + 1 := by
        rw [List.length_take, Nat.min_eq_left hlen_ge] at hj; exact hj
      rw [List.getElem_take]
      simp only [← hrz, UniformDualOracleCircuit.readout_eq_ofFn, List.getElem_ofFn,
        ← readBit_fin z]
      rw [hframe_bits j hj', getD_eq_getElem_lt' _ _ _ (by rw [length_frame]; exact hj')]
    rw [← htake, List.take_append_drop]

private theorem forrBlockAmp_sq_sum_one (m : ℕ) (w : ForrCoord m → Bool) :
    ∑ v : Fin m → Bool, forrBlockAmp m w v ^ 2 = 1 := by
  classical
  let Ob : Set (List Bool) := {s | ∃ p : ForrCoord m,
    s = [p.1] ++ List.ofFn p.2 ∧ w p = true}
  have hev := eval_forrBlockGates_ket (W := m + 2) (qOff := 0) (bWire := m)
    (tWire := m + 1) (m := m) (prefWires := []) Ob [] (fun _ => false)
    List.nodup_nil (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) (by simp)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun _ => rfl) rfl rfl
  have hev' :
      Circuit.eval (DualOracleGateCode.toCircuit (m + 2) Ob [] (forrBlockGates [] 0 m (m + 1) m))
        (ket (fun _ : Fin (m + 2) => false)) =
      ∑ z : Fin m → Bool, ((forrBlockAmp m w z : ℝ) : ℂ) •
        ket (glue (blockEmb 0 (by omega : 0 + m ≤ m + 2)) z (fun _ => false)) := by
    refine hev.trans (Finset.sum_congr rfl fun z _ => ?_)
    congr 2; congr 1
    funext p
    rw [Bool.eq_iff_iff]
    refine (@decide_eq_true_iff _ (Classical.decPred (· ∈ Ob) _)).trans ?_
    simp only [List.map_nil, List.nil_append, Ob, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, hwt⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hq
      have hqp : p = q := Prod.ext hq.1 (List.ofFn_injective hq.2)
      rwa [hqp]
    · intro h; exact ⟨p, rfl, h⟩
  have hn1 : ‖∑ z : Fin m → Bool, ((forrBlockAmp m w z : ℝ) : ℂ) •
      ket (glue (blockEmb 0 (by omega : 0 + m ≤ m + 2)) z (fun _ => false))‖ ^ 2 = 1 := by
    rw [← hev', Circuit.norm_eval, norm_ket, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hn1
  rw [← hn1]
  let glEmb : (Fin m → Bool) ↪ (Fin (m + 2) → Bool) :=
    ⟨fun z => glue (blockEmb 0 (by omega : 0 + m ≤ m + 2)) z (fun _ => false),
     fun z₁ z₂ h => by simpa using congrArg (· ∘ blockEmb 0 (by omega : 0 + m ≤ m + 2)) h⟩
  have hgl (z : Fin m → Bool) :
      glEmb z = glue (blockEmb 0 (by omega : 0 + m ≤ m + 2)) z (fun _ => false) := rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map glEmb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single v]
    · rw [hgl v]
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro u _ huv
      have hne : glEmb v ≠ glEmb u := fun h => huv (glEmb.injective h).symm
      rw [hgl v, hgl u] at hne
      rw [hgl v]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hzero : ∀ v : Fin m → Bool,
        (if u = glue (blockEmb 0 (by omega : 0 + m ≤ m + 2)) v (fun _ => false) then
          ((forrBlockAmp m w v : ℝ) : ℂ) else 0) = 0 := fun v => by
      have hne : u ≠ glue (blockEmb 0 (by omega : 0 + m ≤ m + 2)) v (fun _ => false) :=
        fun h => hu (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, h.symm⟩)
      simp [hne]
    simp [hzero]

private def forrSampleOf {K m : ℕ} (Z : Fin K → Fin m → Bool) : List Bool :=
  (List.finRange K).flatMap fun b => List.ofFn (Z b)

private theorem forrSampleOf_len {K m : ℕ} (Z : Fin K → Fin m → Bool) :
    (forrSampleOf Z).length = K * m := by
  simp [forrSampleOf, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

private theorem forrSampleOf_slice {K m : ℕ} (Z : Fin K → Fin m → Bool) (b : Fin K) :
    ((forrSampleOf Z).drop (b.1 * m)).take m = List.ofFn (Z b) := by
  have hget (j : ℕ) (hj : j < m) : (forrSampleOf Z)[b.1 * m + j]'(by
      rw [forrSampleOf_len]
      have : (b.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m b.2
      have : b.1 * m + m = (b.1 + 1) * m := by ring
      omega) = Z b ⟨j, hj⟩ := by
    let pre : List (Fin K) :=
      (List.range b.1).pmap (fun i hi => ⟨i, hi⟩) (fun _ h => (List.mem_range.mp h).trans b.2)
    have hsplit : List.finRange K =
        pre ++
          b :: (List.range' (b.1 + 1) (K - b.1 - 1)).pmap (fun i hi => ⟨i, hi⟩)
            (fun _ h => by obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp h; omega) := by
      refine List.ext_getElem (by simp [pre]; omega) fun i hi _ => ?_
      rw [List.getElem_finRange]
      by_cases hib : i < b.1
      · rw [List.getElem_append_left (by simp [pre, hib])]; simp [pre]
      · rw [List.getElem_append_right (by simp [pre]; omega)]
        by_cases heq : i = b.1
        · subst heq; simp [pre]
        · have hpos : i - pre.length = (i - b.1 - 1) + 1 := by simp [pre]; omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_pmap, List.getElem_range']
          exact Fin.ext (by simp; omega)
    have hflat : forrSampleOf Z =
        (pre.flatMap fun c => List.ofFn (Z c)) ++
        List.ofFn (Z b) ++
        (((List.range' (b.1 + 1) (K - b.1 - 1)).pmap (fun i hi => ⟨i, hi⟩)
          (fun _ h => by obtain ⟨t, ht, rfl⟩ := List.mem_range'.mp h; omega)).flatMap
            fun c => List.ofFn (Z c)) := by
      dsimp only [forrSampleOf]; rw [hsplit]
      simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hpre : (pre.flatMap fun c => List.ofFn (Z c)).length = b.1 * m := by
      simp [pre, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    conv_lhs => simp only [hflat, List.append_assoc]
    rw [List.getElem_append_right (by omega),
      List.getElem_append_left (by rw [hpre]; simp [hj]), List.getElem_ofFn]
    congr 1; exact Fin.ext (by dsimp only; rw [hpre]; omega)
  refine List.ext_getElem (by
    rw [List.length_take, List.length_drop, forrSampleOf_len, List.length_ofFn]
    have : (b.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m b.2
    have : b.1 * m + m = (b.1 + 1) * m := by ring
    omega) fun j hj _ => ?_
  have hjm : j < m := by rw [List.length_take, lt_min_iff] at hj; exact hj.1
  rw [List.getElem_take, List.getElem_drop, hget j hjm, List.getElem_ofFn]

private def forrBlkState {W m : ℕ} (hm0 : 0 < m) (outOff : ℕ) (baseX : Fin W → Bool)
    (r : ℕ) (Z : Fin r → Fin m → Bool) : Fin W → Bool :=
  fun idx =>
    if h : outOff ≤ idx.1 ∧ idx.1 < outOff + r * m then
      let j := (idx.1 - outOff) / m
      let t := (idx.1 - outOff) % m
      have hj : j < r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      Z ⟨j, hj⟩ ⟨t, Nat.mod_lt _ hm0⟩
    else baseX idx

private theorem forrBlkState_of_mem {W m : ℕ} (hm0 : 0 < m) (outOff : ℕ) (baseX : Fin W → Bool)
    (r : ℕ) (Z : Fin r → Fin m → Bool) (idx : Fin W)
    (h : outOff ≤ idx.1 ∧ idx.1 < outOff + r * m) :
    forrBlkState hm0 outOff baseX r Z idx =
      Z ⟨(idx.1 - outOff) / m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
        ⟨(idx.1 - outOff) % m, Nat.mod_lt _ hm0⟩ := by
  dsimp only [forrBlkState]
  exact dite_eq_left h

private theorem forrSampleCircuit_runState_valid (O : Set (List Bool)) [DecidablePred (· ∈ O)]
    (n : ℕ) (hn : 15 ≤ n) (row : Fin (n ^ 2) → Bool) :
    let w := encPair encBits encBits (List.replicate n false, List.ofFn row)
    let L := n ^ 2
    let L_in := w.length
    let k := forrNumBlocksExp L
    let K := forrNumBlocks L
    let m := forrBlockDim L
    let W := forrSampleCircuit.width L_in
    let frameOff := L_in + 2 + k
    let outOff := frameOff + (2 * L_in + 1)
    let baseX : Fin W → Bool :=
      GateCode.classicalRun (frameCopyCodes 0 frameOff L_in) (inputState W w)
    have hL_ge : forrMinLogN ≤ L := by rw [forrMinLogN_eq]; dsimp only [L]; nlinarith
    have hm0 : 0 < m := by have := (forrBlockDim_ge_42 hL_ge).1; omega
    forrSampleCircuit.runState O [] w =
      ∑ Z : Fin K → Fin m → Bool,
        (∏ b : Fin K,
          ((forrBlockAmp m
            (fun p : ForrCoord m =>
              decide (List.ofFn row ++ binaryWord k b.1 ++ [p.1] ++ List.ofFn p.2 ∈ O))
            (Z b) : ℝ) : ℂ)) •
          ket (forrBlkState hm0 outOff baseX K Z) := by
  intro w L L_in k K m W frameOff outOff baseX hL_ge hm0
  have hL_in_eq : L_in = (n + 1) * (n + 1) := by
    dsimp only [L_in, w]
    rw [length_encPair, encBits_apply, encBits_apply, List.length_replicate, List.length_ofFn]
    ring
  have hL_in_split : 2 * n + 1 + L = L_in := by rw [hL_in_eq]; dsimp only [L]; ring
  have hsq_n : sqPredRoot L_in = n := by rw [hL_in_eq]; exact sqPredRoot_apply n
  have hact : forrSampleIsAct L_in = true := by
    rw [forrSampleIsAct_eq_decide]
    rw [decide_eq_true_eq, hsq_n]; exact ⟨hn, hL_in_eq.symm⟩
  have hL_eq : sqPredRoot L_in * sqPredRoot L_in = L := by rw [hsq_n]; dsimp only [L]; ring
  have hdim := forrBlockDim_ge_42 hL_ge
  have hW_eq : W = outOff + K * m := by
    dsimp only [W, outOff, frameOff, K, m, k]
    rw [forrSampleCircuit_width]
    rw [forrSampleWidth_eq_add, forrSampleOutStart_eq_ite, forrSampleOutLen_eq_ite]
    rw [ite_eq_left hact, ite_eq_left hact, hL_eq]; omega
  have houtStart_eq : forrSampleCircuit.outStart L_in = frameOff := by
    rw [forrSampleCircuit_outStart, forrSampleOutStart_eq_ite]; dsimp only [frameOff, k]
    rw [ite_eq_left hact, hL_eq]
  have houtLen_eq : forrSampleCircuit.outLen L_in = (2 * L_in + 1) + K * m := by
    rw [forrSampleCircuit_outLen, forrSampleOutLen_eq_ite]; dsimp only [K, m]
    rw [ite_eq_left hact, hL_eq]
  have hbase_read (p : ℕ) :
      readBit baseX p =
        if frameOff ≤ p ∧ p < frameOff + 2 * L_in + 1 then (frame w).getD (p - frameOff) false
        else readBit (inputState W w) p := by
    have h1 := readBit_classicalRun_frameCopyCodes (W := W)
      (Or.inl (show 0 + L_in ≤ frameOff by dsimp only [frameOff]; omega))
      (show 0 + L_in ≤ W by dsimp only [W]; have := forrSampleCircuit.le_width L_in; omega)
      (show frameOff + 2 * L_in + 1 ≤ W by rw [hW_eq]; dsimp only [outOff]; omega)
      (inputState W w)
      (fun j _ => readBit_inputState_of_le (show w.length ≤ frameOff + j by
        dsimp only [frameOff, L_in]; omega)) p
    have hmap : ((List.range L_in).map fun i => readBit (inputState W w) (0 + i)) = w := by
      refine List.ext_getElem (by simp [L_in]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, zero_add]
      rw [readBit_inputState
            (show w.length ≤ W by dsimp only [W]; exact forrSampleCircuit.le_width L_in),
        getD_eq_getElem_lt' _ _ _ (by simpa [L_in] using hi)]
    simpa only [baseX, hmap] using h1
  have hbase_y : (List.range' (2 * n + 1) L).map (readBit baseX) = List.ofFn row := by
    refine List.ext_getElem (by simp [L]) fun i hi _ => ?_
    have hiL : i < L := by simpa [L] using hi
    simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn]
    have hnot_fr :
        ¬ (frameOff ≤ 2 * n + 1 + 1 * i ∧ 2 * n + 1 + 1 * i < frameOff + 2 * L_in + 1) := by
      intro h; dsimp only [frameOff] at h; omega
    rw [hbase_read, ite_eq_right hnot_fr,
      readBit_inputState
        (show w.length ≤ W by dsimp only [W]; exact forrSampleCircuit.le_width L_in)]
    have h2n : 2 * n + 1 + 1 * i < w.length := by
      change 2 * n + 1 + 1 * i < L_in; omega
    rw [getD_eq_getElem_lt' _ _ _ h2n]
    simp only [w, encPair_apply, encBits_apply]
    rw [List.getElem_append_right (by rw [length_frame, List.length_replicate]; omega)]
    simp only [length_frame, List.length_replicate, List.getElem_ofFn]
    congr 1; ext; dsimp only; omega
  let blkState (r : ℕ) (Z : Fin r → Fin m → Bool) : Fin W → Bool :=
    forrBlkState hm0 outOff baseX r Z
  have hblk0 (Z : Fin 0 → Fin m → Bool) : blkState 0 Z = baseX := by
    funext idx; dsimp only [blkState, forrBlkState]
    rw [dite_eq_right (by omega)]
  let bGates (b : ℕ) : List DualOracleGateCode :=
    forrPrefixGates (L_in + 2) k b ++
      forrBlockGates (List.range' (2 * n + 1) L ++ List.range' (L_in + 2) k)
        (outOff + b * m) L_in (L_in + 1) m ++
      forrPrefixGates (L_in + 2) k b
  let wBlk (b : Fin K) : ForrCoord m → Bool :=
    fun p => decide (List.ofFn row ++ binaryWord k b.1 ++ [p.1] ++ List.ofFn p.2 ∈ O)
  have hblocks : ∀ (r : ℕ) (hr : r ≤ K),
      Circuit.eval (DualOracleGateCode.toCircuit W O []
        ((List.range r).flatMap bGates)) (ket baseX) =
      ∑ Z : Fin r → Fin m → Bool,
        (∏ j : Fin r, ((forrBlockAmp m (wBlk ⟨j.1, j.2.trans_le hr⟩) (Z j) : ℝ) : ℂ)) •
          ket (blkState r Z) := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, DualOracleGateCode.toCircuit_nil,
        Circuit.eval_nil]
      rw [Finset.sum_eq_single (fun j : Fin 0 => Fin.elim0 j)]
      · simp [hblk0]
      · intro Z _ hZ; exfalso; apply hZ; funext j; exact Fin.elim0 j
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, DualOracleGateCode.toCircuit_append,
        Circuit.eval_append, ih (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
        map_sum]
      have hrK : r < K := by omega
      have hstep (Z : Fin r → Fin m → Bool) :
          Circuit.eval (DualOracleGateCode.toCircuit W O [] (bGates r)) (ket (blkState r Z)) =
            ∑ z : Fin m → Bool,
              ((forrBlockAmp m (wBlk ⟨r, hrK⟩) z : ℝ) : ℂ) •
                ket (blkState (r + 1) (Fin.snoc Z z)) := by
        dsimp only [bGates]
        rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append,
          Circuit.eval_append, Circuit.eval_append]
        have hpk_le : L_in + 2 + k ≤ W := by
          rw [hW_eq]; dsimp only [outOff, frameOff]; omega
        rw [eval_forrPrefixGates_ket hpk_le]
        set X1 : Fin W → Bool := fun idx =>
          if L_in + 2 ≤ idx.1 ∧ idx.1 < L_in + 2 + k then
            blkState r Z idx ^^ (binaryWord k r).getD (idx.1 - (L_in + 2)) false
          else blkState r Z idx
        have hq_le : outOff + r * m + m ≤ W := by
          have h1 : (r + 1) * m ≤ K * m := Nat.mul_le_mul_right m hr
          have h2 : r * m + m = (r + 1) * m := by ring
          rw [hW_eq]; omega
        have hpref_read :
            (List.range' (2 * n + 1) L ++ List.range' (L_in + 2) k).map (readBit X1) =
              List.ofFn row ++ binaryWord k r := by
          rw [List.map_append]
          congr 1
          · rw [← hbase_y]
            refine List.map_congr_left fun a ha => ?_
            obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
            have ha_lt : 2 * n + 1 + 1 * i < L_in := by omega
            rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
            dsimp only [X1, blkState, forrBlkState]
            rw [ite_eq_right (by omega), dite_eq_right (by dsimp only [outOff, frameOff]; omega)]
          · refine List.ext_getElem (by rw [List.length_map, List.length_range',
              length_binaryWord hrK]) fun i hi _ => ?_
            have hik : i < k := by simpa using hi
            simp only [List.getElem_map, List.getElem_range']
            rw [readBit_of_lt _ (by omega)]
            dsimp only [X1, blkState, forrBlkState]
            have h1 : L_in + 2 ≤ L_in + 2 + 1 * i ∧ L_in + 2 + 1 * i < L_in + 2 + k := by omega
            have h2 : ¬ (outOff ≤ L_in + 2 + 1 * i ∧ L_in + 2 + 1 * i < outOff + r * m) := by
              dsimp only [outOff, frameOff]; omega
            rw [ite_eq_left h1, dite_eq_right h2]
            have h3 : baseX ⟨L_in + 2 + 1 * i, by omega⟩ = false := by
              rw [← readBit_fin baseX, hbase_read, ite_eq_right (by dsimp only [frameOff]; omega)]
              exact readBit_inputState_of_le (by dsimp only [L_in]; omega)
            rw [h3, Bool.false_xor, show L_in + 2 + 1 * i - (L_in + 2) = i by omega,
              getD_eq_getElem_lt' _ _ _ (by rw [length_binaryWord hrK]; exact hik)]
        have hblock_ev := eval_forrBlockGates_ket (W := W) (qOff := outOff + r * m)
          (bWire := L_in) (tWire := L_in + 1) (m := m)
          (prefWires := List.range' (2 * n + 1) L ++ List.range' (L_in + 2) k)
          O [] X1
          (by
            rw [List.nodup_append]
            exact ⟨List.nodup_range', List.nodup_range', fun a ha b hb heq => by
              subst heq
              obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
              obtain ⟨j, hj, heq2⟩ := List.mem_range'.mp hb
              have : 2 * n + 1 + L = L_in := by rw [hL_in_eq]; dsimp only [L]; ring
              omega⟩)
          (fun i hi => by
            have : 2 * n + 1 + L = L_in := by rw [hL_in_eq]; dsimp only [L]; ring
            rcases List.mem_append.mp hi with hi | hi <;>
              (obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi; omega))
          (fun i hi => by
            have : 2 * n + 1 + L = L_in := by rw [hL_in_eq]; dsimp only [L]; ring
            rcases List.mem_append.mp hi with hi | hi <;>
              (obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi
               dsimp only [outOff, frameOff]; omega))
          (fun hi => by
            have : 2 * n + 1 + L = L_in := by rw [hL_in_eq]; dsimp only [L]; ring
            rcases List.mem_append.mp hi with hi | hi <;>
              (obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega))
          (fun hi => by
            have : 2 * n + 1 + L = L_in := by rw [hL_in_eq]; dsimp only [L]; ring
            rcases List.mem_append.mp hi with hi | hi <;>
              (obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega))
          hq_le (by omega) (by omega)
          (by dsimp only [outOff, frameOff]; omega) (by dsimp only [outOff, frameOff]; omega)
          (by omega)
          (fun i => by
            have hv : (blockEmb (outOff + r * m) hq_le i : ℕ) = outOff + r * m + i.1 := by
              simp [blockEmb_apply_val]; omega
            dsimp only [X1, blkState, forrBlkState]
            rw [ite_eq_right (by rw [hv]; dsimp only [outOff, frameOff]; omega),
              dite_eq_right (by rw [hv]; omega), ← readBit_fin baseX, hbase_read, hv,
              ite_eq_right (by dsimp only [outOff, frameOff]; omega)]
            exact readBit_inputState_of_le (by dsimp only [outOff, frameOff, L_in]; omega))
          (by
            dsimp only [X1, blkState, forrBlkState]
            rw [ite_eq_right (by omega), dite_eq_right (by dsimp only [outOff, frameOff]; omega),
              ← readBit_fin baseX, hbase_read, ite_eq_right (by dsimp only [frameOff]; omega)]
            exact readBit_inputState_of_le (by dsimp only [L_in]; omega))
          (by
            dsimp only [X1, blkState, forrBlkState]
            rw [ite_eq_right (by omega), dite_eq_right (by dsimp only [outOff, frameOff]; omega),
              ← readBit_fin baseX, hbase_read, ite_eq_right (by dsimp only [frameOff]; omega)]
            exact readBit_inputState_of_le (by dsimp only [L_in]; omega))
        rw [hblock_ev, map_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [map_smul, eval_forrPrefixGates_ket hpk_le]
        refine congrArg₂ (· • ·) ?_ (congrArg ket (funext fun idx => ?_))
        · congr 2
          funext p
          rw [hpref_read]
          exact decide_eq_decide.mpr Iff.rfl
        by_cases h1 : L_in + 2 ≤ idx.1 ∧ idx.1 < L_in + 2 + k
        · have h2 : ¬ (outOff + r * m ≤ idx.1 ∧ idx.1 < outOff + r * m + m) := by
            dsimp only [outOff, frameOff]; omega
          have h3 : ¬ (outOff ≤ idx.1 ∧ idx.1 < outOff + (r + 1) * m) := by
            dsimp only [outOff, frameOff]; omega
          have h4 : ¬ (outOff ≤ idx.1 ∧ idx.1 < outOff + r * m) := by
            dsimp only [outOff, frameOff]; omega
          rw [ite_eq_left h1, glue_blockEmb_apply, dite_eq_right h2]
          dsimp only [X1, blkState, forrBlkState]
          rw [ite_eq_left h1, dite_eq_right h4, dite_eq_right h3, Bool.xor_assoc, Bool.xor_self,
            Bool.xor_false]
        · rw [ite_eq_right h1, glue_blockEmb_apply]
          by_cases h2 : outOff + r * m ≤ idx.1 ∧ idx.1 < outOff + r * m + m
          · have hmul : (r + 1) * m = r * m + m := by ring
            have h3 : outOff ≤ idx.1 ∧ idx.1 < outOff + (r + 1) * m := by omega
            rw [dite_eq_left h2]
            dsimp only [blkState, forrBlkState]
            rw [dite_eq_left h3]
            have hdiv : (idx.1 - outOff) / m = r := by
              have hdiff : idx.1 - outOff = m * r + (idx.1 - (outOff + r * m)) := by
                rw [mul_comm m r]; omega
              rw [hdiff, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega : idx.1 - (outOff + r * m) < m), add_zero]
            have hmod : (idx.1 - outOff) % m = idx.1 - (outOff + r * m) := by
              have hdiff : idx.1 - outOff = m * r + (idx.1 - (outOff + r * m)) := by
                rw [mul_comm m r]; omega
              rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hfin_j : (⟨(idx.1 - outOff) / m,
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ : Fin (r + 1)) = Fin.last r :=
              Fin.ext hdiv
            rw [hfin_j, Fin.snoc_last]
            congr 1; exact Fin.ext hmod.symm
          · rw [dite_eq_right h2]
            dsimp only [X1, blkState, forrBlkState]
            rw [ite_eq_right h1]
            by_cases h3 : outOff ≤ idx.1 ∧ idx.1 < outOff + r * m
            · have hmul : (r + 1) * m = r * m + m := by ring
              have h4 : outOff ≤ idx.1 ∧ idx.1 < outOff + (r + 1) * m := by omega
              rw [dite_eq_left h3, dite_eq_left h4]
              have hfin : (⟨(idx.1 - outOff) / m,
                  Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ : Fin (r + 1)) =
                  Fin.castSucc ⟨(idx.1 - outOff) / m,
                    Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ := rfl
              rw [hfin, Fin.snoc_castSucc]
            · have hmul : (r + 1) * m = r * m + m := by ring
              have h4 : ¬ (outOff ≤ idx.1 ∧ idx.1 < outOff + (r + 1) * m) := by omega
              rw [dite_eq_right h3, dite_eq_right h4]
      simp_rw [map_smul, hstep, smul_sum, smul_smul]
      have hcomp_snoc := Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (r + 1) => Fin m → Bool)
        (fun Z : Fin (r + 1) → Fin m → Bool =>
          ((∏ j : Fin (r + 1),
            ((forrBlockAmp m (wBlk ⟨j.1, j.2.trans_le hr⟩) (Z j) : ℝ) : ℂ)) •
            ket (blkState (r + 1) Z) : Qubits W))
      rw [← hcomp_snoc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun z _ => ?_
      rw [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_last]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.snoc_castSucc]; rfl
  rw [UniformDualOracleCircuit.runState_eq_run]
  dsimp only [Circuit.run]
  have hgates_eq : forrSampleCircuit.gates L_in =
      (frameCopyCodes 0 frameOff L_in).map .elem ++ (List.range K).flatMap bGates := by
    have hseq_eq : forrSampleBlockSeq L_in = bGates := funext fun b => by
      rw [forrSampleBlockSeq_eq_append]; dsimp only [bGates, outOff, frameOff, k, m]
      rw [hL_eq, hsq_n]
    rw [forrSampleCircuit_gates]
    rw [forrSampleGates_eq_ite, forrSampleOutStart_eq_ite]; dsimp only [frameOff, K]
    rw [ite_eq_left hact, ite_eq_left hact, hL_eq, hseq_eq]
  rw [hgates_eq, DualOracleGateCode.toCircuit_append, Circuit.eval_append,
    DualOracleGateCode.toCircuit_map_elem]
  have hfc_cl : GateCode.IsClassical W (frameCopyCodes 0 frameOff L_in) :=
    isClassical_frameCopyCodes
      (Or.inl (show 0 + L_in ≤ frameOff by dsimp only [frameOff]; omega))
      (show 0 + L_in ≤ W by dsimp only [W]; have := forrSampleCircuit.le_width L_in; omega)
      (show frameOff + 2 * L_in + 1 ≤ W by rw [hW_eq]; dsimp only [outOff]; omega)
  rw [Circuit.eval_ofCodes_ket hfc_cl]
  exact hblocks K le_rfl

private theorem tsum_measureOut_linear_comb {W : ℕ} {α β : Type*} [Fintype α]
    (ψ : Qubits W) (hψ : ‖ψ‖ = 1) (read : (Fin W → Bool) → β)
    (c : α → ℝ) (st : α → Fin W → Bool) (raw : α → β)
    (hψ_eq : ψ = ∑ a : α, ((c a : ℝ) : ℂ) • ket (st a))
    (hread : ∀ a, read (st a) = raw a)
    (hraw_inj : Function.Injective raw) (g : β → ℝ) :
    (∑' r : β, (measureOut ψ hψ read r).toReal * g r) =
    ∑ a : α, c a ^ 2 * g (raw a) := by
  classical
  have hst_inj : Function.Injective st := fun a₁ a₂ h =>
    hraw_inj (by rw [← hread a₁, ← hread a₂, h])
  have hψ_at (a : α) : ψ.ofLp (st a) = ((c a : ℝ) : ℂ) := by
    rw [hψ_eq, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
    · simp [ket_apply]
    · intro a' _ hne
      have : st a ≠ st a' := fun h => hne (hst_inj h).symm
      simp [ket_apply, this]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hψ_zero {u : Fin W → Bool} (hnu : ∀ a, u ≠ st a) : ψ.ofLp u = 0 := by
    rw [hψ_eq, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ => by simp [ket_apply, hnu a]
  have hout_raw (a : α) : (measureOut ψ hψ read (raw a)).toReal = c a ^ 2 := by
    rw [measureOut_eq_ofReal_measureProb, ENNReal.toReal_ofReal (measureProb_nonneg _ _),
      measureProb, Finset.sum_eq_single (st a)]
    · rw [hψ_at a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro u hu hne
      have hnu : ∀ a', u ≠ st a' := fun a' heq => by
        have hEq : raw a' = raw a := by rw [← hread a', ← heq, (Finset.mem_filter.mp hu).2]
        exact hne (heq.trans (congrArg st (hraw_inj hEq)))
      rw [hψ_zero hnu, norm_zero, zero_pow two_ne_zero]
    · intro hn
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (st a), hread a⟩) hn
  let rawEmb : α ↪ β := ⟨raw, hraw_inj⟩
  have hout_zero {r : β} (hnot : r ∉ Finset.univ.map rawEmb) : measureOut ψ hψ read r = 0 := by
    rw [measureOut_eq_ofReal_measureProb, ENNReal.ofReal_eq_zero, measureProb]
    have h0 : ∑ u ∈ Finset.univ.filter (fun z => read z = r), ‖ψ.ofLp u‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have hnu : ∀ a, u ≠ st a := fun a heq => by
          have hr : rawEmb a = r := by
            change raw a = r
            rw [← hread a, ← heq, (Finset.mem_filter.mp hu).2]
          exact hnot (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, hr⟩)
        rw [hψ_zero hnu, norm_zero, zero_pow two_ne_zero]
    exact h0.le
  rw [tsum_eq_sum (s := Finset.univ.map rawEmb) fun r hr => by
      rw [hout_zero hr, ENNReal.toReal_zero, zero_mul],
    Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (measureOut ψ hψ read (raw a)).toReal * g (raw a) = _
  rw [hout_raw a]

private theorem sum_prod_by_zero_pattern (K m : ℕ)
    (f : Fin K → (Fin m → Bool) → ℝ) (hf_sum : ∀ b, ∑ v, f b v = 1)
    (g : (Fin K → Bool) → ℝ) :
    (∑ Z : Fin K → Fin m → Bool, (∏ b : Fin K, f b (Z b)) *
      g (fun b => decide (Z b = fun _ => false))) =
    ∑ p : Fin K → Bool,
      (∏ b : Fin K, if p b then f b (fun _ => false) else 1 - f b (fun _ => false)) * g p := by
  classical
  let pat (Z : Fin K → Fin m → Bool) : Fin K → Bool := fun b => decide (Z b = fun _ => false)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := pat)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst :
      (∑ Z ∈ Finset.univ.filter (fun Z => pat Z = p), (∏ b : Fin K, f b (Z b)) * g (pat Z)) =
      (∑ Z ∈ Finset.univ.filter (fun Z => pat Z = p), ∏ b : Fin K, f b (Z b)) * g p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Z hZ => by rw [(Finset.mem_filter.mp hZ).2]
  rw [hconst]
  refine congrArg (· * g p) ?_
  have hfilt_eq :
      (∑ Z : Fin K → Fin m → Bool,
        ∏ b : Fin K, if decide (Z b = fun _ => false) = p b then f b (Z b) else 0) =
      ∏ b : Fin K, ∑ v : Fin m → Bool,
        if decide (v = fun _ => false) = p b then f b v else 0 :=
    (Fintype.prod_sum
      (fun b v => if decide (v = fun _ => false) = p b then f b v else 0)).symm
  have hsum_eq :
      (∑ Z ∈ Finset.univ.filter (fun Z => pat Z = p), ∏ b : Fin K, f b (Z b)) =
      ∑ Z : Fin K → Fin m → Bool,
        ∏ b : Fin K, if decide (Z b = fun _ => false) = p b then f b (Z b) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun Z hZ => Finset.prod_congr rfl fun b _ => by
        have := congrFun (Finset.mem_filter.mp hZ).2 b
        simp [pat] at this; simp [this]
    · intro Z _ hZ
      have hne : pat Z ≠ p := fun h => hZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨b, hb⟩ : ∃ b, pat Z b ≠ p b := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [pat] at hb; simp [hb])
  rw [hsum_eq, hfilt_eq]
  refine Finset.prod_congr rfl fun b _ => ?_
  cases hpb : p b
  · have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Bool))
      (fun v => v = fun _ => false) (fun v => f b v)
    have h0_sum : ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => v = fun _ => false),
        f b v = f b (fun _ => false) := by
      rw [Finset.sum_filter, Finset.sum_ite_eq']
      simp
    have hrest : (∑ v : Fin m → Bool,
        if decide (v = fun _ => false) = false then f b v else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool => ¬ v = fun _ => false), f b v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by by_cases h : v = fun _ => false <;> simp [h]
    rw [hrest]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [hf_sum b]
  · have htrue : (∑ v : Fin m → Bool,
        if decide (v = fun _ => false) = true then f b v else 0) =
        ∑ v : Fin m → Bool, if v = fun _ => false then f b v else 0 :=
      Finset.sum_congr rfl fun v _ => by simp
    rw [htrue, Finset.sum_ite_eq']
    simp

private theorem forr_thresh_ineq_iff (K m c : ℕ) (hm0 : 0 < m) :
    (3 * K ≤ 16 * (16 * m) ^ 4 * c) ↔ (K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤ (c : ℝ) := by
  rw [forrEps_eq_inv]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hden : (0 : ℝ) < 16 * (16 * (m : ℝ)) ^ 4 := by positivity
  have hr : (K : ℝ) * (3 / 16 * (1 / (16 * (m : ℝ))) ^ 4) =
      (3 * (K : ℝ)) / (16 * (16 * (m : ℝ)) ^ 4) := by field_simp [hm_pos.ne']
  rw [hr, div_le_iff₀ hden, mul_comm (c : ℝ)]
  exact_mod_cast Iff.rfl

private theorem forr_zero_block_count_eq (K m : ℕ) (sample : List Bool)
    (Z : Fin K → Fin m → Bool)
    (hslice : ∀ b : Fin K, (sample.drop (b.1 * m)).take m = List.ofFn (Z b)) :
    ((List.range K).filter fun b =>
      ((sample.drop (b * m)).take m).all (fun bit => !bit)).length =
    (Finset.univ.filter fun b : Fin K => decide (Z b = fun _ => false) = true).card := by
  have haux : ∀ r : ℕ, r ≤ K →
      ((List.range r).filter fun b =>
        ((sample.drop (b * m)).take m).all (fun bit => !bit)).length =
      (Finset.univ.filter fun b : Fin K =>
        b.1 < r ∧ decide (Z b = fun _ => false) = true).card := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
        List.filter_cons, List.filter_nil]
      have hsl := hslice ⟨r, hr⟩
      have hall_iff : (List.ofFn (Z ⟨r, hr⟩)).all (fun bit => !bit) =
          decide (Z ⟨r, hr⟩ = fun _ => false) := by
        rw [Bool.eq_iff_iff, List.all_eq_true]
        simp only [decide_eq_true_eq, funext_iff, Bool.not_eq_true']
        exact ⟨fun h i => h (Z ⟨r, hr⟩ i) (List.mem_ofFn.mpr ⟨i, rfl⟩),
          fun h a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i⟩
      rw [hsl, hall_iff]
      have hcard_split :
          (Finset.univ.filter fun b : Fin K =>
            b.1 < r + 1 ∧ decide (Z b = fun _ => false) = true) =
          (Finset.univ.filter fun b : Fin K =>
            b.1 < r ∧ decide (Z b = fun _ => false) = true) ∪
            if decide (Z ⟨r, hr⟩ = fun _ => false) = true then {⟨r, hr⟩} else ∅ := by
        ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hbr : b = ⟨r, hr⟩
        · subst hbr
          cases decide (Z ⟨r, hr⟩ = fun _ => false) <;> simp
        · have hne : b.1 ≠ r := fun h => hbr (Fin.ext h)
          cases decide (Z ⟨r, hr⟩ = fun _ => false) <;> simp [hbr] <;> omega
      rw [hcard_split, Finset.card_union_of_disjoint]
      · cases decide (Z ⟨r, hr⟩ = fun _ => false) <;> simp
      · cases decide (Z ⟨r, hr⟩ = fun _ => false) <;> simp
  simpa using haux K le_rfl

private theorem forrSampleCircuit_readout_valid (n : ℕ) (hn : 15 ≤ n)
    (row : Fin (n ^ 2) → Bool) :
    let w := encPair encBits encBits (List.replicate n false, List.ofFn row)
    let L := n ^ 2
    let L_in := w.length
    let k := forrNumBlocksExp L
    let K := forrNumBlocks L
    let m := forrBlockDim L
    let W := forrSampleCircuit.width L_in
    let frameOff := L_in + 2 + k
    let outOff := frameOff + (2 * L_in + 1)
    let baseX : Fin W → Bool :=
      GateCode.classicalRun (frameCopyCodes 0 frameOff L_in) (inputState W w)
    have hL_ge : forrMinLogN ≤ L := by rw [forrMinLogN_eq]; dsimp only [L]; nlinarith
    have hm0 : 0 < m := by have := (forrBlockDim_ge_42 hL_ge).1; omega
    ∀ Z : Fin K → Fin m → Bool,
      forrSampleCircuit.readout L_in (forrBlkState hm0 outOff baseX K Z) =
        encPair encBits encBits (w, forrSampleOf Z) := by
  intro w L L_in k K m W frameOff outOff baseX hL_ge hm0 Z
  have hL_in_eq : L_in = (n + 1) * (n + 1) := by
    dsimp only [L_in, w]
    rw [length_encPair, encBits_apply, encBits_apply, List.length_replicate, List.length_ofFn]
    ring
  have hsq_n : sqPredRoot L_in = n := by rw [hL_in_eq]; exact sqPredRoot_apply n
  have hact : forrSampleIsAct L_in = true := by
    rw [forrSampleIsAct_eq_decide]
    rw [decide_eq_true_eq, hsq_n]; exact ⟨hn, hL_in_eq.symm⟩
  have hL_eq : sqPredRoot L_in * sqPredRoot L_in = L := by rw [hsq_n]; dsimp only [L]; ring
  have hW_eq : W = outOff + K * m := by
    dsimp only [W, outOff, frameOff, K, m, k]
    rw [forrSampleCircuit_width]
    rw [forrSampleWidth_eq_add, forrSampleOutStart_eq_ite, forrSampleOutLen_eq_ite]
    rw [ite_eq_left hact, ite_eq_left hact, hL_eq]; omega
  have houtStart_eq : forrSampleCircuit.outStart L_in = frameOff := by
    rw [forrSampleCircuit_outStart, forrSampleOutStart_eq_ite]; dsimp only [frameOff, k]
    rw [ite_eq_left hact, hL_eq]
  have houtLen_eq : forrSampleCircuit.outLen L_in = (2 * L_in + 1) + K * m := by
    rw [forrSampleCircuit_outLen, forrSampleOutLen_eq_ite]; dsimp only [K, m]
    rw [ite_eq_left hact, hL_eq]
  have hbase_read (p : ℕ) :
      readBit baseX p =
        if frameOff ≤ p ∧ p < frameOff + 2 * L_in + 1 then (frame w).getD (p - frameOff) false
        else readBit (inputState W w) p := by
    have h1 := readBit_classicalRun_frameCopyCodes (W := W)
      (Or.inl (show 0 + L_in ≤ frameOff by dsimp only [frameOff]; omega))
      (show 0 + L_in ≤ W by dsimp only [W]; have := forrSampleCircuit.le_width L_in; omega)
      (show frameOff + 2 * L_in + 1 ≤ W by rw [hW_eq]; dsimp only [outOff]; omega)
      (inputState W w)
      (fun j _ => readBit_inputState_of_le (show w.length ≤ frameOff + j by
        dsimp only [frameOff, L_in]; omega)) p
    have hmap : ((List.range L_in).map fun i => readBit (inputState W w) (0 + i)) = w := by
      refine List.ext_getElem (by simp [L_in]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, zero_add]
      rw [readBit_inputState
            (show w.length ≤ W by dsimp only [W]; exact forrSampleCircuit.le_width L_in),
        getD_eq_getElem_lt' _ _ _ (by simpa [L_in] using hi)]
    simpa only [baseX, hmap] using h1
  let sampleOf (Z : Fin K → Fin m → Bool) : List Bool := forrSampleOf Z
  have hsample_len (Z : Fin K → Fin m → Bool) : (sampleOf Z).length = K * m := forrSampleOf_len Z
  have hsample_slice (Z : Fin K → Fin m → Bool) (b : Fin K) :
      ((sampleOf Z).drop (b.1 * m)).take m = List.ofFn (Z b) := forrSampleOf_slice Z b
  refine List.ext_getElem (by
    rw [forrSampleCircuit.length_readout, houtLen_eq, encPair_apply, encBits_apply, encBits_apply,
      List.length_append, length_frame, forrSampleOf_len]) fun i hi _ => ?_
  have hi' : i < (2 * L_in + 1) + K * m := by
    rwa [forrSampleCircuit.length_readout, houtLen_eq] at hi
  simp only [UniformDualOracleCircuit.readout_eq_ofFn, List.getElem_ofFn,
    ← readBit_fin (forrBlkState hm0 outOff baseX K Z)]
  have hpos : forrSampleCircuit.outStart L_in + i = frameOff + i := by rw [houtStart_eq]
  rw [hpos, readBit_of_lt _ (by omega)]
  simp only [encPair_apply, encBits_apply]
  by_cases h1 : i < 2 * L_in + 1
  · rw [List.getElem_append_left (by rw [length_frame]; exact h1)]
    dsimp only [forrBlkState]
    rw [dite_eq_right (by dsimp only [outOff]; omega), ← readBit_fin baseX, hbase_read]
    dsimp only []
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left,
      getD_eq_getElem_lt' _ _ _ (by rw [length_frame]; exact h1)]
  · rw [List.getElem_append_right (by rw [length_frame]; omega)]
    let pIdx : Fin W := ⟨frameOff + i, by omega⟩
    have h2 : outOff ≤ pIdx.1 ∧ pIdx.1 < outOff + K * m := by
      dsimp only [pIdx, outOff]; omega
    have hblk_p : forrBlkState hm0 outOff baseX K Z pIdx =
        Z ⟨(pIdx.1 - outOff) / m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          ⟨(pIdx.1 - outOff) % m, Nat.mod_lt _ hm0⟩ :=
      forrBlkState_of_mem hm0 outOff baseX K Z pIdx h2
    let idx := i - (2 * L_in + 1)
    have hidx_eq : pIdx.1 - outOff = idx := by dsimp only [pIdx, outOff, idx]; omega
    have hidx_lt : idx < K * m := by dsimp only [idx]; omega
    have hdiv_lt : idx / m < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
    have hmod_lt : idx % m < m := Nat.mod_lt _ (by omega)
    have hslice := hsample_slice Z ⟨idx / m, hdiv_lt⟩
    have hget_sl := congrArg (fun l => l[idx % m]?) hslice
    rw [List.getElem?_take_of_lt hmod_lt, List.getElem?_drop,
      show idx / m * m + idx % m = idx by rw [mul_comm]; exact Nat.div_add_mod idx m,
      List.getElem?_ofFn, dite_eq_left hmod_lt,
      List.getElem?_eq_getElem (by rw [hsample_len]; exact hidx_lt), Option.some.injEq]
      at hget_sl
    have hZ_eq : Z ⟨(pIdx.1 - outOff) / m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          ⟨(pIdx.1 - outOff) % m, Nat.mod_lt _ hm0⟩ =
        Z ⟨idx / m, hdiv_lt⟩ ⟨idx % m, hmod_lt⟩ :=
      congrArg₂ Z (Fin.ext (by dsimp only; rw [hidx_eq]))
        (Fin.ext (by dsimp only; rw [hidx_eq]))
    have hget_idx : (sampleOf Z)[idx]'(by rw [hsample_len]; exact hidx_lt) =
        (sampleOf Z)[i - (frame w).length]'(by
          have := hsample_len Z; rw [length_frame]; omega) :=
      list_getElem_eq_of_eq (sampleOf Z) _ _ (by rw [length_frame])
    exact (hblk_p.trans (hZ_eq.trans hget_sl.symm)).trans hget_idx

private theorem forrThreshBool_forrSampleOf (n : ℕ) (hn : 15 ≤ n) (row : Fin (n ^ 2) → Bool)
    (Z : Fin (forrNumBlocks (n ^ 2)) → Fin (forrBlockDim (n ^ 2)) → Bool) :
    forrThreshBool (encPair encBits encBits
        (encPair encBits encBits (List.replicate n false, List.ofFn row), forrSampleOf Z)) =
      decide ((forrNumBlocks (n ^ 2) : ℝ) * (3 / 16 * forrEps (forrBlockDim (n ^ 2)) ^ 4) ≤
        ∑ b : Fin (forrNumBlocks (n ^ 2)),
          if decide (Z b = fun _ => false) then (1 : ℝ) else 0) := by
  let K := forrNumBlocks (n ^ 2)
  let m := forrBlockDim (n ^ 2)
  have hL_ge : forrMinLogN ≤ n ^ 2 := by rw [forrMinLogN_eq]; nlinarith
  have hm0 : 0 < m := by have := (forrBlockDim_ge_42 hL_ge).1; omega
  let pat : Fin K → Bool := fun b => decide (Z b = fun _ => false)
  have hcnt_eq :
      ((List.range K).filter fun b =>
        (((forrSampleOf Z).drop (b * m)).take m).all (fun bit => !bit)).length =
      (Finset.univ.filter fun b : Fin K => pat b = true).card :=
    forr_zero_block_count_eq K m (forrSampleOf Z) Z (forrSampleOf_slice Z)
  have hsum_cast : (∑ b : Fin K, if pat b then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun b : Fin K => pat b = true).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => by cases pat b <;> simp
  have hineq_iff : (3 * K ≤ 16 * (16 * m) ^ 4 *
        (Finset.univ.filter fun b : Fin K => pat b = true).card) ↔
      ((K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤
        ∑ b : Fin K, if pat b then (1 : ℝ) else 0) := by
    rw [hsum_cast]
    exact forr_thresh_ineq_iff K m _ hm0
  rw [forrThreshBool_eq_and]
  simp only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc, List.length_replicate,
    List.length_ofFn, List.all_replicate, Bool.not_false]
  have hn_sq : n * n = n ^ 2 := by ring
  have hL_eq' : decide (n ^ 2 = n * n) = true := decide_eq_true (by ring)
  rw [ite_self, hL_eq', decide_eq_true hn, Bool.true_and, Bool.true_and, Bool.true_and, hn_sq]
  change decide (3 * K ≤ 16 * (16 * m) ^ 4 *
    ((List.range K).filter fun b =>
      (((forrSampleOf Z).drop (b * m)).take m).all (fun bit => !bit)).length) = _
  rw [hcnt_eq]
  exact decide_eq_decide.mpr hineq_iff

private theorem forrSampleOf_encPair_injective (w : List Bool) (K m : ℕ) :
    Function.Injective (fun Z : Fin K → Fin m → Bool =>
      encPair encBits encBits (w, forrSampleOf Z)) := fun Z₁ Z₂ heq => by
  have hs : forrSampleOf Z₁ = forrSampleOf Z₂ := by
    have := congrArg (fun s => ((Decoder.pair Decoder.bits Decoder.bits).decode s).2) heq
    simpa only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc] using this
  funext b j
  have := congrArg (fun s => (s.drop (b.1 * m)).take m) hs
  rw [forrSampleOf_slice Z₁ b, forrSampleOf_slice Z₂ b] at this
  exact congrFun (List.ofFn_injective this) j

private theorem forr_sum_congr_blocks {K₁ K₂ : ℕ} (hK : K₁ = K₂)
    (a₁ a₂ : ℝ) (ha : a₁ = a₂)
    (p₁ : Fin K₁ → ℝ) (p₂ : Fin K₂ → ℝ)
    (hp : ∀ (b : Fin K₂), p₁ (Fin.cast hK.symm b) = p₂ b) :
    (∑ z : Fin K₁ → Bool,
      (∏ b : Fin K₁, if z b then p₁ b else 1 - p₁ b) *
        if decide (a₁ ≤ ∑ b : Fin K₁, if z b then (1 : ℝ) else 0) then 1 else 0) =
    ∑ z : Fin K₂ → Bool,
      (∏ b : Fin K₂, if z b then p₂ b else 1 - p₂ b) *
        if decide (a₂ ≤ ∑ b : Fin K₂, if z b then (1 : ℝ) else 0) then 1 else 0 := by
  subst hK; subst ha
  refine Finset.sum_congr rfl fun z _ => ?_
  refine congrArg (· * _) (Finset.prod_congr rfl fun b _ => ?_)
  have hb := hp b
  rw [Fin.cast_eq_self] at hb
  rw [hb]

private noncomputable def forrSampleBaseX (w : List Bool) (k : ℕ) :
    Fin (forrSampleCircuit.width w.length) → Bool :=
  GateCode.classicalRun (frameCopyCodes 0 (w.length + 2 + k) w.length)
    (inputState (forrSampleCircuit.width w.length) w)

private theorem qcmaForrVerifier_acceptProb_step1 (O : Set (List Bool)) [DecidablePred (· ∈ O)]
    (n : ℕ) (hn : 15 ≤ n) (row : Fin (n ^ 2) → Bool) :
    let w := encPair encBits encBits (List.replicate n false, List.ofFn row)
    let L := n ^ 2
    let k := forrNumBlocksExp L
    let K := forrNumBlocks L
    let m := forrBlockDim L
    let wBlk (b : Fin K) : ForrCoord m → Bool :=
      fun p => decide (List.ofFn row ++ binaryWord k b.1 ++ [p.1] ++ List.ofFn p.2 ∈ O)
    qcmaForrVerifier.acceptProb O [] w =
      ∑ Z : Fin K → Fin m → Bool,
        (∏ b : Fin K, forrBlockAmp m (wBlk b) (Z b)) ^ 2 *
          if forrThreshBool (encPair encBits encBits (w, forrSampleOf Z)) = true
          then (1 : ℝ) else 0 := by
  intro w L k K m wBlk
  let L_in := w.length
  have hL_ge : forrMinLogN ≤ L := by rw [forrMinLogN_eq]; dsimp only [L]; nlinarith
  have hm0 : 0 < m := by have := (forrBlockDim_ge_42 hL_ge).1; omega
  let blkState (Z : Fin K → Fin m → Bool) : Fin (forrSampleCircuit.width L_in) → Bool :=
    forrBlkState hm0 (L_in + 2 + k + (2 * L_in + 1)) (forrSampleBaseX w k) K Z
  let rawOf (Z : Fin K → Fin m → Bool) : List Bool := encPair encBits encBits (w, forrSampleOf Z)
  have hrun_eq : forrSampleCircuit.runState O [] w =
      ∑ Z : Fin K → Fin m → Bool,
        (∏ b : Fin K, ((forrBlockAmp m (wBlk b) (Z b) : ℝ) : ℂ)) • ket (blkState Z) :=
    forrSampleCircuit_runState_valid O n hn row
  have hread_blk (Z : Fin K → Fin m → Bool) :
      forrSampleCircuit.readout L_in (blkState Z) = rawOf Z :=
    forrSampleCircuit_readout_valid n hn row Z
  have hraw_inj : Function.Injective rawOf := forrSampleOf_encPair_injective w K m
  rw [qcmaForrVerifier_acceptProb_eq_tsum O w, UniformDualOracleCircuit.outputDist_eq_measureOut,
    tsum_measureOut_linear_comb _ _ _
      (fun Z => ∏ b : Fin K, forrBlockAmp m (wBlk b) (Z b)) blkState rawOf
      (by
        rw [hrun_eq]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [Complex.ofReal_prod])
      hread_blk hraw_inj (fun raw => if forrThreshBool raw then 1 else 0)]

private theorem qcmaForrVerifier_acceptProb_step2 (O : Set (List Bool)) [DecidablePred (· ∈ O)]
    (n : ℕ) (hn : 15 ≤ n) (row : Fin (n ^ 2) → Bool) :
    let w := encPair encBits encBits (List.replicate n false, List.ofFn row)
    let L := n ^ 2
    let k := forrNumBlocksExp L
    let K := forrNumBlocks L
    let m := forrBlockDim L
    let wBlk (b : Fin K) : ForrCoord m → Bool :=
      fun p => decide (List.ofFn row ++ binaryWord k b.1 ++ [p.1] ++ List.ofFn p.2 ∈ O)
    (∑ Z : Fin K → Fin m → Bool,
      (∏ b : Fin K, forrBlockAmp m (wBlk b) (Z b)) ^ 2 *
        if forrThreshBool (encPair encBits encBits (w, forrSampleOf Z)) = true
        then (1 : ℝ) else 0) =
      ∑ p : Fin K → Bool,
        (∏ b : Fin K,
          if p b then forrBlockAmp m (wBlk b) (fun _ => false) ^ 2
          else 1 - forrBlockAmp m (wBlk b) (fun _ => false) ^ 2) *
        if decide ((K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤
          ∑ b : Fin K, if p b then (1 : ℝ) else 0) then 1 else 0 := by
  intro w L k K m wBlk
  have hblk_sum_one (b : Fin K) : ∑ v : Fin m → Bool, forrBlockAmp m (wBlk b) v ^ 2 = 1 :=
    forrBlockAmp_sq_sum_one m (wBlk b)
  have hsum_rew :
      (∑ Z : Fin K → Fin m → Bool,
        (∏ b : Fin K, forrBlockAmp m (wBlk b) (Z b)) ^ 2 *
          if forrThreshBool (encPair encBits encBits (w, forrSampleOf Z)) = true
          then (1 : ℝ) else 0) =
      ∑ Z : Fin K → Fin m → Bool,
        (∏ b : Fin K, forrBlockAmp m (wBlk b) (Z b) ^ 2) *
          if decide ((K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤
            ∑ b : Fin K, if decide (Z b = fun _ => false) then (1 : ℝ) else 0) = true
          then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun Z _ => by
      rw [← Finset.prod_pow]
      refine congrArg (_ * ·) ?_
      dsimp only [w]
      rw [forrThreshBool_forrSampleOf n hn row Z]
  rw [hsum_rew]
  exact sum_prod_by_zero_pattern K m (fun b v => forrBlockAmp m (wBlk b) v ^ 2) hblk_sum_one
    (fun p => if decide ((K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤
      ∑ b : Fin K, if p b then (1 : ℝ) else 0) then 1 else 0)

private theorem qcmaForrVerifier_acceptProb_valid (O : Set (List Bool))
    (n : ℕ) (hn : 15 ≤ n) (row : Fin (n ^ 2) → Bool) :
    qcmaForrVerifier.acceptProb O []
        (encPair encBits encBits (List.replicate n false, List.ofFn row)) =
      forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O n row) := by
  let _ : DecidablePred (· ∈ O) := Classical.decPred _
  have hN : 2 ^ forrMinLogN ≤ 2 ^ n ^ 2 := orForr_hN hn
  have hlogN : Nat.log 2 (2 ^ n ^ 2) = n ^ 2 := Nat.log_pow (by omega) (n ^ 2)
  have h1 := qcmaForrVerifier_acceptProb_step1 O n hn row
  have h2 := qcmaForrVerifier_acceptProb_step2 O n hn row
  have h4 := forrMultiBlockAcceptProb_eq hN (oracleForrRow O n row)
  have h3 := forr_sum_congr_blocks (congrArg forrNumBlocks hlogN.symm)
    ((forrNumBlocks (n ^ 2) : ℝ) * (3 / 16 * forrEps (forrBlockDim (n ^ 2)) ^ 4))
    ((forrNumBlocks (Nat.log 2 (2 ^ n ^ 2)) : ℝ) *
      (3 / 16 * forrEps (forrBlockDim (Nat.log 2 (2 ^ n ^ 2))) ^ 4))
    (by
      have hK_cast :
          (forrNumBlocks (n ^ 2) : ℝ) = (forrNumBlocks (Nat.log 2 (2 ^ n ^ 2)) : ℝ) := by
        rw [hlogN]
      have hm_cast : forrBlockDim (n ^ 2) = forrBlockDim (Nat.log 2 (2 ^ n ^ 2)) := by
        rw [hlogN]
      rw [hK_cast, hm_cast])
    (fun b : Fin (forrNumBlocks (n ^ 2)) =>
      forrBlockAmp (forrBlockDim (n ^ 2))
        (fun p : ForrCoord (forrBlockDim (n ^ 2)) =>
          decide (List.ofFn row ++ binaryWord (forrNumBlocksExp (n ^ 2)) b.1 ++
            [p.1] ++ List.ofFn p.2 ∈ O))
        (fun _ => false) ^ 2)
    (fun b : Fin (forrNumBlocks (Nat.log 2 (2 ^ n ^ 2))) =>
      forrPhi (forrBlockDim (Nat.log 2 (2 ^ n ^ 2)))
        (extractForrBlock hN (oracleForrRow O n row) b) ^ 2)
    (fun b => by
      rw [forrBlockAmp_zero, forrPhi_extractForrBlock_oracleForrRow O hn row b]
      have hval : (Fin.cast (congrArg forrNumBlocks hlogN.symm).symm b).1 = b.1 :=
        Fin.val_cast _ b
      exact congrArg (fun idx => forrPhi (forrBlockDim (n ^ 2))
        (fun p : ForrCoord (forrBlockDim (n ^ 2)) =>
          decide (List.ofFn row ++ binaryWord (forrNumBlocksExp (n ^ 2)) idx ++
            [p.1] ++ List.ofFn p.2 ∈ O)) ^ 2) hval)
  exact (h1.trans h2).trans (h3.trans h4.symm)

private theorem qcmaForrVerifier_acceptProb_invalid (O : Set (List Bool)) (x y : List Bool)
    (hbad : ¬ (∀ b ∈ x, b = false) ∨ x.length < 15 ∨ y.length ≠ x.length ^ 2) :
    qcmaForrVerifier.acceptProb O [] (encPair encBits encBits (x, y)) = 0 := by
  rw [qcmaForrVerifier_acceptProb_eq_tsum O (encPair encBits encBits (x, y))]
  have hzero : ∀ raw : List Bool,
      ((forrSampleCircuit.outputDist O [] (encPair encBits encBits (x, y)) raw).toReal *
        if forrThreshBool raw then 1 else 0) = 0 := fun raw => by
    by_cases hsupp :
        raw ∈ (forrSampleCircuit.outputDist O [] (encPair encBits encBits (x, y))).support
    · obtain ⟨sample, rfl⟩ := forrSampleCircuit_supp_prefix O _ raw hsupp
      have hfalse : forrThreshBool (encPair encBits encBits
          (encPair encBits encBits (x, y), sample)) = false := by
        rw [forrThreshBool_eq_and]
        simp only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        rcases hbad with hnx0 | hlt15 | hylen
        · have hxall : (x.all fun bit => !bit) = false := by
            rw [Bool.eq_false_iff]; intro hall
            apply hnx0; intro b hb
            have := List.all_eq_true.mp hall b hb
            simpa using this
          simp [hxall]
        · have : decide (15 ≤ x.length) = false := decide_eq_false (by omega)
          simp [this]
        · have : decide (y.length = x.length * x.length) = false :=
            decide_eq_false (by rw [← sq]; exact hylen)
          simp [this]
      rw [hfalse]; simp
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, ENNReal.toReal_zero, zero_mul]
  simp_rw [hzero]
  exact tsum_zero

/-- **Exact acceptance probability of `qcmaForrVerifier`**:
1. On `encPair (0^n, List.ofFn row)` with `n ≥ 15`, `qcmaForrVerifier` accepts with probability
   EXACTLY `forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O n row)`.
2. On any `encPair (x, y)` where `x ≠ 0^n`, `|x| < 15`, or `|y| ≠ |x|^2`, `qcmaForrVerifier`
   accepts with probability `0`. -/
theorem qcmaForrVerifier_acceptProb_eq (O : Set (List Bool)) :
    (∀ (n : ℕ) (hn : 15 ≤ n) (row : Fin (n ^ 2) → Bool),
      qcmaForrVerifier.acceptProb O []
          (encPair encBits encBits (List.replicate n false, List.ofFn row)) =
        forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O n row)) ∧
    (∀ (x y : List Bool),
      (¬ (∀ b ∈ x, b = false) ∨ x.length < 15 ∨ y.length ≠ x.length ^ 2) →
      qcmaForrVerifier.acceptProb O [] (encPair encBits encBits (x, y)) = 0) :=
  ⟨qcmaForrVerifier_acceptProb_valid O, qcmaForrVerifier_acceptProb_invalid O⟩

/-- Whenever an oracle `O` satisfies the OR ∘ Forrelation promise gap at every length `n ≥ 15`,
`orForrProblem O ∈ QCMA_O O`. -/
theorem orForrProblem_mem_QCMA_O {O : Set (List Bool)}
    (hgap : ∀ (n : ℕ) (hn : 15 ≤ n),
      (∃ row : Fin (n ^ 2) → Bool,
        2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O n row)) ∨
      (∀ row : Fin (n ^ 2) → Bool,
        forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O n row) ≤ 1 / 3)) :
    orForrProblem O ∈ QCMA_O O := by
  refine ⟨Polynomial.X ^ 2, qcmaForrVerifier, isProofFree_qcmaForrVerifier,
    outLen_pos_qcmaForrVerifier, ?_, ?_⟩
  · intro x ⟨hx0, hn, row, hrow⟩
    have hx_eq : x = List.replicate x.length false :=
      List.ext_getElem (by simp) fun i hi _ => by
        simp [hx0 x[i] (List.getElem_mem hi)]
    refine ⟨List.ofFn row, by simp, ?_⟩
    have h1 := (qcmaForrVerifier_acceptProb_eq O).1 x.length hn row
    rw [← hx_eq] at h1
    rw [h1]
    exact hrow
  · intro x hx y hylen
    have hylen' : y.length = x.length ^ 2 := by simpa using hylen
    by_cases hx0 : ∀ b ∈ x, b = false
    · by_cases hn : 15 ≤ x.length
      · have hno_yes : ¬ ∃ row : Fin (x.length ^ 2) → Bool,
            2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O x.length row) :=
          fun h => hx ⟨hx0, hn, h⟩
        have hall_le := (hgap x.length hn).resolve_left hno_yes
        have hx_eq : x = List.replicate x.length false :=
          List.ext_getElem (by simp) fun i hi _ => by simp [hx0 x[i] (List.getElem_mem hi)]
        let row : Fin (x.length ^ 2) → Bool := fun i => y[i.1]'(by omega)
        have hy_eq : y = List.ofFn row :=
          List.ext_getElem (by simp [hylen']) fun i hi _ => by simp [row]
        have h1 := (qcmaForrVerifier_acceptProb_eq O).1 x.length hn row
        rw [← hx_eq, ← hy_eq] at h1
        rw [h1]
        exact hall_le row
      · rw [(qcmaForrVerifier_acceptProb_eq O).2 x y (Or.inr (Or.inl (by omega)))]
        norm_num
    · rw [(qcmaForrVerifier_acceptProb_eq O).2 x y (Or.inl hx0)]
      norm_num

end Papers.arxiv_2411_00946
