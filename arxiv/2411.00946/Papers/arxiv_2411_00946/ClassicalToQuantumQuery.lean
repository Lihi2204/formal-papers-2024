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

public import Papers.arxiv_2411_00946.QCPCPMux

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Classical-to-Quantum Query Inclusion for `QCPCP`

Exact simulation of every non-adaptive classical-query `QCPCP` verifier (`NonAdaptiveQCPCPVerifier`)
making at most `q |x|` proof queries (for unary polynomial-time `q`) by a coherent quantum-query
`QCPCP_Q` verifier (`UniformDualOracleCircuit`) making at most `q |x|` `.proofQuery` calls,
preserving oracle-freeness and exact acceptance probability across every external oracle `O` and
proof string `y`.

## Main results

* `Papers.arxiv_2411_00946.exists_uniformDualOracleCircuit_of_nonAdaptive`: exact 5-stage
  compilation `W_pair ↦ W_idx ↦ W_query ↦ W_pack ↦ muxVerifier`.
* `Papers.arxiv_2411_00946.QCPCPWithOracle_subset_QCPCPQWithOracle`:
  `QCPCP_{c, s}[p, q]^O ⊆ QCPCP_{Q, c, s}[p, q]^O`.
* `Papers.arxiv_2411_00946.QCPCP_O_subset_QCPCP_Q_O`, `.QCPCP_subset_QCPCP_Q`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-- Every element's encoding length is at most the list encoding length. -/
private theorem length_le_encList_of_mem {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Every natural number `a` satisfies `a < 2 ^ (encNat a).length`. -/
private theorem lt_two_pow_length_encNat (a : ℕ) : a < 2 ^ (encNat a).length := by
  have h1 := binaryValue_lt_two_pow a.bits.reverse
  rw [binaryValue_reverse_bits, List.length_reverse] at h1
  simpa [encNat_apply] using h1

/-- Stage 1 circuit: runs a proof-free sampler `S` and outputs `encPair (x, r)` padded with zeros
to `L₁ |x| = monoEnvelope (fun n => 2 * n + 1 + S.outLen n) |x|`. -/
private def pairPadSampler (S : UniformDualOracleCircuit) : UniformDualOracleCircuit where
  width n := S.width n + monoEnvelope (fun k => 2 * k + 1 + S.outLen k) n + 1
  outStart n := S.width n
  outLen n := monoEnvelope (fun k => 2 * k + 1 + S.outLen k) n
  gates n :=
    (frameCopyCodes 0 (S.width n) n).map .elem ++
      S.gates n ++
      (copyBlockCodes (S.outStart n) (S.width n + (2 * n + 1)) (S.outLen n)).map .elem
  computableInPolyTime_width := by
    have h1 := S.computableInPolyTime_width
    have h2 := S.computableInPolyTime_outLen
    have h3 : ComputableInPolyTime (fun k => 2 * k + 1 + S.outLen k) encUnary encUnary := by
      fun_prop
    have h4 := computableInPolyTime_monoEnvelope h3
    fun_prop
  computableInPolyTime_outStart := S.computableInPolyTime_width
  computableInPolyTime_outLen := by
    have h2 := S.computableInPolyTime_outLen
    exact computableInPolyTime_monoEnvelope (by fun_prop)
  computableInPolyTime_gates := by
    have := S.computableInPolyTime_width
    have := S.computableInPolyTime_outStart
    have := S.computableInPolyTime_outLen
    have := S.computableInPolyTime_gates
    fun_prop
  le_width n := by have := S.le_width n; omega
  out_le_width n := by omega
  width_pos n := by omega
  wellFormed n c hc := by
    have hnw := S.le_width n
    have how := S.out_le_width n
    have hL := le_monoEnvelope (fun k => 2 * k + 1 + S.outLen k) n
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact (isClassical_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
      · have hsh := (S.wellFormed n c hc).shift (o := 0)
          (N := S.width n + monoEnvelope (fun k => 2 * k + 1 + S.outLen k) n + 1) (by omega)
        simpa using hsh
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2

private theorem isProofFree_pairPadSampler {S : UniformDualOracleCircuit} (hSp : S.IsProofFree) :
    (pairPadSampler S).IsProofFree := fun n => by
  simp only [pairPadSampler, DualOracleGateCode.proofQueryCount_append,
    DualOracleGateCode.proofQueryCount_map_elem, hSp n, add_zero]

private theorem isOracleFree_pairPadSampler {S : UniformDualOracleCircuit} (hSo : S.IsOracleFree) :
    (pairPadSampler S).IsOracleFree := fun n => by
  simp only [pairPadSampler, DualOracleGateCode.extQueryCount_append,
    DualOracleGateCode.extQueryCount_map_elem, hSo n, add_zero]

private theorem outputDist_pairPadSampler {S : UniformDualOracleCircuit} (hSp : S.IsProofFree)
    (O : Set (List Bool)) (y x : List Bool) :
    (pairPadSampler S).outputDist O y x =
      (S.outputDist O [] x).map fun r =>
        encPair encBits encBits (x, r) ++
          List.replicate (monoEnvelope (fun k => 2 * k + 1 + S.outLen k) x.length -
            (2 * x.length + 1 + S.outLen x.length)) false := by
  classical
  let n := x.length
  let pairLen (k : ℕ) : ℕ := 2 * k + 1 + S.outLen k
  let L₁ (k : ℕ) : ℕ := monoEnvelope (fun j => 2 * j + 1 + S.outLen j) k
  let wS := S.width n
  let W := (pairPadSampler S).width n
  have hW_eq : W = wS + L₁ n + 1 := rfl
  have hL : 2 * n + 1 + S.outLen n ≤ L₁ n :=
    le_monoEnvelope (fun j => 2 * j + 1 + S.outLen j) n
  have hnw : n ≤ wS := S.le_width n
  have how : S.outStart n + S.outLen n ≤ wS := S.out_le_width n
  let emb : Fin wS ↪ Fin W := blockEmb 0 (by omega)
  let frGs := frameCopyCodes 0 wS n
  have hfr_cl : GateCode.IsClassical W frGs :=
    isClassical_frameCopyCodes (Or.inl (by omega)) (by omega) (by omega)
  let frameZ : Fin W → Bool := GateCode.classicalRun frGs (inputState W x)
  have hfr_read (k : ℕ) :
      readBit frameZ k = if wS ≤ k ∧ k < wS + 2 * n + 1 then (frame x).getD (k - wS) false
        else readBit (inputState W x) k := by
    have hxW : x.length ≤ W := by dsimp only [n] at *; omega
    have hx_list : (List.range n).map (fun i => readBit (inputState W x) i) = x := by
      apply List.ext_getElem (by simp [n])
      intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range, readBit_inputState hxW,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
    have h0 : ∀ j < 2 * n + 1, readBit (inputState W x) (wS + j) = false := fun j _ =>
      readBit_inputState_of_le (by omega)
    simpa only [frameZ, frGs, Nat.zero_add, hx_list] using
      readBit_classicalRun_frameCopyCodes (W := W) (src := 0) (dst := wS) (len := n)
        (Or.inl (by omega)) (by omega) (by omega) (inputState W x) h0 k
  let cbGs := copyBlockCodes (S.outStart n) (wS + (2 * n + 1)) (S.outLen n)
  have hcb_cl : GateCode.IsClassical W cbGs :=
    isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega)
  have hinit_embed : ket frameZ = embedState emb frameZ (ket (inputState wS x)) := by
    rw [embedState_ket]; congr 1
    apply funext_readBit; intro k
    by_cases hk : k < wS
    · have hpos : k = ((emb ⟨k, hk⟩ : Fin W) : ℕ) := by simp [emb, blockEmb_apply_val]
      rw [hpos, readBit_fin, readBit_fin, glue_apply_emb, ← readBit_fin frameZ,
        ← readBit_fin (inputState wS x), readBit_inputState hnw, ← hpos, hfr_read k,
        ite_eq_right (by omega), readBit_inputState (by omega)]
    · rw [GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
        simp only [emb, blockEmb_apply_val]; omega]
  set ψ := S.runState O [] x
  let fZ (z : Fin wS → Bool) : Fin W → Bool := GateCode.classicalRun cbGs (glue emb z frameZ)
  have hrun_full : (pairPadSampler S).runState O y x =
      ∑ z : Fin wS → Bool, ψ.ofLp z • ket (fZ z) := by
    rw [UniformDualOracleCircuit.runState_eq_run]
    rw [show (pairPadSampler S).gates x.length = frGs.map .elem ++ S.gates n ++ cbGs.map .elem from
        rfl,
      DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append,
      DualOracleGateCode.toCircuit_map_elem, DualOracleGateCode.toCircuit_map_elem,
      Circuit.run, Circuit.eval_append, Circuit.eval_append, Circuit.eval_ofCodes_ket hfr_cl]
    change Circuit.eval (Circuit.ofCodes W cbGs)
      (Circuit.eval (DualOracleGateCode.toCircuit W O y (S.gates n)) (ket frameZ)) = _
    rw [hinit_embed]
    have hshift : (S.gates n).map (DualOracleGateCode.shift 0) = S.gates n := by
      conv_rhs => rw [← List.map_id (S.gates n)]
      exact List.map_congr_left fun c _ => DualOracleGateCode.shift_zero c
    have hpf_eq : DualOracleGateCode.toCircuit wS O y (S.gates n) =
        DualOracleGateCode.toCircuit wS O [] (S.gates n) :=
      DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero _ O y [] (hSp n)
    rw [← hshift, DualOracleGateCode.eval_toCircuit_map_shift (show 0 + wS ≤ W by omega) O y
        (S.wellFormed n),
      Circuit.eval_mapWires_embedState, hpf_eq]
    change Circuit.eval (Circuit.ofCodes W cbGs) (embedState emb frameZ ψ) = _
    rw [embedState_eq_sum, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcb_cl]
  have hfZ_inj : Function.Injective fZ := by
    intro z₁ z₂ heq; funext i
    have h1 := congrFun heq (emb i)
    have hread (z : Fin wS → Bool) : (fZ z) (emb i) = z i := by
      rw [← readBit_fin (fZ z), show ((emb i : Fin W) : ℕ) = i.1 by simp [emb, blockEmb_apply_val]]
      rw [readBit_classicalRun_copyBlockCodes (W := W)
          (src := S.outStart n) (dst := wS + (2 * n + 1)) (len := S.outLen n)
          (Or.inl (by omega)) (by omega) (by omega) (glue emb z frameZ) i.1,
        ite_eq_right (by omega),
        show i.1 = ((emb i : Fin W) : ℕ) by simp [emb, blockEmb_apply_val],
        readBit_fin, glue_apply_emb]
    rwa [hread, hread] at h1
  have hfZ_readout (z : Fin wS → Bool) :
      (pairPadSampler S).readout n (fZ z) =
        encPair encBits encBits (x, S.readout n z) ++ List.replicate (L₁ n - pairLen n) false := by
    have hpair_eq : encPair encBits encBits (x, S.readout n z) = frame x ++ S.readout n z := rfl
    rw [hpair_eq]
    apply List.ext_getElem (by
      rw [UniformDualOracleCircuit.length_readout]
      change L₁ n = (frame x ++ S.readout n z ++ List.replicate (L₁ n - pairLen n) false).length
      simp only [List.length_append, length_frame, List.length_replicate,
        UniformDualOracleCircuit.length_readout]
      change L₁ n = 2 * n + 1 + S.outLen n + (L₁ n - (2 * n + 1 + S.outLen n))
      omega)
    intro i hi₁ hi₂
    have hi : i < L₁ n := by rwa [UniformDualOracleCircuit.length_readout] at hi₁
    change (List.ofFn fun k : Fin (L₁ n) => (fZ z) ⟨wS + k.1, by omega⟩)[i]'(by simp [hi]) = _
    rw [List.getElem_ofFn, ← readBit_fin (fZ z)]
    change readBit (fZ z) (wS + i) = _
    rw [readBit_classicalRun_copyBlockCodes (W := W)
        (src := S.outStart n) (dst := wS + (2 * n + 1)) (len := S.outLen n)
        (Or.inl (by omega)) (by omega) (by omega) (glue emb z frameZ) (wS + i)]
    by_cases h1 : i < 2 * n + 1
    · rw [ite_eq_right (by omega),
        GateCode.readBit_glue_of_forall_ne emb _ _ fun j => by
          simp only [emb, blockEmb_apply_val]; omega,
        hfr_read (wS + i), ite_eq_left (by omega), Nat.add_sub_cancel_left,
        List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some]
    · by_cases h2 : i < pairLen n
      · have h2' : i < 2 * n + 1 + S.outLen n := h2
        rw [ite_eq_left (by omega),
          GateCode.readBit_glue_of_forall_ne emb _ _ fun j => by
            simp only [emb, blockEmb_apply_val]; omega,
          hfr_read (wS + i), ite_eq_right (by omega),
          readBit_inputState_of_le (by omega), Bool.false_xor]
        have hidx : S.outStart n + (wS + i - (wS + (2 * n + 1))) < wS := by omega
        have hpos : S.outStart n + (wS + i - (wS + (2 * n + 1))) =
            ((emb ⟨S.outStart n + (wS + i - (wS + (2 * n + 1))), hidx⟩ : Fin W) : ℕ) := by
          simp [emb, blockEmb_apply_val]
        rw [hpos, readBit_fin, glue_apply_emb,
          List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [UniformDualOracleCircuit.readout_eq_ofFn, List.getElem_ofFn, length_frame, n]
        congr 1; ext; dsimp only [wS, n]; omega
      · rw [ite_eq_right (by dsimp only [pairLen] at h2; omega),
          GateCode.readBit_glue_of_forall_ne emb _ _ fun j => by
            simp only [emb, blockEmb_apply_val]; omega,
          hfr_read (wS + i), ite_eq_right (by omega),
          readBit_inputState_of_le (by omega),
          List.getElem_append_right (by simp; dsimp only [pairLen] at h2; omega),
          List.getElem_replicate]
  refine PMF.ext fun s => ?_
  rw [UniformDualOracleCircuit.outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb,
    PMF.map_apply]
  have hmp : measureProb ((pairPadSampler S).runState O y x)
      (Finset.univ.filter fun Z : Fin W → Bool => (pairPadSampler S).readout n Z = s) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin wS → Bool =>
          encPair encBits encBits (x, S.readout n z) ++
            List.replicate (L₁ n - pairLen n) false = s),
        ‖ψ.ofLp z‖ ^ 2 := by
    rw [hrun_full]
    unfold measureProb
    have hterm (Z : Fin W → Bool) :
        ‖(∑ z : Fin wS → Bool, ψ.ofLp z • ket (fZ z)).ofLp Z‖ ^ 2 =
          ∑ z : Fin wS → Bool, if fZ z = Z then ‖ψ.ofLp z‖ ^ 2 else 0 := by
      have hamp : (∑ z : Fin wS → Bool, ψ.ofLp z • ket (fZ z)).ofLp Z =
          ∑ z : Fin wS → Bool, if fZ z = Z then ψ.ofLp z else 0 := by
        simp [ket_apply, eq_comm]
      rw [hamp]
      by_cases hex : ∃ z₀, fZ z₀ = Z
      · obtain ⟨z₀, rfl⟩ := hex
        rw [sum_eq_single z₀ (fun z _ h => ite_eq_right fun he => h (hfZ_inj he))
            (fun h => absurd (mem_univ _) h),
          sum_eq_single z₀ (fun z _ h => ite_eq_right fun he => h (hfZ_inj he))
            (fun h => absurd (mem_univ _) h),
          ite_eq_left rfl, ite_eq_left rfl]
      · push Not at hex; simp [hex]
    simp_rw [hterm]
    rw [sum_filter]
    have hswap : (∑ Z : Fin W → Bool, if (pairPadSampler S).readout n Z = s then
          ∑ z : Fin wS → Bool, if fZ z = Z then ‖ψ.ofLp z‖ ^ 2 else 0 else 0) =
        ∑ z : Fin wS → Bool, ∑ Z : Fin W → Bool, if (pairPadSampler S).readout n Z = s then
          (if fZ z = Z then ‖ψ.ofLp z‖ ^ 2 else 0) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hswap]
    have hpush (z : Fin wS → Bool) :
        (∑ Z : Fin W → Bool, if (pairPadSampler S).readout n Z = s then
          (if fZ z = Z then ‖ψ.ofLp z‖ ^ 2 else 0) else 0) =
        if encPair encBits encBits (x, S.readout n z) ++
            List.replicate (L₁ n - pairLen n) false = s then ‖ψ.ofLp z‖ ^ 2 else 0 := by
      rw [sum_eq_single (fZ z)
          (fun Z _ h => by
            split_ifs with h1 h2
            · exact absurd h2.symm h
            · rfl
            · rfl)
        (fun h => absurd (mem_univ _) h), ite_eq_left rfl, hfZ_readout z]
    simp_rw [hpush, ← sum_filter]
  let S_img : Finset (List Bool) := (Finset.univ : Finset (Fin wS → Bool)).image (S.readout n)
  rw [tsum_eq_sum (s := S_img) fun r hr => by
    have hemp : (Finset.univ.filter fun z : Fin wS → Bool => S.readout n z = r) = ∅ := by
      ext z; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h; exact hr (mem_image.mpr ⟨z, mem_univ z, h⟩)
    have h0 : S.outputDist O [] x r = 0 := by
      rw [UniformDualOracleCircuit.outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb,
        measureProb,
        hemp, sum_empty, ENNReal.ofReal_zero]
    simp [h0]]
  have hdist_r (r : List Bool) :
      S.outputDist O [] x r =
        ENNReal.ofReal (∑ z ∈ Finset.univ.filter (fun z : Fin wS → Bool => S.readout n z = r),
          ‖ψ.ofLp z‖ ^ 2) := by
    rw [UniformDualOracleCircuit.outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb]; rfl
  simp_rw [hdist_r]
  have hpad_eq : monoEnvelope (fun k => 2 * k + 1 + S.outLen k) x.length -
      (2 * x.length + 1 + S.outLen x.length) = L₁ n - pairLen n := rfl
  simp_rw [hpad_eq]
  have hite_ofReal (r : List Bool) :
      (if s = encPair encBits encBits (x, r) ++ List.replicate (L₁ n - pairLen n) false then
        ENNReal.ofReal (∑ z ∈ Finset.univ.filter (fun z : Fin wS → Bool => S.readout n z = r),
          ‖ψ.ofLp z‖ ^ 2) else 0) =
      ENNReal.ofReal (if s = encPair encBits encBits (x, r) ++
          List.replicate (L₁ n - pairLen n) false then
        ∑ z ∈ Finset.univ.filter (fun z : Fin wS → Bool => S.readout n z = r),
          ‖ψ.ofLp z‖ ^ 2 else 0) := by
    split_ifs <;> simp
  simp_rw [hite_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by
    split_ifs
    · exact sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl]
  change ENNReal.ofReal (measureProb ((pairPadSampler S).runState O y x)
    (Finset.univ.filter fun Z : Fin W → Bool => (pairPadSampler S).readout n Z = s)) = _
  rw [hmp]
  congr 1
  rw [sum_filter, ← sum_fiberwise_of_maps_to (t := S_img) (g := S.readout n)
    (fun z _ => mem_image_of_mem _ (mem_univ z))]
  refine sum_congr rfl fun r _ => ?_
  by_cases hsr : s = encPair encBits encBits (x, r) ++ List.replicate (L₁ n - pairLen n) false
  · rw [ite_eq_left hsr]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.mp hz).2, ite_eq_left hsr.symm]
  · rw [ite_eq_right hsr]
    refine sum_eq_zero fun z hz => ?_
    rw [(mem_filter.mp hz).2, ite_eq_right (Ne.symm hsr)]

/-- Classical-to-quantum simulation of a non-adaptive `QCPCP` verifier: for any unary
polynomial-time query bound `q`, every `NonAdaptiveQCPCPVerifier p q` can be simulated with exact
acceptance probability by a `UniformDualOracleCircuit` making at most `q |x|` proof queries,
preserving oracle-freeness. -/
theorem exists_uniformDualOracleCircuit_of_nonAdaptive {p q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary)
    (V : NonAdaptiveQCPCPVerifier p q) :
    ∃ W : UniformDualOracleCircuit,
      W.ProofQueryBound q ∧
      (∀ n, 0 < W.outLen n) ∧
      (V.sampler.IsOracleFree → V.verifier.IsOracleFree → W.IsOracleFree) ∧
      ∀ O y x, W.acceptProb O y x = V.acceptProb O y x := by
  classical
  -- Step 0: Polynomial upper bound `addrLen n` on binary address bit-widths of `V.decodeIndices`.
  obtain ⟨c_idx, d_idx, hidx_bound⟩ :=
    V.computableInPolyTime_decodeIndices.polyBounded_length.exists_le
  let mS (n : ℕ) : ℕ := V.sampler.outLen n
  let pairLen (n : ℕ) : ℕ := 2 * n + 1 + mS n
  let addrLen (n : ℕ) : ℕ := c_idx * (pairLen n + 1) ^ d_idx + 1
  have hmS_pt : ComputableInPolyTime mS encUnary encUnary := V.sampler.computableInPolyTime_outLen
  have hpairLen_pt : ComputableInPolyTime pairLen encUnary encUnary := by
    dsimp only [pairLen]; fun_prop
  have haddrLen_pt : ComputableInPolyTime addrLen encUnary encUnary := by
    dsimp only [addrLen]
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const c_idx)
        ((ComputableInPolyTime.unary_pow d_idx).comp
          (ComputableInPolyTime.unary_add' hpairLen_pt (.const 1))))
      (.const 1)
  have hidx_lt (x r : List Bool) (hr : r.length = mS x.length) {i : ℕ}
      (hi : i ∈ V.decodeIndices (x, r)) : i < 2 ^ addrLen x.length := by
    have h1 := lt_two_pow_length_encNat i
    have h2 := length_le_encList_of_mem encNat hi
    have h3 := hidx_bound (x, r)
    have hplen : (encPair encBits encBits (x, r)).length = pairLen x.length := by
      simp [pairLen, hr]
    rw [hplen] at h3
    have hle : (encNat i).length ≤ addrLen x.length := by dsimp only [addrLen]; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
  -- Stage 1: `W_pair := pairPadSampler V.sampler`.
  let L₁ : ℕ → ℕ := monoEnvelope pairLen
  have hL₁_pt : ComputableInPolyTime L₁ encUnary encUnary :=
    computableInPolyTime_monoEnvelope hpairLen_pt
  have hL₁_mono : StrictMono L₁ := strictMono_monoEnvelope pairLen
  have hL₁_self (n : ℕ) : n ≤ L₁ n := self_le_monoEnvelope pairLen n
  have hL₁_ge (n : ℕ) : pairLen n ≤ L₁ n := le_monoEnvelope pairLen n
  let inv₁ : ℕ → ℕ := invStrictMono L₁
  have hinv₁_pt : ComputableInPolyTime inv₁ encUnary encUnary :=
    computableInPolyTime_invStrictMono hL₁_pt
  have hinv₁_apply (n : ℕ) : inv₁ (L₁ n) = n := invStrictMono_apply hL₁_mono hL₁_self n
  let W_pair := pairPadSampler V.sampler
  -- Stage 2: `W_idx` computes the `q n` binary address words of length `addrLen n`.
  let L₂ : ℕ → ℕ := monoEnvelope fun L => L + q (inv₁ L) * addrLen (inv₁ L)
  have hL₂_pt : ComputableInPolyTime L₂ encUnary encUnary :=
    computableInPolyTime_monoEnvelope (by
      have hq' := hq.comp hinv₁_pt
      have ha' := haddrLen_pt.comp hinv₁_pt
      fun_prop)
  have hL₂_mono : StrictMono L₂ := strictMono_monoEnvelope _
  have hL₂_self (L : ℕ) : L ≤ L₂ L := self_le_monoEnvelope _ L
  have hL₂_ge (L : ℕ) : L + q (inv₁ L) * addrLen (inv₁ L) ≤ L₂ L :=
    le_monoEnvelope (fun L => L + q (inv₁ L) * addrLen (inv₁ L)) L
  let inv₂ : ℕ → ℕ := invStrictMono L₂
  have hinv₂_pt : ComputableInPolyTime inv₂ encUnary encUnary :=
    computableInPolyTime_invStrictMono hL₂_pt
  have hinv₂_apply (L : ℕ) : inv₂ (L₂ L) = L := invStrictMono_apply hL₂_mono hL₂_self L
  let idxFn (w : List Bool) : List Bool :=
    let L := w.length
    let n := inv₁ L
    let raw := w.take (pairLen n)
    let xr := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    let idxs := V.decodeIndices xr
    let aL := addrLen n
    let addrBits := (List.range (q n)).flatMap fun j =>
      (binaryWord aL (idxs.getD j 0) ++ List.replicate aL false).take aL
    w ++ addrBits ++ List.replicate (L₂ L - (L + q n * aL)) false
  have hidxFn_len (w : List Bool) : (idxFn w).length = L₂ w.length := by
    have hL := hL₂_ge w.length
    have hflat : ((List.range (q (inv₁ w.length))).flatMap fun j =>
        (binaryWord (addrLen (inv₁ w.length))
          ((V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
            (w.take (pairLen (inv₁ w.length))))).getD j 0) ++
          List.replicate (addrLen (inv₁ w.length)) false).take
          (addrLen (inv₁ w.length))).length =
        q (inv₁ w.length) * addrLen (inv₁ w.length) := by
      rw [List.length_flatMap]
      have hmap : ((List.range (q (inv₁ w.length))).map fun j =>
          ((binaryWord (addrLen (inv₁ w.length))
            ((V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
              (w.take (pairLen (inv₁ w.length))))).getD j 0) ++
            List.replicate (addrLen (inv₁ w.length)) false).take
            (addrLen (inv₁ w.length))).length) =
          (List.range (q (inv₁ w.length))).map fun _ => addrLen (inv₁ w.length) := by
        refine List.map_congr_left fun j _ => ?_
        rw [List.length_take, List.length_append, List.length_replicate,
          Nat.min_eq_left (Nat.le_add_left _ _)]
      rw [hmap, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    simp only [idxFn, List.length_append, List.length_replicate, hflat]
    omega
  have hidxFn_pt : ComputableInPolyTime idxFn encBits encBits := by
    have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp ComputableInPolyTime.bitsToList
    have hn : ComputableInPolyTime (fun w : List Bool => inv₁ w.length) encBits encUnary :=
      hinv₁_pt.comp hlen
    have hraw : ComputableInPolyTime (fun w : List Bool => w.take (pairLen (inv₁ w.length)))
        encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput .id' (hpairLen_pt.comp hn)
    have hxr := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hraw
    have hidxs := V.computableInPolyTime_decodeIndices.comp hxr
    have haL := haddrLen_pt.comp hn
    have hqn := hq.comp hn
    have hblock : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          (binaryWord (addrLen (inv₁ p.1.length))
            ((V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
              (p.1.take (pairLen (inv₁ p.1.length))))).getD p.2 0) ++
            List.replicate (addrLen (inv₁ p.1.length)) false).take
            (addrLen (inv₁ p.1.length)))
        (encPair encBits encUnary) encBits := by
      have haL' := haL.comp (ComputableInPolyTime.fst encBits encUnary)
      have hget := ComputableInPolyTime.listGetDWithInput
        (hidxs.comp (ComputableInPolyTime.fst encBits encUnary))
        (ComputableInPolyTime.snd encBits encUnary) 0
      have hbw := binaryWord_polyTime haL' hget
      have hrep := (ComputableInPolyTime.bitsReplicate false).comp haL'
      exact ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend hbw hrep) haL'
    have haddrBits : ComputableInPolyTime
        (fun w : List Bool => (List.range (q (inv₁ w.length))).flatMap fun j =>
          (binaryWord (addrLen (inv₁ w.length))
            ((V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
              (w.take (pairLen (inv₁ w.length))))).getD j 0) ++
            List.replicate (addrLen (inv₁ w.length)) false).take
            (addrLen (inv₁ w.length)))
        encBits encBits :=
      ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hqn) hblock
    have hpad := (ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_sub' (hL₂_pt.comp hlen)
        (ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.unary_mul' hqn haL)))
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend .id' haddrBits) hpad
  obtain ⟨W_idx, hWidx_of, hWidx_pf, hWidx_len, hWidx_dist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hidxFn_pt hL₂_pt hidxFn_len
  -- Stage 3: `W_query` performs `q n` coherent `.proofQuery` gates onto fresh target wires.
  let L₃ : ℕ → ℕ := monoEnvelope fun L => L + q (inv₁ (inv₂ L))
  have hL₃_pt : ComputableInPolyTime L₃ encUnary encUnary :=
    computableInPolyTime_monoEnvelope (by
      have := hq.comp (hinv₁_pt.comp hinv₂_pt); fun_prop)
  have hL₃_mono : StrictMono L₃ := strictMono_monoEnvelope _
  have hL₃_self (L : ℕ) : L ≤ L₃ L := self_le_monoEnvelope _ L
  have hL₃_ge (L : ℕ) : L + q (inv₁ (inv₂ L)) ≤ L₃ L :=
    le_monoEnvelope (fun L => L + q (inv₁ (inv₂ L))) L
  let inv₃ : ℕ → ℕ := invStrictMono L₃
  have hinv₃_pt : ComputableInPolyTime inv₃ encUnary encUnary :=
    computableInPolyTime_invStrictMono hL₃_pt
  have hinv₃_apply (L : ℕ) : inv₃ (L₃ L) = L := invStrictMono_apply hL₃_mono hL₃_self L
  let W_query : UniformDualOracleCircuit := {
    width L := L₃ L + 1
    outStart _ := 0
    outLen L := L₃ L
    gates L :=
      let off := inv₂ L
      let n := inv₁ off
      let qn := q n
      let aL := addrLen n
      if off + qn * aL ≤ L then
        (List.range qn).map fun j =>
          DualOracleGateCode.proofQuery ((List.range aL).map (· + (off + j * aL))) (L + j)
      else []
    computableInPolyTime_width := by fun_prop
    computableInPolyTime_outStart := .const 0
    computableInPolyTime_outLen := hL₃_pt
    computableInPolyTime_gates := by
      have hoff := hinv₂_pt
      have hn := hinv₁_pt.comp hoff
      have hqn := hq.comp hn
      have haL := haddrLen_pt.comp hn
      have hcond : ComputableInPolyTime
          (fun L => decide (inv₂ L + q (inv₁ (inv₂ L)) * addrLen (inv₁ (inv₂ L)) ≤ L))
          encUnary encBool :=
        ComputableInPolyTime.unary_le'
          (ComputableInPolyTime.unary_add' hoff (ComputableInPolyTime.unary_mul' hqn haL)) .id'
      have hbody : ComputableInPolyTime
          (fun L => (List.range (q (inv₁ (inv₂ L)))).map fun j =>
            DualOracleGateCode.proofQuery
              ((List.range (addrLen (inv₁ (inv₂ L)))).map
                (· + (inv₂ L + j * addrLen (inv₁ (inv₂ L))))) (L + j))
          encUnary (encList DualOracleGateCode.enc) := by
        refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hqn) ?_
        have hws : ComputableInPolyTime
            (fun p : ℕ × ℕ => (List.range (addrLen (inv₁ (inv₂ p.1)))).map
              (· + (inv₂ p.1 + p.2 * addrLen (inv₁ (inv₂ p.1)))))
            (encPair encUnary encUnary) (encList encUnary) := by
          refine ComputableInPolyTime.mapWithInput
            (ComputableInPolyTime.range.comp
              (haL.comp (ComputableInPolyTime.fst encUnary encUnary)))
            ?_
          have hf1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
              (encPair (encPair encUnary encUnary) encUnary) encUnary :=
            (ComputableInPolyTime.fst encUnary encUnary).comp
              (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
          have h1 := hoff.comp hf1
          have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
              (encPair (encPair encUnary encUnary) encUnary) encUnary :=
            (ComputableInPolyTime.snd encUnary encUnary).comp
              (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
          have h3 := haL.comp hf1
          have h4 := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
          exact ComputableInPolyTime.unary_add' h4
            (ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.unary_mul' h2 h3))
        have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
            (encPair encUnary encUnary) encUnary :=
          ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.fst encUnary encUnary)
            (ComputableInPolyTime.snd encUnary encUnary)
        exact DualOracleGateCode.computableInPolyTime_proofQuery hws ht
      exact (hcond.ite' hbody (.const [])).of_enc_eq fun L =>
        congrArg (encList DualOracleGateCode.enc) (by simp only [decide_eq_true_eq])
    le_width L := by have := hL₃_self L; omega
    out_le_width L := by omega
    width_pos L := by omega
    wellFormed L c hc := by
      dsimp only at hc
      split_ifs at hc with hle
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        have hj' := List.mem_range.mp hj
        have hL := hL₃_ge L
        have hmul : j * addrLen (inv₁ (inv₂ L)) + addrLen (inv₁ (inv₂ L)) ≤
            q (inv₁ (inv₂ L)) * addrLen (inv₁ (inv₂ L)) := by
          have : (j + 1) * addrLen (inv₁ (inv₂ L)) ≤
              q (inv₁ (inv₂ L)) * addrLen (inv₁ (inv₂ L)) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        refine ⟨List.nodup_cons.mpr ⟨?_, (List.nodup_range).map fun _ _ h => by omega⟩,
          fun a ha => ?_⟩
        · intro hm; obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm; have := List.mem_range.mp ht; omega
        · rcases List.mem_cons.mp ha with rfl | hm
          · omega
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm; have := List.mem_range.mp ht; omega
      · simp at hc
  }
  have hWquery_of : W_query.IsOracleFree := fun L => by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; dsimp only [W_query] at hc
    split_ifs at hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
    · simp at hc
  have hWquery_pq (L : ℕ) :
      DualOracleGateCode.proofQueryCount (W_query.gates L) ≤ q (inv₁ (inv₂ L)) := by
    dsimp only [W_query]
    split_ifs
    · rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_map]
      have hle := List.countP_le_length (l := List.range (q (inv₁ (inv₂ L))))
        (p := DualOracleGateCode.isProofQuery ∘ fun j =>
          DualOracleGateCode.proofQuery
            ((List.range (addrLen (inv₁ (inv₂ L)))).map
              (· + (inv₂ L + j * addrLen (inv₁ (inv₂ L))))) (L + j))
      simpa using hle
    · simp
  have hWquery_dist (O : Set (List Bool)) (y : List Bool) (u : List Bool)
      (hle : inv₂ u.length + q (inv₁ (inv₂ u.length)) * addrLen (inv₁ (inv₂ u.length)) ≤ u.length) :
      let L := u.length
      let off := inv₂ L
      let n := inv₁ off
      let qn := q n
      let aL := addrLen n
      let ans := (List.range qn).map fun j =>
        y.getD (binaryValue ((u.drop (off + j * aL)).take aL)) false
      W_query.outputDist O y u =
        PMF.pure (u ++ ans ++ List.replicate (L₃ L - (L + qn)) false) := by
    intro L off n qn aL ans
    let W := L₃ L + 1
    have hle' : off + qn * aL ≤ L := hle
    have hL : L + qn ≤ L₃ L := hL₃_ge L
    let gateAt (j : ℕ) : DualOracleGateCode :=
      DualOracleGateCode.proofQuery ((List.range aL).map (· + (off + j * aL))) (L + j)
    let stateAt (k : ℕ) : Fin W → Bool := fun p =>
      if p.1 < L then u.getD p.1 false
      else if p.1 < L + k then
        y.getD (binaryValue ((u.drop (off + (p.1 - L) * aL)).take aL)) false
      else false
    have hrun_k : ∀ k ≤ qn,
        Circuit.eval (DualOracleGateCode.toCircuit W O y ((List.range k).map gateAt))
          (ket (inputState W u)) = ket (stateAt k) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [List.range_zero, List.map_nil, DualOracleGateCode.toCircuit_nil,
          Circuit.eval_nil]
        congr 1; apply funext_readBit; intro p
        by_cases hp : p < W
        · rw [readBit_inputState (by dsimp only [W]; have := hL₃_self L; omega),
            readBit_of_lt _ hp]
          dsimp only [stateAt]
          by_cases hpL : p < L
          · rw [ite_eq_left hpL]
          · rw [ite_eq_right hpL, ite_eq_right (by omega), List.getD_eq_default _ _ (by omega)]
        · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, DualOracleGateCode.toCircuit_append,
          Circuit.eval_append, ih (by omega)]
        simp only [List.map_singleton]
        have hmul : k * aL + aL ≤ qn * aL := by
          have : (k + 1) * aL ≤ qn * aL := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hwf : ((L + k) :: (List.range aL).map (· + (off + k * aL))).Nodup ∧
            ∀ a ∈ (L + k) :: (List.range aL).map (· + (off + k * aL)), a < W := by
          refine ⟨List.nodup_cons.mpr ⟨?_, (List.nodup_range).map fun _ _ h => by omega⟩,
            fun a ha => ?_⟩
          · intro hm; obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm; have := List.mem_range.mp ht; omega
          · rcases List.mem_cons.mp ha with rfl | hm
            · dsimp only [W]; omega
            · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm; have := List.mem_range.mp ht
              dsimp only [W]; have := hL₃_self L; omega
        rw [DualOracleGateCode.toCircuit_singleton_proofQuery O y _ _ hwf, Circuit.eval_cons,
          Circuit.eval_nil,
          DualOracleGateCode.eval_xorQuery_wireEmb_ket _ _ hwf
            (fun l => y.getD (binaryValue l) false)]
        congr 1
        have haddr : ((List.range aL).map (· + (off + k * aL))).map (readBit (stateAt k)) =
            (u.drop (off + k * aL)).take aL := by
          apply List.ext_getElem (by simp; omega)
          intro t ht₁ ht₂
          have ht : t < aL := by simpa using ht₁
          simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
          rw [readBit_of_lt _ (by dsimp only [W]; have := hL₃_self L; omega)]
          dsimp only [stateAt]
          rw [ite_eq_left (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
          congr 1; omega
        funext p
        by_cases hp : p = ⟨L + k, hwf.2 _ (List.mem_cons_self ..)⟩
        · subst hp
          rw [Function.update_self, haddr]
          dsimp only [stateAt]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), Bool.false_xor, Nat.add_sub_cancel_left]
        · rw [Function.update_of_ne hp]
          have hne : p.1 ≠ L + k := fun h => hp (Fin.ext h)
          dsimp only [stateAt]
          by_cases h1 : p.1 < L
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            have hiff : p.1 < L + k ↔ p.1 < L + (k + 1) := by omega
            by_cases h2 : p.1 < L + k
            · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2)]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h))]
    have hrun : W_query.runState O y u = ket (stateAt qn) := by
      rw [UniformDualOracleCircuit.runState_eq_run]; unfold W_query
      dsimp only; rw [ite_eq_left hle]; exact hrun_k qn le_rfl
    have hread : W_query.readout L (stateAt qn) =
        u ++ ans ++ List.replicate (L₃ L - (L + qn)) false := by
      apply List.ext_getElem (by simp [W_query, ans]; omega)
      intro i hi₁ hi₂
      have hi : i < L₃ L := by simpa [W_query] using hi₁
      change (List.ofFn fun k : Fin (L₃ L) => stateAt qn ⟨0 + k.1, by dsimp only [W]; omega⟩)[i]'(by
        simp [hi]) = _
      rw [List.getElem_ofFn]; dsimp only [stateAt]; simp only [Nat.zero_add]
      by_cases h1 : i < L
      · rw [ite_eq_left h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
          Option.getD_some, List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      · by_cases h2 : i < L + qn
        · rw [ite_eq_right h1, ite_eq_left h2,
            List.getElem_append_left (by simp [ans]; omega),
            List.getElem_append_right (by omega)]
          simp [ans]; rfl
        · rw [ite_eq_right h1, ite_eq_right h2,
            List.getElem_append_right (by simp [ans]; omega), List.getElem_replicate]
    refine PMF.ext fun s => ?_
    rw [UniformDualOracleCircuit.outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb,
      hrun,
      measureProb_ket]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show W_query.readout u.length (stateAt qn) = W_query.readout L (stateAt qn) from rfl,
      hread, PMF.pure_apply]
    by_cases hs : s = u ++ ans ++ List.replicate (L₃ L - (L + qn)) false
    · subst hs; simp
    · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs, ENNReal.ofReal_zero]
  -- Stage 4: `W_pack` constructs `(verPad, oneHotSel)` padded to strictly monotone `L₄`.
  let baseLen (n : ℕ) : ℕ := 2 * pairLen n + 1
  let maxVerLen (n : ℕ) : ℕ := baseLen n + q n
  let L₄ : ℕ → ℕ := monoEnvelope fun L =>
    let n := inv₁ (inv₂ (inv₃ L))
    maxVerLen n + (q n + 1)
  have hbaseLen_pt : ComputableInPolyTime baseLen encUnary encUnary := by
    dsimp only [baseLen]; fun_prop
  have hmaxVerLen_pt : ComputableInPolyTime maxVerLen encUnary encUnary := by
    dsimp only [maxVerLen]; fun_prop
  have hL₄_pt : ComputableInPolyTime L₄ encUnary encUnary :=
    computableInPolyTime_monoEnvelope (by
      have hn := hinv₁_pt.comp (hinv₂_pt.comp hinv₃_pt)
      have hm := hmaxVerLen_pt.comp hn
      have hq' := hq.comp hn
      fun_prop)
  have hL₄_mono : StrictMono L₄ := strictMono_monoEnvelope _
  have hL₄_self (L : ℕ) : L ≤ L₄ L := self_le_monoEnvelope _ L
  have hL₄_ge (L : ℕ) :
      maxVerLen (inv₁ (inv₂ (inv₃ L))) + (q (inv₁ (inv₂ (inv₃ L))) + 1) ≤ L₄ L :=
    le_monoEnvelope (fun L =>
      let n := inv₁ (inv₂ (inv₃ L))
      maxVerLen n + (q n + 1)) L
  let inv₄ : ℕ → ℕ := invStrictMono L₄
  have hinv₄_pt : ComputableInPolyTime inv₄ encUnary encUnary :=
    computableInPolyTime_invStrictMono hL₄_pt
  have hinv₄_apply (L : ℕ) : inv₄ (L₄ L) = L := invStrictMono_apply hL₄_mono hL₄_self L
  let packFn (v : List Bool) : List Bool :=
    let L := v.length
    let l2 := inv₃ L
    let l1 := inv₂ l2
    let n := inv₁ l1
    let raw := (v.take l1).take (pairLen n)
    let xr := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    let k := min (V.decodeIndices xr).length (q n)
    let ansBits := (v.drop l2).take k
    let verIn := encPair (encPair encBits encBits) encBits (xr, ansBits)
    let verPad := (verIn ++ List.replicate (maxVerLen n) false).take (maxVerLen n)
    let sel := (List.range (q n + 1)).map fun j => decide (j = k)
    verPad ++ sel ++ List.replicate (L₄ L - (maxVerLen n + (q n + 1))) false
  have hpackFn_len (v : List Bool) : (packFn v).length = L₄ v.length := by
    have hL := hL₄_ge v.length
    simp only [packFn, List.length_append, List.length_take, List.length_replicate, List.length_map,
      List.length_range, Nat.min_eq_left (Nat.le_add_left _ _)]
    omega
  have hpackFn_pt : ComputableInPolyTime packFn encBits encBits := by
    have hlen : ComputableInPolyTime (fun v : List Bool => v.length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp ComputableInPolyTime.bitsToList
    have hl2 := hinv₃_pt.comp hlen
    have hl1 := hinv₂_pt.comp hl2
    have hn := hinv₁_pt.comp hl1
    have hraw := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsTakeWithInput .id' hl1) (hpairLen_pt.comp hn)
    have hxr := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hraw
    have hidxs := V.computableInPolyTime_decodeIndices.comp hxr
    have hqn := hq.comp hn
    have hk := ComputableInPolyTime.unary_min.comp
      (((ComputableInPolyTime.length encNat).comp hidxs).prod hqn)
    have hans := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput .id' hl2) hk
    have hverIn : ComputableInPolyTime (fun v : List Bool =>
        encPair (encPair encBits encBits) encBits
          ((Decoder.pair Decoder.bits Decoder.bits).decode
            ((v.take (inv₂ (inv₃ v.length))).take (pairLen (inv₁ (inv₂ (inv₃ v.length))))),
           (v.drop (inv₃ v.length)).take
             (min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
               ((v.take (inv₂ (inv₃ v.length))).take
                 (pairLen (inv₁ (inv₂ (inv₃ v.length))))))).length
               (q (inv₁ (inv₂ (inv₃ v.length))))))) encBits encBits :=
      (ComputableInPolyTime.of_eq (f := encPair (encPair encBits encBits) encBits)
        (encIn := encPair (encPair encBits encBits) encBits) (encOut := encBits)
        fun _ => rfl).comp (hxr.prod hans)
    have hmv := hmaxVerLen_pt.comp hn
    have hverPad := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend hverIn ((ComputableInPolyTime.bitsReplicate false).comp hmv))
      hmv
    have hsel : ComputableInPolyTime (fun v : List Bool =>
        (List.range (q (inv₁ (inv₂ (inv₃ v.length))) + 1)).map fun j =>
          decide (j = min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
            ((v.take (inv₂ (inv₃ v.length))).take
              (pairLen (inv₁ (inv₂ (inv₃ v.length))))))).length
            (q (inv₁ (inv₂ (inv₃ v.length)))))) encBits encBits := by
      have heq : ComputableInPolyTime (fun p : List Bool × ℕ =>
          decide (p.2 = min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
            ((p.1.take (inv₂ (inv₃ p.1.length))).take
              (pairLen (inv₁ (inv₂ (inv₃ p.1.length))))))).length
            (q (inv₁ (inv₂ (inv₃ p.1.length)))))) (encPair encBits encUnary) encBool :=
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.unary_le' (.snd _ _) (hk.comp (.fst _ _))).prod
            (ComputableInPolyTime.unary_le' (hk.comp (.fst _ _)) (.snd _ _)))).of_enc_eq fun p =>
          congrArg encBool (by
            by_cases h : p.2 = min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
              ((p.1.take (inv₂ (inv₃ p.1.length))).take
                (pairLen (inv₁ (inv₂ (inv₃ p.1.length))))))).length
              (q (inv₁ (inv₂ (inv₃ p.1.length))))
            · simp only [Function.comp_apply, h, le_refl, decide_true, Bool.and_self]
            · simp only [Function.comp_apply, decide_eq_false h]
              by_cases hlt : p.2 ≤
                  min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
                    ((p.1.take (inv₂ (inv₃ p.1.length))).take
                      (pairLen (inv₁ (inv₂ (inv₃ p.1.length))))))).length
                    (q (inv₁ (inv₂ (inv₃ p.1.length))))
              · have hgt : ¬ min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
                  ((p.1.take (inv₂ (inv₃ p.1.length))).take
                    (pairLen (inv₁ (inv₂ (inv₃ p.1.length))))))).length
                  (q (inv₁ (inv₂ (inv₃ p.1.length)))) ≤ p.2 := by omega
                simp [hlt, hgt]
              · simp [hlt])
      have hbit : ComputableInPolyTime (fun p : List Bool × ℕ =>
          [decide (p.2 = min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
            ((p.1.take (inv₂ (inv₃ p.1.length))).take
              (pairLen (inv₁ (inv₂ (inv₃ p.1.length))))))).length
            (q (inv₁ (inv₂ (inv₃ p.1.length)))))]) (encPair encBits encUnary) encBits :=
        (heq.ite' (.const [true]) (.const [false])).of_enc_eq fun p => congrArg encBits (by
          cases decide (p.2 = _) <;> rfl)
      exact (ComputableInPolyTime.flatMapToBitsWithInput
        (f := fun v j =>
          [decide (j = min (V.decodeIndices ((Decoder.pair Decoder.bits Decoder.bits).decode
            ((v.take (inv₂ (inv₃ v.length))).take
              (pairLen (inv₁ (inv₂ (inv₃ v.length))))))).length
            (q (inv₁ (inv₂ (inv₃ v.length)))))])
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hqn (.const 1)))
        hbit).of_enc_eq fun v => congrArg encBits (by
          rw [← List.flatMap_singleton' (List.map _ _), List.flatMap_map]
          rfl)
    have hpad := (ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_sub' (hL₄_pt.comp hlen)
        (ComputableInPolyTime.unary_add' hmv (ComputableInPolyTime.unary_add' hqn (.const 1))))
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hverPad hsel) hpad
  obtain ⟨W_pack, hWpack_of, hWpack_pf, hWpack_len, hWpack_dist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hpackFn_pt hL₄_pt hpackFn_len
  -- Stage 5: `W_mux` via standalone `muxVerifier`.
  let nOfL₄ (L : ℕ) : ℕ := inv₁ (inv₂ (inv₃ (inv₄ L)))
  have hnOfL₄_pt : ComputableInPolyTime nOfL₄ encUnary encUnary :=
    hinv₁_pt.comp (hinv₂_pt.comp (hinv₃_pt.comp hinv₄_pt))
  let W_mux := muxVerifier V.verifier V.verifier_outLen_pos
    (fun L => baseLen (nOfL₄ L)) (fun L => maxVerLen (nOfL₄ L)) (fun L => q (nOfL₄ L))
    (hbaseLen_pt.comp hnOfL₄_pt) (hmaxVerLen_pt.comp hnOfL₄_pt) (hq.comp hnOfL₄_pt)
    (fun _ => le_rfl)
  -- Assemble `W := (((W_pair.comp W_idx).comp W_query).comp W_pack).comp W_mux`.
  let W₁₂ := W_pair.comp W_idx
  let W₁₂₃ := W₁₂.comp W_query
  let W₁₂₃₄ := W₁₂₃.comp W_pack
  let W := W₁₂₃₄.comp W_mux
  have hW_pq : W.ProofQueryBound q := fun n => by
    have h1 : W_pair.outLen n = L₁ n := rfl
    have h2 : W₁₂.outLen n = L₂ (L₁ n) := by
      simp only [W₁₂, UniformDualOracleCircuit.outLen_comp, hWidx_len, h1]
    simp only [W, W₁₂₃₄, W₁₂₃, W₁₂, W_pair, W_mux, UniformDualOracleCircuit.proofQueryCount_comp,
      isProofFree_pairPadSampler V.sampler_proofFree n, hWidx_pf _, hWpack_pf _,
      isProofFree_muxVerifier V.verifier V.verifier_proofFree _ _ _ _ _ _ _ _ _,
      zero_add, add_zero]
    rw [show (W_pair.comp W_idx).outLen n = L₂ (L₁ n) from h2]
    have hle := hWquery_pq (L₂ (L₁ n))
    rwa [hinv₂_apply, hinv₁_apply] at hle
  have hW_out : ∀ n, 0 < W.outLen n := fun n => by
    simp only [W, UniformDualOracleCircuit.outLen_comp, W_mux, outLen_muxVerifier]; omega
  have hW_of : V.sampler.IsOracleFree → V.verifier.IsOracleFree → W.IsOracleFree := fun h1 h2 =>
    UniformDualOracleCircuit.isOracleFree_comp
      (UniformDualOracleCircuit.isOracleFree_comp
        (UniformDualOracleCircuit.isOracleFree_comp
          (UniformDualOracleCircuit.isOracleFree_comp (isOracleFree_pairPadSampler h1) hWidx_of)
          hWquery_of)
        hWpack_of)
      (isOracleFree_muxVerifier V.verifier h2 _ _ _ _ _ _ _ _)
  refine ⟨W, hW_pq, hW_out, hW_of, fun O y x => ?_⟩
  let n := x.length
  let s₁ (r : List Bool) : List Bool :=
    encPair encBits encBits (x, r) ++ List.replicate (L₁ n - pairLen n) false
  let fPack (r : List Bool) : List Bool :=
    let u := idxFn (s₁ r)
    let ans := (List.range (q n)).map fun j =>
      y.getD (binaryValue ((u.drop (L₁ n + j * addrLen n)).take (addrLen n))) false
    packFn (u ++ ans ++ List.replicate (L₃ (L₂ (L₁ n)) - (L₂ (L₁ n) + q n)) false)
  have hdist_1234 : W₁₂₃₄.outputDist O y x = (V.sampler.outputDist O [] x).map fPack := by
    dsimp only [W₁₂₃₄, W₁₂₃, W₁₂, W_pair]
    rw [UniformDualOracleCircuit.outputDist_comp, UniformDualOracleCircuit.outputDist_comp,
      UniformDualOracleCircuit.outputDist_comp, outputDist_pairPadSampler V.sampler_proofFree,
      PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
    simp_rw [Function.comp_apply, hWidx_dist, PMF.pure_bind]
    refine PMF.ext fun s => ?_
    rw [PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (V.sampler.outputDist O [] x).support
    · have hrlen : r.length = mS n := V.sampler.length_of_mem_support_outputDist O [] x hr
      have hs1_len : (s₁ r).length = L₁ n := by
        have hpl : 2 * n + 1 + mS n ≤ L₁ n := hL₁_ge n
        simp only [s₁, List.length_append, List.length_replicate, encPair_apply, encBits_apply,
          length_frame, hrlen]
        change 2 * n + 1 + mS n + (L₁ n - (2 * n + 1 + mS n)) = L₁ n
        omega
      have hu_len : (idxFn (s₁ r)).length = L₂ (L₁ n) := by rw [hidxFn_len, hs1_len]
      have hle_u : inv₂ (idxFn (s₁ r)).length +
          q (inv₁ (inv₂ (idxFn (s₁ r)).length)) * addrLen (inv₁ (inv₂ (idxFn (s₁ r)).length)) ≤
          (idxFn (s₁ r)).length := by
        rw [hu_len, hinv₂_apply, hinv₁_apply]
        simpa only [hinv₁_apply] using hL₂_ge (L₁ n)
      have hq_dist := hWquery_dist O y (idxFn (s₁ r)) hle_u
      simp only [hu_len, hinv₂_apply, hinv₁_apply] at hq_dist
      rw [show encPair encBits encBits (x, r) ++
          List.replicate (monoEnvelope (fun k => 2 * k + 1 + V.sampler.outLen k) x.length -
            (2 * x.length + 1 + V.sampler.outLen x.length)) false = s₁ r from rfl,
        hq_dist, PMF.pure_bind, hWpack_dist, PMF.pure_apply]
      by_cases hs : s = fPack r
      · rw [ite_eq_left hs, ite_eq_left hs, mul_one]
      · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
    · have h0 : V.sampler.outputDist O [] x r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
      simp [h0]
  rw [UniformDualOracleCircuit.acceptProb_comp W₁₂₃₄ W_mux
    (fun _ => by simp [W_mux, outLen_muxVerifier]) O y x, hdist_1234]
  have hfinS : Set.Finite (V.sampler.outputDist O [] x).support := by
    refine Set.Finite.subset ((Set.finite_univ (α := Fin (mS n) → Bool)).image List.ofFn)
      fun r hr => ?_
    have hlen : r.length = mS n := V.sampler.length_of_mem_support_outputDist O [] x hr
    exact ⟨fun i => r[i.1]'(by omega), Set.mem_univ _,
      List.ext_getElem (by simp [hlen]) fun i _ _ => by simp⟩
  have htsum_map : (∑' p : List Bool, (((V.sampler.outputDist O [] x).map fPack) p).toReal *
        W_mux.acceptProb O y p) =
      ∑' r : List Bool,
        (V.sampler.outputDist O [] x r).toReal * W_mux.acceptProb O y (fPack r) := by
    rw [tsum_eq_sum (s := hfinS.toFinset.image fPack) fun p hp => by
      have h0 : ((V.sampler.outputDist O [] x).map fPack) p = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro r
        by_cases hpr : p = fPack r
        · subst hpr
          have hnr : r ∉ (V.sampler.outputDist O [] x).support := fun hr =>
            hp (mem_image_of_mem fPack (hfinS.mem_toFinset.mpr hr))
          rw [ite_eq_left rfl, (PMF.apply_eq_zero_iff _ _).mpr hnr]
        · rw [ite_eq_right hpr]
      simp [h0]]
    rw [tsum_eq_sum (s := hfinS.toFinset) fun r hr => by
      have h0 : V.sampler.outputDist O [] x r = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun h => hr (hfinS.mem_toFinset.mpr h)
      simp [h0]]
    have hexp (p : List Bool) :
        (((V.sampler.outputDist O [] x).map fPack) p).toReal =
          ∑ r ∈ hfinS.toFinset with fPack r = p, (V.sampler.outputDist O [] x r).toReal := by
      rw [PMF.map_apply, tsum_eq_sum (s := hfinS.toFinset) fun r hr => by
        have h0 : V.sampler.outputDist O [] x r = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr fun h => hr (hfinS.mem_toFinset.mpr h)
        simp [h0],
        ENNReal.toReal_sum fun r _ => by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top,
        sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : fPack r = p
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
    simp_rw [hexp, sum_mul]
    calc (∑ p ∈ hfinS.toFinset.image fPack,
          ∑ r ∈ hfinS.toFinset with fPack r = p,
            (V.sampler.outputDist O [] x r).toReal * W_mux.acceptProb O y p)
        = ∑ p ∈ hfinS.toFinset.image fPack,
          ∑ r ∈ hfinS.toFinset with fPack r = p,
            (V.sampler.outputDist O [] x r).toReal * W_mux.acceptProb O y (fPack r) :=
          sum_congr rfl fun p _ => sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
      _ = ∑ r ∈ hfinS.toFinset,
          (V.sampler.outputDist O [] x r).toReal * W_mux.acceptProb O y (fPack r) :=
          sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem fPack hr) _
  rw [htsum_map, NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
  refine tsum_congr fun r => ?_
  by_cases hr : r ∈ (V.sampler.outputDist O [] x).support
  · congr 1
    have hrlen : r.length = mS n := V.sampler.length_of_mem_support_outputDist O [] x hr
    have hs1_len : (s₁ r).length = L₁ n := by
      have hpl : 2 * n + 1 + mS n ≤ L₁ n := hL₁_ge n
      simp only [s₁, List.length_append, List.length_replicate, encPair_apply, encBits_apply,
        length_frame, hrlen]
      change 2 * n + 1 + mS n + (L₁ n - (2 * n + 1 + mS n)) = L₁ n
      omega
    have hu_len : (idxFn (s₁ r)).length = L₂ (L₁ n) := by rw [hidxFn_len, hs1_len]
    let u := idxFn (s₁ r)
    let ans := (List.range (q n)).map fun j =>
      y.getD (binaryValue ((u.drop (L₁ n + j * addrLen n)).take (addrLen n))) false
    let v := u ++ ans ++ List.replicate (L₃ (L₂ (L₁ n)) - (L₂ (L₁ n) + q n)) false
    have hv_len : v.length = L₃ (L₂ (L₁ n)) := by
      have hge := hL₃_ge (L₂ (L₁ n))
      rw [hinv₂_apply, hinv₁_apply] at hge
      simp only [v, ans, List.length_append, List.length_map, List.length_range,
        List.length_replicate]
      have hu_len' : u.length = L₂ (L₁ n) := hu_len
      omega
    have hfpack_len : (fPack r).length = L₄ (L₃ (L₂ (L₁ n))) := by
      change (packFn v).length = _; rw [hpackFn_len, hv_len]
    have hn_inv : nOfL₄ (fPack r).length = n := by
      simp only [nOfL₄, hfpack_len, hinv₄_apply, hinv₃_apply, hinv₂_apply, hinv₁_apply]
    have hL_ok : maxVerLen (nOfL₄ (fPack r).length) + (q (nOfL₄ (fPack r).length) + 1) ≤
        (fPack r).length := by
      rw [hn_inv, hfpack_len]
      have hge := hL₄_ge (L₃ (L₂ (L₁ n)))
      rwa [hinv₃_apply, hinv₂_apply, hinv₁_apply] at hge
    have hs1_raw : (s₁ r).take (pairLen n) = encPair encBits encBits (x, r) := by
      have hpl : (encPair encBits encBits (x, r)).length = pairLen n := by simp [pairLen, hrlen, n]
      dsimp only [s₁]
      rw [List.take_append_of_le_length hpl.symm.le, List.take_of_length_le hpl.le]
    have hu_pref : u.take (L₁ n) = s₁ r := by
      dsimp only [u, idxFn]
      rw [List.append_assoc, List.take_append_of_le_length hs1_len.symm.le,
        List.take_of_length_le hs1_len.le]
    have hv_take_l1 : v.take (L₁ n) = s₁ r := by
      have hle12 : L₁ n ≤ u.length := by rw [hu_len]; exact hL₂_self _
      dsimp only [v]
      rw [List.append_assoc, List.take_append_of_le_length hle12, hu_pref]
    have hxr_eq :
        (Decoder.pair Decoder.bits Decoder.bits).decode ((v.take (L₁ n)).take (pairLen n)) =
          (x, r) := by
      rw [hv_take_l1, hs1_raw, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    let idxs := V.decodeIndices (x, r)
    have hidxs_le : idxs.length ≤ q n := V.indices_length_le x r
    have hmin_eq : min idxs.length (q n) = idxs.length := Nat.min_eq_left hidxs_le
    have hans_eq (j : ℕ) (hj : j < idxs.length) :
        ans[j]'(by simp [ans]; omega) = y.getD (idxs[j]'hj) false := by
      have hjq : j < q n := by omega
      simp only [ans, List.getElem_map, List.getElem_range]
      congr 1
      let blk (t : ℕ) : List Bool :=
        (binaryWord (addrLen n)
          (idxs.getD t 0) ++ List.replicate (addrLen n) false).take (addrLen n)
      have hblk_len (t : ℕ) : (blk t).length = addrLen n := by simp [blk]
      have hu_eq : u = s₁ r ++ (List.range (q n)).flatMap blk ++
          List.replicate (L₂ (L₁ n) - (L₁ n + q n * addrLen n)) false := by
        dsimp only [u, idxFn]
        rw [hs1_len, hinv₁_apply, hs1_raw, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      have hdrop_u : (u.drop (L₁ n + j * addrLen n)).take (addrLen n) = blk j := by
        rw [hu_eq, List.append_assoc, List.drop_append, hs1_len, Nat.add_sub_cancel_left,
          List.drop_eq_nil_of_le (show (s₁ r).length ≤ L₁ n + j * addrLen n by rw [hs1_len]; omega),
          List.nil_append]
        have hrg : List.range (q n) = List.range j ++ j :: ((List.range (q n)).drop (j + 1)) := by
          conv_lhs => rw [← List.take_append_drop j (List.range (q n))]
          rw [List.take_range, Nat.min_eq_left hjq.le]
          congr 1; rw [List.drop_eq_getElem_cons (by simp [hjq])]; simp
        have hpre_len : ((List.range j).flatMap blk).length = j * addrLen n := by
          rw [List.length_flatMap]
          have hmap : ((List.range j).map fun t => (blk t).length) =
              (List.range j).map fun _ => addrLen n := List.map_congr_left fun t _ => hblk_len t
          rw [hmap, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
        rw [hrg, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc,
          List.drop_append, hpre_len, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le hpre_len.le, List.nil_append,
          List.take_append_of_le_length (hblk_len j).symm.le,
          List.take_of_length_le (hblk_len j).le]
      rw [hdrop_u]
      have hlt_pow : idxs[j]'hj < 2 ^ addrLen n := hidx_lt x r hrlen (List.getElem_mem hj)
      have hget : idxs.getD j 0 = idxs[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hbw_len : (binaryWord (addrLen n) (idxs[j]'hj)).length = addrLen n :=
        length_binaryWord hlt_pow
      dsimp only [blk]
      rw [hget, List.take_append_of_le_length hbw_len.symm.le, List.take_of_length_le hbw_len.le,
        binaryValue_binaryWord]
    have hv_ans : (v.drop (L₂ (L₁ n))).take idxs.length = idxs.map fun i => y.getD i false := by
      have hdrop : v.drop (L₂ (L₁ n)) =
          ans ++ List.replicate (L₃ (L₂ (L₁ n)) - (L₂ (L₁ n) + q n)) false := by
        dsimp only [v]
        rw [List.append_assoc, List.drop_append, hu_len, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le hu_len.le, List.nil_append]
      rw [hdrop, List.take_append_of_le_length (by simp [ans, hidxs_le])]
      apply List.ext_getElem (by simp [ans, hidxs_le])
      intro j hj₁ hj₂
      have hj : j < idxs.length := by simpa using hj₂
      simp only [List.getElem_take, List.getElem_map]
      exact hans_eq j hj
    let verIn := encPair (encPair encBits encBits) encBits ((x, r),
      idxs.map fun i => y.getD i false)
    have hverIn_len : verIn.length = baseLen n + idxs.length := by
      simp [verIn, baseLen, pairLen, hrlen, n]
    have hfpack_eq : fPack r =
        (verIn ++ List.replicate (maxVerLen n) false).take (maxVerLen n) ++
          ((List.range (q n + 1)).map fun j => decide (j = idxs.length)) ++
          List.replicate (L₄ (L₃ (L₂ (L₁ n))) - (maxVerLen n + (q n + 1))) false := by
      change packFn v = _
      dsimp only [packFn]
      rw [hv_len, hinv₃_apply, hinv₂_apply, hinv₁_apply, hxr_eq]
      rw [show min (V.decodeIndices (x, r)).length (q n) = idxs.length from hmin_eq, hv_ans]
    have hsel_ok : ∀ j < q (nOfL₄ (fPack r).length) + 1,
        (fPack r).getD (maxVerLen (nOfL₄ (fPack r).length) + j) false =
          decide (j = idxs.length) := by
      intro j hj
      rw [hn_inv] at hj ⊢
      rw [hfpack_eq]
      have hvp_len : ((verIn ++ List.replicate (maxVerLen n) false).take (maxVerLen n)).length =
          maxVerLen n := by simp
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hvp_len]; omega), Option.getD_some,
        List.getElem_append_left (by simp [hvp_len]; omega),
        List.getElem_append_right (by omega)]
      simp only [hvp_len, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
    have htake_eq : (fPack r).take (baseLen (nOfL₄ (fPack r).length) + idxs.length) = verIn := by
      rw [hn_inv, hfpack_eq]
      have hvp_len : ((verIn ++ List.replicate (maxVerLen n) false).take (maxVerLen n)).length =
          maxVerLen n := by simp
      have hle_mv : baseLen n + idxs.length ≤ maxVerLen n := by dsimp only [maxVerLen]; omega
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take,
        Nat.min_eq_left hle_mv, List.take_append_of_le_length hverIn_len.symm.le,
        List.take_of_length_le hverIn_len.le]
    rw [acceptProb_muxVerifier V.verifier V.verifier_proofFree _ _ _ _ _ _ _ _ O y (fPack r)
      idxs.length hL_ok (by rwa [hn_inv]) hsel_ok, htake_eq]
  · have h0 : V.sampler.outputDist O [] x r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
    simp [h0]

/-- **Classical-to-quantum query inclusion (general)**:
`QCPCP_{c, s}[p, q]^O ⊆ QCPCP_{Q, c, s}[p, q]^O` for any unary polynomial-time query bound `q`. -/
theorem QCPCPWithOracle_subset_QCPCPQWithOracle (p q : ℕ → ℕ)
    (hq : ComputableInPolyTime q encUnary encUnary) (c s : ℕ → ℝ) (O : Set (List Bool)) :
    QCPCPWithOracle p q c s O ⊆ QCPCPQWithOracle p q c s O := by
  rintro A ⟨V, hyes, hno⟩
  obtain ⟨W, hWpq, hWout, _, hWacc⟩ := exists_uniformDualOracleCircuit_of_nonAdaptive hq V
  refine ⟨W, hWpq, hWout, fun x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨y, hylen, hacc⟩ := hyes x hx
    exact ⟨y, hylen, by rw [hWacc]; exact hacc⟩
  · rw [hWacc]; exact hno x hx y hy

/-- **`QCPCP[q]^O ⊆ QCPCP_Q[q]^O`** for any unary polynomial-time query bound `q`. -/
theorem QCPCP_O_subset_QCPCP_Q_O {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) (O : Set (List Bool)) :
    QCPCP_O q O ⊆ QCPCP_Q_O q O := by
  rintro A hA
  obtain ⟨_, ⟨p, rfl⟩, hmem⟩ := hA
  exact Set.mem_iUnion.mpr ⟨p, QCPCPWithOracle_subset_QCPCPQWithOracle _ q hq _ _ O hmem⟩

/-- Unrelativized **`QCPCP_{c, s}[q] ⊆ QCPCP_{Q, c, s}[q]`** for any unary polynomial-time `q`. -/
theorem QCPCP_subset_QCPCP_Q {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) (c s : ℕ → ℝ) :
    QCPCP q c s ⊆ QCPCP_Q q c s := by
  rintro A hA
  obtain ⟨_, ⟨p, rfl⟩, V, hSo, hVo, hyes, hno⟩ := hA
  obtain ⟨W, hWpq, hWout, hWof, hWacc⟩ := exists_uniformDualOracleCircuit_of_nonAdaptive hq V
  refine Set.mem_iUnion.mpr ⟨p, W, hWof hSo hVo, hWpq, hWout, fun x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨y, hylen, hacc⟩ := hyes x hx
    exact ⟨y, hylen, by rw [hWacc]; exact hacc⟩
  · rw [hWacc]; exact hno x hx y hy

end Papers.arxiv_2411_00946
