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
public import Papers.arxiv_2411_02602.Theorem1BQP
public import Papers.arxiv_2411_02602.OracleCoupling
public import Papers.arxiv_2411_02602.DeferredMeasurement
public import Papers.arxiv_2411_02602.OracleReplay
public import Papers.arxiv_2411_02602.SimLayout

import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Finite
import CslibFrontier.Languages.Probabilistic.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 (Reverse Inclusion `BPP^A ⊆ BQP`) and Full Characterization

This module completes Theorem 1 of Rhodes, Slezak, Chowdhury, and Subaşı (`arXiv:2411.02602`,
Section 2, `main.tex:202-204`, `304-334`) by proving the backward-induction equivalence
`SimLayout.acceptProb_toUniformCircuitFamily`, the reverse inclusion `BPP^A ⊆ BQP`
(`theorem1_BPP_oracle_subset_BQP`), and the full Theorem 1 equality
`theorem1_BQP_eq_BPP_sharpBQP_oracle`.

## Main results

* `Papers.arxiv_2411_02602.SimLayout.acceptProb_toUniformCircuitFamily`
* `Papers.arxiv_2411_02602.theorem1_BPP_oracle_subset_BQP`
* `Papers.arxiv_2411_02602.theorem1_BQP_eq_BPP_sharpBQP_oracle`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeMachine Turing.MultiTapeTM
open Circuits Circuits.Boolean GateCode
open Finset

section OracleSimProof

namespace SimLayout

variable {k : ℕ} {Control : Type} (L : SimLayout k Control)

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≤ 1 := by
  calc μ.toOuterMeasure E
      ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]

private theorem replayHistory_channel_le (n t : ℕ) (bits : List Bool) :
    ((replayHistory L.machine L.V n (L.T n) t bits).1.channels ()).1.length ≤ t := by
  induction t with
  | zero => rw [replayHistory_zero]; simp [FiniteConfig.init]
  | succ t ih =>
    rw [replayHistory_succ]
    have h1 := replayStep_channels_length_le_succ L.machine L.V (L.T n)
      (replayHistory L.machine L.V n (L.T n) t bits)
      (extractStepBits n ((L.T n + 1) * sampleCount (L.T n)) bits t)
    omega

private theorem slice_outs_eq_ofFn {n t m0 : ℕ} (hm0 : m0 < L.T n + 1)
    (y : Fin (L.totalWidth n) → Bool) :
    let outs := (List.range (L.T n + 1)).flatMap fun m =>
      (List.range (L.S n)).map fun j => readBit y (L.blkOff n t m j)
    (outs.drop (m0 * L.S n)).take (L.S n) =
      List.ofFn fun j : Fin (L.S n) => readBit y (L.blkOff n t m0 j.1) := by
  dsimp only
  have hsplit : List.range (L.T n + 1) =
      List.range m0 ++ [m0] ++ (List.range (L.T n - m0)).map (· + (m0 + 1)) := by
    have h1 : List.range (L.T n + 1) =
        List.range (m0 + 1) ++ (List.range (L.T n - m0)).map (· + (m0 + 1)) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      by_cases hi : i < m0 + 1
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [h1, List.range_succ]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  have hpre_len : ((List.range m0).flatMap fun m =>
      (List.range (L.S n)).map fun j => readBit y (L.blkOff n t m j)).length = m0 * L.S n := by
    simp [List.length_flatMap]
  have hmid_len : ((List.range (L.S n)).map fun j => readBit y (L.blkOff n t m0 j)).length =
      L.S n := by simp
  rw [← hpre_len, List.drop_left, List.take_append_of_le_length hmid_len.ge,
    List.take_of_length_le hmid_len.le]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp

private theorem step_fresh_valid_query (n t fuel : ℕ) (ht : t < L.T n)
    (Acc : Finset (Fin (L.totalWidth n) → Bool))
    (E : Set (FiniteConfig k Bool Control Unit))
    (hAcc_ign : ∀ m < L.T n + 1, ∀ j < L.S n, ∀ y₁ y₂ : Fin (L.totalWidth n) → Bool,
      (∀ i : Fin (L.totalWidth n),
        ¬(L.blkOff n t m j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < L.blkOff n t m j + L.blkW n m) →
        y₁ i = y₂ i) →
      (y₁ ∈ Acc ↔ y₂ ∈ Acc))
    (y yc yp : Fin (L.totalWidth n) → Bool) (coin : Bool)
    (hcoinN : L.coinWire n t < L.totalWidth n)
    (hyc_lt : ∀ p < L.coinWire n t, readBit yc p = readBit y p)
    (hyc_coin : readBit yc (L.coinWire n t) = coin)
    (hst_yc : replayHistory L.machine L.V n (L.T n) t ((L.histWires n t).map (readBit yc)) =
      replayHistory L.machine L.V n (L.T n) t ((L.histWires n t).map (readBit y)))
    (hyp_lt : ∀ p < L.prepBase n t, readBit yp p = readBit yc p)
    (hyp_xbuf : ∀ j < L.T n,
      readBit yp (L.prepBase n t +
        ((L.histWires n t ++ [L.coinWire n t]).length + (L.prepCode n t).1.length) + 1 + j) =
      evalOutput ((L.histWires n t ++ [L.coinWire n t]).map (readBit yc))
        (L.prepCode n t).1 ((L.prepCode n t).2.getD j 0))
    (hyp_after_xbuf : ∀ i : Fin (L.totalWidth n),
      L.prepBase n t + L.prepWidth n t ≤ (i : ℕ) → yp i = false)
    (hblk_ord : ∀ (ms : List ℕ), ms.Pairwise (· < ·) →
      (ms.flatMap fun m => (List.range (L.S n)).map fun j =>
        (m, L.blkOff n t m j, L.blkW n m, L.blkGates n m)).Pairwise
        fun a b => a.2.1 + a.2.2.1 ≤ b.2.1)
    (hblk_props : ∀ m < L.T n + 1, ∀ j < L.S n,
      L.xBufBase n t + m ≤ L.blkOff n t m j ∧ m ≤ L.blkW n m ∧ 0 < L.blkW n m ∧
        L.blkOff n t m j + L.blkW n m ≤ L.totalWidth n ∧
        ∀ g ∈ L.blkGates n m, GateCode.WellFormed (L.blkW n m) g)
    (hIH_next : ∀ (z : Fin (L.totalWidth n) → Bool),
      (∀ i : Fin (L.totalWidth n), L.stepOff n (t + 1) ≤ (i : ℕ) → z i = false) →
      (∀ u ∈ L.histWires n t, readBit z u = readBit y u) →
      readBit z (L.coinWire n t) = coin →
      let st := replayHistory L.machine L.V n (L.T n) t ((L.histWires n t).map (readBit y))
      let st1 := replayStep L.machine L.V (L.T n) st
        (coin, (List.range (L.T n + 1)).flatMap fun m =>
          (List.range (L.S n)).map fun j => readBit z (L.blkOff n t m j))
      measureProb (Circuit.eval (Circuit.ofCodes (L.totalWidth n) (L.suffix n (t + 1))) (ket z))
          Acc =
        (((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV (L.T n)))
          (runFiniteOracle L.machine fuel st1.1) st1.2).map Prod.fst).toOuterMeasure E).toReal)
    {control next : Control}
    (hst_s : (replayHistory L.machine L.V n (L.T n) t
      ((L.histWires n t).map (readBit y))).1.tapes.state = some control)
    (hact : L.machine.tr control
      (replayHistory L.machine L.V n (L.T n) t
        ((L.histWires n t).map (readBit y))).1.tapes.inputSymbol
      (replayHistory L.machine L.V n (L.T n) t
        ((L.histWires n t).map (readBit y))).1.tapes.workTapeSymbols
      (replayHistory L.machine L.V n (L.T n) t
        ((L.histWires n t).map (readBit y))).1.answerSymbols coin =
      Turing.MultiTapeMachine.Action.query () next)
    (hlu : (replayHistory L.machine L.V n (L.T n) t
      ((L.histWires n t).map (readBit y))).2.lookup
      ((replayHistory L.machine L.V n (L.T n) t
        ((L.histWires n t).map (readBit y))).1.channels ()).1 = none)
    (hval : isValidApproxQuery ((replayHistory L.machine L.V n (L.T n) t
      ((L.histWires n t).map (readBit y))).1.channels ()).1 = true) :
    let st := replayHistory L.machine L.V n (L.T n) t ((L.histWires n t).map (readBit y))
    let req := (st.1.channels ()).1
    measureProb (Circuit.eval (Circuit.ofCodes (L.totalWidth n)
      ((L.stepBlockSpecs n t).flatMap
        (fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2) ++
        L.suffix n (t + 1))) (ket yp)) Acc =
      (((quantumSampler L.V L.c L.s L.qV (L.T n) req).bind fun r =>
          (ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV (L.T n)))
            (runFiniteOracle L.machine fuel (st.1.receive () next r))
            ((req, r) :: st.2)).map Prod.fst).toOuterMeasure E).toReal := by
  dsimp only
  let N := L.totalWidth n
  let T₀ := L.T n
  let S₀ := L.S n
  let st := replayHistory L.machine L.V n T₀ t ((L.histWires n t).map (readBit y))
  let req := (st.1.channels ()).1
  change replayHistory L.machine L.V n T₀ t ((L.histWires n t).map (readBit yc)) = st at hst_yc
  change st.1.tapes.state = some control at hst_s
  change L.machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
    st.1.answerSymbols coin = _ at hact
  change st.2.lookup req = none at hlu
  change isValidApproxQuery req = true at hval
  set xq := unframe req
  set precDen := (dropFrame req).length
  set m0 := xq.length
  have hS_pos : 0 < S₀ := L.S_pos n
  have hreq_le : req.length ≤ T₀ := by
    have h1 := L.replayHistory_channel_le n t ((L.histWires n t).map (readBit y))
    dsimp only [T₀, req, st] at h1 ⊢; omega
  have hm0_le : m0 ≤ T₀ := by
    obtain ⟨⟨xq', pd'⟩, hqeq⟩ := (isValidApproxQuery_iff req).mp hval
    have huf := unframe_dropFrame_of_encApproxQuery (xq', pd')
    have : xq'.length ≤ (encApproxQuery (xq', pd')).length := by
      rw [length_encApproxQuery]; omega
    rw [← hqeq] at hreq_le
    dsimp only [T₀, m0, xq] at hreq_le ⊢; rw [← hqeq, huf.1]; dsimp only; omega
  have hm0_lt : m0 < T₀ + 1 := by omega
  have hxbuf_lt_N (i : Fin m0) : L.xBufBase n t + i.1 < N := by
    have h1 := (hblk_props m0 hm0_lt 0 hS_pos).1
    have h2 := (hblk_props m0 hm0_lt 0 hS_pos).2.2.2.1
    omega
  have hyp_coin : readBit yp (L.coinWire n t) = coin := by
    rw [hyp_lt _ (by rw [coinWire_eq, prepBase_eq]; omega), hyc_coin]
  -- Verify XBuf_t holds `xq` on `[0 .. m0 - 1]`
  have hxbuf_eq : (List.ofFn fun i : Fin m0 => yp ⟨L.xBufBase n t + i.1, hxbuf_lt_N i⟩) = xq := by
    refine List.ext_getElem (by simp [m0]) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn]
    have hiT : i < T₀ := by omega
    have hbit := hyp_xbuf i hiT
    have hbase_eq : L.prepBase n t + ((L.histWires n t ++ [L.coinWire n t]).length +
        (L.prepCode n t).1.length) + 1 + i = L.xBufBase n t + i := by
      rw [List.length_append, List.length_singleton, L.length_histWires, xBufBase_eq]; omega
    rw [hbase_eq, readBit_of_lt yp (hxbuf_lt_N ⟨i, hi2⟩)] at hbit
    rw [hbit]
    set inp := (L.histWires n t ++ [L.coinWire n t]).map (readBit yc)
    have hinp_len : inp.length = L.histLen n t + 1 := by simp [inp, L.length_histWires]
    have hev := Circuit.eval_ofList_eq_evalOutput (L.prepCirc (n, t)) inp ⟨i, hiT⟩
    rw [List.take_append_of_le_length (by rw [hinp_len]; rfl),
      List.take_of_length_le (by rw [hinp_len]; rfl)] at hev
    dsimp only at hev; rw [prepCode_eq]
    rw [← hev, L.hprepEval (n, t) _ ⟨i, hiT⟩, BitString.ofFn_ofList_eq_take,
      List.take_append_of_le_length (by rw [hinp_len]; rfl),
      List.take_of_length_le (by rw [hinp_len]; rfl)]
    have hprep_val : prepXBufFn L.machine L.V L.cM L.dM ((n, t), inp) = xq := by
      have hinp_eq : inp = (L.histWires n t).map (readBit yc) ++ [coin] := by
        simp [inp, hyc_coin]
      have hrep_eq : replayHistory L.machine L.V n T₀ t inp = st := by
        rw [← hst_yc, replayHistory_eq_foldl, replayHistory_eq_foldl]
        have htk : inp.take n = ((L.histWires n t).map (readBit yc)).take n := by
          rw [hinp_eq, List.take_append_of_le_length (by
            rw [List.length_map, L.length_histWires, histLen_eq]; omega)]
        rw [htk]
        refine List.foldl_ext _ _ _ fun a u hu => ?_
        have hu := List.mem_range.mp hu
        have hex : extractStepBits n (L.B n) inp u =
            extractStepBits n (L.B n) ((L.histWires n t).map (readBit yc)) u := by
          have hlen_hw : ((L.histWires n t).map (readBit yc)).length =
              n + t * (1 + L.B n) := by rw [List.length_map, L.length_histWires, histLen_eq]
          have hbase_lt : n + u * (1 + L.B n) + 1 + L.B n ≤ n + t * (1 + L.B n) := by
            have : (u + 1) * (1 + L.B n) ≤ t * (1 + L.B n) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          rw [extractStepBits_eq, extractStepBits_eq, hinp_eq]
          refine Prod.ext ?_ ?_
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          · rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        have hBeq : (T₀ + 1) * sampleCount T₀ = L.B n := by rw [B_eq, S_eq]
        rw [hBeq, hex]
      have hcoin_inp : inp.getD (n + t * (1 + L.B n)) false = coin := by
        rw [hinp_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_map, L.length_histWires, histLen_eq])]
        simp [L.length_histWires, histLen_eq]
      have hTdef : L.cM * (n + 1) ^ L.dM = T₀ := (L.T_eq n).symm
      have hBdef :
          (L.cM * (n + 1) ^ L.dM + 1) * sampleCount (L.cM * (n + 1) ^ L.dM) = L.B n := by
        rw [hTdef, B_eq, S_eq]
      have hrep_cM : replayHistory L.machine L.V n (L.cM * (n + 1) ^ L.dM) t inp = st := by
        rw [hTdef]; exact hrep_eq
      have hcoin_cM :
          inp.getD (n + t * (1 + (L.cM * (n + 1) ^ L.dM + 1) *
            sampleCount (L.cM * (n + 1) ^ L.dM))) false = coin := by
        rw [hBdef]; exact hcoin_inp
      rw [prepXBufFn_eq_unframe L.machine L.V L.cM L.dM n t inp (by omega)
        (by rw [hrep_cM]; exact hst_s)
        (by rw [hrep_cM, hcoin_cM]; exact hact)
        (by rw [hrep_cM]; exact hlu)
        (by rw [hrep_cM]; exact hval), hrep_cM]
    rw [hprep_val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  -- Split `stepBlockSpecs n t` into `pre ++ active ++ post`
  have hsplit_range : List.range (T₀ + 1) =
      List.range m0 ++ [m0] ++ (List.range (T₀ - m0)).map (· + (m0 + 1)) := by
    have h1 : List.range (T₀ + 1) =
        List.range (m0 + 1) ++ (List.range (T₀ - m0)).map (· + (m0 + 1)) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      by_cases hi : i < m0 + 1
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [h1, List.range_succ]
  set preBlks := (List.range m0).flatMap fun m =>
    (List.range S₀).map fun j => (m, L.blkOff n t m j, L.blkW n m, L.blkGates n m)
  set postBlks := ((List.range (T₀ - m0)).map (· + (m0 + 1))).flatMap fun m =>
    (List.range S₀).map fun j => (m, L.blkOff n t m j, L.blkW n m, L.blkGates n m)
  set actGates := (List.range S₀).flatMap fun j =>
    qBlockGates (L.xBufBase n t) m0 (L.blkOff n t m0 0 + j * L.blkW n m0) (L.blkGates n m0)
  set postGates := postBlks.flatMap fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2
  have hblks_split :
      (L.stepBlockSpecs n t).flatMap
          (fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2) ++ L.suffix n (t + 1) =
      preBlks.flatMap (fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2) ++
        (actGates ++ (postGates ++ L.suffix n (t + 1))) := by
    dsimp only [preBlks, postBlks, actGates, postGates, T₀, S₀] at hsplit_range ⊢
    rw [stepBlockSpecs_eq, hsplit_range]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc,
      List.flatMap_map, blkOff_eq, Nat.zero_mul, Nat.add_zero]
  rw [hblks_split]
  set p0 := (ampAvgCircuit L.V L.c L.s L.qV T₀ m0).acceptProb xq
  have hp0 := acceptProb_mem_Icc (ampAvgCircuit L.V L.c L.s L.qV T₀ m0) xq
  set rhsVal : ℝ :=
    ∑ z : Fin S₀ → Bool, (bernoulliTuplePMF S₀ p0 hp0.1 hp0.2 z).toReal *
      let cnt := (Finset.univ.filter fun j : Fin S₀ => z j = true).card
      let r := encRat (sampleEstimate (L.V.witnessLength m0) precDen T₀ S₀ cnt)
      (((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
        (runFiniteOracle L.machine fuel (st.1.receive () next r))
          ((req, r) :: st.2)).map Prod.fst).toOuterMeasure E).toReal
  have hrhs_eq :
      (((quantumSampler L.V L.c L.s L.qV T₀ req).bind fun r =>
          (ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
            (runFiniteOracle L.machine fuel (st.1.receive () next r))
            ((req, r) :: st.2)).map Prod.fst).toOuterMeasure E).toReal = rhsVal := by
    rw [quantumSampler_of_valid L.V L.c L.s L.qV T₀ hval, PMF.bind_map,
      PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun z _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.toReal_mul]; rfl
  rw [hrhs_eq]
  -- First peel `preBlks` (unused!)
  refine measureProb_unused_blocks preBlks (actGates ++ (postGates ++ L.suffix n (t + 1)))
    Acc rhsVal (hblk_ord (List.range m0) List.pairwise_lt_range)
    (fun a ha b hb => by
      obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨m', hm', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp hm'
      simp only [xBufBase_eq, blkOff_eq, prepWidth_eq]; omega)
    (fun b hb => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have hm := List.mem_range.mp hm
      exact hblk_props m (by omega) j (List.mem_range.mp hj))
    (fun b hb g hg => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have hm := List.mem_range.mp hm; have hj := List.mem_range.mp hj
      have h1 : (j + 1) * L.blkW n m ≤ L.S n * L.blkW n m :=
        Nat.mul_le_mul_right _ (by dsimp only [S₀] at hj; omega)
      rw [Nat.add_mul, one_mul] at h1
      have h2 := L.mGroupOff_mono n (show m + 1 ≤ m0 by omega)
      rw [mGroupOff_succ] at h2
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨j', _, hg⟩ := List.mem_flatMap.mp hg
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp only [blkOff_eq]; omega
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg; simp only [GateCode.shift, blkOff_eq]; omega
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨b', hb', hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨m', hm', hb'⟩ := List.mem_flatMap.mp hb'
          obtain ⟨r', _, rfl⟩ := List.mem_map.mp hm'
          obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb'
          have h3 := L.mGroupOff_mono n (show m0 ≤ r' + (m0 + 1) by omega)
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp only [blkOff_eq]; omega
          · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg; simp only [GateCode.shift, blkOff_eq]; omega
        · have hend := L.blkOff_end_le_stepOff_succ (t := t) (m := m)
            (by dsimp only [T₀] at *; omega) hj
          have htgt := L.suffix_targets_ge (by dsimp only [T₀] at *; omega) g hg
          dsimp only; omega)
    (fun b hb g hg u hu1 hu2 => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      dsimp only at hu1 hu2
      have hm := List.mem_range.mp hm; have hj := List.mem_range.mp hj
      have h1 : (j + 1) * L.blkW n m ≤ L.S n * L.blkW n m :=
        Nat.mul_le_mul_right _ (by dsimp only [S₀] at hj; omega)
      rw [Nat.add_mul, one_mul] at h1
      have h2 := L.mGroupOff_mono n (show m + 1 ≤ m0 by omega)
      rw [mGroupOff_succ] at h2
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨j', _, hg⟩ := List.mem_flatMap.mp hg
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have hi := List.mem_range.mp hi
          refine ⟨by simp only [blkOff_eq] at hu1 hu2 ⊢; omega, ?_⟩
          simp only [List.mem_singleton]
          simp only [xBufBase_eq, blkOff_eq, prepWidth_eq] at hu1 hu2 ⊢; omega
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
          refine ⟨by simp only [GateCode.shift, blkOff_eq] at hu1 hu2 ⊢; omega, ?_⟩
          intro hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
          simp only [blkOff_eq] at hu1 hu2 hv ⊢; omega
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨b', hb', hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨m', hm', hb'⟩ := List.mem_flatMap.mp hb'
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hm'
          have hr' := List.mem_range.mp hr'
          obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb'
          have h3 := L.mGroupOff_mono n (show m0 ≤ r' + (m0 + 1) by omega)
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
            have hi := List.mem_range.mp hi
            refine ⟨by simp only [blkOff_eq] at hu1 hu2 ⊢; omega, ?_⟩
            simp only [List.mem_singleton]
            simp only [T₀, xBufBase_eq, blkOff_eq, prepWidth_eq] at hr' hu1 hu2 ⊢; omega
          · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
            refine ⟨by simp only [GateCode.shift, blkOff_eq] at hu1 hu2 ⊢; omega, ?_⟩
            intro hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
            simp only [blkOff_eq] at hu1 hu2 hv ⊢; omega
        · exact L.suffix_ignores_internal (Nat.lt_succ_self t) (by omega)
            (by omega) hj g hg u hu1 hu2)
    (fun b hb => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact hAcc_ign m (by have := List.mem_range.mp hm; omega) j (List.mem_range.mp hj))
    yp
    (fun b hb i hi => by
      obtain ⟨m, _, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact hyp_after_xbuf i (by simp only [blkOff_eq] at hi; omega)) ?_
  intro y1 hy1
  have hpre_lt_m0 : ∀ b ∈ preBlks, b.2.1 < L.blkOff n t m0 0 := by
    intro b hb
    obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hm := List.mem_range.mp hm; have hj := List.mem_range.mp hj
    have h1 : (j + 1) * L.blkW n m ≤ L.S n * L.blkW n m :=
      Nat.mul_le_mul_right _ (by dsimp only [S₀] at hj; omega)
    rw [Nat.add_mul, one_mul] at h1
    have h2 := L.mGroupOff_mono n (show m + 1 ≤ m0 by omega)
    rw [mGroupOff_succ] at h2
    have hpos := L.blkW_pos n m
    simp only [blkOff_eq]; omega
  have hpre_ge_xbuf : ∀ b ∈ preBlks, L.prepBase n t + L.prepWidth n t ≤ b.2.1 := by
    intro b hb
    obtain ⟨m, _, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    simp only [blkOff_eq]; omega
  have hy1_zero : ∀ i : Fin N, L.blkOff n t m0 0 ≤ (i : ℕ) → y1 i = false := by
    intro i hi
    rw [hy1 i (fun b hb => by have := hpre_lt_m0 b hb; omega),
      hyp_after_xbuf i (by simp only [blkOff_eq] at hi; omega)]
  have hm0_end : L.blkOff n t m0 0 + S₀ * L.blkW n m0 ≤ N := by
    have h1 := L.mGroupOff_mono n (show m0 + 1 ≤ T₀ + 1 by omega)
    rw [mGroupOff_succ] at h1
    have h2 := L.stepOff_mono n (show t + 1 ≤ T₀ by omega)
    rw [stepOff_succ] at h2
    simp only [S₀, T₀, N, totalWidth_eq, ansWire_eq, outBase_eq, blkOff_eq, stepW_eq,
      prepBase_eq, allBlksW_eq] at *
    omega
  -- Peel active slice `actGates`!
  rw [measureProb_active_slice
    (by simp only [xBufBase_eq, blkOff_eq, prepWidth_eq]; omega)
    (L.le_blkW n m0) (L.blkW_pos n m0) hm0_end (L.blkGates n m0)
    ((ampAvgCircuit L.V L.c L.s L.qV T₀ m0).wellFormed m0)
    (postGates ++ L.suffix n (t + 1))
    (fun g hg => by
      have h1 := L.mGroupOff_mono n (show m0 + 1 ≤ T₀ + 1 by omega)
      rw [mGroupOff_succ] at h1
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨b', hb', hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨m', hm', hb'⟩ := List.mem_flatMap.mp hb'
        obtain ⟨r', _, rfl⟩ := List.mem_map.mp hm'
        obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb'
        have h2 := L.mGroupOff_mono n (show m0 + 1 ≤ r' + (m0 + 1) by omega)
        rw [mGroupOff_succ] at h2
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp only [S₀, blkOff_eq]; omega
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
          simp only [GateCode.shift, S₀, blkOff_eq]; omega
      · have htgt := L.suffix_targets_ge (by dsimp only [T₀] at *; omega) g hg
        rw [stepOff_succ] at htgt
        simp only [S₀, T₀, blkOff_eq, stepW_eq, prepBase_eq, allBlksW_eq] at *; omega)
    (fun j hj g hg u hu1 hu2 => by
      have h1 : (j + 1) * L.blkW n m0 ≤ L.S n * L.blkW n m0 :=
        Nat.mul_le_mul_right _ (by dsimp only [S₀] at hj; omega)
      rw [Nat.add_mul, one_mul] at h1
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨b', hb', hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨m', hm', hb'⟩ := List.mem_flatMap.mp hb'
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hm'
        have hr' := List.mem_range.mp hr'
        obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb'
        have h2 := L.mGroupOff_mono n (show m0 + 1 ≤ r' + (m0 + 1) by omega)
        rw [mGroupOff_succ] at h2
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have hi := List.mem_range.mp hi
          refine ⟨by simp only [blkOff_eq] at hu1 hu2 ⊢; omega, ?_⟩
          simp only [List.mem_singleton]
          simp only [T₀, xBufBase_eq, blkOff_eq, prepWidth_eq] at hr' hu1 hu2 ⊢; omega
        · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
          refine ⟨by simp only [GateCode.shift, blkOff_eq] at hu1 hu2 ⊢; omega, ?_⟩
          intro hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
          simp only [blkOff_eq] at hu1 hu2 hv ⊢; omega
      · exact L.suffix_ignores_internal (Nat.lt_succ_self t) (by omega)
          hm0_lt hj g hg u (by simpa [blkOff_eq] using hu1) (by simpa [blkOff_eq] using hu2))
    Acc (fun j hj => by simpa [blkOff_eq] using hAcc_ign m0 hm0_lt j hj) y1 hy1_zero]
  have hxIn_y1 : (List.ofFn fun i : Fin m0 => y1 ⟨L.xBufBase n t + i.1, hxbuf_lt_N i⟩) = xq := by
    rw [← hxbuf_eq]; congr 1; funext i
    refine hy1 ⟨L.xBufBase n t + i.1, hxbuf_lt_N i⟩ fun b hb => ?_
    have := hpre_ge_xbuf b hb; simp only [xBufBase_eq, prepWidth_eq] at *; omega
  have hp_eq : acceptProb (L.blkW n m0) (L.blkGates n m0)
      (List.ofFn fun i : Fin m0 => y1 ⟨L.xBufBase n t + i.1, hxbuf_lt_N i⟩) = p0 := by
    rw [hxIn_y1]; rfl
  refine Finset.sum_congr rfl fun z _ => ?_
  have hprob_eq : (bernoulliTuplePMF S₀
      (acceptProb (L.blkW n m0) (L.blkGates n m0)
        (List.ofFn fun i : Fin m0 => y1 ⟨L.xBufBase n t + i.1, hxbuf_lt_N i⟩))
      (acceptProb_mem_Icc_codes _ _ _).1
      (acceptProb_mem_Icc_codes _ _ _).2 z).toReal =
      (bernoulliTuplePMF S₀ p0 hp0.1 hp0.2 z).toReal := by
    rw [bernoulliTuplePMF_toReal_apply, bernoulliTuplePMF_toReal_apply, hp_eq]
  rw [hprob_eq]
  congr 1
  set y2 : Fin N → Bool := fun i =>
    if h : ∃ j : Fin S₀, (i : ℕ) = L.blkOff n t m0 0 + j.1 * L.blkW n m0 then
      z (Classical.choose h)
    else y1 i
  -- Finally peel `postBlks` (unused!)
  refine measureProb_unused_blocks postBlks (L.suffix n (t + 1)) Acc _
    (hblk_ord ((List.range (T₀ - m0)).map (· + (m0 + 1))) (by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun {a b} h => by omega))
    (fun a ha b hb => by
      obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, hm', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hm'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp hr'; simp only [xBufBase_eq, blkOff_eq, prepWidth_eq]; omega)
    (fun b hb => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact hblk_props _ (by have := List.mem_range.mp hr; omega) j (List.mem_range.mp hj))
    (fun b hb g hg => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have hend := L.blkOff_end_le_stepOff_succ (t := t) (m := r + (m0 + 1))
        (by have := List.mem_range.mp hr; dsimp only [T₀] at *; omega) (List.mem_range.mp hj)
      have htgt := L.suffix_targets_ge (by dsimp only [T₀] at *; omega) g hg
      dsimp only; omega)
    (fun b hb g hg u hu1 hu2 => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact L.suffix_ignores_internal (Nat.lt_succ_self t) (by omega)
        (by have := List.mem_range.mp hr; omega) (List.mem_range.mp hj) g hg u hu1 hu2)
    (fun b hb => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact hAcc_ign _ (by have := List.mem_range.mp hr; omega) j (List.mem_range.mp hj))
    y2
    (fun b hb i hi => by
      obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      have h2 := L.mGroupOff_mono n (show m0 + 1 ≤ r + (m0 + 1) by omega)
      rw [mGroupOff_succ] at h2
      dsimp only [y2]
      rw [dite_eq_right (by
        rintro ⟨j', hj'⟩
        have h3 : (j'.1 + 1) * L.blkW n m0 ≤ L.S n * L.blkW n m0 :=
          Nat.mul_le_mul_right _ (by dsimp only [S₀] at j'; omega)
        rw [Nat.add_mul, one_mul] at h3
        have hpos := L.blkW_pos n m0
        simp only [S₀, blkOff_eq] at *; omega)]
      exact hy1_zero i (by simp only [S₀, blkOff_eq] at *; omega)) ?_
  intro y3 hy3
  have hpost_gt : ∀ b ∈ postBlks, L.blkOff n t m0 0 + S₀ * L.blkW n m0 ≤ b.2.1 := by
    intro b hb
    obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    have h2 := L.mGroupOff_mono n (show m0 + 1 ≤ r + (m0 + 1) by omega)
    rw [mGroupOff_succ] at h2
    simp only [S₀, blkOff_eq]; omega
  have hpost_lt : ∀ b ∈ postBlks, b.2.1 < L.stepOff n (t + 1) := by
    intro b hb
    obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hend := L.blkOff_end_le_stepOff_succ (t := t) (m := r + (m0 + 1))
      (by have := List.mem_range.mp hr; dsimp only [T₀] at *; omega) (List.mem_range.mp hj)
    have hpos := L.blkW_pos n (r + (m0 + 1))
    dsimp only; omega
  have hy3_zero : ∀ i : Fin N, L.stepOff n (t + 1) ≤ (i : ℕ) → y3 i = false := by
    intro i hi
    rw [hy3 i (fun b hb => by have := hpost_lt b hb; omega)]
    dsimp only [y2]
    rw [dite_eq_right (by
      rintro ⟨j', hj'⟩
      have h3 : (j'.1 + 1) * L.blkW n m0 ≤ L.S n * L.blkW n m0 :=
        Nat.mul_le_mul_right _ (by dsimp only [S₀] at j'; omega)
      rw [Nat.add_mul, one_mul] at h3
      have h1 := L.mGroupOff_mono n (show m0 + 1 ≤ T₀ + 1 by omega)
      rw [mGroupOff_succ] at h1
      rw [stepOff_succ] at hi
      have hpos := L.blkW_pos n m0
      simp only [S₀, T₀, blkOff_eq, stepW_eq, prepBase_eq, allBlksW_eq] at *; omega)]
    exact hy1_zero i (by
      have h1 := L.mGroupOff_mono n (show m0 + 1 ≤ T₀ + 1 by omega)
      rw [mGroupOff_succ] at h1
      rw [stepOff_succ] at hi
      simp only [S₀, T₀, blkOff_eq, stepW_eq, prepBase_eq, allBlksW_eq] at *; omega)
  have hy3_hw : ∀ u ∈ L.histWires n t, readBit y3 u = readBit y u := by
    intro u hu
    have hlt := L.mem_histWires_lt hu
    have huN : u < N := by
      have := L.stepOff_mono n (show t ≤ T₀ by omega)
      simp only [T₀, N, totalWidth_eq, ansWire_eq, outBase_eq] at *; omega
    rw [readBit_of_lt _ huN,
      hy3 ⟨u, huN⟩ (fun b hb => by
        have := hpost_gt b hb; simp only [blkOff_eq, prepBase_eq] at *; omega)]
    dsimp only [y2]
    rw [dite_eq_right (by rintro ⟨j', hj'⟩; simp only [blkOff_eq, prepBase_eq] at *; omega),
      hy1 ⟨u, huN⟩ (fun b hb => by
        have := hpre_ge_xbuf b hb; simp only [prepBase_eq] at *; omega),
      ← readBit_of_lt yp huN, hyp_lt u (by simp only [prepBase_eq]; omega), hyc_lt u hlt]
  have hy3_coin : readBit y3 (L.coinWire n t) = coin := by
    rw [readBit_of_lt _ hcoinN,
      hy3 ⟨L.coinWire n t, hcoinN⟩ (fun b hb => by
        have := hpost_gt b hb; simp only [blkOff_eq, prepBase_eq, coinWire_eq] at *; omega)]
    dsimp only [y2]
    rw [dite_eq_right (by
      rintro ⟨j', hj'⟩; simp only [blkOff_eq, prepBase_eq, coinWire_eq] at *; omega),
      hy1 ⟨L.coinWire n t, hcoinN⟩ (fun b hb => by
        have := hpre_ge_xbuf b hb; simp only [prepBase_eq, coinWire_eq] at *; omega),
      ← readBit_of_lt yp hcoinN, hyp_coin]
  have h := hIH_next y3 hy3_zero hy3_hw hy3_coin
  rw [h]
  -- Show `y3` reads `z j` on block `(t, m0, j)` so `cnt` matches!
  have hy3_m0 (j : Fin S₀) : readBit y3 (L.blkOff n t m0 j.1) = z j := by
    have hltN : L.blkOff n t m0 j.1 < N := by
      have hpos := L.blkW_pos n m0
      have := (hblk_props m0 hm0_lt j.1 j.2).2.2.2.1; omega
    rw [readBit_of_lt _ hltN,
      hy3 ⟨L.blkOff n t m0 j.1, hltN⟩ (fun b hb => by
        have h1 := hpost_gt b hb
        have h3 : (j.1 + 1) * L.blkW n m0 ≤ S₀ * L.blkW n m0 :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h3
        have hpos := L.blkW_pos n m0
        simp only [blkOff_eq] at *; omega)]
    dsimp only [y2]
    have hex : ∃ j' : Fin S₀, L.blkOff n t m0 j.1 =
        L.blkOff n t m0 0 + j'.1 * L.blkW n m0 :=
      ⟨j, by simp only [blkOff_eq]; omega⟩
    rw [dite_eq_left hex]
    congr 1
    have hspec := Classical.choose_spec hex
    have hmul : (Classical.choose hex).1 * L.blkW n m0 = j.1 * L.blkW n m0 :=
      (Nat.add_left_cancel
        (by simpa only [blkOff_eq, Nat.zero_mul, Nat.add_zero] using hspec)).symm
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (L.blkW_pos n m0) hmul)
  have hcnt_eq :
      ((((List.range (T₀ + 1)).flatMap fun m =>
          (List.range S₀).map fun j => readBit y3 (L.blkOff n t m j)).drop
        (m0 * S₀)).take S₀).count true =
      (Finset.univ.filter fun j : Fin S₀ => z j = true).card := by
    rw [L.slice_outs_eq_ofFn hm0_lt y3]
    have hfn : (List.ofFn fun j : Fin S₀ => readBit y3 (L.blkOff n t m0 j.1)) = List.ofFn z := by
      congr 1; funext j; exact hy3_m0 j
    rw [hfn, List.count_eq_countP, List.countP_ofFn]
    simp
  dsimp only [st, req, T₀, S₀, m0, xq, precDen] at hst_s hact hlu hval hcnt_eq ⊢
  rw [replayStep_query_fresh_valid L.machine L.V (L.T n) hst_s hact hlu hval]
  dsimp only
  rw [show sampleCount (L.T n) = L.S n from (L.S_eq n).symm, hcnt_eq]

/-- **Exact backward-induction correspondence**: the acceptance probability of
`L.toUniformCircuitFamily`
on any input `x` equals the probability that `L.machine.runOracle (L.T x.length) x` outputs
`encBool true` against `memOracle (quantumSampler L.V L.c L.s L.qV (L.T x.length))`. -/
theorem acceptProb_toUniformCircuitFamily (x : List Bool) :
    L.toUniformCircuitFamily.acceptProb x =
      (((ProbOracleComp.runWith
          (memOracle (quantumSampler L.V L.c L.s L.qV (L.T x.length)))
          (L.machine.runOracle (L.T x.length) x) []).map Prod.fst) (encBool true)).toReal := by
  set n := x.length
  set N := L.totalWidth n
  set T₀ := L.T n
  set S₀ := L.S n
  set Acc : Finset (Fin N → Bool) :=
    Finset.univ.filter fun y : Fin N →
      Bool => y ⟨L.ansWire n, by simp only [N, totalWidth_eq]; omega⟩ = true
  have hans0 : 0 < L.ansWire n := by simp only [ansWire_eq]; omega
  have hansN : L.ansWire n < N := by simp only [N, totalWidth_eq]; omega
  have hswap : L.toUniformCircuitFamily.acceptProb x =
      measureProb (Circuit.eval (Circuit.ofCodes N (L.suffix n 0))
        (ket (inputState N x))) Acc := by
    change measureProb (Circuit.eval (Circuit.ofCodes N
      (L.simBodyGates n ++ swapCodes (L.ansWire n)))
      (ket (inputState N x))) (accepting N) = _
    rw [measureProb_swapCodes_accepting hans0 hansN, L.suffix_zero]
  rw [hswap]
  let E : Set (FiniteConfig k Bool Control Unit) := {cfg | cfg.tapes.output = encBool true}
  have hrun_eq :
      ((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
          (L.machine.runOracle T₀ x) []).map Prod.fst) (encBool true) =
        ((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
          (runFiniteOracle L.machine T₀ (FiniteConfig.init L.machine.initial x)) []).map
            Prod.fst).toOuterMeasure E := by
    rw [← runFiniteOracle_output_eq_runOracle, ProbOracleComp.runWith_map, PMF.map_comp]
    have hcomp : (Prod.fst ∘ Prod.map (fun cfg : FiniteConfig k Bool Control Unit =>
        cfg.tapes.output) (id : List (List Bool × List Bool) → _)) =
        (fun cfg => cfg.tapes.output) ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hrun_eq]
  have hAcc_ign : ∀ s < T₀, ∀ m < T₀ + 1, ∀ j < S₀, ∀ y₁ y₂ : Fin N → Bool,
      (∀ i : Fin N, ¬ (L.blkOff n s m j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < L.blkOff n s m j + L.blkW n m) →
        y₁ i = y₂ i) → (y₁ ∈ Acc ↔ y₂ ∈ Acc) := by
    intro s hs m hm j hj y₁ y₂ h
    have hend := L.blkOff_end_le_stepOff_succ (t := s) hm hj
    have hst := L.stepOff_mono n (show s + 1 ≤ T₀ by omega)
    have hans_ge : L.blkOff n s m j + L.blkW n m ≤ L.ansWire n := by
      simp only [T₀, ansWire_eq, outBase_eq] at *; omega
    have heq := h ⟨L.ansWire n, hansN⟩ (by dsimp only; omega)
    simp only [Acc, Finset.mem_filter, Finset.mem_univ, true_and, heq]
  have hind : ∀ (fuel : ℕ) (hfuel : fuel ≤ T₀) (y : Fin N → Bool),
      (∀ i : Fin N, L.stepOff n (T₀ - fuel) ≤ (i : ℕ) → y i = false) →
      let st := replayHistory L.machine L.V n T₀ (T₀ - fuel)
        ((L.histWires n (T₀ - fuel)).map (readBit y))
      measureProb (Circuit.eval (Circuit.ofCodes N (L.suffix n (T₀ - fuel))) (ket y)) Acc =
        (((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
          (runFiniteOracle L.machine fuel st.1) st.2).map Prod.fst).toOuterMeasure E).toReal := by
    intro fuel
    induction fuel with
    | zero =>
      intro _ y hy
      dsimp only
      simp only [Nat.sub_zero] at hy
      have hsufT : L.suffix n T₀ = L.outGates n := L.suffix_T n
      simp only [Nat.sub_zero, hsufT, runFiniteOracle_zero,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
      have hcl_out : IsClassical N (L.outGates n) :=
        isClassical_shiftedReversibleBlock (fun u hu => L.mem_histWires_lt hu)
          (by rw [L.length_histWires]; simp only [N, totalWidth_eq, ansWire_eq, outBase_eq]; omega)
      rw [Circuit.eval_ofCodes_ket hcl_out, measureProb_ket]
      have hout_bit := (readBit_classicalRun_shiftedReversibleBlock
        (srcs := L.histWires n T₀) (base := L.outBase n) (m_out := 1) (code := L.outCode n)
        (fun u hu => L.mem_histWires_lt hu)
        (by
          rw [L.length_histWires]
          simp only [T₀, N, totalWidth_eq, ansWire_eq, outBase_eq]; omega) y
        (fun i hi => hy i hi)).2.1 0 (by omega)
      have hlen_hw : ((L.histWires n T₀).map (readBit y)).length = L.histLen n T₀ := by
        rw [List.length_map, L.length_histWires]
      have heval : evalOutput ((L.histWires n T₀).map (readBit y)) (L.outCode n).1
          ((L.outCode n).2.getD 0 0) =
          decide ((replayHistory L.machine L.V n T₀ T₀
            ((L.histWires n T₀).map (readBit y))).1.tapes.output = encBool true) := by
        have h1 := Circuit.eval_ofList_eq_evalOutput (L.outCirc n)
          ((L.histWires n T₀).map (readBit y)) 0
        rw [List.take_append_of_le_length (by rw [hlen_hw]; rfl),
          List.take_of_length_le (by rw [hlen_hw]; rfl)] at h1
        simp only [Fin.val_zero] at h1
        rw [outCode_eq]
        rw [← h1, L.houtEval n _ 0, BitString.ofFn_ofList_eq_take,
          List.take_append_of_le_length (by rw [hlen_hw]; rfl),
          List.take_of_length_le (by rw [hlen_hw]; rfl)]
        rw [outAcceptFn_eq, show L.cM * (n + 1) ^ L.dM = T₀ from (L.T_eq n).symm]
        rfl
      have hans_eq : L.outBase n + ((L.histWires n T₀).length + (L.outCode n).1.length) + 1 + 0 =
          L.ansWire n := by
        rw [L.length_histWires]; simp only [T₀, ansWire_eq]; omega
      rw [hans_eq, heval] at hout_bit
      change readBit (classicalRun (L.outGates n) y) (L.ansWire n) = _ at hout_bit
      have hmem : classicalRun (L.outGates n) y ∈ Acc ↔
          (replayHistory L.machine L.V n T₀ T₀
            ((L.histWires n T₀).map (readBit y))).1 ∈ E := by
        simp only [Acc, Finset.mem_filter, Finset.mem_univ, true_and, E, Set.mem_ofPred_eq,
          ← readBit_fin (classicalRun (L.outGates n) y) ⟨L.ansWire n, hansN⟩, hout_bit,
          decide_eq_true_eq]
      by_cases hE : (replayHistory L.machine L.V n T₀ T₀
          ((L.histWires n T₀).map (readBit y))).1 ∈ E
      · rw [ite_eq_left (hmem.mpr hE), ite_eq_left hE]; simp
      · rw [ite_eq_right (mt hmem.mp hE), ite_eq_right hE]; simp
    | succ fuel ih =>
      intro hfuel y hy
      dsimp only
      set t := T₀ - (fuel + 1)
      have ht : t < T₀ := by omega
      have ht1 : T₀ - fuel = t + 1 := by omega
      set st := replayHistory L.machine L.V n T₀ t ((L.histWires n t).map (readBit y))
      rw [L.suffix_eq_cons ht, stepGates_eq, List.cons_append, List.cons_append, List.append_assoc]
      have hH_tgt : ∀ g ∈ L.stepPrepGates n t ++
          (((L.stepBlockSpecs n t).flatMap
            fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2) ++
          L.suffix n (t + 1)), L.coinWire n t + 1 ≤ g.2.1 := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · have := (wire_bounds_shiftedReversibleBlock g hg).1
          simp only [prepBase_eq, coinWire_eq] at *; omega
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
            obtain ⟨m, _, hb⟩ := List.mem_flatMap.mp hb
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
            rcases List.mem_append.mp hg with hg | hg
            · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
              simp only [blkOff_eq, prepBase_eq, coinWire_eq]; omega
            · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
              simp only [GateCode.shift, blkOff_eq, prepBase_eq, coinWire_eq]; omega
          · have := L.suffix_targets_ge (by omega) g hg
            rw [stepOff_succ] at this; simp only [coinWire_eq, stepW_eq] at *; omega
      have hcoinN : L.coinWire n t < N := by
        have h1 := L.stepOff_mono n (show t + 1 ≤ T₀ by omega)
        rw [stepOff_succ] at h1
        simp only [T₀, N, totalWidth_eq, ansWire_eq, outBase_eq, coinWire_eq, stepW_eq] at *
        omega
      rw [measureProb_hadamard_step hcoinN _ hH_tgt Acc y hy]
      -- Analyze each coin branch `coin ∈ {false, true}`
      have hbranch (coin : Bool) :
          let yc := if coin then Function.update y ⟨L.coinWire n t, hcoinN⟩ true else y
          measureProb (Circuit.eval (Circuit.ofCodes N (L.stepPrepGates n t ++
            (((L.stepBlockSpecs n t).flatMap
            fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2) ++
            L.suffix n (t + 1)))) (ket yc)) Acc =
          match st.1.tapes.state with
          | none =>
            (((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
              (runFiniteOracle L.machine fuel st.1) st.2).map Prod.fst).toOuterMeasure E).toReal
          | some control =>
            match L.machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
                st.1.answerSymbols coin with
            | .step action symbol move =>
              (((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
                (runFiniteOracle L.machine fuel (st.1.step action symbol move)) st.2).map
                  Prod.fst).toOuterMeasure E).toReal
            | .query () next =>
              (((memOracle (quantumSampler L.V L.c L.s L.qV T₀) ((), (st.1.channels ()).1)
                  st.2).bind fun rs =>
                  (ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
                  (runFiniteOracle L.machine fuel (st.1.receive () next rs.1)) rs.2).map
                    Prod.fst).toOuterMeasure E).toReal := by
        dsimp only
        set yc : Fin N → Bool := if coin then Function.update y ⟨L.coinWire n t, hcoinN⟩ true else y
        have hyc_lt : ∀ p < L.coinWire n t, readBit yc p = readBit y p := by
          intro p hp
          cases coin with
          | false => rfl
          | true =>
            by_cases hpN : p < N
            · rw [readBit_of_lt _ hpN, readBit_of_lt _ hpN]
              have hne : (⟨p, hpN⟩ : Fin N) ≠ ⟨L.coinWire n t, hcoinN⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp [yc, Function.update_of_ne hne]
            · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
        have hyc_coin : readBit yc (L.coinWire n t) = coin := by
          cases coin with
          | false => rw [readBit_of_lt _ hcoinN]; exact hy ⟨L.coinWire n t, hcoinN⟩ le_rfl
          | true => rw [readBit_of_lt _ hcoinN]; simp [yc]
        have hyc_zero : ∀ i : Fin N, L.prepBase n t ≤ (i : ℕ) → yc i = false := by
          intro i hi
          cases coin with
          | false => exact hy i (by simp only [prepBase_eq] at hi; omega)
          | true =>
            have hne : i ≠ ⟨L.coinWire n t, hcoinN⟩ := fun h => by
              have := congrArg Fin.val h; simp only [prepBase_eq, coinWire_eq] at *; omega
            simpa [yc, Function.update_of_ne hne] using
              hy i (by simp only [prepBase_eq] at hi; omega)
        have hst_yc : replayHistory L.machine L.V n T₀ t ((L.histWires n t).map (readBit yc)) =
          st := by
          congr 1; refine List.map_congr_left fun u hu => hyc_lt u (L.mem_histWires_lt hu)
        have hcl_prep : IsClassical N (L.stepPrepGates n t) :=
          isClassical_shiftedReversibleBlock
            (fun u hu => by
              rcases List.mem_append.mp hu with hu | hu
              · have := L.mem_histWires_lt hu; simp only [prepBase_eq]; omega
              · simp only [List.mem_singleton] at hu; subst hu
                simp only [coinWire_eq, prepBase_eq]; omega)
            (by
              rw [List.length_append, List.length_singleton, L.length_histWires]
              have h1 := L.stepOff_mono n (show t + 1 ≤ T₀ by omega)
              rw [stepOff_succ] at h1
              simp only [T₀, N, totalWidth_eq, ansWire_eq, outBase_eq, prepBase_eq,
                stepW_eq, prepWidth_eq] at *
              omega)
        rw [measureProb_classical_step (L.stepPrepGates n t) _ hcl_prep Acc yc]
        set yp := classicalRun (L.stepPrepGates n t) yc
        obtain ⟨hyp_lt, hyp_xbuf, hyp_zero⟩ := readBit_classicalRun_shiftedReversibleBlock
          (srcs := L.histWires n t ++ [L.coinWire n t]) (base := L.prepBase n t)
          (m_out := T₀) (code := L.prepCode n t)
          (fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · have := L.mem_histWires_lt hu; simp only [prepBase_eq]; omega
            · simp only [List.mem_singleton] at hu; subst hu
              simp only [coinWire_eq, prepBase_eq]; omega)
          (by
            rw [List.length_append, List.length_singleton, L.length_histWires]
            have h1 := L.stepOff_mono n (show t + 1 ≤ T₀ by omega)
            rw [stepOff_succ] at h1
            simp only [T₀, N, totalWidth_eq, ansWire_eq, outBase_eq, prepBase_eq,
              stepW_eq, prepWidth_eq] at *; omega)
          yc hyc_zero
        have hyp_eq : classicalRun (shiftedReversibleBlock (L.histWires n t ++ [L.coinWire n t])
            (L.prepBase n t) T₀ (L.prepCode n t)) yc = yp := rfl
        rw [hyp_eq] at hyp_lt hyp_xbuf hyp_zero
        have hyp_hw : (L.histWires n t).map (readBit yp) = (L.histWires n t).map (readBit y) := by
          refine List.map_congr_left fun u hu => ?_
          rw [hyp_lt u (by have := L.mem_histWires_lt hu; simp only [prepBase_eq]; omega),
            hyc_lt u (L.mem_histWires_lt hu)]
        have hyp_coin : readBit yp (L.coinWire n t) = coin := by
          rw [hyp_lt _ (by simp only [coinWire_eq, prepBase_eq]; omega), hyc_coin]
        have hyp_after_xbuf : ∀ i : Fin N, L.prepBase n t + L.prepWidth n t ≤ (i : ℕ) →
            yp i = false := by
          intro i hi
          rw [← readBit_fin yp i]
          refine hyp_zero i.1 ?_
          rw [List.length_append, List.length_singleton, L.length_histWires]
          simp only [prepWidth_eq] at hi; omega
        -- Shared block properties for `stepBlockSpecs n t`
        have hblk_ord : ∀ (ms : List ℕ), ms.Pairwise (· < ·) →
            (ms.flatMap fun m => (List.range S₀).map fun j =>
              (m, L.blkOff n t m j, L.blkW n m, L.blkGates n m)).Pairwise
              fun a b => a.2.1 + a.2.2.1 ≤ b.2.1 := by
          intro ms hms
          induction ms with
          | nil => simp
          | cons m ms' ih =>
            obtain ⟨hm_lt, hms'_pw⟩ := List.pairwise_cons.mp hms
            rw [List.flatMap_cons, List.pairwise_append]
            refine ⟨?_, ih hms'_pw, ?_⟩
            · rw [List.pairwise_map]
              exact List.pairwise_lt_range.imp fun {j₁ j₂} hj => by
                have h1 : (j₁ + 1) * L.blkW n m ≤ j₂ * L.blkW n m :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; simp only [blkOff_eq]; omega
            · intro a ha b hb
              obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp ha
              obtain ⟨m₂, hm₂, hb⟩ := List.mem_flatMap.mp hb
              obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hb
              have hj₁ := List.mem_range.mp hj₁
              have hlt := hm_lt m₂ hm₂
              have h1 : (j₁ + 1) * L.blkW n m ≤ S₀ * L.blkW n m :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 := L.mGroupOff_mono n (show m + 1 ≤ m₂ by omega)
              rw [mGroupOff_succ] at h2
              simp only [S₀, blkOff_eq] at h1 ⊢; omega
        have hblk_props : ∀ m < T₀ + 1, ∀ j < S₀,
            L.xBufBase n t + m ≤ L.blkOff n t m j ∧ m ≤ L.blkW n m ∧ 0 < L.blkW n m ∧
              L.blkOff n t m j + L.blkW n m ≤ N ∧
              ∀ g ∈ L.blkGates n m, GateCode.WellFormed (L.blkW n m) g := by
          intro m hm j hj
          have hend := L.blkOff_end_le_stepOff_succ (t := t) hm hj
          have hst := L.stepOff_mono n (show t + 1 ≤ T₀ by omega)
          refine ⟨by simp only [xBufBase_eq, blkOff_eq, prepWidth_eq]; omega,
            L.le_blkW n m, L.blkW_pos n m,
            by simp only [T₀, N, totalWidth_eq, ansWire_eq, outBase_eq] at *; omega,
            (ampAvgCircuit L.V L.c L.s L.qV T₀ m).wellFormed m⟩
        -- Helper: for any state `z` agreeing with `yp` on `< prepBase n t + prepWidth n t` and
        -- zero at `≥ stepOff n (t + 1)`, the IH evaluates `L.suffix n (t + 1)` cleanly!
        have hIH_next : ∀ (z : Fin N → Bool),
            (∀ i : Fin N, L.stepOff n (t + 1) ≤ (i : ℕ) → z i = false) →
            (∀ u ∈ L.histWires n t, readBit z u = readBit y u) →
            readBit z (L.coinWire n t) = coin →
            let st1 := replayStep L.machine L.V T₀ st
              (coin, (List.range (T₀ + 1)).flatMap fun m =>
                (List.range S₀).map fun j => readBit z (L.blkOff n t m j))
            measureProb (Circuit.eval (Circuit.ofCodes N (L.suffix n (t + 1))) (ket z)) Acc =
              (((ProbOracleComp.runWith (memOracle (quantumSampler L.V L.c L.s L.qV T₀))
                (runFiniteOracle L.machine fuel st1.1) st1.2).map Prod.fst).toOuterMeasure
                E).toReal := by
          intro z hz0 hzhw hzc
          have h1 := ih (by omega) z (by simpa [ht1] using hz0)
          simp only [ht1] at h1
          rw [L.replayHistory_succ_histWires n t z] at h1
          have hzhw_eq : (L.histWires n t).map (readBit z) = (L.histWires n t).map (readBit y) :=
            List.map_congr_left hzhw
          simpa only [hzhw_eq, hzc, st] using h1
        -- Helper to collapse any unused sublist `ms` of `[0..T₀]` blocks before `Rest`
        have hunused_all (val : ℝ)
            (hval : ∀ z : Fin N → Bool,
              (∀ i : Fin N, L.stepOff n (t + 1) ≤ (i : ℕ) → z i = false) →
              (∀ u ∈ L.histWires n t, readBit z u = readBit y u) →
              readBit z (L.coinWire n t) = coin →
              measureProb (Circuit.eval (Circuit.ofCodes N (L.suffix n (t + 1))) (ket z)) Acc =
                val) :
            measureProb (Circuit.eval (Circuit.ofCodes N
              ((L.stepBlockSpecs n t).flatMap
                (fun b => qBlockGates (L.xBufBase n t) b.1 b.2.1 b.2.2.2) ++
                L.suffix n (t + 1))) (ket yp)) Acc = val := by
          refine measureProb_unused_blocks (L.stepBlockSpecs n t) (L.suffix n (t + 1)) Acc val
            (hblk_ord (List.range (T₀ + 1)) List.pairwise_lt_range)
            (fun a ha b hb => by
              obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
              obtain ⟨m', hm', hb⟩ := List.mem_flatMap.mp hb
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
              have := List.mem_range.mp hm'
              simp only [xBufBase_eq, blkOff_eq, prepWidth_eq]; omega)
            (fun b hb => by
              obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
              exact hblk_props m (List.mem_range.mp hm) j (List.mem_range.mp hj))
            (fun b hb g hg => by
              obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
              have hend := L.blkOff_end_le_stepOff_succ (t := t) (List.mem_range.mp hm)
                (List.mem_range.mp hj)
              have htgt := L.suffix_targets_ge (by omega) g hg
              dsimp only; omega)
            (fun b hb g hg u hu1 hu2 => by
              obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
              exact L.suffix_ignores_internal (Nat.lt_succ_self t) (by omega)
                (List.mem_range.mp hm) (List.mem_range.mp hj) g hg u hu1 hu2)
            (fun b hb => by
              obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
              exact hAcc_ign t ht m (List.mem_range.mp hm) j (List.mem_range.mp hj))
            yp
            (fun b hb i hi => by
              obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
              exact hyp_after_xbuf i (by simp only [blkOff_eq] at hi; omega))
            (fun z hz => by
              have hnot_blk : ∀ p < L.prepBase n t + L.prepWidth n t,
                  ∀ b ∈ L.stepBlockSpecs n t, p ≠ b.2.1 := by
                intro p hp b hb
                obtain ⟨m, _, hb⟩ := List.mem_flatMap.mp hb
                obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
                simp only [blkOff_eq]; omega
              have hnot_blk_hi : ∀ p, L.stepOff n (t + 1) ≤ p →
                  ∀ b ∈ L.stepBlockSpecs n t, p ≠ b.2.1 := by
                intro p hp b hb
                obtain ⟨m, hm, hb⟩ := List.mem_flatMap.mp hb
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
                have hend := L.blkOff_end_le_stepOff_succ (t := t) (List.mem_range.mp hm)
                  (List.mem_range.mp hj)
                have hpos := L.blkW_pos n m
                dsimp only; omega
              refine hval z
                (fun i hi => by
                  rw [hz i (hnot_blk_hi i.1 hi), hyp_after_xbuf i (by
                    rw [stepOff_succ] at hi; simp only [stepW_eq, prepBase_eq] at *; omega)])
                (fun u hu => by
                  have hlt := L.mem_histWires_lt hu
                  have huN : u < N := by
                    have := L.stepOff_mono n (show t ≤ T₀ by omega)
                    simp only [T₀, N, totalWidth_eq, ansWire_eq, outBase_eq] at *; omega
                  rw [readBit_of_lt _ huN,
                    hz ⟨u, huN⟩ (hnot_blk u (by simp only [prepBase_eq]; omega)),
                    ← readBit_of_lt yp huN, hyp_lt u (by simp only [prepBase_eq]; omega),
                    hyc_lt u hlt])
                (by
                  rw [readBit_of_lt _ hcoinN,
                    hz ⟨L.coinWire n t, hcoinN⟩
                      (hnot_blk _ (by simp only [coinWire_eq, prepBase_eq]; omega)),
                    ← readBit_of_lt yp hcoinN, hyp_coin]))
        -- Now split on `st.1.tapes.state` and `L.machine.tr ... coin`
        cases hst_s : st.1.tapes.state with
        | none =>
          dsimp only
          refine hunused_all _ fun z hz0 hzhw hzc => ?_
          have h := hIH_next z hz0 hzhw hzc
          rw [replayStep_none L.machine L.V T₀ hst_s] at h
          exact h
        | some control =>
          dsimp only
          cases hact : L.machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
              st.1.answerSymbols coin with
          | step action symbol move =>
            dsimp only
            refine hunused_all _ fun z hz0 hzhw hzc => ?_
            have h := hIH_next z hz0 hzhw hzc
            rw [replayStep_step L.machine L.V T₀ hst_s hact] at h
            exact h
          | query op next =>
            cases op
            dsimp only
            set req := (st.1.channels ()).1
            cases hlu : st.2.lookup req with
            | some r =>
              have hmem_eval : memOracle (quantumSampler L.V L.c L.s L.qV T₀) ((), req) st.2 =
                  PMF.pure (r, st.2) := memOracle_of_lookup_some _ hlu
              rw [hmem_eval, PMF.pure_bind]
              refine hunused_all _ fun z hz0 hzhw hzc => ?_
              have h := hIH_next z hz0 hzhw hzc
              rw [replayStep_query_cached L.machine L.V T₀ hst_s hact hlu] at h
              exact h
            | none =>
              have hmem_eval : memOracle (quantumSampler L.V L.c L.s L.qV T₀) ((), req) st.2 =
                  (quantumSampler L.V L.c L.s L.qV T₀ req).map fun r => (r, (req, r) :: st.2) :=
                memOracle_of_lookup_none _ hlu
              rw [hmem_eval, PMF.bind_map]
              simp only [Function.comp_def]
              by_cases hval : isValidApproxQuery req = true
              · exact L.step_fresh_valid_query n t fuel ht Acc E (hAcc_ign t ht) y yc yp coin
                  hcoinN hyc_lt hyc_coin hst_yc hyp_lt hyp_xbuf hyp_after_xbuf hblk_ord hblk_props
                  hIH_next hst_s hact hlu hval
              · -- Invalid fresh query: reply is `[]`, `quantumSampler` is `PMF.pure []`
                have hqs : quantumSampler L.V L.c L.s L.qV T₀ req = PMF.pure [] :=
                  quantumSampler_of_not_valid L.V L.c L.s L.qV T₀ hval
                rw [hqs, PMF.pure_bind]
                refine hunused_all _ fun z hz0 hzhw hzc => ?_
                have h := hIH_next z hz0 hzhw hzc
                rw [replayStep_query_fresh_invalid L.machine L.V T₀ hst_s hact hlu
                  (Bool.eq_false_iff.mpr hval)] at h
                exact h
      -- Assemble coin average `(1/2) * false + (1/2) * true` and match `runFiniteOracle`
      have hF := hbranch false
      have hT := hbranch true
      simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
      rw [hF, hT, runWith_runFiniteOracle_succ]
      cases hst_s : st.1.tapes.state with
      | none =>
        dsimp only
        ring
      | some control =>
        dsimp only
        conv_rhs =>
          simp only [PMF.map_bind, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool,
            PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top (by simp)
            (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)))
          (ENNReal.mul_ne_top (by simp)
            (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _))),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
          one_div, add_comm]
        congr 1
        · congr 1
          cases L.machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
              st.1.answerSymbols true with
          | step _ _ _ => rfl
          | query op next => cases op; simp only [PMF.map_bind]
        · congr 1
          cases L.machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
              st.1.answerSymbols false with
          | step _ _ _ => rfl
          | query op next => cases op; simp only [PMF.map_bind]
  have h0 := hind T₀ le_rfl (inputState N x) (fun i hi => by
    have hn_le : x.length ≤ (i : ℕ) := by simp only [stepOff_eq, n] at *; omega
    rw [← readBit_fin (inputState N x) i]
    exact readBit_inputState_of_le hn_le)
  simp only [Nat.sub_self] at h0
  have hinit_eq : replayHistory L.machine L.V n T₀ 0
      ((L.histWires n 0).map (readBit (inputState N x))) =
      (FiniteConfig.init L.machine.initial x, []) := by
    have hhw0 : ((L.histWires n 0).map (readBit (inputState N x))).take n = x := by
      have hlen : ((List.range n).map (readBit (inputState N x))).length = n := by simp
      simp only [histWires_eq, List.range_zero, List.flatMap_nil, List.append_nil,
        List.take_of_length_le hlen.le]
      refine List.ext_getElem (by simp [n]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [readBit_inputState (by have := L.toUniformCircuitFamily.le_width n; exact this),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [replayHistory_zero, hhw0]
  rw [hinit_eq] at h0
  exact h0

end SimLayout

end OracleSimProof

/-! ### Part 4: Theorem 1 reverse inclusion (`BPP^A ⊆ BQP`) and full equality -/

section Theorem1Main

/-- **Theorem 1 (reverse inclusion, `BPP^A ⊆ BQP`)**: for every `#BQP` verifier family `V` with
inverse-polynomial gap `(c, s)`, every promise problem in `PromiseBPPWithOracle` relative to
`ValidSharpBQPApprox V c s` belongs to `PromiseBQP`. -/
theorem theorem1_BPP_oracle_subset_BQP {α : Type} {enc : α ↪ List Bool}
    (V : UniformVerifierFamily) {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s) :
    PromiseBPPWithOracle enc encApproxQuery (ValidSharpBQPApprox V c s) ⊆ PromiseBQP enc := by
  intro Q hQ
  rw [mem_PromiseBPPWithOracle] at hQ
  obtain ⟨M, hPPT, hacc⟩ := hQ
  obtain ⟨_, k, Control, hFinCtrl, machine, cM, dM, hrun⟩ := hPPT
  obtain ⟨qV, hqV⟩ := hgap.exists_gap
  let Tfn : ℕ → ℕ := fun n => cM * (n + 1) ^ dM
  let histLenFn : ℕ × ℕ → ℕ := fun p => p.1 + p.2 * (1 + (Tfn p.1 + 1) * sampleCount (Tfn p.1))
  have hT_poly : ComputableInPolyTime Tfn encUnary encUnary := by dsimp only [Tfn]; fun_prop
  have hprep_n : ComputableInPolyTime (fun p : ℕ × ℕ => histLenFn p + 1)
      (encPair encUnary encUnary) encUnary := by
    have hsc : ComputableInPolyTime (fun p : ℕ × ℕ => sampleCount (Tfn p.1))
        (encPair encUnary encUnary) encUnary :=
      computableInPolyTime_sampleCount.comp (hT_poly.comp (by fun_prop))
    dsimp only [histLenFn]; fun_prop
  have hprep_m : ComputableInPolyTime (fun p : ℕ × ℕ => Tfn p.1)
      (encPair encUnary encUnary) encUnary := hT_poly.comp (by fun_prop)
  obtain ⟨prepCirc, hprepCode, hprepEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily hprep_n hprep_m
      (computableInPolyTime_prepXBufFn machine V cM dM)
  have hout_n : ComputableInPolyTime (fun n : ℕ => histLenFn (n, Tfn n)) encUnary encUnary := by
    have hsc : ComputableInPolyTime (fun n : ℕ => sampleCount (Tfn n)) encUnary encUnary :=
      computableInPolyTime_sampleCount.comp hT_poly
    dsimp only [histLenFn]; fun_prop
  obtain ⟨outCirc, houtCode, houtEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily hout_n (ComputableInPolyTime.const 1)
      (computableInPolyTime_outAcceptFn machine V cM dM)
  let L : SimLayout k Control :=
    { machine := machine
      cM := cM
      dM := dM
      V := V
      c := c
      s := s
      qV := qV
      hgap := hgap
      prepCirc := prepCirc
      hprepCode := hprepCode
      hprepEval := hprepEval
      outCirc := outCirc
      houtCode := houtCode
      houtEval := houtEval }
  refine mem_PromiseBQP_of_constant_gap L.toUniformCircuitFamily (c := 7 / 12) (s := 5 / 12)
    (by norm_num) (by norm_num) (by norm_num) fun a => ⟨?_, ?_⟩
  · intro ha
    rw [L.acceptProb_toUniformCircuitFamily (enc a)]
    set T := L.T (enc a).length
    have hdet : ∀ O : Unit × List Bool → List Bool,
        AdmissibleOracle encApproxQuery (ValidSharpBQPApprox V c s) O →
        (2 / 3 : ℝ) ≤ (((ProbOracleComp.runWith (detWordOracle O)
          (machine.runOracle T (enc a)) ()).map Prod.fst) (encBool true)).toReal := by
      intro O hO
      have h1 := (hacc O hO).1 a ha
      rw [evalWordOracleComp_eq] at h1
      have hEq := hrun a Unit (detWordOracle O) ()
      have hmap : ((ProbOracleComp.runWith (detWordOracle O) (encBool <$> M a) ()).map Prod.fst)
          (encBool true) =
          ((ProbOracleComp.runWith (detWordOracle O) (M a) ()).map Prod.fst) true := by
        rw [ProbOracleComp.runWith_map, PMF.map_comp]
        have hc : Prod.fst ∘ Prod.map encBool (id : Unit → Unit) = encBool ∘ Prod.fst := rfl
        rw [hc, ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp [encBool_apply]
      have hdet_eq : detWordOracle O = fun q => StateT.pure (O q) := detWordOracle_eq O
      have hTeq : T = cM * ((enc a).length + 1) ^ dM := rfl
      rw [hTeq, ← hEq, hmap, hdet_eq]
      exact h1
    have hbound := prob_memOracle_ge_of_admissible machine V hgap
      (quantumSampler V c s qV T) (δ := 1 / (12 * ((T : ℝ) + 1))) (by positivity)
      (fun req hreq => quantumSampler_valid_prob_ge V hgap hqV T req hreq)
      (enc a) (encBool true) (by norm_num) hdet
    have hTfrac : (T : ℝ) * (1 / (12 * ((T : ℝ) + 1))) ≤ 1 / 12 := by
      have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · intro ha
    rw [L.acceptProb_toUniformCircuitFamily (enc a)]
    set T := L.T (enc a).length
    have hdet : ∀ O : Unit × List Bool → List Bool,
        AdmissibleOracle encApproxQuery (ValidSharpBQPApprox V c s) O →
        (2 / 3 : ℝ) ≤ (((ProbOracleComp.runWith (detWordOracle O)
          (machine.runOracle T (enc a)) ()).map Prod.fst) (encBool false)).toReal := by
      intro O hO
      have h1 := (hacc O hO).2 a ha
      rw [evalWordOracleComp_eq] at h1
      have hEq := hrun a Unit (detWordOracle O) ()
      have hmap : ((ProbOracleComp.runWith (detWordOracle O) (encBool <$> M a) ()).map Prod.fst)
          (encBool false) =
          ((ProbOracleComp.runWith (detWordOracle O) (M a) ()).map Prod.fst) false := by
        rw [ProbOracleComp.runWith_map, PMF.map_comp]
        have hc : Prod.fst ∘ Prod.map encBool (id : Unit → Unit) = encBool ∘ Prod.fst := rfl
        rw [hc, ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp [encBool_apply]
      have hdet_eq : detWordOracle O = fun q => StateT.pure (O q) := detWordOracle_eq O
      have hTeq : T = cM * ((enc a).length + 1) ^ dM := rfl
      rw [hTeq, ← hEq, hmap, hdet_eq]
      exact h1
    have hbound := prob_memOracle_ge_of_admissible machine V hgap
      (quantumSampler V c s qV T) (δ := 1 / (12 * ((T : ℝ) + 1))) (by positivity)
      (fun req hreq => quantumSampler_valid_prob_ge V hgap hqV T req hreq)
      (enc a) (encBool false) (by norm_num) hdet
    have hTfrac : (T : ℝ) * (1 / (12 * ((T : ℝ) + 1))) ≤ 1 / 12 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hfalse_ge : (7 / 12 : ℝ) ≤
        (((ProbOracleComp.runWith (memOracle (quantumSampler V c s qV T))
          (machine.runOracle T (enc a)) []).map Prod.fst) (encBool false)).toReal := by linarith
    set μ := (ProbOracleComp.runWith (memOracle (quantumSampler V c s qV T))
      (machine.runOracle T (enc a)) []).map Prod.fst
    have hne : encBool true ≠ encBool false := fun h => by
      have := encBool.injective h; simp at this
    have hpair_le : μ (encBool true) + μ (encBool false) ≤ 1 := by
      have hsub : μ (encBool true) + μ (encBool false) =
          μ.toOuterMeasure ({encBool true, encBool false} : Set (List Bool)) := by
        rw [PMF.toOuterMeasure_apply]
        have hfin : ({encBool true, encBool false} : Set (List Bool)).indicator μ =
            fun w => if w = encBool true then μ (encBool true)
              else if w = encBool false then μ (encBool false) else 0 := by
          funext w
          by_cases h1 : w = encBool true
          · rw [Set.indicator_of_mem (Set.mem_insert_iff.mpr (Or.inl h1)), ite_eq_left h1, h1]
          · by_cases h2 : w = encBool false
            · rw [Set.indicator_of_mem (Set.mem_insert_iff.mpr (Or.inr h2)), ite_eq_right h1,
                ite_eq_left h2, h2]
            · rw [Set.indicator_of_notMem (by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨h1, h2⟩),
                ite_eq_right h1, ite_eq_right h2]
        rw [hfin]
        calc μ (encBool true) + μ (encBool false)
            = ∑ w ∈ ({encBool true, encBool false} : Finset (List Bool)),
                (if w = encBool true then μ (encBool true)
                 else if w = encBool false then μ (encBool false) else 0) := by
              rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
          _ = _ := (tsum_eq_sum fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
              rw [ite_eq_right hw.1, ite_eq_right hw.2]).symm
      rw [hsub]
      calc μ.toOuterMeasure {encBool true, encBool false}
          ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]
    have hreal_le : (μ (encBool true)).toReal + (μ (encBool false)).toReal ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hpair_le
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h1
      exact h1
    linarith

/-- **Theorem 1 (`thm:main-1`, `main.tex:202-204`)**: `BQP` equals the union of `BPP^A` over all
additive-error `#BQP` approximation oracles with inverse-polynomial gap `(c, s)` and normalization
`u(n) = 2^{w_r(n)}`. -/
theorem theorem1_BQP_eq_BPP_sharpBQP_oracle {α : Type} (enc : α ↪ List Bool) :
    PromiseBQP enc =
      ⋃ (V : UniformVerifierFamily) (c : ℕ → ℚ) (s : ℕ → ℚ) (_ : HasInversePolyGap c s),
        PromiseBPPWithOracle enc encApproxQuery (ValidSharpBQPApprox V c s) := by
  refine Set.Subset.antisymm theorem1_BQP_subset_BPP_oracle ?_
  intro Q hQ
  simp only [Set.mem_iUnion] at hQ
  obtain ⟨V, c, s, hgap, hQB⟩ := hQ
  exact theorem1_BPP_oracle_subset_BQP V hgap hQB

end Theorem1Main

end Papers.arxiv_2411_02602
