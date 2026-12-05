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

public import Papers.arxiv_2411_00946.Operators

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Properties of the `BQ`-Operator

Formalization of Section 3.2 (`lem:prop_ampl`, `prop:prop_BQ` (i)–(iii), and its corollaries) from
`arXiv:2411.00946`.

## Main results

* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.ofUniformCircuitFamily`,
  `.toUniformCircuitFamily`: exact equivalence between `UniformCircuitFamily` and oracle-free,
  proof-free `UniformDualOracleCircuit`.
* `Papers.arxiv_2411_00946.BQOp_PromiseP`: `BQ · PromiseP = PromiseBQP`.
* `Papers.arxiv_2411_00946.BQOpWithOracle_amplification_aux`, `.BQOp_amplification`:
  probability amplification (`lem:prop_ampl`) via `UniformDualOracleCircuit.parallel` and
  `Cslib.sum_prod_le_of_card_filter_le`.
* `Papers.arxiv_2411_00946.BQOp_mono`, `.BPOp_subset_BQOp`, `.BQOp_BQOp` (`prop:prop_BQ`
  (i)–(iii)).
* `Papers.arxiv_2411_00946.BQOp_PromiseBQP`, `.BQOp_PromiseP_eq_BQOp_PromiseBPP`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Auxiliary `PMF.toOuterMeasure` Lemmas -/

/-- Every event has `toOuterMeasure` probability at most `1` under a `PMF`. -/
theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact tsum_le_tsum (fun a => Set.indicator_le_self s p a)

/-- Every event has finite `toOuterMeasure` under a `PMF`. -/
theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one p s)

/-- Complement probability formula for `PMF.toOuterMeasure` in `ℝ`. -/
theorem pmf_toOuterMeasure_compl_toReal {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure sᶜ).toReal = 1 - (p.toOuterMeasure s).toReal := by
  have hadd : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hfun : (fun a => s.indicator p a + sᶜ.indicator p a) = fun a => p a := by
      funext a
      by_cases h : a ∈ s <;> simp [Set.indicator, h]
    rw [hfun, p.tsum_coe]
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top p s) (pmf_toOuterMeasure_ne_top p sᶜ),
    ENNReal.toReal_one] at hreal
  linarith

/-- Extracting chunk `i` of length `m` from the concatenation of `K` blocks of length `m`. -/
private theorem drop_take_flatMap_finRange {K m : ℕ} (v : Fin K → Fin m → Bool) (i : Fin K) :
    (((List.finRange K).flatMap fun j => List.ofFn (v j)).drop (i.1 * m)).take m =
      List.ofFn (v i) := by
  have hfr : List.finRange K =
      (List.finRange K).take i.1 ++ i :: (List.finRange K).drop (i.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop i.1 (List.finRange K)]
    congr 1; rw [List.drop_eq_getElem_cons (by simp)]; simp
  have hsplit : ((List.finRange K).flatMap fun j => List.ofFn (v j)) =
      ((List.finRange K).take i.1).flatMap (fun j => List.ofFn (v j)) ++
        List.ofFn (v i) ++
        ((List.finRange K).drop (i.1 + 1)).flatMap (fun j => List.ofFn (v j)) := by
    conv_lhs => rw [hfr]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hpre : (((List.finRange K).take i.1).flatMap fun j => List.ofFn (v j)).length = i.1 * m := by
    simp [List.length_flatMap]
  rw [hsplit, List.append_assoc, List.drop_append, hpre, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le hpre.le, List.nil_append,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

/-- Helper: cardinality of a filtered `Fin L` equals that of a filtered `Fin K` under length
equality `L = K` and pointwise predicate equivalence. -/
private theorem card_filter_fin_eq {L K : ℕ} (hLK : L = K) {P : Fin L → Prop} {Q : Fin K → Prop}
    [DecidablePred P] [DecidablePred Q]
    (heq : ∀ i : Fin K, P (i.cast hLK.symm) ↔ Q i) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  subst hLK
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact heq i

/-! ### Exact Bridge Between `UniformCircuitFamily` and `UniformDualOracleCircuit` -/

/-- Lift an oracle-free `UniformCircuitFamily` to a `UniformDualOracleCircuit` outputting
qubit 0. -/
def UniformDualOracleCircuit.ofUniformCircuitFamily (F : UniformCircuitFamily) :
    UniformDualOracleCircuit where
  width := F.width
  outStart _ := 0
  outLen _ := 1
  gates n := (F.gates n).map DualOracleGateCode.elem
  computableInPolyTime_width := F.computableInPolyTime_width
  computableInPolyTime_outStart := ComputableInPolyTime.const 0
  computableInPolyTime_outLen := ComputableInPolyTime.const 1
  computableInPolyTime_gates :=
    (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
      F.computableInPolyTime_gates
  le_width := F.le_width
  out_le_width n := by have := F.width_pos n; omega
  width_pos := F.width_pos
  wellFormed n c hc := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact F.wellFormed n g hg

theorem UniformDualOracleCircuit.isOracleFree_ofUniformCircuitFamily (F : UniformCircuitFamily) :
    (UniformDualOracleCircuit.ofUniformCircuitFamily F).IsOracleFree := fun n => by
  rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
  intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp

theorem UniformDualOracleCircuit.isProofFree_ofUniformCircuitFamily (F : UniformCircuitFamily) :
    (UniformDualOracleCircuit.ofUniformCircuitFamily F).IsProofFree := fun n => by
  rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
  intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp

theorem UniformDualOracleCircuit.acceptProb_ofUniformCircuitFamily (F : UniformCircuitFamily)
    (O : Set (List Bool)) (y x : List Bool) :
    (UniformDualOracleCircuit.ofUniformCircuitFamily F).acceptProb O y x = F.acceptProb x := by
  simp [UniformDualOracleCircuit.acceptProb_eq_measureProb,
    UniformDualOracleCircuit.runState_eq_run,
    UniformDualOracleCircuit.ofUniformCircuitFamily, DualOracleGateCode.toCircuit_map_elem,
    UniformCircuitFamily.acceptProb, Cslib.Quantum.acceptProb, accepting]

/-- Extract the underlying `GateCode` from an elementary `DualOracleGateCode`. -/
private def unElemGate (c : DualOracleGateCode) : GateCode :=
  let t := DualOracleGateCode.toTupleEquiv c
  (t.2.1, t.2.2.1, t.2.2.2)

private theorem unElemGate_elem (g : GateCode) : unElemGate (.elem g) = g := by
  rcases g with ⟨b, t, cs⟩
  rfl

private theorem computableInPolyTime_unElemGate :
    ComputableInPolyTime unElemGate DualOracleGateCode.enc encGateCode := by
  have htup : ComputableInPolyTime DualOracleGateCode.toTupleEquiv DualOracleGateCode.enc
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd _ _).comp htup

/-- Convert an oracle-free, proof-free `UniformDualOracleCircuit` (with `outLen > 0`) into a
`UniformCircuitFamily` by swapping qubit `outStart n` into qubit `0`. -/
def UniformDualOracleCircuit.toUniformCircuitFamily (F : UniformDualOracleCircuit)
    (hO : F.IsOracleFree) (hP : F.IsProofFree) (hout : ∀ n, 0 < F.outLen n) :
    UniformCircuitFamily where
  width := F.width
  gates n := (F.gates n).map unElemGate ++
    if F.outStart n = 0 then [] else GateCode.swapCodes (F.outStart n)
  computableInPolyTime_width := F.computableInPolyTime_width
  computableInPolyTime_gates := by
    have hmap : ComputableInPolyTime (fun n => (F.gates n).map unElemGate)
        encUnary (encList encGateCode) :=
      (ComputableInPolyTime.map computableInPolyTime_unElemGate).comp F.computableInPolyTime_gates
    have hcond : ComputableInPolyTime (fun n => F.outStart n == 0) encUnary encBool :=
      ComputableInPolyTime.unary_beq F.computableInPolyTime_outStart (.const 0)
    have hswap : ComputableInPolyTime (fun n => GateCode.swapCodes (F.outStart n))
        encUnary (encList encGateCode) := by
      have ha : ComputableInPolyTime (fun n => ((false, 0, [F.outStart n]) : GateCode))
          encUnary encGateCode :=
        (ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.const 0).prod
            ((ComputableInPolyTime.cons encUnary).comp
              (F.computableInPolyTime_outStart.prod (.const []))))
      have hb : ComputableInPolyTime (fun n => ((false, F.outStart n, [0]) : GateCode))
          encUnary encGateCode :=
        (ComputableInPolyTime.const false).prod
          (F.computableInPolyTime_outStart.prod (.const [0]))
      have hlist : ComputableInPolyTime
          (fun n => [((false, 0, [F.outStart n]) : GateCode),
            ((false, F.outStart n, [0]) : GateCode),
            ((false, 0, [F.outStart n]) : GateCode)]) encUnary (encList encGateCode) :=
        (ComputableInPolyTime.cons encGateCode).comp
          (ha.prod ((ComputableInPolyTime.cons encGateCode).comp
            (hb.prod ((ComputableInPolyTime.cons encGateCode).comp (ha.prod (.const []))))))
      exact hlist.of_enc_eq fun n => by simp [GateCode.swapCodes, GateCode.swapWireCodes]
    have htail : ComputableInPolyTime
        (fun n => if F.outStart n = 0 then [] else GateCode.swapCodes (F.outStart n))
        encUnary (encList encGateCode) :=
      (hcond.ite' (.const []) hswap).of_enc_eq fun n => by simp [beq_iff_eq]
    exact (ComputableInPolyTime.listAppend encGateCode).comp (hmap.prod htail)
  le_width := F.le_width
  width_pos := F.width_pos
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      have hneO := List.countP_eq_zero.mp (hO n) c hc
      have hneP := List.countP_eq_zero.mp (hP n) c hc
      cases c with
      | elem e => rw [unElemGate_elem]; exact F.wellFormed n _ hc
      | extQuery _ _ => simp at hneO
      | proofQuery _ _ => simp at hneP
    · split_ifs at hg with h0
      · simp at hg
      · have hlt : F.outStart n < F.width n := by have := F.out_le_width n; have := hout n; omega
        exact (GateCode.isClassical_swapCodes (Nat.pos_of_ne_zero h0) hlt g hg).2

theorem UniformDualOracleCircuit.acceptProb_toUniformCircuitFamily (F : UniformDualOracleCircuit)
    (hO : F.IsOracleFree) (hP : F.IsProofFree) (hout : ∀ n, 0 < F.outLen n) (x : List Bool) :
    (F.toUniformCircuitFamily hO hP hout).acceptProb x = F.acceptProb ∅ [] x := by
  let n := x.length
  have hmap_eq : F.gates n = ((F.gates n).map unElemGate).map DualOracleGateCode.elem := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id (F.gates n)]
    refine List.map_congr_left fun c hc => ?_
    have hneO := List.countP_eq_zero.mp (hO n) c hc
    have hneP := List.countP_eq_zero.mp (hP n) c hc
    cases c with
    | elem e => simp [unElemGate_elem]
    | extQuery _ _ => simp at hneO
    | proofQuery _ _ => simp at hneP
  have hcirc_eq : Circuit.ofCodes (F.width n) ((F.gates n).map unElemGate) =
      DualOracleGateCode.toCircuit (F.width n) ∅ [] (F.gates n) := by
    conv_rhs => rw [hmap_eq]
    rw [DualOracleGateCode.toCircuit_map_elem]
  unfold UniformCircuitFamily.acceptProb Cslib.Quantum.acceptProb
    UniformDualOracleCircuit.acceptProb UniformDualOracleCircuit.runState
  dsimp only [UniformDualOracleCircuit.toUniformCircuitFamily]
  rw [Circuit.ofCodes_append, Circuit.run, Circuit.eval_append, ← Circuit.run, hcirc_eq]
  split_ifs with h0
  · simp only [Circuit.ofCodes, List.filterMap_nil, Circuit.eval_nil]
    congr 1
    ext z
    simp [accepting, onesAt, h0]
  · have hlt : F.outStart n < F.width n := by have := F.out_le_width n; have := hout n; omega
    have hcl := GateCode.isClassical_swapCodes (Nat.pos_of_ne_zero h0) hlt
    rw [Circuit.measureProb_eval_ofCodes hcl, measureProb, onesAt, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    refine if_congr ?_ rfl rfl
    have hswap := GateCode.readBit_classicalRun_swapCodes (Nat.pos_of_ne_zero h0) hlt z
    rw [mem_accepting (F.width_pos n), List.forall_mem_singleton]
    rw [readBit_of_lt _ (F.width_pos n), readBit_of_lt _ hlt] at hswap
    exact ⟨fun h => ⟨hlt, hswap ▸ h⟩, fun ⟨_, h⟩ => hswap.symm ▸ h⟩

/-- **`BQ · PromiseP = PromiseBQP`** (`main.tex:377`). -/
theorem BQOp_PromiseP : BQOp (PromiseP encBits) = PromiseBQP := by
  ext A
  simp only [mem_BQOp_iff, mem_PromiseBQP_iff]
  constructor
  · rintro ⟨B, hB, F, hFo, hFp, hyes, hno⟩
    obtain ⟨g, hg, hgyes, hgno⟩ := mem_PromiseP_iff.mp hB
    -- `F_pair` outputs `encPair encBits encBits (x, z)` where `z ~ F.outputDist ∅ [] x`
    let F_id : UniformDualOracleCircuit := UniformDualOracleCircuit.ofConst []
    -- Even simpler: run `F_pair := F.bindPair F_g` where `F_g` computes `[g (encPair (x, z))]`!
    obtain ⟨F_g, hFgo, hFgp, hFglen, hFgdist⟩ :=
      UniformDualOracleCircuit.exists_ofPolyTimeList (f := fun w => [g w]) (m := fun _ => 1)
        ((ComputableInPolyTime.bitsToList.comp
          ((ComputableInPolyTime.of_finite (fun b : Bool => [b]) (encIn := encBool)
            (encOut := encBits)).comp hg)) |> fun _ =>
          (ComputableInPolyTime.of_finite (fun b : Bool => [b]) (encIn := encBool)
            (encOut := encBits)).comp hg)
        (ComputableInPolyTime.const 1) (fun _ => rfl)
    -- `F.bindPair F_g` outputs `encPair (z, [g (encPair (x, z))])`; compose with `F_last`
    -- extracting
    -- `[g (encPair (x, z))]`!
    let extractBit (w : List Bool) : List Bool :=
      [((Decoder.pair Decoder.bits Decoder.bits).decode w).2.headD false]
    have hex_pt : ComputableInPolyTime extractBit encBits encBits :=
      (ComputableInPolyTime.of_finite (fun b : Bool => [b]) (encIn := encBool)
        (encOut := encBits)).comp
        ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
          ((ComputableInPolyTime.snd encBits encBits).comp
            (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime))
    obtain ⟨F_ex, hFexo, hFexp, hFexlen, hFexdist⟩ :=
      UniformDualOracleCircuit.exists_ofPolyTimeList hex_pt (.const 1) (fun _ => rfl)
    let G := (F.bindPair F_g).comp F_ex
    have hGo : G.IsOracleFree :=
      UniformDualOracleCircuit.isOracleFree_comp
        (UniformDualOracleCircuit.isOracleFree_bindPair hFo hFgo) hFexo
    have hGp : G.IsProofFree :=
      UniformDualOracleCircuit.isProofFree_comp
        (UniformDualOracleCircuit.isProofFree_bindPair hFp hFgp) hFexp
    have hGout : ∀ n, 0 < G.outLen n := fun n => by
      simp only [G, UniformDualOracleCircuit.outLen_comp, hFexlen]; omega
    have hGacc (x : List Bool) :
        G.acceptProb ∅ [] x =
          (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
            {w | g w = true}).toReal := by
      have hdist : G.outputDist ∅ [] x =
          ((F.outputDist ∅ [] x).map fun z => [g (encPair encBits encBits (x, z))]) := by
        dsimp only [G]
        rw [UniformDualOracleCircuit.outputDist_comp, UniformDualOracleCircuit.outputDist_bindPair,
          PMF.bind_bind]
        simp_rw [hFgdist, PMF.pure_map, PMF.pure_bind, hFexdist, extractBit,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc, List.headD_cons]
        rfl
      rw [UniformDualOracleCircuit.acceptProb_eq_toOuterMeasure_outputDist G ∅ [] x (hGout _),
        hdist, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      rfl
    refine ⟨G.toUniformCircuitFamily hGo hGp hGout, fun x hx => ?_, fun x hx => ?_⟩
    · rw [UniformDualOracleCircuit.acceptProb_toUniformCircuitFamily, hGacc]
      have hsub : B.yes ⊆ {w | g w = true} := fun w hw => hgyes w hw
      exact (hyes x hx).trans (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
          hsub))
    · rw [UniformDualOracleCircuit.acceptProb_toUniformCircuitFamily, hGacc]
      have hdisj : Disjoint {w | g w = true} B.no := Set.disjoint_left.mpr fun w h1 h2 => by
        rw [Set.mem_ofPred_eq, hgno w h2] at h1; exact Bool.false_ne_true h1
      have hcompl : {w | g w = true} ⊆ B.noᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
      have hle : (((F.outputDist ∅ [] x).map fun z =>
            encPair encBits encBits (x, z)).toOuterMeasure {w | g w = true}).toReal ≤
          (((F.outputDist ∅ [] x).map fun z =>
            encPair encBits encBits (x, z)).toOuterMeasure B.noᶜ).toReal :=
        ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
          (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure.mono
            hcompl)
      have h1 := pmf_toOuterMeasure_compl_toReal
        ((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)) B.no
      linarith [hno x hx]
  · rintro ⟨F, hyes, hno⟩
    let B : PromiseProblem (List Bool) :=
      PromiseProblem.ofSet
        {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).2.headD false = true}
    have hB : B ∈ PromiseP encBits :=
      mem_PromiseP_iff.mpr
        ⟨fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2.headD false,
          (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
            ((ComputableInPolyTime.snd encBits encBits).comp
              (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime),
          fun _ h => h, fun _ h => Bool.eq_false_iff.mpr h⟩
    let Fd := UniformDualOracleCircuit.ofUniformCircuitFamily F
    refine ⟨B, hB, Fd, UniformDualOracleCircuit.isOracleFree_ofUniformCircuitFamily F,
      UniformDualOracleCircuit.isProofFree_ofUniformCircuitFamily F, fun x hx => ?_, fun x hx => ?_⟩
    · have hacc := UniformDualOracleCircuit.acceptProb_ofUniformCircuitFamily F ∅ [] x
      rw [UniformDualOracleCircuit.acceptProb_eq_toOuterMeasure_outputDist Fd ∅ [] x (by
        simp [Fd, UniformDualOracleCircuit.ofUniformCircuitFamily])] at hacc
      have hset : (fun z => encPair encBits encBits (x, z)) ⁻¹' B.yes =
          {z | z.headD false = true} := by
        ext z
        simp only [Set.mem_preimage, B, PromiseProblem.ofSet, Set.mem_ofPred_eq,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      rw [PMF.toOuterMeasure_map_apply, hset, hacc]
      exact hyes x hx
    · have hacc := UniformDualOracleCircuit.acceptProb_ofUniformCircuitFamily F ∅ [] x
      rw [UniformDualOracleCircuit.acceptProb_eq_toOuterMeasure_outputDist Fd ∅ [] x (by
        simp [Fd, UniformDualOracleCircuit.ofUniformCircuitFamily])] at hacc
      have hset : (fun z => encPair encBits encBits (x, z)) ⁻¹' B.no =
          ({z | z.headD false = true})ᶜ := by
        ext z
        simp only [Set.mem_preimage, B, PromiseProblem.ofSet, Set.mem_compl_iff, Set.mem_ofPred_eq,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      rw [PMF.toOuterMeasure_map_apply, hset, pmf_toOuterMeasure_compl_toReal, hacc]
      linarith [hno x hx]

/-! ### `lem:prop_ampl`: Probability Amplification for the `BQ`-Operator -/

/-- **`lem:prop_ampl` (relativized)** (`main.tex:381-416`): if `C` is closed under majority
reducibility, any problem in `(BQ · C)^O` has an amplified quantum reduction achieving success
probability `≥ 1 - 2^{-q(|x|)}` on both yes- and no-instances, preserving oracle-freeness. -/
theorem BQOpWithOracle_amplification_aux {O : Set (List Bool)}
    {C : Set (PromiseProblem (List Bool))} (hC : ClosedUnderMajority C)
    {A B : PromiseProblem (List Bool)} (hB : B ∈ C) (F : UniformDualOracleCircuit)
    (hFp : F.IsProofFree)
    (hyes : ∀ x ∈ A.yes, 2 / 3 ≤
      (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        B.yes).toReal)
    (hno : ∀ x ∈ A.no, 2 / 3 ≤
      (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        B.no).toReal)
    (q : Polynomial ℕ) :
    ∃ C_maj ∈ C, ∃ F_par : UniformDualOracleCircuit,
      F_par.IsProofFree ∧ (F.IsOracleFree → F_par.IsOracleFree) ∧
      (∀ x ∈ A.yes, 1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        (((F_par.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          C_maj.yes).toReal) ∧
      (∀ x ∈ A.no, 1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        (((F_par.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          C_maj.no).toReal) := by
  classical
  let rFn (n : ℕ) : ℕ := 6 * (q.eval n + 1)
  let kFn (n : ℕ) : ℕ := 2 * rFn n
  have hk_pt : ComputableInPolyTime kFn encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2)
      (ComputableInPolyTime.unary_mul' (.const 6)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_eval q) (.const 1)))
  let F_par := F.parallel kFn hk_pt
  let sliceList (w : List Bool) : List (List Bool) :=
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
    let x := pair.1
    let z := pair.2
    let k := kFn x.length
    let m := F.outLen x.length
    (List.range k).map fun i => encPair encBits encBits (x, (z.drop (i * m)).take m)
  let C_maj : PromiseProblem (List Bool) := {
    yes := {w | (sliceList w).length <
      2 * (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.yes).card}
    no := {w | (sliceList w).length <
      2 * (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.no).card}
    disjoint := Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.yes)
          (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.no) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact Set.disjoint_left.mp B.disjoint (mem_filter.mp hi1).2 (mem_filter.mp hi2).2
      have hsum : (Finset.univ.filter fun i : Fin (sliceList w).length =>
            (sliceList w)[i] ∈ B.yes).card +
          (Finset.univ.filter fun i : Fin (sliceList w).length =>
            (sliceList w)[i] ∈ B.no).card ≤ (sliceList w).length := by
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
  }
  have hslice_pt : ComputableInPolyTime sliceList encBits (encList encBits) := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hx : ComputableInPolyTime
        (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1) encBits encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp hdec
    have hz : ComputableInPolyTime
        (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2) encBits encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp hdec
    have hxlen : ComputableInPolyTime
        (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hx)
    have hk : ComputableInPolyTime
        (fun w => kFn ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
        encBits encUnary := hk_pt.comp hxlen
    have hm : ComputableInPolyTime
        (fun w => F.outLen ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
        encBits encUnary := F.computableInPolyTime_outLen.comp hxlen
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_
    have hdrop := ComputableInPolyTime.bitsDropWithInput (hz.comp (.fst _ _))
      (ComputableInPolyTime.unary_mul' (.snd _ _) (hm.comp (.fst _ _)))
    have htake := ComputableInPolyTime.bitsTakeWithInput hdrop (hm.comp (.fst _ _))
    exact ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.bitsFrame encBits).comp (hx.comp (.fst _ _))) htake
  have hCmaj : C_maj ∈ C := hC C_maj B ⟨sliceList, hslice_pt, fun _ h => h, fun _ h => h⟩ hB
  have hampl (x : List Bool) (T : Set (List Bool))
      (hT : 2 / 3 ≤
        (((F.outputDist O [] x).map fun z => encPair encBits encBits (x,
          z)).toOuterMeasure T).toReal) :
      1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        (((F_par.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          {w | (sliceList w).length <
            2 * (Finset.univ.filter fun i : Fin (sliceList w).length =>
              (sliceList w)[i] ∈ T).card}).toReal := by
    let n := x.length
    let m := F.outLen n
    let R := rFn n
    let Ω := Fin m → Bool
    let prob : Ω → ℝ := fun u => (F.outputVecDist O [] x u).toReal
    have hprob_nn (u : Ω) : 0 ≤ prob u := ENNReal.toReal_nonneg
    have hprob_sum : ∑ u : Ω, prob u = 1 := by
      have hts := (F.outputVecDist O [] x).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, hts, ENNReal.toReal_one]
    let G : Finset Ω := Finset.univ.filter fun u => encPair encBits encBits (x, List.ofFn u) ∈ T
    have hG_sum : ∑ u ∈ G, prob u =
        (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          T).toReal := by
      rw [PMF.toOuterMeasure_map_apply, UniformDualOracleCircuit.outputDist_eq_map_outputVecDist,
        PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ =>
          ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ a)]
      simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
      rw [← sum_filter]
      refine sum_congr (by ext u; simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, G])
        fun u _ => rfl
    have hG_good : 2 ≤ 3 * ∑ u ∈ G, prob u := by rw [hG_sum]; linarith
    have hbad := Cslib.sum_prod_le_of_card_filter_le prob hprob_nn hprob_sum G hG_good R
    let flatFn (v : Fin (kFn n) → Ω) : List Bool :=
      (List.finRange (kFn n)).flatMap fun j => List.ofFn (v j)
    have hpar_dist : F_par.outputDist O [] x =
        (Cslib.Probability.PMF.pi (fun _ : Fin (kFn n) => F.outputVecDist O [] x)).map flatFn :=
      UniformDualOracleCircuit.outputDist_parallel F kFn hk_pt O [] x
    let μ := Cslib.Probability.PMF.pi (fun _ : Fin (2 * R) => F.outputVecDist O [] x)
    have hμ_toReal (v : Fin (2 * R) → Ω) : (μ v).toReal = ∏ i : Fin (2 * R), prob (v i) := by
      simp [μ, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, prob]
    have hlist_sl (v : Fin (2 * R) → Ω) :
        sliceList (encPair encBits encBits (x, flatFn v)) =
          (List.range (2 * R)).map fun i =>
            encPair encBits encBits (x, ((flatFn v).drop (i * m)).take m) := by
      dsimp only [sliceList]
      rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    have hlen_sl (v : Fin (2 * R) → Ω) :
        (sliceList (encPair encBits encBits (x, flatFn v))).length = 2 * R := by
      rw [hlist_sl v, List.length_map, List.length_range]
    have hslice_get (v : Fin (2 * R) → Ω) (i : Fin (2 * R)) :
        (sliceList (encPair encBits encBits (x, flatFn v)))[i.1]'(by rw [hlen_sl v]; exact i.2) =
        encPair encBits encBits (x, List.ofFn (v i)) := by
      simp_rw [hlist_sl v]
      rw [List.getElem_map, List.getElem_range]
      exact congrArg (fun l => encPair encBits encBits (x, l)) (drop_take_flatMap_finRange v i)
    have htarget :
        (((F_par.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          {w | (sliceList w).length <
            2 * (Finset.univ.filter fun i : Fin (sliceList w).length =>
              (sliceList w)[i] ∈ T).card}).toReal =
        ∑ v : Fin (2 * R) → Ω with R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card,
          ∏ i : Fin (2 * R), prob (v i) := by
      rw [hpar_dist, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ =>
          ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ a)]
      change ∑ v : Fin (2 * R) → Ω, _ = _
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      have hcnt : (Finset.univ.filter fun i :
          Fin (sliceList (encPair encBits encBits (x, flatFn v))).length =>
          (sliceList (encPair encBits encBits (x, flatFn v)))[i] ∈ T).card =
          (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card :=
        card_filter_fin_eq (hlen_sl v) fun i => by
          have hg := hslice_get v i
          change (sliceList (encPair encBits encBits (x, flatFn v)))[i.1]'_ ∈ T ↔ _
          rw [hg]
          simp only [G, mem_filter, mem_univ, true_and]
      have hiff : (sliceList (encPair encBits encBits (x, flatFn v))).length <
            2 * (Finset.univ.filter fun i :
                Fin (sliceList (encPair encBits encBits (x, flatFn v))).length =>
              (sliceList (encPair encBits encBits (x, flatFn v)))[i] ∈ T).card ↔
          R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card := by
        rw [hcnt, hlen_sl v]; omega
      by_cases h : R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card
      · have hl : v ∈ flatFn ⁻¹' ((fun z => encPair encBits encBits (x, z)) ⁻¹'
            {w | (sliceList w).length <
              2 * (Finset.univ.filter fun i : Fin (sliceList w).length =>
                (sliceList w)[i] ∈ T).card}) := hiff.mpr h
        rw [Set.indicator_of_mem hl, ite_eq_left h]
        exact hμ_toReal v
      · have hl : v ∉ flatFn ⁻¹' ((fun z => encPair encBits encBits (x, z)) ⁻¹'
            {w | (sliceList w).length <
              2 * (Finset.univ.filter fun i : Fin (sliceList w).length =>
                (sliceList w)[i] ∈ T).card}) := fun hv => h (hiff.mp hv)
        rw [Set.indicator_of_notMem hl, ENNReal.toReal_zero, ite_eq_right h]
    have htotal : (∑ v : Fin (2 * R) → Ω, ∏ i : Fin (2 * R), prob (v i)) = 1 := by
      rw [← Fintype.sum_pow, hprob_sum, one_pow]
    have hsplit_sum := sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * R) → Ω))
      (fun v => R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card)
      (fun v => ∏ i : Fin (2 * R), prob (v i))
    simp only [not_lt] at hsplit_sum
    have h89 : (8 / 9 : ℝ) ^ R ≤ ((2 : ℝ) ^ q.eval n)⁻¹ := by
      refine (Cslib.Complexity.eight_ninths_pow_le (q.eval n + 1)).trans ?_
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    rw [htarget]
    linarith
  exact ⟨C_maj, hCmaj, F_par, UniformDualOracleCircuit.isProofFree_parallel F hFp kFn hk_pt,
    fun hO => UniformDualOracleCircuit.isOracleFree_parallel F hO kFn hk_pt,
    fun x hx => hampl x B.yes (hyes x hx), fun x hx => hampl x B.no (hno x hx)⟩

/-- **`lem:prop_ampl`** (unrelativized, `main.tex:381-416`). -/
theorem BQOp_amplification {C : Set (PromiseProblem (List Bool))} (hC : ClosedUnderMajority C)
    {A : PromiseProblem (List Bool)} (hA : A ∈ BQOp C) (q : Polynomial ℕ) :
    ∃ C_maj ∈ C, ∃ F : UniformDualOracleCircuit, F.IsOracleFree ∧ F.IsProofFree ∧
      (∀ x ∈ A.yes, 1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          C_maj.yes).toReal) ∧
      (∀ x ∈ A.no, 1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          C_maj.no).toReal) := by
  obtain ⟨B, hB, F, hFo, hFp, hyes, hno⟩ := hA
  obtain ⟨C_maj, hCmaj, F_par, hFp', hFo', hyes', hno'⟩ :=
    BQOpWithOracle_amplification_aux hC hB F hFp hyes hno q
  exact ⟨C_maj, hCmaj, F_par, hFo' hFo, hFp', hyes', hno'⟩

/-! ### `prop:prop_BQ`: Structural Properties of the `BQ`-Operator -/

/-- **`prop:prop_BQ` (i)** (relativized): `C ⊆ D → (BQ · C)^O ⊆ (BQ · D)^O`. -/
theorem BQOpWithOracle_mono (O : Set (List Bool)) {C D : Set (PromiseProblem (List Bool))}
    (h : C ⊆ D) : BQOpWithOracle O C ⊆ BQOpWithOracle O D :=
  fun _ ⟨B, hB, F, hFp, hyes, hno⟩ => ⟨B, h hB, F, hFp, hyes, hno⟩

/-- **`prop:prop_BQ` (i)**: `C ⊆ D → BQ · C ⊆ BQ · D`. -/
theorem BQOp_mono {C D : Set (PromiseProblem (List Bool))} (h : C ⊆ D) : BQOp C ⊆ BQOp D :=
  fun _ ⟨B, hB, F, hFo, hFp, hyes, hno⟩ => ⟨B, h hB, F, hFo, hFp, hyes, hno⟩

/-- **`prop:prop_BQ` (ii)**: `BP · C ⊆ BQ · C` (`main.tex:422`). -/
theorem BPOp_subset_BQOp (C : Set (PromiseProblem (List Bool))) : BPOp C ⊆ BQOp C := by
  classical
  rintro A ⟨B, hB, p, hyes, hno⟩
  let hp : ComputableInPolyTime (fun n => p.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_eval p
  let F := UniformDualOracleCircuit.ofUniformBits (fun n => p.eval n) hp
  have hFo : F.IsOracleFree := UniformDualOracleCircuit.isOracleFree_ofUniformBits _ hp
  have hFp : F.IsProofFree := UniformDualOracleCircuit.isProofFree_ofUniformBits _ hp
  have hprob_eq (x : List Bool) (T : Set (List Bool)) :
      (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        T).toReal =
      ((Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
        encPair encBits encBits (x, List.ofFn z) ∈ T).card : ℝ) /
        (2 : ℝ) ^ p.eval x.length := by
    let m := p.eval x.length
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
      tsum_eq_sum (s := (Finset.univ : Finset (Fin m → Bool)).image List.ofFn) fun s hs => by
        by_cases hlen : s.length = m
        · exfalso; apply hs
          exact mem_image.mpr ⟨fun i => s[i.1]'(by omega), mem_univ _,
            List.ext_getElem (by simp [hlen]) fun i _ _ => by simp⟩
        · have h0 : F.outputDist ∅ [] x s = 0 := by
            rw [UniformDualOracleCircuit.outputDist_ofUniformBits, ite_eq_right hlen]
          simp [Set.indicator, h0],
      sum_image fun _ _ _ _ h => List.ofFn_injective h,
      ENNReal.toReal_sum fun a _ =>
        ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _)]
    simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rw [← sum_filter]
    have hfilt : (Finset.univ.filter fun z : Fin m → Bool =>
        List.ofFn z ∈ (fun z => encPair encBits encBits (x, z)) ⁻¹' T) =
        Finset.univ.filter fun z : Fin m → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ T := by
      ext z; simp only [mem_filter, mem_univ, true_and, Set.mem_preimage]
    rw [hfilt, sum_congr rfl fun z _ => by
      rw [UniformDualOracleCircuit.outputDist_ofUniformBits, ite_eq_left List.length_ofFn,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat],
      sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine ⟨B, hB, F, hFo, hFp, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hprob_eq, le_div_iff₀ (by positivity)]
    have hcardR : (2 : ℝ) * (2 : ℝ) ^ p.eval x.length ≤ 3 *
        ((Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ B.yes).card : ℝ) := by
      exact_mod_cast hyes x hx
    linarith
  · rw [hprob_eq, le_div_iff₀ (by positivity)]
    have hcardR : (2 : ℝ) * (2 : ℝ) ^ p.eval x.length ≤ 3 *
        ((Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ B.no).card : ℝ) := by
      exact_mod_cast hno x hx
    linarith

/-- Helper for `prop:prop_BQ` (iii): `C ⊆ BQ · C` whenever `C` is closed under `≤_p`. -/
theorem subset_BQOp_of_closedUnderMajority {C : Set (PromiseProblem (List Bool))}
    (hC : ClosedUnderMajority C) : C ⊆ BQOp C := by
  intro A hA
  let B : PromiseProblem (List Bool) := {
    yes := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ∈ A.yes}
    no := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ∈ A.no}
    disjoint := Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp A.disjoint h1 h2
  }
  have hB : B ∈ C := hC.mem_of_polyTimeReducible
    ⟨fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1,
      (ComputableInPolyTime.fst encBits encBits).comp
        (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime,
      fun _ h => h, fun _ h => h⟩ hA
  refine ⟨B, hB, UniformDualOracleCircuit.ofConst [],
    UniformDualOracleCircuit.isOracleFree_ofConst [],
    UniformDualOracleCircuit.isProofFree_ofConst [], fun x hx => ?_, fun x hx => ?_⟩
  · rw [UniformDualOracleCircuit.outputDist_ofConst, PMF.pure_map, PMF.toOuterMeasure_pure_apply,
      ite_eq_left (by
        simp only [B, Set.mem_ofPred_eq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        exact hx)]
    norm_num
  · rw [UniformDualOracleCircuit.outputDist_ofConst, PMF.pure_map, PMF.toOuterMeasure_pure_apply,
      ite_eq_left (by
        simp only [B, Set.mem_ofPred_eq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        exact hx)]
    norm_num

/-- **`prop:prop_BQ` (iii)**: `BQ · BQ · C = BQ · C` whenever `C` is closed under majority
reducibility (`main.tex:423-443`). -/
theorem BQOp_BQOp {C : Set (PromiseProblem (List Bool))} (hC : ClosedUnderMajority C) :
    BQOp (BQOp C) = BQOp C := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro A ⟨B, hB, F₁, hF₁o, hF₁p, hyes₁, hno₁⟩
    obtain ⟨C₀, hC₀, F₂, hF₂o, hF₂p, hyes₂, hno₂⟩ := BQOp_amplification hC hB (Polynomial.C 10)
    let F_one := F₁.bindPair F₂
    have hF1o : F_one.IsOracleFree := UniformDualOracleCircuit.isOracleFree_bindPair hF₁o hF₂o
    have hF1p : F_one.IsProofFree := UniformDualOracleCircuit.isProofFree_bindPair hF₁p hF₂p
    let F_par := F_one.parallel (fun _ => 24) (ComputableInPolyTime.const 24)
    have hFparo : F_par.IsOracleFree :=
      UniformDualOracleCircuit.isOracleFree_parallel F_one hF1o _ _
    have hFparp : F_par.IsProofFree :=
      UniformDualOracleCircuit.isProofFree_parallel F_one hF1p _ _
    let slice24 (w : List Bool) : List (List Bool) :=
      let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
      let x := pair.1
      let all := pair.2
      let m := F_one.outLen x.length
      (List.range 24).map fun i =>
        let chunk := (all.drop (i * m)).take m
        let yz := (Decoder.pair Decoder.bits Decoder.bits).decode chunk
        encPair encBits encBits (encPair encBits encBits (x, yz.1), yz.2)
    let C_maj : PromiseProblem (List Bool) := {
      yes := {w | (slice24 w).length <
        2 * (Finset.univ.filter fun i : Fin (slice24 w).length => (slice24 w)[i] ∈ C₀.yes).card}
      no := {w | (slice24 w).length <
        2 * (Finset.univ.filter fun i : Fin (slice24 w).length => (slice24 w)[i] ∈ C₀.no).card}
      disjoint := Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin (slice24 w).length => (slice24 w)[i] ∈ C₀.yes)
            (Finset.univ.filter fun i : Fin (slice24 w).length => (slice24 w)[i] ∈ C₀.no) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact Set.disjoint_left.mp C₀.disjoint (mem_filter.mp hi1).2 (mem_filter.mp hi2).2
        have hsum : (Finset.univ.filter fun i : Fin (slice24 w).length =>
              (slice24 w)[i] ∈ C₀.yes).card +
            (Finset.univ.filter fun i : Fin (slice24 w).length =>
              (slice24 w)[i] ∈ C₀.no).card ≤ (slice24 w).length := by
          rw [← card_union_of_disjoint hdisj]
          exact (card_le_univ _).trans_eq (Fintype.card_fin _)
        omega
    }
    have hslice24_pt : ComputableInPolyTime slice24 encBits (encList encBits) := by
      have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
      have hx : ComputableInPolyTime
          (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1) encBits encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp hdec
      have hz : ComputableInPolyTime
          (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2) encBits encBits :=
        (ComputableInPolyTime.snd encBits encBits).comp hdec
      have hm : ComputableInPolyTime
          (fun w => F_one.outLen ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
          encBits encUnary :=
        F_one.computableInPolyTime_outLen.comp
          ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hx))
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (encIn := encBits) (encOut := encList encUnary) (List.range 24))
        ?_
      have hchunk := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hz.comp (.fst _ _))
          (ComputableInPolyTime.unary_mul' (.snd _ _) (hm.comp (.fst _ _))))
        (hm.comp (.fst _ _))
      have hyz := hdec.comp hchunk
      have hxy := ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.bitsFrame encBits).comp (hx.comp (.fst _ _)))
        ((ComputableInPolyTime.fst encBits encBits).comp hyz)
      exact ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsFrame encBits).comp hxy)
        ((ComputableInPolyTime.snd encBits encBits).comp hyz)
    have hCmaj : C_maj ∈ C := hC C_maj C₀ ⟨slice24, hslice24_pt, fun _ h => h, fun _ h => h⟩ hC₀
    have h24_bound (x : List Bool) (TB TC : Set (List Bool))
        (hB_good : 2 / 3 ≤
          (((F₁.outputDist ∅ [] x).map fun y => encPair encBits encBits (x, y)).toOuterMeasure
            TB).toReal)
        (hC_good : ∀ w ∈ TB, 1 - ((2 : ℝ) ^ (10 : ℕ))⁻¹ ≤
          (((F₂.outputDist ∅ [] w).map fun z => encPair encBits encBits (w, z)).toOuterMeasure
            TC).toReal) :
        2 / 3 ≤
          (((F_par.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
            {w | (slice24 w).length <
              2 * (Finset.univ.filter fun i : Fin (slice24 w).length =>
                (slice24 w)[i] ∈ TC).card}).toReal := by
      -- Tighter single-trial bound `341 / 512` (literally `(2/3) * (1023/1024)`)
      let n := x.length
      let m := F_one.outLen n
      let Ω := Fin m → Bool
      let prob : Ω → ℝ := fun u => (F_one.outputVecDist ∅ [] x u).toReal
      have hprob_nn (u : Ω) : 0 ≤ prob u := ENNReal.toReal_nonneg
      have hprob_sum : ∑ u : Ω, prob u = 1 := by
        have hts := (F_one.outputVecDist ∅ [] x).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, hts, ENNReal.toReal_one]
      let G : Finset Ω := Finset.univ.filter fun u =>
        let yz := (Decoder.pair Decoder.bits Decoder.bits).decode (List.ofFn u)
        encPair encBits encBits (encPair encBits encBits (x, yz.1), yz.2) ∈ TC
      have hG_sum : (341 : ℝ) / 512 ≤ ∑ u ∈ G, prob u := by
        let S := {chunk | let yz := (Decoder.pair Decoder.bits Decoder.bits).decode chunk
          encPair encBits encBits (encPair encBits encBits (x, yz.1), yz.2) ∈ TC}
        have heq : ∑ u ∈ G, prob u = ((F_one.outputDist ∅ [] x).toOuterMeasure S).toReal := by
          rw [UniformDualOracleCircuit.outputDist_eq_map_outputVecDist,
            PMF.toOuterMeasure_map_apply,
            PMF.toOuterMeasure_apply, tsum_fintype,
            ENNReal.toReal_sum fun a _ =>
              ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ a)]
          simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
          rw [← sum_filter]
          refine sum_congr (by ext u; simp only [mem_filter, mem_univ, true_and, Set.mem_preimage,
            G, S, Set.mem_ofPred_eq]) fun u _ => rfl
        rw [heq]
        -- Re-derive the `341 / 512` bound directly from `hone_good`'s chain
        have h341 : (341 : ℝ) / 512 = (2 / 3) * (1 - ((2 : ℝ) ^ (10 : ℕ))⁻¹) := by norm_num
        rw [show F_one.outputDist ∅ [] x =
            (F₁.outputDist ∅ [] x).bind (fun y =>
              (F₂.outputDist ∅ [] (encPair encBits encBits (x, y))).map
                fun z => encPair encBits encBits (y, z)) from
          UniformDualOracleCircuit.outputDist_bindPair F₁ F₂ ∅ [] x,
          PMF.toOuterMeasure_bind_apply]
        have hfin₁ : Set.Finite (F₁.outputDist ∅ [] x).support := by
          refine Set.Finite.subset ((Set.finite_univ (α := Fin (F₁.outLen x.length) → Bool)).image
            List.ofFn) fun y hy => ?_
          have hlen := F₁.length_of_mem_support_outputDist ∅ [] x hy
          exact ⟨fun i => y[i.1]'(by omega), Set.mem_univ _,
            List.ext_getElem (by simp [hlen]) fun i _ _ => by simp⟩
        rw [tsum_eq_sum (s := hfin₁.toFinset) (fun y hy => by
          rw [(PMF.apply_eq_zero_iff _ _).mpr fun h => hy (hfin₁.mem_toFinset.mpr h), zero_mul]),
          ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (pmf_toOuterMeasure_ne_top _ _)]
        have hsub_ge : (∑ y ∈ hfin₁.toFinset with encPair encBits encBits (x, y) ∈ TB,
              (F₁.outputDist ∅ [] x y).toReal) * (1 - ((2 : ℝ) ^ (10 : ℕ))⁻¹) ≤
            ∑ y ∈ hfin₁.toFinset,
              (F₁.outputDist ∅ [] x y *
                ((F₂.outputDist ∅ [] (encPair encBits encBits (x, y))).map
                  fun z => encPair encBits encBits (y, z)).toOuterMeasure S).toReal := by
          rw [sum_mul]
          calc _ ≤ ∑ y ∈ hfin₁.toFinset with encPair encBits encBits (x, y) ∈ TB,
                (F₁.outputDist ∅ [] x y).toReal *
                  (((F₂.outputDist ∅ [] (encPair encBits encBits (x, y))).map
                    fun z => encPair encBits encBits (y, z)).toOuterMeasure S).toReal := by
                refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hpre : (fun z => encPair encBits encBits (y, z)) ⁻¹' S =
                    (fun z => encPair encBits encBits (encPair encBits encBits (x, y),
                      z)) ⁻¹' TC := by
                  ext z
                  simp only [Set.mem_preimage, S, Set.mem_ofPred_eq,
                    (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
                rw [PMF.toOuterMeasure_map_apply, hpre, ← PMF.toOuterMeasure_map_apply]
                exact hC_good _ (mem_filter.mp hy).2
            _ ≤ ∑ y ∈ hfin₁.toFinset,
                  (F₁.outputDist ∅ [] x y).toReal *
                    (((F₂.outputDist ∅ [] (encPair encBits encBits (x, y))).map
                      fun z => encPair encBits encBits (y, z)).toOuterMeasure S).toReal :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            _ = _ := sum_congr rfl fun _ _ => ENNReal.toReal_mul.symm
        have hTB_eq : ∑ y ∈ hfin₁.toFinset with encPair encBits encBits (x, y) ∈ TB,
            (F₁.outputDist ∅ [] x y).toReal =
            (((F₁.outputDist ∅ [] x).map fun y => encPair encBits encBits (x, y)).toOuterMeasure
              TB).toReal := by
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
            tsum_eq_sum (s := hfin₁.toFinset) (fun y hy => by
              have h0 : F₁.outputDist ∅ [] x y = 0 :=
                (PMF.apply_eq_zero_iff _ _).mpr fun h => hy (hfin₁.mem_toFinset.mpr h)
              simp [Set.indicator, h0]),
            ENNReal.toReal_sum fun a _ =>
              ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ a),
            sum_filter]
          refine sum_congr rfl fun y _ => ?_
          by_cases h : encPair encBits encBits (x, y) ∈ TB
          · have hm : y ∈ (fun y => encPair encBits encBits (x, y)) ⁻¹' TB := h
            rw [ite_eq_left h, Set.indicator_of_mem hm]
          · have hnm : y ∉ (fun y => encPair encBits encBits (x, y)) ⁻¹' TB := h
            rw [ite_eq_right h, Set.indicator_of_notMem hnm, ENNReal.toReal_zero]
        rw [hTB_eq] at hsub_ge
        rw [h341]
        exact (mul_le_mul_of_nonneg_right hB_good (by norm_num)).trans hsub_ge
      -- Direct exponential-moment bound with weight `w(u) = if u ∈ G then 1 else 2`
      let wt (u : Ω) : ℝ := if u ∈ G then 1 else 2
      have hwt_nn (u : Ω) : 0 ≤ wt u := by dsimp only [wt]; split_ifs <;> norm_num
      have hmean : ∑ u : Ω, prob u * wt u ≤ 683 / 512 := by
        have h := sum_filter_add_sum_filter_not (Finset.univ : Finset Ω) (fun u => u ∈ G) prob
        simp only [wt, mul_ite, mul_one, sum_ite, filter_mem_eq_inter, univ_inter, ← sum_mul,
          hprob_sum] at h ⊢
        linarith
      have hbad_le : ∑ v : Fin 24 → Ω with (Finset.univ.filter fun i : Fin 24 => v i ∈ G).card ≤ 12,
          ∏ i : Fin 24, prob (v i) ≤ 1 / 3 := by
        have h2p : (0 : ℝ) < 2 ^ (12 : ℕ) := by positivity
        rw [← mul_le_mul_iff_of_pos_left h2p]
        have hstep1 : (2 : ℝ) ^ (12 : ℕ) *
            ∑ v : Fin 24 → Ω with (Finset.univ.filter fun i : Fin 24 => v i ∈ G).card ≤ 12,
              ∏ i : Fin 24, prob (v i) ≤
            ∑ v : Fin 24 → Ω, ∏ i : Fin 24, (prob (v i) * wt (v i)) := by
          rw [mul_sum]
          refine (sum_le_sum fun v hv => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              prod_nonneg fun _ _ => mul_nonneg (hprob_nn _) (hwt_nn _))
          rw [prod_mul_distrib, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => hprob_nn _)
          simp only [wt, prod_ite, prod_const_one, prod_const, one_mul]
          refine pow_le_pow_right₀ (by norm_num) ?_
          have hcard := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 24)))
            (fun i => v i ∈ G)
          simp only [card_univ, Fintype.card_fin] at hcard
          have hv' := (mem_filter.mp hv).2
          omega
        have hstep2 : ∑ v : Fin 24 → Ω, ∏ i : Fin 24, (prob (v i) * wt (v i)) ≤
            (683 / 512 : ℝ) ^ (24 : ℕ) := by
          let pw : Ω → ℝ := fun u => prob u * wt u
          change ∑ v : Fin 24 → Ω, ∏ i : Fin 24, pw (v i) ≤ _
          rw [← Fintype.sum_pow]
          exact pow_le_pow_left₀ (sum_nonneg fun u _ => mul_nonneg (hprob_nn u) (hwt_nn u))
            hmean 24
        have hnum : (683 / 512 : ℝ) ^ (24 : ℕ) ≤ (2 : ℝ) ^ (12 : ℕ) * (1 / 3) := by norm_num
        linarith
      let flatFn (v : Fin 24 → Ω) : List Bool :=
        (List.finRange 24).flatMap fun j => List.ofFn (v j)
      have hpar_dist : F_par.outputDist ∅ [] x =
          (Cslib.Probability.PMF.pi (fun _ : Fin 24 => F_one.outputVecDist ∅ [] x)).map flatFn :=
        UniformDualOracleCircuit.outputDist_parallel F_one _ _ ∅ [] x
      have hlist24 (v : Fin 24 → Ω) :
          slice24 (encPair encBits encBits (x, flatFn v)) =
            (List.range 24).map fun i =>
              let chunk := ((flatFn v).drop (i * m)).take m
              let yz := (Decoder.pair Decoder.bits Decoder.bits).decode chunk
              encPair encBits encBits (encPair encBits encBits (x, yz.1), yz.2) := by
        dsimp only [slice24]
        rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      have hlen_sl (v : Fin 24 → Ω) :
          (slice24 (encPair encBits encBits (x, flatFn v))).length = 24 := by
        rw [hlist24 v, List.length_map, List.length_range]
      have hslice24_get (v : Fin 24 → Ω) (i : Fin 24) :
          (slice24 (encPair encBits encBits (x, flatFn v)))[i.1]'(by rw [hlen_sl v]; exact i.2) =
          let yz := (Decoder.pair Decoder.bits Decoder.bits).decode (List.ofFn (v i))
          encPair encBits encBits (encPair encBits encBits (x, yz.1), yz.2) := by
        simp_rw [hlist24 v]
        rw [List.getElem_map, List.getElem_range]
        have hs := drop_take_flatMap_finRange v i
        change let chunk := ((flatFn v).drop (i.1 * m)).take m
          let yz := (Decoder.pair Decoder.bits Decoder.bits).decode chunk
          encPair encBits encBits (encPair encBits encBits (x, yz.1), yz.2) = _
        rw [hs]
      have htarget :
          (((F_par.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
            {w | (slice24 w).length <
              2 * (Finset.univ.filter fun i : Fin (slice24 w).length =>
                (slice24 w)[i] ∈ TC).card}).toReal =
          ∑ v : Fin 24 → Ω with 12 < (Finset.univ.filter fun i : Fin 24 => v i ∈ G).card,
            ∏ i : Fin 24, prob (v i) := by
        rw [hpar_dist, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
          PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum fun a _ =>
            ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ a), sum_filter]
        refine sum_congr rfl fun v _ => ?_
        have hcnt : (Finset.univ.filter fun i :
            Fin (slice24 (encPair encBits encBits (x, flatFn v))).length =>
            (slice24 (encPair encBits encBits (x, flatFn v)))[i] ∈ TC).card =
            (Finset.univ.filter fun i : Fin 24 => v i ∈ G).card :=
          card_filter_fin_eq (hlen_sl v) fun i => by
            have hg := hslice24_get v i
            change (slice24 (encPair encBits encBits (x, flatFn v)))[i.1]'_ ∈ TC ↔ _
            rw [hg]
            simp only [G, mem_filter, mem_univ, true_and]
        have hiff : (slice24 (encPair encBits encBits (x, flatFn v))).length <
              2 * (Finset.univ.filter fun i :
                  Fin (slice24 (encPair encBits encBits (x, flatFn v))).length =>
                (slice24 (encPair encBits encBits (x, flatFn v)))[i] ∈ TC).card ↔
            12 < (Finset.univ.filter fun i : Fin 24 => v i ∈ G).card := by
          rw [hcnt, hlen_sl v]; omega
        by_cases h : 12 < (Finset.univ.filter fun i : Fin 24 => v i ∈ G).card
        · have hl : v ∈ flatFn ⁻¹' ((fun z => encPair encBits encBits (x, z)) ⁻¹'
              {w | (slice24 w).length <
                2 * (Finset.univ.filter fun i : Fin (slice24 w).length =>
                  (slice24 w)[i] ∈ TC).card}) := hiff.mpr h
          rw [Set.indicator_of_mem hl, ite_eq_left h]
          simp [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, prob]
        · have hl : v ∉ flatFn ⁻¹' ((fun z => encPair encBits encBits (x, z)) ⁻¹'
              {w | (slice24 w).length <
                2 * (Finset.univ.filter fun i : Fin (slice24 w).length =>
                  (slice24 w)[i] ∈ TC).card}) := fun hv => h (hiff.mp hv)
          rw [Set.indicator_of_notMem hl, ENNReal.toReal_zero, ite_eq_right h]
      have htotal : (∑ v : Fin 24 → Ω, ∏ i : Fin 24, prob (v i)) = 1 := by
        rw [← Fintype.sum_pow, hprob_sum, one_pow]
      have hsplit_sum := sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 24 → Ω))
        (fun v => 12 < (Finset.univ.filter fun i : Fin 24 => v i ∈ G).card)
        (fun v => ∏ i : Fin 24, prob (v i))
      simp only [not_lt] at hsplit_sum
      rw [htarget]
      linarith
    refine ⟨C_maj, hCmaj, F_par, hFparo, hFparp, fun x hx => ?_, fun x hx => ?_⟩
    · exact h24_bound x B.yes C₀.yes (hyes₁ x hx) fun w hw => by
        simpa only [Polynomial.eval_C] using hyes₂ w hw
    · exact h24_bound x B.no C₀.no (hno₁ x hx) fun w hw => by
        simpa only [Polynomial.eval_C] using hno₂ w hw
  · exact BQOp_mono (subset_BQOp_of_closedUnderMajority hC)

/-- **`BQ · PromiseBQP = PromiseBQP`** (`main.tex:446`). -/
theorem BQOp_PromiseBQP : BQOp PromiseBQP = PromiseBQP := by
  rw [← BQOp_PromiseP, BQOp_BQOp closedUnderMajority_PromiseP]

/-- **`BQ · PromiseP = BQ · PromiseBPP = PromiseBQP`** (`main.tex:446`). -/
theorem BQOp_PromiseP_eq_BQOp_PromiseBPP : BQOp (PromiseP encBits) = BQOp (PromiseBPP encBits) := by
  classical
  have hP_sub_BPP : PromiseP encBits ⊆ PromiseBPP encBits := by
    rw [← BPOp_PromiseP]
    intro A hA
    let B : PromiseProblem (List Bool) := {
      yes := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ∈ A.yes}
      no := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ∈ A.no}
      disjoint := Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp A.disjoint h1 h2
    }
    have hB : B ∈ PromiseP encBits := closedUnderMajority_PromiseP.mem_of_polyTimeReducible
      ⟨fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1,
        (ComputableInPolyTime.fst encBits encBits).comp
          (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime,
        fun _ h => h, fun _ h => h⟩ hA
    refine ⟨B, hB, 0, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Polynomial.eval_zero, pow_zero, mul_one, B, Set.mem_ofPred_eq,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      rw [Finset.filter_true_of_mem fun _ _ => hx, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      norm_num
    · simp only [Polynomial.eval_zero, pow_zero, mul_one, B, Set.mem_ofPred_eq,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      rw [Finset.filter_true_of_mem fun _ _ => hx, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      norm_num
  refine Set.Subset.antisymm (BQOp_mono hP_sub_BPP) ?_
  calc BQOp (PromiseBPP encBits)
      = BQOp (BPOp (PromiseP encBits)) := by rw [BPOp_PromiseP]
    _ ⊆ BQOp (BQOp (PromiseP encBits)) := BQOp_mono (BPOp_subset_BQOp _)
    _ = BQOp (PromiseP encBits) := BQOp_BQOp closedUnderMajority_PromiseP

end Papers.arxiv_2411_00946
