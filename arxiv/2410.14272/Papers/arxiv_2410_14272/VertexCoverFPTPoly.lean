module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.VertexCoverFPTDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for Vertex-Cover ILP Construction and Reconstruction

This module proves `ComputableInPolyTime` for every Step 2 and Step 3 primitive defined in
`Papers.arxiv_2410_14272.VertexCoverFPTDefs`, culminating in:

* `computableInPolyTime_gpInit`, `computableInPolyTime_gpStep`
* `computableInPolyTime_buildVCILPFrom`
* `computableInPolyTime_reconstructVCOwners`
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section PolyTimePrimitives

attribute [local fun_prop] encWeightedEdge_u_polyTime encWeightedEdge_v_polyTime
  encWeightedEdge_valU_polyTime encWeightedEdge_valV_polyTime encWeightedEdge_mk_polyTime
  encGraphicalInstance_numAgents_polyTime encGraphicalInstance_edges_polyTime
  encGraphicalInstance_mk_polyTime encGoodPairState_k_polyTime encGoodPairState_types_polyTime
  encGoodPairState_mask_polyTime encGoodPairState_acc_polyTime encGoodPairState_mk_polyTime

/-- `List.range I.numAgents` encoded as binary naturals. -/
theorem computableInPolyTime_rangeAgents :
    ComputableInPolyTime (fun I : EncodedGraphicalInstance => List.range I.numAgents)
      encGraphicalInstance (encList encNat) := by
  have hmap : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => (List.range I.numAgents).map id)
      encGraphicalInstance (encList encNat) :=
    mapWithInput (encA := encUnary) (encB := encNat)
      (unary_range' (encGraphicalInstance_numAgents_polyTime id'))
      (unary_to_binary.comp (snd encGraphicalInstance encUnary))
  exact hmap.of_enc_eq fun I => congrArg (encList encNat) (List.map_id _).symm

@[fun_prop]
theorem computableInPolyTime_edgeValBetween :
    ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × ℕ) × ℕ => edgeValBetween p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphicalInstance encNat) encNat)
      (encOption (encPair encNat encNat)) := by
  simp_rw [edgeValBetween_eq]
  have hfind : ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × ℕ) × ℕ =>
        p.1.1.edges.find? fun e =>
          (decide (e.u = p.1.2) && decide (e.v = p.2)) ||
            (decide (e.u = p.2) && decide (e.v = p.1.2)))
      (encPair (encPair encGraphicalInstance encNat) encNat) (encOption encWeightedEdge) := by
    refine findWithInput (by fun_prop) ?_
    fun_prop
  have hpoly : ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × ℕ) × ℕ =>
        (p.1.1.edges.find? fun e =>
            (decide (e.u = p.1.2) && decide (e.v = p.2)) ||
              (decide (e.u = p.2) && decide (e.v = p.1.2))).elim none fun e =>
          if decide (e.u = p.1.2) then some (e.valU, e.valV) else some (e.valV, e.valU))
      (encPair (encPair encGraphicalInstance encNat) encNat)
      (encOption (encPair encNat encNat)) :=
    optionElimWithInput hfind (const none) (by fun_prop)
  exact hpoly.of_enc_eq fun p => by
    cases p.1.1.edges.find? _ <;> rfl

@[fun_prop]
theorem computableInPolyTime_agentType :
    ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => agentType p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphicalInstance (encList encNat)) encNat) encAgentType := by
  simp_rw [agentType_eq]
  refine mapWithInput (by fun_prop) ?_
  have h : ComputableInPolyTime
      (fun q : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => ((q.1.1.1, q.1.2), q.2))
      (encPair (encPair (encPair encGraphicalInstance (encList encNat)) encNat) encNat)
      (encPair (encPair encGraphicalInstance encNat) encNat) := by fun_prop
  exact computableInPolyTime_edgeValBetween.comp h

@[fun_prop]
theorem computableInPolyTime_indepAgents :
    ComputableInPolyTime (fun p : EncodedGraphicalInstance × List ℕ => indepAgents p.1 p.2)
      (encPair encGraphicalInstance (encList encNat)) (encList encNat) := by
  simp_rw [indepAgents_eq]
  refine filterWithInput (computableInPolyTime_rangeAgents.comp (fst _ _)) ?_
  exact bool_not.comp (decide_mem ((snd _ _).comp (fst _ _)) (snd _ _))

@[fun_prop]
theorem computableInPolyTime_observedTypes :
    ComputableInPolyTime (fun p : EncodedGraphicalInstance × List ℕ => observedTypes p.1 p.2)
      (encPair encGraphicalInstance (encList encNat)) (encList encAgentType) := by
  simp_rw [observedTypes_eq]
  refine (computableInPolyTime_dedupList encAgentType).comp ?_
  exact mapWithInput computableInPolyTime_indepAgents computableInPolyTime_agentType

private theorem enc_max_option_bound (τ : AgentType) :
    ∀ acc : ℕ, ∀ o ∈ τ,
      (encNat (match o with
        | none => acc
        | some p => if decide (acc ≤ p.1) then p.1 else acc)).length ≤
        max (encNat acc).length (encAgentType τ).length := by
  intro acc o ho
  cases o with
  | none => exact le_max_left _ _
  | some p =>
    dsimp only
    split_ifs
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : (encNat p.1).length ≤ (encOption (encPair encNat encNat) (some p)).length := by
        simp only [encOption_some, encPair_apply, List.length_cons, List.length_append,
          length_frame]
        omega
      exact h1.trans (length_le_encList_of_mem (encOption (encPair encNat encNat)) ho)
    · exact le_max_left _ _

@[fun_prop]
theorem computableInPolyTime_typeMaxSelf :
    ComputableInPolyTime typeMaxSelf encAgentType encNat := by
  change ComputableInPolyTime (fun τ => typeMaxSelf τ) encAgentType encNat
  simp_rw [typeMaxSelf_eq]
  let step : ℕ → Option (ℕ × ℕ) → ℕ := fun acc o =>
    match o with | none => acc | some p => if decide (acc ≤ p.1) then p.1 else acc
  have hstep : ComputableInPolyTime (fun q : ℕ × Option (ℕ × ℕ) => step q.1 q.2)
      (encPair encNat (encOption (encPair encNat encNat))) encNat := by
    have heq : (fun q : ℕ × Option (ℕ × ℕ) => step q.1 q.2) =
        fun q => q.2.elim q.1 fun p => if decide (q.1 ≤ p.1) then p.1 else q.1 := by
      funext q; cases q.2 <;> rfl
    rw [heq]
    refine optionElimWithInput (snd _ _) (fst _ _) ?_
    exact (binary_le' ((fst _ _).comp (fst _ _)) ((fst _ _).comp (snd _ _))).ite'
      ((fst _ _).comp (snd _ _)) ((fst _ _).comp (fst _ _))
  have hbound : PolyBounded (fun τ : AgentType => (encAgentType τ).length)
      (fun τ : AgentType => (encAgentType τ).length) := id'.polyBounded_length
  have hstates : ∀ τ : AgentType, ∀ i ≤ τ.length,
      (encNat ((τ.take i).foldl step 0)).length ≤ (encAgentType τ).length := by
    intro τ i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi_lt : i < τ.length := by omega
      rw [List.take_succ_eq_append_getElem hi_lt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact (enc_max_option_bound τ _ _ (List.getElem_mem hi_lt)).trans
        (max_le (ih hi_lt.le) le_rfl)
  exact foldl' id' (const 0) hstep hbound hstates

private theorem computableInPolyTime_testBit_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encNat encUnary) encBool := by
  have heq : (fun p : ℕ × ℕ => p.1.testBit p.2) =
      fun p => (encNat p.1).getD p.2 false := by
    funext p; rw [Nat.testBit_eq_inth]; rfl
  rw [heq]
  exact bitsGetDWithInput
    ((of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp (fst _ _))
    (snd _ _) false

@[fun_prop]
theorem computableInPolyTime_typeSelfUtil :
    ComputableInPolyTime (fun p : AgentType × ℕ => typeSelfUtil p.1 p.2)
      (encPair encAgentType encNat) encNat := by
  simp_rw [typeSelfUtil_eq]
  refine binary_sum.comp ?_
  have hzip : ComputableInPolyTime
      (fun p : AgentType × ℕ => p.1.zipIdx)
      (encPair encAgentType encNat)
      (encList (encPair (encOption (encPair encNat encNat)) encUnary)) :=
    (ComputableInPolyTime.zipIdx (enc := encOption (encPair encNat encNat))).comp (fst _ _)
  refine mapWithInput hzip ?_
  have hbit : ComputableInPolyTime
      (fun q : (AgentType × ℕ) × (Option (ℕ × ℕ) × ℕ) => q.1.2.testBit q.2.2)
      (encPair (encPair encAgentType encNat) (encPair (encOption (encPair encNat encNat)) encUnary))
      encBool :=
    computableInPolyTime_testBit_unary.comp
      (((snd _ _).comp (fst _ _)).prod ((snd _ _).comp (snd _ _)))
  have hval : ComputableInPolyTime
      (fun q : (AgentType × ℕ) × (Option (ℕ × ℕ) × ℕ) =>
        match q.2.1 with | none => 0 | some p => p.1)
      (encPair (encPair encAgentType encNat) (encPair (encOption (encPair encNat encNat)) encUnary))
      encNat := by
    have heq :
        (fun q : (AgentType × ℕ) × (Option (ℕ × ℕ) × ℕ) =>
          match q.2.1 with | none => 0 | some p => p.1) =
        fun q => q.2.1.elim 0 fun p => p.1 := by
      funext q; cases q.2.1 <;> rfl
    rw [heq]
    exact optionElimWithInput ((fst _ _).comp (snd _ _)) (const 0) ((fst _ _).comp (snd _ _))
  exact hbit.ite' hval (const 0)

@[fun_prop]
theorem computableInPolyTime_maskOnlyPresent :
    ComputableInPolyTime (fun p : AgentType × ℕ => maskOnlyPresent p.1 p.2)
      (encPair encAgentType encNat) encBool := by
  simp_rw [maskOnlyPresent_eq]
  have hzip : ComputableInPolyTime
      (fun p : AgentType × ℕ => p.1.zipIdx)
      (encPair encAgentType encNat)
      (encList (encPair (encOption (encPair encNat encNat)) encUnary)) :=
    (ComputableInPolyTime.zipIdx (enc := encOption (encPair encNat encNat))).comp (fst _ _)
  refine allWithInput hzip ?_
  have hbit : ComputableInPolyTime
      (fun q : (AgentType × ℕ) × (Option (ℕ × ℕ) × ℕ) => q.1.2.testBit q.2.2)
      (encPair (encPair encAgentType encNat) (encPair (encOption (encPair encNat encNat)) encUnary))
      encBool :=
    computableInPolyTime_testBit_unary.comp
      (((snd _ _).comp (fst _ _)).prod ((snd _ _).comp (snd _ _)))
  exact bool_or' (bool_not.comp hbit) (optionIsSome ((fst _ _).comp (snd _ _)))

@[fun_prop]
theorem computableInPolyTime_isGoodMask :
    ComputableInPolyTime (fun p : AgentType × ℕ => isGoodMask p.1 p.2)
      (encPair encAgentType encNat) encBool := by
  simp_rw [isGoodMask_eq]
  exact bool_and' computableInPolyTime_maskOnlyPresent
    (binary_le' (computableInPolyTime_typeMaxSelf.comp (fst _ _))
      computableInPolyTime_typeSelfUtil)

@[fun_prop]
theorem computableInPolyTime_crossUtil :
    ComputableInPolyTime (fun p : ℕ × (AgentType × ℕ) => crossUtil p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encAgentType encNat)) encNat := by
  simp_rw [crossUtil_eq]
  have hbit : ComputableInPolyTime
      (fun p : ℕ × (AgentType × ℕ) => p.2.2.testBit p.1)
      (encPair encUnary (encPair encAgentType encNat)) encBool :=
    computableInPolyTime_testBit_unary.comp (((snd _ _).comp (snd _ _)).prod (fst _ _))
  have hget : ComputableInPolyTime
      (fun p : ℕ × (AgentType × ℕ) => p.2.1.getD p.1 none)
      (encPair encUnary (encPair encAgentType encNat)) (encOption (encPair encNat encNat)) :=
    (listGetD (encA := encOption (encPair encNat encNat)) none).comp
      (((fst _ _).comp (snd _ _)).prod (fst _ _))
  have hval : ComputableInPolyTime
      (fun p : ℕ × (AgentType × ℕ) =>
        match p.2.1.getD p.1 none with | none => 0 | some q => q.2)
      (encPair encUnary (encPair encAgentType encNat)) encNat := by
    have heq :
        (fun p : ℕ × (AgentType × ℕ) =>
          match p.2.1.getD p.1 none with | none => 0 | some q => q.2) =
        fun p => (p.2.1.getD p.1 none).elim 0 fun q => q.2 := by
      funext p; cases p.2.1.getD p.1 none <;> rfl
    rw [heq]
    exact optionElimWithInput hget (const 0) ((snd _ _).comp (snd _ _))
  exact hbit.ite' (const 0) hval

@[fun_prop]
theorem computableInPolyTime_gpInit :
    ComputableInPolyTime gpInit
      (encPair encGraphicalInstance (encList encNat)) encGoodPairState := by
  change ComputableInPolyTime (fun p => gpInit p) _ _
  simp_rw [gpInit_eq]
  exact encGoodPairState_mk_polyTime ((length_list encNat).comp (snd _ _))
    computableInPolyTime_observedTypes (const 0) (const [])

@[fun_prop]
theorem computableInPolyTime_gpStep :
    ComputableInPolyTime gpStep encGoodPairState (encOption encGoodPairState) := by
  change ComputableInPolyTime (fun s => gpStep s) _ _
  simp_rw [gpStep_eq]
  have hsz : ComputableInPolyTime (fun s : GoodPairState => decide (s.mask.size ≤ s.k))
      encGoodPairState encBool :=
    unary_le.comp ((binary_size.comp (by fun_prop)).prod (by fun_prop))
  have hfilt : ComputableInPolyTime
      (fun s : GoodPairState => s.types.filter fun τ => isGoodMask τ s.mask)
      encGoodPairState (encList encAgentType) := by
    refine filterWithInput (by fun_prop) ?_
    exact computableInPolyTime_isGoodMask.comp
      ((snd _ _).prod ((encGoodPairState_mask_polyTime id').comp (fst _ _)))
  have hadded : ComputableInPolyTime
      (fun s : GoodPairState =>
        (s.types.filter fun τ => isGoodMask τ s.mask).map fun τ => (τ, s.mask))
      encGoodPairState (encList (encPair encAgentType encNat)) :=
    mapWithInput hfilt ((snd _ _).prod ((encGoodPairState_mask_polyTime id').comp (fst _ _)))
  have hnext : ComputableInPolyTime
      (fun s : GoodPairState => some (GoodPairState.mk s.k s.types (s.mask + 1)
        (s.acc ++ (s.types.filter fun τ => isGoodMask τ s.mask).map fun τ => (τ, s.mask))))
      encGoodPairState (encOption encGoodPairState) :=
    (optionSome encGoodPairState).comp
      (encGoodPairState_mk_polyTime (by fun_prop) (by fun_prop)
        (binary_add' (by fun_prop) (const 1))
        ((listAppend (encPair encAgentType encNat)).comp
          ((encGoodPairState_acc_polyTime id').prod hadded)))
  exact hsz.ite' hnext (const none)

@[fun_prop]
theorem computableInPolyTime_edgesInS :
    ComputableInPolyTime (fun p : EncodedGraphicalInstance × List ℕ => edgesInS p.1 p.2)
      (encPair encGraphicalInstance (encList encNat)) (encList encWeightedEdge) := by
  simp_rw [edgesInS_eq]
  refine filterWithInput (by fun_prop) ?_
  exact bool_and'
    (decide_mem ((snd _ _).comp (fst _ _)) (encWeightedEdge_u_polyTime (snd _ _)))
    (decide_mem ((snd _ _).comp (fst _ _)) (encWeightedEdge_v_polyTime (snd _ _)))

@[fun_prop]
theorem computableInPolyTime_agentMaxVal :
    ComputableInPolyTime (fun p : EncodedGraphicalInstance × ℕ => agentMaxVal p.1 p.2)
      (encPair encGraphicalInstance encNat) encNat := by
  simp_rw [agentMaxVal_eq]
  let step : ℕ → ℕ → WeightedEdge → ℕ := fun a acc e =>
    if decide (e.u = a) then (if decide (acc ≤ e.valU) then e.valU else acc)
    else if decide (e.v = a) then (if decide (acc ≤ e.valV) then e.valV else acc)
    else acc
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × WeightedEdge => step q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encWeightedEdge) encNat := by
    have hacc : ComputableInPolyTime (fun q : (ℕ × ℕ) × WeightedEdge => q.1.2)
        (encPair (encPair encNat encNat) encWeightedEdge) encNat := by fun_prop
    have ha : ComputableInPolyTime (fun q : (ℕ × ℕ) × WeightedEdge => q.1.1)
        (encPair (encPair encNat encNat) encWeightedEdge) encNat := by fun_prop
    have hu : ComputableInPolyTime (fun q : (ℕ × ℕ) × WeightedEdge => q.2.u)
        (encPair (encPair encNat encNat) encWeightedEdge) encNat := by fun_prop
    have hv : ComputableInPolyTime (fun q : (ℕ × ℕ) × WeightedEdge => q.2.v)
        (encPair (encPair encNat encNat) encWeightedEdge) encNat := by fun_prop
    have hvalU : ComputableInPolyTime (fun q : (ℕ × ℕ) × WeightedEdge => q.2.valU)
        (encPair (encPair encNat encNat) encWeightedEdge) encNat := by fun_prop
    have hvalV : ComputableInPolyTime (fun q : (ℕ × ℕ) × WeightedEdge => q.2.valV)
        (encPair (encPair encNat encNat) encWeightedEdge) encNat := by fun_prop
    exact (hu.decide_eq' ha).ite'
      ((binary_le' hacc hvalU).ite' hvalU hacc)
      ((hv.decide_eq' ha).ite' ((binary_le' hacc hvalV).ite' hvalV hacc) hacc)
  have hbound : PolyBounded
      (fun p : EncodedGraphicalInstance × ℕ => (encPair encGraphicalInstance encNat p).length)
      (fun p : EncodedGraphicalInstance × ℕ => (encPair encGraphicalInstance encNat p).length) :=
    id'.polyBounded_length
  have hstates : ∀ p : EncodedGraphicalInstance × ℕ, ∀ i ≤ p.1.edges.length,
      (encNat ((p.1.edges.take i).foldl (step p.2) 0)).length ≤
        (encPair encGraphicalInstance encNat p).length := by
    intro p i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi_lt : i < p.1.edges.length := by omega
      rw [List.take_succ_eq_append_getElem hi_lt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      have hprev := ih hi_lt.le
      set e := p.1.edges[i]
      have he : e ∈ p.1.edges := List.getElem_mem hi_lt
      have he_len : (encWeightedEdge e).length ≤
          (encPair encGraphicalInstance encNat p).length := by
        have h1 := length_le_encList_of_mem encWeightedEdge he
        have h2 : (encList encWeightedEdge p.1.edges).length ≤
            (encGraphicalInstance p.1).length := by
          rw [encGraphicalInstance_apply, length_encPair]; dsimp only; omega
        have h3 : (encGraphicalInstance p.1).length ≤
            (encPair encGraphicalInstance encNat p).length := by
          rw [length_encPair]; omega
        omega
      have hvU : (encNat e.valU).length ≤ (encWeightedEdge e).length := by
        rw [encWeightedEdge_apply, length_encPair, length_encPair, length_encPair]
        dsimp only; omega
      have hvV : (encNat e.valV).length ≤ (encWeightedEdge e).length := by
        rw [encWeightedEdge_apply, length_encPair, length_encPair, length_encPair]
        dsimp only; omega
      dsimp only [step]
      split_ifs <;> omega
  exact foldlWith (snd _ _) (by fun_prop) (const 0) hstep hbound hstates

private theorem computableInPolyTime_mkInequality :
    ComputableInPolyTime
      (fun p : List ℤ × ℤ => (⟨p.1, p.2⟩ : IntegerProgram.Inequality))
      (encPair (encList encIntBin) encIntBin) IntegerProgram.encInequality :=
  ComputableInPolyTime.of_eq fun _ => (IntegerProgram.encInequality_apply _).symm

private theorem computableInPolyTime_mkIntegerProgram :
    ComputableInPolyTime
      (fun p : ℕ × List IntegerProgram.Inequality => (⟨p.1, p.2⟩ : IntegerProgram))
      (encPair encUnary (encList IntegerProgram.encInequality)) IntegerProgram.enc :=
  ComputableInPolyTime.of_eq fun _ => (IntegerProgram.enc_apply _).symm

private theorem computableInPolyTime_vcNonnegX :
    ComputableInPolyTime (fun p : ℕ × ℕ => vcNonnegX p.1 p.2)
      (encPair encUnary encUnary) (encList IntegerProgram.encInequality) := by
  simp_rw [vcNonnegX_eq]
  refine mapWithInput (range.comp (fst _ _)) ?_
  refine computableInPolyTime_mkInequality.comp (ComputableInPolyTime.prod ?_ (const (0 : ℤ)))
  refine mapWithInput (range.comp (unary_add.comp (fst _ _))) ?_
  exact ((snd _ _).decide_eq' ((snd _ _).comp (fst _ _))).ite' (const (-1 : ℤ)) (const (0 : ℤ))

private theorem computableInPolyTime_vcNonnegY :
    ComputableInPolyTime (fun p : ℕ × ℕ => vcNonnegY p.1 p.2)
      (encPair encUnary encUnary) (encList IntegerProgram.encInequality) := by
  simp_rw [vcNonnegY_eq]
  refine mapWithInput (range.comp (snd _ _)) ?_
  refine computableInPolyTime_mkInequality.comp (ComputableInPolyTime.prod ?_ (const (0 : ℤ)))
  refine mapWithInput (range.comp (unary_add.comp (fst _ _))) ?_
  have hidx : ComputableInPolyTime (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.1.1 + t.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    unary_add.comp (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _)))
  exact ((snd _ _).decide_eq' hidx).ite' (const (-1 : ℤ)) (const (0 : ℤ))

private theorem computableInPolyTime_vcUpperY :
    ComputableInPolyTime (fun p : ℕ × ℕ => vcUpperY p.1 p.2)
      (encPair encUnary encUnary) (encList IntegerProgram.encInequality) := by
  simp_rw [vcUpperY_eq]
  refine mapWithInput (range.comp (snd _ _)) ?_
  refine computableInPolyTime_mkInequality.comp (ComputableInPolyTime.prod ?_ (const (1 : ℤ)))
  refine mapWithInput (range.comp (unary_add.comp (fst _ _))) ?_
  have hidx : ComputableInPolyTime (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.1.1 + t.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    unary_add.comp (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _)))
  exact ((snd _ _).decide_eq' hidx).ite' (const (1 : ℤ)) (const (0 : ℤ))

private theorem computableInPolyTime_vcTypeUpper :
    ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        vcTypeUpper q.1.1 q.1.2 q.2)
      (encPair (encPair encGraphicalInstance (encList encNat))
        (encList (encPair encAgentType encNat)))
      (encList IntegerProgram.encInequality) := by
  simp_rw [vcTypeUpper_eq]
  let encQ := encPair (encPair encGraphicalInstance (encList encNat))
    (encList (encPair encAgentType encNat))
  have htypes : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        observedTypes q.1.1 q.1.2) encQ (encList encAgentType) :=
    computableInPolyTime_observedTypes.comp (fst _ _)
  have hind : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        indepAgents q.1.1 q.1.2) encQ (encList encNat) :=
    computableInPolyTime_indepAgents.comp (fst _ _)
  have hn2 : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        (edgesInS q.1.1 q.1.2).length) encQ encUnary :=
    (length_list encWeightedEdge).comp (computableInPolyTime_edgesInS.comp (fst _ _))
  refine mapWithInput htypes ?_
  have hcnt : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType =>
        (indepAgents t.1.1.1 t.1.1.2).countP fun v => decide (agentType t.1.1.1 t.1.1.2 v = t.2))
      (encPair encQ encAgentType) encUnary := by
    refine countPWithInput (hind.comp (fst _ _)) ?_
    have htype_v : ComputableInPolyTime
        (fun u : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType) × ℕ =>
          agentType u.1.1.1.1 u.1.1.1.2 u.2)
        (encPair (encPair encQ encAgentType) encNat) encAgentType :=
      computableInPolyTime_agentType.comp
        (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _))
    exact htype_v.decide_eq' ((snd _ _).comp (fst _ _))
  have hlhs : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType =>
        t.1.2.map fun p => if decide (p.1 = t.2) then (1 : ℤ) else 0)
      (encPair encQ encAgentType) (encList encIntBin) := by
    refine mapWithInput ((snd _ _).comp (fst _ _)) ?_
    exact (((fst _ _).comp (snd _ _)).decide_eq' ((snd _ _).comp (fst _ _))).ite'
      (const (1 : ℤ)) (const (0 : ℤ))
  have hrep0 : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType =>
        List.replicate (edgesInS t.1.1.1 t.1.1.2).length (0 : ℤ))
      (encPair encQ encAgentType) (encList encIntBin) :=
    replicate (hn2.comp (fst _ _)) (const (0 : ℤ))
  exact computableInPolyTime_mkInequality.comp
    (((listAppend encIntBin).comp (hlhs.prod hrep0)).prod (intBin_natCast_unary.comp hcnt))

private theorem computableInPolyTime_vcTypeLower :
    ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        vcTypeLower q.1.1 q.1.2 q.2)
      (encPair (encPair encGraphicalInstance (encList encNat))
        (encList (encPair encAgentType encNat)))
      (encList IntegerProgram.encInequality) := by
  simp_rw [vcTypeLower_eq]
  let encQ := encPair (encPair encGraphicalInstance (encList encNat))
    (encList (encPair encAgentType encNat))
  have htypes : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        observedTypes q.1.1 q.1.2) encQ (encList encAgentType) :=
    computableInPolyTime_observedTypes.comp (fst _ _)
  have hind : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        indepAgents q.1.1 q.1.2) encQ (encList encNat) :=
    computableInPolyTime_indepAgents.comp (fst _ _)
  have hn2 : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        (edgesInS q.1.1 q.1.2).length) encQ encUnary :=
    (length_list encWeightedEdge).comp (computableInPolyTime_edgesInS.comp (fst _ _))
  refine mapWithInput htypes ?_
  have hcnt : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType =>
        (indepAgents t.1.1.1 t.1.1.2).countP fun v => decide (agentType t.1.1.1 t.1.1.2 v = t.2))
      (encPair encQ encAgentType) encUnary := by
    refine countPWithInput (hind.comp (fst _ _)) ?_
    have htype_v : ComputableInPolyTime
        (fun u : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType) × ℕ =>
          agentType u.1.1.1.1 u.1.1.1.2 u.2)
        (encPair (encPair encQ encAgentType) encNat) encAgentType :=
      computableInPolyTime_agentType.comp
        (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _))
    exact htype_v.decide_eq' ((snd _ _).comp (fst _ _))
  have hlhs : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType =>
        t.1.2.map fun p => if decide (p.1 = t.2) then (-1 : ℤ) else 0)
      (encPair encQ encAgentType) (encList encIntBin) := by
    refine mapWithInput ((snd _ _).comp (fst _ _)) ?_
    exact (((fst _ _).comp (snd _ _)).decide_eq' ((snd _ _).comp (fst _ _))).ite'
      (const (-1 : ℤ)) (const (0 : ℤ))
  have hrep0 : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × AgentType =>
        List.replicate (edgesInS t.1.1.1 t.1.1.2).length (0 : ℤ))
      (encPair encQ encAgentType) (encList encIntBin) :=
    replicate (hn2.comp (fst _ _)) (const (0 : ℤ))
  exact computableInPolyTime_mkInequality.comp
    (((listAppend encIntBin).comp (hlhs.prod hrep0)).prod
      (intBin_neg.comp (intBin_natCast_unary.comp hcnt)))

section PolyCoverEF

attribute [local irreducible] crossUtil edgesInS agentMaxVal

private theorem computableInPolyTime_vcCoverEF :
    ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        vcCoverEF q.1.1 q.1.2 q.2)
      (encPair (encPair encGraphicalInstance (encList encNat))
        (encList (encPair encAgentType encNat)))
      (encList IntegerProgram.encInequality) := by
  simp_rw [vcCoverEF_eq]
  let encQ := encPair (encPair encGraphicalInstance (encList encNat))
    (encList (encPair encAgentType encNat))
  have heS : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        edgesInS q.1.1 q.1.2) encQ (encList encWeightedEdge) :=
    computableInPolyTime_edgesInS.comp (fst _ _)
  have hzip : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) => q.1.2.zipIdx)
      encQ (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx (enc := encNat)).comp ((snd _ _).comp (fst _ _))
  refine mapWithInput hzip ?_
  have hX : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ) =>
        t.1.2.map fun p => -((crossUtil t.2.2 p.1 p.2 : ℕ) : ℤ))
      (encPair encQ (encPair encNat encUnary)) (encList encIntBin) := by
    refine mapWithInput ((snd _ _).comp (fst _ _)) ?_
    exact intBin_neg.comp (intBin_natCast.comp
      (computableInPolyTime_crossUtil.comp
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod (snd _ _))))
  have hY : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ) =>
        (edgesInS t.1.1.1 t.1.1.2).map fun e =>
          if decide (e.u = t.2.1) then -((e.valU : ℕ) : ℤ)
          else if decide (e.v = t.2.1) then ((e.valV : ℕ) : ℤ)
          else 0)
      (encPair encQ (encPair encNat encUnary)) (encList encIntBin) := by
    refine mapWithInput (heS.comp (fst _ _)) ?_
    have hs : ComputableInPolyTime
        (fun u : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ)) ×
            WeightedEdge => u.1.2.1)
        (encPair (encPair encQ (encPair encNat encUnary)) encWeightedEdge) encNat :=
      (fst _ _).comp ((snd _ _).comp (fst _ _))
    have hu : ComputableInPolyTime
        (fun u : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ)) ×
            WeightedEdge => u.2.u)
        (encPair (encPair encQ (encPair encNat encUnary)) encWeightedEdge) encNat :=
      encWeightedEdge_u_polyTime (snd _ _)
    have hv : ComputableInPolyTime
        (fun u : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ)) ×
            WeightedEdge => u.2.v)
        (encPair (encPair encQ (encPair encNat encUnary)) encWeightedEdge) encNat :=
      encWeightedEdge_v_polyTime (snd _ _)
    exact (hu.decide_eq' hs).ite'
      (intBin_neg.comp (intBin_natCast.comp (encWeightedEdge_valU_polyTime (snd _ _))))
      ((hv.decide_eq' hs).ite' (intBin_natCast.comp (encWeightedEdge_valV_polyTime (snd _ _)))
        (const (0 : ℤ)))
  have hsumV : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ) =>
        ((edgesInS t.1.1.1 t.1.1.2).map fun e =>
          if decide (e.v = t.2.1) then e.valV else 0).sum)
      (encPair encQ (encPair encNat encUnary)) encNat := by
    refine binary_sum.comp (mapWithInput (heS.comp (fst _ _)) ?_)
    have hs : ComputableInPolyTime
        (fun u : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ)) ×
            WeightedEdge => u.1.2.1)
        (encPair (encPair encQ (encPair encNat encUnary)) encWeightedEdge) encNat :=
      (fst _ _).comp ((snd _ _).comp (fst _ _))
    exact ((encWeightedEdge_v_polyTime (snd _ _)).decide_eq' hs).ite'
      (encWeightedEdge_valV_polyTime (snd _ _)) (const 0)
  have hmaxS : ComputableInPolyTime
      (fun t : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × (ℕ × ℕ) =>
        agentMaxVal t.1.1.1 t.2.1)
      (encPair encQ (encPair encNat encUnary)) encNat :=
    computableInPolyTime_agentMaxVal.comp
      (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))
  exact computableInPolyTime_mkInequality.comp
    (((listAppend encIntBin).comp (hX.prod hY)).prod
      (intBin_sub' (intBin_natCast.comp hsumV) (intBin_natCast.comp hmaxS)))

end PolyCoverEF

section PolyBuildVCILP

attribute [local irreducible] vcNonnegX vcNonnegY vcUpperY vcTypeUpper vcTypeLower vcCoverEF

/-- Polynomial-time certificate for building the VC-ILP from `(I, S, gps)`. -/
@[fun_prop]
theorem computableInPolyTime_buildVCILPFrom :
    ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        buildVCILPFrom q.1.1 q.1.2 q.2)
      (encPair (encPair encGraphicalInstance (encList encNat))
        (encList (encPair encAgentType encNat)))
      IntegerProgram.enc := by
  simp_rw [buildVCILPFrom_eq]
  let encQ := encPair (encPair encGraphicalInstance (encList encNat))
    (encList (encPair encAgentType encNat))
  have hwf : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) => !q.1.1.wellFormedBool)
      encQ encBool :=
    bool_not.comp (EncodedGraphicalInstance.computableInPolyTime_wellFormedBool.comp
      ((fst _ _).comp (fst _ _)))
  have hn1 : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) => q.2.length)
      encQ encUnary := (length_list (encPair encAgentType encNat)).comp (snd _ _)
  have hn2 : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        (edgesInS q.1.1 q.1.2).length) encQ encUnary :=
    (length_list encWeightedEdge).comp (computableInPolyTime_edgesInS.comp (fst _ _))
  have hn12 : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        (q.2.length, (edgesInS q.1.1 q.1.2).length)) encQ (encPair encUnary encUnary) :=
    hn1.prod hn2
  have hnVars : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ) =>
        q.2.length + (edgesInS q.1.1 q.1.2).length) encQ encUnary :=
    unary_add.comp hn12
  have app := listAppend IntegerProgram.encInequality
  have h1 := computableInPolyTime_vcNonnegX.comp hn12
  have h2 := computableInPolyTime_vcNonnegY.comp hn12
  have h3 := computableInPolyTime_vcUpperY.comp hn12
  have h4 := computableInPolyTime_vcTypeUpper
  have h5 := computableInPolyTime_vcTypeLower
  have h6 := computableInPolyTime_vcCoverEF
  have hall :=
    app.comp ((app.comp ((app.comp ((app.comp ((app.comp (h1.prod h2)).prod h3)).prod h4)).prod
      h5)).prod h6)
  exact hwf.ite' (const (⟨0, []⟩ : IntegerProgram))
    (computableInPolyTime_mkIntegerProgram.comp (hnVars.prod hall))

end PolyBuildVCILP

@[fun_prop]
theorem computableInPolyTime_selectMaskForRank :
    ComputableInPolyTime
      (fun q : ((List (AgentType × ℕ) × List ℤ) × AgentType) × ℕ =>
        selectMaskForRank q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList (encPair encAgentType encNat)) (encList encIntBin))
        encAgentType) encNat)
      encNat := by
  simp_rw [selectMaskForRank_eq]
  let encIn := encPair (encPair (encPair (encList (encPair encAgentType encNat))
    (encList encIntBin)) encAgentType) encNat
  let encAcc := encPair (encPair encBool encNat) encNat
  let encElem := encPair (encPair encAgentType encNat) encIntBin
  let step : AgentType → ((Bool × ℕ) × ℕ) → ((AgentType × ℕ) × ℤ) → ((Bool × ℕ) × ℕ) :=
    fun τ acc q =>
      if !acc.1.1 && decide (q.1.1 = τ) then
        let c := q.2.toNat
        if decide (acc.1.2 < c) then ((true, acc.1.2), q.1.2)
        else ((false, acc.1.2 - c), acc.2)
      else acc
  have hstep : ComputableInPolyTime
      (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) => step p.1.1 p.1.2 p.2)
      (encPair (encPair encAgentType encAcc) encElem) encAcc := by
    have hacc : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) => p.1.2)
        (encPair (encPair encAgentType encAcc) encElem) encAcc := (snd _ _).comp (fst _ _)
    have hfound : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) => p.1.2.1.1)
        (encPair (encPair encAgentType encAcc) encElem) encBool :=
      (fst _ _).comp ((fst _ _).comp hacc)
    have hrem : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) => p.1.2.1.2)
        (encPair (encPair encAgentType encAcc) encElem) encNat :=
      (snd _ _).comp ((fst _ _).comp hacc)
    have hch : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) => p.1.2.2)
        (encPair (encPair encAgentType encAcc) encElem) encNat :=
      (snd _ _).comp hacc
    have hc : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) => p.2.2.toNat)
        (encPair (encPair encAgentType encAcc) encElem) encNat :=
      intBin_toNat.comp ((snd _ _).comp (snd _ _))
    have hmask : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) => p.2.1.2)
        (encPair (encPair encAgentType encAcc) encElem) encNat :=
      (snd _ _).comp ((fst _ _).comp (snd _ _))
    have hcond1 : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) =>
          !p.1.2.1.1 && decide (p.2.1.1 = p.1.1))
        (encPair (encPair encAgentType encAcc) encElem) encBool :=
      bool_and' (bool_not.comp hfound)
        (((fst _ _).comp ((fst _ _).comp (snd _ _))).decide_eq' ((fst _ _).comp (fst _ _)))
    have hcond2 : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) =>
          decide (p.1.2.1.2 < p.2.2.toNat))
        (encPair (encPair encAgentType encAcc) encElem) encBool :=
      binary_lt' hrem hc
    have hb1 : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) =>
          ((true, p.1.2.1.2), p.2.1.2))
        (encPair (encPair encAgentType encAcc) encElem) encAcc :=
      ((const true).prod hrem).prod hmask
    have hb2 : ComputableInPolyTime
        (fun p : (AgentType × ((Bool × ℕ) × ℕ)) × ((AgentType × ℕ) × ℤ) =>
          ((false, p.1.2.1.2 - p.2.2.toNat), p.1.2.2))
        (encPair (encPair encAgentType encAcc) encElem) encAcc :=
      ((const false).prod (binary_sub' hrem hc)).prod hch
    exact hcond1.ite' (hcond2.ite' hb1 hb2) hacc
  have hacc_len : ∀ (b : Bool) (rem ch : ℕ),
      (encAcc ((b, rem), ch)).length ≤ 2 * (encNat rem).length + (encNat ch).length + 10 := by
    intro b rem ch
    dsimp only [encAcc]
    rw [length_encPair, length_encPair]
    simp only [encBool_apply, List.length_singleton]
    omega
  have hfold : ComputableInPolyTime
      (fun q : ((List (AgentType × ℕ) × List ℤ) × AgentType) × ℕ =>
        (q.1.1.1.zip q.1.1.2).foldl (step q.1.2) ((false, q.2), 0))
      encIn encAcc := by
    have hbound : PolyBounded (fun q => (encIn q).length)
        (fun q => 3 * (encIn q).length + 10) :=
      ((PolyBounded.const 3).mul id'.polyBounded_length).add (.const 10)
    have hzip : ComputableInPolyTime
        (fun q : ((List (AgentType × ℕ) × List ℤ) × AgentType) × ℕ => q.1.1.1.zip q.1.1.2)
        encIn (encList encElem) :=
      (zip (encPair encAgentType encNat) encIntBin).comp
        (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod
          ((snd _ _).comp ((fst _ _).comp (fst _ _))))
    have hinit : ComputableInPolyTime
        (fun q : ((List (AgentType × ℕ) × List ℤ) × AgentType) × ℕ => ((false, q.2), 0))
        encIn encAcc := ((const false).prod (snd _ _)).prod (const 0)
    have hstates_inv : ∀ q : ((List (AgentType × ℕ) × List ℤ) × AgentType) × ℕ,
        ∀ i ≤ (q.1.1.1.zip q.1.1.2).length,
          let acc := ((q.1.1.1.zip q.1.1.2).take i).foldl (step q.1.2) ((false, q.2), 0)
          (encNat acc.1.2).length ≤ (encIn q).length ∧
            (encNat acc.2).length ≤ (encIn q).length := by
      intro q i hi
      induction i with
      | zero =>
        simp only [List.take_zero, List.foldl_nil]
        refine ⟨?_, by simp⟩
        dsimp only [encIn]; rw [length_encPair]; omega
      | succ i ih =>
        have hi_lt : i < (q.1.1.1.zip q.1.1.2).length := by omega
        obtain ⟨hrem_le, hch_le⟩ := ih hi_lt.le
        rw [List.take_succ_eq_append_getElem hi_lt, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        set x := (q.1.1.1.zip q.1.1.2)[i]
        have hx : x ∈ q.1.1.1.zip q.1.1.2 := List.getElem_mem hi_lt
        have hmem_gps : x.1 ∈ q.1.1.1 := (List.of_mem_zip hx).1
        have hmask_le : (encNat x.1.2).length ≤ (encIn q).length := by
          have h1 : (encNat x.1.2).length ≤ (encPair encAgentType encNat x.1).length := by
            rw [length_encPair]; omega
          have h2 := length_le_encList_of_mem (encPair encAgentType encNat) hmem_gps
          have h3 : (encList (encPair encAgentType encNat) q.1.1.1).length ≤ (encIn q).length := by
            dsimp only [encIn]
            rw [length_encPair, length_encPair, length_encPair]; omega
          omega
        set prev := ((q.1.1.1.zip q.1.1.2).take i).foldl (step q.1.2) ((false, q.2), 0)
        have hsub_le : (encNat (prev.1.2 - x.2.toNat)).length ≤ (encNat prev.1.2).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size (Nat.sub_le _ _)
        dsimp only [step]
        split_ifs
        · exact ⟨hrem_le, hmask_le⟩
        · exact ⟨hsub_le.trans hrem_le, hch_le⟩
        · exact ⟨hrem_le, hch_le⟩
    refine foldlWith ((snd _ _).comp (fst _ _)) hzip hinit hstep hbound fun q i hi => ?_
    set acc := ((q.1.1.1.zip q.1.1.2).take i).foldl (step q.1.2) ((false, q.2), 0)
    have h12 : (encNat acc.1.2).length ≤ (encIn q).length ∧
        (encNat acc.2).length ≤ (encIn q).length := hstates_inv q i hi
    have hle := hacc_len acc.1.1 acc.1.2 acc.2
    exact hle.trans (by omega)
  exact (snd _ _).comp hfold

@[fun_prop]
theorem computableInPolyTime_assignMaskOfAgent :
    ComputableInPolyTime
      (fun q : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) × ℕ =>
        assignMaskOfAgent q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encGraphicalInstance (encList encNat))
        (encList (encPair encAgentType encNat))) (encList encIntBin)) encNat)
      encNat := by
  simp_rw [assignMaskOfAgent_eq]
  let encIn := encPair (encPair (encPair (encPair encGraphicalInstance (encList encNat))
    (encList (encPair encAgentType encNat))) (encList encIntBin)) encNat
  have hτ : ComputableInPolyTime
      (fun q : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) × ℕ =>
        agentType q.1.1.1.1 q.1.1.1.2 q.2) encIn encAgentType :=
    computableInPolyTime_agentType.comp
      (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _))
  have hrank : ComputableInPolyTime
      (fun q : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) × ℕ =>
        ((indepAgents q.1.1.1.1 q.1.1.1.2).filter fun u =>
          decide (u < q.2) && decide (agentType q.1.1.1.1 q.1.1.1.2 u =
            agentType q.1.1.1.1 q.1.1.1.2 q.2)).length)
      encIn encNat := by
    refine unary_to_binary.comp ((length_list encNat).comp ?_)
    refine filterWithInput (computableInPolyTime_indepAgents.comp
      ((fst _ _).comp ((fst _ _).comp (fst _ _)))) ?_
    have hlt : ComputableInPolyTime
        (fun p : ((((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) × ℕ) ×
            ℕ => decide (p.2 < p.1.2))
        (encPair encIn encNat) encBool :=
      binary_lt' (snd _ _) ((snd _ _).comp (fst _ _))
    have htype_u : ComputableInPolyTime
        (fun p : ((((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) × ℕ) ×
            ℕ => agentType p.1.1.1.1.1 p.1.1.1.1.2 p.2)
        (encPair encIn encNat) encAgentType :=
      computableInPolyTime_agentType.comp
        (((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod (snd _ _))
    exact bool_and' hlt (htype_u.decide_eq' (hτ.comp (fst _ _)))
  exact computableInPolyTime_selectMaskForRank.comp
    (((((snd _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod hτ).prod
      hrank)

section PolyReconstruct

attribute [local irreducible] edgesInS assignMaskOfAgent

/-- Polynomial-time certificate for `reconstructVCOwners`. -/
@[fun_prop]
theorem computableInPolyTime_reconstructVCOwners :
    ComputableInPolyTime
      (fun q : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ =>
        reconstructVCOwners q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraphicalInstance (encList encNat))
        (encList (encPair encAgentType encNat))) (encList encIntBin))
      (encList encNat) := by
  simp_rw [reconstructVCOwners_eq]
  let encIn := encPair (encPair (encPair encGraphicalInstance (encList encNat))
    (encList (encPair encAgentType encNat))) (encList encIntBin)
  have hedges : ComputableInPolyTime
      (fun q : ((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ =>
        q.1.1.1.edges) encIn (encList encWeightedEdge) :=
    encGraphicalInstance_edges_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  refine mapWithInput hedges ?_
  have hS : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => p.1.1.1.2)
      (encPair encIn encWeightedEdge) (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hu : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => p.2.u)
      (encPair encIn encWeightedEdge) encNat := encWeightedEdge_u_polyTime (snd _ _)
  have hv : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => p.2.v)
      (encPair encIn encWeightedEdge) encNat := encWeightedEdge_v_polyTime (snd _ _)
  have huInS : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => decide (p.2.u ∈ p.1.1.1.2))
      (encPair encIn encWeightedEdge) encBool := decide_mem hS hu
  have hvInS : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => decide (p.2.v ∈ p.1.1.1.2))
      (encPair encIn encWeightedEdge) encBool := decide_mem hS hv
  have heS : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => edgesInS p.1.1.1.1 p.1.1.1.2)
      (encPair encIn encWeightedEdge) (encList encWeightedEdge) :=
    computableInPolyTime_edgesInS.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hq : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => (edgesInS p.1.1.1.1 p.1.1.1.2).idxOf p.2)
      (encPair encIn encWeightedEdge) encUnary :=
    idxOfWithInput heS (snd _ _)
  have hn1 : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => p.1.1.2.length)
      (encPair encIn encWeightedEdge) encUnary :=
    (length_list (encPair encAgentType encNat)).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hsol_get : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => p.1.2.getD (p.1.1.2.length + (edgesInS p.1.1.1.1 p.1.1.1.2).idxOf p.2) 0)
      (encPair encIn encWeightedEdge) encIntBin :=
    (listGetD (encA := encIntBin) (0 : ℤ)).comp
      (((snd _ _).comp (fst _ _)).prod (unary_add.comp (hn1.prod hq)))
  have hb1 : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge =>
        if decide (p.1.2.getD (p.1.1.2.length + (edgesInS p.1.1.1.1 p.1.1.1.2).idxOf p.2) 0 = 1)
        then p.2.u else p.2.v)
      (encPair encIn encWeightedEdge) encNat :=
    (hsol_get.decide_eq' (const (1 : ℤ))).ite' hu hv
  have hjU : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => p.1.1.1.2.idxOf p.2.u)
      (encPair encIn encWeightedEdge) encUnary := idxOfWithInput hS hu
  have hjV : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => p.1.1.1.2.idxOf p.2.v)
      (encPair encIn encWeightedEdge) encUnary := idxOfWithInput hS hv
  have hmaskV : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => assignMaskOfAgent p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.v)
      (encPair encIn encWeightedEdge) encNat :=
    computableInPolyTime_assignMaskOfAgent.comp ((fst _ _).prod hv)
  have hmaskU : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge => assignMaskOfAgent p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.u)
      (encPair encIn encWeightedEdge) encNat :=
    computableInPolyTime_assignMaskOfAgent.comp ((fst _ _).prod hu)
  have hb2 : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge =>
        if (assignMaskOfAgent p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.v).testBit
            (p.1.1.1.2.idxOf p.2.u)
        then p.2.v else p.2.u)
      (encPair encIn encWeightedEdge) encNat :=
    (computableInPolyTime_testBit_unary.comp (hmaskV.prod hjU)).ite' hv hu
  have hb3 : ComputableInPolyTime
      (fun p : (((EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)) × List ℤ) ×
          WeightedEdge =>
        if (assignMaskOfAgent p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.u).testBit
            (p.1.1.1.2.idxOf p.2.v)
        then p.2.u else p.2.v)
      (encPair encIn encWeightedEdge) encNat :=
    (computableInPolyTime_testBit_unary.comp (hmaskU.prod hjV)).ite' hu hv
  exact (bool_and' huInS hvInS).ite' hb1 (huInS.ite' hb2 hb3)

end PolyReconstruct

end PolyTimePrimitives

end Papers.arxiv_2410_14272
