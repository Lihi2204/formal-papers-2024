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

public import Papers.arxiv_2410_14272.LenstraLatticeDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomial-Time Certificates for Gram-Matrix LLL and Babai Rounding

Proves multi-tape Turing machine polynomial-time computability (`ComputableInPolyTime`) for
`gramLLL`, `babaiStep`, and `latticeReduceAndRound` (defined in `LenstraLatticeDefs.lean`).
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

/-! ### Structure constructor and projection certificates -/

private theorem poly_reduceRowParams_mk :
    ComputableInPolyTime
      (fun s : (ℕ × List (List ℤ)) × (List (List ℚ) × (ℕ × ℕ)) =>
        ReduceRowParams.mk s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2)
      (encPair (encPair encUnary encIntTable)
        (encPair (encList (encList encRat)) (encPair encNat encUnary)))
      encReduceRowParams := by fun_prop

private theorem poly_reduceRowState_mk :
    ComputableInPolyTime (fun t : (ℕ × Bool) × List (List ℤ) => ReduceRowState.mk t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary encBool) encIntTable) encReduceRowState := by fun_prop

private theorem poly_reduceRowState_out :
    ComputableInPolyTime (fun st : ReduceRowState => (st.ok, st.basis))
      encReduceRowState (encPair encBool encIntTable) := by fun_prop

private theorem poly_reduceRowParams_dim :
    ComputableInPolyTime ReduceRowParams.dim encReduceRowParams encUnary := by fun_prop
private theorem poly_reduceRowParams_gram :
    ComputableInPolyTime ReduceRowParams.gram encReduceRowParams encIntTable := by fun_prop
private theorem poly_reduceRowParams_gs :
    ComputableInPolyTime ReduceRowParams.gs encReduceRowParams (encList (encList encRat)) := by
  fun_prop
private theorem poly_reduceRowParams_maxEntry :
    ComputableInPolyTime ReduceRowParams.maxEntry encReduceRowParams encNat := by fun_prop
private theorem poly_reduceRowParams_rowIdx :
    ComputableInPolyTime ReduceRowParams.rowIdx encReduceRowParams encUnary := by fun_prop
private theorem poly_reduceRowState_rem :
    ComputableInPolyTime ReduceRowState.rem encReduceRowState encUnary := by fun_prop
private theorem poly_reduceRowState_ok :
    ComputableInPolyTime ReduceRowState.ok encReduceRowState encBool := by fun_prop
private theorem poly_reduceRowState_basis :
    ComputableInPolyTime ReduceRowState.basis encReduceRowState encIntTable := by fun_prop

private theorem poly_lllParams_mk :
    ComputableInPolyTime (fun s : (ℕ × List (List ℤ)) × ℕ => LLLParams.mk s.1.1 s.1.2 s.2)
      (encPair (encPair encUnary encIntTable) encNat) encLLLParams := by fun_prop

private theorem poly_lllState_mk :
    ComputableInPolyTime (fun t : ((Bool × Bool) × ℕ) × List (List ℤ) =>
      LLLState.mk t.1.1.1 t.1.1.2 t.1.2 t.2)
      (encPair (encPair (encPair encBool encBool) encUnary) encIntTable) encLLLState := by fun_prop

private theorem poly_lllParams_dim :
    ComputableInPolyTime LLLParams.dim encLLLParams encUnary := by fun_prop
private theorem poly_lllParams_gram :
    ComputableInPolyTime LLLParams.gram encLLLParams encIntTable := by fun_prop
private theorem poly_lllParams_maxEntry :
    ComputableInPolyTime LLLParams.maxEntry encLLLParams encNat := by fun_prop
private theorem poly_lllState_active :
    ComputableInPolyTime LLLState.active encLLLState encBool := by fun_prop
private theorem poly_lllState_ok :
    ComputableInPolyTime LLLState.ok encLLLState encBool := by fun_prop
private theorem poly_lllState_stage :
    ComputableInPolyTime LLLState.stage encLLLState encUnary := by fun_prop
private theorem poly_lllState_basis :
    ComputableInPolyTime LLLState.basis encLLLState encIntTable := by fun_prop

private theorem poly_babaiParams_mk :
    ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × (List (List ℤ) × List (List ℤ))) ×
          (List (List ℚ) × (List ℤ × ℕ))) =>
        BabaiParams.mk s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2.1 s.2.2.1 s.2.2.2)
      (encPair (encPair (encPair encUnary encNat) (encPair encIntTable encIntTable))
        (encPair (encList (encList encRat)) (encPair (encList encIntBin) encNat)))
      encBabaiParams := by fun_prop

private theorem poly_babaiState_mk :
    ComputableInPolyTime (fun s : (ℕ × Bool) × List ℤ => BabaiState.mk s.1.1 s.1.2 s.2)
      (encPair (encPair encUnary encBool) (encList encIntBin)) encBabaiState := by fun_prop

private theorem poly_babaiParams_dim :
    ComputableInPolyTime BabaiParams.dim encBabaiParams encUnary := by fun_prop
private theorem poly_babaiParams_scale :
    ComputableInPolyTime BabaiParams.scale encBabaiParams encNat := by fun_prop
private theorem poly_babaiParams_gram :
    ComputableInPolyTime BabaiParams.gram encBabaiParams encIntTable := by fun_prop
private theorem poly_babaiParams_basisU :
    ComputableInPolyTime BabaiParams.basisU encBabaiParams encIntTable := by fun_prop
private theorem poly_babaiParams_gs :
    ComputableInPolyTime BabaiParams.gs encBabaiParams (encList (encList encRat)) := by fun_prop
private theorem poly_babaiParams_center :
    ComputableInPolyTime BabaiParams.center encBabaiParams (encList encIntBin) := by fun_prop
private theorem poly_babaiParams_maxEntry :
    ComputableInPolyTime BabaiParams.maxEntry encBabaiParams encNat := by fun_prop
private theorem poly_babaiState_rem :
    ComputableInPolyTime BabaiState.rem encBabaiState encUnary := by fun_prop
private theorem poly_babaiState_ok :
    ComputableInPolyTime BabaiState.ok encBabaiState encBool := by fun_prop
private theorem poly_babaiState_z :
    ComputableInPolyTime BabaiState.z encBabaiState (encList encIntBin) := by fun_prop

private theorem poly_latticeInput_dim :
    ComputableInPolyTime LatticeInput.dim encLatticeInput encUnary := by fun_prop
private theorem poly_latticeInput_scale :
    ComputableInPolyTime LatticeInput.scale encLatticeInput encNat := by fun_prop
private theorem poly_latticeInput_shape :
    ComputableInPolyTime LatticeInput.shape encLatticeInput encIntTable := by fun_prop
private theorem poly_latticeInput_center :
    ComputableInPolyTime LatticeInput.center encLatticeInput (encList encIntBin) := by fun_prop

private theorem poly_latticeOutput_mk :
    ComputableInPolyTime
      (fun s : (List ℤ × (List (List ℤ) × List (List ℤ))) × (ℤ × ℤ) =>
        LatticeOutput.mk s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2)
      (encPair (encPair (encList encIntBin) (encPair encIntTable encIntTable))
        (encPair encIntBin encIntBin))
      encLatticeOutput := by fun_prop

section PolyTimeLattice

attribute [local irreducible] encNat encIntBin encUnary encBool encRat
  encReduceRowParams encReduceRowState encLLLParams encLLLState
  encBabaiParams encBabaiState encLatticeInput encLatticeOutput
  invertIntMatRat clearRatMatDenoms gramSchmidtG0 ratQuadFormInt ratRound

private theorem computableInPolyTime_subIntRow :
    ComputableInPolyTime
      (fun t : (ℕ × List (List ℤ)) × ((ℕ × ℕ) × ℤ) =>
        subIntRow t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2)
      (encPair (encPair encUnary encIntTable) (encPair (encPair encUnary encUnary) encIntBin))
      encIntTable := by
  simp_rw [subIntRow_eq]
  set E := encPair (encPair encUnary encIntTable) (encPair (encPair encUnary encUnary) encIntBin)
  have hp : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × ((ℕ × ℕ) × ℤ) => t.1.1)
      E encUnary := (fst _ _).comp (fst _ _)
  refine computableInPolyTime_tabulateTable hp hp ?_
  set ET := encPair (encPair E encUnary) encUnary
  let TI := TableIndex ((ℕ × List (List ℤ)) × ((ℕ × ℕ) × ℤ))
  have hctx : ComputableInPolyTime (fun q : TI => q.ctx) ET E :=
    (fst E encUnary).comp (fst (encPair E encUnary) encUnary)
  have ha : ComputableInPolyTime (fun q : TI => q.row) ET encUnary :=
    (snd E encUnary).comp (fst (encPair E encUnary) encUnary)
  have hb : ComputableInPolyTime (fun q : TI => q.col) ET encUnary :=
    snd (encPair E encUnary) encUnary
  have hU : ComputableInPolyTime (fun q : TI => q.ctx.1.2) ET encIntTable :=
    ((snd _ _).comp (fst _ _)).comp hctx
  have hi : ComputableInPolyTime (fun q : TI => q.ctx.2.1.1) ET encUnary :=
    ((fst _ _).comp ((fst _ _).comp (snd _ _))).comp hctx
  have hj : ComputableInPolyTime (fun q : TI => q.ctx.2.1.2) ET encUnary :=
    ((snd _ _).comp ((fst _ _).comp (snd _ _))).comp hctx
  have hr : ComputableInPolyTime (fun q : TI => q.ctx.2.2) ET encIntBin :=
    ((snd _ _).comp (snd _ _)).comp hctx
  have heq : ComputableInPolyTime (fun q : TI => decide (q.row = q.ctx.2.1.1)) ET encBool :=
    (unary_beq ha hi).of_enc_eq fun _ => by congr 1
  have hthen := intBin_sub' (computableInPolyTime_rowEntry hU hi hb)
    (intBin_mul' hr (computableInPolyTime_rowEntry hU hj hb))
  have helse := computableInPolyTime_rowEntry hU ha hb
  exact (ite' heq hthen helse).of_enc_eq fun q => by
    congr 1; by_cases h : q.row = q.ctx.2.1.1 <;> simp [h]

private theorem computableInPolyTime_swapIntRows :
    ComputableInPolyTime
      (fun t : (ℕ × List (List ℤ)) × (ℕ × ℕ) => swapIntRows t.1.1 t.1.2 t.2.1 t.2.2)
      (encPair (encPair encUnary encIntTable) (encPair encUnary encUnary)) encIntTable := by
  simp_rw [swapIntRows_eq]
  set E := encPair (encPair encUnary encIntTable) (encPair encUnary encUnary)
  have hp : ComputableInPolyTime (fun t : (ℕ × List (List ℤ)) × (ℕ × ℕ) => t.1.1) E encUnary :=
    (fst _ _).comp (fst _ _)
  refine computableInPolyTime_tabulateTable hp hp ?_
  set ET := encPair (encPair E encUnary) encUnary
  let TI := TableIndex ((ℕ × List (List ℤ)) × (ℕ × ℕ))
  have hctx : ComputableInPolyTime (fun q : TI => q.ctx) ET E :=
    (fst E encUnary).comp (fst (encPair E encUnary) encUnary)
  have ha : ComputableInPolyTime (fun q : TI => q.row) ET encUnary :=
    (snd E encUnary).comp (fst (encPair E encUnary) encUnary)
  have hb : ComputableInPolyTime (fun q : TI => q.col) ET encUnary :=
    snd (encPair E encUnary) encUnary
  have hU : ComputableInPolyTime (fun q : TI => q.ctx.1.2) ET encIntTable :=
    ((snd _ _).comp (fst _ _)).comp hctx
  have hi : ComputableInPolyTime (fun q : TI => q.ctx.2.1) ET encUnary :=
    ((fst _ _).comp (snd _ _)).comp hctx
  have hj : ComputableInPolyTime (fun q : TI => q.ctx.2.2) ET encUnary :=
    ((snd _ _).comp (snd _ _)).comp hctx
  have heq1 : ComputableInPolyTime (fun q : TI => decide (q.row = q.ctx.2.1)) ET encBool :=
    (unary_beq ha hi).of_enc_eq fun _ => by congr 1
  have heq2 : ComputableInPolyTime (fun q : TI => decide (q.row = q.ctx.2.2)) ET encBool :=
    (unary_beq ha hj).of_enc_eq fun _ => by congr 1
  exact (ite' heq1 (computableInPolyTime_rowEntry hU hj hb)
    (ite' heq2 (computableInPolyTime_rowEntry hU hi hb)
      (computableInPolyTime_rowEntry hU ha hb))).of_enc_eq fun q => by
    congr 1; by_cases h1 : q.row = q.ctx.2.1 <;> by_cases h2 : q.row = q.ctx.2.2 <;> simp [h1, h2]

private theorem computableInPolyTime_tableEntriesBounded :
    ComputableInPolyTime (fun t : ℕ × List (List ℤ) => tableEntriesBounded t.1 t.2)
      (encPair encNat encIntTable) encBool := by
  simp_rw [tableEntriesBounded_eq]
  have hokZ : ComputableInPolyTime (fun p : ℕ × ℤ => decide (p.2.natAbs ≤ p.1))
      (encPair encNat encIntBin) encBool :=
    (bool_not.comp (binary_lt' (fst encNat encIntBin)
      (intBin_natAbs.comp (snd encNat encIntBin)))).of_enc_eq fun p => by
      congr 1; dsimp only [Function.comp_apply]; rw [← decide_not]; congr 1
      exact propext not_lt.symm
  have hokRow : ComputableInPolyTime
      (fun p : ℕ × List ℤ => p.2.all fun z => decide (z.natAbs ≤ p.1))
      (encPair encNat (encList encIntBin)) encBool :=
    allWith hokZ (fst encNat (encList encIntBin)) (snd encNat (encList encIntBin))
  exact allWith hokRow (fst encNat encIntTable) (snd encNat encIntTable)

private theorem computableInPolyTime_reduceRowG0Step :
    ComputableInPolyTime (fun p : ReduceRowParams × ReduceRowState => reduceRowG0Step p.1 p.2)
      (encPair encReduceRowParams encReduceRowState) encReduceRowState := by
  simp_rw [reduceRowG0Step_eq]
  set E := encPair encReduceRowParams encReduceRowState
  let In := ReduceRowParams × ReduceRowState
  have hdim : ComputableInPolyTime (fun x : In => x.1.dim) E encUnary :=
    poly_reduceRowParams_dim.comp (fst _ _)
  have hgram : ComputableInPolyTime (fun x : In => x.1.gram) E encIntTable :=
    poly_reduceRowParams_gram.comp (fst _ _)
  have hgs : ComputableInPolyTime (fun x : In => x.1.gs) E (encList (encList encRat)) :=
    poly_reduceRowParams_gs.comp (fst _ _)
  have hmax : ComputableInPolyTime (fun x : In => x.1.maxEntry) E encNat :=
    poly_reduceRowParams_maxEntry.comp (fst _ _)
  have hrowIdx : ComputableInPolyTime (fun x : In => x.1.rowIdx) E encUnary :=
    poly_reduceRowParams_rowIdx.comp (fst _ _)
  have hrem : ComputableInPolyTime (fun x : In => x.2.rem) E encUnary :=
    poly_reduceRowState_rem.comp (snd _ _)
  have hok : ComputableInPolyTime (fun x : In => x.2.ok) E encBool :=
    poly_reduceRowState_ok.comp (snd _ _)
  have hbas : ComputableInPolyTime (fun x : In => x.2.basis) E encIntTable :=
    poly_reduceRowState_basis.comp (snd _ _)
  have hstop : ComputableInPolyTime (fun x : In => !x.2.ok || decide (x.2.rem = 0)) E encBool :=
    bool_or.comp ((bool_not.comp hok).prod
      ((unary_beq hrem (const 0)).of_enc_eq fun _ => by congr 1))
  have hj : ComputableInPolyTime (fun x : In => x.2.rem - 1) E encUnary :=
    unary_sub' hrem (const 1)
  have hgj : ComputableInPolyTime (fun x : In => x.1.gs.getD (x.2.rem - 1) []) E (encList encRat) :=
    listGetDWithInput hgs hj []
  have hden : ComputableInPolyTime (fun x : In =>
      ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
        (x.1.gs.getD (x.2.rem - 1) [])) E encRat :=
    computableInPolyTime_ratQuadFormInt.comp ((hdim.prod hgram).prod (hgj.prod hgj))
  have hden0 : ComputableInPolyTime (fun x : In =>
      decide (ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
        (x.1.gs.getD (x.2.rem - 1) []) = 0)) E encBool := rat_isZero' hden
  have huiQ : ComputableInPolyTime (fun x : In =>
      (List.range x.1.dim).map fun c => (rowEntry x.2.basis x.1.rowIdx c : ℚ))
      E (encList encRat) := by
    refine mapWithInput (range.comp hdim) ?_
    exact rat_intCast.comp (computableInPolyTime_rowEntry (hbas.comp (fst E encUnary))
      (hrowIdx.comp (fst E encUnary)) (snd E encUnary))
  have hnum : ComputableInPolyTime (fun x : In =>
      ratQuadFormInt x.1.dim x.1.gram
        ((List.range x.1.dim).map fun c => (rowEntry x.2.basis x.1.rowIdx c : ℚ))
        (x.1.gs.getD (x.2.rem - 1) [])) E encRat :=
    computableInPolyTime_ratQuadFormInt.comp ((hdim.prod hgram).prod (huiQ.prod hgj))
  have hr : ComputableInPolyTime (fun x : In =>
      ratRound (ratQuadFormInt x.1.dim x.1.gram
        ((List.range x.1.dim).map fun c => (rowEntry x.2.basis x.1.rowIdx c : ℚ))
        (x.1.gs.getD (x.2.rem - 1) []) /
      ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
        (x.1.gs.getD (x.2.rem - 1) []))) E encIntBin :=
    computableInPolyTime_ratRound.comp (rat_div' hnum hden)
  have hUnew : ComputableInPolyTime (fun x : In =>
      subIntRow x.1.dim x.2.basis x.1.rowIdx (x.2.rem - 1)
        (ratRound (ratQuadFormInt x.1.dim x.1.gram
          ((List.range x.1.dim).map fun c => (rowEntry x.2.basis x.1.rowIdx c : ℚ))
          (x.1.gs.getD (x.2.rem - 1) []) /
        ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
          (x.1.gs.getD (x.2.rem - 1) [])))) E encIntTable :=
    computableInPolyTime_subIntRow.comp ((hdim.prod hbas).prod ((hrowIdx.prod hj).prod hr))
  have hbd : ComputableInPolyTime (fun x : In =>
      tableEntriesBounded x.1.maxEntry
        (subIntRow x.1.dim x.2.basis x.1.rowIdx (x.2.rem - 1)
          (ratRound (ratQuadFormInt x.1.dim x.1.gram
            ((List.range x.1.dim).map fun c => (rowEntry x.2.basis x.1.rowIdx c : ℚ))
            (x.1.gs.getD (x.2.rem - 1) []) /
          ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
            (x.1.gs.getD (x.2.rem - 1) []))))) E encBool :=
    computableInPolyTime_tableEntriesBounded.comp (hmax.prod hUnew)
  have hfail : ComputableInPolyTime (fun x : In => ReduceRowState.mk x.2.rem false x.2.basis)
      E encReduceRowState :=
    poly_reduceRowState_mk.comp ((hrem.prod (const false)).prod hbas)
  have hsucc : ComputableInPolyTime (fun x : In =>
      ReduceRowState.mk (x.2.rem - 1) true
        (subIntRow x.1.dim x.2.basis x.1.rowIdx (x.2.rem - 1)
          (ratRound (ratQuadFormInt x.1.dim x.1.gram
            ((List.range x.1.dim).map fun c => (rowEntry x.2.basis x.1.rowIdx c : ℚ))
            (x.1.gs.getD (x.2.rem - 1) []) /
          ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
            (x.1.gs.getD (x.2.rem - 1) []))))) E encReduceRowState :=
    poly_reduceRowState_mk.comp ((hj.prod (const true)).prod hUnew)
  exact (ite' hstop (snd _ _) (ite' hden0 hfail (ite' hbd hsucc hfail))).of_enc_eq fun x => by
    congr 1
    by_cases h1 : (!x.2.ok || decide (x.2.rem = 0)) = true
    · simp [h1]
    · simp only [h1]
      by_cases h2 : ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
          (x.1.gs.getD (x.2.rem - 1) []) = 0
      · simp
      · simp

attribute [local irreducible] reduceRowG0Step

private theorem computableInPolyTime_reduceRowG0 :
    ComputableInPolyTime
      (fun t : ((ℕ × List (List ℤ)) × (List (List ℚ) × (ℕ × ℕ))) × List (List ℤ) =>
        reduceRowG0 t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2)
      (encPair (encPair (encPair encUnary encIntTable)
        (encPair (encList (encList encRat)) (encPair encNat encUnary))) encIntTable)
      (encPair encBool encIntTable) := by
  simp_rw [reduceRowG0_eq]
  set E := encPair (encPair (encPair encUnary encIntTable)
    (encPair (encList (encList encRat)) (encPair encNat encUnary))) encIntTable
  let In := ((ℕ × List (List ℤ)) × (List (List ℚ) × (ℕ × ℕ))) × List (List ℤ)
  have hp : ComputableInPolyTime (fun t : In => t.1.1.1) E encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hmax : ComputableInPolyTime (fun t : In => t.1.2.2.1) E encNat :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hk : ComputableInPolyTime (fun t : In => t.1.2.2.2) E encUnary :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hU : ComputableInPolyTime (fun t : In => t.2) E encIntTable := snd _ _
  have hpar : ComputableInPolyTime (fun t : In =>
      ReduceRowParams.mk t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2) E encReduceRowParams :=
    poly_reduceRowParams_mk.comp (fst _ _)
  have hinit : ComputableInPolyTime (fun t : In => ReduceRowState.mk t.1.2.2.2 true t.2)
      E encReduceRowState :=
    poly_reduceRowState_mk.comp ((hk.prod (const true)).prod hU)
  have hloop := iterateWith_spec (encIn := E) (encState := encReduceRowState)
    (encPar := encReduceRowParams)
    (par := fun t : In => ReduceRowParams.mk t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2)
    (count := fun t : In => t.1.2.2.2)
    (init := fun t : In => ReduceRowState.mk t.1.2.2.2 true t.2)
    (step := reduceRowG0Step)
    hpar hk hinit computableInPolyTime_reduceRowG0Step
    (fun t _ st =>
      st.rem ≤ t.1.2.2.2 ∧
      (st.basis = t.2 ∨
        (IsTableShape t.1.1.1 t.1.1.1 st.basis ∧
          ∀ row ∈ st.basis, ∀ z ∈ row, z.natAbs ≤ t.1.2.2.1)))
    (fun _ => ⟨le_rfl, Or.inl rfl⟩)
    (fun t _ st _ ⟨hrem, hbas⟩ => by
      simp_rw [reduceRowG0Step_eq]
      split_ifs with h1 h2 h3
      · exact ⟨hrem, hbas⟩
      · exact ⟨hrem, hbas⟩
      · dsimp only
        refine ⟨by omega, Or.inr ⟨isTableShape_tabulateTable _ _ _, fun row hrow z hz => ?_⟩⟩
        exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h3 row hrow) z hz)
      · exact ⟨hrem, hbas⟩)
    (size := fun t : In =>
      let p := t.1.1.1
      let Emax := t.1.2.2.1.size + 2
      let matLen := max (encIntTable t.2).length (p * (2 * (p * (2 * Emax + 1)) + 1))
      2 * (2 * t.1.2.2.2 + 2 * 1 + 2 * matLen + 4) + 20)
    (by
      have hp_p : PolyBounded (fun t : In => (E t).length) (fun t : In => t.1.1.1) := hp.polyBounded
      have hk_p : PolyBounded (fun t : In => (E t).length) (fun t : In => t.1.2.2.2) :=
        hk.polyBounded
      have hms_p : PolyBounded (fun t : In => (E t).length) (fun t : In => t.1.2.2.1.size) :=
        (binary_size.comp hmax).polyBounded
      have hU_p : PolyBounded (fun t : In => (E t).length)
          (fun t : In => (encIntTable t.2).length) := hU.polyBounded_length
      growth_poly)
    (fun t _ st _ ⟨hrem, hbas⟩ => by
      have hmat : (encIntTable st.basis).length ≤
          max (encIntTable t.2).length
            (t.1.1.1 * (2 * (t.1.1.1 * (2 * (t.1.2.2.1.size + 2) + 1)) + 1)) := by
        rcases hbas with h | ⟨hsh, hbd⟩
        · rw [h]; exact le_max_left _ _
        · refine le_trans ?_ (le_max_right _ _)
          have hrowB : ∀ row ∈ st.basis, (encList encIntBin row).length ≤
              t.1.1.1 * (2 * (t.1.2.2.1.size + 2) + 1) := fun row hrow => by
            calc (encList encIntBin row).length
                ≤ row.length * (2 * (t.1.2.2.1.size + 2) + 1) := by
                  refine length_encList_le encIntBin row fun z hz => ?_
                  rw [length_encIntBin]
                  have := Nat.size_le_size (hbd row hrow z hz)
                  omega
              _ = t.1.1.1 * (2 * (t.1.2.2.1.size + 2) + 1) := by rw [hsh.2 row hrow]
          calc (encIntTable st.basis).length
              ≤ st.basis.length * (2 * (t.1.1.1 * (2 * (t.1.2.2.1.size + 2) + 1)) + 1) :=
                length_encList_le (encList encIntBin) st.basis hrowB
            _ = t.1.1.1 * (2 * (t.1.1.1 * (2 * (t.1.2.2.1.size + 2) + 1)) + 1) := by rw [hsh.1]
      rw [encReduceRowState_apply]
      simp only [length_encPair, encBool_apply, encUnary_apply, List.length_singleton,
        List.length_replicate]
      omega)
  exact poly_reduceRowState_out.comp hloop.1

attribute [local irreducible] reduceRowG0

private theorem computableInPolyTime_gramLLLStep :
    ComputableInPolyTime (fun p : LLLParams × LLLState => gramLLLStep p.1 p.2)
      (encPair encLLLParams encLLLState) encLLLState := by
  simp_rw [gramLLLStep_eq]
  set E := encPair encLLLParams encLLLState
  let In := LLLParams × LLLState
  have hdim : ComputableInPolyTime (fun x : In => x.1.dim) E encUnary :=
    poly_lllParams_dim.comp (fst _ _)
  have hgram : ComputableInPolyTime (fun x : In => x.1.gram) E encIntTable :=
    poly_lllParams_gram.comp (fst _ _)
  have hmax : ComputableInPolyTime (fun x : In => x.1.maxEntry) E encNat :=
    poly_lllParams_maxEntry.comp (fst _ _)
  have hact : ComputableInPolyTime (fun x : In => x.2.active) E encBool :=
    poly_lllState_active.comp (snd _ _)
  have hok : ComputableInPolyTime (fun x : In => x.2.ok) E encBool :=
    poly_lllState_ok.comp (snd _ _)
  have hst : ComputableInPolyTime (fun x : In => x.2.stage) E encUnary :=
    poly_lllState_stage.comp (snd _ _)
  have hbas : ComputableInPolyTime (fun x : In => x.2.basis) E encIntTable :=
    poly_lllState_basis.comp (snd _ _)
  have hlt : ComputableInPolyTime (fun x : In => decide (x.2.stage < x.1.dim)) E encBool :=
    binary_lt' (unary_to_binary.comp hst) (unary_to_binary.comp hdim)
  have hst0 : ComputableInPolyTime (fun x : In => decide (x.2.stage = 0)) E encBool :=
    (unary_beq hst (const 0)).of_enc_eq fun _ => by congr 1
  have hG : ComputableInPolyTime (fun x : In => gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
      E (encList (encList encRat)) :=
    computableInPolyTime_gramSchmidtG0.comp (hdim.prod (hgram.prod hbas))
  have hres : ComputableInPolyTime (fun x : In =>
      reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
        x.1.maxEntry x.2.stage x.2.basis) E (encPair encBool encIntTable) :=
    computableInPolyTime_reduceRowG0.comp
      (((hdim.prod hgram).prod (hG.prod (hmax.prod hst))).prod hbas)
  have hres1 : ComputableInPolyTime (fun x : In =>
      (reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
        x.1.maxEntry x.2.stage x.2.basis).1) E encBool := (fst _ _).comp hres
  have hU1 : ComputableInPolyTime (fun x : In =>
      (reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
        x.1.maxEntry x.2.stage x.2.basis).2) E encIntTable := (snd _ _).comp hres
  have hk1 : ComputableInPolyTime (fun x : In => x.2.stage - 1) E encUnary :=
    unary_sub' hst (const 1)
  have hgPrev : ComputableInPolyTime (fun x : In =>
      (gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) []) E (encList encRat) :=
    listGetDWithInput hG hk1 []
  have hgCurr : ComputableInPolyTime (fun x : In =>
      (gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD x.2.stage []) E (encList encRat) :=
    listGetDWithInput hG hst []
  have hnPrev : ComputableInPolyTime (fun x : In =>
      ratQuadFormInt x.1.dim x.1.gram
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])) E encRat :=
    computableInPolyTime_ratQuadFormInt.comp ((hdim.prod hgram).prod (hgPrev.prod hgPrev))
  have hnCurr : ComputableInPolyTime (fun x : In =>
      ratQuadFormInt x.1.dim x.1.gram
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD x.2.stage [])
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD x.2.stage [])) E encRat :=
    computableInPolyTime_ratQuadFormInt.comp ((hdim.prod hgram).prod (hgCurr.prod hgCurr))
  have hukQ : ComputableInPolyTime (fun x : In =>
      (List.range x.1.dim).map fun c =>
        (rowEntry (reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
          x.1.maxEntry x.2.stage x.2.basis).2 x.2.stage c : ℚ)) E (encList encRat) := by
    refine mapWithInput (range.comp hdim) ?_
    exact rat_intCast.comp (computableInPolyTime_rowEntry (hU1.comp (fst E encUnary))
      (hst.comp (fst E encUnary)) (snd E encUnary))
  have hmu : ComputableInPolyTime (fun x : In =>
      ratQuadFormInt x.1.dim x.1.gram
        ((List.range x.1.dim).map fun c =>
          (rowEntry (reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
            x.1.maxEntry x.2.stage x.2.basis).2 x.2.stage c : ℚ))
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) []) /
      ratQuadFormInt x.1.dim x.1.gram
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])) E encRat :=
    rat_div' (computableInPolyTime_ratQuadFormInt.comp ((hdim.prod hgram).prod (hukQ.prod hgPrev)))
      hnPrev
  have hLHS : ComputableInPolyTime (fun x : In =>
      (3 / 4 : ℚ) * ratQuadFormInt x.1.dim x.1.gram
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])) E encRat :=
    rat_mul' (const (3 / 4 : ℚ)) hnPrev
  have hRHS : ComputableInPolyTime (fun x : In =>
      let G := gramSchmidtG0 x.1.dim x.1.gram x.2.basis
      let U1 := (reduceRowG0 x.1.dim x.1.gram G x.1.maxEntry x.2.stage x.2.basis).2
      let nPrev := ratQuadFormInt x.1.dim x.1.gram (G.getD (x.2.stage - 1) [])
        (G.getD (x.2.stage - 1) [])
      let nCurr := ratQuadFormInt x.1.dim x.1.gram (G.getD x.2.stage []) (G.getD x.2.stage [])
      let mu := ratQuadFormInt x.1.dim x.1.gram
        ((List.range x.1.dim).map fun c => (rowEntry U1 x.2.stage c : ℚ))
        (G.getD (x.2.stage - 1) []) / nPrev
      nCurr + mu * mu * nPrev) E encRat :=
    rat_add' hnCurr (rat_mul' (rat_mul' hmu hmu) hnPrev)
  have hex : ComputableInPolyTime (fun x : In =>
      let G := gramSchmidtG0 x.1.dim x.1.gram x.2.basis
      let U1 := (reduceRowG0 x.1.dim x.1.gram G x.1.maxEntry x.2.stage x.2.basis).2
      let nPrev := ratQuadFormInt x.1.dim x.1.gram (G.getD (x.2.stage - 1) [])
        (G.getD (x.2.stage - 1) [])
      let nCurr := ratQuadFormInt x.1.dim x.1.gram (G.getD x.2.stage []) (G.getD x.2.stage [])
      let mu := ratQuadFormInt x.1.dim x.1.gram
        ((List.range x.1.dim).map fun c => (rowEntry U1 x.2.stage c : ℚ))
        (G.getD (x.2.stage - 1) []) / nPrev
      decide ((3 / 4 : ℚ) * nPrev ≤ nCurr + mu * mu * nPrev)) E encBool :=
    rat_le' hLHS hRHS
  have hdone : ComputableInPolyTime (fun x : In =>
      LLLState.mk false x.2.ok x.2.stage x.2.basis) E encLLLState :=
    poly_lllState_mk.comp ((((const false).prod hok).prod hst).prod hbas)
  have hzero : ComputableInPolyTime (fun x : In =>
      LLLState.mk x.2.active x.2.ok 1 x.2.basis) E encLLLState :=
    poly_lllState_mk.comp (((hact.prod hok).prod (const 1)).prod hbas)
  have habort : ComputableInPolyTime (fun x : In =>
      LLLState.mk false false x.2.stage x.2.basis) E encLLLState :=
    poly_lllState_mk.comp ((((const false).prod (const false)).prod hst).prod hbas)
  have hadv : ComputableInPolyTime (fun x : In =>
      LLLState.mk true true (x.2.stage + 1)
        (reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
          x.1.maxEntry x.2.stage x.2.basis).2) E encLLLState :=
    poly_lllState_mk.comp ((((const true).prod (const true)).prod (unary_add' hst (const 1))).prod
      hU1)
  have hswp : ComputableInPolyTime (fun x : In =>
      LLLState.mk true true (x.2.stage - 1)
        (swapIntRows x.1.dim
          (reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
            x.1.maxEntry x.2.stage x.2.basis).2 (x.2.stage - 1) x.2.stage)) E encLLLState :=
    poly_lllState_mk.comp ((((const true).prod (const true)).prod hk1).prod
      (computableInPolyTime_swapIntRows.comp ((hdim.prod hU1).prod (hk1.prod hst))))
  have hcond_act : ComputableInPolyTime (fun x : In => !x.2.active) E encBool :=
    bool_not.comp hact
  have hcond_lt : ComputableInPolyTime (fun x : In => !decide (x.2.stage < x.1.dim)) E encBool :=
    bool_not.comp hlt
  have hcond_res : ComputableInPolyTime (fun x : In =>
      !(reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
        x.1.maxEntry x.2.stage x.2.basis).1) E encBool := bool_not.comp hres1
  have hcond_n0 : ComputableInPolyTime (fun x : In =>
      decide (ratQuadFormInt x.1.dim x.1.gram
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])
        ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) []) = 0)) E encBool :=
    rat_isZero' hnPrev
  exact (ite' hcond_act (snd _ _)
    (ite' hcond_lt hdone
      (ite' hst0 hzero
        (ite' hcond_res habort (ite' hcond_n0 habort (ite' hex hadv hswp)))))).of_enc_eq
    fun x => by
      congr 1; dsimp only
      cases hx : x.2.active
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : x.2.stage < x.1.dim
        · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : x.2.stage = 0
          · simp [h2]
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases hr : (reduceRowG0 x.1.dim x.1.gram (gramSchmidtG0 x.1.dim x.1.gram x.2.basis)
              x.1.maxEntry x.2.stage x.2.basis).1
            · simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : ratQuadFormInt x.1.dim x.1.gram
                ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) [])
                ((gramSchmidtG0 x.1.dim x.1.gram x.2.basis).getD (x.2.stage - 1) []) = 0
              · simp
              · simp
        · simp [h1]

attribute [local irreducible] gramLLLStep lllBoundExp lllSteps babaiBoundExp

private theorem computableInPolyTime_diagAbsSum :
    ComputableInPolyTime (fun t : ℕ × List (List ℤ) => diagAbsSum t.1 t.2)
      (encPair encUnary encIntTable) encNat := by
  simp_rw [diagAbsSum_eq]
  set E := encPair encUnary encIntTable
  have hsum : ComputableInPolyTime
      (fun t : ℕ × List (List ℤ) =>
        natListSum ((List.range t.1).map fun i => (rowEntry t.2 i i).natAbs))
      E encNat := by
    refine computableInPolyTime_natListSum.comp (mapWithInput (range.comp (fst _ _)) ?_)
    exact intBin_natAbs.comp
      (computableInPolyTime_rowEntry ((snd encUnary encIntTable).comp (fst E encUnary))
        (snd E encUnary) (snd E encUnary))
  exact binary_add' (const 1) hsum

private theorem computableInPolyTime_identityIntTable :
    ComputableInPolyTime identityIntTable encUnary encIntTable := by
  change ComputableInPolyTime (fun p => identityIntTable p) encUnary encIntTable
  simp_rw [identityIntTable_eq]
  refine computableInPolyTime_tabulateTable id' id' ?_
  have heq : ComputableInPolyTime (fun q : TableIndex ℕ => decide (q.row = q.col))
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    (unary_beq ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
      (snd (encPair encUnary encUnary) encUnary)).of_enc_eq fun _ => by congr 1
  exact (ite' heq (const (1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun q => by
    congr 1; by_cases h : q.row = q.col <;> simp [h]

private theorem reduceRowG0_preserves (p : ℕ) (G0 : List (List ℤ)) (G : List (List ℚ)) (M k : ℕ)
    (U : List (List ℤ)) (hsh : IsTableShape p p U) (hbd : ∀ row ∈ U, ∀ z ∈ row, z.natAbs ≤ M) :
    IsTableShape p p (reduceRowG0 p G0 G M k U).2 ∧
      ∀ row ∈ (reduceRowG0 p G0 G M k U).2, ∀ z ∈ row, z.natAbs ≤ M := by
  simp_rw [reduceRowG0_eq]
  set par : ReduceRowParams := { dim := p, gram := G0, gs := G, maxEntry := M, rowIdx := k }
  suffices ∀ m,
      let st := (reduceRowG0Step par)^[m] { rem := k, ok := true, basis := U }
      IsTableShape p p st.basis ∧ ∀ row ∈ st.basis, ∀ z ∈ row, z.natAbs ≤ M from this k
  intro m
  induction m with
  | zero => exact ⟨hsh, hbd⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set st := (reduceRowG0Step par)^[m] { rem := k, ok := true, basis := U }
    obtain ⟨hsh', hbd'⟩ := ih
    simp_rw [reduceRowG0Step_eq]
    split_ifs with h1 h2 h3
    · exact ⟨hsh', hbd'⟩
    · exact ⟨hsh', hbd'⟩
    · dsimp only
      refine ⟨isTableShape_tabulateTable _ _ _, fun row hrow z hz => ?_⟩
      exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h3 row hrow) z hz)
    · exact ⟨hsh', hbd'⟩

private theorem gramLLLStep_preserves (par : LLLParams) (st : LLLState)
    (hst : st.stage ≤ par.dim) (hsh : IsTableShape par.dim par.dim st.basis)
    (hbd : ∀ row ∈ st.basis, ∀ z ∈ row, z.natAbs ≤ par.maxEntry) :
    (gramLLLStep par st).stage ≤ par.dim ∧
      IsTableShape par.dim par.dim (gramLLLStep par st).basis ∧
      ∀ row ∈ (gramLLLStep par st).basis, ∀ z ∈ row, z.natAbs ≤ par.maxEntry := by
  simp_rw [gramLLLStep_eq]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨hst, hsh, hbd⟩
  · exact ⟨hst, hsh, hbd⟩
  · have hlt : st.stage < par.dim := by simpa using h2
    dsimp only; exact ⟨by omega, hsh, hbd⟩
  · exact ⟨hst, hsh, hbd⟩
  · exact ⟨hst, hsh, hbd⟩
  · have hlt : st.stage < par.dim := by simpa using h2
    have hred := reduceRowG0_preserves par.dim par.gram
      (gramSchmidtG0 par.dim par.gram st.basis) par.maxEntry st.stage st.basis hsh hbd
    dsimp only; exact ⟨by omega, hred.1, hred.2⟩
  · have hlt : st.stage < par.dim := by simpa using h2
    have hred := reduceRowG0_preserves par.dim par.gram
      (gramSchmidtG0 par.dim par.gram st.basis) par.maxEntry st.stage st.basis hsh hbd
    dsimp only
    refine ⟨by omega, isTableShape_tabulateTable _ _ _, fun row hrow z hz => ?_⟩
    simp only [swapIntRows_eq] at hrow hz ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
    rw [length_tabulateTable] at ha; rw [length_of_mem_tabulateTable hrow] at hb
    rw [rowEntry_tabulateTable_of_lt _ ha hb]
    have hmem_row : ∀ r < par.dim, ∀ c < par.dim,
        (rowEntry (reduceRowG0 par.dim par.gram
          (gramSchmidtG0 par.dim par.gram st.basis) par.maxEntry st.stage st.basis).2 r c).natAbs ≤
        par.maxEntry := fun r hr c hc => by
      have hr' : r < (reduceRowG0 par.dim par.gram
          (gramSchmidtG0 par.dim par.gram st.basis) par.maxEntry st.stage st.basis).2.length := by
        rw [hred.1.1]; exact hr
      have hrm := List.getElem_mem hr'
      have hc' : c < ((reduceRowG0 par.dim par.gram
          (gramSchmidtG0 par.dim par.gram st.basis)
          par.maxEntry st.stage st.basis).2[r]).length := by
        rw [hred.1.2 _ hrm]; exact hc
      have heq : rowEntry (reduceRowG0 par.dim par.gram
          (gramSchmidtG0 par.dim par.gram st.basis) par.maxEntry st.stage st.basis).2 r c =
          (reduceRowG0 par.dim par.gram
            (gramSchmidtG0 par.dim par.gram st.basis) par.maxEntry st.stage st.basis).2[r][c] := by
        simp [rowEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr',
          List.getElem?_eq_getElem hc']
      rw [heq]; exact hred.2 _ hrm _ (List.getElem_mem hc')
    split_ifs
    · exact hmem_row st.stage hlt b hb
    · exact hmem_row (st.stage - 1) (by omega) b hb
    · exact hmem_row a ha b hb

private theorem poly_lllBoundExp :
    ComputableInPolyTime
      (fun t : ℕ × List (List ℤ) × List (List ℤ) => lllBoundExp t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair encIntTable encIntTable)) encUnary := by
  simp_rw [lllBoundExp_eq]
  set E := encPair encUnary (encPair encIntTable encIntTable)
  let In := ℕ × List (List ℤ) × List (List ℤ)
  have hp : ComputableInPolyTime (fun t : In => t.1) E encUnary := fst _ _
  have hQ : ComputableInPolyTime (fun t : In => t.2.1) E encIntTable := (fst _ _).comp (snd _ _)
  have hG : ComputableInPolyTime (fun t : In => t.2.2) E encIntTable := (snd _ _).comp (snd _ _)
  have hdQ := binary_size.comp (computableInPolyTime_diagAbsSum.comp (hp.prod hQ))
  have hdG := binary_size.comp (computableInPolyTime_diagAbsSum.comp (hp.prod hG))
  exact unary_add' (unary_add' (unary_add' hdQ (unary_mul' (const 5) hp))
    (unary_mul' (unary_mul' (const 3) hp) hdG)) (const 12)

private theorem poly_lllSteps :
    ComputableInPolyTime
      (fun t : ℕ × List (List ℤ) × List (List ℤ) => lllSteps t.1 t.2.2)
      (encPair encUnary (encPair encIntTable encIntTable)) encUnary := by
  simp_rw [lllSteps_eq]
  set E := encPair encUnary (encPair encIntTable encIntTable)
  let In := ℕ × List (List ℤ) × List (List ℤ)
  have hp : ComputableInPolyTime (fun t : In => t.1) E encUnary := fst _ _
  have hG : ComputableInPolyTime (fun t : In => t.2.2) E encIntTable := (snd _ _).comp (snd _ _)
  have hdG := binary_size.comp (computableInPolyTime_diagAbsSum.comp (hp.prod hG))
  exact unary_add' hp (unary_mul' (const 2)
    (unary_add' (unary_mul' (unary_mul' (const 3) (unary_add' hdG (const 1)))
      (unary_mul' hp hp)) (const 1)))

private theorem computableInPolyTime_gramLLL :
    ComputableInPolyTime
      (fun t : ℕ × List (List ℤ) × List (List ℤ) => gramLLL t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair encIntTable encIntTable)) encIntTable := by
  set E := encPair encUnary (encPair encIntTable encIntTable)
  let In := ℕ × List (List ℤ) × List (List ℤ)
  have hp : ComputableInPolyTime (fun t : In => t.1) E encUnary := fst _ _
  have hG : ComputableInPolyTime (fun t : In => t.2.2) E encIntTable := (snd _ _).comp (snd _ _)
  have hpar : ComputableInPolyTime (fun t : In =>
      LLLParams.mk t.1 t.2.2 (2 ^ lllBoundExp t.1 t.2.1 t.2.2)) E encLLLParams :=
    poly_lllParams_mk.comp ((hp.prod hG).prod (binary_two_pow.comp poly_lllBoundExp))
  have hinit : ComputableInPolyTime (fun t : In =>
      LLLState.mk true true 0 (identityIntTable t.1)) E encLLLState :=
    poly_lllState_mk.comp ((((const true).prod (const true)).prod (const 0)).prod
      (computableInPolyTime_identityIntTable.comp hp))
  have hloop := iterateWith_spec (encIn := E) (encState := encLLLState) (encPar := encLLLParams)
    (par := fun t : In => LLLParams.mk t.1 t.2.2 (2 ^ lllBoundExp t.1 t.2.1 t.2.2))
    (count := fun t : In => lllSteps t.1 t.2.2)
    (init := fun t : In => LLLState.mk true true 0 (identityIntTable t.1))
    (step := gramLLLStep)
    hpar poly_lllSteps hinit computableInPolyTime_gramLLLStep
    (fun t _ st =>
      st.stage ≤ t.1 ∧
      IsTableShape t.1 t.1 st.basis ∧
      ∀ row ∈ st.basis, ∀ z ∈ row, z.natAbs ≤ 2 ^ lllBoundExp t.1 t.2.1 t.2.2)
    (fun t => by
      simp only [identityIntTable_eq]
      refine ⟨Nat.zero_le _, isTableShape_tabulateTable _ _ _, fun row hrow z hz => ?_⟩
      obtain ⟨i, j, hi, hj, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
      rw [length_tabulateTable] at hi; rw [length_of_mem_tabulateTable hrow] at hj
      rw [rowEntry_tabulateTable_of_lt _ hi hj]
      split_ifs <;> simp [Nat.one_le_two_pow])
    (fun t _ st _ ⟨hst, hsh, hbd⟩ =>
      gramLLLStep_preserves (LLLParams.mk t.1 t.2.2 (2 ^ lllBoundExp t.1 t.2.1 t.2.2))
        st hst hsh hbd)
    (size := fun t : In =>
      2 * (2 * (2 * 1 + 2 * 1 + 2 * t.1 + 4) +
        2 * (t.1 * (2 * (t.1 * (2 * (lllBoundExp t.1 t.2.1 t.2.2 + 2) + 1)) + 1)) + 4) + 20)
    (by
      have hp_p : PolyBounded (fun t : In => (E t).length) (fun t : In => t.1) := hp.polyBounded
      have he_p : PolyBounded (fun t : In => (E t).length)
          (fun t : In => lllBoundExp t.1 t.2.1 t.2.2) := poly_lllBoundExp.polyBounded
      growth_poly)
    (fun t _ st _ ⟨hst, hsh, hbd⟩ => by
      have hmat : (encIntTable st.basis).length ≤
          t.1 * (2 * (t.1 * (2 * (lllBoundExp t.1 t.2.1 t.2.2 + 2) + 1)) + 1) := by
        have hrowB : ∀ row ∈ st.basis, (encList encIntBin row).length ≤
            t.1 * (2 * (lllBoundExp t.1 t.2.1 t.2.2 + 2) + 1) := fun row hrow => by
          calc (encList encIntBin row).length
              ≤ row.length * (2 * (lllBoundExp t.1 t.2.1 t.2.2 + 2) + 1) := by
                refine length_encList_le encIntBin row fun z hz => ?_
                rw [length_encIntBin]
                have h1 := Nat.size_le_size (hbd row hrow z hz)
                rw [Nat.size_pow] at h1
                omega
            _ = t.1 * (2 * (lllBoundExp t.1 t.2.1 t.2.2 + 2) + 1) := by rw [hsh.2 row hrow]
        calc (encIntTable st.basis).length
            ≤ st.basis.length * (2 * (t.1 * (2 * (lllBoundExp t.1 t.2.1 t.2.2 + 2) + 1)) + 1) :=
              length_encList_le (encList encIntBin) st.basis hrowB
          _ = t.1 * (2 * (t.1 * (2 * (lllBoundExp t.1 t.2.1 t.2.2 + 2) + 1)) + 1) := by rw [hsh.1]
      rw [encLLLState_apply]
      simp only [length_encPair, encBool_apply, encUnary_apply, List.length_singleton,
        List.length_replicate]
      omega)
  exact (poly_lllState_basis.comp hloop.1).of_enc_eq fun _ => rfl

attribute [local irreducible] gramLLL diagAbsSum identityIntTable

private theorem computableInPolyTime_babaiStep :
    ComputableInPolyTime (fun p : BabaiParams × BabaiState => babaiStep p.1 p.2)
      (encPair encBabaiParams encBabaiState) encBabaiState := by
  simp_rw [babaiStep_eq]
  set E := encPair encBabaiParams encBabaiState
  let In := BabaiParams × BabaiState
  have hdim : ComputableInPolyTime (fun x : In => x.1.dim) E encUnary :=
    poly_babaiParams_dim.comp (fst _ _)
  have hS : ComputableInPolyTime (fun x : In => x.1.scale) E encNat :=
    poly_babaiParams_scale.comp (fst _ _)
  have hgram : ComputableInPolyTime (fun x : In => x.1.gram) E encIntTable :=
    poly_babaiParams_gram.comp (fst _ _)
  have hU : ComputableInPolyTime (fun x : In => x.1.basisU) E encIntTable :=
    poly_babaiParams_basisU.comp (fst _ _)
  have hgs : ComputableInPolyTime (fun x : In => x.1.gs) E (encList (encList encRat)) :=
    poly_babaiParams_gs.comp (fst _ _)
  have hc : ComputableInPolyTime (fun x : In => x.1.center) E (encList encIntBin) :=
    poly_babaiParams_center.comp (fst _ _)
  have hmax : ComputableInPolyTime (fun x : In => x.1.maxEntry) E encNat :=
    poly_babaiParams_maxEntry.comp (fst _ _)
  have hrem : ComputableInPolyTime (fun x : In => x.2.rem) E encUnary :=
    poly_babaiState_rem.comp (snd _ _)
  have hok : ComputableInPolyTime (fun x : In => x.2.ok) E encBool :=
    poly_babaiState_ok.comp (snd _ _)
  have hz : ComputableInPolyTime (fun x : In => x.2.z) E (encList encIntBin) :=
    poly_babaiState_z.comp (snd _ _)
  have hstop : ComputableInPolyTime (fun x : In => !x.2.ok || decide (x.2.rem = 0)) E encBool :=
    bool_or.comp ((bool_not.comp hok).prod
      ((unary_beq hrem (const 0)).of_enc_eq fun _ => by congr 1))
  have hj : ComputableInPolyTime (fun x : In => x.2.rem - 1) E encUnary :=
    unary_sub' hrem (const 1)
  have hgj : ComputableInPolyTime (fun x : In => x.1.gs.getD (x.2.rem - 1) []) E (encList encRat) :=
    listGetDWithInput hgs hj []
  have hden : ComputableInPolyTime (fun x : In =>
      (x.1.scale : ℚ) * ratQuadFormInt x.1.dim x.1.gram (x.1.gs.getD (x.2.rem - 1) [])
        (x.1.gs.getD (x.2.rem - 1) [])) E encRat :=
    rat_mul' (rat_natCast.comp hS)
      (computableInPolyTime_ratQuadFormInt.comp ((hdim.prod hgram).prod (hgj.prod hgj)))
  have hrInt : ComputableInPolyTime (fun x : In =>
      (List.range x.1.dim).map fun i =>
        ((x.1.center.getD i 0 - (x.1.scale : ℤ) * x.2.z.getD i 0 : ℤ) : ℚ)) E (encList encRat) := by
    refine mapWithInput (range.comp hdim) ?_
    have hci := listGetDWithInput (hc.comp (fst E encUnary)) (snd E encUnary) 0
    have hzi := listGetDWithInput (hz.comp (fst E encUnary)) (snd E encUnary) 0
    exact rat_intCast.comp (intBin_sub' hci
      (intBin_mul' (intBin_natCast.comp (hS.comp (fst E encUnary))) hzi))
  have hnum : ComputableInPolyTime (fun x : In =>
      ratQuadFormInt x.1.dim x.1.gram
        ((List.range x.1.dim).map fun i =>
          ((x.1.center.getD i 0 - (x.1.scale : ℤ) * x.2.z.getD i 0 : ℤ) : ℚ))
        (x.1.gs.getD (x.2.rem - 1) [])) E encRat :=
    computableInPolyTime_ratQuadFormInt.comp ((hdim.prod hgram).prod (hrInt.prod hgj))
  have hej : ComputableInPolyTime (fun x : In =>
      ratRound (ratQuadFormInt x.1.dim x.1.gram
          ((List.range x.1.dim).map fun i =>
            ((x.1.center.getD i 0 - (x.1.scale : ℤ) * x.2.z.getD i 0 : ℤ) : ℚ))
          (x.1.gs.getD (x.2.rem - 1) []) /
        ((x.1.scale : ℚ) * ratQuadFormInt x.1.dim x.1.gram
          (x.1.gs.getD (x.2.rem - 1) []) (x.1.gs.getD (x.2.rem - 1) [])))) E encIntBin :=
    computableInPolyTime_ratRound.comp (rat_div' hnum hden)
  have hzNew : ComputableInPolyTime (fun x : In =>
      (List.range x.1.dim).map fun i =>
        x.2.z.getD i 0 +
          ratRound (ratQuadFormInt x.1.dim x.1.gram
              ((List.range x.1.dim).map fun i' =>
                ((x.1.center.getD i' 0 - (x.1.scale : ℤ) * x.2.z.getD i' 0 : ℤ) : ℚ))
              (x.1.gs.getD (x.2.rem - 1) []) /
            ((x.1.scale : ℚ) * ratQuadFormInt x.1.dim x.1.gram
              (x.1.gs.getD (x.2.rem - 1) []) (x.1.gs.getD (x.2.rem - 1) []))) *
          rowEntry x.1.basisU (x.2.rem - 1) i) E (encList encIntBin) := by
    refine mapWithInput (range.comp hdim) ?_
    have hzi := listGetDWithInput (hz.comp (fst E encUnary)) (snd E encUnary) 0
    have huji := computableInPolyTime_rowEntry (hU.comp (fst E encUnary))
      (hj.comp (fst E encUnary)) (snd E encUnary)
    exact intBin_add' hzi (intBin_mul' (hej.comp (fst E encUnary)) huji)
  have hokZ : ComputableInPolyTime (fun p : ℕ × ℤ => decide (p.2.natAbs ≤ p.1))
      (encPair encNat encIntBin) encBool :=
    (bool_not.comp (binary_lt' (fst encNat encIntBin)
      (intBin_natAbs.comp (snd encNat encIntBin)))).of_enc_eq fun p => by
      congr 1; dsimp only [Function.comp_apply]; rw [← decide_not]; congr 1
      exact propext not_lt.symm
  have hbd : ComputableInPolyTime (fun x : In =>
      ((List.range x.1.dim).map fun i =>
        x.2.z.getD i 0 +
          ratRound (ratQuadFormInt x.1.dim x.1.gram
              ((List.range x.1.dim).map fun i' =>
                ((x.1.center.getD i' 0 - (x.1.scale : ℤ) * x.2.z.getD i' 0 : ℤ) : ℚ))
              (x.1.gs.getD (x.2.rem - 1) []) /
            ((x.1.scale : ℚ) * ratQuadFormInt x.1.dim x.1.gram
              (x.1.gs.getD (x.2.rem - 1) []) (x.1.gs.getD (x.2.rem - 1) []))) *
          rowEntry x.1.basisU (x.2.rem - 1) i).all fun val => decide (val.natAbs ≤ x.1.maxEntry))
      E encBool := allWith hokZ hmax hzNew
  have hfail : ComputableInPolyTime (fun x : In => BabaiState.mk x.2.rem false x.2.z)
      E encBabaiState :=
    poly_babaiState_mk.comp ((hrem.prod (const false)).prod hz)
  have hsucc : ComputableInPolyTime (fun x : In =>
      BabaiState.mk (x.2.rem - 1) true ((List.range x.1.dim).map fun i =>
        x.2.z.getD i 0 +
          ratRound (ratQuadFormInt x.1.dim x.1.gram
              ((List.range x.1.dim).map fun i' =>
                ((x.1.center.getD i' 0 - (x.1.scale : ℤ) * x.2.z.getD i' 0 : ℤ) : ℚ))
              (x.1.gs.getD (x.2.rem - 1) []) /
            ((x.1.scale : ℚ) * ratQuadFormInt x.1.dim x.1.gram
              (x.1.gs.getD (x.2.rem - 1) []) (x.1.gs.getD (x.2.rem - 1) []))) *
          rowEntry x.1.basisU (x.2.rem - 1) i)) E encBabaiState :=
    poly_babaiState_mk.comp ((hj.prod (const true)).prod hzNew)
  have hden0 : ComputableInPolyTime (fun x : In =>
      decide ((x.1.scale : ℚ) * ratQuadFormInt x.1.dim x.1.gram
        (x.1.gs.getD (x.2.rem - 1) []) (x.1.gs.getD (x.2.rem - 1) []) = 0)) E encBool :=
    rat_isZero' hden
  exact (ite' hstop (snd _ _) (ite' hden0 hfail (ite' hbd hsucc hfail))).of_enc_eq fun x => by
    congr 1
    by_cases h1 : (!x.2.ok || decide (x.2.rem = 0)) = true
    · simp [h1]
    · simp only [h1]
      by_cases h2 : (x.1.scale : ℚ) * ratQuadFormInt x.1.dim x.1.gram
          (x.1.gs.getD (x.2.rem - 1) []) (x.1.gs.getD (x.2.rem - 1) []) = 0
      · simp
      · simp

attribute [local irreducible] babaiStep

/-- `latticeReduceAndRound` is computable in polynomial time in `encLatticeInput`. -/
@[fun_prop]
theorem computableInPolyTime_latticeReduceAndRound :
    ComputableInPolyTime latticeReduceAndRound encLatticeInput encLatticeOutput := by
  change ComputableInPolyTime (fun inp => latticeReduceAndRound inp)
    encLatticeInput encLatticeOutput
  simp_rw [latticeReduceAndRound_eq]
  have hp : ComputableInPolyTime LatticeInput.dim encLatticeInput encUnary := poly_latticeInput_dim
  have hS : ComputableInPolyTime LatticeInput.scale encLatticeInput encNat :=
    poly_latticeInput_scale
  have hQ : ComputableInPolyTime LatticeInput.shape encLatticeInput encIntTable :=
    poly_latticeInput_shape
  have hc : ComputableInPolyTime LatticeInput.center encLatticeInput (encList encIntBin) :=
    poly_latticeInput_center
  have hQinv : ComputableInPolyTime (fun inp : LatticeInput => invertIntMatRat inp.dim inp.shape)
      encLatticeInput (encList (encList encRat)) :=
    computableInPolyTime_invertIntMatRat.comp (hp.prod hQ)
  have hG0 : ComputableInPolyTime (fun inp : LatticeInput =>
      (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2)
      encLatticeInput encIntTable :=
    (snd encNat encIntTable).comp (computableInPolyTime_clearRatMatDenoms.comp (hp.prod hQinv))
  have hU : ComputableInPolyTime (fun inp : LatticeInput =>
      gramLLL inp.dim inp.shape (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2)
      encLatticeInput encIntTable :=
    computableInPolyTime_gramLLL.comp (hp.prod (hQ.prod hG0))
  have hG : ComputableInPolyTime (fun inp : LatticeInput =>
      gramSchmidtG0 inp.dim (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2
        (gramLLL inp.dim inp.shape
          (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2))
      encLatticeInput (encList (encList encRat)) :=
    computableInPolyTime_gramSchmidtG0.comp (hp.prod (hG0.prod hU))
  have hUinv : ComputableInPolyTime (fun inp : LatticeInput =>
      invertIntMatRat inp.dim (gramLLL inp.dim inp.shape
        (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2))
      encLatticeInput (encList (encList encRat)) :=
    computableInPolyTime_invertIntMatRat.comp (hp.prod hU)
  have hV : ComputableInPolyTime (fun inp : LatticeInput =>
      let Uinv := invertIntMatRat inp.dim
        (gramLLL inp.dim inp.shape
          (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2)
      tabulateTable inp.dim inp.dim fun i j => ((Uinv.getD j []).getD i 0).num)
      encLatticeInput encIntTable := by
    refine computableInPolyTime_tabulateTable hp hp ?_
    set ET := encPair (encPair encLatticeInput encUnary) encUnary
    have hctx : ComputableInPolyTime (fun q : TableIndex LatticeInput => q.ctx)
        ET encLatticeInput :=
      (fst encLatticeInput encUnary).comp (fst (encPair encLatticeInput encUnary) encUnary)
    have hi : ComputableInPolyTime (fun q : TableIndex LatticeInput => q.row) ET encUnary :=
      (snd encLatticeInput encUnary).comp (fst (encPair encLatticeInput encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : TableIndex LatticeInput => q.col) ET encUnary :=
      snd (encPair encLatticeInput encUnary) encUnary
    exact rat_num.comp (listGetDWithInput (listGetDWithInput (hUinv.comp hctx) hj []) hi 0)
  have hbabaiExp : ComputableInPolyTime (fun inp : LatticeInput =>
      babaiBoundExp inp.dim inp.scale inp.shape
        (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center)
      encLatticeInput encUnary := by
    simp_rw [babaiBoundExp_eq]
    have hcSum : ComputableInPolyTime (fun inp : LatticeInput =>
        1 + natListSum ((List.range inp.dim).map fun i => (inp.center.getD i 0).natAbs))
        encLatticeInput encNat := by
      refine binary_add' (const 1) (computableInPolyTime_natListSum.comp
        (mapWithInput (range.comp hp) ?_))
      exact intBin_natAbs.comp
        (listGetDWithInput (hc.comp (fst encLatticeInput encUnary))
          (snd encLatticeInput encUnary) 0)
    have hdQ := binary_size.comp (computableInPolyTime_diagAbsSum.comp (hp.prod hQ))
    have hdG := binary_size.comp (computableInPolyTime_diagAbsSum.comp (hp.prod hG0))
    have hcs := binary_size.comp hcSum
    have hSs := binary_size.comp hS
    exact unary_add' (unary_add' (unary_add' (unary_add' (unary_add' hdQ
      (unary_mul' hdG (unary_add' hp (const 2)))) (unary_mul' (const 2) hcs)) hSs)
      (unary_mul' (const 4) hp)) (const 20)
  have hbPar : ComputableInPolyTime (fun inp : LatticeInput =>
      let G0 := (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2
      let U := gramLLL inp.dim inp.shape G0
      let G := gramSchmidtG0 inp.dim G0 U
      BabaiParams.mk inp.dim inp.scale G0 U G inp.center
        (2 ^ babaiBoundExp inp.dim inp.scale inp.shape G0 inp.center))
      encLatticeInput encBabaiParams :=
    poly_babaiParams_mk.comp (((hp.prod hS).prod (hG0.prod hU)).prod
      (hG.prod (hc.prod (binary_two_pow.comp hbabaiExp))))
  have hbInit : ComputableInPolyTime (fun inp : LatticeInput =>
      BabaiState.mk inp.dim true (List.replicate inp.dim 0)) encLatticeInput encBabaiState := by
    have hrep : ComputableInPolyTime (fun inp : LatticeInput => List.replicate inp.dim (0 : ℤ))
        encLatticeInput (encList encIntBin) :=
      (mapWithInput (f := fun _ _ => (0 : ℤ)) (range.comp hp) (const (0 : ℤ))).of_enc_eq
        fun inp => by
          congr 1; apply List.ext_getElem <;> simp
    exact poly_babaiState_mk.comp ((hp.prod (const true)).prod hrep)
  have hbLoop := iterateWith_spec (encIn := encLatticeInput) (encState := encBabaiState)
    (encPar := encBabaiParams)
    (par := fun inp : LatticeInput =>
      let G0 := (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2
      let U := gramLLL inp.dim inp.shape G0
      let G := gramSchmidtG0 inp.dim G0 U
      BabaiParams.mk inp.dim inp.scale G0 U G inp.center
        (2 ^ babaiBoundExp inp.dim inp.scale inp.shape G0 inp.center))
    (count := LatticeInput.dim)
    (init := fun inp : LatticeInput => BabaiState.mk inp.dim true (List.replicate inp.dim 0))
    (step := babaiStep)
    hbPar hp hbInit computableInPolyTime_babaiStep
    (fun inp _ st =>
      st.rem ≤ inp.dim ∧
      st.z.length = inp.dim ∧
      ∀ val ∈ st.z, val.natAbs ≤
        2 ^ babaiBoundExp inp.dim inp.scale inp.shape
          (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center)
    (fun inp => ⟨le_rfl, by simp, fun val hv => by
      obtain ⟨rfl⟩ := (List.mem_replicate.mp hv).2; simp⟩)
    (fun inp _ st _ ⟨hrem, hlen, hbd⟩ => by
      simp_rw [babaiStep_eq]
      split_ifs with h1 h2 h3
      · exact ⟨hrem, hlen, hbd⟩
      · exact ⟨hrem, hlen, hbd⟩
      · dsimp only
        refine ⟨by omega, by rw [List.length_map, List.length_range], fun val hv => ?_⟩
        exact decide_eq_true_eq.mp (List.all_eq_true.mp h3 val hv)
      · exact ⟨hrem, hlen, hbd⟩)
    (size := fun inp : LatticeInput =>
      let Emax := babaiBoundExp inp.dim inp.scale inp.shape
        (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center + 2
      2 * (2 * inp.dim + 2 * 1 + 2 * (inp.dim * (2 * Emax + 1)) + 4) + 20)
    (by
      have hp_p : PolyBounded (fun inp => (encLatticeInput inp).length) LatticeInput.dim :=
        hp.polyBounded
      have he_p : PolyBounded (fun inp => (encLatticeInput inp).length)
          (fun inp => babaiBoundExp inp.dim inp.scale inp.shape
            (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center) :=
        hbabaiExp.polyBounded
      growth_poly)
    (fun inp _ st _ ⟨hrem, hlen, hbd⟩ => by
      have hzLen : (encList encIntBin st.z).length ≤
          inp.dim * (2 * (babaiBoundExp inp.dim inp.scale inp.shape
            (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center + 2) +
            1) := by
        calc (encList encIntBin st.z).length
            ≤ st.z.length * (2 * (babaiBoundExp inp.dim inp.scale inp.shape
                (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center + 2) +
                1) := by
              refine length_encList_le encIntBin st.z fun val hv => ?_
              rw [length_encIntBin]
              have h1 := Nat.size_le_size (hbd val hv)
              rw [Nat.size_pow] at h1
              omega
          _ = inp.dim * (2 * (babaiBoundExp inp.dim inp.scale inp.shape
                (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center + 2) +
                1) := by rw [hlen]
      rw [encBabaiState_apply]
      simp only [length_encPair, encBool_apply, encUnary_apply, List.length_singleton,
        List.length_replicate]
      omega)
  have hzOut : ComputableInPolyTime (fun inp : LatticeInput =>
      ((babaiStep {
        dim := inp.dim, scale := inp.scale,
        gram := (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2,
        basisU := gramLLL inp.dim inp.shape
          (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2,
        gs := gramSchmidtG0 inp.dim
          (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2
          (gramLLL inp.dim inp.shape
            (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2),
        center := inp.center,
        maxEntry := 2 ^ babaiBoundExp inp.dim inp.scale inp.shape
          (clearRatMatDenoms inp.dim (invertIntMatRat inp.dim inp.shape)).2 inp.center
      })^[inp.dim] { rem := inp.dim, ok := true, z := List.replicate inp.dim 0 }).z)
      encLatticeInput (encList encIntBin) := poly_babaiState_z.comp hbLoop.1
  have hw := listGetDWithInput hV (unary_sub' hp (const 1)) []
  have hwc := computableInPolyTime_intDivPos.comp
    ((listDotProduct.comp (hp.prod (hw.prod hc))).prod hS)
  have hrad : ComputableInPolyTime (fun inp : LatticeInput => ((2 * inp.dim * 2 ^ inp.dim : ℕ) : ℤ))
      encLatticeInput encIntBin :=
    intBin_natCast.comp (binary_mul.comp ((binary_mul.comp ((const 2).prod
      (unary_to_binary.comp hp))).prod (binary_two_pow.comp hp)))
  have hkLo := intBin_sub' hwc hrad
  have hkHi := intBin_add' (intBin_add' hwc hrad) (const 1)
  exact poly_latticeOutput_mk.comp ((hzOut.prod (hU.prod hV)).prod (hkLo.prod hkHi))

end PolyTimeLattice

end Papers.arxiv_2410_14272
