module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WangTile.Basic
public import Mathlib.Computability.Reduce
public import Papers.arxiv_2410_04420.FinGames
public import Papers.arxiv_2410_04420.FinGridReduction
public import Papers.arxiv_2410_04420.GridGame
import CslibFrontier.Computability.WangTile.SeededUndecidable
import Papers.arxiv_2410_04420.AsynReduction
import Papers.arxiv_2410_04420.GameIso
import TauCeti.Computability.Primrec.Bitwise

/-!
# Computable `Asyn < ATS` Reduction and Undecidability of Finite ATS Safety Games

This module implements the computable finite realization `finAsynToATS` of the paper's `Asyn < ATS`
reduction (`main.tex:733-799`) from finite `k`-process deadlock-free safety asynchronous games
(`FinAsynSafetyGame k`) to finite `k`-process non-deterministic global safety ATS games
(`FinATSSafetyGame k`), proves `Primrec (finAsynToATS k)`, establishes semantic equivalence via
`asyn_lt_ats_deadlockFree_safety` and `ATSGame.hasWinningStrategy_safety_iff_of_equiv`, and
composes with `FinGridReduction` to prove the paper's main undecidability theorem unconditionally
under standard Lean axioms.

## Main definitions and results

* `finAsynToATS`: primitive-recursive translation `FinAsynSafetyGame k → FinATSSafetyGame k`.
* `primrec_finAsynToATS`: `Primrec (finAsynToATS k)`.
* `finAsynToATS_hasWinningStrategy_iff`:
  `G.HasWinningStrategy ↔ (finAsynToATS k G).HasWinningStrategy`.
* `finAsynSafety_manyOneReducible_finATSSafety`:
  `(FinAsynSafetyGame.HasWinningStrategy (k := k)) ≤₀`
  `(FinATSSafetyGame.HasWinningStrategy (k := k))`.
* `tilesQuadrant_manyOneReducible_fin6ATSSafety`:
  `Cslib.WangTile.TilesQuadrant ≤₀ (FinATSSafetyGame.HasWinningStrategy (k := 6))`.
* `not_computablePred_fin6ATSSafetyGame`: **Main Theorem (`main.tex:243, 692-699, 798-799`)**:
  winning strategy existence for finite 6-process non-deterministic global safety ATS games is
  undecidable (`¬ ComputablePred (FinATSSafetyGame.HasWinningStrategy (k := 6))`).
* `fin6Games_nonvacuous`: concrete winning witness on `unitSeededInstance`.
-/

namespace Papers.arxiv_2410_04420

public section

/-! ### Computable Realization of `Asyn < ATS` on Finite Game Encodings -/

private def isLocallyEnabledBool (k : ℕ) (G : FinAsynSafetyGame k) (p si a : ℕ) : Bool :=
  maskInLoc k G.locMask a p &&
  G.transitions.any fun t =>
    t.1 == a &&
    t.2.1.getD p 0 == si &&
    (List.range k).all fun q =>
      !(maskInLoc k G.locMask a q) ||
      (decide (t.2.1.getD q 0 < localSizeAt G.numStates q) &&
       decide (t.2.2.getD q 0 < localSizeAt G.numStates q))

private def isAdmissibleBool (k : ℕ) (G : FinAsynSafetyGame k) (p si mask : ℕ) : Bool :=
  (List.range G.toNumActs).all fun a =>
    (!(mask.testBit a) || maskInLoc k G.locMask a p) &&
    (!(G.isEnv.getD a false && isLocallyEnabledBool k G p si a) || mask.testBit a)

private def choiceTrans (k : ℕ) (G : FinAsynSafetyGame k) : List (ℕ × List ℕ × List ℕ) :=
  let N := G.toNumActs
  let P2 := 2 ^ N
  (List.range k).flatMap fun p =>
    let sp := localSizeAt G.numStates p
    (List.range sp).flatMap fun si =>
      ((List.range P2).filter (isAdmissibleBool k G p si)).map fun mask =>
        (N + p,
         (List.range k).map (fun q => bif q == p then si else 0),
         (List.range k).map (fun q => bif q == p then sp + si * P2 + mask else 0))

private def regTrans (k : ℕ) (G : FinAsynSafetyGame k) : List (ℕ × List ℕ × List ℕ) :=
  let N := G.toNumActs
  let P2 := 2 ^ N
  (List.range N).flatMap fun a =>
    let validT := G.transitions.filter fun t =>
      t.1 == a &&
      (List.range k).all fun p =>
        !(maskInLoc k G.locMask a p) ||
        (decide (t.2.1.getD p 0 < localSizeAt G.numStates p) &&
         decide (t.2.2.getD p 0 < localSizeAt G.numStates p))
    validT.flatMap fun t =>
      let t' := (G.stepEntry a t.2.1).getD t
      let srcLists := (List.range k).map fun p =>
        bif maskInLoc k G.locMask a p then
          ((List.range P2).filter (fun mask => mask.testBit a)).map fun mask =>
            localSizeAt G.numStates p + t.2.1.getD p 0 * P2 + mask
        else [0]
      let dstVec := (List.range k).map fun p =>
        bif maskInLoc k G.locMask a p then t'.2.2.getD p 0 else 0
      (listProd srcLists).map fun srcVec => (a, srcVec, dstVec)

private def baseVal (sp P2 q : ℕ) : ℕ :=
  if q < sp then q else (q - sp) / P2

private def baseVecOf (k : ℕ) (G : FinAsynSafetyGame k) (v : List ℕ) : List ℕ :=
  let P2 := 2 ^ G.toNumActs
  (List.range k).map fun p => baseVal (localSizeAt G.numStates p) P2 (v.getD p 0)

private def isDeadlockAugBool (k : ℕ) (G : FinAsynSafetyGame k) (v : List ℕ) : Bool :=
  let N := G.toNumActs
  let P2 := 2 ^ N
  let bv := baseVecOf k G v
  (List.range k).all (fun p => decide (localSizeAt G.numStates p ≤ v.getD p 0)) &&
  (List.range N).any (fun a => (G.stepEntry a bv).isSome) &&
  (List.range N).all fun a =>
    !((G.stepEntry a bv).isSome &&
      (List.range k).all fun p =>
        !(maskInLoc k G.locMask a p) ||
        ((v.getD p 0 - localSizeAt G.numStates p) % P2).testBit a)

private def augSafeList (k : ℕ) (G : FinAsynSafetyGame k) : List (List ℕ) :=
  let P2 := 2 ^ G.toNumActs
  let allStates := listProd ((List.range k).map fun p =>
    List.range (localSizeAt G.numStates p + localSizeAt G.numStates p * P2))
  allStates.filter fun v =>
    decide (baseVecOf k G v ∈ G.safe) && !(isDeadlockAugBool k G v)

/-- Computable finite realization of the `Asyn < ATS` reduction (`main.tex:733-799`) from finite
`k`-process deadlock-free safety asynchronous games to `k`-process global safety ATS games. -/
def finAsynToATS (k : ℕ) (G : FinAsynSafetyGame k) : FinATSSafetyGame k where
  numStates := (List.range k).map fun p =>
    localSizeAt G.numStates p + localSizeAt G.numStates p * 2 ^ G.toNumActs
  numActs := G.toNumActs + k
  locMask :=
    ((List.range G.toNumActs).map fun a =>
      bif (List.range k).any (fun q => (G.locMask.getD a 1).testBit q) then
        G.locMask.getD a 1
      else 1) ++
    ((List.range k).map fun p => 2 ^ p)
  transitions := regTrans k G ++ choiceTrans k G
  init := (List.range k).map fun p => G.init.getD p 0 % localSizeAt G.numStates p
  safe := augSafeList k G

/-! ### Primitive Recursiveness of `finAsynToATS` -/

private theorem primrec_toNumActs (k : ℕ) :
    Primrec (FinAsynSafetyGame.toNumActs (k := k)) := by
  have heq : (FinAsynSafetyGame.toNumActs (k := k)) = fun G => if k = 0 then 0 else G.numActs :=
    funext FinAsynSafetyGame.toNumActs_eq
  rw [heq]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]; exact Primrec.const 0
  · simp only [hk, ↓reduceIte]; exact FinAsynSafetyGame.primrec_numActs

private theorem primrec_isLocallyEnabledBool (k : ℕ) :
    Primrec fun x : FinAsynSafetyGame k × ℕ × ℕ × ℕ =>
      isLocallyEnabledBool k x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold isLocallyEnabledBool
  have hG : Primrec fun x : FinAsynSafetyGame k × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hp : Primrec fun x : FinAsynSafetyGame k × ℕ × ℕ × ℕ => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hsi : Primrec fun x : FinAsynSafetyGame k × ℕ × ℕ × ℕ => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec fun x : FinAsynSafetyGame k × ℕ × ℕ × ℕ => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hloc : Primrec fun x : FinAsynSafetyGame k × ℕ × ℕ × ℕ =>
      maskInLoc k x.1.locMask x.2.2.2 x.2.1 :=
    (primrec_maskInLoc k).comp ((FinAsynSafetyGame.primrec_locMask.comp hG).pair (ha.pair hp))
  refine Primrec.and.comp hloc ?_
  refine Primrec.list_any (FinAsynSafetyGame.primrec_transitions.comp hG) ?_
  have hG' : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.1.1 := hG.comp Primrec.fst
  have hp' : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.1.2.1 := hp.comp Primrec.fst
  have hsi' : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.1.2.2.1 := hsi.comp Primrec.fst
  have ha' : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.1.2.2.2 := ha.comp Primrec.fst
  have ht1 : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.2.1 := Primrec.fst.comp Primrec.snd
  have htsrc : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have htdst : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × (ℕ × List ℕ × List ℕ) =>
      z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.and.comp (Primrec.and.comp (Primrec.beq.comp ht1 ha')
    (Primrec.beq.comp ((Primrec.list_getD 0).comp htsrc hp') hsi')) ?_
  refine Primrec.list_all (Primrec.const (List.range k)) ?_
  have hin := (primrec_maskInLoc k).comp
    ((FinAsynSafetyGame.primrec_locMask.comp (hG'.comp Primrec.fst)).pair
      ((ha'.comp Primrec.fst).pair Primrec.snd))
  have hsz := primrec_localSizeAt.comp
    (FinAsynSafetyGame.primrec_numStates.comp (hG'.comp Primrec.fst)) Primrec.snd
  have hs1 := (PrimrecRel.decide Primrec.nat_lt).comp
    ((Primrec.list_getD 0).comp (htsrc.comp Primrec.fst) Primrec.snd) hsz
  have hs2 := (PrimrecRel.decide Primrec.nat_lt).comp
    ((Primrec.list_getD 0).comp (htdst.comp Primrec.fst) Primrec.snd) hsz
  exact Primrec.or.comp (Primrec.not.comp hin) (Primrec.and.comp hs1 hs2)

private theorem primrec_isAdmissibleBool (k : ℕ) :
    Primrec fun x : FinAsynSafetyGame k × ℕ × ℕ × ℕ =>
      isAdmissibleBool k x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold isAdmissibleBool
  refine Primrec.list_all (Primrec.list_range.comp ((primrec_toNumActs k).comp Primrec.fst)) ?_
  have hG : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × ℕ => z.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × ℕ => z.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hsi : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hmask : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × ℕ => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have ha : Primrec fun z : (FinAsynSafetyGame k × ℕ × ℕ × ℕ) × ℕ => z.2 := Primrec.snd
  have hbit := Primrec.nat_testBit.comp hmask ha
  have hloc := (primrec_maskInLoc k).comp
    ((FinAsynSafetyGame.primrec_locMask.comp hG).pair (ha.pair hp))
  have henv := (Primrec.list_getD false).comp (FinAsynSafetyGame.primrec_isEnv.comp hG) ha
  have hle := (primrec_isLocallyEnabledBool k).comp (hG.pair (hp.pair (hsi.pair ha)))
  exact Primrec.and.comp (Primrec.or.comp (Primrec.not.comp hbit) hloc)
    (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp henv hle)) hbit)

private theorem primrec_choiceTrans (k : ℕ) : Primrec (choiceTrans k) := by
  unfold choiceTrans
  refine Primrec.list_flatMap (Primrec.const (List.range k)) ?_
  have hsp : Primrec fun x : FinAsynSafetyGame k × ℕ => localSizeAt x.1.numStates x.2 :=
    primrec_localSizeAt.comp (FinAsynSafetyGame.primrec_numStates.comp Primrec.fst) Primrec.snd
  refine Primrec.list_flatMap (Primrec.list_range.comp hsp) ?_
  have hG : Primrec fun y : (FinAsynSafetyGame k × ℕ) × ℕ => y.1.1 := Primrec.fst.comp Primrec.fst
  have hp : Primrec fun y : (FinAsynSafetyGame k × ℕ) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
  have hsi : Primrec fun y : (FinAsynSafetyGame k × ℕ) × ℕ => y.2 := Primrec.snd
  have hN : Primrec fun y : (FinAsynSafetyGame k × ℕ) × ℕ => y.1.1.toNumActs :=
    (primrec_toNumActs k).comp hG
  have hP2 : Primrec fun y : (FinAsynSafetyGame k × ℕ) × ℕ => 2 ^ y.1.1.toNumActs :=
    Primrec.nat_pow.comp (Primrec.const 2) hN
  have hfilt : Primrec fun y : (FinAsynSafetyGame k × ℕ) × ℕ =>
      (List.range (2 ^ y.1.1.toNumActs)).filter (isAdmissibleBool k y.1.1 y.1.2 y.2) :=
    primrec_list_filter_param (Primrec.list_range.comp hP2)
      ((primrec_isAdmissibleBool k).comp
        ((hG.comp Primrec.fst).pair ((hp.comp Primrec.fst).pair
          ((hsi.comp Primrec.fst).pair Primrec.snd))))
  refine Primrec.list_map hfilt ?_
  have hG' : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ => z.1.1.1 :=
    hG.comp Primrec.fst
  have hp' : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ => z.1.1.2 :=
    hp.comp Primrec.fst
  have hsi' : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ => z.1.2 :=
    hsi.comp Primrec.fst
  have hN' : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ => z.1.1.1.toNumActs :=
    hN.comp Primrec.fst
  have hP2' : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ => 2 ^ z.1.1.1.toNumActs :=
    hP2.comp Primrec.fst
  have hsp' : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ =>
      localSizeAt z.1.1.1.numStates z.1.1.2 :=
    hsp.comp (Primrec.fst.comp Primrec.fst)
  have hmask : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ => z.2 := Primrec.snd
  have haId := Primrec.nat_add.comp hN' hp'
  have hsrc : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ =>
      (List.range k).map fun q => bif q == z.1.1.2 then z.1.2 else 0 :=
    Primrec.list_map (Primrec.const (List.range k))
      (Primrec.cond (Primrec.beq.comp Primrec.snd (hp'.comp Primrec.fst))
        (hsi'.comp Primrec.fst) (Primrec.const 0))
  have hdstVal := Primrec.nat_add.comp
    (Primrec.nat_add.comp hsp' (Primrec.nat_mul.comp hsi' hP2')) hmask
  have hdst : Primrec fun z : ((FinAsynSafetyGame k × ℕ) × ℕ) × ℕ =>
      (List.range k).map fun q =>
        bif q == z.1.1.2 then
          localSizeAt z.1.1.1.numStates z.1.1.2 + z.1.2 * 2 ^ z.1.1.1.toNumActs + z.2
        else 0 :=
    Primrec.list_map (Primrec.const (List.range k))
      (Primrec.cond (Primrec.beq.comp Primrec.snd (hp'.comp Primrec.fst))
        (hdstVal.comp Primrec.fst) (Primrec.const 0))
  exact haId.pair (hsrc.pair hdst)

private theorem primrec_regTrans (k : ℕ) : Primrec (regTrans k) := by
  unfold regTrans
  refine Primrec.list_flatMap (Primrec.list_range.comp (primrec_toNumActs k)) ?_
  have hvalid : Primrec fun x : FinAsynSafetyGame k × ℕ =>
      x.1.transitions.filter fun t =>
        t.1 == x.2 &&
        (List.range k).all fun p =>
          !(maskInLoc k x.1.locMask x.2 p) ||
          (decide (t.2.1.getD p 0 < localSizeAt x.1.numStates p) &&
           decide (t.2.2.getD p 0 < localSizeAt x.1.numStates p)) := by
    refine primrec_list_filter_param (FinAsynSafetyGame.primrec_transitions.comp Primrec.fst) ?_
    have hG : Primrec fun z : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => z.1.1 :=
      Primrec.fst.comp Primrec.fst
    have ha : Primrec fun z : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => z.1.2 :=
      Primrec.snd.comp Primrec.fst
    have ht1 : Primrec fun z : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => z.2.1 :=
      Primrec.fst.comp Primrec.snd
    have htsrc : Primrec fun z : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => z.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have htdst : Primrec fun z : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => z.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    refine Primrec.and.comp (Primrec.beq.comp ht1 ha) ?_
    refine Primrec.list_all (Primrec.const (List.range k)) ?_
    have hin := (primrec_maskInLoc k).comp
      ((FinAsynSafetyGame.primrec_locMask.comp (hG.comp Primrec.fst)).pair
        ((ha.comp Primrec.fst).pair Primrec.snd))
    have hsz := primrec_localSizeAt.comp
      (FinAsynSafetyGame.primrec_numStates.comp (hG.comp Primrec.fst)) Primrec.snd
    have hs1 := (PrimrecRel.decide Primrec.nat_lt).comp
      ((Primrec.list_getD 0).comp (htsrc.comp Primrec.fst) Primrec.snd) hsz
    have hs2 := (PrimrecRel.decide Primrec.nat_lt).comp
      ((Primrec.list_getD 0).comp (htdst.comp Primrec.fst) Primrec.snd) hsz
    exact Primrec.or.comp (Primrec.not.comp hin) (Primrec.and.comp hs1 hs2)
  refine Primrec.list_flatMap hvalid ?_
  have hG : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => y.1.1 :=
    Primrec.fst.comp Primrec.fst
  have ha : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => y.1.2 :=
    Primrec.snd.comp Primrec.fst
  have ht : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => y.2 := Primrec.snd
  have htsrc : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) => y.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp ht)
  have hP2 : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) =>
      2 ^ y.1.1.toNumActs :=
    Primrec.nat_pow.comp (Primrec.const 2) ((primrec_toNumActs k).comp hG)
  have ht' : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) =>
      (y.1.1.stepEntry y.1.2 y.2.2.1).getD y.2 :=
    primrec_option_getD
      ((FinAsynSafetyGame.primrec_stepEntry k).comp (hG.pair (ha.pair htsrc))) ht
  have hsrcLists : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) =>
      (List.range k).map fun p =>
        bif maskInLoc k y.1.1.locMask y.1.2 p then
          ((List.range (2 ^ y.1.1.toNumActs)).filter (fun mask => mask.testBit y.1.2)).map
            fun mask =>
              localSizeAt y.1.1.numStates p + y.2.2.1.getD p 0 * 2 ^ y.1.1.toNumActs + mask
        else [0] := by
    refine Primrec.list_map (Primrec.const (List.range k)) ?_
    have hG1 : Primrec fun w : ((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
        w.1.1.1 := hG.comp Primrec.fst
    have ha1 : Primrec fun w : ((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
        w.1.1.2 := ha.comp Primrec.fst
    have htsrc1 : Primrec fun w : ((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
        w.1.2.2.1 := htsrc.comp Primrec.fst
    have hP21 : Primrec fun w : ((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
        2 ^ w.1.1.1.toNumActs := hP2.comp Primrec.fst
    have hp1 : Primrec fun w : ((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ => w.2 :=
      Primrec.snd
    have hcond := (primrec_maskInLoc k).comp
      ((FinAsynSafetyGame.primrec_locMask.comp hG1).pair (ha1.pair hp1))
    have hmasks : Primrec fun w : ((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
        (List.range (2 ^ w.1.1.1.toNumActs)).filter (fun mask => mask.testBit w.1.1.2) :=
      primrec_list_filter_param (Primrec.list_range.comp hP21)
        (Primrec.nat_testBit.comp Primrec.snd (ha1.comp Primrec.fst))
    have hbranch : Primrec fun w : ((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ =>
        ((List.range (2 ^ w.1.1.1.toNumActs)).filter (fun mask => mask.testBit w.1.1.2)).map
          fun mask =>
            localSizeAt w.1.1.1.numStates w.2 +
              w.1.2.2.1.getD w.2 0 * 2 ^ w.1.1.1.toNumActs + mask := by
      refine Primrec.list_map hmasks ?_
      have hsp : Primrec fun z : (((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ) × ℕ =>
          localSizeAt z.1.1.1.1.numStates z.1.2 :=
        primrec_localSizeAt.comp
          (FinAsynSafetyGame.primrec_numStates.comp (hG1.comp Primrec.fst)) (hp1.comp Primrec.fst)
      have hsv : Primrec fun z : (((FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ)) × ℕ) × ℕ =>
          z.1.1.2.2.1.getD z.1.2 0 :=
        (Primrec.list_getD 0).comp (htsrc1.comp Primrec.fst) (hp1.comp Primrec.fst)
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp hsp (Primrec.nat_mul.comp hsv (hP21.comp Primrec.fst))) Primrec.snd
    exact Primrec.cond hcond hbranch (Primrec.const [0])
  have hdstVec : Primrec fun y : (FinAsynSafetyGame k × ℕ) × (ℕ × List ℕ × List ℕ) =>
      (List.range k).map fun p =>
        bif maskInLoc k y.1.1.locMask y.1.2 p then
          ((y.1.1.stepEntry y.1.2 y.2.2.1).getD y.2).2.2.getD p 0
        else 0 := by
    refine Primrec.list_map (Primrec.const (List.range k)) ?_
    have hcond := (primrec_maskInLoc k).comp
      ((FinAsynSafetyGame.primrec_locMask.comp (hG.comp Primrec.fst)).pair
        ((ha.comp Primrec.fst).pair Primrec.snd))
    have hd := (Primrec.list_getD 0).comp
      (Primrec.snd.comp (Primrec.snd.comp (ht'.comp Primrec.fst))) Primrec.snd
    exact Primrec.cond hcond hd (Primrec.const 0)
  refine Primrec.list_map (primrec_listProd.comp hsrcLists) ?_
  exact (ha.comp Primrec.fst).pair (Primrec.snd.pair (hdstVec.comp Primrec.fst))

private theorem primrec_baseVecOf (k : ℕ) :
    Primrec₂ (baseVecOf k) := by
  unfold baseVecOf baseVal
  refine Primrec.list_map (Primrec.const (List.range k)) ?_
  have hG : Primrec fun z : (FinAsynSafetyGame k × List ℕ) × ℕ => z.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hv : Primrec fun z : (FinAsynSafetyGame k × List ℕ) × ℕ => z.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hp : Primrec fun z : (FinAsynSafetyGame k × List ℕ) × ℕ => z.2 := Primrec.snd
  have hsp := primrec_localSizeAt.comp (FinAsynSafetyGame.primrec_numStates.comp hG) hp
  have hP2 := Primrec.nat_pow.comp (Primrec.const 2) ((primrec_toNumActs k).comp hG)
  have hq := (Primrec.list_getD 0).comp hv hp
  exact Primrec.ite (PrimrecRel.comp Primrec.nat_lt hq hsp) hq
    (Primrec.nat_div.comp (Primrec.nat_sub.comp hq hsp) hP2)

private theorem primrec_isDeadlockAugBool (k : ℕ) :
    Primrec₂ (isDeadlockAugBool k) := by
  unfold isDeadlockAugBool
  have hG : Primrec fun x : FinAsynSafetyGame k × List ℕ => x.1 := Primrec.fst
  have hv : Primrec fun x : FinAsynSafetyGame k × List ℕ => x.2 := Primrec.snd
  have hN := (primrec_toNumActs k).comp hG
  have hP2 := Primrec.nat_pow.comp (Primrec.const 2) hN
  have hbv : Primrec fun x : FinAsynSafetyGame k × List ℕ => baseVecOf k x.1 x.2 :=
    primrec_baseVecOf k
  have hc1 : Primrec fun x : FinAsynSafetyGame k × List ℕ =>
      (List.range k).all fun p => decide (localSizeAt x.1.numStates p ≤ x.2.getD p 0) :=
    Primrec.list_all (Primrec.const (List.range k))
      ((PrimrecRel.decide Primrec.nat_le).comp
        (primrec_localSizeAt.comp
          (FinAsynSafetyGame.primrec_numStates.comp (hG.comp Primrec.fst)) Primrec.snd)
        ((Primrec.list_getD 0).comp (hv.comp Primrec.fst) Primrec.snd))
  have hc2 : Primrec fun x : FinAsynSafetyGame k × List ℕ =>
      (List.range x.1.toNumActs).any fun a => (x.1.stepEntry a (baseVecOf k x.1 x.2)).isSome :=
    Primrec.list_any (Primrec.list_range.comp hN)
      (primrec_option_isSome.comp
        ((FinAsynSafetyGame.primrec_stepEntry k).comp
          ((hG.comp Primrec.fst).pair (Primrec.snd.pair (hbv.comp Primrec.fst)))))
  have hc3 : Primrec fun x : FinAsynSafetyGame k × List ℕ =>
      (List.range x.1.toNumActs).all fun a =>
        !((x.1.stepEntry a (baseVecOf k x.1 x.2)).isSome &&
          (List.range k).all fun p =>
            !(maskInLoc k x.1.locMask a p) ||
            ((x.2.getD p 0 - localSizeAt x.1.numStates p) % 2 ^ x.1.toNumActs).testBit a) := by
    refine Primrec.list_all (Primrec.list_range.comp hN) ?_
    have hen := primrec_option_isSome.comp
      ((FinAsynSafetyGame.primrec_stepEntry k).comp
        ((hG.comp Primrec.fst).pair (Primrec.snd.pair (hbv.comp Primrec.fst))))
    have hall : Primrec fun y : (FinAsynSafetyGame k × List ℕ) × ℕ =>
        (List.range k).all fun p =>
          !(maskInLoc k y.1.1.locMask y.2 p) ||
          ((y.1.2.getD p 0 - localSizeAt y.1.1.numStates p) % 2 ^ y.1.1.toNumActs).testBit y.2 := by
      refine Primrec.list_all (Primrec.const (List.range k)) ?_
      have hG2 : Primrec fun z : ((FinAsynSafetyGame k × List ℕ) × ℕ) × ℕ => z.1.1.1 :=
        hG.comp (Primrec.fst.comp Primrec.fst)
      have hv2 : Primrec fun z : ((FinAsynSafetyGame k × List ℕ) × ℕ) × ℕ => z.1.1.2 :=
        hv.comp (Primrec.fst.comp Primrec.fst)
      have ha2 : Primrec fun z : ((FinAsynSafetyGame k × List ℕ) × ℕ) × ℕ => z.1.2 :=
        Primrec.snd.comp Primrec.fst
      have hp2 : Primrec fun z : ((FinAsynSafetyGame k × List ℕ) × ℕ) × ℕ => z.2 := Primrec.snd
      have hin := (primrec_maskInLoc k).comp
        ((FinAsynSafetyGame.primrec_locMask.comp hG2).pair (ha2.pair hp2))
      have hsp := primrec_localSizeAt.comp
        (FinAsynSafetyGame.primrec_numStates.comp hG2) hp2
      have hq := (Primrec.list_getD 0).comp hv2 hp2
      have hmask := Primrec.nat_mod.comp (Primrec.nat_sub.comp hq hsp)
        (hP2.comp (Primrec.fst.comp Primrec.fst))
      exact Primrec.or.comp (Primrec.not.comp hin) (Primrec.nat_testBit.comp hmask ha2)
    exact Primrec.not.comp (Primrec.and.comp hen hall)
  exact Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3

/-- The finite `Asyn < ATS` translation `finAsynToATS k` is primitive recursive for every `k`. -/
theorem primrec_finAsynToATS (k : ℕ) : Primrec (finAsynToATS k) := by
  unfold finAsynToATS augSafeList
  have hN := primrec_toNumActs k
  have hP2 : Primrec fun G : FinAsynSafetyGame k => 2 ^ G.toNumActs :=
    Primrec.nat_pow.comp (Primrec.const 2) hN
  have hNS : Primrec fun G : FinAsynSafetyGame k =>
      (List.range k).map fun p =>
        localSizeAt G.numStates p + localSizeAt G.numStates p * 2 ^ G.toNumActs := by
    refine Primrec.list_map (Primrec.const (List.range k)) ?_
    have hsp : Primrec fun z : FinAsynSafetyGame k × ℕ => localSizeAt z.1.numStates z.2 :=
      primrec_localSizeAt.comp (FinAsynSafetyGame.primrec_numStates.comp Primrec.fst) Primrec.snd
    exact Primrec.nat_add.comp hsp (Primrec.nat_mul.comp hsp (hP2.comp Primrec.fst))
  have hNA : Primrec fun G : FinAsynSafetyGame k => G.toNumActs + k :=
    Primrec.nat_add.comp hN (Primrec.const k)
  have hLM : Primrec fun G : FinAsynSafetyGame k =>
      ((List.range G.toNumActs).map fun a =>
        bif (List.range k).any (fun q => (G.locMask.getD a 1).testBit q) then
          G.locMask.getD a 1
        else 1) ++ ((List.range k).map fun p => 2 ^ p) := by
    refine Primrec.list_append.comp ?_ (Primrec.const ((List.range k).map fun p => 2 ^ p))
    refine Primrec.list_map (Primrec.list_range.comp hN) ?_
    have hm : Primrec fun z : FinAsynSafetyGame k × ℕ => z.1.locMask.getD z.2 1 :=
      (Primrec.list_getD 1).comp (FinAsynSafetyGame.primrec_locMask.comp Primrec.fst) Primrec.snd
    have hany : Primrec fun z : FinAsynSafetyGame k × ℕ =>
        (List.range k).any (fun q => (z.1.locMask.getD z.2 1).testBit q) :=
      Primrec.list_any (Primrec.const (List.range k))
        (Primrec.nat_testBit.comp (hm.comp Primrec.fst) Primrec.snd)
    exact Primrec.cond hany hm (Primrec.const 1)
  have hTr : Primrec fun G : FinAsynSafetyGame k => regTrans k G ++ choiceTrans k G :=
    Primrec.list_append.comp (primrec_regTrans k) (primrec_choiceTrans k)
  have hIn : Primrec fun G : FinAsynSafetyGame k =>
      (List.range k).map fun p => G.init.getD p 0 % localSizeAt G.numStates p :=
    Primrec.list_map (Primrec.const (List.range k))
      (Primrec.nat_mod.comp
        ((Primrec.list_getD 0).comp (FinAsynSafetyGame.primrec_init.comp Primrec.fst) Primrec.snd)
        (primrec_localSizeAt.comp
          (FinAsynSafetyGame.primrec_numStates.comp Primrec.fst) Primrec.snd))
  have hAll : Primrec fun G : FinAsynSafetyGame k =>
      listProd ((List.range k).map fun p =>
        List.range (localSizeAt G.numStates p + localSizeAt G.numStates p * 2 ^ G.toNumActs)) := by
    refine primrec_listProd.comp (Primrec.list_map (Primrec.const (List.range k)) ?_)
    have hsp : Primrec fun z : FinAsynSafetyGame k × ℕ => localSizeAt z.1.numStates z.2 :=
      primrec_localSizeAt.comp (FinAsynSafetyGame.primrec_numStates.comp Primrec.fst) Primrec.snd
    exact Primrec.list_range.comp
      (Primrec.nat_add.comp hsp (Primrec.nat_mul.comp hsp (hP2.comp Primrec.fst)))
  have hSf : Primrec fun G : FinAsynSafetyGame k =>
      (listProd ((List.range k).map fun p =>
        List.range (localSizeAt G.numStates p +
          localSizeAt G.numStates p * 2 ^ G.toNumActs))).filter
        fun v => decide (baseVecOf k G v ∈ G.safe) && !(isDeadlockAugBool k G v) :=
    primrec_list_filter_param hAll
      (Primrec.and.comp
        ((primrec_list_mem (primrec_baseVecOf k)
          (FinAsynSafetyGame.primrec_safe.comp Primrec.fst)).of_eq fun _ =>
            Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]))
        (Primrec.not.comp (primrec_isDeadlockAugBool k)))
  exact FinATSSafetyGame.primrec_mk hNS hNA hLM hTr hIn hSf

/-! ### Semantic Equivalence of `finAsynToATS` with `asynToATS_safety` -/

private noncomputable def augFinEquiv (S N : ℕ) :
    AugState (Fin S) (Fin N) ≃ Fin (S + S * 2 ^ N) where
  toFun
    | .inl si => ⟨si.val, by have := Nat.two_pow_pos N; omega⟩
    | .inr (si, X) =>
      ⟨S + si.val * 2 ^ N + (setFinEquivBitmask N X).val, by
        have h1 : si.val + 1 ≤ S := si.isLt
        have h2 : (setFinEquivBitmask N X).val < 2 ^ N := (setFinEquivBitmask N X).isLt
        have h3 : si.val * 2 ^ N + 2 ^ N ≤ S * 2 ^ N := by
          calc si.val * 2 ^ N + 2 ^ N = (si.val + 1) * 2 ^ N := (Nat.succ_mul si.val (2 ^ N)).symm
            _ ≤ S * 2 ^ N := Nat.mul_le_mul_right _ h1
        omega⟩
  invFun q :=
    if h : q.val < S then
      .inl ⟨q.val, h⟩
    else
      let r := q.val - S
      have hr : r < S * 2 ^ N := by omega
      have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
      .inr (⟨r / 2 ^ N, (Nat.div_lt_iff_lt_mul hpos).2 hr⟩,
        (setFinEquivBitmask N).symm ⟨r % 2 ^ N, Nat.mod_lt _ hpos⟩)
  left_inv q := by
    cases q with
    | inl si =>
      simp [si.isLt]
    | inr p =>
      rcases p with ⟨si, X⟩
      have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
      have hge : ¬ (S + si.val * 2 ^ N + (setFinEquivBitmask N X).val < S) := by omega
      have hsub : S + si.val * 2 ^ N + (setFinEquivBitmask N X).val - S =
          (setFinEquivBitmask N X).val + 2 ^ N * si.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
      have hdiv : (S + si.val * 2 ^ N + (setFinEquivBitmask N X).val - S) / 2 ^ N = si.val := by
        rw [hsub, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt (setFinEquivBitmask N X).isLt, Nat.zero_add]
      have hmod : (S + si.val * 2 ^ N + (setFinEquivBitmask N X).val - S) % 2 ^ N =
          (setFinEquivBitmask N X).val := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (setFinEquivBitmask N X).isLt]
      simp only [hge, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext hdiv, ?_⟩
      have hfin : (⟨(S + si.val * 2 ^ N + (setFinEquivBitmask N X).val - S) % 2 ^ N,
          Nat.mod_lt _ hpos⟩ : Fin (2 ^ N)) = setFinEquivBitmask N X := Fin.ext hmod
      rw [hfin, Equiv.symm_apply_apply]
  right_inv q := by
    apply Fin.ext
    by_cases h : q.val < S
    · simp [h]
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
      have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
      have hdm := Nat.div_add_mod (q.val - S) (2 ^ N)
      rw [Nat.mul_comm] at hdm
      omega

private def choiceActEquiv {k N : ℕ} (hk : 0 < k) :
    ChoiceAct (Fin k) (Fin N) ≃ Fin (N + k) where
  toFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr p => ⟨N + p.val, by omega⟩
  invFun a :=
    if h : a.val < N then .inl ⟨a.val, h⟩
    else .inr ⟨a.val - N, by omega⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.isLt]
    | inr p =>
      have h : ¬ N + p.val < N := by omega
      simp [h]
  right_inv a := by
    apply Fin.ext
    by_cases h : a.val < N
    · simp [h]
    · simp only [h, ↓reduceDIte]
      omega

private theorem localSizeAt_finAsynToATS {k : ℕ} (G : FinAsynSafetyGame k) (p : Fin k) :
    localSizeAt (finAsynToATS k G).numStates p.val =
      localSizeAt G.numStates p.val + localSizeAt G.numStates p.val * 2 ^ G.toNumActs := by
  have hlt : p.val < (finAsynToATS k G).numStates.length := by
    simp only [finAsynToATS, List.length_map, List.length_range]; exact p.isLt
  rw [localSizeAt_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [finAsynToATS, List.getElem_map, List.getElem_range]
  have hpos := localSizeAt_pos G.numStates p.val
  have : 1 ≤ localSizeAt G.numStates p.val + localSizeAt G.numStates p.val * 2 ^ G.toNumActs := by
    omega
  exact Nat.max_eq_left this

private theorem stepEntry_congr_loc {k : ℕ} (G : FinAsynSafetyGame k) (a : ℕ)
    {v₁ v₂ : List ℕ} (h : ∀ p < k, maskInLoc k G.locMask a p = true → v₁.getD p 0 = v₂.getD p 0) :
    G.stepEntry a v₁ = G.stepEntry a v₂ := by
  rw [FinAsynSafetyGame.stepEntry_eq, FinAsynSafetyGame.stepEntry_eq]
  congr 1
  funext t
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h1 p hp
    rcases h1 p hp with hf | ⟨heq, hlt⟩
    · exact Or.inl hf
    · by_cases hm : maskInLoc k G.locMask a p = true
      · exact Or.inr ⟨heq.trans (h p hp hm), hlt⟩
      · exact Or.inl (Bool.eq_false_iff.2 hm)
  · intro h2 p hp
    rcases h2 p hp with hf | ⟨heq, hlt⟩
    · exact Or.inl hf
    · by_cases hm : maskInLoc k G.locMask a p = true
      · exact Or.inr ⟨heq.trans (h p hp hm).symm, hlt⟩
      · exact Or.inl (Bool.eq_false_iff.2 hm)

/-- **Exact semantic equivalence for finite `Asyn < ATS`**: for every `k : ℕ` and every finite
`k`-process deadlock-free safety asynchronous game `G`, `G` admits a winning distributed strategy
if and only if `finAsynToATS k G` admits a winning distributed strategy. -/
theorem finAsynToATS_hasWinningStrategy_iff {k : ℕ} (G : FinAsynSafetyGame k) :
    G.HasWinningStrategy ↔ (finAsynToATS k G).HasWinningStrategy := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [FinAsynSafetyGame.hasWinningStrategy_iff, FinATSSafetyGame.hasWinningStrategy_iff]
    change (AsynGame.deadlockFreeSafety G.toDAA G.toInit G.toIsEnv G.toSafe).HasWinningStrategy ↔
      (ATSGame.safety (finAsynToATS 0 G).toATS (finAsynToATS 0 G).toInit
        (finAsynToATS 0 G).toSafe).HasWinningStrategy
    have hwin1 :
        (AsynGame.deadlockFreeSafety G.toDAA G.toInit G.toIsEnv G.toSafe).HasWinningStrategy ↔
          [] ∈ G.safe := by
      rw [AsynGame.hasWinningStrategy_iff]
      constructor
      · rintro ⟨σ, hσ⟩
        obtain ⟨T, hmax, h1⟩ := σ.exists_maximal_conforming_of_consistent
          AsynStrategy.IsConsistent.one
        have hsafe := ((AsynGame.isWinningStrategy_iff _ σ).1 hσ T hmax).1 1 h1 G.toInit
          (G.toDAA.runTrace_one G.toInit)
        rw [FinAsynSafetyGame.mem_toSafe_iff,
          List.eq_nil_of_length_eq_zero (stateVec_length G.toInit)] at hsafe
        exact hsafe
      · intro hnil
        let σ : AsynStrategy (AsynGame.deadlockFreeSafety G.toDAA G.toInit G.toIsEnv G.toSafe) :=
          { choose := fun p _ => Fin.elim0 p
            choose_subset := fun p => Fin.elim0 p
            choose_view := fun p => Fin.elim0 p }
        refine ⟨σ, (AsynGame.isWinningStrategy_iff _ σ).2 fun T _ => ⟨?_, ?_⟩⟩
        · intro t _ s hrun
          have hs : s = G.toInit := funext fun p => Fin.elim0 p
          rw [hs, FinAsynSafetyGame.mem_toSafe_iff,
            List.eq_nil_of_length_eq_zero (stateVec_length G.toInit)]
          exact hnil
        · intro _ _ _ _ a
          exact Fin.elim0 a
    have hwin2 : (ATSGame.safety (finAsynToATS 0 G).toATS (finAsynToATS 0 G).toInit
        (finAsynToATS 0 G).toSafe).HasWinningStrategy ↔ [] ∈ G.safe := by
      rw [ATSGame.hasWinningStrategy_iff]
      constructor
      · rintro ⟨σ, hσ⟩
        have hsafe := (ATSGame.isWinning_safety_iff σ).1 hσ 1 σ.one_mem
        rw [σ.init] at hsafe
        change (finAsynToATS 0 G).toInit ∈ (finAsynToATS 0 G).toSafe at hsafe
        rw [FinATSSafetyGame.mem_toSafe_iff,
          List.eq_nil_of_length_eq_zero (stateVec_length (finAsynToATS 0 G).toInit)] at hsafe
        simp only [finAsynToATS, augSafeList, baseVecOf, List.range_zero, List.map_nil,
          List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hsafe
        exact hsafe.2.1
      · intro hnil
        let σ : DistStrategy (finAsynToATS 0 G).toATS (finAsynToATS 0 G).toInit :=
          { dom := Set.univ
            val := fun _ => (finAsynToATS 0 G).toInit
            one_mem := trivial
            init := rfl
            down_closed := fun _ _ => trivial
            enabled_mem := fun _ _ => trivial
            step := fun {_ a} _ _ => Fin.elim0 a }
        refine ⟨σ, (ATSGame.isWinning_safety_iff σ).2 fun _ _ => ?_⟩
        dsimp only [σ]
        rw [FinATSSafetyGame.mem_toSafe_iff,
          List.eq_nil_of_length_eq_zero (stateVec_length (finAsynToATS 0 G).toInit)]
        simp only [finAsynToATS, augSafeList, baseVecOf, isDeadlockAugBool, List.range_zero,
          List.map_nil, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Bool.and_eq_false_iff, List.all_nil, Bool.true_and, List.any_eq_false, List.mem_range,
          List.all_eq_false]
        refine ⟨mem_listProd_iff.2 ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hnil, ?_⟩
        by_cases h : ∀ x < G.toNumActs, ¬ (G.stepEntry x []).isSome = true
        · exact Or.inl h
        · push Not at h
          rcases h with ⟨x, hx, hsome⟩
          exact Or.inr ⟨x, hx, by simp [hsome]⟩
    rw [hwin1, hwin2]
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  rw [FinAsynSafetyGame.hasWinningStrategy_iff, FinATSSafetyGame.hasWinningStrategy_iff]
  change (AsynGame.deadlockFreeSafety G.toDAA G.toInit G.toIsEnv G.toSafe).HasWinningStrategy ↔
    (finAsynToATS k G).toATSGame.HasWinningStrategy
  rw [asyn_lt_ats_deadlockFree_safety G.toDAA G.toInit G.toIsEnv G.toSafe]
  let H := finAsynToATS k G
  have hNA_eq : H.toNumActs = G.toNumActs + k := by
    rw [FinATSSafetyGame.toNumActs_eq]
    simp only [hk0, ↓reduceIte, H, finAsynToATS]
  let eAct : ChoiceAct (Fin k) (Fin G.toNumActs) ≃ Fin H.toNumActs :=
    (choiceActEquiv hk).trans (Fin.castOrderIso hNA_eq.symm).toEquiv
  have hlocMask_inl : ∀ a : Fin G.toNumActs,
      maskInLoc k H.locMask (eAct (.inl a)).val = maskInLoc k G.locMask a.val := by
    intro a
    funext p
    have hlt : a.val < H.locMask.length := by
      simp only [H, finAsynToATS, List.length_append, List.length_map, List.length_range]
      omega
    have hget : H.locMask.getD a.val 1 =
        bif (List.range k).any (fun q => (G.locMask.getD a.val 1).testBit q) then
          G.locMask.getD a.val 1
        else 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [H, finAsynToATS]
      rw [List.getElem_append_left (by simp [a.isLt])]
      simp
    have heVal : (eAct (.inl a)).val = a.val := rfl
    rw [heVal, maskInLoc_eq, maskInLoc_eq, hget]
    cases hany : (List.range k).any (fun q => (G.locMask.getD a.val 1).testBit q) with
    | true =>
      simp only [Bool.cond_true, hany, ↓reduceIte]
    | false =>
      have h1any : (List.range k).any (fun q => (1 : ℕ).testBit q) = true :=
        List.any_eq_true.2 ⟨0, List.mem_range.2 hk, rfl⟩
      simp only [Bool.cond_false, h1any, ↓reduceIte, Bool.false_eq_true]
      cases p with
      | zero => rfl
      | succ n =>
        have hlt2 : (1 : ℕ) < 2 ^ (n + 1) := by
          have : 2 ≤ 2 ^ (n + 1) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp [Nat.testBit_lt_two_pow hlt2]
  have hlocMask_inr : ∀ (i : Fin k) (p : ℕ),
      maskInLoc k H.locMask (eAct (.inr i)).val p = decide (p = i.val) := by
    intro i p
    have heVal : (eAct (.inr i)).val = G.toNumActs + i.val := rfl
    rw [heVal]
    have hlt : G.toNumActs + i.val < H.locMask.length := by
      simp only [H, finAsynToATS, List.length_append, List.length_map, List.length_range]
      omega
    have hget : H.locMask.getD (G.toNumActs + i.val) 1 = 2 ^ i.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [H, finAsynToATS]
      rw [List.getElem_append_right (by simp)]
      simp
    have hm := maskInLoc_eq_testBit (k := k) (locMask := H.locMask)
      (a := G.toNumActs + i.val) (p := p) (q := i.val) i.isLt
      (by rw [hget]; exact Nat.testBit_two_pow_self)
    rw [hm, hget, Nat.testBit_two_pow]
    by_cases hpi : p = i.val
    · subst hpi; simp
    · have hip : i.val ≠ p := Ne.symm hpi
      simp [hpi, hip]
  have hloc : ∀ x : ChoiceAct (Fin k) (Fin G.toNumActs),
      H.toAlpha.loc (eAct x) = (choiceAlpha G.toAlpha).loc x := by
    intro x
    ext p
    rw [FinATSSafetyGame.mem_toAlpha_loc_iff]
    cases x with
    | inl a =>
      rw [hlocMask_inl a]
      exact (FinAsynSafetyGame.mem_toAlpha_loc_iff G a p).symm
    | inr i =>
      rw [hlocMask_inr i p.val, decide_eq_true_eq]
      change p.val = i.val ↔ p = i
      exact ⟨Fin.ext, congrArg Fin.val⟩
  set AG := AsynGame.deadlockFreeSafety G.toDAA G.toInit G.toIsEnv G.toSafe
  let eS : ∀ p : Fin k,
      (asynToATS_ats AG).LocalState p ≃ H.toATS.LocalState p :=
    fun p => (augFinEquiv (localSizeAt G.numStates p.val) G.toNumActs).trans
      (Fin.castOrderIso (localSizeAt_finAsynToATS G p).symm).toEquiv
  have heS_inl : ∀ (p : Fin k) (si : AG.daa.LocalState p),
      (eS p (.inl si)).val = si.val := fun _ _ => rfl
  have heS_inr : ∀ (p : Fin k) (si : AG.daa.LocalState p)
      (X : Set (Fin G.toNumActs)),
      (eS p (.inr (si, X))).val =
        localSizeAt G.numStates p.val + si.val * 2 ^ G.toNumActs +
          (setFinEquivBitmask G.toNumActs X).val := fun _ _ _ => rfl
  refine ATSGame.hasWinningStrategy_safety_iff_of_equiv eAct hloc eS ?_ ?_ ?_
  · intro x q q'
    let eG : (asynToATS_ats AG).GlobalState → H.toATS.GlobalState :=
      fun s p => eS p (s p)
    change (asynToATS_ats AG).globalDelta x q q' ↔
      H.toATS.globalDelta (eAct x) (eG q) (eG q')
    rw [H.toATS_globalDelta_iff]
    cases x with
    | inr i =>
      rw [asynToATS_globalDelta_choice_iff]
      have hother_iff : (∀ p : Fin k, p ≠ i → q p = q' p) ↔
          (∀ p : Fin k, maskInLoc k H.locMask (eAct (.inr i)).val p.val ≠ true →
            eG q p = eG q' p) := by
        constructor
        · intro h p hp
          rw [hlocMask_inr, ne_eq, decide_eq_true_eq] at hp
          exact congrArg (eS p) (h p fun hpi => hp (congrArg Fin.val hpi))
        · intro h p hp
          apply (eS p).injective
          refine h p ?_
          rw [hlocMask_inr, ne_eq, decide_eq_true_eq]
          exact fun hv => hp (Fin.ext hv)
      constructor
      · rintro ⟨si, X, hqi, hqi', hadm, hother⟩
        rw [admissibleChoice_iff] at hadm
        refine ⟨?_, hother_iff.1 hother⟩
        let sp := localSizeAt G.numStates i.val
        let mask := (setFinEquivBitmask G.toNumActs X).val
        have hadm_b : isAdmissibleBool k G i.val si.val mask = true := by
          unfold isAdmissibleBool
          rw [List.all_eq_true]
          intro a ha
          have ha_lt : a < G.toNumActs := List.mem_range.1 ha
          let af : Fin G.toNumActs := ⟨a, ha_lt⟩
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          constructor
          · by_cases hb : mask.testBit a = true
            · right
              have haX : af ∈ X := (testBit_setFinEquivBitmask G.toNumActs X af).1 hb
              exact (FinAsynSafetyGame.mem_toAlpha_loc_iff G af i).1 (hadm.1 af haX)
            · left; exact Bool.eq_false_iff.2 hb
          · by_cases henv_le : (G.isEnv.getD a false && isLocallyEnabledBool k G i.val si.val a) =
                true
            · right
              obtain ⟨henv, hle⟩ := Bool.and_eq_true_iff.1 henv_le
              have hle' : G.toDAA.locallyEnabled i si af :=
                (G.toDAA_locallyEnabled_iff i si af).2 (Bool.and_eq_true_iff.1 hle)
              have haX : af ∈ X := hadm.2 af ((FinAsynSafetyGame.toIsEnv_iff G af).2 henv) hle'
              exact (testBit_setFinEquivBitmask G.toNumActs X af).2 haX
            · left; exact Bool.eq_false_iff.2 henv_le
        let t := (G.toNumActs + i.val,
          (List.range k).map (fun r => bif r == i.val then si.val else 0),
          (List.range k).map (fun r =>
            bif r == i.val then sp + si.val * 2 ^ G.toNumActs + mask else 0))
        have ht_mem : t ∈ H.transitions := by
          refine List.mem_append_right _ ?_
          unfold choiceTrans
          rw [List.mem_flatMap]
          refine ⟨i.val, List.mem_range.2 i.isLt, List.mem_flatMap.2 ⟨si.val,
            List.mem_range.2 si.isLt, List.mem_map.2 ⟨mask, List.mem_filter.2
              ⟨List.mem_range.2 (setFinEquivBitmask G.toNumActs X).isLt, hadm_b⟩, rfl⟩⟩⟩
        refine ⟨t, ht_mem, rfl, fun p hp => ?_⟩
        rw [hlocMask_inr, decide_eq_true_eq] at hp
        have hpi : p = i := Fin.ext hp
        subst hpi
        have hlt1 : p.val < ((List.range k).map fun r =>
            bif r == p.val then si.val else 0).length := by
          simp [p.isLt]
        have hlt2 : p.val < ((List.range k).map fun r =>
            bif r == p.val then sp + si.val * 2 ^ G.toNumActs + mask else 0).length := by
          simp [p.isLt]
        constructor
        · dsimp only [t]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
          simp [eG, hqi, heS_inl]
        · dsimp only [t]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
          simp [eG, hqi', heS_inr, sp, mask]
      · rintro ⟨⟨t, ht_mem, ht1, htloc⟩, hother⟩
        have ht_choice : t ∈ choiceTrans k G := by
          rcases List.mem_append.1 ht_mem with hreg | hch
          · unfold regTrans at hreg
            obtain ⟨a, ha, hrest⟩ := List.mem_flatMap.1 hreg
            obtain ⟨_, _, hrest2⟩ := List.mem_flatMap.1 hrest
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hrest2
            have ha_lt : a < G.toNumActs := List.mem_range.1 ha
            change a = G.toNumActs + i.val at ht1
            omega
          · exact hch
        unfold choiceTrans at ht_choice
        obtain ⟨p0, hp0, hrest1⟩ := List.mem_flatMap.1 ht_choice
        obtain ⟨si0, hsi0, hrest2⟩ := List.mem_flatMap.1 hrest1
        obtain ⟨mask, hmask, rfl⟩ := List.mem_map.1 hrest2
        obtain ⟨hmask_lt, hadm_b⟩ := List.mem_filter.1 hmask
        have hp0_eq : p0 = i.val := by
          change G.toNumActs + p0 = G.toNumActs + i.val at ht1; omega
        subst hp0_eq
        have hsi0_lt : si0 < localSizeAt G.numStates i.val := List.mem_range.1 hsi0
        have hmask_lt' : mask < 2 ^ G.toNumActs := List.mem_range.1 hmask_lt
        let si : AG.daa.LocalState i := ⟨si0, hsi0_lt⟩
        let X : Set (Fin G.toNumActs) := (setFinEquivBitmask G.toNumActs).symm ⟨mask, hmask_lt'⟩
        have hti := htloc i (by rw [hlocMask_inr]; simp)
        have hlt1 : i.val < ((List.range k).map fun r =>
            bif r == i.val then si0 else 0).length := by
          simp [i.isLt]
        have hlt2 : i.val < ((List.range k).map fun r =>
            bif r == i.val then localSizeAt G.numStates i.val + si0 * 2 ^ G.toNumActs + mask
            else 0).length := by
          simp [i.isLt]
        have hqi_val : (eG q i).val = (eS i (.inl si)).val := by
          have h1 := hti.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some] at h1
          simp only [List.getElem_map, List.getElem_range, beq_self_eq_true, Bool.cond_true] at h1
          exact h1.symm
        have hqi'_val : (eG q' i).val = (eS i (.inr (si, X))).val := by
          have h2 := hti.2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at h2
          simp only [List.getElem_map, List.getElem_range, beq_self_eq_true, Bool.cond_true] at h2
          rw [heS_inr, Equiv.apply_symm_apply]
          exact h2.symm
        have hqi : q i = .inl si := (eS i).injective (Fin.ext hqi_val)
        have hqi' : q' i = .inr (si, X) := (eS i).injective (Fin.ext hqi'_val)
        have hadm : AdmissibleChoice AG i si X := by
          rw [admissibleChoice_iff]
          unfold isAdmissibleBool at hadm_b
          rw [List.all_eq_true] at hadm_b
          constructor
          · intro a haX
            have h1 := hadm_b a.val (List.mem_range.2 a.isLt)
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
            have hbit : mask.testBit a.val = true :=
              (mem_setFinEquivBitmask_symm_iff G.toNumActs ⟨mask, hmask_lt'⟩ a).1 haX
            rcases h1.1 with hf | hloc_a
            · exact absurd hbit (by rw [hf]; decide)
            · exact (FinAsynSafetyGame.mem_toAlpha_loc_iff G a i).2 hloc_a
          · intro a henv hle
            have h1 := hadm_b a.val (List.mem_range.2 a.isLt)
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
            have hle_b : isLocallyEnabledBool k G i.val si.val a.val = true := by
              unfold isLocallyEnabledBool
              exact Bool.and_eq_true_iff.2 ((G.toDAA_locallyEnabled_iff i si a).1 hle)
            have henv_b : G.isEnv.getD a.val false = true :=
              (FinAsynSafetyGame.toIsEnv_iff G a).1 henv
            rcases h1.2 with hf | hbit
            · change isLocallyEnabledBool k G i.val si0 a.val = true at hle_b
              rw [henv_b, hle_b] at hf; cases hf
            · exact (mem_setFinEquivBitmask_symm_iff G.toNumActs ⟨mask, hmask_lt'⟩ a).2 hbit
        exact ⟨si, X, hqi, hqi', hadm, hother_iff.2 hother⟩
    | inl a =>
      rw [asynToATS_globalDelta_reg_iff]
      have hloc_a : ∀ p : Fin k,
          maskInLoc k H.locMask (eAct (.inl a)).val p.val = maskInLoc k G.locMask a.val p.val :=
        fun p => congrFun (hlocMask_inl a) p
      have hother_iff : (∀ p : Fin k, p ∉ G.toAlpha.loc a → q p = q' p) ↔
          (∀ p : Fin k, maskInLoc k H.locMask (eAct (.inl a)).val p.val ≠ true →
            eG q p = eG q' p) := by
        constructor
        · intro h p hp
          rw [hloc_a, ne_eq, ← FinAsynSafetyGame.mem_toAlpha_loc_iff G a p] at hp
          exact congrArg (eS p) (h p hp)
        · intro h p hp
          apply (eS p).injective
          refine h p ?_
          rw [hloc_a, ne_eq, ← FinAsynSafetyGame.mem_toAlpha_loc_iff G a p]; exact hp
      constructor
      · rintro ⟨haug, s', hs', hq', hother⟩
        refine ⟨?_, hother_iff.1 hother⟩
        obtain ⟨t0, ht0_find, ht0_loc, _⟩ :=
          (G.toDAA_globalStep_eq_some_iff a (baseGlobal q) s').1 hs'
        have ht0_find' := ht0_find
        rw [FinAsynSafetyGame.stepEntry_eq] at ht0_find'
        have ht0_mem : t0 ∈ G.transitions := List.mem_of_find?_eq_some ht0_find'
        have ht0_pred := List.find?_some ht0_find'
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq] at ht0_pred
        have ht0_valid : t0 ∈ G.transitions.filter fun t =>
            t.1 == a.val &&
            (List.range k).all fun p =>
              !(maskInLoc k G.locMask a.val p) ||
              (decide (t.2.1.getD p 0 < localSizeAt G.numStates p) &&
               decide (t.2.2.getD p 0 < localSizeAt G.numStates p)) := by
          refine List.mem_filter.2 ⟨ht0_mem, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
            Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          refine ⟨ht0_pred.1, fun p hp => ?_⟩
          rcases ht0_pred.2 p hp with hf | ⟨heq, hlt⟩
          · exact Or.inl hf
          · rw [stateVec_getD (baseGlobal q) ⟨p, hp⟩] at heq
            exact Or.inr ⟨heq ▸ (baseGlobal q ⟨p, hp⟩).isLt, hlt⟩
        have hstep_t0 : G.stepEntry a.val t0.2.1 = some t0 := by
          rw [← ht0_find]
          refine stepEntry_congr_loc G a.val fun p hp hm => ?_
          rcases ht0_pred.2 p hp with hf | ⟨heq, _⟩
          · exact absurd hm (by rw [hf]; decide)
          · exact heq
        let srcLists := (List.range k).map fun p =>
          bif maskInLoc k G.locMask a.val p then
            ((List.range (2 ^ G.toNumActs)).filter (fun mask => mask.testBit a.val)).map fun mask =>
              localSizeAt G.numStates p + t0.2.1.getD p 0 * 2 ^ G.toNumActs + mask
          else [0]
        let srcVec := (List.finRange k).map fun p : Fin k =>
          if maskInLoc k G.locMask a.val p.val then (eG q p).val else 0
        let dstVec := (List.range k).map fun p =>
          bif maskInLoc k G.locMask a.val p then
            ((G.stepEntry a.val t0.2.1).getD t0).2.2.getD p 0
          else 0
        have hsrc_mem : srcVec ∈ listProd srcLists := by
          rw [mem_listProd_iff]
          refine ⟨by simp [srcVec, srcLists], fun p hp => ?_⟩
          have hp_lt : p < k := by simpa [srcLists] using hp
          have hget : srcVec.getD p 0 =
              if maskInLoc k G.locMask a.val p then (eG q ⟨p, hp_lt⟩).val else 0 := by
            have hlt : p < srcVec.length := by simp [srcVec, hp_lt]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            simp only [srcVec, List.getElem_map]
            have hfr : (List.finRange k)[p]'(by simp [hp_lt]) = ⟨p, hp_lt⟩ :=
              List.getElem_finRange _
            rw [hfr]
          rw [hget]
          simp only [srcLists, List.getElem_map, List.getElem_range]
          by_cases hm : maskInLoc k G.locMask a.val p = true
          · simp only [hm, ↓reduceIte, Bool.cond_true, List.mem_map, List.mem_filter,
              List.mem_range]
            obtain ⟨si, Xi, hqp, haXi⟩ := haug ⟨p, hp_lt⟩
              ((FinAsynSafetyGame.mem_toAlpha_loc_iff G a ⟨p, hp_lt⟩).2 hm)
            have hsi_eq : t0.2.1.getD p 0 = si.val := by
              rcases ht0_pred.2 p hp_lt with hf | ⟨heq, _⟩
              · exact absurd hm (by rw [hf]; decide)
              · rw [stateVec_getD (baseGlobal q) ⟨p, hp_lt⟩, baseGlobal_apply, hqp,
                  baseState_inr] at heq
                exact heq
            refine ⟨(setFinEquivBitmask G.toNumActs Xi).val,
              ⟨(setFinEquivBitmask G.toNumActs Xi).isLt,
                (testBit_setFinEquivBitmask G.toNumActs Xi a).2 haXi⟩, ?_⟩
            rw [hsi_eq]
            simp only [eG, hqp, heS_inr]
          · simp only [Bool.eq_false_iff.2 hm, Bool.false_eq_true, ↓reduceIte, Bool.cond_false,
              List.mem_singleton]
        have ht_mem : (a.val, srcVec, dstVec) ∈ H.transitions := by
          refine List.mem_append_left _ ?_
          unfold regTrans
          rw [List.mem_flatMap]
          exact ⟨a.val, List.mem_range.2 a.isLt, List.mem_flatMap.2 ⟨t0, ht0_valid,
            List.mem_map.2 ⟨srcVec, hsrc_mem, rfl⟩⟩⟩
        refine ⟨(a.val, srcVec, dstVec), ht_mem, rfl, fun p hp => ?_⟩
        rw [hloc_a] at hp
        have hlt_s : p.val < srcVec.length := by simp [srcVec, p.isLt]
        have hlt_d : p.val < dstVec.length := by simp [dstVec, p.isLt]
        constructor
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_s, Option.getD_some]
          simp only [srcVec, List.getElem_map]
          have hfr : (List.finRange k)[p.val]'(by simp [p.isLt]) = p := by
            apply Fin.ext; simp [List.getElem_finRange]
          rw [hfr, ite_eq_left_iff.2 (fun hn => absurd hp hn)]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_d, Option.getD_some]
          simp only [dstVec, List.getElem_map, List.getElem_range, hp, Bool.cond_true, hstep_t0,
            Option.getD_some]
          rw [← ht0_loc p hp]
          simp only [eG, hq' p ((FinAsynSafetyGame.mem_toAlpha_loc_iff G a p).2 hp), heS_inl]
      · rintro ⟨⟨t, ht_mem, ht1, htloc⟩, hother⟩
        have ht_reg : t ∈ regTrans k G := by
          rcases List.mem_append.1 ht_mem with hreg | hch
          · exact hreg
          · unfold choiceTrans at hch
            obtain ⟨p0, _, h1⟩ := List.mem_flatMap.1 hch
            obtain ⟨_, _, h2⟩ := List.mem_flatMap.1 h1
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2
            change G.toNumActs + p0 = a.val at ht1
            have := a.isLt
            omega
        unfold regTrans at ht_reg
        obtain ⟨a0, ha0, h1⟩ := List.mem_flatMap.1 ht_reg
        obtain ⟨t0, ht0_valid, h2⟩ := List.mem_flatMap.1 h1
        obtain ⟨srcVec, hsrc_mem, rfl⟩ := List.mem_map.1 h2
        have ha0_eq : a0 = a.val := ht1
        subst ha0_eq
        obtain ⟨ht0_mem, ht0_pred⟩ := List.mem_filter.1 ht0_valid
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq] at ht0_pred
        have hsrc_prod := mem_listProd_iff.1 hsrc_mem
        have haug : ∀ p : Fin k, p ∈ G.toAlpha.loc a →
            ∃ (si : AG.daa.LocalState p) (Xi : Set (Fin G.toNumActs)),
              q p = .inr (si, Xi) ∧ a ∈ Xi ∧ si.val = t0.2.1.getD p.val 0 := by
          intro p hp
          have hp_mask : maskInLoc k G.locMask a.val p.val = true :=
            (FinAsynSafetyGame.mem_toAlpha_loc_iff G a p).1 hp
          have hlt_p : p.val < ((List.range k).map fun r =>
              bif maskInLoc k G.locMask a.val r then
                ((List.range (2 ^ G.toNumActs)).filter (fun mask => mask.testBit a.val)).map
                  fun mask =>
                    localSizeAt G.numStates r + t0.2.1.getD r 0 * 2 ^ G.toNumActs + mask
              else [0]).length := by simp [p.isLt]
          have hmem_p := hsrc_prod.2 p.val hlt_p
          simp only [List.getElem_map, List.getElem_range, hp_mask, Bool.cond_true, List.mem_map,
            List.mem_filter, List.mem_range] at hmem_p
          obtain ⟨mask, ⟨hmask_lt, hmask_bit⟩, hval_eq⟩ := hmem_p
          have hsrc_lt : t0.2.1.getD p.val 0 < localSizeAt G.numStates p.val := by
            rcases ht0_pred.2 p.val p.isLt with hf | ⟨h1, _⟩
            · exact absurd hp_mask (by rw [hf]; decide)
            · exact h1
          let si : AG.daa.LocalState p := ⟨t0.2.1.getD p.val 0, hsrc_lt⟩
          let Xi : Set (Fin G.toNumActs) :=
            (setFinEquivBitmask G.toNumActs).symm ⟨mask, hmask_lt⟩
          have hq_val : (eG q p).val = (eS p (.inr (si, Xi))).val := by
            have hti := (htloc p (by rw [hloc_a]; exact hp_mask)).1
            rw [heS_inr, Equiv.apply_symm_apply]
            exact hti.symm.trans hval_eq.symm
          have hqp : q p = .inr (si, Xi) := (eS p).injective (Fin.ext hq_val)
          exact ⟨si, Xi, hqp,
            (mem_setFinEquivBitmask_symm_iff G.toNumActs ⟨mask, hmask_lt⟩ a).2 hmask_bit, rfl⟩
        have hstep_some : (G.stepEntry a.val t0.2.1).isSome = true := by
          rw [FinAsynSafetyGame.stepEntry_eq, List.find?_isSome]
          refine ⟨t0, ht0_mem, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
            Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          refine ⟨ht0_pred.1, fun p hp => ?_⟩
          rcases ht0_pred.2 p hp with hf | ⟨_, h2⟩
          · exact Or.inl hf
          · exact Or.inr ⟨trivial, h2⟩
        cases hfind : G.stepEntry a.val t0.2.1 with
        | none => rw [hfind] at hstep_some; cases hstep_some
        | some t' =>
          have hfind' := hfind
          rw [FinAsynSafetyGame.stepEntry_eq] at hfind'
          have ht'_pred := List.find?_some hfind'
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
            Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ht'_pred
          have hfind_base : G.stepEntry a.val (stateVec (baseGlobal q)) = some t' := by
            rw [← hfind]
            refine stepEntry_congr_loc G a.val fun p hp hm => ?_
            obtain ⟨si, Xi, hqp, _, hsi_eq⟩ := haug ⟨p, hp⟩
              ((FinAsynSafetyGame.mem_toAlpha_loc_iff G a ⟨p, hp⟩).2 hm)
            rw [stateVec_getD (baseGlobal q) ⟨p, hp⟩, baseGlobal_apply, hqp, baseState_inr, hsi_eq]
          have hdst_lt : ∀ p : Fin k, maskInLoc k G.locMask a.val p.val = true →
              t'.2.2.getD p.val 0 < localSizeAt G.numStates p.val := fun p hp => by
            rcases ht'_pred.2 p.val p.isLt with hf | ⟨_, hlt⟩
            · exact absurd hp (by rw [hf]; decide)
            · exact hlt
          let s' : AG.daa.GlobalState := fun p =>
            if hp : maskInLoc k G.locMask a.val p.val = true then
              ⟨t'.2.2.getD p.val 0, hdst_lt p hp⟩
            else baseGlobal q p
          have hs'_step : G.toDAA.globalStep a (baseGlobal q) = some s' := by
            refine (G.toDAA_globalStep_eq_some_iff a (baseGlobal q) s').2
              ⟨t', hfind_base, fun p hp => ?_, fun p hp => ?_⟩
            · simp [s', hp]
            · exact dite_eq_right_iff.2 fun h => absurd h hp
          have hq'_loc : ∀ p : Fin k, p ∈ G.toAlpha.loc a → q' p = .inl (s' p) := by
            intro p hp
            have hp_mask : maskInLoc k G.locMask a.val p.val = true :=
              (FinAsynSafetyGame.mem_toAlpha_loc_iff G a p).1 hp
            have hti := (htloc p (by rw [hloc_a]; exact hp_mask)).2
            have hlt_d : p.val < ((List.range k).map fun r =>
                bif maskInLoc k G.locMask a.val r then
                  ((G.stepEntry a.val t0.2.1).getD t0).2.2.getD r 0
                else 0).length := by simp [p.isLt]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_d, Option.getD_some] at hti
            simp only [List.getElem_map, List.getElem_range, hp_mask, Bool.cond_true, hfind,
              Option.getD_some] at hti
            apply (eS p).injective
            apply Fin.ext
            rw [heS_inl]
            simp only [s', hp_mask, ↓reduceDIte]
            exact hti.symm
          exact ⟨fun p hp => let ⟨si, Xi, h1, h2, _⟩ := haug p hp; ⟨si, Xi, h1, h2⟩,
            s', hs'_step, hq'_loc, hother_iff.2 hother⟩
  · funext p
    apply Fin.ext
    rw [FinATSSafetyGame.toInit_val, asynToATS_init_apply, heS_inl]
    change (finAsynToATS k G).init.getD p.val 0 % localSizeAt (finAsynToATS k G).numStates p.val =
      (G.toInit p).val
    rw [FinAsynSafetyGame.toInit_val]
    have hlt_i : p.val < H.init.length := by simp [H, finAsynToATS, p.isLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_i, Option.getD_some]
    simp only [H, finAsynToATS, List.getElem_map, List.getElem_range]
    have hmod_lt : G.init.getD p.val 0 % localSizeAt G.numStates p.val <
        localSizeAt H.numStates p.val := by
      rw [localSizeAt_finAsynToATS G p]
      have h1 := Nat.mod_lt (G.init.getD p.val 0) (localSizeAt_pos G.numStates p.val)
      omega
    exact Nat.mod_eq_of_lt hmod_lt
  · intro q
    let eG : H.toATS.GlobalState := fun p => eS p (q p)
    rw [FinATSSafetyGame.mem_toSafe_iff]
    change stateVec eG ∈ augSafeList k G ↔
      baseGlobal q ∈ G.toSafe ∧ ¬ IsDeadlockState AG q
    rw [augSafeList, List.mem_filter]
    have hprod : stateVec eG ∈ listProd ((List.range k).map fun p =>
        List.range (localSizeAt G.numStates p + localSizeAt G.numStates p * 2 ^ G.toNumActs)) := by
      rw [mem_listProd_iff]
      refine ⟨(stateVec_length eG).trans (by simp), fun p hp => ?_⟩
      have hp_lt : p < k := by simpa using hp
      simp only [List.getElem_map, List.getElem_range, List.mem_range]
      rw [stateVec_getD eG ⟨p, hp_lt⟩]
      exact lt_of_lt_of_eq (eG ⟨p, hp_lt⟩).isLt (localSizeAt_finAsynToATS G ⟨p, hp_lt⟩)
    rw [and_iff_right hprod]
    have hbaseVec : baseVecOf k G (stateVec eG) = stateVec (baseGlobal q) := by
      apply List.ext_getElem
      · exact (by simp [baseVecOf] : (baseVecOf k G (stateVec eG)).length = k).trans
          (stateVec_length (baseGlobal q)).symm
      · intro p hp1 hp2
        have hp_lt : p < k := by simpa [baseVecOf] using hp1
        have hget : (stateVec eG).getD p 0 = (eS ⟨p, hp_lt⟩ (q ⟨p, hp_lt⟩)).val :=
          stateVec_getD eG ⟨p, hp_lt⟩
        have hbase_get : (stateVec (baseGlobal q))[p] = (baseGlobal q ⟨p, hp_lt⟩).val := by
          have h1 := stateVec_getD (baseGlobal q) ⟨p, hp_lt⟩
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some] at h1
        rw [hbase_get]
        simp only [baseVecOf, List.getElem_map, List.getElem_range, hget, baseVal,
          baseGlobal_apply]
        cases hqp : q ⟨p, hp_lt⟩ with
        | inl si =>
          rw [heS_inl, ite_eq_left_iff.2 (fun h => absurd si.isLt h), baseState_inl]
        | inr pr =>
          rcases pr with ⟨si, X⟩
          rw [heS_inr, baseState_inr]
          have hpos : 0 < 2 ^ G.toNumActs := Nat.two_pow_pos _
          have hge : ¬ (localSizeAt G.numStates p + si.val * 2 ^ G.toNumActs +
              (setFinEquivBitmask G.toNumActs X).val < localSizeAt G.numStates p) := by omega
          rw [ite_eq_right_iff.2 (fun h => absurd h hge)]
          have hsub : localSizeAt G.numStates p + si.val * 2 ^ G.toNumActs +
              (setFinEquivBitmask G.toNumActs X).val - localSizeAt G.numStates p =
              (setFinEquivBitmask G.toNumActs X).val + 2 ^ G.toNumActs * si.val := by
            rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
          rw [hsub, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt (setFinEquivBitmask G.toNumActs X).isLt, Nat.zero_add]
    have hdead_iff : isDeadlockAugBool k G (stateVec eG) = true ↔
        IsDeadlockState AG q := by
      unfold isDeadlockAugBool
      rw [isDeadlockState_iff, hbaseVec]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
        decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_false,
        ← Bool.eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false']
      have hall_right : (∀ p < k, localSizeAt G.numStates p ≤ (stateVec eG).getD p 0) ↔
          ∀ p : Fin k, (q p).isRight = true := by
        constructor
        · intro h p
          have h1 := h p.val p.isLt
          rw [stateVec_getD eG p] at h1
          dsimp only [eG] at h1
          cases hqp : q p with
          | inl si =>
            rw [hqp, heS_inl] at h1
            exact absurd h1 (Nat.not_le.2 si.isLt)
          | inr _ => rfl
        · intro h p hp
          rw [stateVec_getD eG ⟨p, hp⟩]
          dsimp only [eG]
          have h1 := h ⟨p, hp⟩
          cases hqp : q ⟨p, hp⟩ with
          | inl _ => rw [hqp] at h1; cases h1
          | inr pr =>
            rcases pr with ⟨si, X⟩
            rw [heS_inr]; dsimp only; omega
      have hex_en : (∃ a < G.toNumActs, (G.stepEntry a (stateVec (baseGlobal q))).isSome = true) ↔
          ∃ a : Fin G.toNumActs, G.toDAA.enabled (baseGlobal q) a := by
        constructor
        · rintro ⟨a, ha, hsome⟩
          exact ⟨⟨a, ha⟩, (G.toDAA_enabled_iff (baseGlobal q) ⟨a, ha⟩).2 hsome⟩
        · rintro ⟨a, hen⟩
          exact ⟨a.val, a.isLt, (G.toDAA_enabled_iff (baseGlobal q) a).1 hen⟩
      have hno_reg : (∀ p : Fin k, (q p).isRight = true) →
          ((∀ a < G.toNumActs,
              (G.stepEntry a (stateVec (baseGlobal q))).isSome = false ∨
              ∃ p < k, maskInLoc k G.locMask a p = true ∧
                (((stateVec eG).getD p 0 - localSizeAt G.numStates p) %
                  2 ^ G.toNumActs).testBit a = false) ↔
            ∀ a : Fin G.toNumActs, ¬ (asynToATS_ats AG).enabled q (.inl a)) := by
        intro hright
        constructor
        · intro h a hen
          obtain ⟨hmem_all, hdaa_en⟩ := (asynToATS_enabled_reg_iff AG a q).1 hen
          rcases h a.val a.isLt with hnone | ⟨p, hp, hloc_p, hbit_f⟩
          · have hsome := (G.toDAA_enabled_iff (baseGlobal q) a).1 hdaa_en
            rw [hnone] at hsome; cases hsome
          · obtain ⟨si, Xi, hqp, haXi⟩ := hmem_all ⟨p, hp⟩
              ((FinAsynSafetyGame.mem_toAlpha_loc_iff G a ⟨p, hp⟩).2 hloc_p)
            rw [stateVec_getD eG ⟨p, hp⟩] at hbit_f
            change (((eS ⟨p, hp⟩ (q ⟨p, hp⟩)).val - localSizeAt G.numStates p) %
                2 ^ G.toNumActs).testBit a.val = false at hbit_f
            rw [hqp, heS_inr] at hbit_f
            have hsub : localSizeAt G.numStates p + si.val * 2 ^ G.toNumActs +
                (setFinEquivBitmask G.toNumActs Xi).val - localSizeAt G.numStates p =
                (setFinEquivBitmask G.toNumActs Xi).val + 2 ^ G.toNumActs * si.val := by
              rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
            rw [hsub, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (setFinEquivBitmask G.toNumActs Xi).isLt] at hbit_f
            have hbit_t := (testBit_setFinEquivBitmask G.toNumActs Xi a).2 haXi
            rw [hbit_t] at hbit_f; cases hbit_f
        · intro hno a ha
          let af : Fin G.toNumActs := ⟨a, ha⟩
          by_cases hsome : (G.stepEntry a (stateVec (baseGlobal q))).isSome = true
          · right
            have hdaa_en : G.toDAA.enabled (baseGlobal q) af :=
              (G.toDAA_enabled_iff (baseGlobal q) af).2 hsome
            have hnot_all : ¬ (∀ p : Fin k, p ∈ G.toAlpha.loc af →
                ∃ (si : AG.daa.LocalState p) (Xi : Set (Fin G.toNumActs)),
                  q p = .inr (si, Xi) ∧ af ∈ Xi) := fun hall =>
              hno af ((asynToATS_enabled_reg_iff AG af q).2 ⟨hall, hdaa_en⟩)
            push Not at hnot_all
            obtain ⟨p, hp_loc, hnot_p⟩ := hnot_all
            refine ⟨p.val, p.isLt, (FinAsynSafetyGame.mem_toAlpha_loc_iff G af p).1 hp_loc, ?_⟩
            have hrp := hright p
            cases hqp : q p with
            | inl _ => rw [hqp] at hrp; cases hrp
            | inr pr =>
              rcases pr with ⟨si, Xi⟩
              have ha_not : af ∉ Xi := fun haXi => hnot_p si Xi hqp haXi
              rw [stateVec_getD eG p]
              change (((eS p (q p)).val - localSizeAt G.numStates p.val) %
                  2 ^ G.toNumActs).testBit a = false
              rw [hqp, heS_inr]
              have hsub : localSizeAt G.numStates p.val + si.val * 2 ^ G.toNumActs +
                  (setFinEquivBitmask G.toNumActs Xi).val - localSizeAt G.numStates p.val =
                  (setFinEquivBitmask G.toNumActs Xi).val + 2 ^ G.toNumActs * si.val := by
                rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
              rw [hsub, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (setFinEquivBitmask G.toNumActs Xi).isLt]
              exact Bool.eq_false_iff.2 fun hbt =>
                ha_not ((testBit_setFinEquivBitmask G.toNumActs Xi af).1 hbt)
          · left; exact Bool.eq_false_iff.2 hsome
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hr := hall_right.1 h1
        exact ⟨hr, hex_en.1 h2, (hno_reg hr).1 h3⟩
      · rintro ⟨hr, hen, hno⟩
        exact ⟨⟨hall_right.2 hr, hex_en.2 hen⟩, (hno_reg hr).2 hno⟩
    have hsafe_iff := FinAsynSafetyGame.mem_toSafe_iff G (baseGlobal q)
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hsafe_iff.2 (hbaseVec ▸ h1), mt hdead_iff.2 h2⟩,
      fun ⟨h1, h2⟩ => ⟨hbaseVec.symm ▸ hsafe_iff.1 h1, mt hdead_iff.1 h2⟩⟩

/-! ### Many-One Reductions and Main Undecidability Theorem (`main.tex:243, 692-699, 798-799`) -/

/-- For every `k : ℕ`, winning strategy existence in finite `k`-process deadlock-free safety
asynchronous games many-one reduces to winning strategy existence in finite `k`-process
non-deterministic global safety ATS games (`main.tex:733-735, 798-799`). -/
theorem finAsynSafety_manyOneReducible_finATSSafety (k : ℕ) :
    (FinAsynSafetyGame.HasWinningStrategy (k := k)) ≤₀
      (FinATSSafetyGame.HasWinningStrategy (k := k)) :=
  ⟨finAsynToATS k, (primrec_finAsynToATS k).to_comp, finAsynToATS_hasWinningStrategy_iff⟩

/-- Seeded Wang quadrant tiling many-one reduces to winning strategy existence in finite
6-process non-deterministic global safety ATS games. -/
theorem tilesQuadrant_manyOneReducible_fin6ATSSafety :
    Cslib.WangTile.TilesQuadrant ≤₀ (FinATSSafetyGame.HasWinningStrategy (k := 6)) :=
  tilesQuadrant_manyOneReducible_fin6AsynSafety.trans
    (finAsynSafety_manyOneReducible_finATSSafety 6)

/-- **Main Undecidability Theorem (`main.tex:243, 692-699, 798-799`)**: the existence of a
winning distributed strategy for finite 6-process non-deterministic global safety ATS games is
undecidable. -/
theorem not_computablePred_fin6ATSSafetyGame :
    ¬ ComputablePred (FinATSSafetyGame.HasWinningStrategy (k := 6)) := fun h =>
  Cslib.WangTile.not_computablePred_tilesQuadrant
    (h.computable_of_manyOneReducible tilesQuadrant_manyOneReducible_fin6ATSSafety)

/-! ### Unconditional Non-Degenerate Witness on Finite Encodings -/

/-- Non-vacuity witness: both `finGridAsynGame unitSeededInstance` and its finite ATS safety
translation `finAsynToATS 6 (finGridAsynGame unitSeededInstance)` admit winning distributed
strategies. -/
theorem fin6Games_nonvacuous :
    (finGridAsynGame unitSeededInstance).HasWinningStrategy ∧
    (finAsynToATS 6 (finGridAsynGame unitSeededInstance)).HasWinningStrategy := by
  have h1 : (finGridAsynGame unitSeededInstance).HasWinningStrategy :=
    (finGridAsynGame_hasWinningStrategy_iff unitSeededInstance).2 tilesQuadrant_unitSeededInstance
  exact ⟨h1, (finAsynToATS_hasWinningStrategy_iff _).1 h1⟩

end

end Papers.arxiv_2410_04420
