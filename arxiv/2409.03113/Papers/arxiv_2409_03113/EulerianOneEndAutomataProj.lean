/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.CountingQuantifiers
public import Papers.arxiv_2409_03113.EulerianOneEndAutomataBase

import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive-Recursive Projection and Counting Table Combinators

This helper module implements primitive-recursive table-code combinators for existential,
infinity, odd-cardinality, and even-cardinality projections (`projLastTCode`, `projInfTCode`,
`projOddTCode`, `projEvenTCode`), canonical length-lexicographic domain selection
(`canonicalDomainTCode`), and last-coordinate restriction (`restrictLastTCode`), together with
exact `FinDFA.equivTableCodeOfEquiv` identities matching `PaperLib` automata combinators.

## Main declarations

* `Papers.arxiv_2409_03113.projLastTCode`, `Papers.arxiv_2409_03113.canonicalDomainTCode`,
  `Papers.arxiv_2409_03113.projInfTCode`, `Papers.arxiv_2409_03113.projOddTCode`,
  `Papers.arxiv_2409_03113.projEvenTCode`, `Papers.arxiv_2409_03113.restrictLastTCode`:
  primitive-recursive projection and restriction combinators on `TCode` and their exact
  `FinDFA.equivTableCodeOfEquiv` specifications.

## Source correspondence

* `main.tex`:
  - Section 5, Lemma 5.4 (`\label{lem:automatic}`, L2003-L2005): projection table combinators
    used by `Papers/arxiv_2409_03113/EulerianOneEndAutomata.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_03113

open Computability

section ExistentialAndCanonical

private def projSubsetMatch (k : ℕ) (c : TCode) (s x q' q : ℕ) : Bool :=
  s.testBit q && (List.range (k + 1)).any fun d ↦ decide (tcStep c q (d + (k + 1) * x) = q')

private def projSubsetStepTCode (k : ℕ) (c : TCode) (s x : ℕ) : ℕ :=
  boolListToMask ((List.range c.1).map fun q' ↦
    (List.range c.1).any fun q ↦ projSubsetMatch k c s x q' q)

private def projSubsetDFAOfPred (k n : ℕ) (c : TCode) (pred : List Bool) : TCode :=
  let N := c.1
  let powN := 2 ^ N
  let P : TCode :=
    (powN,
      (List.range powN).map fun s ↦
        (List.range ((k + 1) ^ n)).map fun x ↦ projSubsetStepTCode k c s x,
      boolListToMask ((List.range N).map fun q ↦ decide (q = tcStart c)),
      (List.range powN).map fun s ↦
        (List.range N).any fun q ↦ s.testBit q && pred.getD q false)
  prodInterTCode ((k + 1) ^ n) (convWordTCode k n) P

private theorem primrec_projSubsetMatch :
    Primrec fun y : ((ℕ × TCode) × (ℕ × ℕ × ℕ)) × ℕ ↦
      projSubsetMatch y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  let Y := ((ℕ × TCode) × (ℕ × ℕ × ℕ)) × ℕ
  have hk : Primrec fun y : Y ↦ y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec fun y : Y ↦ y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun y : Y ↦ y.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec fun y : Y ↦ y.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hq' : Primrec fun y : Y ↦ y.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hq : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hdStep : Primrec₂ fun (y : Y) (d : ℕ) ↦
      decide (tcStep y.1.1.2 y.2 (d + (y.1.1.1 + 1) * y.1.2.2.1) = y.1.2.2.2) := by
    refine Primrec₂.mk ?_
    have hidx := Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp (Primrec.succ.comp (hk.comp Primrec.fst)) (hx.comp Primrec.fst))
    exact ((Primrec.eq.comp
      (primrec_tcStep.comp (Primrec.pair (hc.comp Primrec.fst)
        (Primrec.pair (hq.comp Primrec.fst) hidx)))
      (hq'.comp Primrec.fst)).decide).of_eq fun _ ↦ rfl
  exact (Primrec.and.comp (Primrec.nat_testBit.comp hs hq)
    (primrec_list_any (Primrec.list_range.comp (Primrec.succ.comp hk)) hdStep)).of_eq fun _ ↦ rfl

private theorem primrec_projSubsetStepTCode :
    Primrec fun y : (ℕ × TCode) × ℕ × ℕ ↦ projSubsetStepTCode y.1.1 y.1.2 y.2.1 y.2.2 := by
  let Y := (ℕ × TCode) × ℕ × ℕ
  have hc : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hN : Primrec fun y : Y ↦ y.1.2.1 := primrec_tcStates.comp hc
  have hpack : Primrec fun z : (Y × ℕ) × ℕ ↦
      ((z.1.1.1, (z.1.1.2.1, z.1.1.2.2, z.1.2)), z.2) :=
    Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst))))
      Primrec.snd
  have hmatch : Primrec₂ fun (z : Y × ℕ) (q : ℕ) ↦
      projSubsetMatch z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2 q :=
    Primrec₂.mk ((primrec_projSubsetMatch.comp hpack).of_eq fun _ ↦ rfl)
  have hbit : Primrec₂ fun (y : Y) (q' : ℕ) ↦
      (List.range y.1.2.1).any fun q ↦ projSubsetMatch y.1.1 y.1.2 y.2.1 y.2.2 q' q :=
    Primrec₂.mk ((primrec_list_any (Primrec.list_range.comp (hN.comp Primrec.fst)) hmatch).of_eq
      fun _ ↦ rfl)
  exact (primrec_boolListToMask.comp (Primrec.list_map (Primrec.list_range.comp hN) hbit)).of_eq
    fun _ ↦ rfl

private theorem primrec_projSubsetDFAOfPred :
    Primrec fun y : ((ℕ × ℕ) × TCode) × List Bool ↦
      projSubsetDFAOfPred y.1.1.1 y.1.1.2 y.1.2 y.2 := by
  let Y := ((ℕ × ℕ) × TCode) × List Bool
  have hk : Primrec fun y : Y ↦ y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec fun y : Y ↦ y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hpred : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hN : Primrec fun y : Y ↦ y.1.2.1 := primrec_tcStates.comp hc
  have hpowN : Primrec fun y : Y ↦ 2 ^ y.1.2.1 := Primrec.nat_pow.comp (Primrec.const 2) hN
  have hcell : Primrec fun z : (Y × ℕ) × ℕ ↦
      projSubsetStepTCode z.1.1.1.1.1 z.1.1.1.2 z.1.2 z.2 :=
    (primrec_projSubsetStepTCode.comp
      (Primrec.pair
        (Primrec.pair (hk.comp (Primrec.fst.comp Primrec.fst))
          (hc.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq fun _ ↦ rfl
  have htbl := primrec_tableMap (cell := fun (y : Y) s x ↦ projSubsetStepTCode y.1.1.1 y.1.2 s x)
    hpowN (primrec_pow_succ hk hn) hcell
  have hstartBit : Primrec₂ fun (y : Y) (q : ℕ) ↦ decide (q = tcStart y.1.2) :=
    Primrec₂.mk (((Primrec.eq.comp Primrec.snd
      (primrec_tcStart.comp (hc.comp Primrec.fst))).decide).of_eq fun _ ↦ rfl)
  have hstart := primrec_boolListToMask.comp
    (Primrec.list_map (Primrec.list_range.comp hN) hstartBit)
  have haccItem : Primrec₂ fun (z : Y × ℕ) (q : ℕ) ↦ z.2.testBit q && z.1.2.getD q false :=
    Primrec₂.mk ((Primrec.and.comp
      (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD false).comp
        (hpred.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).of_eq fun _ ↦ rfl)
  have haccBit : Primrec₂ fun (y : Y) (s : ℕ) ↦
      (List.range y.1.2.1).any fun q ↦ s.testBit q && y.2.getD q false :=
    Primrec₂.mk ((primrec_list_any (Primrec.list_range.comp (hN.comp Primrec.fst)) haccItem).of_eq
      fun _ ↦ rfl)
  have hacc := Primrec.list_map (Primrec.list_range.comp hpowN) haccBit
  have hP := primrec_mkTCode hpowN htbl hstart hacc
  exact ((primrec_prodTCode (· && ·)).comp
    (Primrec.pair (primrec_pow_succ hk hn)
      (Primrec.pair (primrec₂_convWordTCode.comp hk hn) hP))).of_eq fun _ ↦ rfl

private theorem projSubsetDFAOfPred_eq {k n : ℕ}
    (M' : FinDFA (Fin (n + 1) → Option (Fin k)))
    (pred : List Bool) (P : Fin M'.stateCount → Bool)
    (hpred : ∀ q : Fin M'.stateCount, pred.getD q.val false = P q) :
    projSubsetDFAOfPred k n (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1
        pred =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n)
        ((convWordDFA (Fin k) n).prodInter
          (FinDFA.ofEquiv (FinDFA.boolFunEquivFin M'.stateCount)
            (projSubsetStep M') (fun q ↦ q == M'.start)
            (fun S ↦ decide (∃ q : Fin M'.stateCount, S q = true ∧ P q = true))))).1 := by
  unfold projSubsetDFAOfPred
  dsimp only
  rw [tcStates_tcode, tcStart_tcode, convWordTCode_eq k n,
    ← prodInterTCode_eq (tupleOptionFinEquiv k n)]
  congr 1
  rw [FinDFA.ofEquiv_def]
  exact eq_tcode_of_components (tupleOptionFinEquiv k n)
    ⟨2 ^ M'.stateCount,
      fun q a ↦ (FinDFA.boolFunEquivFin M'.stateCount)
        (projSubsetStep M' ((FinDFA.boolFunEquivFin M'.stateCount).symm q) a),
      FinDFA.boolFunEquivFin M'.stateCount (fun q ↦ q == M'.start),
      fun q ↦ decide (∃ r : Fin M'.stateCount,
        (FinDFA.boolFunEquivFin M'.stateCount).symm q r = true ∧ P r = true)⟩
    (projSubsetStepTCode k
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1)
    (boolListToMask ((List.range M'.stateCount).map fun q ↦ decide (q = M'.start.val)))
    (fun s ↦ (List.range M'.stateCount).any fun q ↦ s.testBit q && pred.getD q false)
    (fun s x ↦ by
      unfold projSubsetStepTCode
      rw [tcStates_tcode]
      refine boolListToMask_map_range M'.stateCount _ _ fun q' ↦ ?_
      rw [Bool.eq_iff_iff, List.any_eq_true, projSubsetStep_def, decide_eq_true_iff]
      constructor
      · rintro ⟨q, hq, hbd⟩
        rw [List.mem_range] at hq
        unfold projSubsetMatch at hbd
        rw [Bool.and_eq_true, List.any_eq_true] at hbd
        obtain ⟨hbit, d, hd, hstep⟩ := hbd
        rw [List.mem_range] at hd
        rw [decide_eq_true_iff] at hstep
        let qf : Fin M'.stateCount := ⟨q, hq⟩
        let df : Fin (k + 1) := ⟨d, hd⟩
        refine ⟨(qf, (optionFinSuccEquiv k).symm df), ?_, ?_⟩
        · rw [FinDFA.boolFunEquivFin_symm_apply]; exact hbit
        · apply Fin.ext
          have hsnoc : d + (k + 1) * x.val =
              (tupleOptionFinEquiv k (n + 1)
                (Fin.snoc ((tupleOptionFinEquiv k n).symm x)
                  ((optionFinSuccEquiv k).symm df))).val := by
            rw [tupleOptionFinEquiv_snoc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have hst := tcStep_tcode (tupleOptionFinEquiv k (n + 1)) M' qf
            (tupleOptionFinEquiv k (n + 1)
              (Fin.snoc ((tupleOptionFinEquiv k n).symm x) ((optionFinSuccEquiv k).symm df)))
          rw [Equiv.symm_apply_apply] at hst
          rw [← hst, ← hsnoc, hstep]
      · rintro ⟨⟨qf, b⟩, hbit, hstep⟩
        rw [FinDFA.boolFunEquivFin_symm_apply] at hbit
        refine ⟨qf.val, List.mem_range.mpr qf.isLt, ?_⟩
        unfold projSubsetMatch
        rw [Bool.and_eq_true, List.any_eq_true]
        refine ⟨hbit, (optionFinSuccEquiv k b).val,
          List.mem_range.mpr (optionFinSuccEquiv k b).isLt, ?_⟩
        rw [decide_eq_true_iff]
        have hsnoc : (optionFinSuccEquiv k b).val + (k + 1) * x.val =
            (tupleOptionFinEquiv k (n +
              1) (Fin.snoc ((tupleOptionFinEquiv k n).symm x) b)).val := by
          rw [tupleOptionFinEquiv_snoc, Equiv.apply_symm_apply]
        have hst := tcStep_tcode (tupleOptionFinEquiv k (n + 1)) M' qf
          (tupleOptionFinEquiv k (n + 1) (Fin.snoc ((tupleOptionFinEquiv k n).symm x) b))
        rw [Equiv.symm_apply_apply] at hst
        rw [hsnoc, hst, hstep])
    (boolListToMask_map_range M'.stateCount _ _ fun q ↦ by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff])
    (fun s ↦ by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨q, hq, hbit⟩
        rw [List.mem_range] at hq
        rw [Bool.and_eq_true] at hbit
        refine ⟨⟨q, hq⟩, ?_, hpred ⟨q, hq⟩ ▸ hbit.2⟩
        rw [FinDFA.boolFunEquivFin_symm_apply]; exact hbit.1
      · rintro ⟨q, hbit, hp⟩
        rw [FinDFA.boolFunEquivFin_symm_apply] at hbit
        refine ⟨q.val, List.mem_range.mpr q.isLt, ?_⟩
        rw [Bool.and_eq_true, hpred q]
        exact ⟨hbit, hp⟩)

private def tailPredStepBit (k : ℕ) (c : TCode) (acc : List Bool) (q : ℕ) : Bool :=
  acc.getD q false || (List.range k).any fun d ↦ acc.getD (tcStep c q (d + 1)) false

private def tailPredStepList (k : ℕ) (c : TCode) (acc : List Bool) : List Bool :=
  (List.range c.1).map (tailPredStepBit k c acc)

private def canFinishList (k : ℕ) (c : TCode) : List Bool :=
  (List.range c.1).foldl (fun acc _ ↦ tailPredStepList k c acc) c.2.2.2

/-- Table code matching `Computability.projLastDFA` on `(Fin (n + 1) → Option (Fin k))`. -/
def projLastTCode (k n : ℕ) (c : TCode) : TCode :=
  let c' := prodInterTCode ((k + 1) ^ (n + 1)) (convWordTCode k (n + 1)) c
  projSubsetDFAOfPred k n c' (canFinishList k c')

private theorem primrec_tailPredStepBit :
    Primrec fun y : ((ℕ × TCode) × List Bool) × ℕ ↦
      tailPredStepBit y.1.1.1 y.1.1.2 y.1.2 y.2 := by
  let Y := ((ℕ × TCode) × List Bool) × ℕ
  have hk : Primrec fun y : Y ↦ y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec fun y : Y ↦ y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hacc : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hq : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hdBit : Primrec₂ fun (y : Y) (d : ℕ) ↦
      y.1.2.getD (tcStep y.1.1.2 y.2 (d + 1)) false :=
    Primrec₂.mk (((Primrec.list_getD false).comp (hacc.comp Primrec.fst)
      (primrec_tcStep.comp (Primrec.pair (hc.comp Primrec.fst)
        (Primrec.pair (hq.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))).of_eq fun _ ↦ rfl)
  exact (Primrec.or.comp ((Primrec.list_getD false).comp hacc hq)
    (primrec_list_any (Primrec.list_range.comp hk) hdBit)).of_eq fun _ ↦ rfl

private theorem primrec_tailPredStepList :
    Primrec fun y : (ℕ × TCode) × List Bool ↦ tailPredStepList y.1.1 y.1.2 y.2 :=
  (Primrec.list_map
    (Primrec.list_range.comp (primrec_tcStates.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.to₂ primrec_tailPredStepBit)).of_eq fun _ ↦ rfl

private theorem primrec₂_canFinishList : Primrec₂ canFinishList :=
  Primrec₂.mk ((Primrec.list_foldl
    (Primrec.list_range.comp (primrec_tcStates.comp Primrec.snd))
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.snd)
    (Primrec.to₂ (primrec_tailPredStepList.comp
      (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))))).of_eq fun _ ↦ rfl)

private theorem primrec_convInterNext :
    Primrec fun x : (ℕ × ℕ) × TCode ↦
      prodInterTCode ((x.1.1 + 1) ^ (x.1.2 + 1)) (convWordTCode x.1.1 (x.1.2 + 1)) x.2 := by
  let X := (ℕ × ℕ) × TCode
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  exact ((primrec_prodTCode (· && ·)).comp
    (Primrec.pair (primrec_pow_succ hk (Primrec.succ.comp hn))
      (Primrec.pair (primrec₂_convWordTCode.comp hk (Primrec.succ.comp hn)) Primrec.snd))).of_eq
    fun _ ↦ rfl

/-- `projLastTCode` is primitive recursive. -/
theorem primrec_projLastTCode :
    Primrec fun x : (ℕ × ℕ) × TCode ↦ projLastTCode x.1.1 x.1.2 x.2 :=
  (primrec_projSubsetDFAOfPred.comp
    (Primrec.pair (Primrec.pair Primrec.fst primrec_convInterNext)
      (primrec₂_canFinishList.comp (Primrec.fst.comp Primrec.fst) primrec_convInterNext))).of_eq
    fun _ ↦ rfl

private theorem tailPredStepList_getD {k n : ℕ}
    (M' : FinDFA (Fin (n + 1) → Option (Fin k))) (acc : List Bool)
    (f : Fin M'.stateCount → Bool) (hf : ∀ q : Fin M'.stateCount, acc.getD q.val false = f q)
    (q : Fin M'.stateCount) :
    (tailPredStepList k (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1
        acc).getD q.val false =
      projTailPredStep M' f q := by
  unfold tailPredStepList
  rw [tcStates_tcode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range q.isLt]
  simp only [Option.map_some, Option.getD_some, tailPredStepBit, projTailPredStep_def, hf q]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨d, hd, hacc⟩
    rw [List.mem_range] at hd
    refine ⟨⟨d, hd⟩, ?_⟩
    have hidx := tupleOptionFinEquiv_snoc_none_some k n ⟨d, hd⟩
    have hst := tcStep_tcode (tupleOptionFinEquiv k (n + 1)) M' q
      (tupleOptionFinEquiv k (n + 1) (Fin.snoc (fun _ ↦ none) (some ⟨d, hd⟩)))
    rw [Equiv.symm_apply_apply] at hst
    rw [← hidx, hst, hf] at hacc
    exact hacc
  · rintro ⟨d, hd⟩
    refine ⟨d.val, List.mem_range.mpr d.isLt, ?_⟩
    have hidx := tupleOptionFinEquiv_snoc_none_some k n d
    have hst := tcStep_tcode (tupleOptionFinEquiv k (n + 1)) M' q
      (tupleOptionFinEquiv k (n + 1) (Fin.snoc (fun _ ↦ none) (some d)))
    rw [Equiv.symm_apply_apply] at hst
    rw [← hidx, hst, hf]
    exact hd

/-- `projLastTCode` matches `Computability.projLastDFA` verbatim. -/
theorem projLastTCode_eq {k n : ℕ} (M : FinDFA (Fin (n + 1) → Option (Fin k))) :
    projLastTCode k n (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) (projLastDFA M)).1 := by
  unfold projLastTCode
  dsimp only
  rw [projLastDFA_def, convWordTCode_eq k (n + 1), prodInterTCode_eq]
  let M' := (convWordDFA (Fin k) (n + 1)).prodInter M
  have hcf : ∀ (m : ℕ) (q : Fin M'.stateCount),
      ((tailPredStepList k
          (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1)^[m]
        (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1.2.2.2).getD
          q.val false =
        ((projTailPredStep M')^[m] M'.accept) q := by
    intro m
    induction m with
    | zero => intro q; exact tcAccept_tcode (tupleOptionFinEquiv k (n + 1)) M' q
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact tailPredStepList_getD M' _ _ ih q
  refine projSubsetDFAOfPred_eq M' _ (projCanFinish M') fun q ↦ ?_
  unfold canFinishList
  rw [tcStates_tcode, list_foldl_range_const, projCanFinish_def]
  exact hcf M'.stateCount q

/-- Table code matching `Computability.canonicalDomainDFA` under `Equiv.refl (Fin k)`. -/
def canonicalDomainTCode (k : ℕ) (domC eqC : TCode) : TCode :=
  let eqLlex := prodInterTCode ((k + 1) * (k + 1)) eqC (llexLtTCode k)
  let swapIdx := (List.range ((k + 1) ^ 2)).map fun x ↦
    ((x / (k + 1)) % (k + 1)) + (k + 1) * (x % (k + 1))
  let swapped := comapTCode swapIdx eqLlex
  let proj := projLastTCode k 1 swapped
  let embedIdx := (List.range k).map (· + 1)
  sdiffTCode k domC (comapTCode embedIdx proj)

/-- `canonicalDomainTCode` is primitive recursive. -/
theorem primrec_canonicalDomainTCode :
    Primrec fun x : ℕ × TCode × TCode ↦ canonicalDomainTCode x.1 x.2.1 x.2.2 := by
  let X := ℕ × TCode × TCode
  have hk : Primrec fun x : X ↦ x.1 := Primrec.fst
  have hdom : Primrec fun x : X ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have heq : Primrec fun x : X ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have heqLlex := (primrec_prodTCode (· && ·)).comp
    (Primrec.pair (Primrec.nat_mul.comp (Primrec.succ.comp hk) (Primrec.succ.comp hk))
      (Primrec.pair heq (primrec_llexLtTCode.comp hk)))
  have hswapItem : Primrec₂ fun (x : X) (y : ℕ) ↦
      ((y / (x.1 + 1)) % (x.1 + 1)) + (x.1 + 1) * (y % (x.1 + 1)) :=
    Primrec₂.mk ((Primrec.nat_add.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.snd (Primrec.succ.comp (hk.comp Primrec.fst)))
        (Primrec.succ.comp (hk.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.succ.comp (hk.comp Primrec.fst))
        (Primrec.nat_mod.comp Primrec.snd (Primrec.succ.comp (hk.comp Primrec.fst))))).of_eq
      fun _ ↦ rfl)
  have hswapIdx := Primrec.list_map
    (Primrec.list_range.comp (primrec_pow_succ hk (Primrec.const 2))) hswapItem
  have hswapped := primrec₂_comapTCode.comp hswapIdx heqLlex
  have hproj := primrec_projLastTCode.comp
    (Primrec.pair (Primrec.pair hk (Primrec.const 1)) hswapped)
  have hembed := Primrec.list_map (Primrec.list_range.comp hk)
    (Primrec.to₂ (Primrec.succ.comp Primrec.snd))
  exact ((primrec_prodTCode (fun b₁ b₂ ↦ b₁ && !b₂)).comp
    (Primrec.pair hk (Primrec.pair hdom (primrec₂_comapTCode.comp hembed hproj)))).of_eq
    fun _ ↦ rfl

/-- `canonicalDomainTCode` matches `Computability.canonicalDomainDFA` verbatim. -/
theorem canonicalDomainTCode_eq {k : ℕ} (P : AutomaticPresentationCode k) :
    canonicalDomainTCode k
        (FinDFA.equivTableCodeOfEquiv (Equiv.refl (Fin k)) P.domainDFA).1
        (FinDFA.equivTableCodeOfEquiv (pairOptionFinEquiv k) P.eqDFA).1 =
      (FinDFA.equivTableCodeOfEquiv (Equiv.refl (Fin k)) (canonicalDomainDFA P)).1 := by
  unfold canonicalDomainTCode
  dsimp only
  rw [canonicalDomainDFA_def, llexLtTCode_eq k, prodInterTCode_eq (pairOptionFinEquiv k)]
  have hswap : ((List.range ((k + 1) ^ 2)).map fun x ↦
      ((x / (k + 1)) % (k + 1)) + (k + 1) * (x % (k + 1))) =
      List.ofFn fun x : Fin ((k + 1) ^ 2) ↦
        (pairOptionFinEquiv k
          ((tupleOptionFinEquiv k 2).symm x 1, (tupleOptionFinEquiv k 2).symm x 0)).val := by
    refine list_map_range_eq_ofFn ((k + 1) ^ 2) _ _ fun x ↦ ?_
    have h0 := (tupleOptionFinEquiv_symm_digit k 2 x 0).symm
    have h1 := (tupleOptionFinEquiv_symm_digit k 2 x 1).symm
    simp only [tupleDigit_def, Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero,
      Nat.div_one] at h0 h1
    rw [pairOptionFinEquiv_def]
    change ((x.val / (k + 1)) % (k + 1)) + (k + 1) * (x.val % (k + 1)) =
      (optionFinSuccEquiv k ((tupleOptionFinEquiv k 2).symm x 0)).val +
        (k + 1) * (optionFinSuccEquiv k ((tupleOptionFinEquiv k 2).symm x 1)).val
    rw [h0, h1]
  rw [comapTCode_eq (pairOptionFinEquiv k) (tupleOptionFinEquiv k 2)
    (fun f : Fin 2 → Option (Fin k) ↦ (f 1, f 0)) _ _ hswap]
  rw [projLastTCode_eq]
  have hembed : ((List.range k).map (· + 1)) =
      List.ofFn fun c : Fin k ↦
        (tupleOptionFinEquiv k 1 (fun _ : Fin 1 ↦ some ((Equiv.refl (Fin k)).symm c))).val := by
    refine list_map_range_eq_ofFn k _ _ fun c ↦ ?_
    have hsn := tupleOptionFinEquiv_snoc_none_some k 0 c
    have hfn : (Fin.snoc (fun _ : Fin 0 ↦ (none : Option (Fin k))) (some c)) =
        fun _ : Fin 1 ↦ some c := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [hfn] at hsn
    exact hsn.symm
  rw [comapTCode_eq (tupleOptionFinEquiv k 1) (Equiv.refl (Fin k))
    (fun c : Fin k ↦ fun _ : Fin 1 ↦ some c) _ _ hembed]
  exact sdiffTCode_eq (Equiv.refl (Fin k)) P.domainDFA _

end ExistentialAndCanonical

section CountingTCode

private def tailCountInit (c : TCode) : List ℕ :=
  c.2.2.2.map fun b ↦ if b then 1 else 0

private def tailCountRow (k : ℕ) (c : TCode) (v : List ℕ) (q : ℕ) : ℕ :=
  ((List.range k).map fun d ↦ v.getD (tcStep c q (d + 1)) 0).foldl (· + ·) 0

private def tailCountStep (k : ℕ) (c : TCode) (v : List ℕ) : List ℕ :=
  (List.range c.1).map (tailCountRow k c v)

private def tailCountVec (k : ℕ) (c : TCode) (ℓ : ℕ) : List ℕ :=
  (List.range ℓ).foldl (fun v _ ↦ tailCountStep k c v) (tailCountInit c)

private def hasInfTailList (k : ℕ) (c : TCode) : List Bool :=
  (List.range c.1).map fun q ↦
    (List.range c.1).any fun d ↦ decide (0 < (tailCountVec k c (c.1 + d)).getD q 0)

private def shortTailSumVal (k : ℕ) (c : TCode) (q : ℕ) : ℕ :=
  ((List.range c.1).map fun ℓ ↦ (tailCountVec k c ℓ).getD q 0).foldl (· + ·) 0

/-- Table code matching `Computability.projInfDFA`. -/
def projInfTCode (k n : ℕ) (c : TCode) : TCode :=
  let c' := prodInterTCode ((k + 1) ^ (n + 1)) (convWordTCode k (n + 1)) c
  projSubsetDFAOfPred k n c' (hasInfTailList k c')

private def complRelTCode (k n : ℕ) (c : TCode) : TCode :=
  sdiffTCode ((k + 1) ^ n) (convWordTCode k n) c

private def interRelTCode (k n : ℕ) (c₁ c₂ : TCode) : TCode :=
  prodInterTCode ((k + 1) ^ n) (convWordTCode k n) (prodInterTCode ((k + 1) ^ n) c₁ c₂)

private def projParityRow (k : ℕ) (c : TCode) (s x q' q : ℕ) : ℕ :=
  ((List.range (k + 1)).map fun d ↦
    if s.testBit q && decide (tcStep c q (d + (k + 1) * x) = q') then 1 else 0).foldl (· + ·) 0

private def projParityBit (k : ℕ) (c : TCode) (s x q' : ℕ) : Bool :=
  decide ((((List.range c.1).map (projParityRow k c s x q')).foldl (· + ·) 0) % 2 = 1)

private def projParityStepTCode (k : ℕ) (c : TCode) (s x : ℕ) : ℕ :=
  boolListToMask ((List.range c.1).map (projParityBit k c s x))

private def projOddAcceptBit (k : ℕ) (c' : TCode) (s : ℕ) : Bool :=
  decide ((((List.range c'.1).map fun q ↦
    if s.testBit q && decide (shortTailSumVal k c' q % 2 = 1) then 1 else 0).foldl (· + ·) 0) % 2 =
    1)

private def projOddCore (k n : ℕ) (c' : TCode) : TCode :=
  let N := c'.1
  let powN := 2 ^ N
  (powN,
    (List.range powN).map fun s ↦
      (List.range ((k + 1) ^ n)).map fun x ↦ projParityStepTCode k c' s x,
    boolListToMask ((List.range N).map fun q ↦ decide (q = tcStart c')),
    (List.range powN).map (projOddAcceptBit k c'))

/-- Table code matching `Computability.projOddDFA`. -/
def projOddTCode (k n : ℕ) (c : TCode) : TCode :=
  let c' := prodInterTCode ((k + 1) ^ (n + 1)) (convWordTCode k (n + 1)) c
  interRelTCode k n (complRelTCode k n (projInfTCode k n c)) (projOddCore k n c')

/-- Table code matching `Computability.projEvenDFA`. -/
def projEvenTCode (k n : ℕ) (c : TCode) : TCode :=
  interRelTCode k n (complRelTCode k n (projInfTCode k n c))
    (complRelTCode k n (projOddTCode k n c))

private theorem primrec_tailCountRow :
    Primrec fun y : ((ℕ × TCode) × List ℕ) × ℕ ↦ tailCountRow y.1.1.1 y.1.1.2 y.1.2 y.2 := by
  let Y := ((ℕ × TCode) × List ℕ) × ℕ
  have hk : Primrec fun y : Y ↦ y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec fun y : Y ↦ y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hq : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hterm : Primrec₂ fun (y : Y) (d : ℕ) ↦ y.1.2.getD (tcStep y.1.1.2 y.2 (d + 1)) 0 :=
    Primrec₂.mk (((Primrec.list_getD 0).comp (hv.comp Primrec.fst)
      (primrec_tcStep.comp (Primrec.pair (hc.comp Primrec.fst)
        (Primrec.pair (hq.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))).of_eq fun _ ↦ rfl)
  exact (primrec_list_sum.comp (Primrec.list_map (Primrec.list_range.comp hk) hterm)).of_eq
    fun _ ↦ rfl

private theorem primrec_tailCountStep :
    Primrec fun y : (ℕ × TCode) × List ℕ ↦ tailCountStep y.1.1 y.1.2 y.2 :=
  (Primrec.list_map
    (Primrec.list_range.comp (primrec_tcStates.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.to₂ primrec_tailCountRow)).of_eq fun _ ↦ rfl

private theorem primrec_tailCountVec :
    Primrec fun y : (ℕ × TCode) × ℕ ↦ tailCountVec y.1.1 y.1.2 y.2 := by
  have hinit : Primrec fun y : (ℕ × TCode) × ℕ ↦ tailCountInit y.1.2 :=
    (Primrec.list_map
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.snd.comp Primrec.fst))
      (Primrec.to₂ ((Primrec.dom_bool fun b ↦ if b then 1 else 0).comp Primrec.snd))).of_eq
      fun _ ↦ rfl
  exact (Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) hinit
    (Primrec.to₂ (primrec_tailCountStep.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))).of_eq
    fun _ ↦ rfl

private theorem primrec₂_hasInfTailList : Primrec₂ hasInfTailList := by
  refine Primrec₂.mk ?_
  have hN : Primrec fun x : ℕ × TCode ↦ x.2.1 := primrec_tcStates.comp Primrec.snd
  have hitem : Primrec₂ fun (z : (ℕ × TCode) × ℕ) (d : ℕ) ↦
      decide (0 < (tailCountVec z.1.1 z.1.2 (z.1.2.1 + d)).getD z.2 0) :=
    Primrec₂.mk (((Primrec.nat_lt.comp (Primrec.const 0)
      ((Primrec.list_getD 0).comp
        (primrec_tailCountVec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_add.comp (hN.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
        (Primrec.snd.comp Primrec.fst))).decide).of_eq fun _ ↦ rfl)
  have hbit : Primrec₂ fun (x : ℕ × TCode) (q : ℕ) ↦
      (List.range x.2.1).any fun d ↦ decide (0 < (tailCountVec x.1 x.2 (x.2.1 + d)).getD q 0) :=
    Primrec₂.mk ((primrec_list_any (Primrec.list_range.comp (hN.comp Primrec.fst)) hitem).of_eq
      fun _ ↦ rfl)
  exact (Primrec.list_map (Primrec.list_range.comp hN) hbit).of_eq fun _ ↦ rfl

private theorem primrec_shortTailSumVal :
    Primrec fun z : (ℕ × TCode) × ℕ ↦ shortTailSumVal z.1.1 z.1.2 z.2 := by
  have hN : Primrec fun z : (ℕ × TCode) × ℕ ↦ z.1.2.1 :=
    primrec_tcStates.comp (Primrec.snd.comp Primrec.fst)
  have hterm : Primrec₂ fun (z : (ℕ × TCode) × ℕ) (ℓ : ℕ) ↦
      (tailCountVec z.1.1 z.1.2 ℓ).getD z.2 0 :=
    Primrec₂.mk (((Primrec.list_getD 0).comp
      (primrec_tailCountVec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.snd.comp Primrec.fst)).of_eq fun _ ↦ rfl)
  exact (primrec_list_sum.comp (Primrec.list_map (Primrec.list_range.comp hN) hterm)).of_eq
    fun _ ↦ rfl

/-- `projInfTCode` is primitive recursive. -/
theorem primrec_projInfTCode :
    Primrec fun x : (ℕ × ℕ) × TCode ↦ projInfTCode x.1.1 x.1.2 x.2 :=
  (primrec_projSubsetDFAOfPred.comp
    (Primrec.pair (Primrec.pair Primrec.fst primrec_convInterNext)
      (primrec₂_hasInfTailList.comp (Primrec.fst.comp Primrec.fst) primrec_convInterNext))).of_eq
    fun _ ↦ rfl

private theorem primrec_complRelTCode :
    Primrec fun x : (ℕ × ℕ) × TCode ↦ complRelTCode x.1.1 x.1.2 x.2 :=
  ((primrec_prodTCode (fun b₁ b₂ ↦ b₁ && !b₂)).comp
    (Primrec.pair (primrec_pow_succ (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (primrec₂_convWordTCode.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)) Primrec.snd))).of_eq fun _ ↦ rfl

private theorem primrec_interRelTCode :
    Primrec fun x : (ℕ × ℕ) × TCode × TCode ↦ interRelTCode x.1.1 x.1.2 x.2.1 x.2.2 := by
  let X := (ℕ × ℕ) × TCode × TCode
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hA := primrec_pow_succ hk hn
  have hinner := (primrec_prodTCode (· && ·)).comp (Primrec.pair hA Primrec.snd)
  exact ((primrec_prodTCode (· && ·)).comp
    (Primrec.pair hA (Primrec.pair (primrec₂_convWordTCode.comp hk hn) hinner))).of_eq
    fun _ ↦ rfl

private theorem primrec_projParityRow :
    Primrec fun y : ((ℕ × TCode) × (ℕ × ℕ × ℕ)) × ℕ ↦
      projParityRow y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  let Y := ((ℕ × TCode) × (ℕ × ℕ × ℕ)) × ℕ
  have hk : Primrec fun y : Y ↦ y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec fun y : Y ↦ y.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun y : Y ↦ y.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec fun y : Y ↦ y.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hq' : Primrec fun y : Y ↦ y.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hq : Primrec fun y : Y ↦ y.2 := Primrec.snd
  have hdVal : Primrec₂ fun (y : Y) (d : ℕ) ↦
      if y.1.2.1.testBit y.2 &&
          decide (tcStep y.1.1.2 y.2 (d + (y.1.1.1 + 1) * y.1.2.2.1) = y.1.2.2.2)
      then 1 else 0 := by
    refine Primrec₂.mk ?_
    have hidx := Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp (Primrec.succ.comp (hk.comp Primrec.fst)) (hx.comp Primrec.fst))
    have hflag := Primrec.and.comp
      (Primrec.nat_testBit.comp (hs.comp Primrec.fst) (hq.comp Primrec.fst))
      (Primrec.eq.comp
        (primrec_tcStep.comp (Primrec.pair (hc.comp Primrec.fst)
          (Primrec.pair (hq.comp Primrec.fst) hidx)))
        (hq'.comp Primrec.fst)).decide
    exact ((Primrec.dom_bool fun b ↦ if b then 1 else 0).comp hflag).of_eq fun _ ↦ rfl
  exact (primrec_list_sum.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hk)) hdVal)).of_eq fun _ ↦ rfl

private theorem primrec_projParityBit :
    Primrec fun y : ((ℕ × TCode) × ℕ × ℕ) × ℕ ↦
      projParityBit y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2 := by
  let Y := ((ℕ × TCode) × ℕ × ℕ) × ℕ
  have hN : Primrec fun y : Y ↦ y.1.1.2.1 :=
    primrec_tcStates.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hpack : Primrec fun z : Y × ℕ ↦ ((z.1.1.1, (z.1.1.2.1, z.1.1.2.2, z.1.2)), z.2) :=
    Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst))))
      Primrec.snd
  have hrow : Primrec₂ fun (y : Y) (q : ℕ) ↦
      projParityRow y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2 q :=
    Primrec₂.mk ((primrec_projParityRow.comp hpack).of_eq fun _ ↦ rfl)
  have hsum := primrec_list_sum.comp (Primrec.list_map (Primrec.list_range.comp hN) hrow)
  exact ((Primrec.eq.comp (Primrec.nat_mod.comp hsum (Primrec.const 2))
    (Primrec.const 1)).decide).of_eq
    fun _ ↦ rfl

private theorem primrec_projParityStepTCode :
    Primrec fun y : (ℕ × TCode) × ℕ × ℕ ↦ projParityStepTCode y.1.1 y.1.2 y.2.1 y.2.2 :=
  (primrec_boolListToMask.comp
    (Primrec.list_map
      (Primrec.list_range.comp (primrec_tcStates.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.to₂ primrec_projParityBit))).of_eq fun _ ↦ rfl

private theorem primrec_projOddAcceptBit :
    Primrec fun y : (ℕ × TCode) × ℕ ↦ projOddAcceptBit y.1.1 y.1.2 y.2 := by
  have hN : Primrec fun y : (ℕ × TCode) × ℕ ↦ y.1.2.1 :=
    primrec_tcStates.comp (Primrec.snd.comp Primrec.fst)
  have hterm : Primrec₂ fun (y : (ℕ × TCode) × ℕ) (q : ℕ) ↦
      if y.2.testBit q && decide (shortTailSumVal y.1.1 y.1.2 q % 2 = 1) then 1 else 0 := by
    refine Primrec₂.mk ?_
    have hflag := Primrec.and.comp
      (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.eq.comp
        (Primrec.nat_mod.comp
          (primrec_shortTailSumVal.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
          (Primrec.const 2))
        (Primrec.const 1)).decide
    exact ((Primrec.dom_bool fun b ↦ if b then 1 else 0).comp hflag).of_eq fun _ ↦ rfl
  have hsum := primrec_list_sum.comp (Primrec.list_map (Primrec.list_range.comp hN) hterm)
  exact ((Primrec.eq.comp (Primrec.nat_mod.comp hsum (Primrec.const 2))
    (Primrec.const 1)).decide).of_eq
    fun _ ↦ rfl

private theorem primrec_projOddCore :
    Primrec fun x : (ℕ × ℕ) × TCode ↦ projOddCore x.1.1 x.1.2 x.2 := by
  let X := (ℕ × ℕ) × TCode
  have hk : Primrec fun x : X ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : X ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hc' : Primrec fun x : X ↦ x.2 := Primrec.snd
  have hN := primrec_tcStates.comp hc'
  have hpowN := Primrec.nat_pow.comp (Primrec.const 2) hN
  have hcell : Primrec fun z : (X × ℕ) × ℕ ↦
      projParityStepTCode z.1.1.1.1 z.1.1.2 z.1.2 z.2 :=
    (primrec_projParityStepTCode.comp
      (Primrec.pair
        (Primrec.pair (hk.comp (Primrec.fst.comp Primrec.fst))
          (hc'.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq fun _ ↦ rfl
  have htbl := primrec_tableMap (cell := fun (x : X) s a ↦ projParityStepTCode x.1.1 x.2 s a)
    hpowN (primrec_pow_succ hk hn) hcell
  have hstartBit : Primrec₂ fun (x : X) (q : ℕ) ↦ decide (q = tcStart x.2) :=
    Primrec₂.mk (((Primrec.eq.comp Primrec.snd
      (primrec_tcStart.comp (hc'.comp Primrec.fst))).decide).of_eq fun _ ↦ rfl)
  have hstart := primrec_boolListToMask.comp
    (Primrec.list_map (Primrec.list_range.comp hN) hstartBit)
  have haccBit : Primrec₂ fun (x : X) (s : ℕ) ↦ projOddAcceptBit x.1.1 x.2 s :=
    Primrec₂.mk ((primrec_projOddAcceptBit.comp
      (Primrec.pair (Primrec.pair (hk.comp Primrec.fst) (hc'.comp Primrec.fst)) Primrec.snd)).of_eq
      fun _ ↦ rfl)
  have hacc := Primrec.list_map (Primrec.list_range.comp hpowN) haccBit
  exact (primrec_mkTCode hpowN htbl hstart hacc).of_eq fun _ ↦ rfl

/-- `projOddTCode` is primitive recursive. -/
theorem primrec_projOddTCode :
    Primrec fun x : (ℕ × ℕ) × TCode ↦ projOddTCode x.1.1 x.1.2 x.2 := by
  have hP := primrec_projOddCore.comp (Primrec.pair Primrec.fst primrec_convInterNext)
  have hnotInf := primrec_complRelTCode.comp (Primrec.pair Primrec.fst primrec_projInfTCode)
  exact (primrec_interRelTCode.comp (Primrec.pair Primrec.fst (Primrec.pair hnotInf hP))).of_eq
    fun _ ↦ rfl

/-- `projEvenTCode` is primitive recursive. -/
theorem primrec_projEvenTCode :
    Primrec fun x : (ℕ × ℕ) × TCode ↦ projEvenTCode x.1.1 x.1.2 x.2 :=
  (primrec_interRelTCode.comp
    (Primrec.pair Primrec.fst
      (Primrec.pair
        (primrec_complRelTCode.comp (Primrec.pair Primrec.fst primrec_projInfTCode))
        (primrec_complRelTCode.comp (Primrec.pair Primrec.fst primrec_projOddTCode))))).of_eq
    fun _ ↦ rfl

private theorem tailCountVec_getD {k n : ℕ} (M' : FinDFA (Fin (n + 1) → Option (Fin k))) :
    ∀ (ℓ : ℕ) (q : Fin M'.stateCount),
      (tailCountVec k (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1
          ℓ).getD q.val 0 =
        tailCount M' ℓ q
  | 0, q => by
    unfold tailCountVec tailCountInit
    rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
      FinDFA.equivTableCodeOfEquiv_val, List.getElem?_ofFn]
    simp [q.isLt, tailCount_zero]
  | ℓ + 1, q => by
    unfold tailCountVec
    rw [list_foldl_range_const, Function.iterate_succ_apply']
    have hprev : ((tailCountStep k
        (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1)^[ℓ]
        (tailCountInit (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1)) =
        tailCountVec k (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1 ℓ := by
      unfold tailCountVec; rw [list_foldl_range_const]
    rw [hprev]
    unfold tailCountStep
    rw [tcStates_tcode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range q.isLt]
    simp only [Option.map_some, Option.getD_some, tailCountRow, tailCount_succ]
    refine list_foldl_add_map_range k _ _ fun c ↦ ?_
    have hidx := tupleOptionFinEquiv_snoc_none_some k n c
    have hst := tcStep_tcode (tupleOptionFinEquiv k (n + 1)) M' q
      (tupleOptionFinEquiv k (n + 1) (Fin.snoc (fun _ ↦ none) (some c)))
    rw [Equiv.symm_apply_apply] at hst
    rw [← hidx, hst]
    exact tailCountVec_getD M' ℓ _

/-- `projInfTCode` matches `Computability.projInfDFA` verbatim. -/
theorem projInfTCode_eq {k n : ℕ} (M : FinDFA (Fin (n + 1) → Option (Fin k))) :
    projInfTCode k n (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) (projInfDFA M)).1 := by
  unfold projInfTCode
  dsimp only
  rw [projInfDFA_def, convWordTCode_eq k (n + 1), prodInterTCode_eq]
  let M' := (convWordDFA (Fin k) (n + 1)).prodInter M
  refine projSubsetDFAOfPred_eq M' _ (projHasInfTail M') fun q ↦ ?_
  unfold hasInfTailList
  rw [tcStates_tcode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range q.isLt]
  simp only [Option.map_some, Option.getD_some, projHasInfTail_def]
  congr 1; funext d
  rw [tailCountVec_getD M' (M'.stateCount + d) q]

private theorem complRelTCode_eq {k n : ℕ} (M : FinDFA (Fin n → Option (Fin k))) :
    complRelTCode k n (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) M).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) (complRelDFA M)).1 := by
  unfold complRelTCode
  rw [complRelDFA_def, convWordTCode_eq k n, sdiffTCode_eq]

private theorem interRelTCode_eq {k n : ℕ} (M₁ M₂ : FinDFA (Fin n → Option (Fin k))) :
    interRelTCode k n (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) M₁).1
        (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) M₂).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) (interRelDFA M₁ M₂)).1 := by
  unfold interRelTCode
  rw [interRelDFA_def, convWordTCode_eq k n, prodInterTCode_eq, prodInterTCode_eq]

/-- `projOddTCode` matches `Computability.projOddDFA` verbatim. -/
theorem projOddTCode_eq {k n : ℕ} (M : FinDFA (Fin (n + 1) → Option (Fin k))) :
    projOddTCode k n (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) (projOddDFA M)).1 := by
  unfold projOddTCode projOddCore
  dsimp only
  rw [convWordTCode_eq k (n + 1), prodInterTCode_eq, projInfTCode_eq, complRelTCode_eq]
  let M' := (convWordDFA (Fin k) (n + 1)).prodInter M
  rw [tcStates_tcode, tcStart_tcode, projOddDFA_def, ← interRelTCode_eq]
  congr 1
  rw [FinDFA.ofEquiv_def]
  exact eq_tcode_of_components (tupleOptionFinEquiv k n)
    ⟨2 ^ M'.stateCount,
      fun q a ↦ (FinDFA.boolFunEquivFin M'.stateCount)
        (projParityStep M' ((FinDFA.boolFunEquivFin M'.stateCount).symm q) a),
      FinDFA.boolFunEquivFin M'.stateCount (fun q ↦ q == M'.start),
      fun q ↦ decide (Odd (Finset.univ.filter fun r : Fin M'.stateCount ↦
        (FinDFA.boolFunEquivFin M'.stateCount).symm q r = true ∧
          Odd (projShortTailSum M' r)).card)⟩
    (projParityStepTCode k (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1)
    (boolListToMask ((List.range M'.stateCount).map fun q ↦ decide (q = M'.start.val)))
    (projOddAcceptBit k (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1)
    (fun s x ↦ by
      unfold projParityStepTCode
      rw [tcStates_tcode]
      refine boolListToMask_map_range M'.stateCount _ _ fun q' ↦ ?_
      unfold projParityBit
      rw [tcStates_tcode, projParityStep_def, decide_eq_decide, ← Nat.odd_iff]
      apply iff_of_eq
      congr 1
      have hcard : (Finset.univ.filter fun qb : Fin M'.stateCount × Option (Fin k) ↦
          (FinDFA.boolFunEquivFin M'.stateCount).symm s qb.1 = true ∧
            M'.step qb.1 (Fin.snoc ((tupleOptionFinEquiv k n).symm x) qb.2) = q').card =
          ∑ q : Fin M'.stateCount, ∑ d : Fin (k + 1),
            if s.val.testBit q.val = true ∧
                M'.step q (Fin.snoc ((tupleOptionFinEquiv k n).symm x)
                  ((optionFinSuccEquiv k).symm d)) = q'
            then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [FinDFA.boolFunEquivFin_symm_apply]
        exact (Equiv.sum_comp (optionFinSuccEquiv k).symm _).symm
      rw [hcard]
      refine list_foldl_add_map_range M'.stateCount _ _ fun q ↦ ?_
      unfold projParityRow
      refine list_foldl_add_map_range (k + 1) _ _ fun d ↦ ?_
      have hsnoc : d.val + (k + 1) * x.val =
          (tupleOptionFinEquiv k (n + 1)
            (Fin.snoc ((tupleOptionFinEquiv k n).symm x) ((optionFinSuccEquiv k).symm d))).val := by
        rw [tupleOptionFinEquiv_snoc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hst := tcStep_tcode (tupleOptionFinEquiv k (n + 1)) M' q
        (tupleOptionFinEquiv k (n + 1)
          (Fin.snoc ((tupleOptionFinEquiv k n).symm x) ((optionFinSuccEquiv k).symm d)))
      rw [Equiv.symm_apply_apply] at hst
      rw [hsnoc, hst]
      by_cases h1 : s.val.testBit q.val = true <;>
        by_cases h2 : M'.step q (Fin.snoc ((tupleOptionFinEquiv k n).symm x)
          ((optionFinSuccEquiv k).symm d)) = q' <;>
        simp [h1, h2, Fin.val_inj])
    (boolListToMask_map_range M'.stateCount _ _ fun q ↦ by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff])
    (fun s ↦ by
      unfold projOddAcceptBit
      rw [tcStates_tcode]
      simp only [FinDFA.boolFunEquivFin_symm_apply]
      rw [decide_eq_decide, ← Nat.odd_iff]
      apply iff_of_eq
      congr 1
      rw [Finset.card_filter]
      refine list_foldl_add_map_range M'.stateCount _ _ fun q ↦ ?_
      have hsum : shortTailSumVal k
          (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M').1 q.val =
          projShortTailSum M' q := by
        unfold shortTailSumVal
        rw [tcStates_tcode, list_foldl_add_map_range_finset, projShortTailSum_def]
        exact Finset.sum_congr rfl fun ℓ _ ↦ tailCountVec_getD M' ℓ q
      rw [hsum]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ← Nat.odd_iff])

/-- `projEvenTCode` matches `Computability.projEvenDFA` verbatim. -/
theorem projEvenTCode_eq {k n : ℕ} (M : FinDFA (Fin (n + 1) → Option (Fin k))) :
    projEvenTCode k n (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k n) (projEvenDFA M)).1 := by
  unfold projEvenTCode
  rw [projEvenDFA_def, projInfTCode_eq, projOddTCode_eq, complRelTCode_eq, complRelTCode_eq,
    interRelTCode_eq]

/-- Restricts the last coordinate of an `(n + 1)`-ary table code to a lifted domain code. -/
def restrictLastTCode (k n : ℕ) (canLiftC bodyC : TCode) : TCode :=
  let lastIdx := (List.range ((k + 1) ^ (n + 1))).map fun x ↦ x % (k + 1)
  prodInterTCode ((k + 1) ^ (n + 1)) (comapTCode lastIdx canLiftC) bodyC

/-- `restrictLastTCode` is primitive recursive. -/
theorem primrec_restrictLastTCode :
    Primrec fun y : (ℕ × ℕ) × TCode × TCode ↦
      restrictLastTCode y.1.1 y.1.2 y.2.1 y.2.2 := by
  let Y := (ℕ × ℕ) × TCode × TCode
  have hk : Primrec fun y : Y ↦ y.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun y : Y ↦ y.1.2 := Primrec.snd.comp Primrec.fst
  have hcan : Primrec fun y : Y ↦ y.2.1 := Primrec.fst.comp Primrec.snd
  have hbody : Primrec fun y : Y ↦ y.2.2 := Primrec.snd.comp Primrec.snd
  have hidx := Primrec.list_map
    (Primrec.list_range.comp (primrec_pow_succ hk (Primrec.succ.comp hn)))
    (Primrec.to₂ (Primrec.nat_mod.comp Primrec.snd (Primrec.succ.comp (hk.comp Primrec.fst))))
  exact ((primrec_prodTCode (· && ·)).comp
    (Primrec.pair (primrec_pow_succ hk (Primrec.succ.comp hn))
      (Primrec.pair (primrec₂_comapTCode.comp hidx hcan) hbody))).of_eq fun _ ↦ rfl

/-- `restrictLastTCode` matches last-coordinate domain restriction verbatim. -/
theorem restrictLastTCode_eq {k n : ℕ} (P : AutomaticPresentationCode k)
    (M : FinDFA (Fin (n + 1) → Option (Fin k))) :
    restrictLastTCode k n
        (FinDFA.equivTableCodeOfEquiv (optionFinSuccEquiv k) (canonicalDomainDFA P).liftOption).1
        (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1)) M).1 =
      (FinDFA.equivTableCodeOfEquiv (tupleOptionFinEquiv k (n + 1))
        (((canonicalDomainDFA P).liftOption.comap fun a ↦ a (Fin.last n)).prodInter M)).1 := by
  unfold restrictLastTCode
  dsimp only
  have hidx : ((List.range ((k + 1) ^ (n + 1))).map fun x ↦ x % (k + 1)) =
      List.ofFn fun x : Fin ((k + 1) ^ (n + 1)) ↦
        (optionFinSuccEquiv k ((tupleOptionFinEquiv k (n + 1)).symm x (Fin.last n))).val :=
    list_map_range_eq_ofFn ((k + 1) ^ (n + 1)) _ _ fun x ↦
      (tupleOptionFinEquiv_symm_last k n x).symm
  rw [comapTCode_eq (optionFinSuccEquiv k) (tupleOptionFinEquiv k (n + 1))
    (fun a : Fin (n + 1) → Option (Fin k) ↦ a (Fin.last n)) _ _ hidx]
  exact prodInterTCode_eq (tupleOptionFinEquiv k (n + 1)) _ M

end CountingTCode

end Papers.arxiv_2409_03113
