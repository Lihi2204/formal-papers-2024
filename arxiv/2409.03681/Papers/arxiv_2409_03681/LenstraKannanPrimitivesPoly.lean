module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2409_03681.LenstraKannanScheme
public import Papers.arxiv_2409_03681.KannanHKZPoly
public import Papers.arxiv_2409_03681.SimplexRoundingPoly
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import Papers.arxiv_2409_03681.EllipsoidPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Multi-Tape Turing Machine Certificates for `lkScheme` Primitives

Defines binary/unary encodings `LKNode.enc`, `LKAcc.enc`, and `encLKVal`, and certifies
`ComputableInPolyTime` for all non-leaf primitives and components of Kannan's (1987) recursive
integer programming scheme `lkScheme` (`LenstraKannanScheme.lean`).

## Main definitions

* `Papers.arxiv_2409_03681.LKNode.enc`, `Papers.arxiv_2409_03681.LKAcc.enc`,
  `Papers.arxiv_2409_03681.encLKVal`

## Main results

* `Papers.arxiv_2409_03681.length_lkNode_enc`, `Papers.arxiv_2409_03681.length_lkAcc_enc`
* `Papers.arxiv_2409_03681.ratFloorInt_poly`, `Papers.arxiv_2409_03681.ineqInputToLP_poly`,
  `Papers.arxiv_2409_03681.boxBoundOfLP_poly`, `Papers.arxiv_2409_03681.addBoxBounds_poly`,
  `Papers.arxiv_2409_03681.addObjLowerBound_poly`, `Papers.arxiv_2409_03681.checkIntLPFeas_poly`
* `Papers.arxiv_2409_03681.lkHkzInputOf_poly`, `Papers.arxiv_2409_03681.lkFuel_poly`,
  `Papers.arxiv_2409_03681.lkRoot_poly`
* `Papers.arxiv_2409_03681.lkScheme_polyTime`
-/

public section

namespace Papers.arxiv_2409_03681

open Cslib.Algorithms.StackRecursion Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace LKNode

/-- Canonical binary/unary encoding of `LKNode`: `kind` in unary, `prog` via `IntLPIneq.enc`,
`boxBound` in binary (`encNat`), `origin` and `basis` in signed binary. -/
enc_structure enc : LKNode where
  kind : encUnary, prog : IntLPIneq.enc, boxBound : encNat,
  origin : (encList encIntBin), basis : (encList (encList encIntBin))

end LKNode

/-- Exact encoded length formula for `LKNode.enc`. -/
theorem length_lkNode_enc (x : LKNode) :
    (LKNode.enc x).length =
      2 * x.kind + 1 +
        (2 * (IntLPIneq.enc x.prog).length + 1 +
          (2 * (encNat x.boxBound).length + 1 +
            (2 * (encList encIntBin x.origin).length + 1 +
              (encList (encList encIntBin) x.basis).length))) := by
  rw [show LKNode.enc x =
      encPair encUnary
        (encPair IntLPIneq.enc
          (encPair encNat (encPair (encList encIntBin) (encList (encList encIntBin)))))
        (x.kind, x.prog, x.boxBound, x.origin, x.basis) from rfl]
  simp only [length_encPair, encUnary_apply, List.length_replicate]

namespace LKAcc

/-- Canonical binary/unary encoding of `LKAcc`: `nextIdx` in binary (`encNat`) so branch indices
up to `n ^ O(n)` occupy `O(n log n)` bits. -/
enc_structure enc : LKAcc where
  done : encBool, hasHkz : encBool, hkzBasis : (encList (encList encIntBin)),
  nextIdx : encNat, found : (encOption (encList encIntBin))

end LKAcc

/-- Exact encoded length formula for `LKAcc.enc`. -/
theorem length_lkAcc_enc (a : LKAcc) :
    (LKAcc.enc a).length =
      6 + (2 * (encList (encList encIntBin) a.hkzBasis).length + 1 +
        (2 * (encNat a.nextIdx).length + 1 + (encOption (encList encIntBin) a.found).length)) := by
  have hd : (encBool a.done).length = 1 := by cases a.done <;> rfl
  have hh : (encBool a.hasHkz).length = 1 := by cases a.hasHkz <;> rfl
  simp only [LKAcc.enc, Function.Embedding.trans_apply, length_encPair]
  change 2 * (encBool a.done).length + 1 +
      (2 * (encBool a.hasHkz).length + 1 +
        (2 * (encList (encList encIntBin) a.hkzBasis).length + 1 +
          (2 * (encNat a.nextIdx).length + 1 + (encOption (encList encIntBin) a.found).length))) = _
  rw [hd, hh]; omega

/-- Canonical tagged-sum encoding for `lkScheme` return values. -/
abbrev encLKVal : (Sum (List (List ℤ)) (Option (List ℤ))) ↪ List Bool :=
  encSum encIntMat (encOption encIntRow)

section LKPrimitivesPoly

attribute [local irreducible] encRat encIntBin encNat encUnary encBool
  IntLPIneq.enc AffineHullResult.enc SimplexRoundResult.enc
  IneqILPInput.enc Cslib.Complexity.IntegerProgram.enc
  Cslib.Complexity.IntegerProgram.encInequality
  LKNode.enc LKAcc.enc

private lemma intDotList_lk_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ intDotList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encIntRow encIntRow)) encIntBin := by
  let encP := encPair encUnary (encPair encIntRow encIntRow)
  have hm : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.1) encP encUnary := fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.1) encP encIntRow :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.2) encP encIntRow :=
    (snd _ _).comp (snd _ _)
  exact intBin_sum.comp (mapWithInput (unary_range' hm)
    (intBin_mul'
      (listGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))
      (listGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))))

/-- `ratFloorInt` is computable in polynomial time. -/
theorem ratFloorInt_poly : ComputableInPolyTime ratFloorInt encRat encIntBin :=
  intBin_ediv' rat_num (intBin_natCast.comp rat_den)

/-- `ineqInputToLP` is computable in polynomial time. -/
theorem ineqInputToLP_poly :
    ComputableInPolyTime ineqInputToLP IneqILPInput.enc IntLPIneq.enc := by
  have hprog := IneqILPInput.enc_prog_polyTime (id' (encIn := IneqILPInput.enc))
  have hcons := IntegerProgram.enc_constraints_polyTime hprog
  have hnv := IntegerProgram.enc_numVars_polyTime hprog
  have hlen : ComputableInPolyTime (fun P : IneqILPInput ↦ P.prog.constraints.length)
      IneqILPInput.enc encUnary :=
    (ComputableInPolyTime.length_list IntegerProgram.encInequality).comp hcons
  have hrows : ComputableInPolyTime
      (fun P : IneqILPInput ↦ P.prog.constraints.map (·.coeffs))
      IneqILPInput.enc encIntMat :=
    (ComputableInPolyTime.map
      (IntegerProgram.encInequality_coeffs_polyTime
        (id' (encIn := IntegerProgram.encInequality)))).comp hcons
  have hrhs : ComputableInPolyTime
      (fun P : IneqILPInput ↦ P.prog.constraints.map (·.rhs))
      IneqILPInput.enc encIntRow :=
    (ComputableInPolyTime.map
      (IntegerProgram.encInequality_rhs_polyTime
        (id' (encIn := IntegerProgram.encInequality)))).comp hcons
  exact IntLPIneq.enc_mk_polyTime hlen hnv hrows hrhs

/-- `boxBitsOfLP` is computable in polynomial time (unary output). -/
theorem boxBitsOfLP_poly : ComputableInPolyTime boxBitsOfLP IntLPIneq.enc encUnary := by
  have hm := IntLPIneq.enc_numRows_polyTime (id' (encIn := IntLPIneq.enc))
  have hn0 := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have hL := unary_add' intLPMaxBits_poly (const 2)
  have hn := unary_add' (unary_mul' (const 2) hn0) hm
  have hk := unary_add' (unary_add' (unary_mul' hn hn) (const 2))
    (unary_mul' hn (unary_add' (unary_add' hm
      (unary_mul' (const 2) (unary_add' (unary_add' hn hL) (const 1)))) (const 3)))
  exact unary_add' (unary_add' (unary_add' hk (unary_mul' hn hn)) (const 2))
    (unary_mul' hn (unary_add' (unary_add' hm
      (unary_mul' (const 2) (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hL) hn) hk)
        (const 1)))) (const 3)))

/-- `boxBoundOfLP` is computable in polynomial time (binary `ℕ` output). -/
theorem boxBoundOfLP_poly : ComputableInPolyTime boxBoundOfLP IntLPIneq.enc encNat :=
  twoPowUnary_poly.comp boxBitsOfLP_poly

/-- `addBoxBounds` is computable in polynomial time. -/
theorem addBoxBounds_poly :
    ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ addBoxBounds p.1 p.2)
      (encPair IntLPIneq.enc encNat) IntLPIneq.enc := by
  let encP := encPair IntLPIneq.enc encNat
  have hP : ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ p.1) encP IntLPIneq.enc := fst _ _
  have hB : ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ p.2) encP encNat := snd _ _
  have hm := IntLPIneq.enc_numRows_polyTime hP
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hrowsP := IntLPIneq.enc_rows_polyTime hP
  have hrhsP := IntLPIneq.enc_rhs_polyTime hP
  have hnr := unary_add' hm (unary_mul' (const 2) hn)
  have horigRows : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦ (List.range p.1.numRows).map fun i ↦
        (List.range p.1.numCols).map fun j ↦ (p.1.rows.getD i []).getD j 0)
      encP encIntMat := by
    refine mapWithInput (unary_range' hm) ?_
    refine mapWithInput (unary_range' (hn.comp (fst encP encUnary))) ?_
    have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqi := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hrow := listGetDWithInput (hrowsP.comp hqP) hqi ([] : List ℤ)
    exact listGetDWithInput hrow (snd (encPair encP encUnary) encUnary) (0 : ℤ)
  have hposRows : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦ (List.range p.1.numCols).map fun j ↦
        (List.range p.1.numCols).map fun k ↦ if decide (k = j) then (1 : ℤ) else 0)
      encP encIntMat := by
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (hn.comp (fst encP encUnary))) ?_
    have hcond := unary_beq (snd (encPair encP encUnary) encUnary)
      ((snd encP encUnary).comp (fst _ encUnary))
    exact (hcond.ite' (const (1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun q ↦ congrArg encIntBin (by
      by_cases h : q.2 = q.1.2 <;> simp [h])
  have hnegRows : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦ (List.range p.1.numCols).map fun j ↦
        (List.range p.1.numCols).map fun k ↦ if decide (k = j) then (-1 : ℤ) else 0)
      encP encIntMat := by
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (hn.comp (fst encP encUnary))) ?_
    have hcond := unary_beq (snd (encPair encP encUnary) encUnary)
      ((snd encP encUnary).comp (fst _ encUnary))
    exact (hcond.ite' (const (-1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun q ↦ congrArg encIntBin (by
      by_cases h : q.2 = q.1.2 <;> simp [h])
  have horigRhs : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦ (List.range p.1.numRows).map fun i ↦ p.1.rhs.getD i 0)
      encP encIntRow :=
    mapWithInput (unary_range' hm)
      (listGetDWithInput (hrhsP.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))
  have hrepRhs : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦ List.replicate (2 * p.1.numCols) (p.2 : ℤ))
      encP encIntRow :=
    ComputableInPolyTime.replicate (unary_mul' (const 2) hn) (intBin_natCast.comp hB)
  exact IntLPIneq.enc_mk_polyTime hnr hn
    (listAppend' (listAppend' horigRows hposRows) hnegRows)
    (listAppend' horigRhs hrepRhs)

/-- `addObjLowerBound` is computable in polynomial time. -/
theorem addObjLowerBound_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℤ × ℤ ↦ addObjLowerBound p.1 p.2.1 p.2.2)
      (encPair IntLPIneq.enc (encPair encIntRow encIntBin)) IntLPIneq.enc := by
  let encP := encPair IntLPIneq.enc (encPair encIntRow encIntBin)
  have hP : ComputableInPolyTime (fun p : IntLPIneq × List ℤ × ℤ ↦ p.1) encP IntLPIneq.enc :=
    fst _ _
  have hc : ComputableInPolyTime (fun p : IntLPIneq × List ℤ × ℤ ↦ p.2.1) encP encIntRow :=
    (fst _ _).comp (snd _ _)
  have hbnd : ComputableInPolyTime (fun p : IntLPIneq × List ℤ × ℤ ↦ p.2.2) encP encIntBin :=
    (snd _ _).comp (snd _ _)
  have hm := IntLPIneq.enc_numRows_polyTime hP
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hrowsP := IntLPIneq.enc_rows_polyTime hP
  have hrhsP := IntLPIneq.enc_rhs_polyTime hP
  have horigRows : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ × ℤ ↦ (List.range p.1.numRows).map fun i ↦
        (List.range p.1.numCols).map fun j ↦ (p.1.rows.getD i []).getD j 0)
      encP encIntMat := by
    refine mapWithInput (unary_range' hm) ?_
    refine mapWithInput (unary_range' (hn.comp (fst encP encUnary))) ?_
    have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqi := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hrow := listGetDWithInput (hrowsP.comp hqP) hqi ([] : List ℤ)
    exact listGetDWithInput hrow (snd (encPair encP encUnary) encUnary) (0 : ℤ)
  have hcutRow : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ × ℤ ↦ (List.range p.1.numCols).map fun j ↦ -(p.2.1.getD j 0))
      encP encIntRow :=
    mapWithInput (unary_range' hn)
      (intBin_neg.comp
        (listGetDWithInput (hc.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ)))
  have hcutSing : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ × ℤ ↦ [(List.range p.1.numCols).map fun j ↦ -(p.2.1.getD j 0)])
      encP encIntMat :=
    (ComputableInPolyTime.cons encIntRow).comp (hcutRow.prod (const []))
  have horigRhs : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ × ℤ ↦ (List.range p.1.numRows).map fun i ↦ p.1.rhs.getD i 0)
      encP encIntRow :=
    mapWithInput (unary_range' hm)
      (listGetDWithInput (hrhsP.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))
  have hbndSing : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ × ℤ ↦ [-p.2.2]) encP encIntRow :=
    (ComputableInPolyTime.cons encIntBin).comp ((intBin_neg.comp hbnd).prod (const []))
  exact IntLPIneq.enc_mk_polyTime (unary_add' hm (const 1)) hn
    (listAppend' horigRows hcutSing) (listAppend' horigRhs hbndSing)

/-- `checkIntLPFeas` is computable in polynomial time. -/
theorem checkIntLPFeas_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℤ ↦ checkIntLPFeas p.1 p.2)
      (encPair IntLPIneq.enc encIntRow) encBool := by
  let encP := encPair IntLPIneq.enc encIntRow
  have hP := fst IntLPIneq.enc encIntRow
  have hx := snd IntLPIneq.enc encIntRow
  have hm := IntLPIneq.enc_numRows_polyTime hP
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hrows := IntLPIneq.enc_rows_polyTime hP
  have hrhs := IntLPIneq.enc_rhs_polyTime hP
  have hbody : ComputableInPolyTime
      (fun q : (IntLPIneq × List ℤ) × ℕ ↦
        decide (intDotList q.1.1.numCols (q.1.1.rows.getD q.2 []) q.1.2 ≤ q.1.1.rhs.getD q.2 0))
      (encPair encP encUnary) encBool := by
    have hqP := fst encP encUnary
    have hqi := snd encP encUnary
    have hrow := listGetDWithInput (hrows.comp hqP) hqi ([] : List ℤ)
    have hdot := intDotList_lk_poly.comp ((hn.comp hqP).prod (hrow.prod (hx.comp hqP)))
    have hbi := listGetDWithInput (hrhs.comp hqP) hqi (0 : ℤ)
    exact intBin_le' hdot hbi
  exact allWithInput (unary_range' hm) hbody

/-- `identityIntMat` is computable in polynomial time. -/
theorem identityIntMat_poly :
    ComputableInPolyTime identityIntMat encUnary encIntMat := by
  refine mapWithInput (unary_range' (id' (encIn := encUnary))) ?_
  refine mapWithInput (unary_range' (fst encUnary encUnary)) ?_
  have hcond := unary_beq (snd (encPair encUnary encUnary) encUnary)
    ((snd encUnary encUnary).comp (fst _ encUnary))
  exact (hcond.ite' (const (1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun q ↦ congrArg encIntBin (by
    by_cases h : q.2 = q.1.2 <;> simp [h])

/-- `combineIntRows` is computable in polynomial time. -/
theorem combineIntRows_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦
      combineIntRows p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encIntMat encIntRow))) encIntRow := by
  let encP := encPair encUnary (encPair encUnary (encPair encIntMat encIntRow))
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.1) encP encUnary :=
    fst _ _
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.1)
      encP encIntMat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hy : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.2)
      encP encIntRow := (snd _ _).comp ((snd _ _).comp (snd _ _))
  refine mapWithInput (unary_range' hn) ?_
  refine intBin_sum.comp (mapWithInput (unary_range' (hd.comp (fst encP encUnary))) ?_)
  have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
  have hqk := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
  have hqs := snd (encPair encP encUnary) encUnary
  have hys := listGetDWithInput (hy.comp hqP) hqs (0 : ℤ)
  have hBsk := listGetDWithInput (listGetDWithInput (hB.comp hqP) hqs ([] : List ℤ)) hqk (0 : ℤ)
  exact intBin_mul' hys hBsk

/-- `liftSubLatticeVec` is computable in polynomial time. -/
theorem liftSubLatticeVec_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List (List ℤ) × List ℤ ↦
      liftSubLatticeVec p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encIntRow (encPair encIntMat encIntRow))) encIntRow := by
  let encP := encPair encUnary (encPair encIntRow (encPair encIntMat encIntRow))
  have hn : ComputableInPolyTime (fun p : ℕ × List ℤ × List (List ℤ) × List ℤ ↦ p.1)
      encP encUnary := fst _ _
  have hx0 : ComputableInPolyTime (fun p : ℕ × List ℤ × List (List ℤ) × List ℤ ↦ p.2.1)
      encP encIntRow := (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × List ℤ × List (List ℤ) × List ℤ ↦ p.2.2.1)
      encP encIntMat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hy : ComputableInPolyTime (fun p : ℕ × List ℤ × List (List ℤ) × List ℤ ↦ p.2.2.2)
      encP encIntRow := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hd : ComputableInPolyTime (fun p : ℕ × List ℤ × List (List ℤ) × List ℤ ↦ p.2.2.1.length)
      encP encUnary := (ComputableInPolyTime.length_list encIntRow).comp hB
  have hcomb := combineIntRows_poly.comp (hd.prod (hn.prod (hB.prod hy)))
  refine mapWithInput (unary_range' hn) ?_
  have hqP := fst encP encUnary
  have hqk := snd encP encUnary
  exact intBin_add'
    (listGetDWithInput (hx0.comp hqP) hqk (0 : ℤ))
    (listGetDWithInput (hcomb.comp hqP) hqk (0 : ℤ))

/-- `liftSubLatticeBasis` is computable in polynomial time. -/
theorem liftSubLatticeBasis_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) × ℕ × List (List ℤ) ↦
      liftSubLatticeBasis p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encIntMat (encPair encUnary encIntMat))) encIntMat := by
  let encP := encPair encUnary (encPair encIntMat (encPair encUnary encIntMat))
  have hn : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × ℕ × List (List ℤ) ↦ p.1)
      encP encUnary := fst _ _
  have hB : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × ℕ × List (List ℤ) ↦ p.2.1)
      encP encIntMat := (fst _ _).comp (snd _ _)
  have hd' : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × ℕ × List (List ℤ) ↦ p.2.2.1)
      encP encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hK : ComputableInPolyTime (fun p : ℕ × List (List ℤ) × ℕ × List (List ℤ) ↦ p.2.2.2)
      encP encIntMat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hd := (ComputableInPolyTime.length_list encIntRow).comp hB
  refine mapWithInput (unary_range' hd') ?_
  refine mapWithInput (unary_range' (hn.comp (fst encP encUnary))) ?_
  refine intBin_sum.comp
    (mapWithInput (unary_range' (hd.comp ((fst encP encUnary).comp (fst _ encUnary)))) ?_)
  have hqP :=
    ((fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)).comp (fst _ encUnary)
  have hqr :=
    ((snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)).comp (fst _ encUnary)
  have hqk := (snd (encPair encP encUnary) encUnary).comp (fst _ encUnary)
  have hqs := snd (encPair (encPair encP encUnary) encUnary) encUnary
  have hKsr := listGetDWithInput (listGetDWithInput (hK.comp hqP) hqs ([] : List ℤ)) hqr (0 : ℤ)
  have hBsk := listGetDWithInput (listGetDWithInput (hB.comp hqP) hqs ([] : List ℤ)) hqk (0 : ℤ)
  exact intBin_mul' hKsr hBsk

/-- `restrictToSubLattice` is computable in polynomial time. -/
theorem restrictToSubLattice_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℤ × List (List ℤ) ↦
      restrictToSubLattice p.1 p.2.1 p.2.2)
      (encPair IntLPIneq.enc (encPair encIntRow encIntMat)) IntLPIneq.enc := by
  let encP := encPair IntLPIneq.enc (encPair encIntRow encIntMat)
  have hP : ComputableInPolyTime (fun p : IntLPIneq × List ℤ × List (List ℤ) ↦ p.1)
      encP IntLPIneq.enc := fst _ _
  have hx0 : ComputableInPolyTime (fun p : IntLPIneq × List ℤ × List (List ℤ) ↦ p.2.1)
      encP encIntRow := (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : IntLPIneq × List ℤ × List (List ℤ) ↦ p.2.2)
      encP encIntMat := (snd _ _).comp (snd _ _)
  have hm := IntLPIneq.enc_numRows_polyTime hP
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hrowsP := IntLPIneq.enc_rows_polyTime hP
  have hrhsP := IntLPIneq.enc_rhs_polyTime hP
  have hd := (ComputableInPolyTime.length_list encIntRow).comp hB
  have hrows : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ × List (List ℤ) ↦ (List.range p.1.numRows).map fun i ↦
        (List.range p.2.2.length).map fun s ↦ intDotList p.1.numCols (p.1.rows.getD i [])
          (p.2.2.getD s []))
      encP encIntMat := by
    refine mapWithInput (unary_range' hm) ?_
    refine mapWithInput (unary_range' (hd.comp (fst encP encUnary))) ?_
    have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqi := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqs := snd (encPair encP encUnary) encUnary
    have hAi := listGetDWithInput (hrowsP.comp hqP) hqi ([] : List ℤ)
    have hBs := listGetDWithInput (hB.comp hqP) hqs ([] : List ℤ)
    exact intDotList_lk_poly.comp ((hn.comp hqP).prod (hAi.prod hBs))
  have hrhs : ComputableInPolyTime
      (fun p : IntLPIneq × List ℤ × List (List ℤ) ↦ (List.range p.1.numRows).map fun i ↦
        p.1.rhs.getD i 0 - intDotList p.1.numCols (p.1.rows.getD i []) p.2.1)
      encP encIntRow := by
    refine mapWithInput (unary_range' hm) ?_
    have hqP := fst encP encUnary
    have hqi := snd encP encUnary
    have hbi := listGetDWithInput (hrhsP.comp hqP) hqi (0 : ℤ)
    have hAi := listGetDWithInput (hrowsP.comp hqP) hqi ([] : List ℤ)
    exact intBin_sub' hbi (intDotList_lk_poly.comp ((hn.comp hqP).prod (hAi.prod (hx0.comp hqP))))
  exact IntLPIneq.enc_mk_polyTime hm hd hrows hrhs

private lemma listProdNat_lk_poly :
    ComputableInPolyTime (fun l : List ℕ ↦ l.foldl (· * ·) 1) (encList encNat) encNat :=
  (foldlWith_spec
    (encP := encBool) (encA := encNat) (encB := encNat)
    (par := fun _ : List ℕ ↦ false) (list := fun l ↦ l) (init := fun _ ↦ 1)
    (step := fun _ acc x ↦ acc * x)
    (const false) id' (const 1)
    (binary_mul' ((snd encBool encNat).comp (fst _ _)) (snd _ _))
    (fun _ consumed acc ↦ acc ≤ 2 ^ (encList encNat consumed).length)
    (fun _ ↦ by simp [encList_nil])
    (fun _ consumed acc x _ hinv ↦ by
      rw [encList_append, encList_cons, encList_nil, List.length_append, List.length_append,
        length_frame, List.length_nil]
      have hx : x ≤ 2 ^ (encNat x).length := by
        have hlt : x < 2 ^ x.size := Nat.size_le.mp le_rfl
        have hsz : (encNat x).length = x.size := by simp [encNat_apply, Nat.size_eq_bits_len]
        rw [hsz]; exact hlt.le
      have hpow : 2 ^ ((encList encNat consumed).length + (encNat x).length) ≤
          2 ^ ((encList encNat consumed).length + (2 * (encNat x).length + 1 + 0)) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      exact (Nat.mul_le_mul hinv hx).trans (by rw [← Nat.pow_add]; exact hpow))
    (size := fun l ↦ (encList encNat l).length + 1)
    (PolyBounded.self.add (.const 1))
    (fun l consumed acc hpre hinv ↦ by
      have hpre_len : (encList encNat consumed).length ≤ (encList encNat l).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp [encList_append]
      have hlt : acc < 2 ^ ((encList encNat l).length + 1) :=
        (hinv.trans (Nat.pow_le_pow_right Nat.zero_lt_two hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hsz : acc.size ≤ (encList encNat l).length + 1 := Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsz)).1

/-- `ratListDenomProd` is computable in polynomial time. -/
theorem ratListDenomProd_poly :
    ComputableInPolyTime ratListDenomProd encRatRow encNat := by
  have h1 := listProdNat_lk_poly.comp (ComputableInPolyTime.map rat_den)
  refine h1.of_enc_eq fun l ↦ congrArg encNat ?_
  suffices ∀ init : ℕ, (l.map (·.den)).foldl (· * ·) init = l.foldl (fun acc q ↦ acc * q.den) init
    from (this 1).symm
  induction l with
  | nil => intro _; rfl
  | cons hd tl ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _

/-- `matDenomProd` is computable in polynomial time. -/
theorem matDenomProd_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ matDenomProd p.1 p.2)
      (encPair encUnary encRatMat) encNat := by
  let encP := encPair encUnary encRatMat
  have hd : ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ p.1) encP encUnary := fst _ _
  have hM : ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ p.2) encP encRatMat := snd _ _
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List (List ℚ) ↦ (List.range p.1).map fun i ↦
        ratListDenomProd ((List.range p.1).map fun j ↦ (p.2.getD i []).getD j 0))
      encP (encList encNat) := by
    refine mapWithInput (unary_range' hd) ?_
    refine ratListDenomProd_poly.comp (mapWithInput (unary_range' (hd.comp (fst encP encUnary))) ?_)
    have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqi := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqj := snd (encPair encP encUnary) encUnary
    exact listGetDWithInput (listGetDWithInput (hM.comp hqP) hqi ([] : List ℚ)) hqj (0 : ℚ)
  exact listProdNat_lk_poly.comp hrows

/-- `scaledColBasis` is computable in polynomial time. -/
theorem scaledColBasis_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ scaledColBasis p.1 p.2)
      (encPair encUnary encRatMat) encIntMat := by
  let encP := encPair encUnary encRatMat
  have hd : ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ p.1) encP encUnary := fst _ _
  have hM : ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ p.2) encP encRatMat := snd _ _
  have hD := rat_natCast.comp matDenomProd_poly
  refine mapWithInput (unary_range' hd) ?_
  refine mapWithInput (unary_range' (hd.comp (fst encP encUnary))) ?_
  have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
  have hqs := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
  have hqr := snd (encPair encP encUnary) encUnary
  have hMrs := listGetDWithInput (listGetDWithInput (hM.comp hqP) hqr ([] : List ℚ)) hqs (0 : ℚ)
  exact rat_num.comp (rat_mul' (hD.comp hqP) hMrs)

/-- `recoverUnimodularRows` is computable in polynomial time. -/
theorem recoverUnimodularRows_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) ↦
        recoverUnimodularRows p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encNat (encPair encRatMat encIntMat))) encIntMat := by
  let encP := encPair encUnary (encPair encNat (encPair encRatMat encIntMat))
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) ↦ p.1)
      encP encUnary := fst _ _
  have hD : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) ↦ p.2.1)
      encP encNat := (fst _ _).comp (snd _ _)
  have hTinv : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) ↦ p.2.2.1)
      encP encRatMat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) ↦ p.2.2.2)
      encP encIntMat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  refine mapWithInput (unary_range' hd) ?_
  refine mapWithInput (unary_range' (hd.comp (fst encP encUnary))) ?_
  have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
  have hqs := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
  have hqk := snd (encPair encP encUnary) encUnary
  have hTk := listGetDWithInput (hTinv.comp hqP) hqk ([] : List ℚ)
  have hbsQ := (ComputableInPolyTime.map rat_intCast).comp
    (listGetDWithInput (hB.comp hqP) hqs ([] : List ℤ))
  have hdot := ratDotList_poly.comp ((hd.comp hqP).prod (hTk.prod hbsQ))
  exact rat_num.comp (rat_div' hdot (rat_natCast.comp (hD.comp hqP)))

/-- `centerGSCoords` is computable in polynomial time. -/
theorem centerGSCoords_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦
        centerGSCoords p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encUnary (encPair encNat (encPair encRatMat
        (encPair encRatRow (encPair encRatMat encRatRow)))))
      encRatRow := by
  let encP := encPair encUnary (encPair encNat (encPair encRatMat
    (encPair encRatRow (encPair encRatMat encRatRow))))
  have hd : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦ p.1) encP encUnary :=
    fst _ _
  have hD : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦ p.2.1) encP encNat :=
    (fst _ _).comp (snd _ _)
  have hTlin : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦ p.2.2.1)
      encP encRatMat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hc : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦ p.2.2.2.1)
      encP encRatRow := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hG : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦ p.2.2.2.2.1)
      encP encRatMat := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hlamSq : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦ p.2.2.2.2.2)
      encP encRatRow := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have htR : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List (List ℚ) × List ℚ ↦
        (List.range p.1).map fun r ↦ (p.2.1 : ℚ) * ratDotList p.1 (p.2.2.1.getD r []) p.2.2.2.1)
      encP encRatRow := by
    refine mapWithInput (unary_range' hd) ?_
    have hqP := fst encP encUnary
    have hqr := snd encP encUnary
    have hTr := listGetDWithInput (hTlin.comp hqP) hqr ([] : List ℚ)
    exact rat_mul' (rat_natCast.comp (hD.comp hqP))
      (ratDotList_poly.comp ((hd.comp hqP).prod (hTr.prod (hc.comp hqP))))
  refine mapWithInput (unary_range' hd) ?_
  have hqP := fst encP encUnary
  have hqr := snd encP encUnary
  have hlam := listGetDWithInput (hlamSq.comp hqP) hqr (0 : ℚ)
  have hGr := listGetDWithInput (hG.comp hqP) hqr ([] : List ℚ)
  have hdot := ratDotList_poly.comp ((hd.comp hqP).prod ((htR.comp hqP).prod hGr))
  exact (rat_eq' hlam (const (0 : ℚ))).ite' (const (0 : ℚ)) (rat_div' hdot hlam)

/-- `argmaxRatIdx` is computable in polynomial time (unary output `< d`). -/
theorem argmaxRatIdx_poly :
    ComputableInPolyTime (fun p : ℕ × List ℚ ↦ argmaxRatIdx p.1 p.2)
      (encPair encUnary encRatRow) encUnary := by
  let encP := encPair encUnary encRatRow
  have hd : ComputableInPolyTime (fun p : ℕ × List ℚ ↦ p.1) encP encUnary := fst _ _
  have hl : ComputableInPolyTime (fun p : ℕ × List ℚ ↦ p.2) encP encRatRow := snd _ _
  have hstep : ComputableInPolyTime
      (fun q : (List ℚ × ℕ) × ℕ ↦
        if decide (q.1.1.getD q.1.2 0 < q.1.1.getD q.2 0) then q.2 else q.1.2)
      (encPair (encPair encRatRow encUnary) encUnary) encUnary := by
    have hql := (fst encRatRow encUnary).comp (fst _ encUnary)
    have hqb := (snd encRatRow encUnary).comp (fst _ encUnary)
    have hqs := snd (encPair encRatRow encUnary) encUnary
    exact (rat_lt' (listGetDWithInput hql hqb (0 : ℚ))
      (listGetDWithInput hql hqs (0 : ℚ))).ite' hqs hqb
  exact (foldlWith_spec
    (encP := encRatRow) (encA := encUnary) (encB := encUnary)
    (par := fun p : ℕ × List ℚ ↦ p.2) (list := fun p ↦ List.range p.1) (init := fun _ ↦ 0)
    (step := fun l best s ↦ if decide (l.getD best 0 < l.getD s 0) then s else best)
    hl (unary_range' hd) (const 0) hstep
    (fun p _ best ↦ best ≤ p.1)
    (fun _ ↦ Nat.zero_le _)
    (fun p consumed best s hpre hinv ↦ by
      have hs : s ∈ List.range p.1 := hpre.subset (by simp)
      have hslt : s < p.1 := List.mem_range.mp hs
      split_ifs <;> omega)
    (size := fun p ↦ (encP p).length)
    PolyBounded.self
    (fun p _ best _ hinv ↦ by
      have hd_le : p.1 ≤ (encP p).length := by
        have := length_le_encPair_left encUnary encRatRow p
        simpa [encP, encUnary_apply] using this
      simpa [encUnary_apply] using hinv.trans hd_le)).1

/-- `lkBabaiSol` is computable in polynomial time. -/
theorem lkBabaiSol_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℤ × List (List ℤ) × List (List ℤ) × List (List ℚ) × List ℚ ↦
        lkBabaiSol p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encIntRow (encPair encIntMat
        (encPair encIntMat (encPair encRatMat encRatRow))))))
      encIntRow := by
  let enc4 := encPair encRatMat encRatRow
  let enc3 := encPair encIntMat enc4
  let enc2 := encPair encIntMat enc3
  let enc1 := encPair encIntRow enc2
  let enc0 := encPair encUnary enc1
  have hn := fst encUnary enc0
  have h0 := snd encUnary enc0
  have hd' := (fst encUnary enc1).comp h0
  have h1 := (snd encUnary enc1).comp h0
  have hx0' := (fst encIntRow enc2).comp h1
  have h2 := (snd encIntRow enc2).comp h1
  have hB' := (fst encIntMat enc3).comp h2
  have h3 := (snd encIntMat enc3).comp h2
  have hU := (fst encIntMat enc4).comp h3
  have h4 := (snd encIntMat enc4).comp h3
  have hmu := (fst encRatMat encRatRow).comp h4
  have htC := (snd encRatMat encRatRow).comp h4
  have hrad0 := ComputableInPolyTime.replicate hd' (const (encOut := encNat) (0 : ℕ))
  have hzBab := decodeMixedRadix_poly.comp
    (hd'.prod ((const (encOut := encUnary) (0 : ℕ)).prod
      (hmu.prod (htC.prod (hrad0.prod (const (encOut := encNat) (0 : ℕ)))))))
  have hwBab := combineIntRows_poly.comp (hd'.prod (hd'.prod (hU.prod hzBab)))
  exact (liftSubLatticeVec_poly.comp (hn.prod (hx0'.prod (hB'.prod hwBab)))).of_enc_eq
    fun _ ↦ congrArg encIntRow rfl

/-- `lkChildSubLattice` is computable in polynomial time. -/
theorem lkChildSubLattice_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List ℤ × List (List ℤ) × List (List ℤ)) ×
          (List (List ℚ) × List ℚ × List ℕ × ℕ) ↦
        lkChildSubLattice p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
          p.2.1.1 p.2.1.2.1 p.2.1.2.2
          p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair (encPair encUnary (encPair encNat (encPair encUnary encUnary)))
        (encPair (encPair encIntRow (encPair encIntMat encIntMat))
          (encPair encRatMat (encPair encRatRow (encPair (encList encNat) encNat)))))
      (encOption (encPair encIntRow encIntMat)) := by
  let encA := encPair encUnary (encPair encNat (encPair encUnary encUnary))
  let encB := encPair encIntRow (encPair encIntMat encIntMat)
  let encC := encPair encRatMat (encPair encRatRow (encPair (encList encNat) encNat))
  let encP := encPair encA (encPair encB encC)
  have hA := fst encA (encPair encB encC)
  have hB := (fst encB encC).comp (snd encA (encPair encB encC))
  have hC := (snd encB encC).comp (snd encA (encPair encB encC))
  have hn := (fst encUnary _).comp hA
  have hBbox := ((fst encNat _).comp (snd encUnary _)).comp hA
  have hd' := ((fst encUnary _).comp ((snd encNat _).comp (snd encUnary _))).comp hA
  have hj0 := ((snd encUnary _).comp ((snd encNat _).comp (snd encUnary _))).comp hA
  have hx0' := (fst encIntRow _).comp hB
  have hB' := ((fst encIntMat _).comp (snd encIntRow _)).comp hB
  have hU := ((snd encIntMat _).comp (snd encIntRow _)).comp hB
  have hmu := (fst encRatMat _).comp hC
  have htC := ((fst encRatRow _).comp (snd encRatMat _)).comp hC
  have hrad := ((fst (encList encNat) _).comp ((snd encRatRow _).comp (snd encRatMat _))).comp hC
  have hidx := ((snd (encList encNat) _).comp ((snd encRatRow _).comp (snd encRatMat _))).comp hC
  have hz := decodeMixedRadix_poly.comp
    (hd'.prod (hj0.prod (hmu.prod (htC.prod (hrad.prod hidx)))))
  have hwShift := combineIntRows_poly.comp (hd'.prod (hd'.prod (hU.prod hz)))
  have hx0c := liftSubLatticeVec_poly.comp (hn.prod (hx0'.prod (hB'.prod hwShift)))
  have hB'len := (ComputableInPolyTime.length_list encIntRow).comp hB'
  have hBc : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List ℤ × List (List ℤ) × List (List ℤ)) ×
          (List (List ℚ) × List ℚ × List ℕ × ℕ) ↦
        (List.range p.1.2.2.2).map fun r ↦
          combineIntRows p.2.1.2.1.length p.1.1 p.2.1.2.1 (p.2.1.2.2.getD r []))
      encP encIntMat := by
    refine mapWithInput (unary_range' hj0) ?_
    have hqP := fst encP encUnary
    have hqr := snd encP encUnary
    have hUr := listGetDWithInput (hU.comp hqP) hqr ([] : List ℤ)
    exact combineIntRows_poly.comp
      ((hB'len.comp hqP).prod ((hn.comp hqP).prod ((hB'.comp hqP).prod hUr)))
  exact (normalizeSubLattice_poly.comp (hn.prod (hBbox.prod (hx0c.prod hBc)))).of_enc_eq
    fun _ ↦ congrArg (encOption (encPair encIntRow encIntMat)) rfl

/-- `lkHkzInputOf` is computable in polynomial time. -/
theorem lkHkzInputOf_poly :
    ComputableInPolyTime lkHkzInputOf LKNode.enc encIntMat := by
  have hprog := LKNode.enc_prog_polyTime (id' (encIn := LKNode.enc))
  have horig := LKNode.enc_origin_polyTime (id' (encIn := LKNode.enc))
  have hbas := LKNode.enc_basis_polyTime (id' (encIn := LKNode.enc))
  have hPy := restrictToSubLattice_poly.comp (hprog.prod (horig.prod hbas))
  have hah := affineHullReduce_poly.comp hPy
  have hbody : ComputableInPolyTime
      (fun q : LKNode × AffineHullResult ↦
        scaledColBasis q.2.reduced.numCols (simplexRound q.2.reduced).linMap)
      (encPair LKNode.enc AffineHullResult.enc) encIntMat := by
    have hred := AffineHullResult.enc_reduced_polyTime (snd LKNode.enc AffineHullResult.enc)
    have hd' := IntLPIneq.enc_numCols_polyTime hred
    have hlin := SimplexRoundResult.enc_linMap_polyTime (simplexRound_poly.comp hred)
    exact (scaledColBasis_poly.comp (hd'.prod hlin)).of_enc_eq fun _ ↦ congrArg encIntMat rfl
  exact (optionElimWithInput hah (const ([] : List (List ℤ))) hbody).of_enc_eq
    fun _ ↦ congrArg encIntMat rfl

private lemma pow_eq_foldl_lk (b k : ℕ) :
    b ^ k = (List.range k).foldl (fun acc _ ↦ acc * b) 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, pow_succ]

/-- `lkFuel` is computable in polynomial time (unary `n` → binary `ℕ`). -/
theorem lkFuel_poly : ComputableInPolyTime lkFuel encUnary encNat := by
  have hbase : ComputableInPolyTime (fun n : ℕ ↦ 64 * (n + 1) ^ 4) encUnary encNat := by
    have hn1 := binary_add' unary_to_binary (const (1 : ℕ))
    have hn2 := binary_mul' hn1 hn1
    have hn4 := binary_mul' hn2 hn2
    exact (binary_mul' (const (64 : ℕ)) hn4).of_enc_eq fun n ↦ congrArg encNat (by ring)
  have hpow : ComputableInPolyTime
      (fun n : ℕ ↦ (List.range n).foldl (fun acc _ ↦ acc * (64 * (n + 1) ^ 4)) 1)
      encUnary encNat :=
    (foldlWith_spec
      (encP := encNat) (encA := encUnary) (encB := encNat)
      (par := fun n : ℕ ↦ 64 * (n + 1) ^ 4)
      (list := fun n : ℕ ↦ List.range n)
      (init := fun _ : ℕ ↦ 1)
      (step := fun b acc _ ↦ acc * b)
      hbase (unary_range' id') (const 1)
      (binary_mul' ((snd encNat encNat).comp (fst _ encUnary))
        ((fst encNat encNat).comp (fst _ encUnary)))
      (fun n consumed acc ↦ acc ≤ (64 * (n + 1) ^ 4) ^ consumed.length)
      (fun _ ↦ by simp)
      (fun n consumed acc _ _ hinv ↦ by
        rw [List.length_append, List.length_singleton, pow_succ]
        exact Nat.mul_le_mul_right _ hinv)
      (size := fun n ↦ n * (64 * (n + 1) ^ 4) + 1)
      (PolyBounded.of_forall_le 65 5 fun n ↦ by
        simp only [encUnary_apply, List.length_replicate]
        have h1 : n ≤ n + 1 := Nat.le_succ n
        have h2 : n * (64 * (n + 1) ^ 4) ≤ 64 * (n + 1) ^ 5 := by
          calc n * (64 * (n + 1) ^ 4) ≤ (n + 1) * (64 * (n + 1) ^ 4) :=
                Nat.mul_le_mul_right _ h1
            _ = 64 * (n + 1) ^ 5 := by ring
        have h3 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) (by omega)
        omega)
      (fun n consumed acc hpre hinv ↦ by
        have hclen : consumed.length ≤ n := by
          have := hpre.length_le; simpa using this
        have hpow_le : (64 * (n + 1) ^ 4) ^ consumed.length ≤ (64 * (n + 1) ^ 4) ^ n :=
          Nat.pow_le_pow_right (by positivity) hclen
        have hbase_le : 64 * (n + 1) ^ 4 ≤ 2 ^ (64 * (n + 1) ^ 4) := le_of_lt Nat.lt_two_pow_self
        have hlt : acc < 2 ^ (n * (64 * (n + 1) ^ 4) + 1) := by
          calc acc ≤ (64 * (n + 1) ^ 4) ^ n := hinv.trans hpow_le
            _ ≤ (2 ^ (64 * (n + 1) ^ 4)) ^ n := Nat.pow_le_pow_left hbase_le n
            _ = 2 ^ (n * (64 * (n + 1) ^ 4)) := by rw [← pow_mul, mul_comm]
            _ < 2 ^ (n * (64 * (n + 1) ^ 4) + 1) :=
                Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
        have hsz : acc.size ≤ n * (64 * (n + 1) ^ 4) + 1 := Nat.size_le.mpr hlt
        simpa only [encNat_apply, Nat.size_eq_bits_len] using hsz)).1
  exact (binary_add' (binary_mul' (const (2 : ℕ)) hpow) (const (1 : ℕ))).of_enc_eq fun n ↦
    congrArg encNat (by rw [lkFuel_eq, pow_eq_foldl_lk])

/-- `lkRoot` is computable in polynomial time. -/
theorem lkRoot_poly : ComputableInPolyTime lkRoot IntLPIneq.enc LKNode.enc := by
  have hBbox := boxBoundOfLP_poly
  have hPbox := addBoxBounds_poly.comp ((id' (encIn := IntLPIneq.enc)).prod hBbox)
  have hn := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have horig := ComputableInPolyTime.replicate hn (const (encOut := encIntBin) (0 : ℤ))
  have hbas := identityIntMat_poly.comp hn
  exact LKNode.enc_mk_polyTime (const (0 : ℕ)) hPbox hBbox horig hbas

/-- All non-leaf components of `lkScheme` (`isLeaf`, `start`, `next`, `absorb`, `finish`) are
computable in polynomial time. -/
theorem lkScheme_polyTime : lkScheme.PolyTime LKNode.enc LKAcc.enc encLKVal where
  isLeaf := by
    have hkind := LKNode.enc_kind_polyTime (id' (encIn := LKNode.enc))
    have hbas := LKNode.enc_basis_polyTime (id' (encIn := LKNode.enc))
    have hlen := (ComputableInPolyTime.length_list encIntRow).comp hbas
    have hc1 := bool_not.comp (unary_beq hkind (const (0 : ℕ)))
    have hc2 := unary_beq hlen (const (0 : ℕ))
    exact (bool_or' hc1 hc2).of_enc_eq fun x ↦ congrArg encBool (by
      rw [lkScheme_isLeaf]
      by_cases h1 : x.kind = 0 <;> by_cases h2 : x.basis.length = 0 <;> simp [h1, h2])
  start := by
    have hprog := LKNode.enc_prog_polyTime (id' (encIn := LKNode.enc))
    have horig := LKNode.enc_origin_polyTime (id' (encIn := LKNode.enc))
    have hbas := LKNode.enc_basis_polyTime (id' (encIn := LKNode.enc))
    have hPy := restrictToSubLattice_poly.comp (hprog.prod (horig.prod hbas))
    have hah := affineHullReduce_poly.comp hPy
    have hnone : ComputableInPolyTime
        (fun _ : LKNode ↦
          ({ done := true, hasHkz := true, hkzBasis := [], nextIdx := 0, found := none } : LKAcc))
        LKNode.enc LKAcc.enc :=
      LKAcc.enc_mk_polyTime (const true) (const true) (const []) (const 0) (const none)
    have hbody : ComputableInPolyTime
        (fun q : LKNode × AffineHullResult ↦
          if decide (q.2.reduced.numCols = 0) then
            let xSol := liftSubLatticeVec q.1.prog.numCols q.1.origin q.1.basis q.2.origin
            ({ done := true, hasHkz := true, hkzBasis := [], nextIdx := 0, found := some xSol } :
              LKAcc)
          else
            { done := false, hasHkz := false, hkzBasis := [], nextIdx := 0, found := none })
        (encPair LKNode.enc AffineHullResult.enc) LKAcc.enc := by
      have hqx := fst LKNode.enc AffineHullResult.enc
      have hqr := snd LKNode.enc AffineHullResult.enc
      have hred := AffineHullResult.enc_reduced_polyTime hqr
      have hd' := IntLPIneq.enc_numCols_polyTime hred
      have hcond : ComputableInPolyTime
          (fun q : LKNode × AffineHullResult ↦ decide (q.2.reduced.numCols = 0))
          (encPair LKNode.enc AffineHullResult.enc) encBool :=
        (unary_beq hd' (const (0 : ℕ))).of_enc_eq fun q ↦ congrArg encBool (by
          by_cases h : q.2.reduced.numCols = 0 <;> simp [h])
      have hxSol := liftSubLatticeVec_poly.comp
        ((IntLPIneq.enc_numCols_polyTime (LKNode.enc_prog_polyTime hqx)).prod
          ((LKNode.enc_origin_polyTime hqx).prod
            ((LKNode.enc_basis_polyTime hqx).prod (AffineHullResult.enc_origin_polyTime hqr))))
      have hA1 := LKAcc.enc_mk_polyTime (const true) (const true) (const []) (const 0)
        ((optionSome encIntRow).comp hxSol)
      have hA2 : ComputableInPolyTime
          (fun _ : LKNode × AffineHullResult ↦
            ({ done := false, hasHkz := false, hkzBasis := [], nextIdx := 0, found := none } :
              LKAcc))
          (encPair LKNode.enc AffineHullResult.enc) LKAcc.enc :=
        LKAcc.enc_mk_polyTime (const false) (const false) (const []) (const 0) (const none)
      exact hcond.ite' hA1 hA2
    exact (optionElimWithInput hah hnone hbody).of_enc_eq fun _ ↦ congrArg LKAcc.enc rfl
  next := by
    let encP := encPair LKNode.enc LKAcc.enc
    have hx := fst LKNode.enc LKAcc.enc
    have ha := snd LKNode.enc LKAcc.enc
    have hdone := LKAcc.enc_done_polyTime ha
    have hprog := LKNode.enc_prog_polyTime hx
    have horig := LKNode.enc_origin_polyTime hx
    have hbas := LKNode.enc_basis_polyTime hx
    have hPy := restrictToSubLattice_poly.comp (hprog.prod (horig.prod hbas))
    have hah := affineHullReduce_poly.comp hPy
    have hbody : ComputableInPolyTime
        (fun q : (LKNode × LKAcc) × AffineHullResult ↦
          let x := q.1.1
          let a := q.1.2
          let res := q.2
          let d' := res.reduced.numCols
          let resSR := simplexRound res.reduced
          if !a.hasHkz then
            let L := scaledColBasis d' resSR.linMap
            some ({ kind := 1, prog := x.prog, boxBound := x.boxBound, origin := [], basis := L } :
              LKNode)
          else
            let D := matDenomProd d' resSR.linMap
            let U := recoverUnimodularRows d' D resSR.invLinMap a.hkzBasis
            let G := gsList d' d' a.hkzBasis
            let lamSq := gsNormSqList d' d' G
            let mu := gsMuList d' d' a.hkzBasis G
            let tCoord := centerGSCoords d' D resSR.linMap resSR.center G lamSq
            let j₀ := argmaxRatIdx d' lamSq
            let Rsq : ℚ := ((16 * d' ^ 5 * (D * D) : ℕ) : ℚ)
            let rad := sphereRadList d' j₀ lamSq Rsq
            let cnt := sphereBoxCount rad
            if decide (a.nextIdx < cnt) then
              let x₀' := liftSubLatticeVec x.prog.numCols x.origin x.basis res.origin
              let B' := liftSubLatticeBasis x.prog.numCols x.basis d' res.basis
              (lkChildSubLattice x.prog.numCols x.boxBound d' j₀ x₀' B' U mu tCoord rad
                  a.nextIdx).elim
                (some { kind := 2, prog := x.prog, boxBound := x.boxBound,
                        origin := [], basis := [] })
                fun p ↦
                  some { kind := 0, prog := x.prog, boxBound := x.boxBound,
                         origin := p.1, basis := p.2 }
            else none)
        (encPair encP AffineHullResult.enc) (encOption LKNode.enc) := by
      let encQ := encPair encP AffineHullResult.enc
      have hqx := hx.comp (fst encP AffineHullResult.enc)
      have hqa := ha.comp (fst encP AffineHullResult.enc)
      have hqr := snd encP AffineHullResult.enc
      have hqprog := LKNode.enc_prog_polyTime hqx
      have hqbox := LKNode.enc_boxBound_polyTime hqx
      have hqorig := LKNode.enc_origin_polyTime hqx
      have hqbas := LKNode.enc_basis_polyTime hqx
      have hqn := IntLPIneq.enc_numCols_polyTime hqprog
      have hqred := AffineHullResult.enc_reduced_polyTime hqr
      have hd' := IntLPIneq.enc_numCols_polyTime hqred
      have hSR := simplexRound_poly.comp hqred
      have hTlin := SimplexRoundResult.enc_linMap_polyTime hSR
      have hTinv := SimplexRoundResult.enc_invLinMap_polyTime hSR
      have hcen := SimplexRoundResult.enc_center_polyTime hSR
      have hhasHkz := LKAcc.enc_hasHkz_polyTime hqa
      have hBhkz := LKAcc.enc_hkzBasis_polyTime hqa
      have hnextIdx := LKAcc.enc_nextIdx_polyTime hqa
      -- Branch 1: `!a.hasHkz` -> `some (kind = 1, L)`
      have hL := scaledColBasis_poly.comp (hd'.prod hTlin)
      have hbr1 := (optionSome LKNode.enc).comp
        (LKNode.enc_mk_polyTime (const (1 : ℕ)) hqprog hqbox (const []) hL)
      -- Branch 2: `a.hasHkz` -> Kannan child
      have hD := matDenomProd_poly.comp (hd'.prod hTlin)
      have hU := recoverUnimodularRows_poly.comp (hd'.prod (hD.prod (hTinv.prod hBhkz)))
      have hG := gsList_poly.comp (hd'.prod (hd'.prod hBhkz))
      have hlamSq := gsNormSqList_poly.comp (hd'.prod (hd'.prod hG))
      have hmu := gsMuList_poly.comp (hd'.prod (hd'.prod (hBhkz.prod hG)))
      have htCoord := centerGSCoords_poly.comp
        (hd'.prod (hD.prod (hTlin.prod (hcen.prod (hG.prod hlamSq)))))
      have hj0 := argmaxRatIdx_poly.comp (hd'.prod hlamSq)
      have hd'Bin := unary_to_binary.comp hd'
      have hd'2 := binary_mul' hd'Bin hd'Bin
      have hd'4 := binary_mul' hd'2 hd'2
      have hd'5 := binary_mul' hd'4 hd'Bin
      have hRsq : ComputableInPolyTime
          (fun q : (LKNode × LKAcc) × AffineHullResult ↦
            ((16 * q.2.reduced.numCols ^ 5 *
              (matDenomProd q.2.reduced.numCols (simplexRound q.2.reduced).linMap *
                matDenomProd q.2.reduced.numCols (simplexRound q.2.reduced).linMap) : ℕ) : ℚ))
          encQ encRat :=
        (rat_natCast.comp (binary_mul' (binary_mul' (const (16 : ℕ)) hd'5)
          (binary_mul' hD hD))).of_enc_eq fun q ↦ congrArg encRat (by
            dsimp only [Function.comp_apply]; push_cast; ring)
      have hrad := sphereRadList_poly.comp (hd'.prod (hj0.prod (hlamSq.prod hRsq)))
      have hcnt := sphereBoxCount_poly.comp hrad
      have hx0' := liftSubLatticeVec_poly.comp
        (hqn.prod (hqorig.prod (hqbas.prod (AffineHullResult.enc_origin_polyTime hqr))))
      have hB' := liftSubLatticeBasis_poly.comp
        (hqn.prod (hqbas.prod (hd'.prod (AffineHullResult.enc_basis_polyTime hqr))))
      have hchildOpt := lkChildSubLattice_poly.comp
        ((hqn.prod (hqbox.prod (hd'.prod hj0))).prod
          ((hx0'.prod (hB'.prod hU)).prod (hmu.prod (htCoord.prod (hrad.prod hnextIdx)))))
      have hskip := (optionSome LKNode.enc).comp
        (LKNode.enc_mk_polyTime (const (2 : ℕ)) hqprog hqbox (const []) (const []))
      let recFn : ((LKNode × LKAcc) × AffineHullResult) → (List ℤ × List (List ℤ)) →
          Option LKNode := fun q p ↦
        some ({ kind := 0, prog := q.1.1.prog, boxBound := q.1.1.boxBound,
                origin := p.1, basis := p.2 } : LKNode)
      have hrec : ComputableInPolyTime (fun r ↦ recFn r.1 r.2)
          (encPair encQ (encPair encIntRow encIntMat)) (encOption LKNode.enc) :=
        (optionSome LKNode.enc).comp
          (LKNode.enc_mk_polyTime (const (0 : ℕ))
            (hqprog.comp (fst encQ _)) (hqbox.comp (fst encQ _))
            ((fst encIntRow encIntMat).comp (snd encQ _))
            ((snd encIntRow encIntMat).comp (snd encQ _)))
      have hchildNode := optionElimWithInput hchildOpt hskip hrec
      have hbr2 := (binary_lt' hnextIdx hcnt).ite' hchildNode (const none)
      exact ((bool_not.comp hhasHkz).ite' hbr1 hbr2).of_enc_eq fun _ ↦
        congrArg (encOption LKNode.enc) rfl
    exact (hdone.ite' (const none) (optionElimWithInput hah (const none) hbody)).of_enc_eq
      fun _ ↦ congrArg (encOption LKNode.enc) rfl
  absorb := by
    let encXA := encPair LKNode.enc LKAcc.enc
    let encP := encPair encXA encLKVal
    have hx := (fst LKNode.enc LKAcc.enc).comp (fst encXA encLKVal)
    have ha := (snd LKNode.enc LKAcc.enc).comp (fst encXA encLKVal)
    have hy := snd encXA encLKVal
    have hhasHkz := LKAcc.enc_hasHkz_polyTime ha
    -- Branch 1: `!a.hasHkz` (absorb HKZ basis `y.elim id (fun _ ↦ [])`).
    have hBhkz : ComputableInPolyTime
        (fun p : (LKNode × LKAcc) × (List (List ℤ) ⊕ Option (List ℤ)) ↦
          p.2.elim id (fun _ ↦ []))
        encP encIntMat :=
      (sumElim (id' (encIn := encIntMat)) (const ([] : List (List ℤ)))).comp hy
    have hprog := LKNode.enc_prog_polyTime hx
    have horig := LKNode.enc_origin_polyTime hx
    have hbas := LKNode.enc_basis_polyTime hx
    have hPy := restrictToSubLattice_poly.comp (hprog.prod (horig.prod hbas))
    have hah := affineHullReduce_poly.comp hPy
    have hnone1 := LKAcc.enc_mk_polyTime (const true) (const true) hBhkz (const 0) (const none)
    let body1Fn : ((LKNode × LKAcc) × (List (List ℤ) ⊕ Option (List ℤ))) → AffineHullResult →
        LKAcc := fun p res ↦
      let x := p.1.1
      let B_hkz := p.2.elim id (fun _ ↦ [])
      let d' := res.reduced.numCols
      let resSR := simplexRound res.reduced
      let D := matDenomProd d' resSR.linMap
      let G := gsList d' d' B_hkz
      let lamSq := gsNormSqList d' d' G
      if decide (ratListSum lamSq ≤ 4 * ((D * D : ℕ) : ℚ)) then
        let U := recoverUnimodularRows d' D resSR.invLinMap B_hkz
        let mu := gsMuList d' d' B_hkz G
        let tCoord := centerGSCoords d' D resSR.linMap resSR.center G lamSq
        let x₀' := liftSubLatticeVec x.prog.numCols x.origin x.basis res.origin
        let B' := liftSubLatticeBasis x.prog.numCols x.basis d' res.basis
        let xSol := lkBabaiSol x.prog.numCols d' x₀' B' U mu tCoord
        ({ done := true, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := some xSol } :
          LKAcc)
      else
        { done := false, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := none }
    have hbody1 : ComputableInPolyTime (fun q ↦ body1Fn q.1 q.2)
        (encPair encP AffineHullResult.enc) LKAcc.enc := by
      let encQ := encPair encP AffineHullResult.enc
      have hqp := fst encP AffineHullResult.enc
      have hqr := snd encP AffineHullResult.enc
      have hqx := hx.comp hqp
      have hqB := hBhkz.comp hqp
      have hqprog := LKNode.enc_prog_polyTime hqx
      have hqorig := LKNode.enc_origin_polyTime hqx
      have hqbas := LKNode.enc_basis_polyTime hqx
      have hqn := IntLPIneq.enc_numCols_polyTime hqprog
      have hqred := AffineHullResult.enc_reduced_polyTime hqr
      have hd' := IntLPIneq.enc_numCols_polyTime hqred
      have hSR := simplexRound_poly.comp hqred
      have hTlin := SimplexRoundResult.enc_linMap_polyTime hSR
      have hTinv := SimplexRoundResult.enc_invLinMap_polyTime hSR
      have hcen := SimplexRoundResult.enc_center_polyTime hSR
      have hD := matDenomProd_poly.comp (hd'.prod hTlin)
      have hG := gsList_poly.comp (hd'.prod (hd'.prod hqB))
      have hlamSq := gsNormSqList_poly.comp (hd'.prod (hd'.prod hG))
      have hflat := rat_le' (ratListSum_poly.comp hlamSq)
        (rat_mul' (const (4 : ℚ)) (rat_natCast.comp (binary_mul' hD hD)))
      have hU := recoverUnimodularRows_poly.comp (hd'.prod (hD.prod (hTinv.prod hqB)))
      have hmu := gsMuList_poly.comp (hd'.prod (hd'.prod (hqB.prod hG)))
      have htCoord := centerGSCoords_poly.comp
        (hd'.prod (hD.prod (hTlin.prod (hcen.prod (hG.prod hlamSq)))))
      have hx0' := liftSubLatticeVec_poly.comp
        (hqn.prod (hqorig.prod (hqbas.prod (AffineHullResult.enc_origin_polyTime hqr))))
      have hB' := liftSubLatticeBasis_poly.comp
        (hqn.prod (hqbas.prod (hd'.prod (AffineHullResult.enc_basis_polyTime hqr))))
      have hxSol := lkBabaiSol_poly.comp
        (hqn.prod (hd'.prod (hx0'.prod (hB'.prod (hU.prod (hmu.prod htCoord))))))
      have hhit := LKAcc.enc_mk_polyTime (const true) (const true) hqB (const 0)
        ((optionSome encIntRow).comp hxSol)
      have hmiss := LKAcc.enc_mk_polyTime (const false) (const true) hqB (const 0) (const none)
      exact (hflat.ite' hhit hmiss).of_enc_eq fun _ ↦ congrArg LKAcc.enc rfl
    have hbr1 := optionElimWithInput hah hnone1 hbody1
    -- Branch 2: `a.hasHkz` (absorb child `Option (List ℤ)`).
    have hoptSol : ComputableInPolyTime
        (fun p : (LKNode × LKAcc) × (List (List ℤ) ⊕ Option (List ℤ)) ↦
          p.2.elim (fun _ ↦ none) id)
        encP (encOption encIntRow) :=
      (sumElim (const (none : Option (List ℤ))) (id' (encIn := encOption encIntRow))).comp hy
    have hbr2_none := LKAcc.enc_mk_polyTime
      (LKAcc.enc_done_polyTime ha) (LKAcc.enc_hasHkz_polyTime ha)
      (LKAcc.enc_hkzBasis_polyTime ha) (binary_add' (LKAcc.enc_nextIdx_polyTime ha) (const 1))
      (LKAcc.enc_found_polyTime ha)
    let br2SomeFn : ((LKNode × LKAcc) × (List (List ℤ) ⊕ Option (List ℤ))) → List ℤ → LKAcc :=
      fun p sol ↦ ({ p.1.2 with done := true, found := some sol } : LKAcc)
    have hbr2_some : ComputableInPolyTime (fun q ↦ br2SomeFn q.1 q.2)
        (encPair encP encIntRow) LKAcc.enc :=
      LKAcc.enc_mk_polyTime (const true)
        (LKAcc.enc_hasHkz_polyTime (ha.comp (fst encP encIntRow)))
        (LKAcc.enc_hkzBasis_polyTime (ha.comp (fst encP encIntRow)))
        (LKAcc.enc_nextIdx_polyTime (ha.comp (fst encP encIntRow)))
        ((optionSome encIntRow).comp (snd encP encIntRow))
    have hbr2 := optionElimWithInput hoptSol hbr2_none hbr2_some
    exact ((bool_not.comp hhasHkz).ite' hbr1 hbr2).of_enc_eq fun _ ↦ congrArg LKAcc.enc rfl
  finish :=
    (sumInr encIntMat (encOption encIntRow)).comp
      (LKAcc.enc_found_polyTime (snd LKNode.enc LKAcc.enc))

end LKPrimitivesPoly

end Papers.arxiv_2409_03681
