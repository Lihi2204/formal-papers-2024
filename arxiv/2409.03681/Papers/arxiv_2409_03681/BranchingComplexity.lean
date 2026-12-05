module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.BranchingList
public import CslibFrontier.Algorithms.Recursion.StackScheme
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
import CslibFrontier.Algorithms.Recursion.StackRecursionTree
import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.RecursionTree
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time and Polynomial-Space Complexity of the Branching Algorithm (Lemma 5)

This module compiles Algorithm 1 (`Branching.lean`, `BranchingList.lean`) into an explicit
stack-recursion machine (`Cslib.Algorithms.StackRecursion.Scheme`) and derives a
`NativeCertificate` witnessing `FactorTimePolySpace` on multi-tape Turing machines
(**Lemma 5**, `lem:simple`, `main.tex:681-688`):

* **Time**: `O((2 * (2 * σ * Δ + 1) ^ m) ^ (⌊log₂ s⌋ + 1) * poly(I, log(σ + 2), log(Δ + 2)))`.
* **Space**: `poly(I, log(σ + 2), log(Δ + 2))` (polynomial space, storing only the explicit
  recursion stack of height `≤ ⌊log₂ s⌋ + 1`).

## Main definitions

* `Papers.arxiv_2409_03681.BranchInput`: encodable input `(prog, σ, Δ, s)` for Lemma 5.
* `Papers.arxiv_2409_03681.branchSolve`: list-level executable implementation of Algorithm 1.
* `Papers.arxiv_2409_03681.branchSolveCertificate`: native Turing-machine certificate for
  `branchSolve`.

## Main results

* `Papers.arxiv_2409_03681.branchSolve_eq_branchAlg`: exact agreement of `branchSolve` with
  `branchAlg`.
* `Papers.arxiv_2409_03681.branchSolveCertificate_factorTimePolySpace`: time and polynomial
  space complexity of Algorithm 1 (Lemma 5).
-/

public section

namespace Papers.arxiv_2409_03681

open Cslib.Algorithms.StackRecursion Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

/-- Encodable input to the branching algorithm of Lemma 5 (`lem:simple`). -/
structure BranchInput where
  /-- Equality-form ILP `(m, n, A, b, c)`. -/
  prog : EqILPInput
  /-- Promise upper bound `σ` on `‖x*‖₁`. -/
  sigma : ℕ
  /-- Entrywise bound `Δ` on `‖A‖_∞`. -/
  delta : ℕ
  /-- Support bound `s` (e.g., `gammaUpper m Δ`). -/
  supportBound : ℕ
  deriving DecidableEq, Repr

namespace BranchInput

/-- Canonical binary encoding of `BranchInput`. -/
enc_structure enc : BranchInput where
  prog : EqILPInput.enc, sigma : encNat, delta : encNat, supportBound : encNat

end BranchInput

/-- Call node in the explicit stack machine for Algorithm 1. -/
structure BranchNode where
  /-- Current subproblem `(m, n, A, b_sub, c)`. -/
  prog : EqILPInput
  /-- Fixed `ℓ₁` bound `σ`. -/
  sigma : ℕ
  /-- Fixed matrix norm bound `Δ`. -/
  delta : ℕ
  /-- Current support budget `s`. -/
  supportBound : ℕ
  /-- Remaining recursion depth budget (encoded in unary; `≤ ⌊log₂ s_root⌋ + 1`). -/
  remDepth : ℕ
  deriving DecidableEq, Repr

namespace BranchNode

/-- Canonical binary encoding of `BranchNode`. -/
enc_structure enc : BranchNode where
  prog : EqILPInput.enc, sigma : encNat, delta : encNat,
  supportBound : encNat, remDepth : encUnary

end BranchNode

/-- Accumulator frame stored on the explicit recursion stack for an active call. -/
structure BranchAcc where
  /-- Current index `idx ∈ {0, …, (2 * σ * Δ + 1) ^ m}` in the `b_ℓ` box. -/
  idx : ℕ
  /-- `false` before left call `branch(b_ℓ, ⌊s/2⌋)`, `true` before right call
  `branch(b - b_ℓ, ⌈s/2⌉)`. -/
  phase : Bool
  /-- Cached result of the left child call when `phase = true`. -/
  leftOpt : Option (List ℕ)
  /-- Best combined feasible solution found so far. -/
  best : Option (List ℕ)
  deriving DecidableEq, Repr

namespace BranchAcc

/-- Canonical binary encoding of `BranchAcc`. -/
enc_structure enc : BranchAcc where
  idx : encNat, phase : encBool,
  leftOpt : (encOption (encList encNat)), best : (encOption (encList encNat))

end BranchAcc

section StackScheme

open EqILPInput BranchInput BranchNode BranchAcc

/-- Explicit `Cslib.Algorithms.StackRecursion.Scheme` realizing Algorithm 1 (`alg:main`). -/
@[expose] def branchScheme : Scheme BranchNode BranchAcc (Option (List ℕ)) where
  isLeaf x := decide (x.supportBound ≤ 1) || decide (x.remDepth = 0)
  leaf x := branchBaseList x.prog x.sigma x.supportBound
  start _ := ⟨0, false, none, none⟩
  next x a :=
    let B := x.sigma * x.delta
    let boxCount := natPowUnary (2 * B + 1) x.prog.numRows
    if a.idx < boxCount then
      let bL := decodeBoxList x.prog.numRows B a.idx
      if !a.phase then
        some { x with
          prog := { x.prog with rhs := bL }
          supportBound := x.supportBound / 2
          remDepth := x.remDepth - 1 }
      else
        some { x with
          prog := { x.prog with rhs := vecSubList x.prog.numRows x.prog.rhs bL }
          supportBound := (x.supportBound + 1) / 2
          remDepth := x.remDepth - 1 }
    else none
  absorb x a y :=
    if !a.phase then
      { a with phase := true, leftOpt := y }
    else
      let combined := a.leftOpt.elim a.best fun u ↦
        y.elim a.best fun v ↦
          let w := vecAddList x.prog.numCols u v
          if listNatSum w ≤ x.sigma then
            pickBestList x.prog.numCols x.prog.obj a.best (some w)
          else a.best
      { idx := a.idx + 1, phase := false, leftOpt := none, best := combined }
  finish _ a := a.best

/-- Root call node initialized with depth budget `⌊log₂ s⌋ + 1`. -/
@[expose] def branchRoot (inp : BranchInput) : BranchNode where
  prog := inp.prog
  sigma := inp.sigma
  delta := inp.delta
  supportBound := inp.supportBound
  remDepth := Nat.log 2 inp.supportBound + 1

/-- Branching factor at every internal node: `2 * (2 * σ * Δ + 1) ^ m`. -/
@[expose] def branchFactor (inp : BranchInput) : ℕ :=
  2 * natPowUnary (2 * (inp.sigma * inp.delta) + 1) inp.prog.numRows

/-- Depth budget `D = ⌊log₂ s⌋ + 1`. -/
@[expose] def branchDepthBudget (inp : BranchInput) : ℕ :=
  Nat.log 2 inp.supportBound + 1

/-- Clock fuel sufficient to evaluate the entire recursion tree of Algorithm 1. -/
@[expose] def branchFuel (inp : BranchInput) : ℕ :=
  let D := branchDepthBudget inp
  2 * ((D + 1) * natPowUnary (branchFactor inp) D)

/-- List-level executable Algorithm 1 run on the explicit stack machine. -/
@[expose] def branchSolve (inp : BranchInput) : EqSolOutput :=
  optionJoin (branchScheme.run branchFuel branchRoot inp)

private theorem branchScheme_next_poly :
    ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ branchScheme.next p.1 p.2)
      (encPair BranchNode.enc BranchAcc.enc) (encOption BranchNode.enc) := by
  unfold branchScheme
  dsimp only
  let encP := encPair BranchNode.enc BranchAcc.enc
  have hx : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1) encP BranchNode.enc :=
    fst BranchNode.enc BranchAcc.enc
  have ha : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.2) encP BranchAcc.enc :=
    snd BranchNode.enc BranchAcc.enc
  have hprog : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.prog)
      encP EqILPInput.enc := BranchNode.enc_prog_polyTime hx
  have hsig : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.sigma) encP encNat :=
    BranchNode.enc_sigma_polyTime hx
  have hdel : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.delta) encP encNat :=
    BranchNode.enc_delta_polyTime hx
  have hsb : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.supportBound) encP encNat :=
    BranchNode.enc_supportBound_polyTime hx
  have hrem : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.remDepth) encP encUnary :=
    BranchNode.enc_remDepth_polyTime hx
  have hidx : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.2.idx) encP encNat :=
    BranchAcc.enc_idx_polyTime ha
  have hphase : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.2.phase) encP encBool :=
    BranchAcc.enc_phase_polyTime ha
  have hm : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.prog.numRows)
      encP encUnary := EqILPInput.enc_numRows_polyTime hprog
  have hn : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.prog.numCols)
      encP encUnary := EqILPInput.enc_numCols_polyTime hprog
  have hrows : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.prog.rows)
      encP (encList (encList encIntBin)) := EqILPInput.enc_rows_polyTime hprog
  have hrhs : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.prog.rhs)
      encP (encList encIntBin) := EqILPInput.enc_rhs_polyTime hprog
  have hobj : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.prog.obj)
      encP (encList encIntBin) := EqILPInput.enc_obj_polyTime hprog
  have hB : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.sigma * p.1.delta)
      encP encNat := binary_mul.comp (hsig.prod hdel)
  have hbase : ComputableInPolyTime
      (fun p : BranchNode × BranchAcc ↦ 2 * (p.1.sigma * p.1.delta) + 1) encP encNat :=
    binary_add.comp ((binary_mul.comp ((const 2).prod hB)).prod (const 1))
  have hbox : ComputableInPolyTime
      (fun p : BranchNode × BranchAcc ↦
        natPowUnary (2 * (p.1.sigma * p.1.delta) + 1) p.1.prog.numRows) encP encNat :=
    natPowUnary_poly' hbase hm
  have hbL : ComputableInPolyTime
      (fun p : BranchNode × BranchAcc ↦
        decodeBoxList p.1.prog.numRows (p.1.sigma * p.1.delta) p.2.idx)
      encP (encList encIntBin) :=
    decodeBoxList_poly.comp (hm.prod (hB.prod hidx))
  have hbR : ComputableInPolyTime
      (fun p : BranchNode × BranchAcc ↦
        vecSubList p.1.prog.numRows p.1.prog.rhs
          (decodeBoxList p.1.prog.numRows (p.1.sigma * p.1.delta) p.2.idx))
      encP (encList encIntBin) :=
    vecSubList_poly.comp (hm.prod (hrhs.prod hbL))
  have hrem1 : ComputableInPolyTime (fun p : BranchNode × BranchAcc ↦ p.1.remDepth - 1)
      encP encUnary := unary_sub.comp (hrem.prod (const 1))
  have hLnode : ComputableInPolyTime
      (fun p : BranchNode × BranchAcc ↦
        ({ p.1 with
          prog := { p.1.prog with
            rhs := decodeBoxList p.1.prog.numRows (p.1.sigma * p.1.delta) p.2.idx }
          supportBound := p.1.supportBound / 2
          remDepth := p.1.remDepth - 1 } : BranchNode))
      encP BranchNode.enc :=
    BranchNode.enc_mk_polyTime (EqILPInput.enc_mk_polyTime hm hn hrows hbL hobj) hsig hdel
      (binary_shiftRight.comp (hsb.prod (const 1)) |>.of_enc_eq fun p ↦ congrArg encNat (by
        simp [Nat.shiftRight_eq_div_pow])) hrem1
  have hRnode : ComputableInPolyTime
      (fun p : BranchNode × BranchAcc ↦
        ({ p.1 with
          prog := { p.1.prog with
            rhs := vecSubList p.1.prog.numRows p.1.prog.rhs
              (decodeBoxList p.1.prog.numRows (p.1.sigma * p.1.delta) p.2.idx) }
          supportBound := (p.1.supportBound + 1) / 2
          remDepth := p.1.remDepth - 1 } : BranchNode))
      encP BranchNode.enc :=
    BranchNode.enc_mk_polyTime (EqILPInput.enc_mk_polyTime hm hn hrows hbR hobj) hsig hdel
      ((binary_shiftRight.comp ((binary_add.comp (hsb.prod (const 1))).prod (const 1))).of_enc_eq
        fun p ↦ congrArg encNat (by simp [Nat.shiftRight_eq_div_pow])) hrem1
  have hbranch_inner : ComputableInPolyTime
      (fun p : BranchNode × BranchAcc ↦
        if !p.2.phase then
          some { p.1 with
            prog := { p.1.prog with
              rhs := decodeBoxList p.1.prog.numRows (p.1.sigma * p.1.delta) p.2.idx }
            supportBound := p.1.supportBound / 2
            remDepth := p.1.remDepth - 1 }
        else
          some { p.1 with
            prog := { p.1.prog with
              rhs := vecSubList p.1.prog.numRows p.1.prog.rhs
                (decodeBoxList p.1.prog.numRows (p.1.sigma * p.1.delta) p.2.idx) }
            supportBound := (p.1.supportBound + 1) / 2
            remDepth := p.1.remDepth - 1 }) encP (encOption BranchNode.enc) :=
    (ite hphase ((optionSome BranchNode.enc).comp hRnode)
      ((optionSome BranchNode.enc).comp hLnode)).of_enc_eq fun p ↦
        congrArg (encOption BranchNode.enc) (by cases p.2.phase <;> rfl)
  exact (ite (binary_lt.comp (hidx.prod hbox)) hbranch_inner (const none)).of_enc_eq fun p ↦
    congrArg (encOption BranchNode.enc) <| by
      simp only [Function.comp_apply]
      by_cases h : p.2.idx < natPowUnary (2 * (p.1.sigma * p.1.delta) + 1) p.1.prog.numRows <;>
        simp [h]

private theorem branchScheme_absorb_poly :
    ComputableInPolyTime
      (fun p : (BranchNode × BranchAcc) × Option (List ℕ) ↦
        branchScheme.absorb p.1.1 p.1.2 p.2)
      (encPair (encPair BranchNode.enc BranchAcc.enc) (encOption (encList encNat)))
      BranchAcc.enc := by
  unfold branchScheme
  dsimp only
  let encNA := encPair BranchNode.enc BranchAcc.enc
  let encP := encPair encNA (encOption (encList encNat))
  have hxP : ComputableInPolyTime
      (fun p : (BranchNode × BranchAcc) × Option (List ℕ) ↦ p.1.1) encP BranchNode.enc :=
    (fst BranchNode.enc BranchAcc.enc).comp (fst encNA (encOption (encList encNat)))
  have haP : ComputableInPolyTime
      (fun p : (BranchNode × BranchAcc) × Option (List ℕ) ↦ p.1.2) encP BranchAcc.enc :=
    (snd BranchNode.enc BranchAcc.enc).comp (fst encNA (encOption (encList encNat)))
  have hyP : ComputableInPolyTime
      (fun p : (BranchNode × BranchAcc) × Option (List ℕ) ↦ p.2)
      encP (encOption (encList encNat)) :=
    snd encNA (encOption (encList encNat))
  have hidxP := BranchAcc.enc_idx_polyTime haP
  have hphaseP := BranchAcc.enc_phase_polyTime haP
  have hleftP := BranchAcc.enc_leftOpt_polyTime haP
  have hbestP := BranchAcc.enc_best_polyTime haP
  have hcomb : ComputableInPolyTime
      (fun p : (BranchNode × BranchAcc) × Option (List ℕ) ↦
        p.1.2.leftOpt.elim p.1.2.best fun u ↦
          p.2.elim p.1.2.best fun v ↦
            let w := vecAddList p.1.1.prog.numCols u v
            if listNatSum w ≤ p.1.1.sigma then
              pickBestList p.1.1.prog.numCols p.1.1.prog.obj p.1.2.best (some w)
            else p.1.2.best)
      encP (encOption (encList encNat)) := by
    let encQ := encPair encP (encList encNat)
    let encR := encPair encQ (encList encNat)
    refine optionElimWithInput hleftP hbestP ?_
    refine optionElimWithInput (hyP.comp (fst encP (encList encNat)))
      (hbestP.comp (fst encP (encList encNat))) ?_
    have hpR : ComputableInPolyTime
        (fun q : (((BranchNode × BranchAcc) × Option (List ℕ)) × List ℕ) × List ℕ ↦ q.1.1)
        encR encP := (fst encP (encList encNat)).comp (fst encQ (encList encNat))
    have huR : ComputableInPolyTime
        (fun q : (((BranchNode × BranchAcc) × Option (List ℕ)) × List ℕ) × List ℕ ↦ q.1.2)
        encR (encList encNat) := (snd encP (encList encNat)).comp (fst encQ (encList encNat))
    have hvR : ComputableInPolyTime
        (fun q : (((BranchNode × BranchAcc) × Option (List ℕ)) × List ℕ) × List ℕ ↦ q.2)
        encR (encList encNat) := snd encQ (encList encNat)
    have hprogR := BranchNode.enc_prog_polyTime (hxP.comp hpR)
    have hnR := EqILPInput.enc_numCols_polyTime hprogR
    have hobjR := EqILPInput.enc_obj_polyTime hprogR
    have hsigR := BranchNode.enc_sigma_polyTime (hxP.comp hpR)
    have hbestR := hbestP.comp hpR
    have hw : ComputableInPolyTime
        (fun q : (((BranchNode × BranchAcc) × Option (List ℕ)) × List ℕ) × List ℕ ↦
          vecAddList q.1.1.1.1.prog.numCols q.1.2 q.2) encR (encList encNat) :=
      vecAddList_poly.comp (hnR.prod (huR.prod hvR))
    have hsum : ComputableInPolyTime
        (fun q : (((BranchNode × BranchAcc) × Option (List ℕ)) × List ℕ) × List ℕ ↦
          listNatSum (vecAddList q.1.1.1.1.prog.numCols q.1.2 q.2)) encR encNat :=
      listNatSum_poly.comp hw
    have hpick : ComputableInPolyTime
        (fun q : (((BranchNode × BranchAcc) × Option (List ℕ)) × List ℕ) × List ℕ ↦
          pickBestList q.1.1.1.1.prog.numCols q.1.1.1.1.prog.obj q.1.1.1.2.best
            (some (vecAddList q.1.1.1.1.prog.numCols q.1.2 q.2)))
        encR (encOption (encList encNat)) :=
      pickBestList_poly.comp ((hnR.prod hobjR).prod
        (hbestR.prod ((ComputableInPolyTime.optionSome (encList encNat)).comp hw)))
    exact (ite (binary_le.comp (hsum.prod hsigR)) hpick hbestR).of_enc_eq fun q ↦
      congrArg (encOption (encList encNat)) <| by
        simp only [Function.comp_apply]
        by_cases h : listNatSum (vecAddList q.1.1.1.1.prog.numCols q.1.2 q.2) ≤ q.1.1.1.1.sigma <;>
          simp [h]
  have htrue : ComputableInPolyTime
      (fun p : (BranchNode × BranchAcc) × Option (List ℕ) ↦
        ({ p.1.2 with phase := true, leftOpt := p.2 } : BranchAcc)) encP BranchAcc.enc :=
    BranchAcc.enc_mk_polyTime hidxP (const true) hyP hbestP
  have hfalse : ComputableInPolyTime
      (fun p : (BranchNode × BranchAcc) × Option (List ℕ) ↦
        ({ idx := p.1.2.idx + 1, phase := false, leftOpt := none,
           best := p.1.2.leftOpt.elim p.1.2.best fun u ↦
             p.2.elim p.1.2.best fun v ↦
               let w := vecAddList p.1.1.prog.numCols u v
               if listNatSum w ≤ p.1.1.sigma then
                 pickBestList p.1.1.prog.numCols p.1.1.prog.obj p.1.2.best (some w)
               else p.1.2.best } : BranchAcc)) encP BranchAcc.enc :=
    BranchAcc.enc_mk_polyTime (binary_add.comp (hidxP.prod (const 1))) (const false)
      (const none) hcomb
  exact (ite hphaseP hfalse htrue).of_enc_eq fun p ↦
    congrArg BranchAcc.enc (by cases p.1.2.phase <;> rfl)

private theorem branchScheme_polyTime :
    branchScheme.PolyTime BranchNode.enc BranchAcc.enc (encOption (encList encNat)) := by
  refine ⟨?_, ?_, branchScheme_next_poly, branchScheme_absorb_poly, ?_⟩
  · unfold branchScheme
    have hid := ComputableInPolyTime.id' (encIn := BranchNode.enc)
    have hsb := BranchNode.enc_supportBound_polyTime hid
    have hrem := BranchNode.enc_remDepth_polyTime hid
    have h1 := binary_le.comp (hsb.prod (const 1))
    have h2 : ComputableInPolyTime (fun x : BranchNode ↦ decide (x.remDepth = 0))
        BranchNode.enc encBool :=
      (unary_le.comp (hrem.prod (const 0))).of_enc_eq fun x ↦ congrArg encBool (by simp)
    exact (ite h1 (const true) h2).of_enc_eq fun x ↦
      congrArg encBool <| by
        simp only [Function.comp_apply]
        by_cases h : x.supportBound ≤ 1 <;> simp [h]
  · unfold branchScheme
    exact const ({ idx := 0, phase := false, leftOpt := none, best := none } : BranchAcc)
  · unfold branchScheme
    exact BranchAcc.enc_best_polyTime (snd BranchNode.enc BranchAcc.enc)

private theorem branchScheme_leaf_poly :
    ComputableInPolyTime branchScheme.leaf BranchNode.enc (encOption (encList encNat)) := by
  unfold branchScheme
  have hid := ComputableInPolyTime.id' (encIn := BranchNode.enc)
  exact branchBaseList_poly.comp
    (((BranchNode.enc_prog_polyTime hid).prod (BranchNode.enc_sigma_polyTime hid)).prod
      (BranchNode.enc_supportBound_polyTime hid))

private theorem branchRoot_poly :
    ComputableInPolyTime branchRoot BranchInput.enc BranchNode.enc := by
  unfold branchRoot
  have hid := ComputableInPolyTime.id' (encIn := BranchInput.enc)
  have hsb := BranchInput.enc_supportBound_polyTime hid
  have hlog : ComputableInPolyTime (fun inp : BranchInput ↦ Nat.log 2 inp.supportBound + 1)
      BranchInput.enc encUnary :=
    unary_add.comp ((binary_log_two.comp hsb).prod (const 1))
  exact BranchNode.enc_mk_polyTime (BranchInput.enc_prog_polyTime hid)
    (BranchInput.enc_sigma_polyTime hid) (BranchInput.enc_delta_polyTime hid) hsb hlog

private theorem branchFuel_poly :
    ComputableInPolyTime branchFuel BranchInput.enc encNat := by
  unfold branchFuel branchDepthBudget branchFactor
  have hid := ComputableInPolyTime.id' (encIn := BranchInput.enc)
  have hprog := BranchInput.enc_prog_polyTime hid
  have hsig := BranchInput.enc_sigma_polyTime hid
  have hdel := BranchInput.enc_delta_polyTime hid
  have hsb := BranchInput.enc_supportBound_polyTime hid
  have hm := EqILPInput.enc_numRows_polyTime hprog
  have hD : ComputableInPolyTime (fun inp : BranchInput ↦ Nat.log 2 inp.supportBound + 1)
      BranchInput.enc encUnary :=
    unary_add.comp ((binary_log_two.comp hsb).prod (const 1))
  have hbase : ComputableInPolyTime
      (fun inp : BranchInput ↦ 2 * (inp.sigma * inp.delta) + 1) BranchInput.enc encNat :=
    binary_add.comp ((binary_mul.comp ((const 2).prod (binary_mul.comp (hsig.prod hdel)))).prod
      (const 1))
  have hbox : ComputableInPolyTime
      (fun inp : BranchInput ↦
        natPowUnary (2 * (inp.sigma * inp.delta) + 1) inp.prog.numRows) BranchInput.enc encNat :=
    natPowUnary_poly' hbase hm
  have hbf : ComputableInPolyTime
      (fun inp : BranchInput ↦
        2 * natPowUnary (2 * (inp.sigma * inp.delta) + 1) inp.prog.numRows)
      BranchInput.enc encNat := binary_mul.comp ((const 2).prod hbox)
  have hpow : ComputableInPolyTime
      (fun inp : BranchInput ↦
        natPowUnary (2 * natPowUnary (2 * (inp.sigma * inp.delta) + 1) inp.prog.numRows)
          (Nat.log 2 inp.supportBound + 1)) BranchInput.enc encNat :=
    natPowUnary_poly' hbf hD
  have hDbin : ComputableInPolyTime (fun inp : BranchInput ↦ Nat.log 2 inp.supportBound + 1)
      BranchInput.enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hD
  exact binary_mul.comp ((const 2).prod
    (binary_mul.comp ((binary_add.comp (hDbin.prod (const 1))).prod hpow)))

/-- Exact semantics of `branchScheme` on any node with sufficient `remDepth` and matching `rhs`. -/
private def nodeValue (x : BranchNode) : Option (List ℕ) :=
  (branchAlg x.prog.toMatrix x.prog.toRhs x.prog.toObj x.sigma x.delta x.supportBound).map List.ofFn

/-- Stack-machine invariant tracking dimension, rhs magnitude, box index, and solution bounds. -/
private def branchInv (inp : BranchInput) : Invariant BranchNode BranchAcc (Option (List ℕ)) :=
  let D := branchDepthBudget inp
  let M := inp.prog.rhs.foldl (fun a z ↦ max a z.natAbs) 0
  { node := fun x ↦
      x.prog.numRows = inp.prog.numRows ∧
      x.prog.numCols = inp.prog.numCols ∧
      x.prog.rows = inp.prog.rows ∧
      x.prog.obj = inp.prog.obj ∧
      x.sigma = inp.sigma ∧
      x.delta = inp.delta ∧
      x.supportBound ≤ inp.supportBound ∧
      x.remDepth ≤ D ∧
      branchDepth x.supportBound ≤ x.remDepth ∧
      (x.remDepth = D → x.prog.rhs = inp.prog.rhs) ∧
      (x.remDepth < D → x.prog.rhs.length = inp.prog.numRows) ∧
      (∀ z ∈ x.prog.rhs, z.natAbs ≤ M + (D - x.remDepth) * (inp.sigma * inp.delta))
    frame := fun x a ↦
      x.prog.numRows = inp.prog.numRows ∧
      x.prog.numCols = inp.prog.numCols ∧
      x.prog.rows = inp.prog.rows ∧
      x.prog.obj = inp.prog.obj ∧
      x.sigma = inp.sigma ∧
      x.delta = inp.delta ∧
      x.supportBound ≤ inp.supportBound ∧
      x.remDepth ≤ D ∧
      (x.remDepth = D → x.prog.rhs = inp.prog.rhs) ∧
      (x.remDepth < D → x.prog.rhs.length = inp.prog.numRows) ∧
      (∀ z ∈ x.prog.rhs, z.natAbs ≤ M + (D - x.remDepth) * (inp.sigma * inp.delta)) ∧
      a.idx ≤ natPowUnary (2 * (inp.sigma * inp.delta) + 1) inp.prog.numRows ∧
      (∀ xs, a.leftOpt = some xs → xs.length = inp.prog.numCols ∧ ∀ v ∈ xs, v ≤ inp.sigma) ∧
      (∀ xs, a.best = some xs → xs.length = inp.prog.numCols ∧ ∀ v ∈ xs, v ≤ inp.sigma)
    value := fun y ↦
      ∀ xs, y = some xs → xs.length = inp.prog.numCols ∧ ∀ v ∈ xs, v ≤ inp.sigma }

private lemma branchInv_value (inp : BranchInput) (x : BranchNode)
    (hx : (branchInv inp).node x) : (branchInv inp).value (nodeValue x) := by
  intro xs hxs
  unfold nodeValue at hxs
  cases hb : branchAlg x.prog.toMatrix x.prog.toRhs x.prog.toObj x.sigma x.delta x.supportBound
    with
  | none => simp [hb] at hxs
  | some v =>
    simp only [hb, Option.map_some, Option.some.injEq] at hxs
    subst hxs
    obtain ⟨_, hl1, _⟩ := branchAlg_sound _ _ _ _ _ _ v hb
    refine ⟨by simp [hx.2.1], fun u hu ↦ ?_⟩
    rw [List.mem_ofFn] at hu
    rcases hu with ⟨j, rfl⟩
    have hle : v j ≤ l1Norm v :=
      Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hsig := hx.2.2.2.2.1
    omega

private lemma branchInv_leaf (inp : BranchInput) (x : BranchNode)
    (hx : (branchInv inp).node x) (hleaf : branchScheme.isLeaf x = true) :
    nodeValue x = branchScheme.leaf x := by
  have hs1 : x.supportBound ≤ 1 := by
    simp only [branchScheme, Bool.or_eq_true, decide_eq_true_eq] at hleaf
    rcases hleaf with h1 | h0
    · exact h1
    · have hbd := hx.2.2.2.2.2.2.2.2.1
      rw [h0] at hbd
      by_contra hgt
      rw [branchDepth_of_not_le_one hgt] at hbd
      omega
  unfold nodeValue branchScheme
  dsimp only
  rw [branchAlg_of_le_one _ _ _ _ _ _ hs1, branchBaseList_eq_map]

private lemma branchNode_eval (inp : BranchInput) :
    let D := branchDepthBudget inp
    ∃ N H, branchScheme.Eval (branchInv inp) (branchRoot inp) (nodeValue (branchRoot inp)) N H ∧
      N ≤ (D + 1) * natPowUnary (branchFactor inp) D ∧
      H ≤ D := by
  intro D
  set M := inp.prog.rhs.foldl (fun a z ↦ max a z.natAbs) 0
  have hcall : ∀ x, (branchInv inp).node x → branchScheme.isLeaf x = false →
      (D - x.remDepth) < D ∧
      ∃ (cnt : ℕ) (acc : ℕ → BranchAcc) (child : ℕ → BranchNode),
        cnt ≤ branchFactor inp ∧
        acc 0 = branchScheme.start x ∧
        (∀ c < cnt, branchScheme.next x (acc c) = some (child c)) ∧
        branchScheme.next x (acc cnt) = none ∧
        (∀ c < cnt, branchScheme.absorb x (acc c) (nodeValue (child c)) = acc (c + 1)) ∧
        (∀ c < cnt, (branchInv inp).frame x (acc c) ∧ (branchInv inp).node (child c) ∧
          (child c).supportBound < x.supportBound ∧
          (D - (child c).remDepth) = (D - x.remDepth) + 1) ∧
        nodeValue x = branchScheme.finish x (acc cnt) := by
    intro x hx hnotLeaf
    have hnot : ¬ (x.supportBound ≤ 1) ∧ x.remDepth ≠ 0 := by
      simp only [branchScheme, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnotLeaf
      exact hnotLeaf
    have hs_gt1 : ¬ x.supportBound ≤ 1 := hnot.1
    have hrem_pos : 0 < x.remDepth := Nat.pos_of_ne_zero hnot.2
    have hrem_le : x.remDepth ≤ D := hx.2.2.2.2.2.2.2.1
    refine ⟨by omega, ?_⟩
    set B := x.sigma * x.delta
    set boxCount := natPowUnary (2 * B + 1) x.prog.numRows
    have hB_eq : B = inp.sigma * inp.delta := by
      dsimp only [B]; rw [hx.2.2.2.2.1, hx.2.2.2.2.2.1]
    have hbox_eq : boxCount = natPowUnary (2 * (inp.sigma * inp.delta) + 1) inp.prog.numRows := by
      dsimp only [boxCount]; rw [hB_eq, hx.1]
    let childL : ℕ → BranchNode := fun idx ↦
      { x with
        prog := { x.prog with rhs := decodeBoxList x.prog.numRows B idx }
        supportBound := x.supportBound / 2
        remDepth := x.remDepth - 1 }
    let childR : ℕ → BranchNode := fun idx ↦
      { x with
        prog := { x.prog with
          rhs := vecSubList x.prog.numRows x.prog.rhs (decodeBoxList x.prog.numRows B idx) }
        supportBound := (x.supportBound + 1) / 2
        remDepth := x.remDepth - 1 }
    let stepFn : Option (List ℕ) → ℕ → Option (List ℕ) := fun best idx ↦
      (nodeValue (childL idx)).elim best fun u ↦
        (nodeValue (childR idx)).elim best fun v ↦
          let w := vecAddList x.prog.numCols u v
          if listNatSum w ≤ x.sigma then
            pickBestList x.prog.numCols x.prog.obj best (some w)
          else best
    let bestAt : ℕ → Option (List ℕ) := fun k ↦ (List.range k).foldl stepFn none
    let acc : ℕ → BranchAcc := fun c ↦
      if c % 2 = 0 then ⟨c / 2, false, none, bestAt (c / 2)⟩
      else ⟨c / 2, true, nodeValue (childL (c / 2)), bestAt (c / 2)⟩
    let child : ℕ → BranchNode := fun c ↦
      if c % 2 = 0 then childL (c / 2) else childR (c / 2)
    have hbest_inv : ∀ k xs, bestAt k = some xs →
        xs.length = inp.prog.numCols ∧ ∀ v ∈ xs, v ≤ inp.sigma := by
      intro k
      induction k with
      | zero => intro xs hxs; simp [bestAt] at hxs
      | succ k ih =>
        intro xs hxs
        have hfold_step : bestAt (k + 1) = stepFn (bestAt k) k := by
          simp [bestAt, List.range_succ]
        rw [hfold_step] at hxs
        dsimp only [stepFn] at hxs
        cases hL : nodeValue (childL k) with
        | none => rw [hL] at hxs; exact ih xs hxs
        | some u =>
          cases hR : nodeValue (childR k) with
          | none => rw [hL, hR] at hxs; exact ih xs hxs
          | some v =>
            rw [hL, hR] at hxs
            simp only [Option.elim_some] at hxs
            split_ifs at hxs with hsum
            · rw [pickBestList_some] at hxs
              split_ifs at hxs
              · injection hxs with hxs; subst hxs
                refine ⟨by rw [vecAddList_length, hx.2.1], fun a ha ↦ ?_⟩
                have hle_sum : a ≤ (vecAddList x.prog.numCols u v).sum := List.le_sum_of_mem ha
                rw [listNatSum_eq] at hsum
                have hsig := hx.2.2.2.2.1
                omega
              · exact ih xs hxs
            · exact ih xs hxs
    have hchild_node : ∀ c < 2 * boxCount, (branchInv inp).node (child c) := by
      intro c hc
      have hbd_x : branchDepth x.supportBound ≤ x.remDepth := hx.2.2.2.2.2.2.2.2.1
      have hbd_step : branchDepth ((x.supportBound + 1) / 2) ≤ x.remDepth - 1 := by
        rw [branchDepth_of_not_le_one hs_gt1] at hbd_x
        omega
      have hbd_L : branchDepth (x.supportBound / 2) ≤ x.remDepth - 1 :=
        le_trans (branchDepth_mono (by omega)) hbd_step
      have hbox_abs : ∀ z ∈ decodeBoxList x.prog.numRows B (c / 2),
          z.natAbs ≤ inp.sigma * inp.delta := by
        intro z hz
        rw [decodeBoxList_eq_ofFn, List.mem_ofFn] at hz
        rcases hz with ⟨r, rfl⟩
        have h := abs_decodeBox_le x.prog.numRows B (c / 2) r
        rw [Int.abs_eq_natAbs] at h
        have hnat : (decodeBox x.prog.numRows B (c / 2) r).natAbs ≤ B := by exact_mod_cast h
        omega
      have hsb_le : x.supportBound ≤ inp.supportBound := hx.2.2.2.2.2.2.1
      by_cases hpar : c % 2 = 0
      · simp only [child, hpar, ↓reduceIte, childL, branchInv]
        refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
          by omega, by omega, hbd_L, fun heq ↦ by omega,
          fun _ ↦ by rw [decodeBoxList_length, hx.1], fun z hz ↦ ?_⟩
        have h1 := hbox_abs z hz
        have hmul : 1 * (inp.sigma * inp.delta) ≤
            (D - (x.remDepth - 1)) * (inp.sigma * inp.delta) :=
          Nat.mul_le_mul_right _ (by omega)
        change z.natAbs ≤ M + (D - (x.remDepth - 1)) * (inp.sigma * inp.delta)
        omega
      · simp only [child, hpar, ↓reduceIte, childR, branchInv]
        refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
          by omega, by omega, hbd_step, fun heq ↦ by omega,
          fun _ ↦ by rw [vecSubList_length, hx.1], fun z hz ↦ ?_⟩
        rw [mem_vecSubList_iff] at hz
        rcases hz with ⟨r, hr, rfl⟩
        have hr_le_x : (x.prog.rhs.getD r 0).natAbs ≤
            M + (D - x.remDepth) * (inp.sigma * inp.delta) := by
          rw [List.getD_eq_getElem?_getD]
          by_cases hr_mem : r < x.prog.rhs.length
          · rw [List.getElem?_eq_getElem hr_mem, Option.getD_some]
            exact hx.2.2.2.2.2.2.2.2.2.2.2 _ (List.getElem_mem hr_mem)
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hr_mem)]
            simp
        have hr_box : ((decodeBoxList x.prog.numRows B (c / 2)).getD r 0).natAbs ≤
            inp.sigma * inp.delta := by
          have hlen : r < (decodeBoxList x.prog.numRows B (c / 2)).length := by
            rw [decodeBoxList_length]; exact hr
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
          exact hbox_abs _ (List.getElem_mem hlen)
        have htri : (x.prog.rhs.getD r 0 -
            (decodeBoxList x.prog.numRows B (c / 2)).getD r 0).natAbs ≤
            (x.prog.rhs.getD r 0).natAbs +
            ((decodeBoxList x.prog.numRows B (c / 2)).getD r 0).natAbs :=
          Int.natAbs_sub_le _ _
        have hstep_d : (D - x.remDepth) + 1 = D - (x.remDepth - 1) := by omega
        change (x.prog.rhs.getD r 0 - (decodeBoxList x.prog.numRows B (c / 2)).getD r 0).natAbs ≤
          M + (D - (x.remDepth - 1)) * (inp.sigma * inp.delta)
        calc (x.prog.rhs.getD r 0 - (decodeBoxList x.prog.numRows B (c / 2)).getD r 0).natAbs
            ≤ M + (D - x.remDepth) * (inp.sigma * inp.delta) + (inp.sigma * inp.delta) := by omega
          _ = M + ((D - x.remDepth) + 1) * (inp.sigma * inp.delta) := by ring
          _ = M + (D - (x.remDepth - 1)) * (inp.sigma * inp.delta) := by rw [hstep_d]
    refine ⟨2 * boxCount, acc, child, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [branchFactor, hbox_eq]; exact le_rfl
    · simp [acc, bestAt, branchScheme]
    · intro c hc
      have hidx : c / 2 < boxCount := by omega
      by_cases hpar : c % 2 = 0
      · simp [acc, child, childL, branchScheme, hpar, hidx, B, boxCount]
      · simp [acc, child, childR, branchScheme, hpar, hidx, B, boxCount]
    · have hpar : (2 * boxCount) % 2 = 0 := by omega
      have hdiv : (2 * boxCount) / 2 = boxCount := by omega
      simp [acc, branchScheme, hpar, hdiv, B, boxCount]
    · intro c hc
      by_cases hpar : c % 2 = 0
      · have hpar1 : (c + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (c + 1) / 2 = c / 2 := by omega
        simp [acc, child, branchScheme, hpar, hpar1, hdiv1]
      · have hpar1 : (c + 1) % 2 = 0 := by omega
        have hdiv1 : (c + 1) / 2 = c / 2 + 1 := by omega
        have hfold_step : bestAt (c / 2 + 1) = stepFn (bestAt (c / 2)) (c / 2) := by
          simp [bestAt, List.range_succ]
        simp only [acc, child, branchScheme, hpar, hpar1, hdiv1, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true, hfold_step]
        rfl
    · intro c hc
      have hcn := hchild_node c hc
      have hfr : (branchInv inp).frame x (acc c) := by
        have hidx_le : c / 2 ≤ natPowUnary (2 * (inp.sigma * inp.delta) + 1) inp.prog.numRows := by
          rw [← hbox_eq]; omega
        by_cases hpar : c % 2 = 0
        · simp only [acc, hpar, ↓reduceIte, branchInv]
          exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
            hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1,
            hx.2.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2.2, hidx_le,
            (fun _ h ↦ nomatch h), hbest_inv (c / 2)⟩
        · have hL_node : (branchInv inp).node (childL (c / 2)) := by
            have h2c : 2 * (c / 2) < 2 * boxCount := by omega
            have h := hchild_node (2 * (c / 2)) h2c
            have hp : (2 * (c / 2)) % 2 = 0 := by omega
            have hd : (2 * (c / 2)) / 2 = c / 2 := by omega
            simpa [child, hp, hd] using h
          simp only [acc, hpar, ↓reduceIte, branchInv]
          exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
            hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1,
            hx.2.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2.2, hidx_le,
            branchInv_value inp _ hL_node, hbest_inv (c / 2)⟩
      refine ⟨hfr, hcn, ?_, ?_⟩
      · by_cases hpar : c % 2 = 0
        · simp only [child, hpar, ↓reduceIte, childL]; omega
        · simp only [child, hpar, ↓reduceIte, childR]; omega
      · by_cases hpar : c % 2 = 0
        · simp only [child, hpar, ↓reduceIte, childL]; omega
        · simp only [child, hpar, ↓reduceIte, childR]; omega
    · have hpar : (2 * boxCount) % 2 = 0 := by omega
      have hdiv : (2 * boxCount) / 2 = boxCount := by omega
      simp only [branchScheme, acc, hpar, hdiv, ↓reduceIte, bestAt]
      unfold nodeValue
      rw [branchAlg_of_not_le_one _ _ _ _ _ _ hs_gt1]
      have hbox_nat : boxCount = (2 * B + 1) ^ x.prog.numRows := natPowUnary_eq _ _
      rw [hbox_nat]
      have hfold_eq : ∀ (l : List ℕ) (init : Option (Fin x.prog.numCols → ℕ)),
          (l.foldl (fun best idx ↦
            let bL := decodeBox x.prog.numRows B idx
            match branchAlg x.prog.toMatrix bL x.prog.toObj x.sigma x.delta (x.supportBound / 2),
              branchAlg x.prog.toMatrix (x.prog.toRhs - bL) x.prog.toObj x.sigma x.delta
                ((x.supportBound + 1) / 2) with
            | some xL, some xR =>
              if l1Norm (xL + xR) ≤ x.sigma then pickBest x.prog.toObj best (some (xL + xR))
              else best
            | _, _ => best) init).map List.ofFn =
          l.foldl stepFn (init.map List.ofFn) := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons idx tl ihtl =>
          intro init
          simp only [List.foldl_cons]
          rw [ihtl]
          congr 1
          have hL_toRhs : (childL idx).prog.toRhs = decodeBox x.prog.numRows B idx := by
            ext r
            simp only [childL, EqILPInput.toRhs_apply, decodeBoxList_eq_ofFn, getD_ofFn_int, r.isLt,
              dite_true]
          have hR_toRhs : (childR idx).prog.toRhs =
              x.prog.toRhs - decodeBox x.prog.numRows B idx := by
            ext r
            simp only [childR, EqILPInput.toRhs_apply, decodeBoxList_eq_ofFn, Pi.sub_apply]
            have hsub := vecSubList_toRhs x.prog (v := decodeBox x.prog.numRows B idx) r.val
            rw [dite_eq_left_of_eq_true (eq_true r.isLt)] at hsub
            exact hsub
          have hL_eq : nodeValue (childL idx) =
              (branchAlg x.prog.toMatrix (decodeBox x.prog.numRows B idx) x.prog.toObj
                x.sigma x.delta (x.supportBound / 2)).map List.ofFn := by
            unfold nodeValue
            rw [hL_toRhs]
            rfl
          have hR_eq : nodeValue (childR idx) =
              (branchAlg x.prog.toMatrix (x.prog.toRhs - decodeBox x.prog.numRows B idx)
                x.prog.toObj x.sigma x.delta ((x.supportBound + 1) / 2)).map List.ofFn := by
            unfold nodeValue
            rw [hR_toRhs]
            rfl
          dsimp only [stepFn]
          rw [hL_eq, hR_eq]
          cases branchAlg x.prog.toMatrix (decodeBox x.prog.numRows B idx) x.prog.toObj
              x.sigma x.delta (x.supportBound / 2) with
          | none => rfl
          | some xL =>
            cases branchAlg x.prog.toMatrix (x.prog.toRhs - decodeBox x.prog.numRows B idx)
                x.prog.toObj x.sigma x.delta ((x.supportBound + 1) / 2) with
            | none => rfl
            | some xR =>
              simp only [Option.map_some, Option.elim_some, vecAddList_ofFn, listNatSum_ofFn]
              split_ifs
              · simpa [Option.map_some] using (pickBestList_ofFn x.prog init (some (xL + xR))).symm
              · rfl
      have hres := hfold_eq (List.range ((2 * B + 1) ^ x.prog.numRows)) none
      simp only [Option.map_none] at hres
      rw [← hres]
      congr 2
      funext best idx
      dsimp only [B]
      cases branchAlg x.prog.toMatrix (decodeBox x.prog.numRows (x.sigma * x.delta) idx)
          x.prog.toObj x.sigma x.delta (x.supportBound / 2) <;>
        cases branchAlg x.prog.toMatrix
          (x.prog.toRhs - decodeBox x.prog.numRows (x.sigma * x.delta) idx)
          x.prog.toObj x.sigma x.delta ((x.supportBound + 1) / 2) <;> rfl
  have hroot_node : (branchInv inp).node (branchRoot inp) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl,
      branchDepth_le_log_add_one inp.supportBound,
      fun _ ↦ rfl, fun hlt ↦ (lt_irrefl _ hlt).elim, fun z hz ↦ ?_⟩
    have hle : z.natAbs ≤ M := by
      have hfold : ∀ (l : List ℤ) (acc : ℕ),
          acc ≤ l.foldl (fun a w ↦ max a w.natAbs) acc ∧
          ∀ w ∈ l, w.natAbs ≤ l.foldl (fun a w ↦ max a w.natAbs) acc := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
        | cons w tl ih =>
          intro acc
          obtain ⟨h1, h2⟩ := ih (max acc w.natAbs)
          refine ⟨le_trans (le_max_left _ _) h1, fun u hu ↦ ?_⟩
          rcases List.mem_cons.mp hu with rfl | htl
          · exact le_trans (le_max_right _ _) h1
          · exact h2 u htl
      exact (hfold inp.prog.rhs 0).2 z hz
    change z.natAbs ≤ M + (D - D) * (inp.sigma * inp.delta)
    omega
  obtain ⟨N, H, heval, hN, hH⟩ :=
    branchScheme.exists_eval_of_counted (I := branchInv inp)
      (fun x ↦ x.supportBound) (fun x ↦ D - x.remDepth) nodeValue
      (fun _ ↦ branchFactor inp) D (branchInv_leaf inp) hcall (branchInv_value inp)
      (branchRoot inp) hroot_node (by omega)
  have hdepth0 : D - (branchRoot inp).remDepth = 0 := Nat.sub_self D
  rw [hdepth0, Nat.sub_zero] at hN hH
  have hN_le : N ≤ (D + 1) * natPowUnary (branchFactor inp) D := by
    have hrec := Nat.recursionBound_le (fun _ ↦ branchFactor inp) D 0
    have hbf_pos : 1 ≤ branchFactor inp := by
      unfold branchFactor
      rw [natPowUnary_eq]
      have : 1 ≤ (2 * (inp.sigma * inp.delta) + 1) ^ inp.prog.numRows :=
        Nat.one_le_pow _ _ (by omega)
      omega
    have hmax : max 1 (branchFactor inp) = branchFactor inp := max_eq_right hbf_pos
    simp only [hmax, Finset.prod_const, Finset.card_range, ← natPowUnary_eq] at hrec
    exact le_trans hN hrec
  exact ⟨N, H, heval, hN_le, hH⟩

/-- **Exact correspondence** between the stack-machine solver `branchSolve` and `branchAlg`. -/
theorem branchSolve_eq_branchAlg (inp : BranchInput) :
    branchSolve inp =
      (branchAlg inp.prog.toMatrix inp.prog.toRhs inp.prog.toObj
        inp.sigma inp.delta inp.supportBound).map List.ofFn := by
  obtain ⟨N, H, heval, hN, _⟩ := branchNode_eval inp
  have hfuel : 2 * N - 1 ≤ branchFuel inp := by
    unfold branchFuel
    dsimp only
    omega
  have hrun := branchScheme.run_eq_some heval hfuel
  unfold branchSolve
  rw [hrun]
  rfl

/-- Native Turing-machine certificate for `branchSolve`. -/
noncomputable def branchSolveCertificate :
    NativeCertificate branchSolve BranchInput.enc encEqSolOutput :=
  (NativeCertificate.ofPolyTime (optionJoin_poly (encList encNat))).comp
    (branchScheme.certificate branchScheme_polyTime
      (NativeCertificate.ofPolyTime branchScheme_leaf_poly)
      (NativeCertificate.ofPolyTime branchFuel_poly)
      (NativeCertificate.ofPolyTime branchRoot_poly))

private lemma branchDepthBudget_le_len (inp : BranchInput) :
    branchDepthBudget inp ≤ (BranchInput.enc inp).length + 1 := by
  unfold branchDepthBudget
  have hs_len : (encNat inp.supportBound).length ≤ (BranchInput.enc inp).length :=
    BranchInput.enc_supportBound_length_le inp
  rw [encNat_length] at hs_len
  have hlog : Nat.log 2 inp.supportBound ≤ inp.supportBound.size := by
    by_cases h0 : inp.supportBound = 0
    · simp [h0]
    · have h1 := Nat.pow_log_le_self 2 h0
      have h2 : inp.supportBound < 2 ^ inp.supportBound.size := Nat.lt_size_self _
      have h3 : 2 ^ Nat.log 2 inp.supportBound < 2 ^ inp.supportBound.size := lt_of_le_of_lt h1 h2
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3 |>.le
  omega

private lemma branchInv_size_bounds (inp : BranchInput) :
    let F := 200 * ((BranchInput.enc inp).length + 1) ^ 3
    (∀ x, (branchInv inp).node x → (BranchNode.enc x).length ≤ F) ∧
    (∀ x a, (branchInv inp).frame x a → (encPair BranchNode.enc BranchAcc.enc (x, a)).length ≤ F) ∧
    (∀ y, (branchInv inp).value y → (encOption (encList encNat) y).length ≤ F) := by
  set D := branchDepthBudget inp
  set M := inp.prog.rhs.foldl (fun a z ↦ max a z.natAbs) 0
  set L := (BranchInput.enc inp).length
  have hprog_le : (EqILPInput.enc inp.prog).length ≤ L := BranchInput.enc_prog_length_le inp
  have hsig_le : (encNat inp.sigma).length ≤ L := BranchInput.enc_sigma_length_le inp
  have hdel_le : (encNat inp.delta).length ≤ L := BranchInput.enc_delta_length_le inp
  have hs_le : (encNat inp.supportBound).length ≤ L := BranchInput.enc_supportBound_length_le inp
  have hm_le : inp.prog.numRows ≤ L :=
    le_trans ((List.length_replicate (n := inp.prog.numRows) (a := true)).symm.trans_le
      (EqILPInput.enc_numRows_length_le inp.prog)) hprog_le
  have hn_le : inp.prog.numCols ≤ L :=
    le_trans ((List.length_replicate (n := inp.prog.numCols) (a := true)).symm.trans_le
      (EqILPInput.enc_numCols_length_le inp.prog)) hprog_le
  have hM_lt : M < 2 ^ L := by
    have hfold_lt : ∀ (l : List ℤ) (acc : ℕ), acc < 2 ^ L →
        (∀ z ∈ l, (encIntBin z).length ≤ L) →
        l.foldl (fun a z ↦ max a z.natAbs) acc < 2 ^ L := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons z tl ih =>
        intro acc hacc hall
        apply ih (max acc z.natAbs) ?_ (fun w hw ↦ hall w (List.mem_cons_of_mem _ hw))
        rw [max_lt_iff]
        refine ⟨hacc, ?_⟩
        have hz := hall z (List.mem_cons_self ..)
        rw [length_encIntBin] at hz
        exact lt_of_lt_of_le (Nat.lt_size_self z.natAbs)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine hfold_lt inp.prog.rhs 0 (Nat.one_le_two_pow) fun z hz ↦ ?_
    have h1 := length_le_encList_of_mem encIntBin hz
    have h2 := EqILPInput.enc_rhs_length_le inp.prog
    omega
  have hsig_lt : inp.sigma < 2 ^ L := by
    rw [encNat_length] at hsig_le
    exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hsig_le)
  have hdel_lt : inp.delta < 2 ^ L := by
    rw [encNat_length] at hdel_le
    exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hdel_le)
  have hval_le : ∀ y, (branchInv inp).value y →
      (encOption (encList encNat) y).length ≤ 3 * (L + 1) ^ 2 := by
    intro y hy
    cases y with
    | none =>
      simp only [encOption_none, List.length_nil]
      exact Nat.zero_le _
    | some xs =>
      obtain ⟨hlen, hle⟩ := hy xs rfl
      simp only [encOption_some, List.length_cons, length_encList]
      have hsum : (xs.map fun v ↦ 2 * (encNat v).length + 1).sum ≤
          xs.length * (2 * L + 1) := by
        calc (xs.map fun v ↦ 2 * (encNat v).length + 1).sum
            ≤ (xs.map fun v ↦ 2 * (encNat v).length + 1).length • (2 * L + 1) :=
              List.sum_le_length_nsmul _ _ fun k hk ↦ by
                rcases List.mem_map.mp hk with ⟨v, hv, rfl⟩
                have hsz : v.size ≤ inp.sigma.size := Nat.size_le_size (hle v hv)
                rw [encNat_length] at hsig_le ⊢
                omega
          _ = xs.length * (2 * L + 1) := by simp [smul_eq_mul]
      rw [hlen] at hsum
      nlinarith
  have hnode_le : ∀ x : BranchNode,
      x.prog.numRows = inp.prog.numRows →
      x.prog.numCols = inp.prog.numCols →
      x.prog.rows = inp.prog.rows →
      x.prog.obj = inp.prog.obj →
      x.sigma = inp.sigma →
      x.delta = inp.delta →
      x.supportBound ≤ inp.supportBound →
      x.remDepth ≤ D →
      (x.remDepth = D → x.prog.rhs = inp.prog.rhs) →
      (x.remDepth < D → x.prog.rhs.length = inp.prog.numRows) →
      (∀ z ∈ x.prog.rhs, z.natAbs ≤ M + (D - x.remDepth) * (inp.sigma * inp.delta)) →
      (BranchNode.enc x).length ≤ 80 * (L + 1) ^ 3 := by
    intro x hm hn hrows hobj hsig hdel hsb hrem hrem_eq hrem_lt hz_bd
    have hxrhs_len : (encList encIntBin x.prog.rhs).length ≤ 10 * (L + 1) ^ 2 := by
      by_cases heq : x.remDepth = D
      · rw [hrem_eq heq]
        have h1 := EqILPInput.enc_rhs_length_le inp.prog
        nlinarith
      · have hlen := hrem_lt (by omega)
        rw [length_encList]
        have hD_le' : D ≤ L + 1 := branchDepthBudget_le_len inp
        have hbound_pow : M + (D - x.remDepth) * (inp.sigma * inp.delta) < 2 ^ (4 * L + 4) := by
          have hD_pow : D - x.remDepth < 2 ^ (L + 1) :=
            lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
          have hprod : (D - x.remDepth) * (inp.sigma * inp.delta) < 2 ^ (3 * L + 1) := by
            calc (D - x.remDepth) * (inp.sigma * inp.delta)
                < 2 ^ (L + 1) * (2 ^ L * 2 ^ L) :=
                  Nat.mul_lt_mul'' hD_pow (Nat.mul_lt_mul'' hsig_lt hdel_lt)
              _ = 2 ^ (3 * L + 1) := by rw [← pow_add, ← pow_add]; congr 1; omega
          have hM_le' : M < 2 ^ (3 * L + 1) :=
            lt_of_lt_of_le hM_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hsum_lt : M + (D - x.remDepth) * (inp.sigma * inp.delta) <
              2 ^ (3 * L + 1) + 2 ^ (3 * L + 1) := Nat.add_lt_add hM_le' hprod
          have hpow2 : 2 ^ (3 * L + 1) + 2 ^ (3 * L + 1) ≤ 2 ^ (4 * L + 4) := by
            have : 2 ^ (3 * L + 1) + 2 ^ (3 * L + 1) = 2 ^ (3 * L + 2) := by
              rw [← two_mul, ← pow_succ']
            rw [this]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hsum_le : (x.prog.rhs.map fun z ↦ 2 * (encIntBin z).length + 1).sum ≤
            x.prog.rhs.length * (8 * L + 11) := by
          calc (x.prog.rhs.map fun z ↦ 2 * (encIntBin z).length + 1).sum
              ≤ (x.prog.rhs.map fun z ↦ 2 * (encIntBin z).length + 1).length • (8 * L + 11) :=
                List.sum_le_length_nsmul _ _ fun k hk ↦ by
                  rcases List.mem_map.mp hk with ⟨z, hz, rfl⟩
                  have hz1 := hz_bd z hz
                  have hz2 : z.natAbs < 2 ^ (4 * L + 4) := lt_of_le_of_lt hz1 hbound_pow
                  have hsz : z.natAbs.size ≤ 4 * L + 4 := Nat.size_le.mpr hz2
                  rw [length_encIntBin]
                  omega
            _ = x.prog.rhs.length * (8 * L + 11) := by simp [smul_eq_mul]
        rw [hlen] at hsum_le
        nlinarith
    have hxprog_le : (EqILPInput.enc x.prog).length ≤ 35 * (L + 1) ^ 2 := by
      have h1 := EqILPInput.enc_numRows_length_le inp.prog
      have h2 := EqILPInput.enc_numCols_length_le inp.prog
      have h3 := EqILPInput.enc_rows_length_le inp.prog
      have h4 := EqILPInput.enc_obj_length_le inp.prog
      have hlen_def : (EqILPInput.enc x.prog).length =
          2 * (encUnary x.prog.numRows).length + 1 +
          (2 * (encUnary x.prog.numCols).length + 1 +
          (2 * (encList (encList encIntBin) x.prog.rows).length + 1 +
          (2 * (encList encIntBin x.prog.rhs).length + 1 +
            (encList encIntBin x.prog.obj).length))) := by
        simp only [EqILPInput.enc_apply, EqILPInput.encFields, length_encPair]
      rw [hlen_def, hm, hn, hrows, hobj]
      have hL1 : L ≤ (L + 1) ^ 2 := by
        have : (L + 1) ^ 2 = L * L + 2 * L + 1 := by ring
        omega
      have h1sq : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
      have h1L : (encUnary inp.prog.numRows).length ≤ L := le_trans h1 hprog_le
      have h2L : (encUnary inp.prog.numCols).length ≤ L := le_trans h2 hprog_le
      have h3L : (encList (encList encIntBin) inp.prog.rows).length ≤ L := le_trans h3 hprog_le
      have h4L : (encList encIntBin inp.prog.obj).length ≤ L := le_trans h4 hprog_le
      omega
    have hlen_node : (BranchNode.enc x).length =
        2 * (EqILPInput.enc x.prog).length + 1 +
        (2 * (encNat x.sigma).length + 1 +
        (2 * (encNat x.delta).length + 1 +
        (2 * (encNat x.supportBound).length + 1 +
          (encUnary x.remDepth).length))) := by
      simp only [BranchNode.enc_apply, BranchNode.encFields, length_encPair]
    have hsb_len : (encNat x.supportBound).length ≤ L := by
      rw [encNat_length] at hs_le ⊢
      exact le_trans (Nat.size_le_size hsb) hs_le
    have hrem_len : (encUnary x.remDepth).length ≤ L + 1 := by
      have := branchDepthBudget_le_len inp
      simp only [encUnary_apply, List.length_replicate]
      omega
    rw [hlen_node, hsig, hdel]
    have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
    have hL1 : L + 1 ≤ (L + 1) ^ 3 := by
      calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
        _ ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
    omega
  have hL2_le_L3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
  have h1_le_L3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h := hnode_le x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1
      hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2.2.2.1
      hx.2.2.2.2.2.2.2.2.2.2.2
    omega
  · intro x a hfr
    have hn := hnode_le x hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2.1 hfr.2.2.2.2.2.1
      hfr.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.2.2.1
      hfr.2.2.2.2.2.2.2.2.2.2.1
    have hidx_len : (encNat a.idx).length ≤ 3 * (L + 1) ^ 2 := by
      have hidx_le := hfr.2.2.2.2.2.2.2.2.2.2.2.1
      rw [natPowUnary_eq] at hidx_le
      have hbase_lt : 2 * (inp.sigma * inp.delta) + 1 < 2 ^ (2 * L + 2) := by
        have hmul : inp.sigma * inp.delta < 2 ^ (2 * L) := by
          calc inp.sigma * inp.delta
              < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' hsig_lt hdel_lt
            _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
        have hpow : 2 * 2 ^ (2 * L) + 1 ≤ 2 ^ (2 * L + 2) := by
          have : 2 ^ (2 * L + 2) = 4 * 2 ^ (2 * L) := by rw [pow_add]; ring
          have : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
          omega
        omega
      have hpow_lt : (2 * (inp.sigma * inp.delta) + 1) ^ inp.prog.numRows <
          2 ^ ((2 * L + 2) * L + 1) := by
        calc (2 * (inp.sigma * inp.delta) + 1) ^ inp.prog.numRows
            ≤ (2 ^ (2 * L + 2)) ^ inp.prog.numRows := Nat.pow_le_pow_left hbase_lt.le _
          _ = 2 ^ ((2 * L + 2) * inp.prog.numRows) := (pow_mul _ _ _).symm
          _ ≤ 2 ^ ((2 * L + 2) * L) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm_le)
          _ < 2 ^ ((2 * L + 2) * L + 1) :=
              Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hsz : a.idx.size ≤ (2 * L + 2) * L + 1 :=
        Nat.size_le.mpr (lt_of_le_of_lt hidx_le hpow_lt)
      rw [encNat_length]
      have hsq : (2 * L + 2) * L + 1 ≤ 3 * (L + 1) ^ 2 := by
        have : 3 * (L + 1) ^ 2 = 3 * (L * L) + 6 * L + 3 := by ring
        have : (2 * L + 2) * L + 1 = 2 * (L * L) + 2 * L + 1 := by ring
        omega
      omega
    have hlo_len := hval_le a.leftOpt hfr.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbest_len := hval_le a.best hfr.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hacc_len : (BranchAcc.enc a).length =
        2 * (encNat a.idx).length + 1 +
        (2 * (encBool a.phase).length + 1 +
        (2 * (encOption (encList encNat) a.leftOpt).length + 1 +
          (encOption (encList encNat) a.best).length)) := by
      simp only [BranchAcc.enc_apply, BranchAcc.encFields, length_encPair]
    have hbool : (encBool a.phase).length = 1 := by simp [encBool_apply]
    rw [length_encPair]
    dsimp only
    rw [hacc_len, hbool]
    omega
  · intro y hy
    have h := hval_le y hy
    omega

/-- **Lemma 5 (`lem:simple`, `main.tex:681-688`) — Time and Polynomial Space Complexity**:
`branchSolveCertificate` runs in factored time `K(inp) * poly(I_inp)` and polynomial space
`poly(I_inp)`, where `K(inp) = (2 * (2 * σ * Δ + 1) ^ m) ^ (⌊log₂ s⌋ + 1)`. -/
theorem branchSolveCertificate_factorTimePolySpace :
    branchSolveCertificate.FactorTimePolySpace
      (fun inp ↦ natPowUnary (branchFactor inp) (branchDepthBudget inp)) := by
  have hcert_le := branchScheme.certificate_le branchScheme_polyTime
    (NativeCertificate.ofPolyTime branchScheme_leaf_poly)
  obtain ⟨K, hK⟩ := hcert_le
  have hcn_poly := NativeCertificate.ofPolyTime_isPolynomial branchFuel_poly
  have hcroot_poly := NativeCertificate.ofPolyTime_isPolynomial branchRoot_poly
  have hleaf_poly := NativeCertificate.ofPolyTime_isPolynomial branchScheme_leaf_poly
  obtain ⟨cL, dL, hL_time⟩ := hleaf_poly.1.exists_le
  obtain ⟨cLs, dLs, hL_space⟩ := hleaf_poly.2.exists_le
  let cInner := branchScheme.certificate branchScheme_polyTime
    (NativeCertificate.ofPolyTime branchScheme_leaf_poly)
    (NativeCertificate.ofPolyTime branchFuel_poly)
    (NativeCertificate.ofPolyTime branchRoot_poly)
  have hK_ge1 : ∀ inp, 1 ≤ natPowUnary (branchFactor inp) (branchDepthBudget inp) := by
    intro inp
    rw [natPowUnary_eq]
    refine Nat.one_le_pow _ _ ?_
    unfold branchFactor
    rw [natPowUnary_eq]
    have := Nat.one_le_pow inp.prog.numRows (2 * (inp.sigma * inp.delta) + 1) (by omega)
    omega
  have hinner : cInner.FactorTimePolySpace
      (fun inp ↦ natPowUnary (branchFactor inp) (branchDepthBudget inp)) := by
    obtain ⟨c1, d1, hcn_t⟩ := hcn_poly.1.exists_le
    obtain ⟨c2, d2, hcn_s⟩ := hcn_poly.2.exists_le
    obtain ⟨c3, d3, hcr_t⟩ := hcroot_poly.1.exists_le
    obtain ⟨c4, d4, hcr_s⟩ := hcroot_poly.2.exists_le
    have hfuel_len_poly : PolyBounded (fun inp ↦ (BranchInput.enc inp).length)
        (fun inp ↦ (encNat (branchFuel inp)).length) :=
      branchFuel_poly.polyBounded_length
    obtain ⟨cf, df, hfl⟩ := hfuel_len_poly.exists_le
    let Fpoly : BranchInput → ℕ := fun inp ↦ 200 * ((BranchInput.enc inp).length + 1) ^ 3
    let TLpoly : BranchInput → ℕ := fun inp ↦ cL * (Fpoly inp + 1) ^ dL
    let SLpoly : BranchInput → ℕ := fun inp ↦ cLs * (Fpoly inp + 1) ^ dLs
    let Hpoly : BranchInput → ℕ := fun inp ↦ (BranchInput.enc inp).length + 1
    let stepPoly : BranchInput → ℕ := fun inp ↦
      K * ((Hpoly inp + 1) * (Fpoly inp + 1)) ^ K + TLpoly inp +
        (cf * ((BranchInput.enc inp).length + 1) ^ df + 1) ^ 2
    let Tbound : BranchInput → ℕ := fun inp ↦
      c1 * ((BranchInput.enc inp).length + 1) ^ d1 +
      c3 * ((BranchInput.enc inp).length + 1) ^ d3 +
      2 * (BranchInput.enc inp).length +
      (2 * (Hpoly inp + 1) + 1) * stepPoly inp
    let Sbound : BranchInput → ℕ := fun inp ↦
      c2 * ((BranchInput.enc inp).length + 1) ^ d2 +
      c4 * ((BranchInput.enc inp).length + 1) ^ d4 +
      2 * (BranchInput.enc inp).length +
      K * ((Hpoly inp + 1) * (Fpoly inp + 1)) ^ K +
      SLpoly inp +
      cf * ((BranchInput.enc inp).length + 1) ^ df
    have hL : PolyBounded (fun inp ↦ (BranchInput.enc inp).length)
        (fun inp ↦ (BranchInput.enc inp).length) := PolyBounded.self
    have hL1 : PolyBounded (fun inp ↦ (BranchInput.enc inp).length)
        (fun inp ↦ (BranchInput.enc inp).length + 1) := hL.add (.const 1)
    have hF : PolyBounded (fun inp ↦ (BranchInput.enc inp).length) Fpoly :=
      (PolyBounded.const 200).mul (hL1.pow 3)
    have hT_poly : PolyBounded (fun inp ↦ (BranchInput.enc inp).length) Tbound := by
      have hTL : PolyBounded (fun inp ↦ (BranchInput.enc inp).length) TLpoly :=
        (PolyBounded.const cL).mul ((hF.add (.const 1)).pow dL)
      have hstep : PolyBounded (fun inp ↦ (BranchInput.enc inp).length) stepPoly :=
        (((PolyBounded.const K).mul (((hL1.add (.const 1)).mul (hF.add (.const 1))).pow K)).add
          hTL).add ((((PolyBounded.const cf).mul (hL1.pow df)).add (.const 1)).pow 2)
      exact ((((PolyBounded.const c1).mul (hL1.pow d1)).add
        ((PolyBounded.const c3).mul (hL1.pow d3))).add ((PolyBounded.const 2).mul hL)).add
        ((((PolyBounded.const 2).mul (hL1.add (.const 1))).add (.const 1)).mul hstep)
    have hS_poly : PolyBounded (fun inp ↦ (BranchInput.enc inp).length) Sbound := by
      have hSL : PolyBounded (fun inp ↦ (BranchInput.enc inp).length) SLpoly :=
        (PolyBounded.const cLs).mul ((hF.add (.const 1)).pow dLs)
      exact ((((((PolyBounded.const c2).mul (hL1.pow d2)).add
        ((PolyBounded.const c4).mul (hL1.pow d4))).add ((PolyBounded.const 2).mul hL)).add
        ((PolyBounded.const K).mul (((hL1.add (.const 1)).mul (hF.add (.const 1))).pow K))).add
        hSL).add ((PolyBounded.const cf).mul (hL1.pow df))
    have hc_bounds : ∀ inp,
        cInner.time inp ≤ natPowUnary (branchFactor inp) (branchDepthBudget inp) * Tbound inp ∧
        cInner.space inp ≤ Sbound inp := by
      intro inp
      obtain ⟨N, H, heval, _, hH⟩ := branchNode_eval inp
      obtain ⟨hnode_F, hframe_F, hval_F⟩ := branchInv_size_bounds inp
      have hnode_full : ∀ x, (branchInv inp).node x → (BranchNode.enc x).length ≤ Fpoly inp ∧
          (branchScheme.isLeaf x = true →
            (NativeCertificate.ofPolyTime branchScheme_leaf_poly).time x ≤ TLpoly inp ∧
            (NativeCertificate.ofPolyTime branchScheme_leaf_poly).space x ≤ SLpoly inp) := by
        intro x hx
        have hlen := hnode_F x hx
        refine ⟨hlen, fun _ ↦ ⟨?_, ?_⟩⟩
        · exact (hL_time x).trans (Nat.mul_le_mul_left cL
            (Nat.pow_le_pow_left (by dsimp only [Fpoly]; omega) dL))
        · exact (hL_space x).trans (Nat.mul_le_mul_left cLs
            (Nat.pow_le_pow_left (by dsimp only [Fpoly]; omega) dLs))
      obtain ⟨ht, hs⟩ := hK (NativeCertificate.ofPolyTime branchFuel_poly)
        (NativeCertificate.ofPolyTime branchRoot_poly) (branchInv inp) (Fpoly inp) (TLpoly inp)
        (SLpoly inp) hnode_full hframe_F hval_F inp _ N H heval
      have hH_le : H ≤ Hpoly inp := le_trans hH (branchDepthBudget_le_len inp)
      have hKF : K * ((H + 1) * (Fpoly inp + 1)) ^ K ≤
          K * ((Hpoly inp + 1) * (Fpoly inp + 1)) ^ K :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_left
          (Nat.mul_le_mul (Nat.add_le_add_right hH_le 1) le_rfl) K)
      have hfuel_le : branchFuel inp + 1 ≤
          natPowUnary (branchFactor inp) (branchDepthBudget inp) * (2 * (Hpoly inp + 1) + 1) := by
        have hpow_pos := hK_ge1 inp
        have hD := branchDepthBudget_le_len inp
        unfold branchFuel
        dsimp only [Hpoly]
        nlinarith
      have hstep_le : K * ((H + 1) * (Fpoly inp + 1)) ^ K + TLpoly inp +
          ((encNat (branchFuel inp)).length + 1) ^ 2 ≤ stepPoly inp := by
        have hfl_sq : ((encNat (branchFuel inp)).length + 1) ^ 2 ≤
            (cf * ((BranchInput.enc inp).length + 1) ^ df + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right (hfl inp) 1) 2
        dsimp only [stepPoly]
        omega
      refine ⟨?_, ?_⟩
      · have hprod_le : (branchFuel inp + 1) * (K * ((H + 1) * (Fpoly inp + 1)) ^ K + TLpoly inp +
            ((encNat (branchFuel inp)).length + 1) ^ 2) ≤
            natPowUnary (branchFactor inp) (branchDepthBudget inp) *
              ((2 * (Hpoly inp + 1) + 1) * stepPoly inp) := by
          calc (branchFuel inp + 1) * (K * ((H + 1) * (Fpoly inp + 1)) ^ K + TLpoly inp +
                ((encNat (branchFuel inp)).length + 1) ^ 2)
              ≤ (natPowUnary (branchFactor inp) (branchDepthBudget inp) *
                  (2 * (Hpoly inp + 1) + 1)) * stepPoly inp :=
                Nat.mul_le_mul hfuel_le hstep_le
            _ = natPowUnary (branchFactor inp) (branchDepthBudget inp) *
                  ((2 * (Hpoly inp + 1) + 1) * stepPoly inp) := by ring
        have hpre_le : (NativeCertificate.ofPolyTime branchFuel_poly).time inp +
            (NativeCertificate.ofPolyTime branchRoot_poly).time inp +
            2 * (BranchInput.enc inp).length ≤
            natPowUnary (branchFactor inp) (branchDepthBudget inp) *
              (c1 * ((BranchInput.enc inp).length + 1) ^ d1 +
               c3 * ((BranchInput.enc inp).length + 1) ^ d3 +
               2 * (BranchInput.enc inp).length) := by
          have h12 : (NativeCertificate.ofPolyTime branchFuel_poly).time inp +
              (NativeCertificate.ofPolyTime branchRoot_poly).time inp +
              2 * (BranchInput.enc inp).length ≤
              c1 * ((BranchInput.enc inp).length + 1) ^ d1 +
              c3 * ((BranchInput.enc inp).length + 1) ^ d3 +
              2 * (BranchInput.enc inp).length := by
            have := hcn_t inp
            have := hcr_t inp
            omega
          exact h12.trans (Nat.le_mul_of_pos_left _ (hK_ge1 inp))
        dsimp only [cInner, Tbound]
        rw [Nat.mul_add]
        omega
      · have := hcn_s inp
        have := hcr_s inp
        have := hfl inp
        dsimp only [cInner, Sbound]
        omega
    exact NativeCertificate.FactorTimePolySpace.of_polyBounded hT_poly
      (hS_poly.mono fun inp ↦ (hc_bounds inp).2) (fun inp ↦ (hc_bounds inp).1)
  exact hinner.comp_ofPolyTime hK_ge1 (optionJoin_poly (encList encNat))

end StackScheme

end Papers.arxiv_2409_03681
