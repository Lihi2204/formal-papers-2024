module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import Papers.arxiv_2403_02198.KhachiyanLPCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Rational Linear Programming Feasibility (`LPFeasibility ∈ P`)

This module proves that the fixed-precision integer ellipsoid decision procedure
`lpEllipsoidDecide` from `Papers/arxiv_2403_02198/KhachiyanLPDefs.lean` is computable in
polynomial time (`ComputableInPolyTime`) and combines this with `lpEllipsoidDecide_eq_true_iff`
from `Papers/arxiv_2403_02198/KhachiyanLPCorrect.lean` to establish unconditionally (under standard
Lean axioms) that `LPFeasibility ∈ P LPFeasibility.encSystem`.
-/

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Mathlib.Tactic.Matrix

/-! ## Encodings and Local `fun_prop` Bridges -/

private abbrev encLPParam : LPParam ↪ List Bool :=
  encPair LPFeasibility.encSystem
    (encPair encUnary (encPair encIntBin (encPair encIntBin encIntBin)))

private abbrev encLPState : LPState ↪ List Bool :=
  encPair encBool (encPair (encList encIntBin) (encList (encList encIntBin)))

private theorem lpListDotProduct_polyTime {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {l w : α → List ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encIntBin))
    (hw : ComputableInPolyTime w input (encList encIntBin)) :
    ComputableInPolyTime (fun a => ListMatrix.dotProduct (n a) (l a) (w a)) input encIntBin :=
  listDotProduct.comp (hn.prod (hl.prod hw))

attribute [local fun_prop] lpListDotProduct_polyTime

private theorem lpIntTruncDiv_polyTime {α : Type} {input : α ↪ List Bool} {u : α → ℤ} {v : α → ℕ}
    (hu : ComputableInPolyTime u input encIntBin) (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun a => intTruncDiv (u a) (v a)) input encIntBin := by
  have h := intBin_signMagnitude' (intBin_isNeg.comp hu) (binary_div' (intBin_natAbs.comp hu) hv)
  refine h.of_enc_eq fun a => congrArg encIntBin ?_
  dsimp only [intTruncDiv_eq]
  by_cases hneg : u a < 0 <;> simp [hneg]

attribute [local fun_prop] lpIntTruncDiv_polyTime

/-! ## Polynomial-Time Certificates for Parameters, Initialization & Step -/

private theorem computableInPolyTime_lpEncLen :
    ComputableInPolyTime lpEncLen LPFeasibility.encSystem encUnary :=
  ComputableInPolyTime.encoding_length LPFeasibility.encSystem

attribute [local fun_prop] computableInPolyTime_lpEncLen

private theorem computableInPolyTime_lpNumVars :
    ComputableInPolyTime lpNumVars LPFeasibility.encSystem encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × LinearInequality => max p.1 p.2.coeffs.length)
      (encPair encUnary encLinearInequality) encUnary := by
    have hlen : ComputableInPolyTime (fun p : ℕ × LinearInequality => p.2.coeffs.length)
        (encPair encUnary encLinearInequality) encUnary :=
      (length_list encIntBin).comp (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × LinearInequality => p.2.coeffs)
        (encPair encUnary encLinearInequality) (encList encIntBin))
    have h := (unary_le' (fst encUnary encLinearInequality) hlen).ite'
      hlen (fst encUnary encLinearInequality)
    refine h.of_enc_eq fun p => congrArg encUnary ?_
    simp only [decide_eq_true_eq]
    by_cases hle : p.1 ≤ p.2.coeffs.length
    · simp [hle]
    · simp [hle, max_eq_left (le_of_not_ge hle)]
  have hfold := ComputableInPolyTime.foldl'
    (encA := encLinearInequality) (encB := encUnary) (encL := LPFeasibility.encSystem)
    (list := fun C : List LinearInequality => C) (init := fun _ => (0 : ℕ))
    (step := fun acc c => max acc c.coeffs.length)
    id' (.const 0) hstep (B := lpEncLen) computableInPolyTime_lpEncLen.polyBounded
    (fun C i _ => by
      simp only [encUnary_apply, List.length_replicate]
      have hsub : ∀ c ∈ C.take i, c.coeffs.length ≤ lpEncLen C := fun c hc =>
        (lpNumVars_ge_length (List.mem_of_mem_take hc)).trans (lpNumVars_le_lpEncLen C)
      have hgen : ∀ (l : List LinearInequality) (acc : ℕ),
          acc ≤ lpEncLen C → (∀ c ∈ l, c.coeffs.length ≤ lpEncLen C) →
          l.foldl (fun a x => max a x.coeffs.length) acc ≤ lpEncLen C := by
        intro l
        induction l with
        | nil => intro acc h _; exact h
        | cons y ys ih =>
          intro acc hacc hall
          exact ih (max acc y.coeffs.length) (max_le hacc (hall y List.mem_cons_self))
            (fun c hc => hall c (List.mem_cons_of_mem _ hc))
      exact hgen (C.take i) 0 (Nat.zero_le _) hsub)
  exact hfold

attribute [local fun_prop] computableInPolyTime_lpNumVars

private theorem computableInPolyTime_lpExpE :
    ComputableInPolyTime (fun C => lpExpE (lpEncLen C)) LPFeasibility.encSystem encUnary := by
  dsimp only [lpExpE_eq]
  have hL := computableInPolyTime_lpEncLen
  exact unary_mul' (unary_add' (unary_mul' (.const 3) hL) (.const 3)) (unary_mul' (.const 6) hL)

private theorem computableInPolyTime_lpNumIters :
    ComputableInPolyTime (fun C => lpNumIters (lpNumVars C) (lpEncLen C))
      LPFeasibility.encSystem encUnary := by
  dsimp only [lpNumIters_eq]
  have hn := computableInPolyTime_lpNumVars
  have hL := computableInPolyTime_lpEncLen
  have hE := computableInPolyTime_lpExpE
  exact unary_add'
    (unary_mul'
      (unary_mul' (unary_mul' (.const 4) hn) (unary_add' hn (.const 1)))
      (unary_add' (unary_add' (unary_mul' (.const 2) hE) (unary_mul' (.const 4) hL)) (.const 3)))
    (.const 1)

private theorem computableInPolyTime_lpPrecP :
    ComputableInPolyTime (fun C => lpPrecP (lpNumVars C) (lpEncLen C))
      LPFeasibility.encSystem encUnary := by
  dsimp only [lpPrecP_eq]
  have hN := computableInPolyTime_lpNumIters
  have hE := computableInPolyTime_lpExpE
  have hL := computableInPolyTime_lpEncLen
  exact unary_add'
    (unary_add' (unary_add' (unary_mul' (.const 4) hN) (unary_mul' (.const 2) hE))
      (unary_mul' (.const 8) hL))
    (.const 20)

private theorem computableInPolyTime_twoPow {f : List LinearInequality → ℕ}
    (hf : ComputableInPolyTime f LPFeasibility.encSystem encUnary) :
    ComputableInPolyTime (fun C => ((2 ^ f C : ℕ) : ℤ)) LPFeasibility.encSystem encIntBin :=
  (intBin_pow' (.const (2 : ℤ)) hf).of_enc_eq fun C => congrArg encIntBin (by push_cast; rfl)

private theorem computableInPolyTime_lpMakeParam :
    ComputableInPolyTime lpMakeParam LPFeasibility.encSystem encLPParam := by
  change ComputableInPolyTime (fun C => lpMakeParam C) LPFeasibility.encSystem encLPParam
  dsimp only [lpMakeParam_eq, lpDenom_eq, lpQeps_eq, lpRbox_eq]
  have hE := computableInPolyTime_lpExpE
  have hL := computableInPolyTime_lpEncLen
  refine id'.prod (computableInPolyTime_lpNumVars.prod
    ((computableInPolyTime_twoPow computableInPolyTime_lpPrecP).prod
      ((computableInPolyTime_twoPow (unary_add' (unary_add' hE hL) (.const 1))).prod
        (computableInPolyTime_twoPow (unary_add' hE (.const 1))))))

private theorem computableInPolyTime_lpEllipsoidInit :
    ComputableInPolyTime lpEllipsoidInit LPFeasibility.encSystem encLPState := by
  have hD := computableInPolyTime_twoPow computableInPolyTime_lpPrecP
  have hR0 := computableInPolyTime_twoPow (f := fun C => lpExpE (lpEncLen C) + lpEncLen C + 1)
    (unary_add' (unary_add' computableInPolyTime_lpExpE computableInPolyTime_lpEncLen) (.const 1))
  have hdiag : ComputableInPolyTime
      (fun C => ((lpDenom (lpNumVars C) (lpEncLen C) : ℕ) : ℤ) *
        ((lpR0 (lpEncLen C) : ℕ) : ℤ) * ((lpR0 (lpEncLen C) : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin := by
    dsimp only [lpDenom_eq, lpR0_eq]
    exact (hD.intBin_mul' hR0).intBin_mul' hR0
  have hc0 : ComputableInPolyTime (fun C => List.replicate (lpNumVars C) (0 : ℤ))
      LPFeasibility.encSystem (encList encIntBin) := by
    have hmap : ComputableInPolyTime
        (fun C => (List.range (lpNumVars C)).map (fun _ => (0 : ℤ)))
        LPFeasibility.encSystem (encList encIntBin) := by fun_prop
    refine hmap.of_enc_eq fun C => congrArg (encList encIntBin) ?_
    simp [List.map_const']
  have hM0 : ComputableInPolyTime
      (fun C => (List.range (lpNumVars C)).map fun i =>
        (List.range (lpNumVars C)).map fun j =>
          if i = j then
            ((lpDenom (lpNumVars C) (lpEncLen C) : ℕ) : ℤ) *
              ((lpR0 (lpEncLen C) : ℕ) : ℤ) * ((lpR0 (lpEncLen C) : ℕ) : ℤ)
          else 0)
      LPFeasibility.encSystem (encList (encList encIntBin)) := by
    refine mapWithInput (range.comp computableInPolyTime_lpNumVars) ?_
    refine mapWithInput (range.comp (computableInPolyTime_lpNumVars.comp (fst _ _))) ?_
    have heq : ComputableInPolyTime
        (fun p : (List LinearInequality × ℕ) × ℕ => decide (p.1.2 = p.2))
        (encPair (encPair LPFeasibility.encSystem encUnary) encUnary) encBool := by fun_prop
    have hite := heq.ite' (hdiag.comp ((fst _ _).comp (fst _ _))) (.const (0 : ℤ))
    refine hite.of_enc_eq fun p => congrArg encIntBin ?_
    by_cases h : p.1.2 = p.2 <;>
      simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Function.comp_apply]
  exact (ComputableInPolyTime.const false).prod (hc0.prod hM0)

private theorem computableInPolyTime_lpZeroRowsOk :
    ComputableInPolyTime lpZeroRowsOk LPFeasibility.encSystem encBool := by
  change ComputableInPolyTime (fun C => lpZeroRowsOk C) LPFeasibility.encSystem encBool
  dsimp only [lpZeroRowsOk_eq]
  refine allWithInput id' ?_
  have hzeros : ComputableInPolyTime
      (fun p : List LinearInequality × LinearInequality =>
        p.2.coeffs.all fun z => decide (z = 0))
      (encPair LPFeasibility.encSystem encLinearInequality) encBool := by
    refine allWithInput (by fun_prop) ?_
    fun_prop
  have hpos : ComputableInPolyTime
      (fun p : List LinearInequality × LinearInequality => decide (0 ≤ p.2.bound))
      (encPair LPFeasibility.encSystem encLinearInequality) encBool := by fun_prop
  exact bool_or' (bool_not.comp hzeros) hpos

private theorem computableInPolyTime_lpSeparate :
    ComputableInPolyTime (fun p : LPParam × List ℤ => lpSeparate p.1 p.2)
      (encPair encLPParam (encList encIntBin)) (encOption (encList encIntBin)) := by
  set encIn := encPair encLPParam (encList encIntBin)
  have hC : ComputableInPolyTime (fun p : LPParam × List ℤ => p.1.1) encIn
      LPFeasibility.encSystem := by fun_prop
  have hn : ComputableInPolyTime (fun p : LPParam × List ℤ => p.1.2.1) encIn encUnary := by fun_prop
  have hD : ComputableInPolyTime (fun p : LPParam × List ℤ => p.1.2.2.1) encIn encIntBin := by
    fun_prop
  have hQ : ComputableInPolyTime (fun p : LPParam × List ℤ => p.1.2.2.2.1) encIn encIntBin := by
    fun_prop
  have hR : ComputableInPolyTime (fun p : LPParam × List ℤ => p.1.2.2.2.2) encIn encIntBin := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : LPParam × List ℤ => p.2) encIn (encList encIntBin) := by
    fun_prop
  have hHi : ComputableInPolyTime
      (fun p : LPParam × List ℤ =>
        (List.range p.1.2.1).find? fun j => decide (p.1.2.2.1 * p.1.2.2.2.2 < p.2.getD j 0))
      encIn (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    fun_prop
  have hLo : ComputableInPolyTime
      (fun p : LPParam × List ℤ =>
        (List.range p.1.2.1).find? fun j => decide (p.2.getD j 0 < -(p.1.2.2.1 * p.1.2.2.2.2)))
      encIn (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    fun_prop
  have hViol : ComputableInPolyTime
      (fun p : LPParam × List ℤ =>
        p.1.1.find? fun c => decide (p.1.2.2.1 * (p.1.2.2.2.1 * c.bound + 1) <
          p.1.2.2.2.1 * ListMatrix.dotProduct p.1.2.1 c.coeffs p.2))
      encIn (encOption encLinearInequality) := by
    refine findWithInput hC ?_
    fun_prop
  have hunitPos : ComputableInPolyTime
      (fun q : (LPParam × List ℤ) × ℕ =>
        some ((List.range q.1.1.2.1).map fun k => if k = q.2 then (1 : ℤ) else 0))
      (encPair encIn encUnary) (encOption (encList encIntBin)) := by
    refine (optionSome _).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    have heq : ComputableInPolyTime
        (fun r : ((LPParam × List ℤ) × ℕ) × ℕ => decide (r.2 = r.1.2))
        (encPair (encPair encIn encUnary) encUnary) encBool := by fun_prop
    exact (heq.ite' (.const (1 : ℤ)) (.const (0 : ℤ))).of_enc_eq fun r =>
      congrArg encIntBin (by by_cases h : r.2 = r.1.2 <;> simp [h])
  have hunitNeg : ComputableInPolyTime
      (fun q : (LPParam × List ℤ) × ℕ =>
        some ((List.range q.1.1.2.1).map fun k => if k = q.2 then (-1 : ℤ) else 0))
      (encPair encIn encUnary) (encOption (encList encIntBin)) := by
    refine (optionSome _).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    have heq : ComputableInPolyTime
        (fun r : ((LPParam × List ℤ) × ℕ) × ℕ => decide (r.2 = r.1.2))
        (encPair (encPair encIn encUnary) encUnary) encBool := by fun_prop
    exact (heq.ite' (.const (-1 : ℤ)) (.const (0 : ℤ))).of_enc_eq fun r =>
      congrArg encIntBin (by by_cases h : r.2 = r.1.2 <;> simp [h])
  have hrowVec : ComputableInPolyTime
      (fun q : (LPParam × List ℤ) × LinearInequality =>
        some ((List.range q.1.1.2.1).map fun j => q.2.coeffs.getD j 0))
      (encPair encIn encLinearInequality) (encOption (encList encIntBin)) := by
    refine (optionSome _).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    fun_prop
  have h3 := optionElimWithInput
    (body := fun (p : LPParam × List ℤ) (c : LinearInequality) =>
      some ((List.range p.1.2.1).map fun j => c.coeffs.getD j 0))
    hViol (ComputableInPolyTime.const (none : Option (List ℤ))) hrowVec
  have h2 := optionElimWithInput
    (body := fun (p : LPParam × List ℤ) (j : ℕ) =>
      some ((List.range p.1.2.1).map fun k => if k = j then (-1 : ℤ) else 0))
    hLo h3 hunitNeg
  have h1 := optionElimWithInput
    (body := fun (p : LPParam × List ℤ) (j : ℕ) =>
      some ((List.range p.1.2.1).map fun k => if k = j then (1 : ℤ) else 0))
    hHi h2 hunitPos
  refine h1.of_enc_eq fun p => congrArg (encOption (encList encIntBin)) ?_
  dsimp only [lpSeparate_eq]
  cases (List.range p.1.2.1).find? (fun j => decide (p.1.2.2.1 * p.1.2.2.2.2 < p.2.getD j 0))
  · cases (List.range p.1.2.1).find? (fun j => decide (p.2.getD j 0 < -(p.1.2.2.1 * p.1.2.2.2.2)))
    · cases p.1.1.find? (fun c => decide (p.1.2.2.1 * (p.1.2.2.2.1 * c.bound + 1) <
          p.1.2.2.2.1 * ListMatrix.dotProduct p.1.2.1 c.coeffs p.2)) <;> rfl
    · rfl
  · rfl

private abbrev LPStepArg := (LPParam × LPState) × List ℤ

private abbrev encLPStepArg : LPStepArg ↪ List Bool :=
  encPair (encPair encLPParam encLPState) (encList encIntBin)

private def lpStepW (q : LPStepArg) : List ℤ :=
  (List.range q.1.1.2.1).map fun i => ListMatrix.dotProduct q.1.1.2.1 (q.1.2.2.2.getD i []) q.2

private def lpStepQ (q : LPStepArg) : ℤ :=
  ListMatrix.dotProduct q.1.1.2.1 q.2 (lpStepW q)

private def lpStepCden (q : LPStepArg) : ℕ :=
  (q.1.1.2.1 + 1) *
    Nat.sqrt ((lpStepQ q).natAbs * q.1.1.2.2.1.natAbs * q.1.1.2.2.1.natAbs * q.1.1.2.2.1.natAbs)

private def lpStepC (q : LPStepArg) : List ℤ :=
  let w_int := lpStepW q
  let c_den := lpStepCden q
  (List.range q.1.1.2.1).map fun j =>
    q.1.2.2.1.getD j 0 - intTruncDiv (w_int.getD j 0 * q.1.1.2.2.1 * q.1.1.2.2.1) c_den

private def lpStepM1 (q : LPStepArg) : List (List ℤ) :=
  [[intTruncDiv (13 * (q.1.2.2.2.getD 0 []).getD 0 0) 48]]

private def lpStepM2 (q : LPStepArg) : List (List ℤ) :=
  let n := q.1.1.2.1
  let w_int := lpStepW q
  let q_int := lpStepQ q
  let coeff : ℤ := (6 * (n : ℤ) * ((n : ℤ) + 1) + 1) * (n : ℤ)
  let m_den : ℕ := 6 * (n + 1) * (n + 1) * (n * n - 1) * q_int.natAbs
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      intTruncDiv
        (coeff * (((n : ℤ) + 1) * q_int * (q.1.2.2.2.getD i []).getD j 0 -
          2 * w_int.getD i 0 * w_int.getD j 0))
        m_den

private def lpStepBody (q : LPStepArg) : LPState :=
  (false, lpStepC q, if q.1.1.2.1 = 1 then lpStepM1 q else lpStepM2 q)

private theorem computableInPolyTime_lpStepW :
    ComputableInPolyTime lpStepW encLPStepArg (encList encIntBin) := by
  unfold lpStepW
  have hn : ComputableInPolyTime (fun q : LPStepArg => q.1.1.2.1) encLPStepArg encUnary := by
    fun_prop
  refine mapWithInput (range.comp hn) ?_
  fun_prop

private theorem computableInPolyTime_lpStepQ :
    ComputableInPolyTime lpStepQ encLPStepArg encIntBin :=
  lpListDotProduct_polyTime (by fun_prop) (by fun_prop) computableInPolyTime_lpStepW

private theorem computableInPolyTime_lpStepCden :
    ComputableInPolyTime lpStepCden encLPStepArg encNat := by
  unfold lpStepCden
  have hnBin : ComputableInPolyTime (fun q : LPStepArg => q.1.1.2.1) encLPStepArg encNat :=
    unary_to_binary.comp (by fun_prop)
  have hDn : ComputableInPolyTime (fun q : LPStepArg => q.1.1.2.2.1.natAbs) encLPStepArg encNat :=
    intBin_natAbs.comp (by fun_prop)
  have hqAbs : ComputableInPolyTime (fun q : LPStepArg => (lpStepQ q).natAbs) encLPStepArg encNat :=
    intBin_natAbs.comp computableInPolyTime_lpStepQ
  have hs := binary_sqrt' (binary_mul' (binary_mul' (binary_mul' hqAbs hDn) hDn) hDn)
  exact binary_mul' (binary_add' hnBin (.const 1)) hs

private theorem computableInPolyTime_lpStepC :
    ComputableInPolyTime lpStepC encLPStepArg (encList encIntBin) := by
  unfold lpStepC
  have hn : ComputableInPolyTime (fun q : LPStepArg => q.1.1.2.1) encLPStepArg encUnary := by
    fun_prop
  have hD : ComputableInPolyTime (fun q : LPStepArg => q.1.1.2.2.1) encLPStepArg encIntBin := by
    fun_prop
  have hc : ComputableInPolyTime (fun q : LPStepArg => q.1.2.2.1) encLPStepArg
      (encList encIntBin) := by fun_prop
  refine mapWithInput (range.comp hn) ?_
  have hfst := fst encLPStepArg encUnary
  have hsnd := snd encLPStepArg encUnary
  have hcj := (hc.comp hfst).listGetDWithInput hsnd (0 : ℤ)
  have hwj := (computableInPolyTime_lpStepW.comp hfst).listGetDWithInput hsnd (0 : ℤ)
  exact intBin_sub' hcj
    (lpIntTruncDiv_polyTime (intBin_mul' (intBin_mul' hwj (hD.comp hfst)) (hD.comp hfst))
      (computableInPolyTime_lpStepCden.comp hfst))

private theorem computableInPolyTime_lpStepM1 :
    ComputableInPolyTime lpStepM1 encLPStepArg (encList (encList encIntBin)) := by
  unfold lpStepM1
  have hM : ComputableInPolyTime (fun q : LPStepArg => q.1.2.2.2) encLPStepArg
      (encList (encList encIntBin)) := by fun_prop
  have hentry : ComputableInPolyTime
      (fun q : LPStepArg => intTruncDiv (13 * (q.1.2.2.2.getD 0 []).getD 0 0) 48)
      encLPStepArg encIntBin :=
    lpIntTruncDiv_polyTime
      (intBin_mul' (.const 13)
        ((hM.listGetDWithInput (.const 0) ([] : List ℤ)).listGetDWithInput (.const 0) (0 : ℤ)))
      (.const 48)
  have hinner := (ComputableInPolyTime.cons encIntBin).comp
    (hentry.prod (ComputableInPolyTime.const ([] : List ℤ)))
  exact (ComputableInPolyTime.cons (encList encIntBin)).comp
    (hinner.prod (ComputableInPolyTime.const ([] : List (List ℤ))))

private theorem computableInPolyTime_lpStepM2 :
    ComputableInPolyTime lpStepM2 encLPStepArg (encList (encList encIntBin)) := by
  unfold lpStepM2
  have hn : ComputableInPolyTime (fun q : LPStepArg => q.1.1.2.1) encLPStepArg encUnary := by
    fun_prop
  have hnBin : ComputableInPolyTime (fun q : LPStepArg => q.1.1.2.1) encLPStepArg encNat :=
    unary_to_binary.comp hn
  have hnZ : ComputableInPolyTime (fun q : LPStepArg => (q.1.1.2.1 : ℤ)) encLPStepArg encIntBin :=
    intBin_natCast_unary.comp hn
  have hM : ComputableInPolyTime (fun q : LPStepArg => q.1.2.2.2) encLPStepArg
      (encList (encList encIntBin)) := by fun_prop
  have hq := computableInPolyTime_lpStepQ
  have hw := computableInPolyTime_lpStepW
  have hcoeff : ComputableInPolyTime
      (fun q : LPStepArg =>
        (6 * (q.1.1.2.1 : ℤ) * ((q.1.1.2.1 : ℤ) + 1) + 1) * (q.1.1.2.1 : ℤ))
      encLPStepArg encIntBin :=
    intBin_mul'
      (intBin_add' (intBin_mul' (intBin_mul' (.const 6) hnZ) (intBin_add' hnZ (.const 1)))
        (.const 1))
      hnZ
  have hmden : ComputableInPolyTime
      (fun q : LPStepArg =>
        6 * (q.1.1.2.1 + 1) * (q.1.1.2.1 + 1) * (q.1.1.2.1 * q.1.1.2.1 - 1) * (lpStepQ q).natAbs)
      encLPStepArg encNat :=
    binary_mul'
      (binary_mul'
        (binary_mul' (binary_mul' (.const 6) (binary_add' hnBin (.const 1)))
          (binary_add' hnBin (.const 1)))
        (binary_sub' (binary_mul' hnBin hnBin) (.const 1)))
      (intBin_natAbs.comp hq)
  refine mapWithInput (range.comp hn) ?_
  refine mapWithInput (range.comp (hn.comp (fst _ _))) ?_
  have hq0 := (fst encLPStepArg encUnary).comp (fst (encPair encLPStepArg encUnary) encUnary)
  have hi0 := (snd encLPStepArg encUnary).comp (fst (encPair encLPStepArg encUnary) encUnary)
  have hj0 := snd (encPair encLPStepArg encUnary) encUnary
  have hMij :=
    ((hM.comp hq0).listGetDWithInput hi0 ([] : List ℤ)).listGetDWithInput hj0 (0 : ℤ)
  have hwi := (hw.comp hq0).listGetDWithInput hi0 (0 : ℤ)
  have hwj := (hw.comp hq0).listGetDWithInput hj0 (0 : ℤ)
  have hnum := intBin_mul' (hcoeff.comp hq0)
    (intBin_sub'
      (intBin_mul' (intBin_mul' (intBin_add' (hnZ.comp hq0) (.const 1)) (hq.comp hq0)) hMij)
      (intBin_mul' (intBin_mul' (.const 2) hwi) hwj))
  exact lpIntTruncDiv_polyTime hnum (hmden.comp hq0)

private theorem computableInPolyTime_lpStepBody :
    ComputableInPolyTime lpStepBody encLPStepArg encLPState := by
  unfold lpStepBody
  have hnEq1 : ComputableInPolyTime (fun q : LPStepArg => decide (q.1.1.2.1 = 1))
      encLPStepArg encBool := by fun_prop
  have hM' : ComputableInPolyTime
      (fun q : LPStepArg => if q.1.1.2.1 = 1 then lpStepM1 q else lpStepM2 q)
      encLPStepArg (encList (encList encIntBin)) :=
    (hnEq1.ite' computableInPolyTime_lpStepM1 computableInPolyTime_lpStepM2).of_enc_eq
      fun q => congrArg (encList (encList encIntBin)) (by
        by_cases h : q.1.1.2.1 = 1 <;>
          simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true])
  exact (ComputableInPolyTime.const false).prod (computableInPolyTime_lpStepC.prod hM')

private theorem computableInPolyTime_lpEllipsoidStep :
    ComputableInPolyTime (fun p : LPParam × LPState => lpEllipsoidStep p.1 p.2)
      (encPair encLPParam encLPState) encLPState := by
  set encIn := encPair encLPParam encLPState
  have hsep : ComputableInPolyTime (fun p : LPParam × LPState => lpSeparate p.1 p.2.2.1)
      encIn (encOption (encList encIntBin)) :=
    computableInPolyTime_lpSeparate.comp ((fst _ _).prod (by fun_prop))
  have hnone : ComputableInPolyTime
      (fun p : LPParam × LPState => (true, p.2.2.1, p.2.2.2)) encIn encLPState :=
    (ComputableInPolyTime.const true).prod
      ((by fun_prop : ComputableInPolyTime (fun p : LPParam × LPState => p.2.2.1)
        encIn (encList encIntBin)).prod (by fun_prop))
  have helim := optionElimWithInput (body := fun p a => lpStepBody (p, a))
    hsep hnone computableInPolyTime_lpStepBody
  have hguard := ((fst encBool _).comp (snd encLPParam encLPState)).ite' (snd _ _) helim
  refine hguard.of_enc_eq fun p => congrArg encLPState ?_
  dsimp only [lpEllipsoidStep_eq]
  cases h1 : p.2.1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    cases lpSeparate p.1 p.2.2.1 with
    | none => rfl
    | some a =>
      simp only [Option.elim_some]
      rfl
  · simp only [h1, ↓reduceIte, Function.comp_apply]

/-! ## Polynomial Bit-Size Bound on All Reachable States -/

private lemma nat_size_le_of_lt_two_pow {m k : ℕ} (h : m < 2 ^ k) : m.size ≤ k :=
  Nat.size_le.mpr h

private lemma lpState_size_bound (C : List LinearInequality) :
    let L := lpEncLen C
    let B := 10 * (L + 1) ^ 2 * (5 * (4 * L * (L + 1) * (2 * lpExpE L + 4 * L + 3) + 1) +
      4 * lpExpE L + 12 * L + 30) + 50
    ∀ i ≤ (if C.isEmpty || !lpZeroRowsOk C || decide (lpNumVars C = 0) then 0
        else lpNumIters (lpNumVars C) (lpEncLen C)),
      (encLPState ((lpEllipsoidStep (lpMakeParam C))^[i] (lpEllipsoidInit C))).length ≤ B := by
  intro L B i hi
  set n := lpNumVars C
  have hnL : n ≤ L := lpNumVars_le_lpEncLen C
  have hE_eq : lpExpE L = lpExpE L := rfl
  set Nmax : ℕ := 4 * L * (L + 1) * (2 * lpExpE L + 4 * L + 3) + 1
  have hN_le : lpNumIters n L ≤ Nmax := by
    dsimp only [lpNumIters_eq]
    dsimp only [Nmax]
    have h1 : 4 * n * (n + 1) ≤ 4 * L * (L + 1) := by nlinarith
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1
  set Mbits : ℕ := 5 * Nmax + 4 * lpExpE L + 12 * L + 30
  have hbound_of_entries : ∀ st : LPState,
      st.2.1.length = n → st.2.2.length = n → (∀ r < n, (st.2.2.getD r []).length = n) →
      (∀ z ∈ st.2.1, (encIntBin z).length ≤ Mbits - 2) →
      (∀ row ∈ st.2.2, ∀ z ∈ row, (encIntBin z).length ≤ Mbits - 2) →
      (encLPState st).length ≤ B := by
    intro st hlc hlM hlr hcb hMb
    have hMbits2 : 2 ≤ Mbits := by omega
    have hc_len : (encList encIntBin st.2.1).length ≤ n * (2 * Mbits + 1) + 1 := by
      have h1 := length_encList_le encIntBin st.2.1 (b := Mbits - 2) hcb
      rw [hlc] at h1
      have h2 : n * (2 * (Mbits - 2) + 1) ≤ n * (2 * Mbits + 1) :=
        Nat.mul_le_mul_left n (by omega)
      omega
    have hM_len : (encList (encList encIntBin) st.2.2).length ≤
        n * (2 * (n * (2 * Mbits + 1) + 1) + 1) + 1 := by
      have hrow_len : ∀ row ∈ st.2.2,
          (encList encIntBin row).length ≤ n * (2 * Mbits + 1) + 1 := by
        intro row hrow
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrow
        have hlen_r : st.2.2[r].length = n := by
          have := hlr r (by omega)
          rwa [List.getD_eq_getElem _ _ hr] at this
        have h1 := length_encList_le encIntBin st.2.2[r] (b := Mbits - 2) (hMb _ hrow)
        rw [hlen_r] at h1
        have h2 : n * (2 * (Mbits - 2) + 1) ≤ n * (2 * Mbits + 1) :=
          Nat.mul_le_mul_left n (by omega)
        omega
      have h2 := length_encList_le (encList encIntBin) st.2.2
        (b := n * (2 * Mbits + 1) + 1) hrow_len
      rw [hlM] at h2
      omega
    simp only [encLPState, length_encPair, encBool_apply, List.length_singleton]
    have h1 : (encList encIntBin st.2.1).length ≤ L * (2 * Mbits + 1) + 1 := by
      have : n * (2 * Mbits + 1) ≤ L * (2 * Mbits + 1) := Nat.mul_le_mul_right _ hnL
      omega
    have h2 : (encList (encList encIntBin) st.2.2).length ≤
        L * (2 * (L * (2 * Mbits + 1) + 1) + 1) + 1 := by
      have hsub1 : 2 * (n * (2 * Mbits + 1) + 1) + 1 ≤ 2 * (L * (2 * Mbits + 1) + 1) + 1 := by
        have : n * (2 * Mbits + 1) ≤ L * (2 * Mbits + 1) := Nat.mul_le_mul_right _ hnL
        omega
      have : n * (2 * (n * (2 * Mbits + 1) + 1) + 1) ≤
          L * (2 * (L * (2 * Mbits + 1) + 1) + 1) := Nat.mul_le_mul hnL hsub1
      omega
    have hB_ge : 2 * 1 + 1 + (2 * (L * (2 * Mbits + 1) + 1) + 1 +
        (L * (2 * (L * (2 * Mbits + 1) + 1) + 1) + 1)) ≤ B := by
      have hB_eq : B = 10 * (L + 1) ^ 2 * Mbits + 50 := rfl
      rw [hB_eq]
      have hM30 : 30 ≤ Mbits := by dsimp only [Mbits]; omega
      have h1' : 2 * L ^ 2 ≤ 2 * L ^ 2 * Mbits := Nat.le_mul_of_pos_right _ (by omega)
      have h2' : 5 * L ≤ 5 * L * Mbits := Nat.le_mul_of_pos_right _ (by omega)
      have h3' : 6 * L ^ 2 * Mbits + 9 * L * Mbits ≤ 10 * (L + 1) ^ 2 * Mbits := by
        have : (6 * L ^ 2 + 9 * L) * Mbits ≤ (10 * (L + 1) ^ 2) * Mbits :=
          Nat.mul_le_mul_right Mbits (by nlinarith)
        linarith
      linarith
    omega
  by_cases hskip : (C.isEmpty || !lpZeroRowsOk C || decide (n = 0)) = true
  · simp only [hskip, ↓reduceIte] at hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simp only [Function.iterate_zero, id_eq]
    dsimp only [lpEllipsoidInit_eq]
    refine hbound_of_entries _ (by simp only [List.length_replicate]; rfl)
      (by simp only [List.length_map, List.length_range]; rfl) (fun r hr => by
      have hlen : r < ((List.range n).map fun i => (List.range n).map fun j =>
          if i = j then ((lpDenom n L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ)
          else 0).length := by
        simp only [List.length_map, List.length_range]; exact hr
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_map]
      simp only [List.length_map, List.length_range]) ?_ ?_
    · intro z hz
      have hz0 : z = 0 := List.eq_of_mem_replicate hz
      subst hz0; simp; omega
    · intro row hrow z hz
      rw [List.mem_map] at hrow
      obtain ⟨r, _, rfl⟩ := hrow
      rw [List.mem_map] at hz
      obtain ⟨c, _, rfl⟩ := hz
      split_ifs
      · rw [length_encIntBin]
        set val : ℕ := lpDenom n L * lpR0 L * lpR0 L
        have hnat : (((lpDenom n L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ)).natAbs =
            val := by
          dsimp only [val]
          have : (((lpDenom n L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ) * ((lpR0 L : ℕ) : ℤ)) =
              ((lpDenom n L * lpR0 L * lpR0 L : ℕ) : ℤ) := by push_cast; rfl
          rw [this, Int.natAbs_natCast]
        rw [hnat]
        have hlt : val < 2 ^ (lpPrecP n L + 2 * lpExpE L + 2 * L + 3) := by
          dsimp only [val, lpDenom_eq, lpR0_eq]
          rw [← pow_add, ← pow_add]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hsz := nat_size_le_of_lt_two_pow hlt
        have hP_le : lpPrecP n L ≤ 4 * Nmax + 2 * lpExpE L + 8 * L + 20 := by
          dsimp only [lpPrecP_eq]; omega
        omega
      · simp; omega
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hi
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hskip
    obtain ⟨⟨_, hok⟩, hn0⟩ := hskip
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hinv := lpEllipsoidIter_inv hok hn1 i hi
    rcases hinv with ⟨hlc, hlM, hlr, _, hcbd, hMbd, _, _⟩
    set st := (lpEllipsoidStep (lpMakeParam C))^[i] (lpEllipsoidInit C)
    set D : ℤ := ((lpDenom n L : ℕ) : ℤ)
    have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp only [D, lpDenom_eq]; positivity
    refine hbound_of_entries st hlc hlM hlr ?_ ?_
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hjn : j < n := by omega
      have h1 := hcbd ⟨j, hjn⟩
      dsimp only [lpStateCenter_eq] at h1
      rw [List.getD_eq_getElem _ _ hj, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos] at h1
      have hpow_le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ lpNumIters n L :=
        pow_le_pow_right₀ (by norm_num) hi
      have hnat_lt : st.2.1[j].natAbs < 2 ^ (lpPrecP n L + lpExpE L + L + lpNumIters n L + 3) := by
        have hR : (st.2.1[j].natAbs : ℝ) <
            ((2 ^ (lpPrecP n L + lpExpE L + L + lpNumIters n L + 3) : ℕ) : ℝ) := by
          have habs : (st.2.1[j].natAbs : ℝ) = |(st.2.1[j] : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact (Int.cast_natCast _).symm
          rw [habs]
          have hbound_R : 2 * ((lpR0 L : ℕ) : ℝ) * (2 : ℝ) ^ i * (D : ℝ) ≤
              2 * ((lpR0 L : ℕ) : ℝ) * (2 : ℝ) ^ lpNumIters n L * (D : ℝ) := by
            gcongr
          have hpow_eq : 2 * ((lpR0 L : ℕ) : ℝ) * (2 : ℝ) ^ lpNumIters n L * (D : ℝ) =
              (2 : ℝ) ^ (lpPrecP n L + lpExpE L + L + lpNumIters n L + 2) := by
            dsimp only [D, lpDenom_eq, lpR0_eq]
            push_cast
            rw [← pow_succ', ← pow_add, ← pow_add]
            congr 1; omega
          have hlt2 : (2 : ℝ) ^ (lpPrecP n L + lpExpE L + L + lpNumIters n L + 2) <
              (2 : ℝ) ^ (lpPrecP n L + lpExpE L + L + lpNumIters n L + 3) := by
            exact pow_lt_pow_right₀ (by norm_num) (by omega)
          push_cast
          linarith
        exact_mod_cast hR
      rw [length_encIntBin]
      have hsz := nat_size_le_of_lt_two_pow hnat_lt
      have hP_le : lpPrecP n L ≤ 4 * Nmax + 2 * lpExpE L + 8 * L + 20 := by
        dsimp only [lpPrecP_eq]; omega
      omega
    · intro row hrow z hz
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrow
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hz
      have hrn : r < n := by omega
      have hcn : c < n := by
        have := hlr r hrn
        rw [List.getD_eq_getElem _ _ hr] at this
        omega
      have h1 := hMbd ⟨r, hrn⟩ ⟨c, hcn⟩
      dsimp only [lpStateMat_eq] at h1
      simp only [Matrix.of_apply] at h1
      rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc, abs_div, abs_of_pos hDpos,
        div_le_iff₀ hDpos] at h1
      have hpow_le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ lpNumIters n L :=
        pow_le_pow_right₀ (by norm_num) hi
      have hnat_lt : st.2.2[r][c].natAbs <
          2 ^ (lpPrecP n L + 2 * lpExpE L + 2 * L + lpNumIters n L + 3) := by
        have hR : (st.2.2[r][c].natAbs : ℝ) <
            ((2 ^ (lpPrecP n L + 2 * lpExpE L + 2 * L + lpNumIters n L + 3) : ℕ) : ℝ) := by
          have habs : (st.2.2[r][c].natAbs : ℝ) = |(st.2.2[r][c] : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact (Int.cast_natCast _).symm
          rw [habs]
          have hbound_R : ((lpR0 L : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ i * (D : ℝ) ≤
              ((lpR0 L : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ lpNumIters n L * (D : ℝ) := by
            gcongr
          have hpow_eq : ((lpR0 L : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ lpNumIters n L * (D : ℝ) =
              (2 : ℝ) ^ (lpPrecP n L + 2 * lpExpE L + 2 * L + lpNumIters n L + 2) := by
            dsimp only [D, lpDenom_eq, lpR0_eq]
            push_cast
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1; omega
          have hlt2 : (2 : ℝ) ^ (lpPrecP n L + 2 * lpExpE L + 2 * L + lpNumIters n L + 2) <
              (2 : ℝ) ^ (lpPrecP n L + 2 * lpExpE L + 2 * L + lpNumIters n L + 3) := by
            exact pow_lt_pow_right₀ (by norm_num) (by omega)
          push_cast
          linarith
        exact_mod_cast hR
      rw [length_encIntBin]
      have hsz := nat_size_le_of_lt_two_pow hnat_lt
      have hP_le : lpPrecP n L ≤ 4 * Nmax + 2 * lpExpE L + 8 * L + 20 := by
        dsimp only [lpPrecP_eq]; omega
      omega

/-! ## Polynomial-Time Decidability of `LPFeasibility` -/

private theorem computableInPolyTime_lpEllipsoidDecide :
    ComputableInPolyTime lpEllipsoidDecide LPFeasibility.encSystem encBool := by
  have hskip : ComputableInPolyTime
      (fun C : List LinearInequality => C.isEmpty || !lpZeroRowsOk C || decide (lpNumVars C = 0))
      LPFeasibility.encSystem encBool := by
    refine bool_or' (bool_or' ?_ (bool_not.comp computableInPolyTime_lpZeroRowsOk)) ?_
    · exact (listIsEmpty' encLinearInequality).comp id'
    · fun_prop
  have hcount : ComputableInPolyTime
      (fun C : List LinearInequality =>
        if C.isEmpty || !lpZeroRowsOk C || decide (lpNumVars C = 0) then 0
        else lpNumIters (lpNumVars C) (lpEncLen C))
      LPFeasibility.encSystem encUnary :=
    hskip.ite' (.const 0) computableInPolyTime_lpNumIters
  let Bfn : ℕ → ℕ := fun L =>
    10 * (L + 1) ^ 2 * (5 * (4 * L * (L + 1) * (2 * lpExpE L + 4 * L + 3) + 1) +
      4 * lpExpE L + 12 * L + 30) + 50
  have hB : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
      (fun C => Bfn (lpEncLen C)) := by
    refine PolyBounded.of_forall_le 10000 6 fun C => ?_
    set L := lpEncLen C
    change Bfn L ≤ 10000 * (L + 1) ^ 6
    dsimp only [Bfn, lpExpE_eq]
    have hE : (3 * L + 3) * (6 * L) ≤ 18 * (L + 1) ^ 2 := by nlinarith
    have h1 : 2 * ((3 * L + 3) * (6 * L)) + 4 * L + 3 ≤ 40 * (L + 1) ^ 2 := by nlinarith
    have h2 : 4 * L * (L + 1) ≤ 4 * (L + 1) ^ 2 := by nlinarith
    have h3 : 4 * L * (L + 1) * (2 * ((3 * L + 3) * (6 * L)) + 4 * L + 3) ≤
        4 * (L + 1) ^ 2 * (40 * (L + 1) ^ 2) := Nat.mul_le_mul h2 h1
    have h4 : 4 * (L + 1) ^ 2 * (40 * (L + 1) ^ 2) = 160 * (L + 1) ^ 4 := by ring
    have h5 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := by
      have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h6 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h7 : L ≤ (L + 1) ^ 4 := by nlinarith
    have hmid : 5 * (4 * L * (L + 1) * (2 * ((3 * L + 3) * (6 * L)) + 4 * L + 3) + 1) +
        4 * ((3 * L + 3) * (6 * L)) + 12 * L + 30 ≤ 950 * (L + 1) ^ 4 := by omega
    have hmul : 10 * (L + 1) ^ 2 *
        (5 * (4 * L * (L + 1) * (2 * ((3 * L + 3) * (6 * L)) + 4 * L + 3) + 1) +
          4 * ((3 * L + 3) * (6 * L)) + 12 * L + 30) ≤
        10 * (L + 1) ^ 2 * (950 * (L + 1) ^ 4) := Nat.mul_le_mul_left _ hmid
    have h8 : 10 * (L + 1) ^ 2 * (950 * (L + 1) ^ 4) = 9500 * (L + 1) ^ 6 := by ring
    have h9 : 1 ≤ (L + 1) ^ 6 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have hloop := ComputableInPolyTime.iterateWith
    computableInPolyTime_lpMakeParam hcount computableInPolyTime_lpEllipsoidInit
    computableInPolyTime_lpEllipsoidStep hB (fun C => lpState_size_bound C)
  have hflag : ComputableInPolyTime
      (fun C => ((lpEllipsoidStep (lpMakeParam C))^[
        if C.isEmpty || !lpZeroRowsOk C || decide (lpNumVars C = 0) then 0
        else lpNumIters (lpNumVars C) (lpEncLen C)] (lpEllipsoidInit C)).1)
      LPFeasibility.encSystem encBool :=
    (fst encBool _).comp hloop
  have hemp : ComputableInPolyTime (fun C : List LinearInequality => C.isEmpty)
      LPFeasibility.encSystem encBool := (listIsEmpty' encLinearInequality).comp id'
  have hn0 : ComputableInPolyTime (fun C : List LinearInequality => decide (lpNumVars C = 0))
      LPFeasibility.encSystem encBool := by fun_prop
  have hfull := hemp.ite' (.const true)
    ((bool_not.comp computableInPolyTime_lpZeroRowsOk).ite' (.const false)
      (hn0.ite' (.const true) hflag))
  refine hfull.of_enc_eq fun C => congrArg encBool ?_
  dsimp only [lpEllipsoidDecide_eq]
  by_cases h1 : C.isEmpty = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : lpZeroRowsOk C = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      by_cases h3 : lpNumVars C = 0
      · simp only [h3, decide_true, ↓reduceIte]
      · simp only [h3, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    · have h2f : lpZeroRowsOk C = false := Bool.eq_false_iff.mpr h2
      simp [h2f]

/-- **Khachiyan's Theorem (`LPFeasibility ∈ P`)**: Rational linear-programming feasibility over
signed-binary integer systems is decidable in deterministic polynomial time. -/
public theorem lpFeasibility_mem_P : LPFeasibility ∈ P LPFeasibility.encSystem :=
  mem_P.mpr ⟨lpEllipsoidDecide, computableInPolyTime_lpEllipsoidDecide,
    fun C => (lpEllipsoidDecide_eq_true_iff C).symm⟩

end Papers.arxiv_2403_02198
