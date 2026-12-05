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

public import Papers.arxiv_2409_03681.LenstraKannanCore
public import CslibFrontier.Algorithms.Recursion.StackScheme
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stack-Recursion Scheme and Lattice Helper Lemmas for Lenstra–Kannan Integer Programming

Defines Kannan's (1987) explicit `Cslib.Algorithms.StackRecursion.Scheme` (`lkScheme`), clocked
feasibility and binary-search optimization entrypoints (`lenstraFeas`, `lenstraOpt`,
`lenstraOptIneq`), the depth-independent invariant `lkInvariant`, and the lattice helper bounds
(`decodeMixedRadix_babai`, `childBasis_spec`, `kannan_branch_count_le`, `lk_tree_recurrence`,
`lkRoot_valid`) used in `LenstraKannan.lean`.

## Main definitions

* `Papers.arxiv_2409_03681.LKNode`, `Papers.arxiv_2409_03681.LKAcc`
* `Papers.arxiv_2409_03681.lkHkzInputOf`, `Papers.arxiv_2409_03681.lkScheme`,
  `Papers.arxiv_2409_03681.lkFuel`, `Papers.arxiv_2409_03681.lkRoot`
* `Papers.arxiv_2409_03681.lenstraFeas`, `Papers.arxiv_2409_03681.lenstraOptStep`,
  `Papers.arxiv_2409_03681.lenstraOpt`, `Papers.arxiv_2409_03681.lenstraOptIneq`
* `Papers.arxiv_2409_03681.IsValidSolveNode`, `Papers.arxiv_2409_03681.lkInvariant`

## Main results

* `Papers.arxiv_2409_03681.decodeMixedRadix_babai`
* `Papers.arxiv_2409_03681.childBasis_spec`
* `Papers.arxiv_2409_03681.kannan_branch_count_le`
* `Papers.arxiv_2409_03681.lk_tree_recurrence`
* `Papers.arxiv_2409_03681.lkRoot_valid`
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix InnerProductSpace Cslib.Algorithms.LatticeReduction
  Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open scoped BigOperators

section LKStackDefs

/-- Node of Kannan's (1987) recursive integer-programming feasibility tree:
- `kind = 0`: recursive feasibility call on `(prog, boxBound, origin, basis)`;
- `kind = 1`: HKZ basis-reduction leaf calling `hkzReduce basis.length basis.length basis`;
- `kind = 2`: pruned empty-box leaf returning `Sum.inr none`. -/
@[ext] structure LKNode where
  /-- Node kind: `0` = solve, `1` = HKZ leaf, `2` = empty-skip leaf. -/
  kind : ℕ
  /-- Box-bounded integer LP `P_box` (`n` variables). -/
  prog : IntLPIneq
  /-- Box coordinate bound `B_box` (`|x_j| ≤ B_box`). -/
  boxBound : ℕ
  /-- Current sublattice shift `x₀ ∈ ℤ^n`. -/
  origin : List ℤ
  /-- Current sublattice basis `B` (`d × n` rows) or HKZ input (`d' × d'` rows when `kind = 1`). -/
  basis : List (List ℤ)

/-- Stack-frame accumulator for an open `kind = 0` feasibility node in `lkScheme`. -/
@[ext] structure LKAcc where
  /-- Whether this node has finished (infeasible, dim 0, Babai hit, or child hit). -/
  done : Bool
  /-- Whether the HKZ reduction leaf child has already completed. -/
  hasHkz : Bool
  /-- HKZ-reduced `d' × d'` integer basis returned by child 0. -/
  hkzBasis : List (List ℤ)
  /-- Next Kannan branch index `0 ≤ nextIdx ≤ cnt`. -/
  nextIdx : ℕ
  /-- Feasible integer solution `x ∈ ℤ^n` found so far, if any. -/
  found : Option (List ℤ)

/-- The `d' × d'` integer lattice basis passed to child 0 (`hkzReduce`) by a solve node `x`. -/
@[expose] def lkHkzInputOf (x : LKNode) : List (List ℤ) :=
  let Py := restrictToSubLattice x.prog x.origin x.basis
  (affineHullReduce Py).elim [] fun res ↦
    scaledColBasis res.reduced.numCols (simplexRound res.reduced).linMap

/-- Characterization of `lkHkzInputOf x` in terms of `affineHullReduce`. -/
theorem lkHkzInputOf_eq (x : LKNode) :
    lkHkzInputOf x = (affineHullReduce (restrictToSubLattice x.prog x.origin x.basis)).elim []
      fun res ↦ scaledColBasis res.reduced.numCols (simplexRound res.reduced).linMap := rfl

/-- Explicit `StackRecursion.Scheme` for Kannan's (1987) `n ^ O(n)`-time, `poly(I)`-space
integer-programming feasibility solver (`thm:lenstra`, `main.tex:644-650`). -/
@[expose] def lkScheme : Scheme LKNode LKAcc (Sum (List (List ℤ)) (Option (List ℤ))) where
  isLeaf x := decide (x.kind ≠ 0) || decide (x.basis.length = 0)
  leaf x :=
    if decide (x.kind = 1) then
      Sum.inl (hkzReduce x.basis.length x.basis.length x.basis)
    else if decide (x.kind = 2) then
      Sum.inr none
    else
      Sum.inr (if checkIntLPFeas x.prog x.origin then some x.origin else none)
  start x :=
    let Py := restrictToSubLattice x.prog x.origin x.basis
    (affineHullReduce Py).elim
      { done := true, hasHkz := true, hkzBasis := [], nextIdx := 0, found := none }
      fun res ↦
        if decide (res.reduced.numCols = 0) then
          let xSol := liftSubLatticeVec x.prog.numCols x.origin x.basis res.origin
          { done := true, hasHkz := true, hkzBasis := [], nextIdx := 0, found := some xSol }
        else
          { done := false, hasHkz := false, hkzBasis := [], nextIdx := 0, found := none }
  next x a :=
    if a.done then none
    else
      let Py := restrictToSubLattice x.prog x.origin x.basis
      (affineHullReduce Py).elim none fun res ↦
        let d' := res.reduced.numCols
        let resSR := simplexRound res.reduced
        if !a.hasHkz then
          let L := scaledColBasis d' resSR.linMap
          some { kind := 1, prog := x.prog, boxBound := x.boxBound, origin := [], basis := L }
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
          else none
  absorb x a y :=
    if !a.hasHkz then
      let B_hkz := y.elim id (fun _ ↦ [])
      let Py := restrictToSubLattice x.prog x.origin x.basis
      (affineHullReduce Py).elim
        { done := true, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := none }
        fun res ↦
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
            { done := true, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := some xSol }
          else
            { done := false, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := none }
    else
      let optSol := y.elim (fun _ ↦ none) id
      optSol.elim
        { a with nextIdx := a.nextIdx + 1 }
        fun sol ↦ { a with done := true, found := some sol }
  finish _ a := Sum.inr a.found

/-- Projection formula for `lkScheme.isLeaf`. -/
theorem lkScheme_isLeaf (x : LKNode) :
    lkScheme.isLeaf x = (decide (x.kind ≠ 0) || decide (x.basis.length = 0)) := rfl

/-- Projection formula for `lkScheme.leaf`. -/
theorem lkScheme_leaf (x : LKNode) :
    lkScheme.leaf x =
      if decide (x.kind = 1) then Sum.inl (hkzReduce x.basis.length x.basis.length x.basis)
      else if decide (x.kind = 2) then Sum.inr none
      else Sum.inr (if checkIntLPFeas x.prog x.origin then some x.origin else none) := rfl

/-- Projection formula for `lkScheme.start`. -/
theorem lkScheme_start (x : LKNode) :
    lkScheme.start x =
      (affineHullReduce (restrictToSubLattice x.prog x.origin x.basis)).elim
        { done := true, hasHkz := true, hkzBasis := [], nextIdx := 0, found := none }
        fun res ↦
          if decide (res.reduced.numCols = 0) then
            { done := true, hasHkz := true, hkzBasis := [], nextIdx := 0,
              found := some (liftSubLatticeVec x.prog.numCols x.origin x.basis res.origin) }
          else
            { done := false, hasHkz := false, hkzBasis := [], nextIdx := 0, found := none } := rfl

/-- Projection formula for `lkScheme.next`. -/
theorem lkScheme_next (x : LKNode) (a : LKAcc) :
    lkScheme.next x a =
      if a.done then none
      else
        (affineHullReduce (restrictToSubLattice x.prog x.origin x.basis)).elim none fun res ↦
          let d' := res.reduced.numCols
          let resSR := simplexRound res.reduced
          if !a.hasHkz then
            some { kind := 1, prog := x.prog, boxBound := x.boxBound, origin := [],
                   basis := scaledColBasis d' resSR.linMap }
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
            if decide (a.nextIdx < sphereBoxCount rad) then
              let x₀' := liftSubLatticeVec x.prog.numCols x.origin x.basis res.origin
              let B' := liftSubLatticeBasis x.prog.numCols x.basis d' res.basis
              (lkChildSubLattice x.prog.numCols x.boxBound d' j₀ x₀' B' U mu tCoord rad
                  a.nextIdx).elim
                (some { kind := 2, prog := x.prog, boxBound := x.boxBound,
                        origin := [], basis := [] })
                fun p ↦
                  some { kind := 0, prog := x.prog, boxBound := x.boxBound,
                         origin := p.1, basis := p.2 }
            else none := rfl

/-- Projection formula for `lkScheme.absorb`. -/
theorem lkScheme_absorb (x : LKNode) (a : LKAcc) (y : Sum (List (List ℤ)) (Option (List ℤ))) :
    lkScheme.absorb x a y =
      if !a.hasHkz then
        let B_hkz := y.elim id (fun _ ↦ [])
        (affineHullReduce (restrictToSubLattice x.prog x.origin x.basis)).elim
          { done := true, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := none }
          fun res ↦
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
              { done := true, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := some xSol }
            else
              { done := false, hasHkz := true, hkzBasis := B_hkz, nextIdx := 0, found := none }
      else
        (y.elim (fun _ ↦ none) id).elim
          { a with nextIdx := a.nextIdx + 1 }
          fun sol ↦ { a with done := true, found := some sol } := rfl

/-- Projection formula for `lkScheme.finish`. -/
theorem lkScheme_finish (x : LKNode) (a : LKAcc) :
    lkScheme.finish x a = Sum.inr a.found := rfl

/-- Tree-size fuel bound `2 * (64 * (n + 1) ^ 4) ^ n + 1` for clocked evaluation of `lkScheme`. -/
@[expose] def lkFuel (n : ℕ) : ℕ :=
  2 * (64 * (n + 1) ^ 4) ^ n + 1

/-- Closed-form formula for `lkFuel`. -/
theorem lkFuel_eq (n : ℕ) : lkFuel n = 2 * (64 * (n + 1) ^ 4) ^ n + 1 := rfl

/-- Root node for `lkScheme` on an inequality-form integer LP `P : IntLPIneq`. -/
@[expose] def lkRoot (P : IntLPIneq) : LKNode :=
  let B_box := boxBoundOfLP P
  let P_box := addBoxBounds P B_box
  { kind := 0
    prog := P_box
    boxBound := B_box
    origin := List.replicate P.numCols 0
    basis := identityIntMat P.numCols }

/-- Kannan's (1987) integer-programming feasibility solver returning `some x` (length `P.numCols`)
iff `P` has an integer solution. -/
@[expose] def lenstraFeas (P : IntLPIneq) : Option (List ℤ) :=
  (lkScheme.run (fun Q : IntLPIneq ↦ lkFuel Q.numCols) lkRoot P).elim none
    (fun y ↦ y.elim (fun _ ↦ none) id)

/-- Characterization of `lenstraFeas` via `lkScheme.run`. -/
theorem lenstraFeas_eq (P : IntLPIneq) :
    lenstraFeas P = (lkScheme.run (fun Q : IntLPIneq ↦ lkFuel Q.numCols) lkRoot P).elim none
      (fun y ↦ y.elim (fun _ ↦ none) id) := rfl

/-- One binary-search step maximizing `cᵀ x` over `P` using `lenstraFeas` as feasibility oracle. -/
@[expose] def lenstraOptStep (P : IntLPIneq) (c : List ℤ) (st : ℤ × ℤ × List ℤ) :
    ℤ × ℤ × List ℤ :=
  let lo := st.1
  let hi := st.2.1
  let best := st.2.2
  if decide (lo < hi) then
    let mid : ℤ := lo + (((hi - lo + 1).toNat / 2 : ℕ) : ℤ)
    (lenstraFeas (addObjLowerBound P c mid)).elim
      (lo, mid - 1, best)
      fun x' ↦ (mid, hi, x')
  else st

/-- Explicit transition formula for `lenstraOptStep`. -/
theorem lenstraOptStep_eq (P : IntLPIneq) (c : List ℤ) (st : ℤ × ℤ × List ℤ) :
    lenstraOptStep P c st =
      if decide (st.1 < st.2.1) then
        let mid : ℤ := st.1 + (((st.2.1 - st.1 + 1).toNat / 2 : ℕ) : ℤ)
        (lenstraFeas (addObjLowerBound P c mid)).elim (st.1, mid - 1, st.2.2)
          fun x' ↦ (mid, st.2.1, x')
      else st := rfl

/-- Kannan's (1987) integer-programming optimization algorithm solving
`max { cᵀ x : A x ≤ b, x ∈ ℤ^n }` (`thm:lenstra`, `main.tex:644-650`). Returns `some x` iff an
optimal integer solution exists (equivalently, `P` is feasible and bounded above), and `none`
otherwise. -/
@[expose] def lenstraOpt (P : IntLPIneq) (c : List ℤ) : Option (List ℤ) :=
  (lpOptimize P c).elim none fun xOptQ ↦
    (lenstraFeas P).elim none fun x0 ↦
      let lo0 : ℤ := intDotList P.numCols c x0
      let hi0 : ℤ := ratFloorInt (ratDotList P.numCols (c.map (Int.cast : ℤ → ℚ)) xOptQ)
      let rounds : ℕ := (hi0 - lo0).toNat.size + 1
      let finalSt := (IndexFold.run
        (fun q : ℕ × (ℤ × ℤ × List ℤ) ↦ lenstraOptStep P c q.2)
        rounds (lo0, hi0, x0)).2
      some finalSt.2.2

/-- Expansion of `lenstraOpt` in terms of `lpOptimize`, `lenstraFeas`, and `IndexFold.run`. -/
theorem lenstraOpt_eq (P : IntLPIneq) (c : List ℤ) :
    lenstraOpt P c =
      (lpOptimize P c).elim none fun xOptQ ↦
        (lenstraFeas P).elim none fun x0 ↦
          let lo0 : ℤ := intDotList P.numCols c x0
          let hi0 : ℤ := ratFloorInt (ratDotList P.numCols (c.map (Int.cast : ℤ → ℚ)) xOptQ)
          some ((IndexFold.run (fun q : ℕ × (ℤ × ℤ × List ℤ) ↦ lenstraOptStep P c q.2)
            ((hi0 - lo0).toNat.size + 1) (lo0, hi0, x0)).2.2.2) := rfl

/-- Optimization entrypoint directly on `IneqILPInput` (`Defs.lean`). -/
@[expose] def lenstraOptIneq (P : IneqILPInput) : IneqSolOutput :=
  lenstraOpt (ineqInputToLP P) P.obj

/-- Reduction of `lenstraOptIneq P` to `lenstraOpt (ineqInputToLP P) P.obj`. -/
theorem lenstraOptIneq_eq (P : IneqILPInput) :
    lenstraOptIneq P = lenstraOpt (ineqInputToLP P) P.obj := rfl

/-- Depth-independent validity predicate for `kind = 0` sublattice nodes in `lkScheme`. -/
@[expose] def IsValidSolveNode (P_orig : IntLPIneq) (x : LKNode) : Prop :=
  let B_box := boxBoundOfLP P_orig
  let n := P_orig.numCols
  x.kind = 0 ∧
  x.prog = addBoxBounds P_orig B_box ∧
  x.boxBound = B_box ∧
  x.origin.length = n ∧
  x.basis.length ≤ n ∧
  (∀ r ∈ x.basis, r.length = n) ∧
  LinearIndependent ℝ (realRowsOfList x.basis.length n x.basis) ∧
  (∀ k : Fin n, |x.origin.getD k.val 0| ≤ ((2 ^ n * (n * B_box + 1) : ℕ) : ℤ)) ∧
  (∀ (i : Fin x.basis.length) (k : Fin n),
    |intRowsOfList x.basis.length n x.basis i k| ≤
      ((2 ^ (n + 2) * (n + 1) * (B_box + 1) : ℕ) : ℤ))

/-- Depth-independent `StackRecursion.Invariant` for `lkScheme` on original LP `P_orig`. -/
@[expose] def lkInvariant (P_orig : IntLPIneq) :
    Invariant LKNode LKAcc (Sum (List (List ℤ)) (Option (List ℤ))) where
  node x :=
    IsValidSolveNode P_orig x ∨
    (x.kind = 1 ∧ x.prog = addBoxBounds P_orig (boxBoundOfLP P_orig) ∧
      x.boxBound = boxBoundOfLP P_orig ∧ x.origin = [] ∧
      ∃ xp : LKNode, IsValidSolveNode P_orig xp ∧ x.basis = lkHkzInputOf xp ∧
        LinearIndependent ℝ (realRowsOfList x.basis.length x.basis.length x.basis)) ∨
    (x.kind = 2 ∧ x.prog = addBoxBounds P_orig (boxBoundOfLP P_orig) ∧
      x.boxBound = boxBoundOfLP P_orig ∧ x.origin = [] ∧ x.basis = [])
  frame x a :=
    IsValidSolveNode P_orig x ∧
    (a.hkzBasis = [] ∨
      a.hkzBasis =
        hkzReduce (lkHkzInputOf x).length (lkHkzInputOf x).length (lkHkzInputOf x)) ∧
    a.nextIdx ≤ (16 * (P_orig.numCols + 1) ^ 4) ^ P_orig.numCols ∧
    a.found = none
  value y :=
    (∃ B_hkz, y = Sum.inl B_hkz ∧
      ∃ xp : LKNode, IsValidSolveNode P_orig xp ∧
        B_hkz =
          hkzReduce (lkHkzInputOf xp).length (lkHkzInputOf xp).length (lkHkzInputOf xp) ∧
        LinearIndependent ℝ
          (realRowsOfList (lkHkzInputOf xp).length (lkHkzInputOf xp).length
            (lkHkzInputOf xp))) ∨
    (∃ opt, y = Sum.inr opt ∧
      ∀ sol, opt = some sol →
        sol.length = P_orig.numCols ∧
        ∀ k : Fin P_orig.numCols, |sol.getD k.val 0| ≤ (boxBoundOfLP P_orig : ℤ))

end LKStackDefs

section LKMathHelpers

private lemma getD_map_range_lks {α : Type*} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma sum_map_range_rat_lks (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ t : Fin n, f t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Babai nearest-plane coordinate bound for `decodeMixedRadix d' 0 mu tCoord (replicate d' 0) 0`:
every Gram–Schmidt coordinate satisfies `|projCoordR b zBab s - tCoord[s]| ≤ 1/2`. -/
theorem decodeMixedRadix_babai {d' : ℕ}
    {b : Fin d' → EuclideanSpace ℝ (Fin d')}
    {mu : List (List ℚ)} {tCoord : List ℚ}
    (hmu : ∀ s r : Fin d',
      (((mu.getD s.val []).getD r.val 0 : ℚ) : ℝ) = gramSchmidtCoeff ℝ b s r) :
    let zBab := decodeMixedRadix d' 0 mu tCoord (List.replicate d' 0) 0
    zBab.length = d' ∧
    ∀ s : Fin d',
      |projCoordR b (fun u ↦ (zBab.getD u.val 0 : ℝ)) s - (tCoord.getD s.val 0 : ℝ)| ≤ 1 / 2 := by
  set rad := List.replicate d' 0
  set f := decodeMixedRadixStep d' 0 mu tCoord rad
  have hstep_inv : ∀ k : ℕ, k ≤ d' →
      let st := (List.range k).foldl f (0, List.replicate d' 0)
      st.1 = 0 ∧ st.2.length = d' ∧
      ∀ s : Fin d', d' - k ≤ s.val →
        |projCoordR b (fun u ↦ (st.2.getD u.val 0 : ℝ)) s - (tCoord.getD s.val 0 : ℝ)| ≤ 1 / 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, List.length_replicate, Nat.sub_zero]
      exact ⟨trivial, trivial, fun s hs ↦ absurd s.isLt (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hrem, hlen, hprev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl f (0, List.replicate d' 0)
      set s₀ : ℕ := d' - 1 - k
      have hs₀_lt : s₀ < d' := by omega
      have hrad0 : rad.getD (s₀ - 0) 0 = 0 := by
        dsimp only [rad]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      have hf_eq : f st k =
          (0, st.2.set s₀ (ratRound (tCoord.getD s₀ 0 -
            ratListSum ((List.range d').map fun u ↦
              if decide (s₀ < u) then
                ((mu.getD u []).getD s₀ 0) * ((st.2.getD u 0 : ℤ) : ℚ)
              else 0)))) := by
        dsimp only [f]
        rw [decodeMixedRadixStep_eq]
        change (st.1 / (2 * rad.getD (s₀ - 0) 0 + 1),
          st.2.set s₀ (ratRound (tCoord.getD s₀ 0 - _) +
            ((st.1 % (2 * rad.getD (s₀ - 0) 0 + 1) : ℕ) : ℤ) -
            (rad.getD (s₀ - 0) 0 : ℤ))) = _
        rw [hrem, hrad0]; simp [s₀]
      rw [hf_eq]
      set c₀ : ℚ := tCoord.getD s₀ 0 -
        ratListSum ((List.range d').map fun u ↦
          if decide (s₀ < u) then
            ((mu.getD u []).getD s₀ 0) * ((st.2.getD u 0 : ℤ) : ℚ)
          else 0)
      set z' := st.2.set s₀ (ratRound c₀)
      have hz'_len : z'.length = d' := by simp [z', hlen]
      have hz'_gt : ∀ u : Fin d', s₀ < u.val → z'.getD u.val 0 = st.2.getD u.val 0 := by
        intro u hu
        dsimp only [z']
        rw [List.getD_eq_getElem _ _ (by simp [hlen, u.isLt]),
          List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ _ (by omega)]
      refine ⟨rfl, hz'_len, fun s hs ↦ ?_⟩
      by_cases hss₀ : s.val = s₀
      · have hz'_self : z'.getD s.val 0 = ratRound c₀ := by
          rw [List.getD_eq_getElem z' 0 (by omega)]
          have h1 : z'[s.val]'(by omega) = z'[s₀]'(by omega) := by congr 1
          rw [h1]
          simp [z']
        have hproj_eq : projCoordR b (fun u ↦ (z'.getD u.val 0 : ℝ)) s -
            (tCoord.getD s.val 0 : ℝ) = (ratRound c₀ : ℝ) - (c₀ : ℝ) := by
          rw [projCoordR_eq_add_sum, hz'_self]
          have hc₀R : (c₀ : ℝ) = (tCoord.getD s.val 0 : ℝ) -
              ∑ u ∈ Finset.Ioi s, gramSchmidtCoeff ℝ b u s * (z'.getD u.val 0 : ℝ) := by
            dsimp only [c₀]
            rw [Rat.cast_sub, ratListSum_eq_sum, sum_map_range_rat_lks, Rat.cast_sum, hss₀]
            congr 1
            have hfilt : ∑ u : Fin d',
                ((if decide (s₀ < u.val) then
                    (mu.getD u.val []).getD s₀ 0 * ((st.2.getD u.val 0 : ℤ) : ℚ)
                  else 0 : ℚ) : ℝ) =
                ∑ u ∈ Finset.univ.filter (fun u : Fin d' ↦ s₀ < u.val),
                  gramSchmidtCoeff ℝ b u s * (z'.getD u.val 0 : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : s₀ < u.val
              · simp only [hu, decide_true, ↓reduceIte, Rat.cast_mul, Rat.cast_intCast]
                rw [hz'_gt u hu, ← hss₀, hmu u s]
              · simp [hu]
            rw [hfilt]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def,
              hss₀]
          rw [hc₀R]; ring
        rw [hproj_eq, abs_sub_comm]
        exact abs_sub_ratRound_le c₀
      · have hs_gt : s₀ < s.val := by omega
        have hproj_same : projCoordR b (fun u ↦ (z'.getD u.val 0 : ℝ)) s =
            projCoordR b (fun u ↦ (st.2.getD u.val 0 : ℝ)) s := by
          rw [projCoordR_eq_add_sum, projCoordR_eq_add_sum, hz'_gt s hs_gt]
          congr 1
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu_gt : s₀ < u.val := lt_trans hs_gt (Fin.lt_def.mp (Finset.mem_Ioi.mp hu))
          rw [hz'_gt u hu_gt]
        rw [hproj_same]
        exact hprev s (by omega)
  have hfinal := hstep_inv d' le_rfl
  refine ⟨?_, fun s ↦ ?_⟩
  · simpa [decodeMixedRadix_eq, f, rad] using hfinal.2.1
  · have := hfinal.2.2 s (by omega)
    simpa [decodeMixedRadix_eq, f, rad] using this

/-- Shape, linear combination formula, and linear independence of the Kannan child sublattice
basis `Bc = (List.range j₀).map fun r ↦ combineIntRows d' n B' (U.getD r [])`. -/
theorem childBasis_spec {n d' j₀ : ℕ} (hj₀ : j₀ ≤ d')
    (B' U : List (List ℤ))
    (hB'len : B'.length = d')
    (hB'li : LinearIndependent ℝ (realRowsOfList d' n B'))
    (hUli : LinearIndependent ℝ (realRowsOfList d' d' U)) :
    let Bc := (List.range j₀).map fun r ↦ combineIntRows B'.length n B' (U.getD r [])
    Bc.length = j₀ ∧
    (∀ r ∈ Bc, r.length = n) ∧
    (∀ r : Fin j₀, intRowsOfList j₀ n Bc r =
      ∑ s : Fin d', intRowsOfList d' d' U ⟨r.val, by omega⟩ s • intRowsOfList d' n B' s) ∧
    LinearIndependent ℝ (realRowsOfList j₀ n Bc) := by
  intro Bc
  have hlen : Bc.length = j₀ := by simp [Bc]
  have hrlen : ∀ r ∈ Bc, r.length = n := by
    intro r hr
    simp only [Bc, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact (combineIntRows_spec B'.length n B' _).1
  have hrow : ∀ r : Fin j₀, intRowsOfList j₀ n Bc r =
      ∑ s : Fin d', intRowsOfList d' d' U ⟨r.val, by omega⟩ s • intRowsOfList d' n B' s := by
    intro r
    funext k
    rw [intRowsOfList_apply]
    dsimp only [Bc]
    rw [getD_map_range_lks _ _ _ [] r.isLt]
    have hspec := (combineIntRows_spec B'.length n B' (U.getD r.val [])).2 k
    change (combineIntRows B'.length n B' (U.getD r.val [])).getD k.val 0 = _
    rw [hspec]
    subst hB'len
    simp [Finset.sum_apply, intRowsOfList_apply]
  have hli : LinearIndependent ℝ (realRowsOfList j₀ n Bc) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrowR : ∀ r : Fin j₀, realRowsOfList j₀ n Bc r =
        ∑ s : Fin d', (intRowsOfList d' d' U ⟨r.val, by omega⟩ s : ℝ) •
          realRowsOfList d' n B' s := by
      intro r
      apply WithLp.ofLp_injective 2; ext k
      have hk := congrFun (hrow r) k
      simp only [realRowsOfList_apply, intToEuclidean_eq_ratToEuclidean,
        ratToEuclidean_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Rat.cast_intCast]
      rw [hk]
      simp [Finset.sum_apply]
    have hc' : ∑ s : Fin d',
        (∑ r : Fin j₀, c r * (intRowsOfList d' d' U ⟨r.val, by omega⟩ s : ℝ)) •
          realRowsOfList d' n B' s = 0 := by
      rw [← hc]
      calc ∑ s : Fin d',
            (∑ r : Fin j₀, c r * (intRowsOfList d' d' U ⟨r.val, by omega⟩ s : ℝ)) •
              realRowsOfList d' n B' s
          = ∑ s : Fin d', ∑ r : Fin j₀,
              (c r * (intRowsOfList d' d' U ⟨r.val, by omega⟩ s : ℝ)) •
                realRowsOfList d' n B' s := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_smul ..
        _ = ∑ r : Fin j₀, ∑ s : Fin d',
              c r • ((intRowsOfList d' d' U ⟨r.val, by omega⟩ s : ℝ) •
                realRowsOfList d' n B' s) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
                rw [smul_smul]
        _ = ∑ r : Fin j₀, c r • realRowsOfList j₀ n Bc r := by
              refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.smul_sum, ← hrowR r]
    have hcoeff0 := (Fintype.linearIndependent_iff.mp hB'li) _ hc'
    let cExt : Fin d' → ℝ := fun t ↦ if h : t.val < j₀ then c ⟨t.val, h⟩ else 0
    have hcU : ∑ t : Fin d', cExt t • realRowsOfList d' d' U t = 0 := by
      apply WithLp.ofLp_injective 2; ext s
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, realRowsOfList_apply,
        intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply, Rat.cast_intCast]
      rw [← hcoeff0 s]
      have hfilt : ∑ t : Fin d', cExt t * (intRowsOfList d' d' U t s : ℝ) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin d' ↦ t.val < j₀),
            cExt t * (intRowsOfList d' d' U t s : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t.val < j₀
        · simp [ht]
        · simp [cExt, ht]
      rw [hfilt]
      refine Finset.sum_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
        (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩,
          by ext; rfl⟩) fun t ht ↦ ?_
      have htl : t.val < j₀ := (Finset.mem_filter.mp ht).2
      simp [cExt, htl]
    have hcExt0 := (Fintype.linearIndependent_iff.mp hUli) cExt hcU
    intro r
    have hr := hcExt0 ⟨r.val, by omega⟩
    simpa [cExt, r.isLt] using hr
  exact ⟨hlen, hrlen, hrow, hli⟩

/-- Kannan's branching cardinality bound: when `ratListSum lamSq > 4 * D²` on a `d' × d'` HKZ basis
(`1 ≤ d' ≤ n`), choosing `j₀ = argmaxRatIdx d' lamSq` gives
`sphereBoxCount rad ≤ (16 * (n + 1) ^ 4) ^ (d' - j₀)`. -/
theorem kannan_branch_count_le {n d' D : ℕ} (hd'1 : 1 ≤ d') (hd'n : d' ≤ n)
    (B_hkz : List (List ℤ))
    (hhkz : IsHKZ (realRowsOfList d' d' B_hkz))
    (hsum_gt : 4 * ((D * D : ℕ) : ℚ) < ratListSum (gsNormSqList d' d' (gsList d' d' B_hkz))) :
    let lamSq := gsNormSqList d' d' (gsList d' d' B_hkz)
    let j₀ := argmaxRatIdx d' lamSq
    let Rsq : ℚ := ((16 * d' ^ 5 * (D * D) : ℕ) : ℚ)
    j₀ < d' ∧
    sphereBoxCount (sphereRadList d' j₀ lamSq Rsq) ≤
      (16 * (n + 1) ^ 4) ^ (d' - j₀) := by
  intro lamSq j₀ Rsq
  have hli : LinearIndependent ℝ (realRowsOfList d' d' B_hkz) := hhkz.1
  have hlam : ∀ r : Fin d', ((lamSq.getD r.val 0 : ℚ) : ℝ) =
      ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) r‖ ^ 2 := gsNormSqList_spec hli
  have hlam_pos : ∀ r : Fin d', (0 : ℚ) < lamSq.getD r.val 0 := fun r ↦ by
    have hposR : (0 : ℝ) < ((lamSq.getD r.val 0 : ℚ) : ℝ) := by
      rw [hlam r]; exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hli))
    exact_mod_cast hposR
  obtain ⟨hj₀_lt, hj₀_max⟩ := argmaxRatIdx_spec hd'1 lamSq
  refine ⟨hj₀_lt, ?_⟩
  have hsum_le : ratListSum lamSq ≤ (d' : ℚ) * lamSq.getD j₀ 0 := by
    have hlen_lam : lamSq.length = d' := gsNormSqList_length d' d' _
    rw [ratListSum_eq_sum]
    have hlist_eq : lamSq = (List.range d').map fun r ↦ lamSq.getD r 0 := by
      refine List.ext_getElem (by simp [hlen_lam]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hi1]
    conv_lhs => rw [hlist_eq]
    rw [sum_map_range_rat_lks]
    calc ∑ r : Fin d', lamSq.getD r.val 0
        ≤ ∑ _r : Fin d', lamSq.getD j₀ 0 := Finset.sum_le_sum fun r _ ↦ hj₀_max r
      _ = (d' : ℚ) * lamSq.getD j₀ 0 := by simp
  have hR_le : Rsq ≤ (((2 * d' ^ 3 : ℕ) : ℚ) ^ 2) * lamSq.getD j₀ 0 := by
    have h4D : 4 * ((D * D : ℕ) : ℚ) ≤ (d' : ℚ) * lamSq.getD j₀ 0 :=
      le_of_lt (lt_of_lt_of_le hsum_gt hsum_le)
    have hR_eq : Rsq = (4 * (d' : ℚ) ^ 5) * (4 * ((D * D : ℕ) : ℚ)) := by
      dsimp only [Rsq]; push_cast; ring
    have hC_eq : (((2 * d' ^ 3 : ℕ) : ℚ) ^ 2) * lamSq.getD j₀ 0 =
        (4 * (d' : ℚ) ^ 5) * ((d' : ℚ) * lamSq.getD j₀ 0) := by
      push_cast; ring
    rw [hR_eq, hC_eq]
    exact mul_le_mul_of_nonneg_left h4D (by positivity)
  set k := d' - j₀
  have hk_pos : 0 < k := by omega
  have hC_pos : 1 ≤ 2 * d' ^ 3 := by
    have : 1 ≤ d' ^ 3 := Nat.one_le_pow 3 d' (by omega)
    omega
  have hprod_le := hkz_box_prod_le_nat (k := k) (C := 2 * d' ^ 3) (Rsq := Rsq) hk_pos hC_pos
    (fun r : Fin k ↦ lamSq.getD (j₀ + r.val) 0)
    (fun r ↦ hlam_pos ⟨j₀ + r.val, by omega⟩)
    (fun a b hab hb ↦ by
      have hm := hkz_minkowski_subinterval hhkz (Nat.zero_le (j₀ + a))
        (show j₀ + a < j₀ + b by omega) (show j₀ + b ≤ d' by omega)
      have hsub : j₀ + b - (j₀ + a) = b - a := by omega
      have hpow_eq : (((lamSq.getD (j₀ + a) 0 : ℚ) : ℝ) ^ (b - a)) =
          ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) ⟨j₀ + a, by omega⟩‖ ^
            (2 * (j₀ + b - (j₀ + a))) := by
        rw [hsub, pow_mul, hlam ⟨j₀ + a, by omega⟩]
      have hprod_eq :
          ((j₀ + b - (j₀ + a) : ℕ) : ℝ) ^ (j₀ + b - (j₀ + a)) *
            ∏ r : Fin (j₀ + b - (j₀ + a)),
              ‖gramSchmidt ℝ (realRowsOfList d' d' B_hkz) ⟨j₀ + a + r.val, by omega⟩‖ ^ 2 =
          ((b - a : ℕ) : ℝ) ^ (b - a) *
            ∏ r : Fin (b - a), ((lamSq.getD (j₀ + (a + r.val)) 0 : ℚ) : ℝ) := by
        congr 1
        · rw [hsub]
        · refine Finset.prod_bij (fun r _ ↦ ⟨r.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun x _ y _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
            (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun r _ ↦ ?_
          rw [hlam ⟨j₀ + (a + r.val), by omega⟩]
          have hfin : (⟨j₀ + a + r.val, by omega⟩ : Fin d') = ⟨j₀ + (a + r.val), by omega⟩ :=
            Fin.ext (Nat.add_assoc j₀ a r.val)
          rw [hfin]
      exact hpow_eq.trans_le (hm.trans_eq hprod_eq))
    (by positivity)
    (by simpa [Nat.add_zero] using hR_le)
  set rad := sphereRadList d' j₀ lamSq Rsq
  have hrad_len : rad.length = k := sphereRadList_length d' j₀ lamSq Rsq
  have hbox_eq : sphereBoxCount rad =
      ∏ s : Fin k, (2 * sphereRadius Rsq (lamSq.getD (j₀ + s.val) 0) + 1) := by
    rw [sphereBoxCount_eq_prod]
    refine Finset.prod_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
      (fun s _ ↦ ⟨⟨s.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun s _ ↦ ?_
    have hget : rad[s] = sphereRadius Rsq (lamSq.getD (j₀ + s.val) 0) := by
      have h1 : rad.getD s.val 0 = rad[s] := List.getD_eq_getElem rad 0 s.isLt
      rw [← h1]
      exact getD_map_range_lks k (fun t ↦ sphereRadius Rsq (lamSq.getD (j₀ + t) 0)) s.val 0
        (by omega)
    rw [hget]
  rw [hbox_eq]
  refine hprod_le.trans (Nat.pow_le_pow_left ?_ k)
  have hkn : k ≤ n + 1 := by omega
  have hd'le : d' ≤ n + 1 := by omega
  have hpow3 : d' ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left hd'le 3
  calc 8 * (2 * d' ^ 3) * k = 16 * (d' ^ 3 * k) := by ring
    _ ≤ 16 * ((n + 1) ^ 3 * (n + 1)) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul hpow3 hkn)
    _ = 16 * (n + 1) ^ 4 := by ring

/-- Arithmetic tree-size recurrence: for `A = 64 * (n + 1) ^ 4`, `1 ≤ k ≤ d`, and
`cnt ≤ (16 * (n + 1) ^ 4) ^ k`, we have `2 + cnt * A ^ (d - k) ≤ A ^ d`. -/
theorem lk_tree_recurrence {n d k cnt : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hcnt : cnt ≤ (16 * (n + 1) ^ 4) ^ k) :
    2 + cnt * (64 * (n + 1) ^ 4) ^ (d - k) ≤ (64 * (n + 1) ^ 4) ^ d := by
  set B := 16 * (n + 1) ^ 4
  set A := 64 * (n + 1) ^ 4
  have hA4 : A = 4 * B := by dsimp only [A, B]; ring
  have hA64 : 64 ≤ A := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 (n + 1) (by omega)
    dsimp only [A]; omega
  have hAd64 : 64 ≤ A ^ d := by
    have hd1 : 1 ≤ d := by omega
    calc 64 ≤ A := hA64
      _ = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ d := Nat.pow_le_pow_right (by omega) hd1
  have h4k : 4 ≤ 4 ^ k := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk1
  have hmul : 4 * (cnt * A ^ (d - k)) ≤ A ^ d := by
    calc 4 * (cnt * A ^ (d - k))
        ≤ 4 ^ k * (B ^ k * A ^ (d - k)) :=
          Nat.mul_le_mul h4k (Nat.mul_le_mul_right _ hcnt)
      _ = (4 * B) ^ k * A ^ (d - k) := by rw [← mul_assoc, ← mul_pow]
      _ = A ^ k * A ^ (d - k) := by rw [← hA4]
      _ = A ^ (k + (d - k)) := (pow_add A k (d - k)).symm
      _ = A ^ d := by congr 1; omega
  omega

/-- The root node `lkRoot P_orig` satisfies `IsValidSolveNode P_orig`. -/
theorem lkRoot_valid (P_orig : IntLPIneq) :
    IsValidSolveNode P_orig (lkRoot P_orig) := by
  set B_box := boxBoundOfLP P_orig
  set n := P_orig.numCols
  obtain ⟨hid_len, hid_rlen, hid_row, hid_li, _⟩ := identityIntMat_spec n
  refine ⟨rfl, rfl, rfl, by simp [lkRoot], by change (identityIntMat n).length ≤ n; omega,
    by simpa [lkRoot] using hid_rlen, ?_, ?_, ?_⟩
  · change LinearIndependent ℝ (realRowsOfList (identityIntMat n).length n (identityIntMat n))
    rw [hid_len]; exact hid_li
  · intro k
    have hklt : k.val < n := k.isLt
    have h0 : (List.replicate n (0 : ℤ)).getD k.val 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hklt]), List.getElem_replicate]
    change |(List.replicate n (0 : ℤ)).getD k.val 0| ≤ ((2 ^ n * (n * B_box + 1) : ℕ) : ℤ)
    rw [h0, abs_zero]; exact Nat.cast_nonneg _
  · intro i k
    have hlen_eq : (lkRoot P_orig).basis.length = n := hid_len
    have hent : intRowsOfList (lkRoot P_orig).basis.length n (lkRoot P_orig).basis i k =
        intRowsOfList n n (identityIntMat n) ⟨i.val, by omega⟩ k := rfl
    rw [hent, hid_row ⟨i.val, by omega⟩ k]
    have hle1 : |(if k = ⟨i.val, by omega⟩ then (1 : ℤ) else 0)| ≤ 1 := by
      by_cases h : k = ⟨i.val, by omega⟩ <;> simp [h]
    have hge1 : (1 : ℤ) ≤ ((2 ^ (n + 2) * (n + 1) * (B_box + 1) : ℕ) : ℤ) := by
      have : 1 ≤ 2 ^ (n + 2) * (n + 1) * (B_box + 1) := by
        have h1 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
        exact Nat.mul_pos (Nat.mul_pos h1 (Nat.succ_pos n)) (Nat.succ_pos B_box)
      exact_mod_cast this
    exact hle1.trans hge1

end LKMathHelpers

end Papers.arxiv_2409_03681
