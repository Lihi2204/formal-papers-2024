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

public import Papers.arxiv_2409_03681.IntEqAffineHull
public import Papers.arxiv_2409_03681.EllipsoidLPPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real LP Duality Bridges and Integer Affine-Hull Reduction

Provides real-field LP duality bridges (`lpFindSolution_none_real`, `lpOptimize_spec_real`,
`lpOptimize_ne_none_of_bddAbove_real`) and the polynomial-time affine-hull reduction
`affineHullReduce`, which classifies every inequality of `P : IntLPIneq` into either an implicit
equality or a strictly satisfiable inequality, solves the implicit-equality subsystem over `ℤ` via
`solveIntEqSystem`, and produces an equivalent full-dimensional `IntLPIneq` equipped with an
explicit strictly interior rational point.

## Main definitions

* `Papers.arxiv_2409_03681.decRowRhs`, `Papers.arxiv_2409_03681.rowWitness`
* `Papers.arxiv_2409_03681.AffineHullResult`, `Papers.arxiv_2409_03681.affineHullReduce`

## Main results

* `Papers.arxiv_2409_03681.lpFindSolution_none_real`
* `Papers.arxiv_2409_03681.lpOptimize_spec_real`
* `Papers.arxiv_2409_03681.lpOptimize_ne_none_of_bddAbove_real`
* `Papers.arxiv_2409_03681.affineHullReduce_spec`
* `Papers.arxiv_2409_03681.affineHullReduce_dim_zero`
* `Papers.arxiv_2409_03681.affineHullReduce_poly`
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra
open scoped BigOperators IntTable RatTable LinearSystemInput LinearSolveResult IntEqSol

private lemma getD_map_range_ah2 {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma sum_map_range_int (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ t : Fin n, g t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma sum_map_range_rat (n : ℕ) (g : ℕ → ℚ) :
    ((List.range n).map g).sum = ∑ t : Fin n, g t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-! ### Real LP duality bridges -/

section RealLPBridges

/-- If `lpFindSolution P = none`, then `P` has no real feasible solution either (by Farkas). -/
theorem lpFindSolution_none_real (P : IntLPIneq) (hnone : lpFindSolution P = none) :
    ¬ ∃ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i ↦ (P.toRhs i : ℝ) := by
  have hnoQ : ¬ ∃ x : Fin P.numCols → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (P.toRhs i : ℚ) :=
    (lpFindSolution_spec P).2.mp hnone
  obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff _ _).mp hnoQ
  refine (Matrix.not_exists_mulVec_le_iff _ _).mpr ⟨fun i ↦ (y i : ℝ), ?_, ?_, ?_⟩
  · intro i; exact Rat.cast_nonneg.mpr (hy0 i)
  · funext j
    have hj := congrFun hyA j
    simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
    exact_mod_cast hj
  · simp only [dotProduct] at hyb ⊢
    exact_mod_cast hyb

/-- Any solution returned by `lpOptimize P c` is also optimal over all real feasible points. -/
theorem lpOptimize_spec_real (P : IntLPIneq) (c : List ℤ) {x : List ℚ}
    (hx : lpOptimize P c = some x) :
    x.length = P.numCols ∧
    P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (fun j : Fin P.numCols ↦ (x.getD j.val 0 : ℝ)) ≤
      (fun i ↦ (P.toRhs i : ℝ)) ∧
    ∀ x' : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x' ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ x' ≤
        (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ
          (fun j : Fin P.numCols ↦ (x.getD j.val 0 : ℝ)) := by
  obtain ⟨hxlen, hxfeasQ, hxoptQ⟩ := (lpOptimize_spec P c).1 x hx
  set AQ := P.toMatrix.map (Int.cast : ℤ → ℚ)
  set bQ : Fin P.numRows → ℚ := fun i ↦ (P.toRhs i : ℚ)
  set cQ : Fin P.numCols → ℚ := fun j ↦ (c.getD j.val 0 : ℚ)
  set xQ : Fin P.numCols → ℚ := fun j ↦ x.getD j.val 0
  have hbddQ : BddAbove ((cQ ⬝ᵥ ·) '' {z : Fin P.numCols → ℚ | AQ *ᵥ z ≤ bQ}) := by
    refine ⟨cQ ⬝ᵥ xQ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hxoptQ z hz
  obtain ⟨xStar, y, hxStar, hy0, hyA, hyb⟩ :=
    Matrix.exists_dual_eq_of_bddAbove AQ bQ cQ ⟨xQ, hxfeasQ⟩ hbddQ
  have hyb_le : y ⬝ᵥ bQ ≤ cQ ⬝ᵥ xQ := hyb.le.trans (hxoptQ xStar hxStar)
  have hxfeasR : P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ (xQ j : ℝ)) ≤
      fun i ↦ (P.toRhs i : ℝ) := by
    intro i
    have hi := hxfeasQ i
    simp only [AQ, bQ, mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    exact_mod_cast hi
  refine ⟨hxlen, hxfeasR, fun x' hx' ↦ ?_⟩
  have hy0R : (0 : Fin P.numRows → ℝ) ≤ fun i ↦ (y i : ℝ) :=
    fun i ↦ Rat.cast_nonneg.mpr (hy0 i)
  have hyAR : (fun i ↦ (y i : ℝ)) ᵥ* P.toMatrix.map (Int.cast : ℤ → ℝ) =
      fun j ↦ (c.getD j.val 0 : ℝ) := by
    funext j
    have hj := congrFun hyA j
    simp only [AQ, cQ, vecMul, dotProduct, Matrix.map_apply] at hj ⊢
    exact_mod_cast hj
  have hweak := Matrix.dotProduct_le_dotProduct_of_mulVec_le hx' hy0R hyAR
  have hgapR : (fun i ↦ (y i : ℝ)) ⬝ᵥ (fun i ↦ (P.toRhs i : ℝ)) ≤
      (fun j ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ (fun j ↦ (xQ j : ℝ)) := by
    simp only [bQ, cQ, dotProduct] at hyb_le ⊢
    exact_mod_cast hyb_le
  exact hweak.trans hgapR

/-- If `P` is feasible and `c ⬝ᵥ x` is bounded above on `P` over `ℝ`, then
`lpOptimize P c ≠ none`. -/
theorem lpOptimize_ne_none_of_bddAbove_real (P : IntLPIneq) (c : List ℤ)
    (hfeas : ∃ x : Fin P.numCols → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (P.toRhs i : ℚ))
    (hbdd : ∃ M : ℝ, ∀ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ x ≤ M) :
    lpOptimize P c ≠ none := by
  intro hnone
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨q, hq⟩ := exists_rat_gt M
  apply (lpOptimize_spec P c).2.mp hnone
  refine ⟨hfeas, ⟨q, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ (x j : ℝ)) ≤
      fun i ↦ (P.toRhs i : ℝ) := by
    intro i
    have hi := hx i
    simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    exact_mod_cast hi
  have hleR := (hM (fun j ↦ (x j : ℝ)) hxR).trans hq.le
  have hcast : (((fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℚ)) ⬝ᵥ x : ℚ) : ℝ) =
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ (fun j ↦ (x j : ℝ)) := by
    simp [dotProduct]
  rw [← hcast] at hleR
  exact_mod_cast hleR

end RealLPBridges

/-! ### Row classification and affine-hull reduction -/

section AffineHullDef

/-- Decrement entry `i` of `P.rhs` by `1` to enforce `A_i · x ≤ b_i - 1`. -/
abbrev decRowRhs (P : IntLPIneq) (i : ℕ) : IntLPIneq :=
  { numRows := P.numRows
    numCols := P.numCols
    rows := P.rows
    rhs := (List.range P.numRows).map fun r ↦
      if r == i then P.rhs.getD r 0 - 1 else P.rhs.getD r 0 }

/-- Classify row `i` of a feasible `IntLPIneq`: returns `some xi` with `xi ∈ P` and `A_i · xi < b_i`
when row `i` is not an implicit equality, and `none` when `A_i · x = b_i` for all `x ∈ P`. -/
@[expose] def rowWitness (P : IntLPIneq) (i : ℕ) : Option (List ℚ) :=
  let negRow : List ℤ := (List.range P.numCols).map fun j ↦ -((P.rows.getD i []).getD j 0)
  Option.elim (lpOptimize P negRow)
    (lpFindSolution (decRowRhs P i))
    fun xi ↦
      let val : ℚ := ratListSum ((List.range P.numCols).map fun j ↦
        ((P.rows.getD i []).getD j 0 : ℚ) * xi.getD j 0)
      if decide (val < (P.rhs.getD i 0 : ℚ)) then some xi else none

/-- Output of `affineHullReduce`: full-dimensional reduced `IntLPIneq` on `ℤ^{d'}` together with
the affine lattice map `w ↦ origin + basis *ᵥ w` and a strictly interior rational point. -/
structure AffineHullResult where
  /-- Full-dimensional reduced inequality system on `w ∈ ℝ^{d'}`. -/
  reduced : IntLPIneq
  /-- Particular integer solution `z₀ ∈ ℤ^n` of the implicit equalities. -/
  origin : List ℤ
  /-- Full-column-rank integer basis matrix `K ∈ ℤ^{n × d'}` stored row-major. -/
  basis : List (List ℤ)
  /-- Strictly interior rational point `wInt ∈ ℚ^{d'}` of `reduced`. -/
  interior : List ℚ
  deriving DecidableEq, Repr

namespace AffineHullResult

/-- Canonical binary encoding of `AffineHullResult`. -/
enc_structure enc : AffineHullResult where
  reduced : IntLPIneq.enc,
  origin : (encList encIntBin),
  basis : (encList (encList encIntBin)),
  interior : (encList encRat)

end AffineHullResult

open scoped AffineHullResult

/-- Reduce an integer inequality system `P` to an equivalent full-dimensional `IntLPIneq` on its
integer affine hull with an explicit strictly interior rational point, or return `none` if `P`
has no integer solution. -/
@[expose] def affineHullReduce (P : IntLPIneq) : Option AffineHullResult :=
  Option.elim (lpFindSolution P) none fun x0 ↦
    let wits : List (Option (List ℚ)) := (List.range P.numRows).map fun i ↦ rowWitness P i
    let eqRows : List ℕ := (List.range P.numRows).filter fun i ↦ (wits.getD i none).isNone
    let strictRows : List ℕ := (List.range P.numRows).filter fun i ↦ (wits.getD i none).isSome
    let E : IntTable :=
      ⟨eqRows.length, P.numCols,
        eqRows.map fun i ↦ (List.range P.numCols).map fun j ↦ (P.rows.getD i []).getD j 0⟩
    let f : List ℤ := eqRows.map fun i ↦ P.rhs.getD i 0
    Option.elim (solveIntEqSystem E f) none fun sol ↦
      let d' := sol.dim
      let redRows : List (List ℤ) := strictRows.map fun i ↦
        (List.range d').map fun j ↦
          ((List.range P.numCols).map fun t ↦
            (P.rows.getD i []).getD t 0 * (sol.basis.getD t []).getD j 0).sum
      let redRhs : List ℤ := strictRows.map fun i ↦
        P.rhs.getD i 0 -
          ((List.range P.numCols).map fun t ↦
            (P.rows.getD i []).getD t 0 * sol.origin.getD t 0).sum
      let red : IntLPIneq := ⟨strictRows.length, d', redRows, redRhs⟩
      let strictWits : List (List ℚ) := strictRows.map fun i ↦ (wits.getD i none).getD x0
      let xInt : List ℚ :=
        if strictWits.isEmpty then x0
        else (List.range P.numCols).map fun j ↦
          ratListSum (strictWits.map fun v ↦ v.getD j 0) / (strictWits.length : ℚ)
      let KRat : RatTable := intTableToRatTable ⟨P.numCols, d', sol.basis⟩
      let rhsRat : List ℚ :=
        (List.range P.numCols).map fun t ↦ xInt.getD t 0 - (sol.origin.getD t 0 : ℚ)
      let wInt : List ℚ := (ratSolve ⟨KRat, rhsRat⟩).solution.getD (List.replicate d' 0)
      some ⟨red, sol.origin, sol.basis, wInt⟩

private lemma decRowRhs_spec (P : IntLPIneq) (i : Fin P.numRows) :
    (decRowRhs P i.val).toMatrix = P.toMatrix ∧
    ∀ r : Fin P.numRows, (decRowRhs P i.val).toRhs r =
      if r = i then P.toRhs r - 1 else P.toRhs r := by
  refine ⟨by ext r j; rfl, fun r ↦ ?_⟩
  change (((List.range P.numRows).map fun k ↦
    if k == i.val then P.rhs.getD k 0 - 1 else P.rhs.getD k 0).getD r.val 0) = _
  rw [getD_map_range_ah2 _ _ _ 0 r.isLt]
  by_cases hri : r = i
  · subst hri; simp [IntLPIneq.toRhs_apply]
  · have hne : r.val ≠ i.val := fun h ↦ hri (Fin.ext h)
    simp [IntLPIneq.toRhs_apply, hri, hne]

private lemma rowWitness_spec (P : IntLPIneq)
    (hfeas : ∃ x : Fin P.numCols → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun r ↦ (P.toRhs r : ℚ))
    (i : Fin P.numRows) :
    (∀ xi, rowWitness P i.val = some xi →
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ xi.getD j.val 0) ≤ (fun r ↦ (P.toRhs r : ℚ)) ∧
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ xi.getD j.val 0)) i < (P.toRhs i : ℚ)) ∧
    (rowWitness P i.val = none →
      ∀ x : Fin P.numCols → ℝ,
        P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun r ↦ (P.toRhs r : ℝ)) →
        (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i = (P.toRhs i : ℝ)) := by
  set negRow : List ℤ := (List.range P.numCols).map fun j ↦ -((P.rows.getD i.val []).getD j 0)
  have hnegRow : ∀ j : Fin P.numCols, negRow.getD j.val 0 = -P.toMatrix i j := fun j ↦ by
    exact getD_map_range_ah2 _ _ _ 0 j.isLt
  have hdot_neg_Q : ∀ x : Fin P.numCols → ℚ,
      (fun j : Fin P.numCols ↦ (negRow.getD j.val 0 : ℚ)) ⬝ᵥ x =
        -((P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) i) := by
    intro x
    simp only [dotProduct, mulVec, Matrix.map_apply, hnegRow, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
  have hdot_neg_R : ∀ x : Fin P.numCols → ℝ,
      (fun j : Fin P.numCols ↦ (negRow.getD j.val 0 : ℝ)) ⬝ᵥ x =
        -((P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i) := by
    intro x
    simp only [dotProduct, mulVec, Matrix.map_apply, hnegRow, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
  rcases hopt : lpOptimize P negRow with _ | xi
  · -- Unbounded below along row `i`: `decRowRhs P i` is feasible!
    have hnotbdd := (lpOptimize_spec P negRow).2.mp hopt
    have hunbdd : ¬ BddAbove
        (((fun j : Fin P.numCols ↦ (negRow.getD j.val 0 : ℚ)) ⬝ᵥ ·) ''
          {x : Fin P.numCols → ℚ |
            P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun r ↦ (P.toRhs r : ℚ)}) :=
      fun hb ↦ hnotbdd ⟨hfeas, hb⟩
    have hdec_feas : ∃ x : Fin P.numCols → ℚ,
        (decRowRhs P i.val).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤
          fun r ↦ ((decRowRhs P i.val).toRhs r : ℚ) := by
      by_contra hno
      apply hunbdd
      refine ⟨1 - (P.toRhs i : ℚ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hnotle : ¬ (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) i ≤ (P.toRhs i : ℚ) - 1 := by
        intro hle
        apply hno
        refine ⟨x, fun r ↦ ?_⟩
        obtain ⟨hM, hR⟩ := decRowRhs_spec P i
        dsimp only
        rw [hM, hR r]
        split_ifs with hri
        · rw [hri]; push_cast; exact hle
        · exact hx r
      dsimp only
      rw [hdot_neg_Q]
      linarith
    have hfind := lpFindSolution_spec (decRowRhs P i.val)
    rcases hdec : lpFindSolution (decRowRhs P i.val) with _ | xw
    · exact absurd hdec_feas (hfind.2.mp hdec)
    · have hw_eq : rowWitness P i.val = some xw := by
        unfold rowWitness
        change Option.elim (lpOptimize P negRow) (lpFindSolution (decRowRhs P i.val)) _ = some xw
        rw [hopt, Option.elim_none, hdec]
      rw [hw_eq]
      obtain ⟨_, hxfeas⟩ := hfind.1 xw hdec
      obtain ⟨hM, hR⟩ := decRowRhs_spec P i
      refine ⟨fun x h ↦ ?_, fun h ↦ by cases h⟩
      cases h
      refine ⟨fun r ↦ ?_, ?_⟩
      · have hr := hxfeas r
        dsimp only at hr
        rw [hM, hR r] at hr
        split_ifs at hr with hri
        · push_cast at hr; linarith
        · exact hr
      · have hi := hxfeas i
        dsimp only at hi
        rw [hM, hR i] at hi
        simp only [↓reduceIte, Int.cast_sub, Int.cast_one] at hi
        linarith
  · -- Optimal `xi` returned by `lpOptimize P negRow`.
    have hval_eq : ratListSum ((List.range P.numCols).map fun j ↦
        ((P.rows.getD i.val []).getD j 0 : ℚ) * xi.getD j 0) =
        (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun j ↦ xi.getD j.val 0) i := by
      rw [ratListSum_eq_sum, sum_map_range_rat]
      simp [mulVec, dotProduct, IntLPIneq.toMatrix_apply, Matrix.map_apply]
    have hrow_eq : rowWitness P i.val =
        if decide ((P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun j ↦ xi.getD j.val 0) i <
          (P.toRhs i : ℚ)) then some xi else none := by
      unfold rowWitness
      change Option.elim (lpOptimize P negRow) _ _ = _
      rw [hopt, Option.elim_some]
      dsimp only
      rw [hval_eq]; rfl
    rw [hrow_eq]
    by_cases hlt : (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun j ↦ xi.getD j.val 0) i <
        (P.toRhs i : ℚ)
    · simp only [hlt, decide_true, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_imp_iff,
        and_true]
      rintro _ rfl
      exact ⟨((lpOptimize_spec P negRow).1 xi hopt).2.1, hlt⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_imp_iff,
        forall_const, true_and]
      obtain ⟨_, hxfeasR, hxoptR⟩ := lpOptimize_spec_real P negRow hopt
      have hgeQ : (P.toRhs i : ℚ) ≤
          (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun j ↦ xi.getD j.val 0) i := not_lt.mp hlt
      have hgeR : (P.toRhs i : ℝ) ≤
          (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ fun j ↦ (xi.getD j.val 0 : ℝ)) i := by
        simp only [mulVec, dotProduct, Matrix.map_apply] at hgeQ ⊢
        exact_mod_cast hgeQ
      intro x hx
      have hoptx := hxoptR x hx
      rw [hdot_neg_R, hdot_neg_R] at hoptx
      have hle : (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (P.toRhs i : ℝ) := hx i
      linarith

/-- Exact correctness of `affineHullReduce`: produces an equivalent full-dimensional `IntLPIneq`
over `ℤ`, `ℚ`, and `ℝ` with injective lattice basis `K` and strictly interior rational point
`res.interior`, or returns `none` only when `P` has no integer solution. -/
theorem affineHullReduce_spec (P : IntLPIneq) :
    (∀ res, affineHullReduce P = some res →
      res.reduced.numRows ≤ P.numRows ∧
      res.reduced.numCols ≤ P.numCols ∧
      res.origin.length = P.numCols ∧
      res.basis.length = P.numCols ∧
      (∀ r ∈ res.basis, r.length = res.reduced.numCols) ∧
      res.interior.length = res.reduced.numCols ∧
      let K := listToIntMat P.numCols res.reduced.numCols res.basis
      let z0Z := listToIntVec P.numCols res.origin
      let z0Q : Fin P.numCols → ℚ := fun i ↦ (res.origin.getD i.val 0 : ℚ)
      let z0R : Fin P.numCols → ℝ := fun i ↦ (res.origin.getD i.val 0 : ℝ)
      (∀ w : Fin res.reduced.numCols → ℝ, K.map (Int.cast : ℤ → ℝ) *ᵥ w = 0 → w = 0) ∧
      (∀ z : Fin P.numCols → ℤ,
        P.toMatrix *ᵥ z ≤ P.toRhs ↔
        ∃ w : Fin res.reduced.numCols → ℤ,
          z = z0Z + K *ᵥ w ∧ res.reduced.toMatrix *ᵥ w ≤ res.reduced.toRhs) ∧
      (∀ x : Fin P.numCols → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) ↔
        ∃ w : Fin res.reduced.numCols → ℚ,
          x = z0Q + K.map (Int.cast : ℤ → ℚ) *ᵥ w ∧
          res.reduced.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ w ≤
            fun r ↦ (res.reduced.toRhs r : ℚ)) ∧
      (∀ x : Fin P.numCols → ℝ,
        P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) ↔
        ∃ w : Fin res.reduced.numCols → ℝ,
          x = z0R + K.map (Int.cast : ℤ → ℝ) *ᵥ w ∧
          res.reduced.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ w ≤
            fun r ↦ (res.reduced.toRhs r : ℝ)) ∧
      (∀ r : Fin res.reduced.numRows,
        (res.reduced.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
          fun j ↦ res.interior.getD j.val 0) r < (res.reduced.toRhs r : ℚ))) ∧
    (affineHullReduce P = none → ¬ ∃ z : Fin P.numCols → ℤ, P.toMatrix *ᵥ z ≤ P.toRhs) := by
  have hfind := lpFindSolution_spec P
  rcases hx0 : lpFindSolution P with _ | x0
  · have hnone : affineHullReduce P = none := by
      unfold affineHullReduce; rw [hx0]; rfl
    rw [hnone]
    refine ⟨fun _ h ↦ (by cases h), fun _ ⟨z, hz⟩ ↦ ?_⟩
    apply hfind.2.mp hx0
    refine ⟨fun j ↦ (z j : ℚ), fun i ↦ ?_⟩
    have hi := hz i
    simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    exact_mod_cast hi
  · obtain ⟨hx0_len, hx0_feasQ⟩ := hfind.1 x0 hx0
    have hfeasQ : ∃ x : Fin P.numCols → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun r ↦ (P.toRhs r : ℚ) :=
      ⟨fun j ↦ x0.getD j.val 0, hx0_feasQ⟩
    set wits : List (Option (List ℚ)) := (List.range P.numRows).map fun i ↦ rowWitness P i
    set eqRows : List ℕ := (List.range P.numRows).filter fun i ↦ (wits.getD i none).isNone
    set strictRows : List ℕ := (List.range P.numRows).filter fun i ↦ (wits.getD i none).isSome
    set E : IntTable :=
      ⟨eqRows.length, P.numCols,
        eqRows.map fun i ↦ (List.range P.numCols).map fun j ↦ (P.rows.getD i []).getD j 0⟩
    set f : List ℤ := eqRows.map fun i ↦ P.rhs.getD i 0
    have hwits_get : ∀ i : Fin P.numRows, wits.getD i.val none = rowWitness P i.val := fun i ↦
      getD_map_range_ah2 _ _ _ none i.isLt
    have heqRows_mem : ∀ i : ℕ, i ∈ eqRows ↔ i < P.numRows ∧ rowWitness P i = none := by
      intro i
      simp only [eqRows, List.mem_filter, List.mem_range, Option.isNone_iff_eq_none]
      constructor
      · rintro ⟨hi, h⟩; rw [hwits_get ⟨i, hi⟩] at h; exact ⟨hi, h⟩
      · rintro ⟨hi, h⟩; exact ⟨hi, by rw [hwits_get ⟨i, hi⟩]; exact h⟩
    have hstrictRows_mem : ∀ i : ℕ, i ∈ strictRows ↔ i < P.numRows ∧ (rowWitness P i).isSome := by
      intro i
      simp only [strictRows, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hi, h⟩; rw [hwits_get ⟨i, hi⟩] at h; exact ⟨hi, h⟩
      · rintro ⟨hi, h⟩; exact ⟨hi, by rw [hwits_get ⟨i, hi⟩]; exact h⟩
    have hE_entry : ∀ (r : Fin eqRows.length) (j : Fin P.numCols),
        E.toMatrix r j = P.toMatrix
          ⟨eqRows[r.val], ((heqRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ j := by
      intro r j
      have hrow : (eqRows.map fun i ↦
          (List.range P.numCols).map fun c ↦ (P.rows.getD i []).getD c 0).getD r.val [] =
          (List.range P.numCols).map fun c ↦ (P.rows.getD eqRows[r.val] []).getD c 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map]
      change ((eqRows.map fun i ↦
        (List.range P.numCols).map fun c ↦ (P.rows.getD i []).getD c 0).getD r.val []).getD
          j.val 0 = (P.rows.getD eqRows[r.val] []).getD j.val 0
      rw [hrow, getD_map_range_ah2 _ _ _ 0 j.isLt]
    have hf_entry : ∀ r : Fin eqRows.length,
        f.getD r.val 0 =
          P.toRhs ⟨eqRows[r.val], ((heqRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ :=
      fun r ↦ by
        rw [IntLPIneq.toRhs_apply]
        dsimp only [f]
        rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map]
    -- Every real feasible point of `P` satisfies `E *ᵥ x = f`.
    have hfeasR_eq : ∀ x : Fin P.numCols → ℝ,
        P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
        E.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x = fun r ↦ (f.getD r.val 0 : ℝ) := by
      intro x hx
      funext r
      have hmem := (heqRows_mem eqRows[r.val]).mp (List.getElem_mem r.isLt)
      have hrow := (rowWitness_spec P hfeasQ ⟨eqRows[r.val], hmem.1⟩).2 hmem.2 x hx
      rw [hf_entry r]
      simpa only [mulVec, dotProduct, Matrix.map_apply, hE_entry r] using hrow
    have hfeasQ_eq : ∀ x : Fin P.numCols → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) →
        E.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x = fun r ↦ (f.getD r.val 0 : ℚ) := by
      intro x hx
      have hxR : P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ (x j : ℝ)) ≤
          fun i ↦ (P.toRhs i : ℝ) := fun i ↦ by
        have hi := hx i; simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢; exact_mod_cast hi
      have hR := hfeasR_eq (fun j ↦ (x j : ℝ)) hxR
      funext r
      have hr := congrFun hR r
      simp only [mulVec, dotProduct, Matrix.map_apply] at hr ⊢
      exact_mod_cast hr
    have hfeasZ_eq : ∀ z : Fin P.numCols → ℤ,
        P.toMatrix *ᵥ z ≤ P.toRhs → E.toMatrix *ᵥ z = fun r ↦ f.getD r.val 0 := by
      intro z hz
      have hzQ : P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ (z j : ℚ)) ≤
          fun i ↦ (P.toRhs i : ℚ) := fun i ↦ by
        have hi := hz i; simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢; exact_mod_cast hi
      have hQ := hfeasQ_eq (fun j ↦ (z j : ℚ)) hzQ
      funext r
      have hr := congrFun hQ r
      simp only [mulVec, dotProduct, Matrix.map_apply] at hr ⊢
      exact_mod_cast hr
    have hsys := solveIntEqSystem_spec E f
    rcases hsol : solveIntEqSystem E f with _ | sol
    · have hnone : affineHullReduce P = none := by
        unfold affineHullReduce
        rw [hx0, Option.elim_some]
        change Option.elim (solveIntEqSystem E f) none _ = none
        rw [hsol]; rfl
      rw [hnone]
      refine ⟨fun _ h ↦ (by cases h), fun _ ⟨z, hz⟩ ↦ hsys.2.mp hsol ⟨z, hfeasZ_eq z hz⟩⟩
    · obtain ⟨hdim_le, hz0_len, hK_len, hK_cols, hK_inj, hsolZ, hsolQ, hsolR⟩ := hsys.1 sol hsol
      set d' := sol.dim
      set redRows : List (List ℤ) := strictRows.map fun i ↦
        (List.range d').map fun j ↦
          ((List.range P.numCols).map fun t ↦
            (P.rows.getD i []).getD t 0 * (sol.basis.getD t []).getD j 0).sum
      set redRhs : List ℤ := strictRows.map fun i ↦
        P.rhs.getD i 0 -
          ((List.range P.numCols).map fun t ↦
            (P.rows.getD i []).getD t 0 * sol.origin.getD t 0).sum
      set red : IntLPIneq := ⟨strictRows.length, d', redRows, redRhs⟩
      set strictWits : List (List ℚ) := strictRows.map fun i ↦ (wits.getD i none).getD x0
      set xInt : List ℚ :=
        if strictWits.isEmpty then x0
        else (List.range P.numCols).map fun j ↦
          ratListSum (strictWits.map fun v ↦ v.getD j 0) / (strictWits.length : ℚ)
      set KRat : RatTable := intTableToRatTable ⟨P.numCols, d', sol.basis⟩
      set rhsRat : List ℚ :=
        (List.range P.numCols).map fun t ↦ xInt.getD t 0 - (sol.origin.getD t 0 : ℚ)
      set wInt : List ℚ := (ratSolve ⟨KRat, rhsRat⟩).solution.getD (List.replicate d' 0)
      have hres_eq : affineHullReduce P = some ⟨red, sol.origin, sol.basis, wInt⟩ := by
        unfold affineHullReduce
        rw [hx0, Option.elim_some]
        change Option.elim (solveIntEqSystem E f) none _ = _
        rw [hsol, Option.elim_some]
      rw [hres_eq]
      set K := listToIntMat P.numCols d' sol.basis
      set z0Z := listToIntVec P.numCols sol.origin
      set z0Q : Fin P.numCols → ℚ := fun t ↦ (sol.origin.getD t.val 0 : ℚ)
      set z0R : Fin P.numCols → ℝ := fun t ↦ (sol.origin.getD t.val 0 : ℝ)
      -- Row identities for `red`: `(red.toMatrix *ᵥ w) r = (A *ᵥ (K *ᵥ w)) i` and
      -- `red.toRhs r = b_i - (A *ᵥ z0) i`.
      have hred_rowZ : ∀ (r : Fin strictRows.length) (w : Fin d' → ℤ),
          (red.toMatrix *ᵥ w) r =
            (P.toMatrix *ᵥ (K *ᵥ w))
              ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ ∧
          red.toRhs r =
            P.toRhs ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ -
              (P.toMatrix *ᵥ z0Z)
                ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ := by
        intro r w
        set i : Fin P.numRows :=
          ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩
        constructor
        · have hentry : ∀ j : Fin d',
              red.toMatrix r j = ∑ t : Fin P.numCols, P.toMatrix i t * K t j := fun j ↦ by
            have hrow : redRows.getD r.val [] =
                (List.range d').map fun c ↦ ((List.range P.numCols).map fun t ↦
                  (P.rows.getD strictRows[r.val] []).getD t 0 *
                    (sol.basis.getD t []).getD c 0).sum := by
              dsimp only [redRows]
              rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map]
            change ((redRows.getD r.val []).getD j.val 0) = _
            rw [hrow, getD_map_range_ah2 _ _ _ 0 j.isLt, sum_map_range_int]
            rfl
          simp only [mulVec, dotProduct, hentry]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · change redRhs.getD r.val 0 = _
          dsimp only [redRhs]
          rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map, sum_map_range_int]
          rfl
      have hred_rowF : ∀ {F : Type} [Field F] [CharZero F]
          (r : Fin strictRows.length) (w : Fin d' → F),
          (red.toMatrix.map (Int.cast : ℤ → F) *ᵥ w) r =
            (P.toMatrix.map (Int.cast : ℤ → F) *ᵥ (K.map (Int.cast : ℤ → F) *ᵥ w))
              ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ ∧
          (red.toRhs r : F) =
            (P.toRhs ⟨strictRows[r.val],
              ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ : F) -
              (P.toMatrix.map (Int.cast : ℤ → F) *ᵥ (fun t ↦ (sol.origin.getD t.val 0 : F)))
                ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ := by
        intro F _ _ r w
        set i : Fin P.numRows :=
          ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩
        constructor
        · have hentry : ∀ j : Fin d',
              (red.toMatrix r j : F) = ∑ t : Fin P.numCols, (P.toMatrix i t : F) * (K t j : F) := by
            intro j
            have hZ : red.toMatrix r j = ∑ t : Fin P.numCols, P.toMatrix i t * K t j := by
              have h1 := (hred_rowZ r (Pi.single j 1)).1
              have hcol : K *ᵥ Pi.single j 1 = fun t ↦ K t j := by
                funext t; simp [mulVec, dotProduct, Pi.single_apply]
              rw [hcol] at h1
              simpa [mulVec, dotProduct, Pi.single_apply] using h1
            rw [hZ]; push_cast; rfl
          simp only [mulVec, dotProduct, Matrix.map_apply, hentry, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · have hZ := (hred_rowZ r 0).2
          rw [hZ]
          simp only [mulVec, dotProduct]
          push_cast; rfl
      -- Bijection over `ℤ`.
      have hbijZ : ∀ z : Fin P.numCols → ℤ,
          P.toMatrix *ᵥ z ≤ P.toRhs ↔
          ∃ w : Fin d' → ℤ, z = z0Z + K *ᵥ w ∧ red.toMatrix *ᵥ w ≤ red.toRhs := by
        intro z
        constructor
        · intro hz
          obtain ⟨w, rfl⟩ := (hsolZ z).mp (hfeasZ_eq z hz)
          refine ⟨w, rfl, fun r ↦ ?_⟩
          obtain ⟨h1, h2⟩ := hred_rowZ r w
          have hi := hz ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩
          rw [mulVec_add, Pi.add_apply] at hi
          rw [h1, h2]; linarith
        · rintro ⟨w, rfl, hw⟩ i
          have hEq : E.toMatrix *ᵥ (z0Z + K *ᵥ w) = fun r ↦ f.getD r.val 0 :=
            (hsolZ _).mpr ⟨w, rfl⟩
          cases hwi : rowWitness P i.val with
          | none =>
            have hmem : i.val ∈ eqRows := (heqRows_mem i.val).mpr ⟨i.isLt, hwi⟩
            obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
            have hr := congrFun hEq ⟨r, hr_lt⟩
            rw [hf_entry ⟨r, hr_lt⟩] at hr
            have hi_eq : (⟨eqRows[r], ((heqRows_mem _).mp (List.getElem_mem hr_lt)).1⟩ :
                Fin P.numRows) = i := Fin.ext hr_eq
            have hrow : (E.toMatrix *ᵥ (z0Z + K *ᵥ w)) ⟨r, hr_lt⟩ =
                (P.toMatrix *ᵥ (z0Z + K *ᵥ w)) i := by
              simp only [mulVec, dotProduct]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hE_entry ⟨r, hr_lt⟩ j, hi_eq]
            rw [hrow, hi_eq] at hr
            exact le_of_eq hr
          | some _ =>
            have hmem : i.val ∈ strictRows :=
              (hstrictRows_mem i.val).mpr ⟨i.isLt, by simp [hwi]⟩
            obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
            have hr := hw ⟨r, hr_lt⟩
            obtain ⟨h1, h2⟩ := hred_rowZ ⟨r, hr_lt⟩ w
            have hi_eq : (⟨strictRows[r], ((hstrictRows_mem _).mp (List.getElem_mem hr_lt)).1⟩ :
                Fin P.numRows) = i := Fin.ext hr_eq
            rw [h1, h2, hi_eq] at hr
            rw [mulVec_add, Pi.add_apply]; linarith
      -- Bijection over any ordered characteristic-zero field (`ℚ` or `ℝ`).
      have hbijQ : ∀ x : Fin P.numCols → ℚ,
          P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) ↔
          ∃ w : Fin d' → ℚ,
            x = z0Q + K.map (Int.cast : ℤ → ℚ) *ᵥ w ∧
            red.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ w ≤ fun r ↦ (red.toRhs r : ℚ) := by
        intro x
        constructor
        · intro hx
          obtain ⟨w, rfl⟩ := (hsolQ x).mp (hfeasQ_eq x hx)
          refine ⟨w, rfl, fun r ↦ ?_⟩
          obtain ⟨h1, h2⟩ := hred_rowF (F := ℚ) r w
          have hi := hx ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩
          rw [mulVec_add, Pi.add_apply] at hi
          dsimp only; rw [h1, h2]; linarith
        · rintro ⟨w, rfl, hw⟩ i
          have hEq : E.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (z0Q + K.map (Int.cast : ℤ → ℚ) *ᵥ w) =
              fun r ↦ (f.getD r.val 0 : ℚ) := (hsolQ _).mpr ⟨w, rfl⟩
          cases hwi : rowWitness P i.val with
          | none =>
            have hmem : i.val ∈ eqRows := (heqRows_mem i.val).mpr ⟨i.isLt, hwi⟩
            obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
            have hr := congrFun hEq ⟨r, hr_lt⟩
            dsimp only at hr
            rw [hf_entry ⟨r, hr_lt⟩] at hr
            have hi_eq : (⟨eqRows[r], ((heqRows_mem _).mp (List.getElem_mem hr_lt)).1⟩ :
                Fin P.numRows) = i := Fin.ext hr_eq
            have hrow : (E.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
                (z0Q + K.map (Int.cast : ℤ → ℚ) *ᵥ w)) ⟨r, hr_lt⟩ =
                (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (z0Q + K.map (Int.cast : ℤ → ℚ) *ᵥ w)) i := by
              simp only [mulVec, dotProduct, Matrix.map_apply]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hE_entry ⟨r, hr_lt⟩ j, hi_eq]
            rw [hrow, hi_eq] at hr
            exact le_of_eq hr
          | some _ =>
            have hmem : i.val ∈ strictRows :=
              (hstrictRows_mem i.val).mpr ⟨i.isLt, by simp [hwi]⟩
            obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
            have hr := hw ⟨r, hr_lt⟩
            dsimp only at hr
            obtain ⟨h1, h2⟩ := hred_rowF (F := ℚ) ⟨r, hr_lt⟩ w
            have hi_eq : (⟨strictRows[r], ((hstrictRows_mem _).mp (List.getElem_mem hr_lt)).1⟩ :
                Fin P.numRows) = i := Fin.ext hr_eq
            rw [h1, h2, hi_eq] at hr
            rw [mulVec_add, Pi.add_apply]; linarith
      have hbijR : ∀ x : Fin P.numCols → ℝ,
          P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) ↔
          ∃ w : Fin d' → ℝ,
            x = z0R + K.map (Int.cast : ℤ → ℝ) *ᵥ w ∧
            red.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ w ≤ fun r ↦ (red.toRhs r : ℝ) := by
        intro x
        constructor
        · intro hx
          obtain ⟨w, rfl⟩ := (hsolR x).mp (hfeasR_eq x hx)
          refine ⟨w, rfl, fun r ↦ ?_⟩
          obtain ⟨h1, h2⟩ := hred_rowF (F := ℝ) r w
          have hi := hx ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩
          rw [mulVec_add, Pi.add_apply] at hi
          dsimp only; rw [h1, h2]; linarith
        · rintro ⟨w, rfl, hw⟩ i
          have hEq : E.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (z0R + K.map (Int.cast : ℤ → ℝ) *ᵥ w) =
              fun r ↦ (f.getD r.val 0 : ℝ) := (hsolR _).mpr ⟨w, rfl⟩
          cases hwi : rowWitness P i.val with
          | none =>
            have hmem : i.val ∈ eqRows := (heqRows_mem i.val).mpr ⟨i.isLt, hwi⟩
            obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
            have hr := congrFun hEq ⟨r, hr_lt⟩
            dsimp only at hr
            rw [hf_entry ⟨r, hr_lt⟩] at hr
            have hi_eq : (⟨eqRows[r], ((heqRows_mem _).mp (List.getElem_mem hr_lt)).1⟩ :
                Fin P.numRows) = i := Fin.ext hr_eq
            have hrow : (E.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
                (z0R + K.map (Int.cast : ℤ → ℝ) *ᵥ w)) ⟨r, hr_lt⟩ =
                (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (z0R + K.map (Int.cast : ℤ → ℝ) *ᵥ w)) i := by
              simp only [mulVec, dotProduct, Matrix.map_apply]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hE_entry ⟨r, hr_lt⟩ j, hi_eq]
            rw [hrow, hi_eq] at hr
            exact le_of_eq hr
          | some _ =>
            have hmem : i.val ∈ strictRows :=
              (hstrictRows_mem i.val).mpr ⟨i.isLt, by simp [hwi]⟩
            obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
            have hr := hw ⟨r, hr_lt⟩
            dsimp only at hr
            obtain ⟨h1, h2⟩ := hred_rowF (F := ℝ) ⟨r, hr_lt⟩ w
            have hi_eq : (⟨strictRows[r], ((hstrictRows_mem _).mp (List.getElem_mem hr_lt)).1⟩ :
                Fin P.numRows) = i := Fin.ext hr_eq
            rw [h1, h2, hi_eq] at hr
            rw [mulVec_add, Pi.add_apply]; linarith
      -- Strict interiority of `xInt` and lifted `wInt`.
      have hxInt_feas_strict :
          P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ xInt.getD j.val 0) ≤
            (fun i ↦ (P.toRhs i : ℚ)) ∧
          ∀ r : Fin strictRows.length,
            (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ xInt.getD j.val 0))
              ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ <
              (P.toRhs ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩ :
                ℚ) := by
        by_cases hempty : strictWits.isEmpty
        · have hlen0 : strictRows.length = 0 := by
            have h1 : strictWits.length = 0 := List.isEmpty_iff_length_eq_zero.mp hempty
            simpa [strictWits] using h1
          have hxInt_eq : xInt = x0 := by simp [xInt, hempty]
          refine ⟨by simpa [hxInt_eq] using hx0_feasQ, fun r ↦ absurd r.isLt (by omega)⟩
        · have hlen_pos : 0 < strictWits.length := by
            cases hsw : strictWits with
            | nil => simp [hsw] at hempty
            | cons _ _ => simp
          have hs_posQ : (0 : ℚ) < (strictWits.length : ℚ) := Nat.cast_pos.mpr hlen_pos
          have hxInt_get : ∀ j : Fin P.numCols,
              xInt.getD j.val 0 =
                (∑ s : Fin strictRows.length,
                  (strictWits[s.val]'(by simp [strictWits])).getD j.val 0) /
                  (strictWits.length : ℚ) := by
            intro j
            have h1 : xInt.getD j.val 0 =
                ratListSum (strictWits.map fun v ↦ v.getD j.val 0) / (strictWits.length : ℚ) := by
              dsimp only [xInt]
              simp only [hempty, Bool.false_eq_true, ↓reduceIte]
              exact getD_map_range_ah2 _ _ _ 0 j.isLt
            rw [h1, ratListSum_eq_sum]
            congr 1
            have hsum_list : ∀ (l : List (List ℚ)),
                (l.map fun v ↦ v.getD j.val 0).sum =
                  ∑ s : Fin l.length, l[s.val].getD j.val 0 := by
              intro l
              induction l with
              | nil => simp
              | cons hd tl ih =>
                rw [List.map_cons, List.sum_cons, ih]
                simp [Fin.sum_univ_succ]
            rw [hsum_list strictWits]
            have hlen_eq : strictWits.length = strictRows.length := List.length_map _
            exact Finset.sum_equiv (finCongr hlen_eq) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
          have hwit_prop : ∀ s : Fin strictRows.length,
              let v : Fin P.numCols → ℚ :=
                fun j ↦ (strictWits[s.val]'(by simp [strictWits])).getD j.val 0
              P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ v ≤ (fun i ↦ (P.toRhs i : ℚ)) ∧
              (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ v)
                ⟨strictRows[s.val], ((hstrictRows_mem _).mp (List.getElem_mem s.isLt)).1⟩ <
                (P.toRhs ⟨strictRows[s.val],
                  ((hstrictRows_mem _).mp (List.getElem_mem s.isLt)).1⟩ : ℚ) := by
            intro s
            have hmem := (hstrictRows_mem strictRows[s.val]).mp (List.getElem_mem s.isLt)
            obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp hmem.2
            have hv_eq : strictWits[s.val]'(by simp [strictWits]) = ws := by
              dsimp only [strictWits]
              rw [List.getElem_map, hwits_get ⟨strictRows[s.val], hmem.1⟩, hw]; rfl
            simpa [hv_eq] using (rowWitness_spec P hfeasQ ⟨strictRows[s.val], hmem.1⟩).1 ws hw
          have hmul_avg : ∀ i : Fin P.numRows,
              (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ xInt.getD j.val 0)) i =
                (∑ s : Fin strictRows.length,
                  (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
                    fun j ↦ (strictWits[s.val]'(by simp [strictWits])).getD j.val 0)
                      i) / (strictWits.length : ℚ) := by
            intro i
            simp only [mulVec, dotProduct, Matrix.map_apply, hxInt_get]
            have hstep1 : ∑ j : Fin P.numCols, (P.toMatrix i j : ℚ) *
                ((∑ s : Fin strictRows.length,
                  (strictWits[s.val]'(by simp [strictWits])).getD j.val 0) /
                  (strictWits.length : ℚ)) =
                (∑ j : Fin P.numCols, ∑ s : Fin strictRows.length,
                  (P.toMatrix i j : ℚ) *
                    (strictWits[s.val]'(by simp [strictWits])).getD j.val 0) /
                  (strictWits.length : ℚ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← mul_div_assoc, Finset.mul_sum]
            rw [hstep1, Finset.sum_comm]
          constructor
          · intro i
            rw [hmul_avg i, div_le_iff₀ hs_posQ]
            have hle : ∑ s : Fin strictRows.length,
                (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
                  fun j ↦ (strictWits[s.val]'(by simp [strictWits])).getD j.val 0) i ≤
                ∑ _s : Fin strictRows.length, (P.toRhs i : ℚ) :=
              Finset.sum_le_sum fun s _ ↦ (hwit_prop s).1 i
            refine hle.trans_eq ?_
            simp [strictWits, mul_comm]
          · intro r
            set ir : Fin P.numRows :=
              ⟨strictRows[r.val], ((hstrictRows_mem _).mp (List.getElem_mem r.isLt)).1⟩
            rw [hmul_avg ir, div_lt_iff₀ hs_posQ]
            have hlt : ∑ s : Fin strictRows.length,
                (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun j ↦
                  (strictWits[s.val]'(by simp [strictWits])).getD j.val 0) ir <
                ∑ _s : Fin strictRows.length, (P.toRhs ir : ℚ) :=
              Finset.sum_lt_sum (fun s _ ↦ (hwit_prop s).1 ir)
                ⟨r, Finset.mem_univ r, (hwit_prop r).2⟩
            refine hlt.trans_eq ?_
            simp [strictWits, mul_comm]
      -- Show `ratSolve ⟨KRat, rhsRat⟩` returns `some wInt` lifting `xInt`.
      have hKRat_mat : KRat.toMatrix = K.map (Int.cast : ℤ → ℚ) :=
        (intTableToRatTable_toMatrix ⟨P.numCols, d', sol.basis⟩).trans (by ext i j; rfl)
      have hrhsRat_get : ∀ t : Fin P.numCols, rhsRat.getD t.val 0 = xInt.getD t.val 0 - z0Q t :=
        fun t ↦ getD_map_range_ah2 _ _ _ 0 t.isLt
      obtain ⟨wEx, hwEx_eq, _⟩ := (hbijQ (fun t ↦ xInt.getD t.val 0)).mp hxInt_feas_strict.1
      have hratK := ratSolve_spec ⟨KRat, rhsRat⟩
      rcases hsolW : (ratSolve ⟨KRat, rhsRat⟩).solution with _ | wList
      · exfalso
        apply hratK.2.mp hsolW
        refine ⟨wEx, funext fun t ↦ ?_⟩
        rw [hKRat_mat, hrhsRat_get t]
        have ht := congrFun hwEx_eq t
        dsimp only [Pi.add_apply] at ht
        linarith
      · obtain ⟨hwList_len, hwList_eq⟩ := hratK.1 wList hsolW
        have hwInt_eq : wInt = wList := by simp [wInt, hsolW]
        have hxInt_from_wInt : (fun t : Fin P.numCols ↦ xInt.getD t.val 0) =
            z0Q + K.map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin d' ↦ wInt.getD j.val 0) := by
          funext t
          have ht := congrFun hwList_eq t
          change (KRat.toMatrix *ᵥ fun j : Fin d' ↦ wList.getD j.val 0) t =
            rhsRat.getD t.val 0 at ht
          rw [hKRat_mat, hrhsRat_get t, ← hwInt_eq] at ht
          simp only [Pi.add_apply]; linarith
        have hwInt_strict : ∀ r : Fin strictRows.length,
            (red.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun j ↦ wInt.getD j.val 0) r <
              (red.toRhs r : ℚ) := by
          intro r
          obtain ⟨h1, h2⟩ := hred_rowF (F := ℚ) r (fun j ↦ wInt.getD j.val 0)
          have hst := hxInt_feas_strict.2 r
          rw [hxInt_from_wInt, mulVec_add, Pi.add_apply] at hst
          rw [h1, h2]; linarith
        refine ⟨fun res hres ↦ ?_, fun h ↦ by cases h⟩
        cases hres
        have hstrict_le : strictRows.length ≤ P.numRows := by
          simpa [strictRows] using List.length_filter_le (fun i ↦ (wits.getD i none).isSome)
            (List.range P.numRows)
        exact ⟨hstrict_le, hdim_le, hz0_len, hK_len, hK_cols, by rw [hwInt_eq]; exact hwList_len,
          hK_inj, hbijZ, hbijQ, hbijR, hwInt_strict⟩

/-- When `affineHullReduce P` returns a `0`-dimensional affine hull, `res.origin` is already an
exact integer feasible solution of `P`. -/
theorem affineHullReduce_dim_zero (P : IntLPIneq) {res : AffineHullResult}
    (hres : affineHullReduce P = some res) (h0 : res.reduced.numCols = 0) :
    P.toMatrix *ᵥ listToIntVec P.numCols res.origin ≤ P.toRhs := by
  have hspec := (affineHullReduce_spec P).1 res hres
  have hbijZ := hspec.2.2.2.2.2.2.2.1
  have hstrict := hspec.2.2.2.2.2.2.2.2.2.2
  refine (hbijZ (listToIntVec P.numCols res.origin)).mpr ⟨0, ?_, fun r ↦ ?_⟩
  · simp
  · have hr := hstrict r
    have hmul0 : (res.reduced.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
        fun j : Fin res.reduced.numCols ↦ res.interior.getD j.val 0) r = 0 := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
    rw [hmul0] at hr
    have hr0 : (0 : ℤ) < res.reduced.toRhs r := by exact_mod_cast hr
    have hz0 : (res.reduced.toMatrix *ᵥ (0 : Fin res.reduced.numCols → ℤ)) r = 0 := by
      simp [mulVec_zero]
    rw [hz0]; exact le_of_lt hr0

end AffineHullDef

/-! ### Multi-tape Turing machine polynomial-time certification -/

section AffineHullPoly

private lemma decRowRhs_poly :
    ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ decRowRhs p.1 p.2)
      (encPair IntLPIneq.enc encUnary) IntLPIneq.enc := by
  let encIn := encPair IntLPIneq.enc encUnary
  have hm : ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ p.1.numRows) encIn encUnary :=
    IntLPIneq.enc_numRows_polyTime (fst _ _)
  have hn : ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ p.1.numCols) encIn encUnary :=
    IntLPIneq.enc_numCols_polyTime (fst _ _)
  have hrows : ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ p.1.rows)
      encIn (encList (encList encIntBin)) :=
    IntLPIneq.enc_rows_polyTime (fst _ _)
  have hrhsP : ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ p.1.rhs) encIn (encList encIntBin) :=
    IntLPIneq.enc_rhs_polyTime (fst _ _)
  have hrhs : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦ (List.range p.1.numRows).map fun r ↦
        if r == p.2 then p.1.rhs.getD r 0 - 1 else p.1.rhs.getD r 0)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hm) ?_
    have hcond : ComputableInPolyTime (fun q : (IntLPIneq × ℕ) × ℕ ↦ q.2 == q.1.2)
        (encPair encIn encUnary) encBool :=
      unary_beq (snd encIn encUnary) ((fst encIn encUnary).snd')
    have hval := listGetDWithInput (hrhsP.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ)
    exact hcond.ite (intBin_sub' hval (const 1)) hval
  exact IntLPIneq.enc_mk_polyTime hm hn hrows hrhs

private def rowWitnessBody (q : (IntLPIneq × ℕ) × List ℚ) : Option (List ℚ) :=
  let val : ℚ := ratListSum ((List.range q.1.1.numCols).map fun j ↦
    ((q.1.1.rows.getD q.1.2 []).getD j 0 : ℚ) * q.2.getD j 0)
  if decide (val < (q.1.1.rhs.getD q.1.2 0 : ℚ)) then some q.2 else none

private lemma rowWitnessBody_poly :
    ComputableInPolyTime rowWitnessBody
      (encPair (encPair IntLPIneq.enc encUnary) (encList encRat))
      (encOption (encList encRat)) := by
  let encIn := encPair IntLPIneq.enc encUnary
  let encW := encPair encIn (encList encRat)
  have hn := IntLPIneq.enc_numCols_polyTime (fst IntLPIneq.enc encUnary)
  have hrows := IntLPIneq.enc_rows_polyTime (fst IntLPIneq.enc encUnary)
  have hrhs := IntLPIneq.enc_rhs_polyTime (fst IntLPIneq.enc encUnary)
  have hval : ComputableInPolyTime
      (fun q : (IntLPIneq × ℕ) × List ℚ ↦
        ratListSum ((List.range q.1.1.numCols).map fun j ↦
          ((q.1.1.rows.getD q.1.2 []).getD j 0 : ℚ) * q.2.getD j 0))
      encW encRat := by
    refine ratListSum_poly.comp
      (mapWithInput (unary_range' (hn.comp (fst encIn (encList encRat)))) ?_)
    have hrow := listGetDWithInput (hrows.comp (fst encW encUnary).fst')
      ((fst encW encUnary).fst').snd' ([] : List ℤ)
    have haij := rat_intCast.comp (listGetDWithInput hrow (snd encW encUnary) (0 : ℤ))
    have hxj := listGetDWithInput ((fst encW encUnary).snd') (snd encW encUnary) (0 : ℚ)
    exact rat_mul' haij hxj
  have hbi := rat_intCast.comp
    (listGetDWithInput (hrhs.comp (fst encIn (encList encRat)))
      ((fst encIn (encList encRat)).snd') (0 : ℤ))
  exact (rat_lt' hval hbi).ite
    ((optionSome (encList encRat)).comp (snd encIn (encList encRat))) (const none)

private lemma rowWitness_poly :
    ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ rowWitness p.1 p.2)
      (encPair IntLPIneq.enc encUnary) (encOption (encList encRat)) := by
  let encIn := encPair IntLPIneq.enc encUnary
  have hn := IntLPIneq.enc_numCols_polyTime (fst IntLPIneq.enc encUnary)
  have hrows := IntLPIneq.enc_rows_polyTime (fst IntLPIneq.enc encUnary)
  have hnegRow : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦
        (List.range p.1.numCols).map fun j ↦ -((p.1.rows.getD p.2 []).getD j 0))
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hn) ?_
    have hrow := listGetDWithInput (hrows.comp (fst encIn encUnary))
      ((fst encIn encUnary).snd') ([] : List ℤ)
    exact intBin_neg.comp (listGetDWithInput hrow (snd encIn encUnary) (0 : ℤ))
  have hopt := lpOptimize_poly.comp ((fst IntLPIneq.enc encUnary).prod hnegRow)
  have hfall := lpFindSolution_poly.comp decRowRhs_poly
  have hfull := optionElimWithInput hopt hfall
    (body := fun p xi ↦ rowWitnessBody (p, xi)) rowWitnessBody_poly
  have hfun : (fun p : IntLPIneq × ℕ ↦ rowWitness p.1 p.2) =
      fun p : IntLPIneq × ℕ ↦
        Option.elim (lpOptimize p.1 ((List.range p.1.numCols).map fun j ↦
          -((p.1.rows.getD p.2 []).getD j 0)))
          (lpFindSolution (decRowRhs p.1 p.2))
          fun xi ↦ rowWitnessBody (p, xi) := by
    funext ⟨P, i⟩; unfold rowWitness; rfl
  rwa [hfun]

private def ahStage1Step (q : (IntLPIneq × List ℚ) × List (Option (List ℚ))) :
    (IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ) :=
  let eqRows := (List.range q.1.1.numRows).filter fun i ↦ (q.2.getD i none).isNone
  let strictRows := (List.range q.1.1.numRows).filter fun i ↦ (q.2.getD i none).isSome
  (q.1, (q.2, (eqRows, strictRows)))

private def ahWits (p : IntLPIneq × List ℚ) :
    (IntLPIneq × List ℚ) × List (Option (List ℚ)) :=
  (p, (List.range p.1.numRows).map fun i ↦ rowWitness p.1 i)

private def ahStage1 (p : IntLPIneq × List ℚ) :
    (IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ) :=
  ahStage1Step (ahWits p)

private def ahBuildResult
    (q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol) :
    Option AffineHullResult :=
  let P := q.1.1.1
  let x0 := q.1.1.2
  let wits := q.1.2.1
  let strictRows := q.1.2.2.2
  let sol := q.2
  let d' := sol.dim
  let redRows : List (List ℤ) := strictRows.map fun i ↦
    (List.range d').map fun j ↦
      ((List.range P.numCols).map fun t ↦
        (P.rows.getD i []).getD t 0 * (sol.basis.getD t []).getD j 0).sum
  let redRhs : List ℤ := strictRows.map fun i ↦
    P.rhs.getD i 0 -
      ((List.range P.numCols).map fun t ↦
        (P.rows.getD i []).getD t 0 * sol.origin.getD t 0).sum
  let red : IntLPIneq := ⟨strictRows.length, d', redRows, redRhs⟩
  let strictWits : List (List ℚ) := strictRows.map fun i ↦ (wits.getD i none).getD x0
  let xInt : List ℚ :=
    if strictWits.isEmpty then x0
    else (List.range P.numCols).map fun j ↦
      ratListSum (strictWits.map fun v ↦ v.getD j 0) / (strictWits.length : ℚ)
  let KRat : RatTable := intTableToRatTable ⟨P.numCols, d', sol.basis⟩
  let rhsRat : List ℚ :=
    (List.range P.numCols).map fun t ↦ xInt.getD t 0 - (sol.origin.getD t 0 : ℚ)
  let wInt : List ℚ := (ratSolve ⟨KRat, rhsRat⟩).solution.getD (List.replicate d' 0)
  some ⟨red, sol.origin, sol.basis, wInt⟩

private def ahStage2 (s : (IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) :
    Option AffineHullResult :=
  let P := s.1.1
  let eqRows := s.2.2.1
  let E : IntTable :=
    ⟨eqRows.length, P.numCols,
      eqRows.map fun i ↦ (List.range P.numCols).map fun j ↦ (P.rows.getD i []).getD j 0⟩
  let f : List ℤ := eqRows.map fun i ↦ P.rhs.getD i 0
  Option.elim (solveIntEqSystem E f) none fun sol ↦ ahBuildResult (s, sol)

private lemma ahStage1Step_poly :
    ComputableInPolyTime ahStage1Step
      (encPair (encPair IntLPIneq.enc (encList encRat)) (encList (encOption (encList encRat))))
      (encPair (encPair IntLPIneq.enc (encList encRat))
        (encPair (encList (encOption (encList encRat)))
          (encPair (encList encUnary) (encList encUnary)))) := by
  let encA := encPair IntLPIneq.enc (encList encRat)
  let encB := encPair encA (encList (encOption (encList encRat)))
  have hm := IntLPIneq.enc_numRows_polyTime (fst IntLPIneq.enc (encList encRat))
  have hB_m : ComputableInPolyTime (fun q : _ × _ ↦ q.1.1.numRows) encB encUnary :=
    hm.comp (fst encA (encList (encOption (encList encRat))))
  have heqRows : ComputableInPolyTime
      (fun q : (IntLPIneq × List ℚ) × List (Option (List ℚ)) ↦
        (List.range q.1.1.numRows).filter fun i ↦ (q.2.getD i none).isNone)
      encB (encList encUnary) := by
    refine filterWithInput (unary_range' hB_m) ?_
    have hg := listGetDWithInput ((snd encA (encList (encOption (encList encRat)))).comp
      (fst encB encUnary)) (snd encB encUnary) (none : Option (List ℚ))
    have hisNone : ComputableInPolyTime (fun o : Option (List ℚ) ↦ o.isNone)
        (encOption (encList encRat)) encBool :=
      (optionElimWithInput (id' (encIn := encOption (encList encRat))) (const true)
        (body := fun _ _ ↦ false) (const false)).of_enc_eq fun o ↦ by cases o <;> rfl
    exact hisNone.comp hg
  have hstrictRows : ComputableInPolyTime
      (fun q : (IntLPIneq × List ℚ) × List (Option (List ℚ)) ↦
        (List.range q.1.1.numRows).filter fun i ↦ (q.2.getD i none).isSome)
      encB (encList encUnary) := by
    refine filterWithInput (unary_range' hB_m) ?_
    have hg := listGetDWithInput ((snd encA (encList (encOption (encList encRat)))).comp
      (fst encB encUnary)) (snd encB encUnary) (none : Option (List ℚ))
    have hisSome : ComputableInPolyTime (fun o : Option (List ℚ) ↦ o.isSome)
        (encOption (encList encRat)) encBool :=
      (optionElimWithInput (id' (encIn := encOption (encList encRat))) (const false)
        (body := fun _ _ ↦ true) (const true)).of_enc_eq fun o ↦ by cases o <;> rfl
    exact hisSome.comp hg
  exact (fst encA _).prod ((snd encA _).prod (heqRows.prod hstrictRows))

private lemma ahWits_poly :
    ComputableInPolyTime ahWits
      (encPair IntLPIneq.enc (encList encRat))
      (encPair (encPair IntLPIneq.enc (encList encRat))
        (encList (encOption (encList encRat)))) := by
  let encA := encPair IntLPIneq.enc (encList encRat)
  have hm := IntLPIneq.enc_numRows_polyTime (fst IntLPIneq.enc (encList encRat))
  have hwits : ComputableInPolyTime
      (fun p : IntLPIneq × List ℚ ↦ (List.range p.1.numRows).map fun i ↦ rowWitness p.1 i)
      encA (encList (encOption (encList encRat))) :=
    mapWith rowWitness_poly (fst IntLPIneq.enc (encList encRat)) (unary_range' hm)
  exact (id' (encIn := encA)).prod hwits

private lemma ahStage1_poly :
    ComputableInPolyTime ahStage1
      (encPair IntLPIneq.enc (encList encRat))
      (encPair (encPair IntLPIneq.enc (encList encRat))
        (encPair (encList (encOption (encList encRat)))
          (encPair (encList encUnary) (encList encUnary)))) :=
  ahStage1Step_poly.comp ahWits_poly

private lemma ahBuildResult_poly :
    ComputableInPolyTime ahBuildResult
      (encPair
        (encPair (encPair IntLPIneq.enc (encList encRat))
          (encPair (encList (encOption (encList encRat)))
            (encPair (encList encUnary) (encList encUnary))))
        IntEqSol.enc)
      (encOption AffineHullResult.enc) := by
  let encA := encPair IntLPIneq.enc (encList encRat)
  let encS := encPair encA (encPair (encList (encOption (encList encRat)))
    (encPair (encList encUnary) (encList encUnary)))
  let encQ := encPair encS IntEqSol.enc
  have hP : ComputableInPolyTime (fun q : _ × IntEqSol ↦ q.1.1.1) encQ IntLPIneq.enc :=
    ((fst encS IntEqSol.enc).fst').fst'
  have hx0 : ComputableInPolyTime (fun q : _ × IntEqSol ↦ q.1.1.2) encQ (encList encRat) :=
    ((fst encS IntEqSol.enc).fst').snd'
  have hwits : ComputableInPolyTime (fun q : _ × IntEqSol ↦ q.1.2.1)
      encQ (encList (encOption (encList encRat))) :=
    ((fst encS IntEqSol.enc).snd').fst'
  have hstrict : ComputableInPolyTime (fun q : _ × IntEqSol ↦ q.1.2.2.2) encQ (encList encUnary) :=
    (((fst encS IntEqSol.enc).snd').snd').snd'
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hProws := IntLPIneq.enc_rows_polyTime hP
  have hPrhs := IntLPIneq.enc_rhs_polyTime hP
  have hd' := IntEqSol.enc_dim_polyTime (snd encS IntEqSol.enc)
  have horig := IntEqSol.enc_origin_polyTime (snd encS IntEqSol.enc)
  have hbas := IntEqSol.enc_basis_polyTime (snd encS IntEqSol.enc)
  have hredRows : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        q.1.2.2.2.map fun i ↦ (List.range q.2.dim).map fun j ↦
          ((List.range q.1.1.1.numCols).map fun t ↦
            (q.1.1.1.rows.getD i []).getD t 0 * (q.2.basis.getD t []).getD j 0).sum)
      encQ (encList (encList encIntBin)) := by
    refine mapWithInput hstrict ?_
    let encQI := encPair encQ encUnary
    refine mapWithInput (unary_range' (hd'.comp (fst encQ encUnary))) ?_
    let encQIJ := encPair encQI encUnary
    refine intBin_sum.comp (mapWithInput (unary_range' (hn.comp (fst encQI encUnary).fst')) ?_)
    have hrow := listGetDWithInput (hProws.comp ((fst encQIJ encUnary).fst').fst')
      ((fst encQIJ encUnary).fst').snd' ([] : List ℤ)
    have hait := listGetDWithInput hrow (snd encQIJ encUnary) (0 : ℤ)
    have hKt := listGetDWithInput (hbas.comp ((fst encQIJ encUnary).fst').fst')
      (snd encQIJ encUnary) ([] : List ℤ)
    have hKtj := listGetDWithInput hKt (fst encQIJ encUnary).snd' (0 : ℤ)
    exact intBin_mul' hait hKtj
  have hredRhs : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        q.1.2.2.2.map fun i ↦ q.1.1.1.rhs.getD i 0 -
          ((List.range q.1.1.1.numCols).map fun t ↦
            (q.1.1.1.rows.getD i []).getD t 0 * q.2.origin.getD t 0).sum)
      encQ (encList encIntBin) := by
    refine mapWithInput hstrict ?_
    let encQI := encPair encQ encUnary
    have hbi := listGetDWithInput (hPrhs.comp (fst encQ encUnary)) (snd encQ encUnary) (0 : ℤ)
    have hsum : ComputableInPolyTime
        (fun x : _ × ℕ ↦ ((List.range x.1.1.1.1.numCols).map fun t ↦
          (x.1.1.1.1.rows.getD x.2 []).getD t 0 * x.1.2.origin.getD t 0).sum)
        encQI encIntBin := by
      refine intBin_sum.comp (mapWithInput (unary_range' (hn.comp (fst encQ encUnary))) ?_)
      have hrow := listGetDWithInput (hProws.comp (fst encQI encUnary).fst')
        (fst encQI encUnary).snd' ([] : List ℤ)
      have hait := listGetDWithInput hrow (snd encQI encUnary) (0 : ℤ)
      have hz0t := listGetDWithInput (horig.comp (fst encQI encUnary).fst')
        (snd encQI encUnary) (0 : ℤ)
      exact intBin_mul' hait hz0t
    exact intBin_sub' hbi hsum
  have hred := IntLPIneq.enc_mk_polyTime ((length_list encUnary).comp hstrict) hd' hredRows hredRhs
  have hstrictWits : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        q.1.2.2.2.map fun i ↦ (q.1.2.1.getD i none).getD q.1.1.2)
      encQ (encList (encList encRat)) := by
    refine mapWithInput hstrict ?_
    have hwi := listGetDWithInput (hwits.comp (fst encQ encUnary)) (snd encQ encUnary)
      (none : Option (List ℚ))
    have hgetD := optionElimWithInput hwi (hx0.comp (fst encQ encUnary))
      (body := fun _ v ↦ v) (snd (encPair encQ encUnary) (encList encRat))
    exact hgetD.of_enc_eq fun x ↦ congrArg (encList encRat) <| by
      change (x.1.1.2.1.getD x.2 none).getD x.1.1.1.2 =
        (x.1.1.2.1.getD x.2 none).elim x.1.1.1.2 fun v ↦ v
      cases x.1.1.2.1.getD x.2 none <;> rfl
  let encQW := encPair encQ (encList (encList encRat))
  have hxInt : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        let sw := q.1.2.2.2.map fun i ↦ (q.1.2.1.getD i none).getD q.1.1.2
        if sw.isEmpty then q.1.1.2
        else (List.range q.1.1.1.numCols).map fun j ↦
          ratListSum (sw.map fun v ↦ v.getD j 0) / (sw.length : ℚ))
      encQ (encList encRat) := by
    have hstep : ComputableInPolyTime
        (fun x : _ × List (List ℚ) ↦
          if x.2.isEmpty then x.1.1.1.2
          else (List.range x.1.1.1.1.numCols).map fun j ↦
            ratListSum (x.2.map fun v ↦ v.getD j 0) / (x.2.length : ℚ))
        encQW (encList encRat) := by
      have hempty := (listIsEmpty' (encList encRat)).comp (snd encQ (encList (encList encRat)))
      have havg : ComputableInPolyTime
          (fun x : _ × List (List ℚ) ↦ (List.range x.1.1.1.1.numCols).map fun j ↦
            ratListSum (x.2.map fun v ↦ v.getD j 0) / (x.2.length : ℚ))
          encQW (encList encRat) := by
        refine mapWithInput (unary_range' (hn.comp (fst encQ _))) ?_
        let encQWJ := encPair encQW encUnary
        have hsum : ComputableInPolyTime
            (fun y : _ × ℕ ↦ ratListSum (y.1.2.map fun v ↦ v.getD y.2 0)) encQWJ encRat :=
          ratListSum_poly.comp
            (mapWithInput ((snd encQ _).comp (fst encQW encUnary))
              (listGetDWithInput (snd encQWJ (encList encRat)) (fst encQWJ (encList encRat)).snd'
                (0 : ℚ)))
        have hlenQ : ComputableInPolyTime (fun y : _ × ℕ ↦ (y.1.2.length : ℚ)) encQWJ encRat :=
          rat_natCast.comp (unary_to_binary.comp
            ((length_list (encList encRat)).comp ((snd encQ _).comp (fst encQW encUnary))))
        exact rat_div' hsum hlenQ
      exact hempty.ite (hx0.comp (fst encQ _)) havg
    exact hstep.comp (id'.prod hstrictWits)
  have hKRat : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        intTableToRatTable ⟨q.1.1.1.numCols, q.2.dim, q.2.basis⟩)
      encQ RatTable.enc := by
    have hrowsQ : ComputableInPolyTime
        (fun q : _ × IntEqSol ↦ q.2.basis.map (List.map fun z : ℤ ↦ (z : ℚ)))
        encQ (encList (encList encRat)) :=
      mapWithInput hbas
        (mapWithInput (snd encQ (encList encIntBin))
          (rat_intCast.comp (snd (encPair encQ (encList encIntBin)) encIntBin)))
    exact RatTable.enc_mk_polyTime hn hd' hrowsQ
  have hrhsRat : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        let sw := q.1.2.2.2.map fun i ↦ (q.1.2.1.getD i none).getD q.1.1.2
        let xInt :=
          if sw.isEmpty then q.1.1.2
          else (List.range q.1.1.1.numCols).map fun j ↦
            ratListSum (sw.map fun v ↦ v.getD j 0) / (sw.length : ℚ)
        (List.range q.1.1.1.numCols).map fun t ↦ xInt.getD t 0 - (q.2.origin.getD t 0 : ℚ))
      encQ (encList encRat) := by
    have hstep : ComputableInPolyTime
        (fun x : _ × List ℚ ↦ (List.range x.1.1.1.1.numCols).map fun t ↦
          x.2.getD t 0 - (x.1.2.origin.getD t 0 : ℚ))
        (encPair encQ (encList encRat)) (encList encRat) := by
      let encQX := encPair encQ (encList encRat)
      refine mapWithInput (unary_range' (hn.comp (fst encQ _))) ?_
      have hxt := listGetDWithInput ((snd encQ _).comp (fst encQX encUnary))
        (snd encQX encUnary) (0 : ℚ)
      have hz0t := rat_intCast.comp
        (listGetDWithInput (horig.comp (fst encQX encUnary).fst') (snd encQX encUnary) (0 : ℤ))
      exact rat_sub' hxt hz0t
    exact hstep.comp (id'.prod hxInt)
  have hsolW : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        let sw := q.1.2.2.2.map fun i ↦ (q.1.2.1.getD i none).getD q.1.1.2
        let xInt :=
          if sw.isEmpty then q.1.1.2
          else (List.range q.1.1.1.numCols).map fun j ↦
            ratListSum (sw.map fun v ↦ v.getD j 0) / (sw.length : ℚ)
        (ratSolve ⟨intTableToRatTable ⟨q.1.1.1.numCols, q.2.dim, q.2.basis⟩,
          (List.range q.1.1.1.numCols).map fun t ↦
            xInt.getD t 0 - (q.2.origin.getD t 0 : ℚ)⟩).solution)
      encQ (encOption (encList encRat)) :=
    LinearSolveResult.enc_solution_polyTime
      (ratSolve_computableInPolyTime.comp (LinearSystemInput.enc_mk_polyTime hKRat hrhsRat))
  have hrep0 : ComputableInPolyTime (fun q : _ × IntEqSol ↦ List.replicate q.2.dim (0 : ℚ))
      encQ (encList encRat) := by
    have hmap : ComputableInPolyTime
        (fun q : _ × IntEqSol ↦ (List.range q.2.dim).map fun _ ↦ (0 : ℚ)) encQ (encList encRat) :=
      mapWithInput (unary_range' hd') (const (0 : ℚ))
    exact hmap.of_enc_eq fun q ↦ congrArg (encList encRat) (by simp [List.map_const'])
  have hwInt : ComputableInPolyTime
      (fun q : ((IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ)) × IntEqSol ↦
        let sw := q.1.2.2.2.map fun i ↦ (q.1.2.1.getD i none).getD q.1.1.2
        let xInt :=
          if sw.isEmpty then q.1.1.2
          else (List.range q.1.1.1.numCols).map fun j ↦
            ratListSum (sw.map fun v ↦ v.getD j 0) / (sw.length : ℚ)
        (ratSolve ⟨intTableToRatTable ⟨q.1.1.1.numCols, q.2.dim, q.2.basis⟩,
          (List.range q.1.1.1.numCols).map fun t ↦
            xInt.getD t 0 - (q.2.origin.getD t 0 : ℚ)⟩).solution.getD (List.replicate q.2.dim 0))
      encQ (encList encRat) := by
    have helim := optionElimWithInput hsolW hrep0 (body := fun _ v ↦ v)
      (snd encQ (encList encRat))
    exact helim.of_enc_eq fun q ↦ by
      dsimp only
      cases (ratSolve ⟨intTableToRatTable ⟨q.1.1.1.numCols, q.2.dim, q.2.basis⟩,
        (List.range q.1.1.1.numCols).map fun t ↦ _⟩).solution <;> rfl
  exact (optionSome AffineHullResult.enc).comp
    (AffineHullResult.enc_mk_polyTime hred horig hbas hwInt)

private lemma ahStage2_poly :
    ComputableInPolyTime ahStage2
      (encPair (encPair IntLPIneq.enc (encList encRat))
        (encPair (encList (encOption (encList encRat)))
          (encPair (encList encUnary) (encList encUnary))))
      (encOption AffineHullResult.enc) := by
  let encA := encPair IntLPIneq.enc (encList encRat)
  let encS := encPair encA (encPair (encList (encOption (encList encRat)))
    (encPair (encList encUnary) (encList encUnary)))
  have hP : ComputableInPolyTime (fun s : _ × _ ↦ s.1.1) encS IntLPIneq.enc := (fst encA _).fst'
  have heqRows : ComputableInPolyTime (fun s : _ × _ ↦ s.2.2.1) encS (encList encUnary) :=
    ((snd encA _).snd').fst'
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hProws := IntLPIneq.enc_rows_polyTime hP
  have hPrhs := IntLPIneq.enc_rhs_polyTime hP
  have hErows : ComputableInPolyTime
      (fun s : (IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ) ↦
        s.2.2.1.map fun i ↦ (List.range s.1.1.numCols).map fun j ↦ (s.1.1.rows.getD i []).getD j 0)
      encS (encList (encList encIntBin)) := by
    refine mapWithInput heqRows ?_
    let encSI := encPair encS encUnary
    refine mapWithInput (unary_range' (hn.comp (fst encS encUnary))) ?_
    have hrow := listGetDWithInput (hProws.comp (fst encSI encUnary).fst')
      (fst encSI encUnary).snd' ([] : List ℤ)
    exact listGetDWithInput hrow (snd encSI encUnary) (0 : ℤ)
  have hE := IntTable.enc_mk_polyTime ((length_list encUnary).comp heqRows) hn hErows
  have hf : ComputableInPolyTime
      (fun s : (IntLPIneq × List ℚ) × (List (Option (List ℚ)) × List ℕ × List ℕ) ↦
        s.2.2.1.map fun i ↦ s.1.1.rhs.getD i 0)
      encS (encList encIntBin) :=
    mapWithInput heqRows
      (listGetDWithInput (hPrhs.comp (fst encS encUnary)) (snd encS encUnary) (0 : ℤ))
  have hsys := solveIntEqSystem_poly.comp (hE.prod hf)
  exact optionElimWithInput hsys (const none)
    (body := fun s sol ↦ ahBuildResult (s, sol)) ahBuildResult_poly

/-- `affineHullReduce` is computable in polynomial time on multi-tape Turing machines. -/
theorem affineHullReduce_poly :
    ComputableInPolyTime affineHullReduce IntLPIneq.enc (encOption AffineHullResult.enc) := by
  have hcomp := ahStage2_poly.comp ahStage1_poly
  have hfull := optionElimWithInput lpFindSolution_poly (const none)
    (body := fun P x0 ↦ ahStage2 (ahStage1 (P, x0))) hcomp
  have hfun : affineHullReduce = fun P ↦
      Option.elim (lpFindSolution P) none fun x0 ↦ ahStage2 (ahStage1 (P, x0)) := by
    funext P
    unfold affineHullReduce
    cases lpFindSolution P with
    | none => rfl
    | some x0 =>
      dsimp only [Option.elim_some, ahStage2, ahStage1, ahWits, ahStage1Step, ahBuildResult]
  rwa [hfun]

end AffineHullPoly

end Papers.arxiv_2409_03681
