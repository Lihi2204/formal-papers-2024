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

public import Papers.arxiv_2409_03681.AffineHull
public import Papers.arxiv_2409_03681.SimplexRounding
public import Papers.arxiv_2409_03681.KannanHKZ
public import Papers.arxiv_2409_03681.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegerSolution
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Algebraic and Lattice Primitives for Lenstra–Kannan Integer Programming

This module defines the computable building blocks and algebraic specifications used by Kannan's
(1987) `n ^ O(n) * poly(I)`-time, `poly(I)`-space algorithm for integer linear programming in `n`
variables (Theorem 4, `thm:lenstra`, `main.tex:644-650`; the stack-recursion scheme and correctness
proof live in `LenstraKannan.lean`):

1. **Box bounds and objective cuts**: `ineqInputToLP`, `boxBitsOfLP`, `boxBoundOfLP`,
   `addBoxBounds`, `addObjLowerBound`, `checkIntLPFeas`, and `ratFloorInt`, with exact feasibility
   reduction via `Matrix.exists_int_mulVec_le_abs_le`.
2. **Sublattice restriction and lifting**: `identityIntMat`, `combineIntRows`,
   `restrictToSubLattice`, `liftSubLatticeVec`, `liftSubLatticeBasis`, and linear-left-inverse
   boundedness of reduced polytopes.
3. **Denominator clearing, unimodular HKZ lift, and Babai / Kannan branching**: `ratListDenomProd`,
   `matDenomProd`, `scaledColBasis`, `recoverUnimodularRows`, `centerGSCoords`, `argmaxRatIdx`,
   `lkBabaiSol`, and `lkChildSubLattice`.

## Main definitions

* `Papers.arxiv_2409_03681.ineqInputToLP`, `boxBoundOfLP`, `addBoxBounds`, `addObjLowerBound`
* `Papers.arxiv_2409_03681.restrictToSubLattice`, `liftSubLatticeVec`, `liftSubLatticeBasis`
* `Papers.arxiv_2409_03681.scaledColBasis`, `recoverUnimodularRows`, `centerGSCoords`
* `Papers.arxiv_2409_03681.lkBabaiSol`, `lkChildSubLattice`

## Main results

* `Papers.arxiv_2409_03681.exists_box_int_sol_of_int_sol`: box reduction preserving feasibility.
* `Papers.arxiv_2409_03681.restrictToSubLattice_int_iff`, `restrictToSubLattice_real_iff`
* `Papers.arxiv_2409_03681.exists_bound_of_linearIndependent_box`: boundedness of reduced LPs.
* `Papers.arxiv_2409_03681.scaledColBasis_spec`, `recoverUnimodularRows_spec`,
  `centerGSCoords_norm_sq_eq`: exact Gram–Schmidt geometry of Kannan's lattice embedding.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Cslib.Algorithms.LatticeReduction Cslib.Algorithms.StackRecursion
  InnerProductSpace
open scoped BigOperators

section BasicHelpers

private lemma getD_map_range_lk {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma sum_map_range_int_lk (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ t : Fin n, g t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma sum_map_range_rat_lk (n : ℕ) (g : ℕ → ℚ) :
    ((List.range n).map g).sum = ∑ t : Fin n, g t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Exact integer floor `⌊q⌋` of any rational number `q : ℚ`, computed via Euclidean division. -/
@[expose] def ratFloorInt (q : ℚ) : ℤ :=
  q.num.ediv (q.den : ℤ)

/-- `ratFloorInt q` equals `⌊q⌋` over `ℚ`: `(ratFloorInt q : ℚ) ≤ q < (ratFloorInt q : ℚ) + 1`. -/
theorem ratFloorInt_spec (q : ℚ) :
    (ratFloorInt q : ℚ) ≤ q ∧ q < (ratFloorInt q : ℚ) + 1 := by
  set z : ℤ := ratFloorInt q
  have hz : z = q.num.ediv (q.den : ℤ) := rfl
  have hd_posZ : (0 : ℤ) < (q.den : ℤ) := Nat.cast_pos.mpr q.den_pos
  have hd_posQ : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hdiv : (q.den : ℤ) * z + q.num.emod (q.den : ℤ) = q.num := by
    rw [hz]; exact Int.mul_ediv_add_emod q.num (q.den : ℤ)
  have hrem_nn : 0 ≤ q.num.emod (q.den : ℤ) := Int.emod_nonneg q.num (ne_of_gt hd_posZ)
  have hrem_lt : q.num.emod (q.den : ℤ) < (q.den : ℤ) := Int.emod_lt_of_pos q.num hd_posZ
  have hloZ : (q.den : ℤ) * z ≤ q.num := by linarith
  have hhiZ : q.num < (q.den : ℤ) * (z + 1) := by linarith
  have hloQ : (q.den : ℚ) * (z : ℚ) ≤ (q.num : ℚ) := by exact_mod_cast hloZ
  have hhiQ : (q.num : ℚ) < (q.den : ℚ) * ((z : ℚ) + 1) := by exact_mod_cast hhiZ
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq, le_div_iff₀ hd_posQ, div_lt_iff₀ hd_posQ]
  exact ⟨by linarith, by linarith⟩

/-- Convert an `IneqILPInput` (from `Defs.lean`) into an `IntLPIneq` preserving `A x ≤ b`. -/
@[expose] def ineqInputToLP (P : IneqILPInput) : IntLPIneq where
  numRows := P.prog.constraints.length
  numCols := P.prog.numVars
  rows := P.prog.constraints.map (·.coeffs)
  rhs := P.prog.constraints.map (·.rhs)

/-- `ineqInputToLP` preserves dimensions, constraint matrix, and right-hand side identically. -/
theorem ineqInputToLP_spec (P : IneqILPInput) :
    (ineqInputToLP P).numRows = P.numConstraints ∧
    (ineqInputToLP P).numCols = P.numVars ∧
    (ineqInputToLP P).toMatrix = P.toMatrix ∧
    (ineqInputToLP P).toRhs = P.toRhs := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · ext i j
    have hi : i.val < P.prog.constraints.length := i.isLt
    change (((P.prog.constraints.map (·.coeffs)).getD i.val []).getD j.val 0) =
      (P.prog.constraints[i.val]).coeffs.getD j.val 0
    rw [List.getD_eq_getElem (P.prog.constraints.map (·.coeffs)) [] (by simp [hi]),
      List.getElem_map]
  · ext i
    have hi : i.val < P.prog.constraints.length := i.isLt
    change (P.prog.constraints.map (·.rhs)).getD i.val 0 = (P.prog.constraints[i.val]).rhs
    rw [List.getD_eq_getElem (P.prog.constraints.map (·.rhs)) 0 (by simp [hi]),
      List.getElem_map]

/-- Unary bit-length of an explicit box bound for integer feasibility of `P : IntLPIneq`. -/
@[expose] def boxBitsOfLP (P : IntLPIneq) : ℕ :=
  Matrix.nonnegIntSolutionBits P.numRows (2 * P.numCols + P.numRows) (intLPMaxBits P + 2)

/-- Explicit power-of-two box bound `B_box = 2 ^ (boxBitsOfLP P)` dominating
`Matrix.nonnegIntSolutionBound` on `P`. -/
@[expose] def boxBoundOfLP (P : IntLPIneq) : ℕ :=
  twoPowUnary (boxBitsOfLP P)

/-- Append explicit box inequalities `x_j ≤ B_box` and `-x_j ≤ B_box` (`|x_j| ≤ B_box`) to `P`. -/
@[expose] def addBoxBounds (P : IntLPIneq) (B_box : ℕ) : IntLPIneq :=
  let n := P.numCols
  let m := P.numRows
  let origRows := (List.range m).map fun i ↦
    (List.range n).map fun j ↦ (P.rows.getD i []).getD j 0
  let posRows := (List.range n).map fun j ↦
    (List.range n).map fun k ↦ if decide (k = j) then (1 : ℤ) else 0
  let negRows := (List.range n).map fun j ↦
    (List.range n).map fun k ↦ if decide (k = j) then (-1 : ℤ) else 0
  let origRhs := (List.range m).map fun i ↦ P.rhs.getD i 0
  { numRows := m + 2 * n
    numCols := n
    rows := origRows ++ posRows ++ negRows
    rhs := origRhs ++ List.replicate (2 * n) (B_box : ℤ) }

/-- Append the objective lower-bound inequality `-cᵀ x ≤ -bound` (`cᵀ x ≥ bound`) to `P`. -/
@[expose] def addObjLowerBound (P : IntLPIneq) (c : List ℤ) (bound : ℤ) : IntLPIneq :=
  let n := P.numCols
  let m := P.numRows
  let origRows := (List.range m).map fun i ↦
    (List.range n).map fun j ↦ (P.rows.getD i []).getD j 0
  let cutRow := (List.range n).map fun j ↦ -(c.getD j 0)
  let origRhs := (List.range m).map fun i ↦ P.rhs.getD i 0
  { numRows := m + 1
    numCols := n
    rows := origRows ++ [cutRow]
    rhs := origRhs ++ [-bound] }

/-- Decidable feasibility check `A x ≤ b` for an integer list `x`. -/
@[expose] def checkIntLPFeas (P : IntLPIneq) (x : List ℤ) : Bool :=
  (List.range P.numRows).all fun i ↦
    decide (intDotList P.numCols (P.rows.getD i []) x ≤ P.rhs.getD i 0)

/-- `checkIntLPFeas P x = true` iff `listToIntVec P.numCols x` satisfies
`P.toMatrix *ᵥ x ≤ P.toRhs`. -/
theorem checkIntLPFeas_eq_true_iff (P : IntLPIneq) (x : List ℤ) :
    checkIntLPFeas P x = true ↔ P.toMatrix *ᵥ listToIntVec P.numCols x ≤ P.toRhs := by
  unfold checkIntLPFeas
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    rw [intDotList_eq_dotProduct] at hi
    exact hi
  · intro h i hi
    rw [intDotList_eq_dotProduct]
    exact h ⟨i, hi⟩

private lemma foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih => exact (le_max_left init hd).trans (ih (max init hd))

private lemma foldl_max_ge_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (le_max_right init x).trans (foldl_max_ge_init tl _)
    · exact ih htl

private lemma entry_abs_le_two_pow_intLPMaxBits (P : IntLPIneq) :
    (∀ i j, |P.toMatrix i j| ≤ (2 ^ intLPMaxBits P : ℕ)) ∧
    (∀ i, |P.toRhs i| ≤ (2 ^ intLPMaxBits P : ℕ)) := by
  have hmem_bd : ∀ z ∈ P.rows.flatten ++ P.rhs, |z| ≤ (2 ^ intLPMaxBits P : ℕ) := by
    intro z hz
    have hsz : z.natAbs.size ≤ intLPMaxBits P :=
      foldl_max_ge_mem (List.mem_map.mpr ⟨z, hz, rfl⟩)
    have hlt : z.natAbs < 2 ^ intLPMaxBits P :=
      (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hsz)
    rw [← Int.natCast_natAbs]; exact_mod_cast le_of_lt hlt
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · change |(P.rows.getD i.val []).getD j.val 0| ≤ _
    by_cases hi : i.val < P.rows.length
    · rw [List.getD_eq_getElem _ _ hi]
      by_cases hj : j.val < P.rows[i.val].length
      · rw [List.getD_eq_getElem _ _ hj]
        exact hmem_bd _ (List.mem_append_left _
          (List.mem_flatten.mpr ⟨P.rows[i.val], List.getElem_mem hi, List.getElem_mem hj⟩))
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp
  · change |P.rhs.getD i.val 0| ≤ _
    by_cases hi : i.val < P.rhs.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hmem_bd _ (List.mem_append_right _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp

/-- `boxBoundOfLP P` is positive and dominates `Matrix.nonnegIntSolutionBound` for `P`. -/
theorem boxBoundOfLP_ge_nonnegIntSolutionBound (P : IntLPIneq) :
    1 ≤ boxBoundOfLP P ∧
    Matrix.nonnegIntSolutionBound P.numRows (2 * P.numCols + P.numRows)
      (2 ^ intLPMaxBits P + 1) ≤ boxBoundOfLP P := by
  have heq : boxBoundOfLP P = 2 ^ boxBitsOfLP P := twoPowUnary_eq _
  rw [heq]
  refine ⟨Nat.one_le_two_pow, ?_⟩
  have hb1 : 1 ≤ intLPMaxBits P := foldl_max_ge_init _ 1
  have hszB : (2 ^ intLPMaxBits P + 1).size ≤ intLPMaxBits P + 2 := by
    refine Nat.size_le.mpr ?_
    have h1 : 1 ≤ 2 ^ intLPMaxBits P := Nat.one_le_two_pow
    rw [pow_succ, pow_succ]; omega
  have hmono : Matrix.nonnegIntSolutionBits P.numRows (2 * P.numCols + P.numRows)
        (2 ^ intLPMaxBits P + 1).size ≤ boxBitsOfLP P := by
    unfold boxBitsOfLP Matrix.nonnegIntSolutionBits
    dsimp only
    set m := P.numRows
    set N := 2 * P.numCols + P.numRows
    set L1 := (2 ^ intLPMaxBits P + 1).size
    set L2 := intLPMaxBits P + 2
    have hk : N * N + 2 + N * (m + 2 * (N + L1 + 1) + 3) ≤
        N * N + 2 + N * (m + 2 * (N + L2 + 1) + 3) := by
      gcongr
    gcongr
  have hsz := (Matrix.size_nonnegIntSolutionBound_le P.numRows (2 * P.numCols + P.numRows)
    (2 ^ intLPMaxBits P + 1)).trans hmono
  exact le_of_lt (Nat.size_le.mp hsz)

private lemma addBoxBounds_row_get (P : IntLPIneq) (B_box : ℕ)
    (i : Fin (addBoxBounds P B_box).numRows) (j : Fin P.numCols) :
    (addBoxBounds P B_box).toMatrix i j =
      if h1 : i.val < P.numRows then P.toMatrix ⟨i.val, h1⟩ j
      else if i.val < P.numRows + P.numCols then
        if j.val = i.val - P.numRows then 1 else 0
      else if j.val = i.val - (P.numRows + P.numCols) then -1 else 0 := by
  have hi_lt : i.val < P.numRows + 2 * P.numCols := i.isLt
  set origRows := (List.range P.numRows).map fun r ↦
    (List.range P.numCols).map fun c ↦ (P.rows.getD r []).getD c 0
  set posRows := (List.range P.numCols).map fun r ↦ (List.range P.numCols).map fun c ↦
    if decide (c = r) then (1 : ℤ) else 0
  set negRows := (List.range P.numCols).map fun r ↦ (List.range P.numCols).map fun c ↦
    if decide (c = r) then (-1 : ℤ) else 0
  have hl1 : origRows.length = P.numRows := by simp [origRows]
  have hl2 : posRows.length = P.numCols := by simp [posRows]
  have hl3 : negRows.length = P.numCols := by simp [negRows]
  have hi_tot : i.val < (origRows ++ posRows ++ negRows).length := by
    simp [hl1, hl2, hl3]; omega
  change ((origRows ++ posRows ++ negRows).getD i.val []).getD j.val 0 = _
  rw [List.getD_eq_getElem (origRows ++ posRows ++ negRows) [] hi_tot]
  by_cases h1 : i.val < P.numRows
  · simp only [h1, ↓reduceDIte]
    have hlt12 : i.val < (origRows ++ posRows).length := by simp [hl1, hl2]; omega
    rw [List.getElem_append_left hlt12, List.getElem_append_left (by omega)]
    have hget : origRows[i.val]'(by omega) = (List.range P.numCols).map fun c ↦
        (P.rows.getD i.val []).getD c 0 := by
      simp [origRows]
    rw [hget, getD_map_range_lk _ _ _ 0 j.isLt, IntLPIneq.toMatrix_apply]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i.val < P.numRows + P.numCols
    · simp only [h2, ↓reduceIte]
      have hlt12 : i.val < (origRows ++ posRows).length := by simp [hl1, hl2]; omega
      rw [List.getElem_append_left hlt12, List.getElem_append_right (by omega)]
      have hget : posRows[i.val - origRows.length]'(by omega) =
          (List.range P.numCols).map fun c ↦
            if decide (c = i.val - P.numRows) then (1 : ℤ) else 0 := by
        simp [posRows, hl1]
      rw [hget, getD_map_range_lk _ _ _ 0 j.isLt]
      by_cases hjm : j.val = i.val - P.numRows <;> simp [hjm]
    · simp only [h2, ↓reduceIte]
      rw [List.getElem_append_right (by simp [hl1, hl2]; omega)]
      have hget : negRows[i.val - (origRows ++ posRows).length]'(by simp [hl1, hl2, hl3]; omega) =
          (List.range P.numCols).map fun c ↦
            if decide (c = i.val - (P.numRows + P.numCols)) then (-1 : ℤ) else 0 := by
        simp [negRows, hl1, hl2]
      rw [hget, getD_map_range_lk _ _ _ 0 j.isLt]
      by_cases hjm : j.val = i.val - (P.numRows + P.numCols) <;> simp [hjm]

private lemma addBoxBounds_rhs_get (P : IntLPIneq) (B_box : ℕ)
    (i : Fin (addBoxBounds P B_box).numRows) :
    (addBoxBounds P B_box).toRhs i =
      if h1 : i.val < P.numRows then P.toRhs ⟨i.val, h1⟩ else (B_box : ℤ) := by
  have hi_lt : i.val < P.numRows + 2 * P.numCols := i.isLt
  rw [IntLPIneq.toRhs_apply]; unfold addBoxBounds
  dsimp only
  set origRhs := (List.range P.numRows).map fun r ↦ P.rhs.getD r 0
  have hl1 : origRhs.length = P.numRows := by simp [origRhs]
  have hi_tot : i.val < (origRhs ++ List.replicate (2 * P.numCols) (B_box : ℤ)).length := by
    simp [hl1]; omega
  change (origRhs ++ List.replicate (2 * P.numCols) (B_box : ℤ)).getD i.val 0 = _
  rw [List.getD_eq_getElem (origRhs ++ List.replicate (2 * P.numCols) (B_box : ℤ)) 0 hi_tot]
  by_cases h1 : i.val < P.numRows
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by omega), IntLPIneq.toRhs_apply]
    simp [origRhs]
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_right (by omega), List.getElem_replicate]

/-- Exact integer feasibility equivalence for `addBoxBounds`. -/
theorem addBoxBounds_int_iff (P : IntLPIneq) (B_box : ℕ) (x : Fin P.numCols → ℤ) :
    (addBoxBounds P B_box).toMatrix *ᵥ x ≤ (addBoxBounds P B_box).toRhs ↔
      P.toMatrix *ᵥ x ≤ P.toRhs ∧ ∀ j : Fin P.numCols, |x j| ≤ (B_box : ℤ) := by
  have hnr : (addBoxBounds P B_box).numRows = P.numRows + 2 * P.numCols := rfl
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · let idx : Fin (addBoxBounds P B_box).numRows := ⟨i.val, by omega⟩
      have hi := h idx
      have hrow : ((addBoxBounds P B_box).toMatrix *ᵥ x) idx = (P.toMatrix *ᵥ x) i := by
        change ∑ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix idx k * x k =
          ∑ k : Fin P.numCols, P.toMatrix i k * x k
        exact Finset.sum_congr rfl fun k _ ↦ by rw [addBoxBounds_row_get]; simp [idx, i.isLt]
      have hrhs : (addBoxBounds P B_box).toRhs idx = P.toRhs i := by
        rw [addBoxBounds_rhs_get]; simp [idx, i.isLt]
      rwa [hrow, hrhs] at hi
    · rw [abs_le]
      let ip : Fin (addBoxBounds P B_box).numRows := ⟨P.numRows + j.val, by omega⟩
      let ineg : Fin (addBoxBounds P B_box).numRows := ⟨P.numRows + P.numCols + j.val, by omega⟩
      have hp := h ip
      have hn := h ineg
      have hrowp : ((addBoxBounds P B_box).toMatrix *ᵥ x) ip = x j := by
        change ∑ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix ip k * x k = x j
        have hterm : ∀ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix ip k * x k =
            if k = j then x j else 0 := fun k ↦ by
          rw [addBoxBounds_row_get]
          have h1 : ¬ ip.val < P.numRows := by dsimp only [ip]; omega
          have h2 : ip.val < P.numRows + P.numCols := by dsimp only [ip]; omega
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, ip, Nat.add_sub_cancel_left]
          by_cases hkj : k = j
          · subst hkj; simp
          · have : k.val ≠ j.val := fun heq ↦ hkj (Fin.ext heq); simp [hkj, this]
        simp [hterm]
      have hrown : ((addBoxBounds P B_box).toMatrix *ᵥ x) ineg = -x j := by
        change ∑ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix ineg k * x k = -x j
        have hterm : ∀ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix ineg k * x k =
            if k = j then -x j else 0 := fun k ↦ by
          rw [addBoxBounds_row_get]
          have h1 : ¬ ineg.val < P.numRows := by dsimp only [ineg]; omega
          have h2 : ¬ ineg.val < P.numRows + P.numCols := by dsimp only [ineg]; omega
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, ineg, Nat.add_sub_cancel_left]
          by_cases hkj : k = j
          · subst hkj; simp
          · have : k.val ≠ j.val := fun heq ↦ hkj (Fin.ext heq); simp [hkj, this]
        simp [hterm]
      have hrhsp : (addBoxBounds P B_box).toRhs ip = (B_box : ℤ) := by
        rw [addBoxBounds_rhs_get]; simp [ip, show ¬ P.numRows + j.val < P.numRows by omega]
      have hrhsn : (addBoxBounds P B_box).toRhs ineg = (B_box : ℤ) := by
        rw [addBoxBounds_rhs_get]
        simp [ineg, show ¬ P.numRows + P.numCols + j.val < P.numRows by omega]
      rw [hrowp, hrhsp] at hp; rw [hrown, hrhsn] at hn
      exact ⟨by linarith, hp⟩
  · rintro ⟨hP, hbox⟩ i
    have hi_lt : i.val < P.numRows + 2 * P.numCols := i.isLt
    change ((addBoxBounds P B_box).toMatrix *ᵥ x) i ≤ (addBoxBounds P B_box).toRhs i
    rw [addBoxBounds_rhs_get]
    by_cases h1 : i.val < P.numRows
    · simp only [h1, ↓reduceDIte]
      have hrow : ((addBoxBounds P B_box).toMatrix *ᵥ x) i = (P.toMatrix *ᵥ x) ⟨i.val, h1⟩ := by
        change ∑ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix i k * x k =
          ∑ k : Fin P.numCols, P.toMatrix ⟨i.val, h1⟩ k * x k
        exact Finset.sum_congr rfl fun k _ ↦ by rw [addBoxBounds_row_get]; simp [h1]
      rw [hrow]; exact hP ⟨i.val, h1⟩
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val < P.numRows + P.numCols
      · let j : Fin P.numCols := ⟨i.val - P.numRows, by omega⟩
        have hrow : ((addBoxBounds P B_box).toMatrix *ᵥ x) i = x j := by
          change ∑ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix i k * x k = x j
          have hterm : ∀ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix i k * x k =
              if k = j then x j else 0 := fun k ↦ by
            rw [addBoxBounds_row_get]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            by_cases hkj : k = j
            · subst hkj; simp [j]
            · have : k.val ≠ i.val - P.numRows := fun heq ↦ hkj (Fin.ext heq); simp [hkj, this]
          simp [hterm]
        rw [hrow]; exact (abs_le.mp (hbox j)).2
      · let j : Fin P.numCols := ⟨i.val - (P.numRows + P.numCols), by omega⟩
        have hrow : ((addBoxBounds P B_box).toMatrix *ᵥ x) i = -x j := by
          change ∑ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix i k * x k = -x j
          have hterm : ∀ k : Fin P.numCols, (addBoxBounds P B_box).toMatrix i k * x k =
              if k = j then -x j else 0 := fun k ↦ by
            rw [addBoxBounds_row_get]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            by_cases hkj : k = j
            · subst hkj; simp [j]
            · have : k.val ≠ i.val - (P.numRows + P.numCols) := fun heq ↦ hkj (Fin.ext heq)
              simp [hkj, this]
          simp [hterm]
        rw [hrow]; linarith [(abs_le.mp (hbox j)).1]

/-- Exact real feasibility equivalence for `addBoxBounds`. -/
theorem addBoxBounds_real_iff (P : IntLPIneq) (B_box : ℕ) (x : Fin P.numCols → ℝ) :
    (addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤
        (fun i ↦ ((addBoxBounds P B_box).toRhs i : ℝ)) ↔
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) ∧
      ∀ j : Fin P.numCols, |x j| ≤ (B_box : ℝ) := by
  have hnr : (addBoxBounds P B_box).numRows = P.numRows + 2 * P.numCols := rfl
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · let idx : Fin (addBoxBounds P B_box).numRows := ⟨i.val, by omega⟩
      have hi : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) idx ≤
          ((addBoxBounds P B_box).toRhs idx : ℝ) := h idx
      have hrow : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) idx =
          (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i := by
        change ∑ k : Fin P.numCols,
            (((addBoxBounds P B_box).toMatrix idx k : ℤ) : ℝ) * x k =
          ∑ k : Fin P.numCols, ((P.toMatrix i k : ℤ) : ℝ) * x k
        exact Finset.sum_congr rfl fun k _ ↦ by rw [addBoxBounds_row_get]; simp [idx, i.isLt]
      have hrhs : (((addBoxBounds P B_box).toRhs idx : ℤ) : ℝ) = (P.toRhs i : ℝ) := by
        rw [addBoxBounds_rhs_get]; simp [idx, i.isLt]
      rwa [hrow, hrhs] at hi
    · rw [abs_le]
      let ip : Fin (addBoxBounds P B_box).numRows := ⟨P.numRows + j.val, by omega⟩
      let ineg : Fin (addBoxBounds P B_box).numRows := ⟨P.numRows + P.numCols + j.val, by omega⟩
      have hp : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) ip ≤
          ((addBoxBounds P B_box).toRhs ip : ℝ) := h ip
      have hn : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) ineg ≤
          ((addBoxBounds P B_box).toRhs ineg : ℝ) := h ineg
      have hrowp : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) ip = x j := by
        change ∑ k : Fin P.numCols,
            (((addBoxBounds P B_box).toMatrix ip k : ℤ) : ℝ) * x k = x j
        have hterm : ∀ k : Fin P.numCols,
            (((addBoxBounds P B_box).toMatrix ip k : ℤ) : ℝ) * x k =
              if k = j then x j else 0 := fun k ↦ by
          rw [addBoxBounds_row_get]
          have h1 : ¬ ip.val < P.numRows := by dsimp only [ip]; omega
          have h2 : ip.val < P.numRows + P.numCols := by dsimp only [ip]; omega
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, ip, Nat.add_sub_cancel_left]
          by_cases hkj : k = j
          · subst hkj; simp
          · have : k.val ≠ j.val := fun heq ↦ hkj (Fin.ext heq); simp [hkj, this]
        simp [hterm]
      have hrown : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) ineg = -x j := by
        change ∑ k : Fin P.numCols,
            (((addBoxBounds P B_box).toMatrix ineg k : ℤ) : ℝ) * x k = -x j
        have hterm : ∀ k : Fin P.numCols,
            (((addBoxBounds P B_box).toMatrix ineg k : ℤ) : ℝ) * x k =
              if k = j then -x j else 0 := fun k ↦ by
          rw [addBoxBounds_row_get]
          have h1 : ¬ ineg.val < P.numRows := by dsimp only [ineg]; omega
          have h2 : ¬ ineg.val < P.numRows + P.numCols := by dsimp only [ineg]; omega
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, ineg, Nat.add_sub_cancel_left]
          by_cases hkj : k = j
          · subst hkj; simp
          · have : k.val ≠ j.val := fun heq ↦ hkj (Fin.ext heq); simp [hkj, this]
        simp [hterm]
      have hrhsp : (((addBoxBounds P B_box).toRhs ip : ℤ) : ℝ) = (B_box : ℝ) := by
        rw [addBoxBounds_rhs_get]; simp [ip, show ¬ P.numRows + j.val < P.numRows by omega]
      have hrhsn : (((addBoxBounds P B_box).toRhs ineg : ℤ) : ℝ) = (B_box : ℝ) := by
        rw [addBoxBounds_rhs_get]
        simp [ineg, show ¬ P.numRows + P.numCols + j.val < P.numRows by omega]
      rw [hrowp, hrhsp] at hp; rw [hrown, hrhsn] at hn
      exact ⟨by linarith, hp⟩
  · rintro ⟨hP, hbox⟩ i
    have hi_lt : i.val < P.numRows + 2 * P.numCols := i.isLt
    change ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
      ((addBoxBounds P B_box).toRhs i : ℝ)
    rw [addBoxBounds_rhs_get]
    by_cases h1 : i.val < P.numRows
    · simp only [h1, ↓reduceDIte]
      have hrow : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i =
          (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨i.val, h1⟩ := by
        change ∑ k : Fin P.numCols,
            (((addBoxBounds P B_box).toMatrix i k : ℤ) : ℝ) * x k =
          ∑ k : Fin P.numCols, ((P.toMatrix ⟨i.val, h1⟩ k : ℤ) : ℝ) * x k
        exact Finset.sum_congr rfl fun k _ ↦ by rw [addBoxBounds_row_get]; simp [h1]
      rw [hrow]; exact hP ⟨i.val, h1⟩
    · simp only [h1, ↓reduceDIte, Int.cast_natCast]
      by_cases h2 : i.val < P.numRows + P.numCols
      · let j : Fin P.numCols := ⟨i.val - P.numRows, by omega⟩
        have hrow : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i = x j := by
          change ∑ k : Fin P.numCols,
              (((addBoxBounds P B_box).toMatrix i k : ℤ) : ℝ) * x k = x j
          have hterm : ∀ k : Fin P.numCols,
              (((addBoxBounds P B_box).toMatrix i k : ℤ) : ℝ) * x k =
                if k = j then x j else 0 := fun k ↦ by
            rw [addBoxBounds_row_get]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            by_cases hkj : k = j
            · subst hkj; simp [j]
            · have : k.val ≠ i.val - P.numRows := fun heq ↦ hkj (Fin.ext heq); simp [hkj, this]
          simp [hterm]
        rw [hrow]; exact (abs_le.mp (hbox j)).2
      · let j : Fin P.numCols := ⟨i.val - (P.numRows + P.numCols), by omega⟩
        have hrow : ((addBoxBounds P B_box).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) i = -x j := by
          change ∑ k : Fin P.numCols,
              (((addBoxBounds P B_box).toMatrix i k : ℤ) : ℝ) * x k = -x j
          have hterm : ∀ k : Fin P.numCols,
              (((addBoxBounds P B_box).toMatrix i k : ℤ) : ℝ) * x k =
                if k = j then -x j else 0 := fun k ↦ by
            rw [addBoxBounds_row_get]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            by_cases hkj : k = j
            · subst hkj; simp [j]
            · have : k.val ≠ i.val - (P.numRows + P.numCols) := fun heq ↦ hkj (Fin.ext heq)
              simp [hkj, this]
          simp [hterm]
        rw [hrow]; linarith [(abs_le.mp (hbox j)).1]

/-- **Integer box-reduction theorem**: `P` has an integer solution iff
`addBoxBounds P (boxBoundOfLP P)` has an integer solution. -/
theorem exists_box_int_sol_of_int_sol (P : IntLPIneq) :
    (∃ x : Fin P.numCols → ℤ, P.toMatrix *ᵥ x ≤ P.toRhs) ↔
      ∃ x : Fin P.numCols → ℤ,
        (addBoxBounds P (boxBoundOfLP P)).toMatrix *ᵥ x ≤ (addBoxBounds P (boxBoundOfLP P)).toRhs :=
  by
  constructor
  · rintro ⟨x₀, hx₀⟩
    obtain ⟨hA, hb⟩ := entry_abs_le_two_pow_intLPMaxBits P
    obtain ⟨x, hx, hbox⟩ := Matrix.exists_int_mulVec_le_abs_le hA hb hx₀
    have hge := (boxBoundOfLP_ge_nonnegIntSolutionBound P).2
    refine ⟨x, (addBoxBounds_int_iff P (boxBoundOfLP P) x).mpr ⟨hx, fun j ↦ ?_⟩⟩
    have hj := hbox j
    simp only [Fintype.card_fin] at hj
    exact hj.trans (Int.ofNat_le.mpr hge)
  · rintro ⟨x, hx⟩
    exact ⟨x, ((addBoxBounds_int_iff P (boxBoundOfLP P) x).mp hx).1⟩

/-- Exact integer feasibility equivalence for `addObjLowerBound`. -/
theorem addObjLowerBound_int_iff (P : IntLPIneq) (c : List ℤ) (bound : ℤ)
    (x : Fin P.numCols → ℤ) :
    (addObjLowerBound P c bound).toMatrix *ᵥ x ≤ (addObjLowerBound P c bound).toRhs ↔
      P.toMatrix *ᵥ x ≤ P.toRhs ∧ bound ≤ (fun j : Fin P.numCols ↦ c.getD j.val 0) ⬝ᵥ x := by
  have hnr : (addObjLowerBound P c bound).numRows = P.numRows + 1 := rfl
  have hrow_get : ∀ (i : Fin (addObjLowerBound P c bound).numRows) (j : Fin P.numCols),
      (addObjLowerBound P c bound).toMatrix i j =
        if h : i.val < P.numRows then P.toMatrix ⟨i.val, h⟩ j else -(c.getD j.val 0) := by
    intro i j
    have hi_lt : i.val < P.numRows + 1 := i.isLt
    set origRows := (List.range P.numRows).map fun r ↦
      (List.range P.numCols).map fun k ↦ (P.rows.getD r []).getD k 0
    have hl : origRows.length = P.numRows := by simp [origRows]
    change ((origRows ++ [(List.range P.numCols).map fun k ↦ -(c.getD k 0)]).getD i.val []).getD
      j.val 0 = _
    rw [List.getD_eq_getElem _ [] (by simp [hl]; omega)]
    by_cases h : i.val < P.numRows
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (by omega)]
      have hg : origRows[i.val]'(by omega) = (List.range P.numCols).map fun k ↦
          (P.rows.getD i.val []).getD k 0 := by simp [origRows]
      rw [hg, getD_map_range_lk _ _ _ 0 j.isLt, IntLPIneq.toMatrix_apply]
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_right (by omega)]
      have hidx : i.val - origRows.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      exact getD_map_range_lk _ _ _ 0 j.isLt
  have hrhs_get : ∀ i : Fin (addObjLowerBound P c bound).numRows,
      (addObjLowerBound P c bound).toRhs i =
        if h : i.val < P.numRows then P.toRhs ⟨i.val, h⟩ else -bound := by
    intro i
    have hi_lt : i.val < P.numRows + 1 := i.isLt
    rw [IntLPIneq.toRhs_apply]; unfold addObjLowerBound; dsimp only
    set origRhs := (List.range P.numRows).map fun r ↦ P.rhs.getD r 0
    have hl : origRhs.length = P.numRows := by simp [origRhs]
    change (origRhs ++ [-bound]).getD i.val 0 = _
    rw [List.getD_eq_getElem _ 0 (by simp [hl]; omega)]
    by_cases h : i.val < P.numRows
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (by omega), IntLPIneq.toRhs_apply]
      simp [origRhs]
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_right (by omega)]
      have hidx : i.val - origRhs.length = 0 := by omega
      simp [hidx]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · let idx : Fin (addObjLowerBound P c bound).numRows := ⟨i.val, by omega⟩
      have hi := h idx
      have hmul : ((addObjLowerBound P c bound).toMatrix *ᵥ x) idx = (P.toMatrix *ᵥ x) i := by
        change ∑ j : Fin P.numCols, (addObjLowerBound P c bound).toMatrix idx j * x j =
          ∑ j : Fin P.numCols, P.toMatrix i j * x j
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow_get]; simp [idx, i.isLt]
      have hr : (addObjLowerBound P c bound).toRhs idx = P.toRhs i := by
        rw [hrhs_get]; simp [idx, i.isLt]
      rwa [hmul, hr] at hi
    · let ilast : Fin (addObjLowerBound P c bound).numRows := ⟨P.numRows, by omega⟩
      have hl := h ilast
      have hmul : ((addObjLowerBound P c bound).toMatrix *ᵥ x) ilast =
          -((fun j : Fin P.numCols ↦ c.getD j.val 0) ⬝ᵥ x) := by
        change ∑ j : Fin P.numCols, (addObjLowerBound P c bound).toMatrix ilast j * x j =
          -∑ j : Fin P.numCols, c.getD j.val 0 * x j
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hrow_get]; simp [ilast]
      have hr : (addObjLowerBound P c bound).toRhs ilast = -bound := by
        rw [hrhs_get]; simp [ilast]
      rw [hmul, hr] at hl; linarith
  · rintro ⟨hP, hcut⟩ i
    change ((addObjLowerBound P c bound).toMatrix *ᵥ x) i ≤ (addObjLowerBound P c bound).toRhs i
    rw [hrhs_get]
    by_cases h : i.val < P.numRows
    · simp only [h, ↓reduceDIte]
      have hmul : ((addObjLowerBound P c bound).toMatrix *ᵥ x) i = (P.toMatrix *ᵥ x) ⟨i.val, h⟩ :=
        by
        change ∑ j : Fin P.numCols, (addObjLowerBound P c bound).toMatrix i j * x j =
          ∑ j : Fin P.numCols, P.toMatrix ⟨i.val, h⟩ j * x j
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow_get]; simp [h]
      rw [hmul]; exact hP ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte]
      have hmul : ((addObjLowerBound P c bound).toMatrix *ᵥ x) i =
          -((fun j : Fin P.numCols ↦ c.getD j.val 0) ⬝ᵥ x) := by
        change ∑ j : Fin P.numCols, (addObjLowerBound P c bound).toMatrix i j * x j =
          -∑ j : Fin P.numCols, c.getD j.val 0 * x j
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hrow_get]; simp [h]
      rw [hmul]; linarith

end BasicHelpers

section SubLatticeOps

private lemma intToEuclidean_apply_lk {m : ℕ} (v : Fin m → ℤ) (k : Fin m) :
    (intToEuclidean v).ofLp k = (v k : ℝ) := by
  rw [intToEuclidean_eq_ratToEuclidean]
  simp [ratToEuclidean_apply]

/-- `n × n` integer identity matrix as a list of rows. -/
@[expose] def identityIntMat (n : ℕ) : List (List ℤ) :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦ if decide (j = i) then 1 else 0

/-- Linear combination `∑_{s < d} y[s] • B[s] ∈ ℤ^n` of the first `d` rows of `B`. -/
@[expose] def combineIntRows (d n : ℕ) (B : List (List ℤ)) (y : List ℤ) : List ℤ :=
  (List.range n).map fun k ↦
    ((List.range d).map fun s ↦ y.getD s 0 * (B.getD s []).getD k 0).sum

/-- Lift a coordinate vector `y ∈ ℤ^d` to `x₀ + ∑_{s < B.length} y[s] • B[s] ∈ ℤ^n`. -/
@[expose] def liftSubLatticeVec (n : ℕ) (x₀ : List ℤ) (B : List (List ℤ)) (y : List ℤ) : List ℤ :=
  let comb := combineIntRows B.length n B y
  (List.range n).map fun k ↦ x₀.getD k 0 + comb.getD k 0

/-- Lift an affine-hull column basis `K` (`B.length × d'`) into `d'` rows in `ℤ^n`, where row `r`
is `∑_{s < B.length} K[s][r] • B[s]`. -/
@[expose] def liftSubLatticeBasis (n : ℕ) (B : List (List ℤ)) (d' : ℕ) (K : List (List ℤ)) :
    List (List ℤ) :=
  (List.range d').map fun r ↦
    (List.range n).map fun k ↦
      ((List.range B.length).map fun s ↦ (K.getD s []).getD r 0 * (B.getD s []).getD k 0).sum

/-- Restrict `P` (`A x ≤ b`, `P.numCols = n`) to the affine sublattice `x = x₀ + ∑_s y_s • B[s]`. -/
@[expose] def restrictToSubLattice (P : IntLPIneq) (x₀ : List ℤ) (B : List (List ℤ)) : IntLPIneq :=
  let d := B.length
  let n := P.numCols
  { numRows := P.numRows
    numCols := d
    rows := (List.range P.numRows).map fun i ↦
      (List.range d).map fun s ↦ intDotList n (P.rows.getD i []) (B.getD s [])
    rhs := (List.range P.numRows).map fun i ↦
      P.rhs.getD i 0 - intDotList n (P.rows.getD i []) x₀ }

/-- Properties of `identityIntMat n`: shape, linear independence, and full span `ℤ^n`. -/
theorem identityIntMat_spec (n : ℕ) :
    (identityIntMat n).length = n ∧
    (∀ r ∈ identityIntMat n, r.length = n) ∧
    (∀ i k : Fin n, intRowsOfList n n (identityIntMat n) i k = if k = i then 1 else 0) ∧
    LinearIndependent ℝ (realRowsOfList n n (identityIntMat n)) ∧
    (∀ z : Fin n → ℤ, z ∈ Submodule.span ℤ (Set.range (intRowsOfList n n (identityIntMat n)))) := by
  have hlen : (identityIntMat n).length = n := by simp [identityIntMat]
  have hrlen : ∀ r ∈ identityIntMat n, r.length = n := by
    intro r hr; simp only [identityIntMat, List.mem_map] at hr; obtain ⟨_, _, rfl⟩ := hr; simp
  have hent : ∀ i k : Fin n, intRowsOfList n n (identityIntMat n) i k = if k = i then 1 else 0 := by
    intro i k
    rw [intRowsOfList_apply]; unfold identityIntMat
    rw [getD_map_range_lk _ _ _ [] i.isLt, getD_map_range_lk _ _ _ 0 k.isLt]
    by_cases hki : k = i
    · subst hki; simp
    · have : k.val ≠ i.val := fun heq ↦ hki (Fin.ext heq); simp [hki, this]
  have hli : LinearIndependent ℝ (realRowsOfList n n (identityIntMat n)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun (congrArg (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) hg) i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hi
    have hterm : ∀ r : Fin n,
        g r * (realRowsOfList n n (identityIntMat n) r).ofLp i = if r = i then g i else 0 := by
      intro r
      rw [realRowsOfList_apply, intToEuclidean_apply_lk, hent r i]
      by_cases hri : r = i
      · subst hri; simp
      · have hir : i ≠ r := Ne.symm hri; simp [hri, hir]
    simpa [hterm] using hi
  have hspan : ∀ z : Fin n → ℤ,
      z ∈ Submodule.span ℤ (Set.range (intRowsOfList n n (identityIntMat n))) := by
    intro z
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨z, funext fun k ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hent]
    simp
  exact ⟨hlen, hrlen, hent, hli, hspan⟩

/-- Coordinate formula for `combineIntRows`. -/
theorem combineIntRows_spec (d n : ℕ) (B : List (List ℤ)) (y : List ℤ) :
    (combineIntRows d n B y).length = n ∧
    ∀ k : Fin n, (combineIntRows d n B y).getD k.val 0 =
      ∑ s : Fin d, y.getD s.val 0 * intRowsOfList d n B s k := by
  refine ⟨by simp [combineIntRows], fun k ↦ ?_⟩
  unfold combineIntRows
  rw [getD_map_range_lk _ _ _ 0 k.isLt, sum_map_range_int_lk]
  simp only [intRowsOfList_apply]

/-- Coordinate formula for `liftSubLatticeVec`. -/
theorem liftSubLatticeVec_spec (n : ℕ) (x₀ : List ℤ) (B : List (List ℤ)) (y : List ℤ) :
    (liftSubLatticeVec n x₀ B y).length = n ∧
    listToIntVec n (liftSubLatticeVec n x₀ B y) =
      listToIntVec n x₀ +
        ∑ s : Fin B.length, y.getD s.val 0 • intRowsOfList B.length n B s := by
  refine ⟨by simp [liftSubLatticeVec], funext fun k ↦ ?_⟩
  unfold liftSubLatticeVec
  rw [listToIntVec_apply, getD_map_range_lk _ _ _ 0 k.isLt,
    (combineIntRows_spec B.length n B y).2 k]
  simp [listToIntVec_apply, Finset.sum_apply, Pi.add_apply]

/-- Exact integer feasibility equivalence for `restrictToSubLattice`. -/
theorem restrictToSubLattice_int_iff (P : IntLPIneq) (x₀ : List ℤ) (B : List (List ℤ))
    (y : Fin B.length → ℤ) :
    (restrictToSubLattice P x₀ B).toMatrix *ᵥ y ≤ (restrictToSubLattice P x₀ B).toRhs ↔
      P.toMatrix *ᵥ (listToIntVec P.numCols x₀ +
        ∑ s : Fin B.length, y s • intRowsOfList B.length P.numCols B s) ≤ P.toRhs := by
  have hrow_eq : ∀ i : Fin P.numRows,
      ((restrictToSubLattice P x₀ B).toMatrix *ᵥ y) i =
        (P.toMatrix *ᵥ (∑ s : Fin B.length, y s • intRowsOfList B.length P.numCols B s)) i := by
    intro i
    rw [mulVec_sum]
    simp only [mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ s : Fin B.length, ((restrictToSubLattice P x₀ B).toMatrix i s) * y s = _
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hent : (restrictToSubLattice P x₀ B).toMatrix i s =
        intDotList P.numCols (P.rows.getD i.val []) (B.getD s.val []) := by
      change ((restrictToSubLattice P x₀ B).rows.getD i.val []).getD s.val 0 = _
      unfold restrictToSubLattice
      rw [getD_map_range_lk _ _ _ [] i.isLt, getD_map_range_lk _ _ _ 0 s.isLt]
    rw [hent, intDotList_eq_dotProduct, mul_comm]; rfl
  have hrhs_eq : ∀ i : Fin P.numRows,
      (restrictToSubLattice P x₀ B).toRhs i =
        P.toRhs i - (P.toMatrix *ᵥ listToIntVec P.numCols x₀) i := by
    intro i
    change ((restrictToSubLattice P x₀ B).rhs.getD i.val 0) = _
    unfold restrictToSubLattice
    rw [getD_map_range_lk _ _ _ 0 i.isLt, intDotList_eq_dotProduct]; rfl
  constructor
  · intro h i
    have hi := h i
    rw [hrow_eq i, hrhs_eq i] at hi
    rw [mulVec_add, Pi.add_apply]; linarith
  · intro h (i : Fin P.numRows)
    have hi : (P.toMatrix *ᵥ (listToIntVec P.numCols x₀ +
        ∑ s : Fin B.length, y s • intRowsOfList B.length P.numCols B s)) i ≤ P.toRhs i := h i
    rw [mulVec_add, Pi.add_apply] at hi
    change ((restrictToSubLattice P x₀ B).toMatrix *ᵥ y) i ≤ (restrictToSubLattice P x₀ B).toRhs i
    rw [hrow_eq i, hrhs_eq i]; linarith

/-- Exact real feasibility equivalence for `restrictToSubLattice`. -/
theorem restrictToSubLattice_real_iff (P : IntLPIneq) (x₀ : List ℤ) (B : List (List ℤ))
    (y : Fin B.length → ℝ) :
    (restrictToSubLattice P x₀ B).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
        (fun i ↦ ((restrictToSubLattice P x₀ B).toRhs i : ℝ)) ↔
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
        ((fun k : Fin P.numCols ↦ (x₀.getD k.val 0 : ℝ)) +
          ∑ s : Fin B.length, y s • fun k : Fin P.numCols ↦
            (intRowsOfList B.length P.numCols B s k : ℝ)) ≤
        (fun i ↦ (P.toRhs i : ℝ)) := by
  have hrow_eq : ∀ i : Fin P.numRows,
      ((restrictToSubLattice P x₀ B).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y) i =
        (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
          ∑ s : Fin B.length, y s • fun k : Fin P.numCols ↦
            (intRowsOfList B.length P.numCols B s k : ℝ)) i := by
    intro i
    rw [mulVec_sum]
    simp only [mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ s : Fin B.length,
        (((restrictToSubLattice P x₀ B).toMatrix i s : ℤ) : ℝ) * y s = _
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hent : (restrictToSubLattice P x₀ B).toMatrix i s =
        ∑ k : Fin P.numCols, P.toMatrix i k * intRowsOfList B.length P.numCols B s k := by
      change ((restrictToSubLattice P x₀ B).rows.getD i.val []).getD s.val 0 = _
      unfold restrictToSubLattice
      rw [getD_map_range_lk _ _ _ [] i.isLt, getD_map_range_lk _ _ _ 0 s.isLt,
        intDotList_eq_dotProduct]; rfl
    rw [hent, Int.cast_sum, Finset.sum_mul]
    change _ = y s * ∑ k : Fin P.numCols,
      ((P.toMatrix i k : ℤ) : ℝ) * (intRowsOfList B.length P.numCols B s k : ℝ)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hrhs_eq : ∀ i : Fin P.numRows,
      ((restrictToSubLattice P x₀ B).toRhs i : ℝ) =
        (P.toRhs i : ℝ) -
          (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ fun k : Fin P.numCols ↦ (x₀.getD k.val 0 : ℝ)) i :=
    by
    intro i
    have hZ : (restrictToSubLattice P x₀ B).toRhs i =
        P.toRhs i - ∑ k : Fin P.numCols, P.toMatrix i k * x₀.getD k.val 0 := by
      change ((restrictToSubLattice P x₀ B).rhs.getD i.val 0) = _
      unfold restrictToSubLattice
      rw [getD_map_range_lk _ _ _ 0 i.isLt, intDotList_eq_dotProduct]; rfl
    rw [hZ]; simp [mulVec, dotProduct]
  constructor
  · intro h i
    have hi : ((restrictToSubLattice P x₀ B).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y) i ≤
        ((restrictToSubLattice P x₀ B).toRhs i : ℝ) := h i
    rw [hrow_eq i, hrhs_eq i] at hi
    rw [mulVec_add, Pi.add_apply]; linarith
  · intro h (i : Fin P.numRows)
    have hi : (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
        ((fun k : Fin P.numCols ↦ (x₀.getD k.val 0 : ℝ)) +
          ∑ s : Fin B.length, y s • fun k : Fin P.numCols ↦
            (intRowsOfList B.length P.numCols B s k : ℝ))) i ≤ (P.toRhs i : ℝ) := h i
    rw [mulVec_add, Pi.add_apply] at hi
    change ((restrictToSubLattice P x₀ B).toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ y) i ≤
      ((restrictToSubLattice P x₀ B).toRhs i : ℝ)
    rw [hrow_eq i, hrhs_eq i]; linarith

/-- Properties of `liftSubLatticeBasis`: shape, coordinate formula, linear independence, and
exact composition with `K *ᵥ w`. -/
theorem liftSubLatticeBasis_spec (n : ℕ) (B : List (List ℤ)) (d' : ℕ) (K : List (List ℤ))
    (hBli : LinearIndependent ℝ (realRowsOfList B.length n B))
    (hKinj : ∀ w : Fin d' → ℝ,
      (listToIntMat B.length d' K).map (Int.cast : ℤ → ℝ) *ᵥ w = 0 → w = 0) :
    let B' := liftSubLatticeBasis n B d' K
    B'.length = d' ∧
    (∀ r ∈ B', r.length = n) ∧
    (∀ r : Fin d', intRowsOfList d' n B' r =
      ∑ s : Fin B.length, listToIntMat B.length d' K s r • intRowsOfList B.length n B s) ∧
    LinearIndependent ℝ (realRowsOfList d' n B') ∧
    (∀ w : Fin d' → ℤ,
      ∑ r : Fin d', w r • intRowsOfList d' n B' r =
        ∑ s : Fin B.length, (listToIntMat B.length d' K *ᵥ w) s •
          intRowsOfList B.length n B s) ∧
    (∀ w : Fin d' → ℝ,
      (∑ r : Fin d', w r • fun k : Fin n ↦ (intRowsOfList d' n B' r k : ℝ)) =
        ∑ s : Fin B.length,
          ((listToIntMat B.length d' K).map (Int.cast : ℤ → ℝ) *ᵥ w) s •
            fun k : Fin n ↦ (intRowsOfList B.length n B s k : ℝ)) := by
  set B' := liftSubLatticeBasis n B d' K
  have hlen : B'.length = d' := by simp [B', liftSubLatticeBasis]
  have hrlen : ∀ r ∈ B', r.length = n := by
    intro r hr; simp only [B', liftSubLatticeBasis, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr; simp
  have hrow : ∀ r : Fin d', intRowsOfList d' n B' r =
      ∑ s : Fin B.length, listToIntMat B.length d' K s r • intRowsOfList B.length n B s := by
    intro r; funext k
    rw [intRowsOfList_apply]; dsimp only [B', liftSubLatticeBasis]
    rw [getD_map_range_lk _ _ _ [] r.isLt, getD_map_range_lk _ _ _ 0 k.isLt, sum_map_range_int_lk]
    simp [Finset.sum_apply, intRowsOfList_apply, listToIntMat_apply]
  have hcompZ : ∀ w : Fin d' → ℤ,
      ∑ r : Fin d', w r • intRowsOfList d' n B' r =
        ∑ s : Fin B.length, (listToIntMat B.length d' K *ᵥ w) s •
          intRowsOfList B.length n B s := by
    intro w; funext k
    simp only [hrow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hcompR : ∀ w : Fin d' → ℝ,
      (∑ r : Fin d', w r • fun k : Fin n ↦ (intRowsOfList d' n B' r k : ℝ)) =
        ∑ s : Fin B.length,
          ((listToIntMat B.length d' K).map (Int.cast : ℤ → ℝ) *ᵥ w) s •
            fun k : Fin n ↦ (intRowsOfList B.length n B s k : ℝ) := by
    intro w; funext k
    simp only [hrow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hli : LinearIndependent ℝ (realRowsOfList d' n B') := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have h0 : ∑ s : Fin B.length,
        ((listToIntMat B.length d' K).map (Int.cast : ℤ → ℝ) *ᵥ w) s •
          realRowsOfList B.length n B s = 0 := by
      apply WithLp.ofLp_injective 2
      ext k
      have hk := congrFun (congrArg (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) hw) k
      have hcr := congrFun (hcompR w) k
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, realRowsOfList_apply,
        intToEuclidean_apply_lk] at hk ⊢
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcr
      exact hcr.symm.trans hk
    have hKw : (listToIntMat B.length d' K).map (Int.cast : ℤ → ℝ) *ᵥ w = 0 :=
      funext fun s ↦ (Fintype.linearIndependent_iff.mp hBli) _ h0 s
    exact fun r ↦ congrFun (hKinj w hKw) r
  exact ⟨hlen, hrlen, hrow, hli, hcompZ, hcompR⟩

/-- **Linear-left-inverse boundedness**: if `B'` (`d' × n`) has ℝ-linearly independent rows, then
any `w ∈ ℝ^{d'}` whose image `x₀' + ∑_r w_r • b'_r` lies in `[-B_box, B_box]^n` satisfies a uniform
coordinate bound `|w r| ≤ M`. -/
theorem exists_bound_of_linearIndependent_box (d' n B_box : ℕ) (x₀' : List ℤ) (B' : List (List ℤ))
    (hli : LinearIndependent ℝ (realRowsOfList d' n B')) :
    ∃ M : ℝ, ∀ w : Fin d' → ℝ,
      (∀ k : Fin n,
        |(x₀'.getD k.val 0 : ℝ) +
          (∑ r : Fin d', w r • fun j : Fin n ↦ (intRowsOfList d' n B' r j : ℝ)) k| ≤
            (B_box : ℝ)) →
      ∀ r : Fin d', |w r| ≤ M := by
  let φ : (Fin d' → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w ↦ ∑ r : Fin d', w r • fun k : Fin n ↦ (intRowsOfList d' n B' r k : ℝ)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] }
  have hker : LinearMap.ker φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hsum0 : ∑ r : Fin d', w r • realRowsOfList d' n B' r = 0 := by
      apply WithLp.ofLp_injective 2
      ext k
      have hk := congrFun hw k
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, realRowsOfList_apply,
        intToEuclidean_apply_lk]
      simpa [φ] using hk
    exact funext fun r ↦ (Fintype.linearIndependent_iff.mp hli) w hsum0 r
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective φ hker
  let C : ℝ := ∑ r : Fin d', ∑ k : Fin n, |ψ (Pi.single k 1) r|
  let X0 : ℝ := ∑ k : Fin n, |(x₀'.getD k.val 0 : ℝ)|
  refine ⟨C * ((B_box : ℝ) + X0), fun w hw r ↦ ?_⟩
  have hφ_bd : ∀ k : Fin n, |φ w k| ≤ (B_box : ℝ) + X0 := by
    intro k
    have h1 : |(x₀'.getD k.val 0 : ℝ) + φ w k| ≤ (B_box : ℝ) := hw k
    have h2 : |(x₀'.getD k.val 0 : ℝ)| ≤ X0 :=
      Finset.single_le_sum (f := fun j : Fin n ↦ |(x₀'.getD j.val 0 : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have htri := abs_sub_le ((x₀'.getD k.val 0 : ℝ) + φ w k) 0 (x₀'.getD k.val 0 : ℝ)
    have heq : ((x₀'.getD k.val 0 : ℝ) + φ w k) - (x₀'.getD k.val 0 : ℝ) = φ w k := by ring
    rw [heq, sub_zero, zero_sub, abs_neg] at htri
    linarith
  have hdecomp : φ w = ∑ k : Fin n, (φ w k) • Pi.single k (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hwr : w r = ∑ k : Fin n, φ w k * ψ (Pi.single k 1) r := by
    have h1 : ψ (φ w) r = w r :=
      congrFun (congrArg (fun f : (Fin d' → ℝ) →ₗ[ℝ] (Fin d' → ℝ) ↦ f w) hψ) r
    conv_lhs => rw [← h1, hdecomp]
    rw [map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  have hCr : ∑ k : Fin n, |ψ (Pi.single k 1) r| ≤ C :=
    Finset.single_le_sum (f := fun s : Fin d' ↦ ∑ k : Fin n, |ψ (Pi.single k 1) s|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
  calc |w r| = |∑ k : Fin n, φ w k * ψ (Pi.single k 1) r| := by rw [hwr]
    _ ≤ ∑ k : Fin n, |φ w k * ψ (Pi.single k 1) r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, ((B_box : ℝ) + X0) * |ψ (Pi.single k 1) r| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hφ_bd k) (abs_nonneg _)
    _ = (∑ k : Fin n, |ψ (Pi.single k 1) r|) * ((B_box : ℝ) + X0) := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ C * ((B_box : ℝ) + X0) := mul_le_mul_of_nonneg_right hCr (by positivity)

end SubLatticeOps

section KannanLatticeBridge

/-- Product of denominators of all entries in a rational list. -/
@[expose] def ratListDenomProd (l : List ℚ) : ℕ :=
  l.foldl (fun acc q ↦ acc * q.den) 1

/-- Product of denominators of the top-left `d × d` entries of a rational matrix `M`. -/
@[expose] def matDenomProd (d : ℕ) (M : List (List ℚ)) : ℕ :=
  ((List.range d).map fun i ↦
    ratListDenomProd ((List.range d).map fun j ↦ (M.getD i []).getD j 0)).foldl (· * ·) 1

/-- Integer lattice basis whose row `s` (`s < d`) is column `s` of `(matDenomProd d M) • M`. -/
@[expose] def scaledColBasis (d : ℕ) (M : List (List ℚ)) : List (List ℤ) :=
  let D := matDenomProd d M
  (List.range d).map fun s ↦
    (List.range d).map fun r ↦ (((D : ℚ) * (M.getD r []).getD s 0)).num

/-- Unimodular integer preimage rows `u_s = D⁻¹ • Tinv *ᵥ b_s` (`s < d`) for an HKZ-reduced basis
`B_hkz` of `span_ℤ(scaledColBasis d Tlin)`. -/
@[expose] def recoverUnimodularRows (d D : ℕ) (Tinv : List (List ℚ)) (B_hkz : List (List ℤ)) :
    List (List ℤ) :=
  (List.range d).map fun s ↦
    let bsQ := (B_hkz.getD s []).map (Int.cast : ℤ → ℚ)
    (List.range d).map fun k ↦ (ratDotList d (Tinv.getD k []) bsQ / (D : ℚ)).num

/-- Gram–Schmidt coordinates `tCoord[r] = ⟨D • Tlin *ᵥ c, b*_r⟩ / ‖b*_r‖²` of the scaled center. -/
@[expose] def centerGSCoords (d D : ℕ) (Tlin : List (List ℚ)) (c : List ℚ)
    (G : List (List ℚ)) (lamSq : List ℚ) : List ℚ :=
  let tR := (List.range d).map fun r ↦ (D : ℚ) * ratDotList d (Tlin.getD r []) c
  (List.range d).map fun r ↦
    let lam := lamSq.getD r 0
    if decide (lam = 0) then 0 else ratDotList d tR (G.getD r []) / lam

/-- Index in `{0, …, d - 1}` maximizing `l.getD s 0`. -/
@[expose] def argmaxRatIdx (d : ℕ) (l : List ℚ) : ℕ :=
  (List.range d).foldl (fun best s ↦ if decide (l.getD best 0 < l.getD s 0) then s else best) 0

private lemma foldl_mul_pos_and_dvd (l : List ℕ) (init : ℕ) (hinit : 1 ≤ init)
    (hl : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ l.foldl (· * ·) init ∧ init ∣ l.foldl (· * ·) init ∧
    ∀ x ∈ l, x ∣ l.foldl (· * ·) init := by
  induction l generalizing init with
  | nil => exact ⟨hinit, dvd_refl _, fun _ h ↦ by cases h⟩
  | cons hd tl ih =>
    have hhd : 1 ≤ hd := hl hd (List.mem_cons_self ..)
    have hpos : 1 ≤ init * hd := Nat.mul_pos hinit hhd
    obtain ⟨hp, hdvd_init, hdvd_tl⟩ :=
      ih (init * hd) hpos (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    refine ⟨hp, (dvd_mul_right init hd).trans hdvd_init, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (dvd_mul_left x init).trans hdvd_init
    · exact hdvd_tl x htl

private lemma ratListDenomProd_eq (l : List ℚ) :
    ratListDenomProd l = (l.map (·.den)).foldl (· * ·) 1 := by
  unfold ratListDenomProd
  suffices ∀ init : ℕ, l.foldl (fun acc q ↦ acc * q.den) init = (l.map (·.den)).foldl (· * ·) init
    from this 1
  induction l with
  | nil => intro _; simp
  | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons]; exact ih _

/-- `matDenomProd d M` is positive and divisible by every top-left `d × d` entry denominator. -/
theorem matDenomProd_spec (d : ℕ) (M : List (List ℚ)) :
    1 ≤ matDenomProd d M ∧
    ∀ i j : Fin d, ((M.getD i.val []).getD j.val 0).den ∣ matDenomProd d M := by
  unfold matDenomProd
  have hrow : ∀ i : Fin d,
      1 ≤ ratListDenomProd ((List.range d).map fun j ↦ (M.getD i.val []).getD j 0) ∧
      ∀ j : Fin d, ((M.getD i.val []).getD j.val 0).den ∣
        ratListDenomProd ((List.range d).map fun j ↦ (M.getD i.val []).getD j 0) := by
    intro i
    rw [ratListDenomProd_eq]
    have hpos_all : ∀ x ∈ (((List.range d).map fun j ↦
        (M.getD i.val []).getD j 0).map (·.den)), 1 ≤ x := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨q, _, rfl⟩ := hx; exact q.den_pos
    obtain ⟨hp, _, hdvd⟩ := foldl_mul_pos_and_dvd _ 1 le_rfl hpos_all
    refine ⟨hp, fun j ↦ hdvd _ ?_⟩
    simp only [List.mem_map, List.mem_range]
    exact ⟨(M.getD i.val []).getD j.val 0, ⟨j.val, j.isLt, rfl⟩, rfl⟩
  have houter_pos : ∀ x ∈ ((List.range d).map fun i ↦
      ratListDenomProd ((List.range d).map fun j ↦ (M.getD i []).getD j 0)), 1 ≤ x := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx; exact (hrow ⟨i, hi⟩).1
  obtain ⟨hp, _, hdvd⟩ := foldl_mul_pos_and_dvd _ 1 le_rfl houter_pos
  refine ⟨hp, fun i j ↦ (hrow i).2 j |>.trans (hdvd _ ?_)⟩
  simp only [List.mem_map, List.mem_range]
  exact ⟨i.val, i.isLt, rfl⟩

private lemma rat_mul_dvd_den_num {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    (((D : ℚ) * q).num : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hmul : (D : ℚ) * q = ((k : ℤ) * q.num : ℤ) := by
    conv_lhs => rw [← Rat.num_div_den q, hk]
    push_cast; field_simp [hden_ne]
  rw [hmul, Rat.num_intCast]

/-- `scaledColBasis d Tlin` always has length `d`. -/
theorem scaledColBasis_length (d : ℕ) (Tlin : List (List ℚ)) :
    (scaledColBasis d Tlin).length = d := by simp [scaledColBasis]

/-- Exact specification of `scaledColBasis`: rows are columns of `D • TlinQ`, and whenever
`TlinR * TinvR = 1`, the rows are ℝ-linearly independent. -/
theorem scaledColBasis_spec (d : ℕ) (Tlin Tinv : List (List ℚ))
    (hmul : listToRatMat d d Tlin * listToRatMat d d Tinv = 1)
    (hmul' : listToRatMat d d Tinv * listToRatMat d d Tlin = 1) :
    let D := matDenomProd d Tlin
    let L := scaledColBasis d Tlin
    L.length = d ∧ (∀ r ∈ L, r.length = d) ∧
    (∀ s r : Fin d, (intRowsOfList d d L s r : ℚ) = (D : ℚ) * listToRatMat d d Tlin r s) ∧
    (∀ w : Fin d → ℤ,
      (fun r : Fin d ↦ ((∑ s : Fin d, w s • intRowsOfList d d L s) r : ℚ)) =
        (D : ℚ) • (listToRatMat d d Tlin *ᵥ fun s ↦ (w s : ℚ))) ∧
    LinearIndependent ℝ (realRowsOfList d d L) := by
  set D := matDenomProd d Tlin
  set L := scaledColBasis d Tlin
  obtain ⟨hD_pos, hD_dvd⟩ := matDenomProd_spec d Tlin
  have hlen : L.length = d := by simp [L, scaledColBasis]
  have hrlen : ∀ r ∈ L, r.length = d := by
    intro r hr; simp only [L, scaledColBasis, List.mem_map] at hr; obtain ⟨_, _, rfl⟩ := hr; simp
  have hent : ∀ s r : Fin d, (intRowsOfList d d L s r : ℚ) = (D : ℚ) * listToRatMat d d Tlin r s :=
    by
    intro s r
    rw [intRowsOfList_apply, listToRatMat_apply]
    dsimp only [L, scaledColBasis]
    rw [getD_map_range_lk _ _ _ [] s.isLt, getD_map_range_lk _ _ _ 0 r.isLt]
    exact rat_mul_dvd_den_num (hD_dvd r s)
  have hcomb : ∀ w : Fin d → ℤ,
      (fun r : Fin d ↦ ((∑ s : Fin d, w s • intRowsOfList d d L s) r : ℚ)) =
        (D : ℚ) • (listToRatMat d d Tlin *ᵥ fun s ↦ (w s : ℚ)) := by
    intro w; funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hent,
      mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hli : LinearIndependent ℝ (realRowsOfList d d L) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hTR : (listToRatMat d d Tinv).map (Rat.cast : ℚ → ℝ) *
        (listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ) = 1 := by
      ext i j
      have hij := congrFun (congrFun hmul' i) j
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
      by_cases h : i = j
      · subst h; simp only [↓reduceIte] at hij ⊢; exact_mod_cast hij
      · simp only [h, ↓reduceIte] at hij ⊢; exact_mod_cast hij
    have hDg0 : ((D : ℝ)) • ((listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ) *ᵥ g) = 0 := by
      funext r
      have hr := congrFun (congrArg (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) hg) r
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      have heq : (D : ℝ) * ((listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ) *ᵥ g) r =
          ∑ s : Fin d, g s * (realRowsOfList d d L s).ofLp r := by
        simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hR : ((intRowsOfList d d L s r : ℤ) : ℝ) = (D : ℝ) * (listToRatMat d d Tlin r s : ℝ) :=
          by exact_mod_cast hent s r
        rw [realRowsOfList_apply, intToEuclidean_apply_lk, hR]; ring
      rw [heq]; exact hr
    have hD_neR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hTg0 : (listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ) *ᵥ g = 0 := by
      funext r
      have hr := congrFun hDg0 r
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hr
      exact hr.resolve_left hD_neR
    have hg0 : g = 0 := by
      have := congrArg ((listToRatMat d d Tinv).map (Rat.cast : ℚ → ℝ) *ᵥ ·) hTg0
      rwa [mulVec_mulVec, hTR, one_mulVec, mulVec_zero] at this
    exact fun s ↦ congrFun hg0 s
  have _ := hmul
  exact ⟨hlen, hrlen, hent, hcomb, hli⟩

/-- Exact specification of `recoverUnimodularRows`: recovers an integer unimodular basis `U` of
`ℤ^d` with `D • Tlin *ᵥ u_s = row_s(B_hkz)` and exact bijection `w ↔ z` via `w = ∑_r z_r • u_r`. -/
theorem recoverUnimodularRows_spec (d : ℕ) (Tlin Tinv : List (List ℚ)) (B_hkz : List (List ℤ))
    (hmul1 : listToRatMat d d Tlin * listToRatMat d d Tinv = 1)
    (hmul2 : listToRatMat d d Tinv * listToRatMat d d Tlin = 1)
    (hspan : Submodule.span ℤ (Set.range (intRowsOfList d d B_hkz)) =
      Submodule.span ℤ (Set.range (intRowsOfList d d (scaledColBasis d Tlin)))) :
    let D := matDenomProd d Tlin
    let U := recoverUnimodularRows d D Tinv B_hkz
    U.length = d ∧ (∀ r ∈ U, r.length = d) ∧
    (∀ s : Fin d,
      (D : ℚ) • (listToRatMat d d Tlin *ᵥ fun k ↦ (intRowsOfList d d U s k : ℚ)) =
        fun r ↦ (intRowsOfList d d B_hkz s r : ℚ)) ∧
    (∀ z : Fin d → ℤ,
      let w : Fin d → ℤ := ∑ s : Fin d, z s • intRowsOfList d d U s
      (D : ℝ) • ((listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ) *ᵥ fun k ↦ (w k : ℝ)) =
        (∑ s : Fin d, (z s : ℝ) • realRowsOfList d d B_hkz s).ofLp) ∧
    (∀ w : Fin d → ℤ, ∃ z : Fin d → ℤ, w = ∑ s : Fin d, z s • intRowsOfList d d U s) ∧
    LinearIndependent ℝ (realRowsOfList d d U) := by
  set D := matDenomProd d Tlin
  set L := scaledColBasis d Tlin
  set U := recoverUnimodularRows d D Tinv B_hkz
  obtain ⟨hD_pos, _⟩ := matDenomProd_spec d Tlin
  have hD_neQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, _, _, hL_comb, hL_li⟩ := scaledColBasis_spec d Tlin Tinv hmul1 hmul2
  have hlen : U.length = d := by simp [U, recoverUnimodularRows]
  have hrlen : ∀ r ∈ U, r.length = d := by
    intro r hr; simp only [U, recoverUnimodularRows, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr; simp
  -- Each row `s` of `B_hkz` is in `span_ℤ(L)`, so `D⁻¹ • Tinv *ᵥ b_s` is integral and equals
  -- `U[s]`.
  have hU_eq : ∀ s : Fin d,
      (D : ℚ) • (listToRatMat d d Tlin *ᵥ fun k ↦ (intRowsOfList d d U s k : ℚ)) =
        fun r ↦ (intRowsOfList d d B_hkz s r : ℚ) := by
    intro s
    have hmem : intRowsOfList d d B_hkz s ∈ Submodule.span ℤ (Set.range (intRowsOfList d d L)) := by
      rw [← hspan]; exact Submodule.subset_span ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    have hDu : (D : ℚ) • (listToRatMat d d Tlin *ᵥ fun k ↦ (u k : ℚ)) =
        fun r ↦ (intRowsOfList d d B_hkz s r : ℚ) := by
      rw [← hL_comb u, hu]
    have hu_eq_U : ∀ k : Fin d, intRowsOfList d d U s k = u k := by
      intro k
      have hTinv := congrFun (congrArg (listToRatMat d d Tinv *ᵥ ·) hDu) k
      rw [mulVec_smul, mulVec_mulVec, hmul2, one_mulVec] at hTinv
      have hdiv : ((listToRatMat d d Tinv *ᵥ fun r ↦ (intRowsOfList d d B_hkz s r : ℚ)) k) /
          (D : ℚ) = (u k : ℚ) := by
        rw [← hTinv, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hD_neQ]
      have hdot : ratDotList d (Tinv.getD k.val [])
          ((B_hkz.getD s.val []).map (Int.cast : ℤ → ℚ)) =
          (listToRatMat d d Tinv *ᵥ fun r ↦ (intRowsOfList d d B_hkz s r : ℚ)) k := by
        rw [ratDotList_eq_dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        dsimp only; rw [intRowsOfList_apply]
        by_cases hr : r.val < (B_hkz.getD s.val []).length
        · rw [List.getD_eq_getElem ((B_hkz.getD s.val []).map (Int.cast : ℤ → ℚ)) 0
              (by rw [List.length_map]; exact hr),
            List.getElem_map, List.getD_eq_getElem (B_hkz.getD s.val []) 0 hr]
        · rw [List.getD_eq_default ((B_hkz.getD s.val []).map (Int.cast : ℤ → ℚ)) 0
              (by rw [List.length_map]; exact Nat.le_of_not_lt hr),
            List.getD_eq_default (B_hkz.getD s.val []) 0 (Nat.le_of_not_lt hr)]
          simp
      rw [intRowsOfList_apply]
      dsimp only [U, recoverUnimodularRows]
      rw [getD_map_range_lk _ _ _ [] s.isLt, getD_map_range_lk _ _ _ 0 k.isLt, hdot, hdiv,
        Rat.num_intCast]
    have hfun : (fun k : Fin d ↦ (intRowsOfList d d U s k : ℚ)) = fun k ↦ (u k : ℚ) :=
      funext fun k ↦ by rw [hu_eq_U k]
    rw [hfun, hDu]
  have hcombR : ∀ z : Fin d → ℤ,
      let w : Fin d → ℤ := ∑ s : Fin d, z s • intRowsOfList d d U s
      (D : ℝ) • ((listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ) *ᵥ fun k ↦ (w k : ℝ)) =
        (∑ s : Fin d, (z s : ℝ) • realRowsOfList d d B_hkz s).ofLp := by
    intro z w
    funext r
    have hQ : (D : ℚ) * (listToRatMat d d Tlin *ᵥ fun k ↦ (w k : ℚ)) r =
        ∑ s : Fin d, (z s : ℚ) * (intRowsOfList d d B_hkz s r : ℚ) := by
      have hwQ : (fun k : Fin d ↦ (w k : ℚ)) =
          ∑ s : Fin d, (z s : ℚ) • fun k ↦ (intRowsOfList d d U s k : ℚ) := by
        funext k; simp [w, Finset.sum_apply]
      rw [hwQ, mulVec_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hs := congrFun (hU_eq s) r
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      calc (D : ℚ) * ((z s : ℚ) *
            (listToRatMat d d Tlin *ᵥ fun k ↦ (intRowsOfList d d U s k : ℚ)) r)
          = (z s : ℚ) * ((D : ℚ) *
            (listToRatMat d d Tlin *ᵥ fun k ↦ (intRowsOfList d d U s k : ℚ)) r) := by ring
        _ = (z s : ℚ) * (intRowsOfList d d B_hkz s r : ℚ) := by rw [hs]
    have hR : ((D : ℝ)) * ((listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ) *ᵥ fun k ↦ (w k : ℝ)) r =
        ∑ s : Fin d, (z s : ℝ) * (intRowsOfList d d B_hkz s r : ℝ) := by
      have h1 : (((D : ℚ) * (listToRatMat d d Tlin *ᵥ fun k ↦ (w k : ℚ)) r : ℚ) : ℝ) =
          (((∑ s : Fin d, (z s : ℚ) * (intRowsOfList d d B_hkz s r : ℚ) : ℚ) : ℝ)) :=
        congrArg (Rat.cast : ℚ → ℝ) hQ
      simpa [mulVec, dotProduct] using h1
    simpa [realRowsOfList_apply, intToEuclidean_apply_lk, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hR
  have hsurj : ∀ w : Fin d → ℤ, ∃ z : Fin d → ℤ, w = ∑ s : Fin d, z s • intRowsOfList d d U s := by
    intro w
    have hmem : ∑ s : Fin d, w s • intRowsOfList d d L s ∈
        Submodule.span ℤ (Set.range (intRowsOfList d d B_hkz)) := by
      rw [hspan]; exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s, rfl⟩)
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    refine ⟨z, ?_⟩
    set w' : Fin d → ℤ := ∑ s : Fin d, z s • intRowsOfList d d U s
    have hDT_eq : (D : ℚ) • (listToRatMat d d Tlin *ᵥ fun k ↦ (w' k : ℚ)) =
        (D : ℚ) • (listToRatMat d d Tlin *ᵥ fun k ↦ (w k : ℚ)) := by
      rw [← hL_comb w, ← hz]
      funext r
      have hw'Q : (fun k : Fin d ↦ (w' k : ℚ)) =
          ∑ s : Fin d, (z s : ℚ) • fun k ↦ (intRowsOfList d d U s k : ℚ) := by
        funext k; simp [w', Finset.sum_apply]
      rw [Pi.smul_apply, smul_eq_mul, hw'Q, mulVec_sum, Finset.sum_apply, Finset.mul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hs := congrFun (hU_eq s) r
      simp only [Pi.smul_apply, smul_eq_mul] at hs
      calc (D : ℚ) * ((z s : ℚ) *
            (listToRatMat d d Tlin *ᵥ fun k ↦ (intRowsOfList d d U s k : ℚ)) r)
          = (z s : ℚ) * ((D : ℚ) *
            (listToRatMat d d Tlin *ᵥ fun k ↦ (intRowsOfList d d U s k : ℚ)) r) := by ring
        _ = (z s : ℚ) * (intRowsOfList d d B_hkz s r : ℚ) := by rw [hs]
    have hinv := congrArg (listToRatMat d d Tinv *ᵥ ·) hDT_eq
    rw [mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hmul2, one_mulVec,
      one_mulVec] at hinv
    funext k
    have hk := congrFun hinv k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    have hk' := mul_left_cancel₀ hD_neQ hk
    exact_mod_cast hk'.symm
  have hU_li : LinearIndependent ℝ (realRowsOfList d d U) := by
    have hspan_top : Submodule.span ℝ (Set.range (realRowsOfList d d U)) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ k : Fin d, v.ofLp k • intToEuclidean (Pi.single k (1 : ℤ) : Fin d → ℤ) := by
        apply WithLp.ofLp_injective 2; ext j
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          intToEuclidean_apply_lk]
        have : ∀ k : Fin d, v.ofLp k * (((Pi.single k (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) =
            if k = j then v.ofLp j else 0 := fun k ↦ by
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        simp [this]
      rw [hv]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨z, hz⟩ := hsurj (Pi.single k 1)
      have heq : intToEuclidean (Pi.single k 1) = ∑ s : Fin d, (z s : ℝ) • realRowsOfList d d U s :=
        by
        rw [hz, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]; rfl
      rw [heq]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_top.symm)
      (by simp)
  exact ⟨hlen, hrlen, hU_eq, hcombR, hsurj, hU_li⟩

/-- Exact Gram–Schmidt norm decomposition for `centerGSCoords`:
`(D : ℝ)^2 * ∑ j, (TlinR *ᵥ (w - cR)) j ^ 2 = ∑ r, (projCoordR b_hkz z r - tCoordR r)^2 * ‖b*_r‖^2`.
-/
theorem centerGSCoords_norm_sq_eq (d : ℕ) (Tlin Tinv : List (List ℚ)) (c : List ℚ)
    (B_hkz : List (List ℤ))
    (hmul1 : listToRatMat d d Tlin * listToRatMat d d Tinv = 1)
    (hmul2 : listToRatMat d d Tinv * listToRatMat d d Tlin = 1)
    (hspan : Submodule.span ℤ (Set.range (intRowsOfList d d B_hkz)) =
      Submodule.span ℤ (Set.range (intRowsOfList d d (scaledColBasis d Tlin))))
    (hli : LinearIndependent ℝ (realRowsOfList d d B_hkz)) :
    let D := matDenomProd d Tlin
    let U := recoverUnimodularRows d D Tinv B_hkz
    let G := gsList d d B_hkz
    let lamSq := gsNormSqList d d G
    let tCoord := centerGSCoords d D Tlin c G lamSq
    let TlinR := (listToRatMat d d Tlin).map (Rat.cast : ℚ → ℝ)
    let cR : Fin d → ℝ := fun j ↦ (listToRatVec d c j : ℝ)
    ∀ z : Fin d → ℤ,
      let w : Fin d → ℤ := ∑ s : Fin d, z s • intRowsOfList d d U s
      ((D : ℝ) ^ 2) * ∑ j : Fin d, (TlinR *ᵥ ((fun k ↦ (w k : ℝ)) - cR)) j ^ 2 =
        ∑ r : Fin d,
          (projCoordR (realRowsOfList d d B_hkz) (fun s ↦ (z s : ℝ)) r -
            (tCoord.getD r.val 0 : ℝ)) ^ 2 *
            ‖gramSchmidt ℝ (realRowsOfList d d B_hkz) r‖ ^ 2 := by
  intro D U G lamSq tCoord TlinR cR z w
  set b := realRowsOfList d d B_hkz
  set tVec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ((D : ℝ) • (TlinR *ᵥ cR))
  -- Expand `tVec` in the orthogonal basis `gramSchmidt ℝ b` (which spans `ℝ^d`).
  have hgs_orth : Pairwise fun r s : Fin d ↦ inner ℝ (gramSchmidt ℝ b r) (gramSchmidt ℝ b s) = 0 :=
    fun _ _ hrs ↦ gramSchmidt_orthogonal ℝ b hrs
  have hgs_li : LinearIndependent ℝ (gramSchmidt ℝ b) :=
    gramSchmidt_linearIndependent hli
  have hgs_span : Submodule.span ℝ (Set.range (gramSchmidt ℝ b)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hgs_li, Fintype.card_fin, finrank_euclideanSpace_fin])
  have htCoord_eq : ∀ r : Fin d,
      (tCoord.getD r.val 0 : ℝ) = inner ℝ (gramSchmidt ℝ b r) tVec / ‖gramSchmidt ℝ b r‖ ^ 2 := by
    intro r
    unfold tCoord centerGSCoords
    rw [getD_map_range_lk _ _ _ 0 r.isLt]
    have hlam_r : (lamSq.getD r.val 0 : ℝ) = ‖gramSchmidt ℝ b r‖ ^ 2 := gsNormSqList_spec hli r
    have hlam_pos : (0 : ℝ) < (lamSq.getD r.val 0 : ℝ) := by
      rw [hlam_r]; exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hli))
    have hlam_ne : lamSq.getD r.val 0 ≠ 0 := by
      intro h0; rw [h0, Rat.cast_zero] at hlam_pos; exact lt_irrefl 0 hlam_pos
    simp only [hlam_ne, decide_false, Bool.false_eq_true, ↓reduceIte, Rat.cast_div, hlam_r]
    congr 1
    rw [ratDotList_eq_dotProduct]
    have hgs_r := gsList_spec hli r
    have htR_eq : tVec = ratToEuclidean fun k : Fin d ↦
        (((List.range d).map fun j ↦ (D : ℚ) * ratDotList d (Tlin.getD j []) c).getD k.val 0) := by
      apply WithLp.ofLp_injective 2; ext k
      change tVec.ofLp k = (ratToEuclidean _).ofLp k
      have hrat := ratToEuclidean_apply (fun k' : Fin d ↦
        ((List.range d).map fun j ↦ (D : ℚ) * ratDotList d (Tlin.getD j []) c).getD k'.val 0) k
      change tVec.ofLp k = (ratToEuclidean _ k)
      rw [hrat, getD_map_range_lk _ _ _ 0 k.isLt, ratDotList_eq_dotProduct]
      simp only [tVec, Pi.smul_apply, smul_eq_mul, TlinR, cR, mulVec, dotProduct,
        Matrix.map_apply, listToRatMat_apply, listToRatVec_apply, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_sum]
    rw [← hgs_r, htR_eq, inner_ratToEuclidean, dotProduct_comm]
  have htVec_expand : tVec = ∑ r : Fin d, (tCoord.getD r.val 0 : ℝ) • gramSchmidt ℝ b r := by
    have hmem : tVec ∈ Submodule.span ℝ (Set.range (gramSchmidt ℝ b)) := by rw [hgs_span]; trivial
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    rw [← hα]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [htCoord_eq r, ← hα, inner_sum]
    have hterm : ∀ s : Fin d,
        inner ℝ (gramSchmidt ℝ b r) (α s • gramSchmidt ℝ b s) =
          if s = r then α r * ‖gramSchmidt ℝ b r‖ ^ 2 else 0 := fun s ↦ by
      rw [inner_smul_right]
      by_cases hsr : s = r
      · subst hsr; rw [real_inner_self_eq_norm_sq]; simp
      · rw [hgs_orth (Ne.symm hsr)]; simp [hsr]
    have hpos : ‖gramSchmidt ℝ b r‖ ^ 2 ≠ 0 :=
      (sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hli))).ne'
    simp [hterm, mul_div_cancel_right₀ _ hpos]
  -- Expand `(D : ℝ) • (TlinR *ᵥ (w - cR))` in `gramSchmidt ℝ b`.
  have hw_vec : WithLp.toLp 2 ((D : ℝ) • (TlinR *ᵥ ((fun k ↦ (w k : ℝ)) - cR))) =
      ∑ r : Fin d,
        (projCoordR b (fun s ↦ (z s : ℝ)) r - (tCoord.getD r.val 0 : ℝ)) • gramSchmidt ℝ b r := by
    have hw_comb := (recoverUnimodularRows_spec d Tlin Tinv B_hkz hmul1 hmul2 hspan).2.2.2.1 z
    have hdiff : WithLp.toLp 2 ((D : ℝ) • (TlinR *ᵥ ((fun k ↦ (w k : ℝ)) - cR))) =
        (∑ s : Fin d, (z s : ℝ) • b s) - tVec := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_sub]
      ext k
      have hk := congrFun hw_comb k
      dsimp only [D, U, w, TlinR, b] at hk ⊢
      simp only [tVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_sub]
      rw [← hk]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, sum_smul_eq_sum_projCoordR, htVec_expand, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [sub_smul]
  have hlhs : ‖WithLp.toLp 2 ((D : ℝ) • (TlinR *ᵥ ((fun k ↦ (w k : ℝ)) - cR)))‖ ^ 2 =
      ((D : ℝ) ^ 2) * ∑ j : Fin d, (TlinR *ᵥ ((fun k ↦ (w k : ℝ)) - cR)) j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [← hlhs, hw_vec, ← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_inner]
  have hterm : ∀ s : Fin d,
      inner ℝ ((projCoordR b (fun t ↦ (z t : ℝ)) s - (tCoord.getD s.val 0 : ℝ)) •
          gramSchmidt ℝ b s)
        ((projCoordR b (fun t ↦ (z t : ℝ)) r - (tCoord.getD r.val 0 : ℝ)) •
          gramSchmidt ℝ b r) =
        if s = r then
          (projCoordR b (fun t ↦ (z t : ℝ)) r - (tCoord.getD r.val 0 : ℝ)) ^ 2 *
            ‖gramSchmidt ℝ b r‖ ^ 2
        else 0 := fun s ↦ by
    rw [inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    by_cases hsr : s = r
    · subst hsr; rw [real_inner_self_eq_norm_sq]; simp [sq, mul_assoc]
    · rw [hgs_orth hsr]; simp [hsr]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]; simp

/-- `argmaxRatIdx d l` returns an index `< d` achieving the maximum of `l.getD s 0` (`1 ≤ d`). -/
theorem argmaxRatIdx_spec {d : ℕ} (hd : 1 ≤ d) (l : List ℚ) :
    argmaxRatIdx d l < d ∧ ∀ s : Fin d, l.getD s.val 0 ≤ l.getD (argmaxRatIdx d l) 0 := by
  unfold argmaxRatIdx
  suffices ∀ k : ℕ, 1 ≤ k → k ≤ d →
      let best := (List.range k).foldl
        (fun b s ↦ if decide (l.getD b 0 < l.getD s 0) then s else b) 0
      best < k ∧ ∀ s : ℕ, s < k → l.getD s 0 ≤ l.getD best 0 by
    obtain ⟨h1, h2⟩ := this d hd le_rfl
    exact ⟨h1, fun s ↦ h2 s.val s.isLt⟩
  intro k hk _
  induction k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · obtain ⟨hb_lt, hb_max⟩ := ih (by omega) (by omega)
      set best := (List.range m).foldl
        (fun b s ↦ if decide (l.getD b 0 < l.getD s 0) then s else b) 0
      dsimp only
      by_cases hlt : l.getD best 0 < l.getD m 0
      · simp only [hlt, decide_true, ↓reduceIte]
        refine ⟨by omega, fun s hs ↦ ?_⟩
        rcases (show s < m ∨ s = m by omega) with h1 | rfl
        · exact (hb_max s h1).trans hlt.le
        · exact le_rfl
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, fun s hs ↦ ?_⟩
        rcases (show s < m ∨ s = m by omega) with h1 | rfl
        · exact hb_max s h1
        · exact not_lt.mp hlt

/-- Babai nearest-plane integer candidate lifted back into `ℤ^n`. -/
@[expose] def lkBabaiSol (n d' : ℕ) (x₀' : List ℤ) (B' U : List (List ℤ))
    (mu : List (List ℚ)) (tCoord : List ℚ) : List ℤ :=
  let zBab := decodeMixedRadix d' 0 mu tCoord (List.replicate d' 0) 0
  let wBab := combineIntRows d' d' U zBab
  liftSubLatticeVec n x₀' B' wBab

/-- Child normalized sublattice for branch index `idx` at Kannan split index `j₀ < d'`. -/
@[expose] def lkChildSubLattice (n B_box d' j₀ : ℕ) (x₀' : List ℤ) (B' U : List (List ℤ))
    (mu : List (List ℚ)) (tCoord : List ℚ) (rad : List ℕ) (idx : ℕ) :
    Option (List ℤ × List (List ℤ)) :=
  let z := decodeMixedRadix d' j₀ mu tCoord rad idx
  let wShift := combineIntRows d' d' U z
  let x₀c := liftSubLatticeVec n x₀' B' wShift
  let Bc := (List.range j₀).map fun r ↦
    combineIntRows B'.length n B' (U.getD r [])
  normalizeSubLattice n B_box x₀c Bc

end KannanLatticeBridge

end Papers.arxiv_2409_03681
