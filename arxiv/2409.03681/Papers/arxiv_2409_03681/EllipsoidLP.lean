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

public import Papers.arxiv_2409_03681.Defs
public import Papers.arxiv_2409_03681.EllipsoidCore
public import Papers.arxiv_2409_03681.EllipsoidFeas
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational LP Solution Finding and Optimization via the Ellipsoid Method

Builds exact rational linear programming primitives on top of the fixed-point ellipsoid feasibility
oracle `lpFeasible` (`EllipsoidFeas.lean`) and Bareiss–Jordan rational linear system solver
`Cslib.LinearAlgebra.ratSolve`:

* `RatLPIneq` and `clearRatLP`: rational inequality systems `A *ᵥ x ≤ b` reduced to `IntLPIneq` by
  per-row positive denominator clearing (`Cslib.LinearAlgebra.clearDenoms`).
* `lpFindSolution`: extracts an exact rational feasible point `x ∈ ℚ^n` for `A *ᵥ x ≤ b` by
  identifying all implicitly tight rows via `lpFeasible` and calling `ratSolve` once on the tight
  subsystem; proved sound and complete via a pure `ℚ` ray-intersection argument.
* `lpOptimize`: maximizes `c ⬝ᵥ x` over `A *ᵥ x ≤ b` by solving the single primal–dual inequality
  system `{ A x ≤ b, y ≥ 0, Aᵀ y = c, bᵀ y ≤ cᵀ x }`, proved exact via `Matrix.LinearProgramming`.
* `ratLpFeasible`, `ratLpFindSolution`, `ratLpOptimize`: rational wrappers.

Polynomial-time multi-tape TM certificates and recession-ray boundedness equivalences live in
`EllipsoidLPPoly.lean`.

## Main definitions

* `Papers.arxiv_2409_03681.RatLPIneq`
* `Papers.arxiv_2409_03681.clearRatLP`
* `Papers.arxiv_2409_03681.lpFindSolution`
* `Papers.arxiv_2409_03681.lpOptimize`
* `Papers.arxiv_2409_03681.ratLpFeasible`
* `Papers.arxiv_2409_03681.ratLpFindSolution`
* `Papers.arxiv_2409_03681.ratLpOptimize`

## Main results

* `Papers.arxiv_2409_03681.clearRatLP_feasible_iff`
* `Papers.arxiv_2409_03681.lpFindSolution_spec`
* `Papers.arxiv_2409_03681.lpOptimize_spec`
* `Papers.arxiv_2409_03681.ratLpFeasible_iff`
* `Papers.arxiv_2409_03681.ratLpFindSolution_spec`
* `Papers.arxiv_2409_03681.ratLpOptimize_spec`
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Turing.MultiTapeTM
open scoped BigOperators

private lemma getD_map_eq {α β : Type*} (f : α → β) (l : List α) (d₁ : α) (d₂ : β)
    (i : ℕ) (hi : i < l.length) :
    (l.map f).getD i d₂ = f (l.getD i d₁) := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_map_range {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_take_of_lt {α : Type*} (l : List α) (n i : ℕ) (d : α) (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

section RatLPIneqDefs

/-- Encodable rational inequality system `A *ᵥ x ≤ b` with `m` rows and `n` columns. -/
structure RatLPIneq where
  /-- Number of inequalities `m`. -/
  numRows : ℕ
  /-- Number of variables `n`. -/
  numCols : ℕ
  /-- Coefficient rows of `A ∈ ℚ^{m × n}`, padded or truncated to `numRows × numCols`. -/
  rows : List (List ℚ)
  /-- Right-hand side `b ∈ ℚ^m`, padded or truncated to `numRows`. -/
  rhs : List ℚ
  deriving DecidableEq, Repr

namespace RatLPIneq

/-- Canonical binary encoding of `RatLPIneq` (unary dimensions, rational entries). -/
enc_structure enc : RatLPIneq where
  numRows : encUnary, numCols : encUnary, rows : (encList (encList encRat)),
  rhs : (encList encRat)

/-- Matrix view `A ∈ ℚ^{m × n}` of a `RatLPIneq`. -/
@[expose] def toMatrix (P : RatLPIneq) : Matrix (Fin P.numRows) (Fin P.numCols) ℚ :=
  fun i j ↦ (P.rows.getD i.val []).getD j.val 0

/-- Right-hand side vector `b ∈ ℚ^m` of a `RatLPIneq`. -/
@[expose] def toRhs (P : RatLPIneq) : Fin P.numRows → ℚ :=
  fun i ↦ P.rhs.getD i.val 0

end RatLPIneq

/-- Clear per-row denominators of a `RatLPIneq` via `Cslib.LinearAlgebra.clearDenoms`, yielding an
equivalent `IntLPIneq` of identical dimensions. -/
@[expose] def clearRatLP (P : RatLPIneq) : IntLPIneq :=
  let aug := Cslib.LinearAlgebra.clearDenoms
    (Cslib.LinearAlgebra.augmentRatTable ⟨P.numRows, P.numCols, P.rows⟩ P.rhs)
  { numRows := P.numRows
    numCols := P.numCols
    rows := aug.rows.map fun r ↦ r.take P.numCols
    rhs := aug.rows.map fun r ↦ r.getD P.numCols 0 }

/-- Explicit row-and-RHS characterization of `clearRatLP P`. -/
theorem clearRatLP_eq_mk (P : RatLPIneq) :
    clearRatLP P =
      let augRow : ℕ → List ℚ := fun i ↦
        ((List.range P.numCols).map fun j ↦ (P.rows.getD i []).getD j 0) ++ [P.rhs.getD i 0]
      { numRows := P.numRows
        numCols := P.numCols
        rows := ((List.range P.numRows).map fun i ↦
          Cslib.LinearAlgebra.clearRow (augRow i)).map fun r ↦ r.take P.numCols
        rhs := ((List.range P.numRows).map fun i ↦
          Cslib.LinearAlgebra.clearRow (augRow i)).map fun r ↦ r.getD P.numCols 0 } := by
  unfold clearRatLP Cslib.LinearAlgebra.clearDenoms Cslib.LinearAlgebra.augmentRatTable
    Cslib.LinearAlgebra.normalizedRatRow
  dsimp only [Cslib.RowTable.entry]
  congr 1 <;>
  · congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hilt : i < P.numRows := List.mem_range.mp hi
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_map_range _ _ _ [] hilt]
    by_cases hj : j < P.numCols
    · rw [List.getElem_append_left (by simp [hj]), List.getElem_map, List.getElem_range,
        List.getD_append _ _ _ _ (by simp [hj]), getD_map_range _ _ _ 0 hj]
    · have hjeq : j = P.numCols := by
        simp only [List.length_append, List.length_map, List.length_range,
          List.length_singleton] at hj2
        omega
      subst hjeq
      rw [List.getElem_append_right (by simp), List.getD_append_right _ _ _ _ (by simp)]
      simp

theorem clearRatLP_feasible_iff (P : RatLPIneq) (x : Fin P.numCols → ℚ) :
    (clearRatLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        (fun i ↦ ((clearRatLP P).toRhs i : ℚ)) ↔
      P.toMatrix *ᵥ x ≤ P.toRhs := by
  let M : Cslib.LinearAlgebra.RatTable := ⟨P.numRows, P.numCols, P.rows⟩
  let augRat := Cslib.LinearAlgebra.augmentRatTable M P.rhs
  have hwf : (Cslib.LinearAlgebra.clearDenoms augRat).WellFormed :=
    Cslib.LinearAlgebra.clearDenoms_wellFormed augRat
  have hlen : (Cslib.LinearAlgebra.clearDenoms augRat).rows.length = P.numRows := hwf.1
  have hmat : ∀ (i : Fin P.numRows) (j : Fin P.numCols),
      ((clearRatLP P).toMatrix i j : ℚ) =
        (Cslib.LinearAlgebra.rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ) * P.toMatrix i j := by
    intro i j
    have hi : i.val < (Cslib.LinearAlgebra.clearDenoms augRat).rows.length := by
      rw [hlen]; exact i.isLt
    have hi_aug : i.val < augRat.numRows := i.isLt
    have hj_aug : j.val < augRat.numCols := by
      change j.val < P.numCols + 1; omega
    have hent : (clearRatLP P).toMatrix i j =
        (Cslib.LinearAlgebra.clearDenoms augRat).toMatrix ⟨i.val, hi_aug⟩ ⟨j.val, hj_aug⟩ := by
      change (((Cslib.LinearAlgebra.clearDenoms augRat).rows.map fun r ↦ r.take P.numCols).getD
          i.val []).getD j.val 0 =
        ((Cslib.LinearAlgebra.clearDenoms augRat).rows.getD i.val []).getD j.val 0
      rw [getD_map_eq (fun r ↦ r.take P.numCols)
        (Cslib.LinearAlgebra.clearDenoms augRat).rows [] [] i.val hi]
      exact getD_take_of_lt _ _ _ _ j.isLt
    have hcd := Cslib.LinearAlgebra.clearDenoms_toMatrix_apply augRat ⟨i.val, hi_aug⟩
      ⟨j.val, hj_aug⟩
    rw [hent]
    refine hcd.trans ?_
    rw [Cslib.LinearAlgebra.augmentRatTable_toMatrix_apply]
    have hj : j.val < M.numCols := j.isLt
    simp only [hj, ↓reduceDIte]
    rfl
  have hrhs : ∀ i : Fin P.numRows,
      ((clearRatLP P).toRhs i : ℚ) =
        (Cslib.LinearAlgebra.rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ) * P.toRhs i := by
    intro i
    have hi : i.val < (Cslib.LinearAlgebra.clearDenoms augRat).rows.length := by
      rw [hlen]; exact i.isLt
    have hi_aug : i.val < augRat.numRows := i.isLt
    have hn_aug : P.numCols < augRat.numCols := Nat.lt_succ_self P.numCols
    have hent : (clearRatLP P).toRhs i =
        (Cslib.LinearAlgebra.clearDenoms augRat).toMatrix ⟨i.val, hi_aug⟩ ⟨P.numCols, hn_aug⟩ := by
      change ((Cslib.LinearAlgebra.clearDenoms augRat).rows.map fun r ↦ r.getD P.numCols 0).getD
          i.val 0 =
        ((Cslib.LinearAlgebra.clearDenoms augRat).rows.getD i.val []).getD P.numCols 0
      exact getD_map_eq (fun r ↦ r.getD P.numCols 0)
        (Cslib.LinearAlgebra.clearDenoms augRat).rows [] 0 i.val hi
    have hcd := Cslib.LinearAlgebra.clearDenoms_toMatrix_apply augRat ⟨i.val, hi_aug⟩
      ⟨P.numCols, hn_aug⟩
    rw [hent]
    refine hcd.trans ?_
    rw [Cslib.LinearAlgebra.augmentRatTable_toMatrix_apply]
    have hnot : ¬ P.numCols < M.numCols := lt_irrefl _
    simp only [hnot, ↓reduceDIte]
    rfl
  have hlhs_eq : ∀ i : Fin P.numRows,
      ((clearRatLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) i =
        (Cslib.LinearAlgebra.rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ) * (P.toMatrix *ᵥ x) i := by
    intro i
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((clearRatLP P).toMatrix i j : ℚ) * x j = _
    rw [hmat i j, mul_assoc]
  constructor <;> intro h i
  · have hi : ((clearRatLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) i ≤
        ((clearRatLP P).toRhs i : ℚ) := h i
    have hpos : (0 : ℚ) < (Cslib.LinearAlgebra.rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ) := by
      exact_mod_cast Cslib.LinearAlgebra.rowMultiplier_pos augRat ⟨i.val, i.isLt⟩
    rw [hlhs_eq i, hrhs i] at hi
    exact le_of_mul_le_mul_left hi hpos
  · change ((clearRatLP P).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) i ≤
      ((clearRatLP P).toRhs i : ℚ)
    have hpos : (0 : ℚ) ≤ (Cslib.LinearAlgebra.rowMultiplier augRat ⟨i.val, i.isLt⟩ : ℚ) := by
      exact_mod_cast (Cslib.LinearAlgebra.rowMultiplier_pos augRat ⟨i.val, i.isLt⟩).le
    rw [hlhs_eq i, hrhs i]
    exact mul_le_mul_of_nonneg_left (h i) hpos

end RatLPIneqDefs

section LPFindSolution

/-- Normalized `i`-th row of an `IntLPIneq` of exact length `P.numCols`. -/
@[expose] def intLPNormRow (P : IntLPIneq) (i : ℕ) : List ℤ :=
  (List.range P.numCols).map fun j ↦ (P.rows.getD i []).getD j 0

/-- Length of `intLPNormRow P i` equals `P.numCols`. -/
theorem intLPNormRow_length (P : IntLPIneq) (i : ℕ) : (intLPNormRow P i).length = P.numCols := by
  simp only [intLPNormRow, List.length_map]
  exact List.length_range (n := P.numCols)

/-- Entrywise `getElem` evaluation of `intLPNormRow P i`. -/
theorem intLPNormRow_getElem (P : IntLPIneq) (i j : ℕ) (hj : j < (intLPNormRow P i).length) :
    (intLPNormRow P i)[j] = (P.rows.getD i []).getD j 0 := by
  simp only [intLPNormRow, List.getElem_map]
  exact congrArg (fun k ↦ (P.rows.getD i []).getD k 0) (List.getElem_range _)

/-- Entrywise `getD` evaluation of `intLPNormRow P i` for `j < P.numCols`. -/
theorem intLPNormRow_getD (P : IntLPIneq) (i j : ℕ) (hj : j < P.numCols) :
    (intLPNormRow P i).getD j 0 = (P.rows.getD i []).getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [intLPNormRow_length P i]; exact hj),
    intLPNormRow_getElem P i]

/-- Inequality system obtained from `P` by additionally enforcing `A_k x ≥ b_k` (i.e.,
`-A_k x ≤ -b_k`) for every index `k ∈ tight`. -/
@[expose] def tightenedLP (P : IntLPIneq) (tight : List ℕ) : IntLPIneq where
  numRows := P.numRows + tight.length
  numCols := P.numCols
  rows := (List.range P.numRows).map (intLPNormRow P) ++
    tight.map fun k ↦ (intLPNormRow P k).map (-·)
  rhs := (List.range P.numRows).map (fun i ↦ P.rhs.getD i 0) ++
    tight.map fun k ↦ -(P.rhs.getD k 0)

/-- One step of constraint tightening: keep row `i` forced to equality iff still feasible. -/
@[expose] def tightenStep (P : IntLPIneq) (tight : List ℕ) (i : ℕ) : List ℕ :=
  if lpFeasible (tightenedLP P (tight ++ [i])) then tight ++ [i] else tight

/-- Length bound on `tightenStep P tight i`. -/
theorem tightenStep_length_le (P : IntLPIneq) (tight : List ℕ) (i : ℕ) :
    (tightenStep P tight i).length ≤ tight.length + 1 := by
  by_cases h : lpFeasible (tightenedLP P (tight ++ [i]))
  · simp only [tightenStep, h, ↓reduceIte, List.length_append, List.length_singleton, le_refl]
  · simp only [tightenStep, h, Bool.false_eq_true, ↓reduceIte, Nat.le_add_right]

/-- Membership characterization for `tightenStep P tight i`: any element came from `tight` or equals
`i`. -/
theorem mem_tightenStep_subset (P : IntLPIneq) (tight : List ℕ) (i k : ℕ)
    (hk : k ∈ tightenStep P tight i) : k ∈ tight ∨ k = i := by
  by_cases h : lpFeasible (tightenedLP P (tight ++ [i]))
  · simp only [tightenStep, h, ↓reduceIte] at hk
    rcases List.mem_append.mp hk with h1 | h2
    · exact Or.inl h1
    · simp only [List.mem_singleton] at h2; exact Or.inr h2
  · simp only [tightenStep, h, Bool.false_eq_true, ↓reduceIte] at hk
    exact Or.inl hk

/-- Maximal list of row indices `< P.numRows` that can simultaneously be forced to equality. -/
@[expose] def findTightRows (P : IntLPIneq) : List ℕ :=
  (List.range P.numRows).foldl (tightenStep P) []

/-- Every index returned by `findTightRows P` is strictly less than `P.numRows`. -/
theorem findTightRows_mem_lt (P : IntLPIneq) : ∀ k ∈ findTightRows P, k < P.numRows := by
  unfold findTightRows
  suffices ∀ (l acc : List ℕ), (∀ k ∈ l, k < P.numRows) → (∀ k ∈ acc, k < P.numRows) →
      ∀ k ∈ l.foldl (tightenStep P) acc, k < P.numRows from
    this _ [] (fun _ h ↦ List.mem_range.mp h) (fun _ h ↦ by cases h)
  intro l
  induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons hd tl ih =>
    intro acc hl hacc
    refine ih _ (fun k hk ↦ hl k (List.mem_cons_of_mem _ hk)) fun k hk ↦ ?_
    rcases mem_tightenStep_subset P acc hd k hk with h1 | rfl
    · exact hacc k h1
    · exact hl _ List.mem_cons_self

/-- Rational equality system consisting of the rows of `P` indexed by `tight`. -/
@[expose] def tightEqSystem (P : IntLPIneq) (tight : List ℕ) :
    Cslib.LinearAlgebra.LinearSystemInput where
  matrix :=
    { numRows := tight.length
      numCols := P.numCols
      rows := tight.map fun k ↦ (intLPNormRow P k).map (Int.cast : ℤ → ℚ) }
  rhs := tight.map fun k ↦ (P.rhs.getD k 0 : ℚ)

/-- Extract an exact rational feasible point `x ∈ ℚ^n` for `A *ᵥ x ≤ b`, or `none` iff
infeasible. -/
@[expose] def lpFindSolution (P : IntLPIneq) : Option (List ℚ) :=
  if lpFeasible P then
    (Cslib.LinearAlgebra.ratSolve (tightEqSystem P (findTightRows P))).solution
  else none

/-- If `lpFindSolution P = some x`, then `x` comes from `ratSolve` on the tight equality system
`tightEqSystem P (findTightRows P)`. -/
theorem lpFindSolution_eq_some_iff_ratSolve (P : IntLPIneq) (x : List ℚ) :
    lpFindSolution P = some x →
      (Cslib.LinearAlgebra.ratSolve (tightEqSystem P (findTightRows P))).solution = some x := by
  by_cases h : lpFeasible P
  · simp only [lpFindSolution, h, ↓reduceIte]; exact id
  · simp only [lpFindSolution, h, Bool.false_eq_true, ↓reduceIte]; intro h'; cases h'

/-- Feasibility of `tightenedLP P tight` is equivalent to feasibility of `P` together with equality
on every row index `k ∈ tight`. -/
theorem tightenedLP_feasible_iff (P : IntLPIneq) (tight : List ℕ)
    (ht : ∀ k ∈ tight, k < P.numRows) (x : Fin P.numCols → ℚ) :
    (tightenedLP P tight).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        (fun i ↦ ((tightenedLP P tight).toRhs i : ℚ)) ↔
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) ∧
       ∀ k (hk : k ∈ tight),
         (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) ⟨k, ht k hk⟩ =
           (P.toRhs ⟨k, ht k hk⟩ : ℚ)) := by
  set A := P.toMatrix.map (Int.cast : ℤ → ℚ)
  set b : Fin P.numRows → ℚ := fun i ↦ (P.toRhs i : ℚ)
  have hrow_lt : ∀ (i : Fin (tightenedLP P tight).numRows) (hi : i.val < P.numRows)
      (j : Fin P.numCols),
      (tightenedLP P tight).toMatrix i j = P.toMatrix ⟨i.val, hi⟩ j := by
    intro i hi j
    change (((List.range P.numRows).map (intLPNormRow P) ++
      tight.map fun k ↦ (intLPNormRow P k).map (-·)).getD i.val []).getD j.val 0 = _
    have hlen1 : ((List.range P.numRows).map (intLPNormRow P)).length = P.numRows := by simp
    rw [List.getD_append _ _ _ _ (by omega), getD_map_range _ _ _ [] hi]
    simp only [intLPNormRow]
    rw [getD_map_range _ _ _ 0 j.isLt]
    rfl
  have hrhs_lt : ∀ (i : Fin (tightenedLP P tight).numRows) (hi : i.val < P.numRows),
      (tightenedLP P tight).toRhs i = P.toRhs ⟨i.val, hi⟩ := by
    intro i hi
    change ((List.range P.numRows).map (fun r ↦ P.rhs.getD r 0) ++
      tight.map fun k ↦ -(P.rhs.getD k 0)).getD i.val 0 = _
    have hlen1 : ((List.range P.numRows).map (fun r ↦ P.rhs.getD r 0)).length = P.numRows := by
      simp
    rw [List.getD_append _ _ _ _ (by omega), getD_map_range _ _ _ 0 hi]
    rfl
  have hrow_ge : ∀ (t : Fin tight.length) (j : Fin P.numCols),
      (tightenedLP P tight).toMatrix ⟨P.numRows + t.val, by
        change P.numRows + t.val < P.numRows + tight.length; omega⟩ j =
        -(P.toMatrix ⟨tight[t.val], ht _ (List.getElem_mem t.isLt)⟩ j) := by
    intro t j
    change (((List.range P.numRows).map (intLPNormRow P) ++
      tight.map fun k ↦ (intLPNormRow P k).map (-·)).getD (P.numRows + t.val) []).getD j.val 0 = _
    have hlen1 : ((List.range P.numRows).map (intLPNormRow P)).length = P.numRows := by simp
    rw [List.getD_append_right _ _ _ _ (by omega), hlen1, Nat.add_sub_cancel_left,
      getD_map_eq (fun k ↦ (intLPNormRow P k).map (-·)) tight 0 [] t.val t.isLt]
    have hget : tight.getD t.val 0 = tight[t.val] := by
      simp [List.getD_eq_getElem?_getD, t.isLt]
    rw [hget]
    have hlen2 : (intLPNormRow P tight[t.val]).length = P.numCols := by simp [intLPNormRow]
    rw [getD_map_eq (-·) (intLPNormRow P tight[t.val]) 0 0 j.val (by omega)]
    simp only [intLPNormRow]
    rw [getD_map_range _ _ _ 0 j.isLt]
    rfl
  have hrhs_ge : ∀ (t : Fin tight.length),
      (tightenedLP P tight).toRhs ⟨P.numRows + t.val, by
        change P.numRows + t.val < P.numRows + tight.length; omega⟩ =
        -(P.toRhs ⟨tight[t.val], ht _ (List.getElem_mem t.isLt)⟩) := by
    intro t
    change ((List.range P.numRows).map (fun r ↦ P.rhs.getD r 0) ++
      tight.map fun k ↦ -(P.rhs.getD k 0)).getD (P.numRows + t.val) 0 = _
    have hlen1 : ((List.range P.numRows).map (fun r ↦ P.rhs.getD r 0)).length = P.numRows := by
      simp
    rw [List.getD_append_right _ _ _ _ (by omega), hlen1, Nat.add_sub_cancel_left,
      getD_map_eq (fun k ↦ -(P.rhs.getD k 0)) tight 0 0 t.val t.isLt]
    have hget : tight.getD t.val 0 = tight[t.val] := by
      simp [List.getD_eq_getElem?_getD, t.isLt]
    rw [hget]
    rfl
  have hmul_lt : ∀ (i : Fin (tightenedLP P tight).numRows) (hi : i.val < P.numRows),
      ((tightenedLP P tight).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) i =
        (A *ᵥ x) ⟨i.val, hi⟩ := by
    intro i hi
    simp only [mulVec, dotProduct, A]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((tightenedLP P tight).toMatrix i j : ℚ) * x j = (P.toMatrix ⟨i.val, hi⟩ j : ℚ) * x j
    rw [hrow_lt i hi j]
  have hmul_ge : ∀ t : Fin tight.length,
      ((tightenedLP P tight).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x)
          ⟨P.numRows + t.val, by change P.numRows + t.val < P.numRows + tight.length; omega⟩ =
        -((A *ᵥ x) ⟨tight[t.val], ht _ (List.getElem_mem t.isLt)⟩) := by
    intro t
    simp only [mulVec, dotProduct, A, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((tightenedLP P tight).toMatrix ⟨P.numRows + t.val, _⟩ j : ℚ) * x j =
      -((P.toMatrix ⟨tight[t.val], ht _ (List.getElem_mem t.isLt)⟩ j : ℚ) * x j)
    rw [hrow_ge t j, Int.cast_neg, neg_mul]
  constructor
  · intro h
    have hAx : A *ᵥ x ≤ b := by
      intro i
      have hilt : i.val < (tightenedLP P tight).numRows := by
        change i.val < P.numRows + tight.length; omega
      have hi : ((tightenedLP P tight).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) ⟨i.val, hilt⟩ ≤
          ((tightenedLP P tight).toRhs ⟨i.val, hilt⟩ : ℚ) := h ⟨i.val, hilt⟩
      rw [hmul_lt ⟨i.val, hilt⟩ i.isLt, hrhs_lt ⟨i.val, hilt⟩ i.isLt] at hi
      exact hi
    refine ⟨hAx, fun k hk ↦ ?_⟩
    obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hk
    have hidx : P.numRows + t < (tightenedLP P tight).numRows := by
      change P.numRows + t < P.numRows + tight.length; omega
    have hi : ((tightenedLP P tight).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) ⟨P.numRows + t, hidx⟩ ≤
        ((tightenedLP P tight).toRhs ⟨P.numRows + t, hidx⟩ : ℚ) := h ⟨P.numRows + t, hidx⟩
    rw [hmul_ge ⟨t, ht_lt⟩, hrhs_ge ⟨t, ht_lt⟩, Int.cast_neg] at hi
    exact le_antisymm (hAx _) (by linarith)
  · rintro ⟨hAx, heq⟩ i
    change ((tightenedLP P tight).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) i ≤
      ((tightenedLP P tight).toRhs i : ℚ)
    by_cases hi : i.val < P.numRows
    · rw [hmul_lt i hi, hrhs_lt i hi]
      exact hAx ⟨i.val, hi⟩
    · have ht_lt : i.val - P.numRows < tight.length := by
        have hlt := i.isLt; change i.val < P.numRows + tight.length at hlt; omega
      have hidx : P.numRows + (i.val - P.numRows) < (tightenedLP P tight).numRows := by
        change P.numRows + (i.val - P.numRows) < P.numRows + tight.length; omega
      have hi_eq : i = ⟨P.numRows + (i.val - P.numRows), hidx⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, hmul_ge ⟨i.val - P.numRows, ht_lt⟩, hrhs_ge ⟨i.val - P.numRows, ht_lt⟩,
        Int.cast_neg, heq _ (List.getElem_mem ht_lt)]

private def TightInv (P : IntLPIneq) (r : ℕ) (tight : List ℕ) : Prop :=
  (∀ k ∈ tight, k < r) ∧
  tight.length ≤ r ∧
  (∃ x : Fin P.numCols → ℚ,
    P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) ∧
    ∀ k ∈ tight, ∀ hlt : k < P.numRows,
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) ⟨k, hlt⟩ = (P.toRhs ⟨k, hlt⟩ : ℚ)) ∧
  (∀ (j : Fin P.numRows), j.val < r → j.val ∉ tight →
    ∀ x : Fin P.numCols → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) →
      (∀ k ∈ tight, ∀ hlt : k < P.numRows,
        (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) ⟨k, hlt⟩ = (P.toRhs ⟨k, hlt⟩ : ℚ)) →
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) j < (P.toRhs j : ℚ))

private lemma tightInv_step (P : IntLPIneq) {r : ℕ} (hr : r < P.numRows)
    {tight : List ℕ} (hinv : TightInv P r tight) :
    TightInv P (r + 1) (tightenStep P tight r) := by
  rcases hinv with ⟨hbound, hlen, hfeas, hstrict⟩
  have ht_lt : ∀ k ∈ tight ++ [r], k < P.numRows := by
    intro k hk
    rcases List.mem_append.mp hk with h1 | h2
    · exact lt_trans (hbound k h1) hr
    · simp only [List.mem_singleton] at h2; omega
  unfold tightenStep
  by_cases htest : lpFeasible (tightenedLP P (tight ++ [r])) = true
  · simp only [htest, ↓reduceIte]
    obtain ⟨x, hx⟩ := (lpFeasible_iff _).mp htest
    obtain ⟨hAx, hxeq⟩ := (tightenedLP_feasible_iff P (tight ++ [r]) ht_lt x).mp hx
    refine ⟨?_, by simp; omega, ⟨x, hAx, fun k hk _ ↦ hxeq k hk⟩, ?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with h1 | h2
      · exact lt_trans (hbound k h1) (Nat.lt_succ_self r)
      · simp only [List.mem_singleton] at h2; omega
    · intro j hj_lt hj_nmem y hAy hyeq
      have hj_ne : j.val ≠ r := fun heq ↦ hj_nmem (by simp [heq])
      have hj_nmem' : j.val ∉ tight := fun hmem ↦ hj_nmem (List.mem_append_left _ hmem)
      exact hstrict j (by omega) hj_nmem' y hAy
        fun k hk hlt ↦ hyeq k (List.mem_append_left _ hk) hlt
  · have hfalse : lpFeasible (tightenedLP P (tight ++ [r])) = false :=
      Bool.eq_false_iff.mpr htest
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun k hk ↦ lt_trans (hbound k hk) (Nat.lt_succ_self r), by omega, hfeas, ?_⟩
    intro j hj_lt hj_nmem y hAy hyeq
    by_cases hjr : j.val < r
    · exact hstrict j hjr hj_nmem y hAy hyeq
    · have hj_eq : j.val = r := by omega
      have hle : (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y) j ≤ (P.toRhs j : ℚ) := hAy j
      refine lt_of_le_of_ne hle fun heq ↦ htest ?_
      refine (lpFeasible_iff _).mpr ⟨y, (tightenedLP_feasible_iff P (tight ++ [r]) ht_lt y).mpr ?_⟩
      refine ⟨hAy, fun k hk ↦ ?_⟩
      rcases List.mem_append.mp hk with h1 | h2
      · exact hyeq k h1 _
      · simp only [List.mem_singleton] at h2
        have hfin : (⟨k, ht_lt k hk⟩ : Fin P.numRows) = j := Fin.ext (by simp [h2, hj_eq])
        rw [hfin]
        exact heq

private lemma tightEqSystem_mulVec_eq_iff (P : IntLPIneq) (tight : List ℕ)
    (ht : ∀ k ∈ tight, k < P.numRows) (x : Fin P.numCols → ℚ) :
    (tightEqSystem P tight).matrix.toMatrix *ᵥ x =
        (fun i : Fin (tightEqSystem P tight).matrix.numRows ↦
          (tightEqSystem P tight).rhs.getD i.val 0) ↔
      ∀ k (hk : k ∈ tight),
        (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) ⟨k, ht k hk⟩ = (P.toRhs ⟨k, ht k hk⟩ : ℚ) := by
  have hmat : ∀ (t : Fin tight.length) (j : Fin P.numCols),
      (tightEqSystem P tight).matrix.toMatrix t j =
        (P.toMatrix ⟨tight[t.val], ht _ (List.getElem_mem t.isLt)⟩ j : ℚ) := by
    intro t j
    change ((tight.map fun k ↦ (intLPNormRow P k).map (Int.cast : ℤ → ℚ)).getD t.val []).getD
      j.val 0 = _
    rw [getD_map_eq (fun k ↦ (intLPNormRow P k).map (Int.cast : ℤ → ℚ)) tight 0 [] t.val t.isLt]
    have hget : tight.getD t.val 0 = tight[t.val] := by
      simp [List.getD_eq_getElem?_getD, t.isLt]
    rw [hget]
    have hlen : (intLPNormRow P tight[t.val]).length = P.numCols := by simp [intLPNormRow]
    rw [getD_map_eq (Int.cast : ℤ → ℚ) (intLPNormRow P tight[t.val]) 0 0 j.val (by omega)]
    simp only [intLPNormRow]
    rw [getD_map_range _ _ _ 0 j.isLt]
    rfl
  have hrhs : ∀ t : Fin tight.length,
      (tightEqSystem P tight).rhs.getD t.val 0 =
        (P.toRhs ⟨tight[t.val], ht _ (List.getElem_mem t.isLt)⟩ : ℚ) := by
    intro t
    change (tight.map fun k ↦ (P.rhs.getD k 0 : ℚ)).getD t.val 0 = _
    rw [getD_map_eq (fun k ↦ (P.rhs.getD k 0 : ℚ)) tight 0 0 t.val t.isLt]
    have hget : tight.getD t.val 0 = tight[t.val] := by
      simp [List.getD_eq_getElem?_getD, t.isLt]
    rw [hget]
    rfl
  have hmul : ∀ t : Fin tight.length,
      ((tightEqSystem P tight).matrix.toMatrix *ᵥ x) t =
        (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x)
          ⟨tight[t.val], ht _ (List.getElem_mem t.isLt)⟩ := by
    intro t
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (tightEqSystem P tight).matrix.toMatrix t j * x j = _
    rw [hmat t j]
    rfl
  constructor
  · intro h k hk
    obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hk
    have hrow : ((tightEqSystem P tight).matrix.toMatrix *ᵥ x) ⟨t, ht_lt⟩ =
        (tightEqSystem P tight).rhs.getD t 0 := congrFun h ⟨t, ht_lt⟩
    exact (hmul ⟨t, ht_lt⟩).symm.trans (hrow.trans (hrhs ⟨t, ht_lt⟩))
  · intro h
    funext t
    exact (hmul t).trans ((h tight[t.val] (List.getElem_mem t.isLt)).trans (hrhs t).symm)

/-- Exact soundness and completeness of `lpFindSolution`: returns `some x` of length `P.numCols`
satisfying `A *ᵥ x ≤ b` iff `A *ᵥ x ≤ b` is rationally feasible, and `none` iff infeasible. -/
theorem lpFindSolution_spec (P : IntLPIneq) :
    (∀ x, lpFindSolution P = some x →
      x.length = P.numCols ∧
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin P.numCols ↦ x.getD j.val 0) ≤
        (fun i ↦ (P.toRhs i : ℚ))) ∧
    (lpFindSolution P = none ↔
      ¬ ∃ x : Fin P.numCols → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ))) := by
  set A := P.toMatrix.map (Int.cast : ℤ → ℚ)
  set b : Fin P.numRows → ℚ := fun i ↦ (P.toRhs i : ℚ)
  by_cases hfeas : lpFeasible P = true
  · have hP : ∃ x : Fin P.numCols → ℚ, A *ᵥ x ≤ b := (lpFeasible_iff P).mp hfeas
    have hfold_inv : ∀ r ≤ P.numRows, TightInv P r ((List.range r).foldl (tightenStep P) []) := by
      intro r hr
      induction r with
      | zero =>
        refine ⟨fun _ h ↦ (by cases h), le_rfl, ?_, fun _ h ↦ by omega⟩
        obtain ⟨x₀, hx₀⟩ := hP
        exact ⟨x₀, hx₀, fun _ h ↦ (by cases h)⟩
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact tightInv_step P (by omega) (ih (by omega))
    have hinv := hfold_inv P.numRows le_rfl
    change TightInv P P.numRows (findTightRows P) at hinv
    rcases hinv with ⟨ht_lt, _, ⟨x₀, hx₀, hx₀_eq⟩, hstrict⟩
    set sys := tightEqSystem P (findTightRows P)
    have hsys_ex : ∃ x : Fin sys.matrix.numCols → ℚ,
        sys.matrix.toMatrix *ᵥ x = fun i ↦ sys.rhs.getD i.val 0 :=
      ⟨x₀, (tightEqSystem_mulVec_eq_iff P _ ht_lt x₀).mpr fun k hk ↦ hx₀_eq k hk _⟩
    have hspec := Cslib.LinearAlgebra.ratSolve_spec sys
    have hne_none : (Cslib.LinearAlgebra.ratSolve sys).solution ≠ none := by
      intro hnone
      exact (hspec.2.mp hnone) hsys_ex
    obtain ⟨yList, hyList⟩ := Option.ne_none_iff_exists'.mp hne_none
    obtain ⟨hylen, hyeq_sys⟩ := hspec.1 yList hyList
    set y : Fin P.numCols → ℚ := fun j ↦ yList.getD j.val 0
    have hyeq : ∀ k (hk : k ∈ findTightRows P),
        (A *ᵥ y) ⟨k, ht_lt k hk⟩ = b ⟨k, ht_lt k hk⟩ :=
      (tightEqSystem_mulVec_eq_iff P _ ht_lt y).mp hyeq_sys
    have hy_feas : A *ᵥ y ≤ b := by
      by_contra hnot
      have hS_ne : (Finset.univ.filter fun j : Fin P.numRows ↦ b j < (A *ᵥ y) j).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hnot
        intro j
        by_contra hgt
        have hmem : j ∈ Finset.univ.filter fun j : Fin P.numRows ↦ b j < (A *ᵥ y) j := by
          simp [lt_of_not_ge hgt]
        rw [hempty] at hmem
        exact Finset.notMem_empty j hmem
      set S := Finset.univ.filter fun j : Fin P.numRows ↦ b j < (A *ᵥ y) j
      have hS_nmem : ∀ j ∈ S, j.val ∉ findTightRows P := by
        intro j hj hmem
        have hlt : b j < (A *ᵥ y) j := (Finset.mem_filter.mp hj).2
        have heq := hyeq j.val hmem
        linarith
      have hS_x0 : ∀ j ∈ S, (A *ᵥ x₀) j < b j := fun j hj ↦
        hstrict j j.isLt (hS_nmem j hj) x₀ hx₀ fun k hk _ ↦ hx₀_eq k hk _
      let tFn : Fin P.numRows → ℚ := fun j ↦ (b j - (A *ᵥ x₀) j) / ((A *ᵥ y) j - (A *ᵥ x₀) j)
      obtain ⟨jStar, hjStar_mem, hjStar_min⟩ := Finset.exists_min_image S tFn hS_ne
      set tStar : ℚ := tFn jStar
      have hjStar_lt : b jStar < (A *ᵥ y) jStar := (Finset.mem_filter.mp hjStar_mem).2
      have hjStar_x0 : (A *ᵥ x₀) jStar < b jStar := hS_x0 jStar hjStar_mem
      have hden_pos : 0 < (A *ᵥ y) jStar - (A *ᵥ x₀) jStar := by linarith
      have htStar_pos : 0 < tStar := div_pos (by linarith) hden_pos
      have htStar_lt_one : tStar < 1 := by
        rw [show tStar = (b jStar - (A *ᵥ x₀) jStar) / ((A *ᵥ y) jStar - (A *ᵥ x₀) jStar) from rfl,
          div_lt_one hden_pos]
        linarith
      let z : Fin P.numCols → ℚ := (1 - tStar) • x₀ + tStar • y
      have hAz : ∀ j : Fin P.numRows,
          (A *ᵥ z) j = (1 - tStar) * (A *ᵥ x₀) j + tStar * (A *ᵥ y) j := by
        intro j
        simp only [z, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hz_feas : A *ᵥ z ≤ b := by
        intro j
        rw [hAz j]
        by_cases hjS : j ∈ S
        · have hj_x0 := hS_x0 j hjS
          have hj_y : b j < (A *ᵥ y) j := (Finset.mem_filter.mp hjS).2
          have hdj : 0 < (A *ᵥ y) j - (A *ᵥ x₀) j := by linarith
          have hle_t : tStar ≤ tFn j := hjStar_min j hjS
          have hmul : tStar * ((A *ᵥ y) j - (A *ᵥ x₀) j) ≤ b j - (A *ᵥ x₀) j := by
            have := mul_le_mul_of_nonneg_right hle_t hdj.le
            rwa [show tFn j = (b j - (A *ᵥ x₀) j) / ((A *ᵥ y) j - (A *ᵥ x₀) j) from rfl,
              div_mul_cancel₀ _ hdj.ne'] at this
          linarith
        · have hj_y : (A *ᵥ y) j ≤ b j := by
            by_contra hgt
            exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
          have hj_x0 : (A *ᵥ x₀) j ≤ b j := hx₀ j
          nlinarith
      have hz_eq : ∀ k ∈ findTightRows P, ∀ hlt : k < P.numRows,
          (A *ᵥ z) ⟨k, hlt⟩ = b ⟨k, hlt⟩ := by
        intro k hk hlt
        rw [hAz ⟨k, hlt⟩, hx₀_eq k hk hlt, hyeq k hk]
        ring
      have hz_jStar : (A *ᵥ z) jStar = b jStar := by
        rw [hAz jStar]
        have hmul : tStar * ((A *ᵥ y) jStar - (A *ᵥ x₀) jStar) = b jStar - (A *ᵥ x₀) jStar := by
          dsimp only [tStar, tFn]
          exact div_mul_cancel₀ _ hden_pos.ne'
        linarith
      have hcontra := hstrict jStar jStar.isLt (hS_nmem jStar hjStar_mem) z hz_feas hz_eq
      linarith
    have hsol_eq : lpFindSolution P = some yList := by
      unfold lpFindSolution
      simp only [hfeas, ↓reduceIte]
      exact hyList
    rw [hsol_eq]
    refine ⟨fun x hx ↦ ?_, by simp [hP]⟩
    obtain rfl := Option.some.inj hx
    exact ⟨hylen, hy_feas⟩
  · have hfalse : lpFeasible P = false := Bool.eq_false_iff.mpr hfeas
    have hnone : lpFindSolution P = none := by unfold lpFindSolution; simp [hfalse]
    have hnotP : ¬ ∃ x : Fin P.numCols → ℚ, A *ᵥ x ≤ b := fun hex ↦
      hfeas ((lpFeasible_iff P).mpr hex)
    rw [hnone]
    exact ⟨fun _ h ↦ (by cases h), by simp [hnotP]⟩

end LPFindSolution

section LPOptimize

/-- Entry `(i, k)` of the primal–dual inequality system for `max { c ⬝ᵥ x : A *ᵥ x ≤ b }`. -/
@[expose] def primalDualEntry (P : IntLPIneq) (c : List ℤ) (i k : ℕ) : ℤ :=
  let m := P.numRows
  let n := P.numCols
  if i < m then
    if k < n then (P.rows.getD i []).getD k 0 else 0
  else if i < m + m then
    if k == n + (i - m) then -1 else 0
  else if i < m + m + n then
    if k < n then 0 else (P.rows.getD (k - n) []).getD (i - (m + m)) 0
  else if i < m + m + n + n then
    if k < n then 0 else -((P.rows.getD (k - n) []).getD (i - (m + m + n)) 0)
  else
    if k < n then -(c.getD k 0) else P.rhs.getD (k - n) 0

/-- Right-hand side entry `i` of the primal–dual inequality system. -/
@[expose] def primalDualRhs (P : IntLPIneq) (c : List ℤ) (i : ℕ) : ℤ :=
  let m := P.numRows
  let n := P.numCols
  if i < m then P.rhs.getD i 0
  else if i < m + m then 0
  else if i < m + m + n then c.getD (i - (m + m)) 0
  else if i < m + m + n + n then -(c.getD (i - (m + m + n)) 0)
  else 0

/-- Single primal–dual integer inequality system in `n + m` variables `(x, y)` encoding optimality
for `max { c ⬝ᵥ x : A *ᵥ x ≤ b }`:
`A x ≤ b`, `-y ≤ 0`, `Aᵀ y ≤ c`, `-Aᵀ y ≤ -c`, `-cᵀ x + bᵀ y ≤ 0`. -/
@[expose] def primalDualLP (P : IntLPIneq) (c : List ℤ) : IntLPIneq :=
  let m := P.numRows
  let n := P.numCols
  { numRows := m + m + n + n + 1
    numCols := n + m
    rows := (List.range (m + m + n + n + 1)).map fun i ↦
      (List.range (n + m)).map fun k ↦ primalDualEntry P c i k
    rhs := (List.range (m + m + n + n + 1)).map fun i ↦ primalDualRhs P c i }

/-- Exact polynomial-time rational LP optimizer for `max { c ⬝ᵥ x : A *ᵥ x ≤ b }`. Returns
`some x` (length `P.numCols`) achieving the maximum iff feasible and bounded above, else `none`. -/
@[expose] def lpOptimize (P : IntLPIneq) (c : List ℤ) : Option (List ℚ) :=
  (lpFindSolution (primalDualLP P c)).map (·.take P.numCols)

private lemma primalDualLP_feasible_iff (P : IntLPIneq) (c : List ℤ)
    (z : Fin (P.numCols + P.numRows) → ℚ) :
    (primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z ≤
        (fun i ↦ ((primalDualLP P c).toRhs i : ℚ)) ↔
      let A := P.toMatrix.map (Int.cast : ℤ → ℚ)
      let b : Fin P.numRows → ℚ := fun i ↦ (P.toRhs i : ℚ)
      let cv : Fin P.numCols → ℚ := fun j ↦ (c.getD j.val 0 : ℚ)
      let x : Fin P.numCols → ℚ := fun j ↦ z ⟨j.val, by omega⟩
      let y : Fin P.numRows → ℚ := fun i ↦ z ⟨P.numCols + i.val, by omega⟩
      A *ᵥ x ≤ b ∧ 0 ≤ y ∧ y ᵥ* A = cv ∧ y ⬝ᵥ b ≤ cv ⬝ᵥ x := by
  let A := P.toMatrix.map (Int.cast : ℤ → ℚ)
  let b : Fin P.numRows → ℚ := fun i ↦ (P.toRhs i : ℚ)
  let cv : Fin P.numCols → ℚ := fun j ↦ (c.getD j.val 0 : ℚ)
  let x : Fin P.numCols → ℚ := fun j ↦ z ⟨j.val, by omega⟩
  let y : Fin P.numRows → ℚ := fun i ↦ z ⟨P.numCols + i.val, by omega⟩
  have hmat : ∀ (i : Fin (primalDualLP P c).numRows) (k : Fin (P.numCols + P.numRows)),
      (primalDualLP P c).toMatrix i k = primalDualEntry P c i.val k.val := by
    intro i k
    have hi : i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1 := i.isLt
    change (((List.range (P.numRows + P.numRows + P.numCols + P.numCols + 1)).map fun i' ↦
      (List.range (P.numCols + P.numRows)).map fun k' ↦ primalDualEntry P c i' k').getD
        i.val []).getD k.val 0 = _
    rw [getD_map_range _ _ _ [] hi, getD_map_range _ _ _ 0 k.isLt]
  have hrhs : ∀ i : Fin (primalDualLP P c).numRows,
      (primalDualLP P c).toRhs i = primalDualRhs P c i.val := by
    intro i
    have hi : i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1 := i.isLt
    change ((List.range (P.numRows + P.numRows + P.numCols + P.numCols + 1)).map
      fun i' ↦ primalDualRhs P c i').getD i.val 0 = _
    rw [getD_map_range _ _ _ 0 hi]
  have hmul : ∀ i : Fin (primalDualLP P c).numRows,
      ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z) i =
        (∑ j : Fin P.numCols, (primalDualEntry P c i.val j.val : ℚ) * x j) +
        (∑ r : Fin P.numRows, (primalDualEntry P c i.val (P.numCols + r.val) : ℚ) * y r) := by
    intro i
    simp only [mulVec, dotProduct]
    change ∑ k : Fin (P.numCols + P.numRows), ((primalDualLP P c).toMatrix i k : ℚ) * z k = _
    rw [Fin.sum_univ_add]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hmat i _]
      rfl
  have hrow1 : ∀ i : Fin P.numRows,
      ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨i.val, by change i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ =
          (A *ᵥ x) i ∧
        ((primalDualLP P c).toRhs ⟨i.val, by
          change i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) = b i := by
    intro i
    rw [hmul, hrhs]
    refine ⟨?_, by simp [primalDualRhs, i.isLt, b, IntLPIneq.toRhs_apply]⟩
    have h2 : (∑ r : Fin P.numRows,
        (primalDualEntry P c i.val (P.numCols + r.val) : ℚ) * y r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        simp [primalDualEntry, i.isLt, show ¬ (P.numCols + r.val < P.numCols) by omega]
    rw [h2, add_zero]
    simp only [mulVec, dotProduct, A, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [primalDualEntry, i.isLt, j.isLt, IntLPIneq.toMatrix_apply]
  have hrow2 : ∀ i : Fin P.numRows,
      ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + i.val, by
            change P.numRows + i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ =
          -y i ∧
        ((primalDualLP P c).toRhs ⟨P.numRows + i.val, by
          change P.numRows + i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ :
          ℚ) = 0 := by
    intro i
    have h1 : ¬ (P.numRows + i.val < P.numRows) := by omega
    have h2 : P.numRows + i.val < P.numRows + P.numRows := by omega
    rw [hmul, hrhs]
    refine ⟨?_, by simp [primalDualRhs, h1, h2]⟩
    have hp1 : (∑ j : Fin P.numCols,
        (primalDualEntry P c (P.numRows + i.val) j.val : ℚ) * x j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : j.val ≠ P.numCols + i.val := by omega
        simp [primalDualEntry, h1, h2, hne]
    have hp2 : (∑ r : Fin P.numRows,
        (primalDualEntry P c (P.numRows + i.val) (P.numCols + r.val) : ℚ) * y r) = -y i := by
      have hterm : ∀ r : Fin P.numRows,
          (primalDualEntry P c (P.numRows + i.val) (P.numCols + r.val) : ℚ) * y r =
            if r = i then -y i else 0 := by
        intro r
        by_cases hr : r = i
        · subst hr; simp [primalDualEntry, h1, h2]
        · have hne : r.val ≠ i.val := fun h ↦ hr (Fin.ext h)
          simp [primalDualEntry, h1, h2, hr, hne]
      simp [hterm]
    rw [hp1, hp2, zero_add]
  have hrow3 : ∀ j : Fin P.numCols,
      ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + P.numRows + j.val, by
            change P.numRows + P.numRows + j.val <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ = (y ᵥ* A) j ∧
        ((primalDualLP P c).toRhs ⟨P.numRows + P.numRows + j.val, by
          change P.numRows + P.numRows + j.val <
            P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) = cv j := by
    intro j
    have h1 : ¬ (P.numRows + P.numRows + j.val < P.numRows) := by omega
    have h2 : ¬ (P.numRows + P.numRows + j.val < P.numRows + P.numRows) := by omega
    have h3 : P.numRows + P.numRows + j.val < P.numRows + P.numRows + P.numCols := by omega
    rw [hmul, hrhs]
    refine ⟨?_, by simp [primalDualRhs, h1, h2, h3, cv]⟩
    have hp1 : (∑ k : Fin P.numCols,
        (primalDualEntry P c (P.numRows + P.numRows + j.val) k.val : ℚ) * x k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [primalDualEntry, h1, h2, h3, k.isLt]
    rw [hp1, zero_add]
    simp only [vecMul, dotProduct, A, Matrix.map_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnot : ¬ (P.numCols + r.val < P.numCols) := by omega
    simp only [primalDualEntry, h1, h2, h3, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
      IntLPIneq.toMatrix_apply]
    ring
  have hrow4 : ∀ j : Fin P.numCols,
      ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + P.numRows + P.numCols + j.val, by
            change P.numRows + P.numRows + P.numCols + j.val <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ = -(y ᵥ* A) j ∧
        ((primalDualLP P c).toRhs ⟨P.numRows + P.numRows + P.numCols + j.val, by
          change P.numRows + P.numRows + P.numCols + j.val <
            P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) = -cv j := by
    intro j
    have h1 : ¬ (P.numRows + P.numRows + P.numCols + j.val < P.numRows) := by omega
    have h2 : ¬ (P.numRows + P.numRows + P.numCols + j.val < P.numRows + P.numRows) := by omega
    have h3 : ¬ (P.numRows + P.numRows + P.numCols + j.val <
        P.numRows + P.numRows + P.numCols) := by omega
    have h4 : P.numRows + P.numRows + P.numCols + j.val <
        P.numRows + P.numRows + P.numCols + P.numCols := by omega
    rw [hmul, hrhs]
    refine ⟨?_, by simp [primalDualRhs, h1, h2, h3, h4, cv]⟩
    have hp1 : (∑ k : Fin P.numCols,
        (primalDualEntry P c (P.numRows + P.numRows + P.numCols + j.val) k.val : ℚ) * x k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [primalDualEntry, h1, h2, h3, h4, k.isLt]
    rw [hp1, zero_add]
    simp only [vecMul, dotProduct, A, Matrix.map_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnot : ¬ (P.numCols + r.val < P.numCols) := by omega
    simp only [primalDualEntry, h1, h2, h3, h4, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
      Int.cast_neg, IntLPIneq.toMatrix_apply]
    ring
  have hrow5 :
      ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + P.numRows + P.numCols + P.numCols, by
            change P.numRows + P.numRows + P.numCols + P.numCols <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ =
          -(cv ⬝ᵥ x) + y ⬝ᵥ b ∧
        ((primalDualLP P c).toRhs ⟨P.numRows + P.numRows + P.numCols + P.numCols, by
          change P.numRows + P.numRows + P.numCols + P.numCols <
            P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) = 0 := by
    have h1 : ¬ (P.numRows + P.numRows + P.numCols + P.numCols < P.numRows) := by omega
    have h2 : ¬ (P.numRows + P.numRows + P.numCols + P.numCols < P.numRows + P.numRows) := by omega
    have h3 : ¬ (P.numRows + P.numRows + P.numCols + P.numCols <
        P.numRows + P.numRows + P.numCols) := by omega
    have h4 : ¬ (P.numRows + P.numRows + P.numCols + P.numCols <
        P.numRows + P.numRows + P.numCols + P.numCols) := by omega
    rw [hmul, hrhs]
    refine ⟨?_, by simp [primalDualRhs, h1, h2, h3]⟩
    congr 1
    · simp only [dotProduct, cv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [primalDualEntry, h1, h2, h3, j.isLt]
    · simp only [dotProduct, b, IntLPIneq.toRhs_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnot : ¬ (P.numCols + r.val < P.numCols) := by omega
      simp only [primalDualEntry, h1, h2, h3, h4, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi : ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨i.val, by change i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ ≤
          ((primalDualLP P c).toRhs ⟨i.val, by
            change i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨i.val, by change i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩
      rw [(hrow1 i).1, (hrow1 i).2] at hi; exact hi
    · intro i
      have hi : ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + i.val, by
            change P.numRows + i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ ≤
          ((primalDualLP P c).toRhs ⟨P.numRows + i.val, by
            change P.numRows + i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ :
            ℚ) :=
        h ⟨P.numRows + i.val, by
          change P.numRows + i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩
      rw [(hrow2 i).1, (hrow2 i).2] at hi; exact neg_nonpos.mp hi
    · funext j
      have h3 : ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + P.numRows + j.val, by
            change P.numRows + P.numRows + j.val <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ ≤
          ((primalDualLP P c).toRhs ⟨P.numRows + P.numRows + j.val, by
            change P.numRows + P.numRows + j.val <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨P.numRows + P.numRows + j.val, by
          change P.numRows + P.numRows + j.val <
            P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩
      have h4 : ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + P.numRows + P.numCols + j.val, by
            change P.numRows + P.numRows + P.numCols + j.val <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ ≤
          ((primalDualLP P c).toRhs ⟨P.numRows + P.numRows + P.numCols + j.val, by
            change P.numRows + P.numRows + P.numCols + j.val <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨P.numRows + P.numRows + P.numCols + j.val, by
          change P.numRows + P.numRows + P.numCols + j.val <
            P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩
      rw [(hrow3 j).1, (hrow3 j).2] at h3
      rw [(hrow4 j).1, (hrow4 j).2] at h4
      linarith
    · have h5 : ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z)
          ⟨P.numRows + P.numRows + P.numCols + P.numCols, by
            change P.numRows + P.numRows + P.numCols + P.numCols <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ ≤
          ((primalDualLP P c).toRhs ⟨P.numRows + P.numRows + P.numCols + P.numCols, by
            change P.numRows + P.numRows + P.numCols + P.numCols <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ : ℚ) :=
        h ⟨P.numRows + P.numRows + P.numCols + P.numCols, by
          change P.numRows + P.numRows + P.numCols + P.numCols <
            P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩
      rw [hrow5.1, hrow5.2] at h5; linarith
  · rintro ⟨hAx, hy, hyA, hgap⟩ i
    change ((primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z) i ≤
      ((primalDualLP P c).toRhs i : ℚ)
    have hilt : i.val < P.numRows + P.numRows + P.numCols + P.numCols + 1 := i.isLt
    by_cases h1 : i.val < P.numRows
    · have hi : i = ⟨i.val, hilt⟩ := Fin.ext rfl
      rw [hi, (hrow1 ⟨i.val, h1⟩).1, (hrow1 ⟨i.val, h1⟩).2]; exact hAx ⟨i.val, h1⟩
    · by_cases h2 : i.val < P.numRows + P.numRows
      · have hi : i = ⟨P.numRows + (i.val - P.numRows), by
          change P.numRows + (i.val - P.numRows) <
            P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hi, (hrow2 ⟨i.val - P.numRows, by omega⟩).1, (hrow2 ⟨i.val - P.numRows, by omega⟩).2]
        have h0 : 0 ≤ y ⟨i.val - P.numRows, by omega⟩ := hy ⟨i.val - P.numRows, by omega⟩
        linarith
      · by_cases h3 : i.val < P.numRows + P.numRows + P.numCols
        · have hi : i = ⟨P.numRows + P.numRows + (i.val - (P.numRows + P.numRows)), by
            change P.numRows + P.numRows + (i.val - (P.numRows + P.numRows)) <
              P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hi, (hrow3 ⟨i.val - (P.numRows + P.numRows), by omega⟩).1,
            (hrow3 ⟨i.val - (P.numRows + P.numRows), by omega⟩).2, hyA]
        · by_cases h4 : i.val < P.numRows + P.numRows + P.numCols + P.numCols
          · have hi : i = ⟨P.numRows + P.numRows + P.numCols +
              (i.val - (P.numRows + P.numRows + P.numCols)), by
              change P.numRows + P.numRows + P.numCols +
                (i.val - (P.numRows + P.numRows + P.numCols)) <
                P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hi, (hrow4 ⟨i.val - (P.numRows + P.numRows + P.numCols), by omega⟩).1,
              (hrow4 ⟨i.val - (P.numRows + P.numRows + P.numCols), by omega⟩).2, hyA]
          · have hi : i = ⟨P.numRows + P.numRows + P.numCols + P.numCols, by
              change P.numRows + P.numRows + P.numCols + P.numCols <
                P.numRows + P.numRows + P.numCols + P.numCols + 1; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hi, hrow5.1, hrow5.2]; linarith

/-- Projection formula for `lpOptimize` in terms of `lpFindSolution` on the primal-dual system. -/
theorem lpOptimize_eq_map (P : IntLPIneq) (c : List ℤ) :
    lpOptimize P c = (lpFindSolution (primalDualLP P c)).map (List.take P.numCols) := rfl

/-- Exact soundness and completeness of `lpOptimize`: returns `some x` of length `P.numCols`
maximizing `c ⬝ᵥ x` over `A *ᵥ x ≤ b` iff feasible and bounded above, and `none` otherwise. -/
theorem lpOptimize_spec (P : IntLPIneq) (c : List ℤ) :
    let A := P.toMatrix.map (Int.cast : ℤ → ℚ)
    let b : Fin P.numRows → ℚ := fun i ↦ (P.toRhs i : ℚ)
    let cv : Fin P.numCols → ℚ := fun j ↦ (c.getD j.val 0 : ℚ)
    (∀ x, lpOptimize P c = some x →
      x.length = P.numCols ∧
      A *ᵥ (fun j : Fin P.numCols ↦ x.getD j.val 0) ≤ b ∧
      ∀ x' : Fin P.numCols → ℚ, A *ᵥ x' ≤ b →
        cv ⬝ᵥ x' ≤ cv ⬝ᵥ (fun j : Fin P.numCols ↦ x.getD j.val 0)) ∧
    (lpOptimize P c = none ↔
      ¬ ((∃ x : Fin P.numCols → ℚ, A *ᵥ x ≤ b) ∧
         BddAbove ((cv ⬝ᵥ ·) '' {x : Fin P.numCols → ℚ | A *ᵥ x ≤ b}))) := by
  intro A b cv
  have hfind := lpFindSolution_spec (primalDualLP P c)
  constructor
  · intro x hx
    unfold lpOptimize at hx
    rcases Option.map_eq_some_iff.mp hx with ⟨xy, hxy, rfl⟩
    obtain ⟨hxylen, hxyfeas⟩ := hfind.1 xy hxy
    have hpd := (primalDualLP_feasible_iff P c
      (fun k : Fin (P.numCols + P.numRows) ↦ xy.getD k.val 0)).mp hxyfeas
    rcases hpd with ⟨hAx, hy, hyA, hgap⟩
    have hxlen : (xy.take P.numCols).length = P.numCols := by
      rw [List.length_take]
      have : xy.length = P.numCols + P.numRows := hxylen
      omega
    have hxget : (fun j : Fin P.numCols ↦ (xy.take P.numCols).getD j.val 0) =
        fun j : Fin P.numCols ↦ xy.getD j.val 0 := by
      funext j
      exact getD_take_of_lt xy P.numCols j.val 0 j.isLt
    refine ⟨hxlen, hxget ▸ hAx, fun x' hx' ↦ ?_⟩
    rw [hxget]
    exact le_trans (Matrix.dotProduct_le_dotProduct_of_mulVec_le hx' hy hyA) hgap
  · constructor
    · intro hnone ⟨hP, hbdd⟩
      obtain ⟨x, y, hx, hy, hyA, hxy⟩ := Matrix.exists_dual_eq_of_bddAbove A b cv hP hbdd
      let z : Fin (P.numCols + P.numRows) → ℚ := fun k ↦
        if hk : k.val < P.numCols then x ⟨k.val, hk⟩ else y ⟨k.val - P.numCols, by omega⟩
      have hz_x : (fun j : Fin P.numCols ↦ z ⟨j.val, by omega⟩) = x := by
        funext j; simp [z, j.isLt]
      have hz_y : (fun i : Fin P.numRows ↦ z ⟨P.numCols + i.val, by omega⟩) = y := by
        funext i
        have hnot : ¬ (P.numCols + i.val < P.numCols) := by omega
        simp [z, hnot]
      have hz_feas : (primalDualLP P c).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z ≤
          (fun i ↦ ((primalDualLP P c).toRhs i : ℚ)) :=
        (primalDualLP_feasible_iff P c z).mpr ⟨hz_x.symm ▸ hx, hz_y.symm ▸ hy,
          hz_y.symm ▸ hyA, by rw [hz_x, hz_y, hxy]⟩
      have hfind_none : lpFindSolution (primalDualLP P c) = none := by
        unfold lpOptimize at hnone
        exact Option.map_eq_none_iff.mp hnone
      exact (hfind.2.mp hfind_none) ⟨z, hz_feas⟩
    · intro hnot
      by_contra hne
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      unfold lpOptimize at hx
      rcases Option.map_eq_some_iff.mp hx with ⟨xy, hxy, rfl⟩
      obtain ⟨_, hxyfeas⟩ := hfind.1 xy hxy
      obtain ⟨hAx, hy, hyA, hgap⟩ := (primalDualLP_feasible_iff P c
        (fun k : Fin (P.numCols + P.numRows) ↦ xy.getD k.val 0)).mp hxyfeas
      apply hnot
      refine ⟨⟨_, hAx⟩, ⟨cv ⬝ᵥ (fun j : Fin P.numCols ↦ xy.getD j.val 0), ?_⟩⟩
      rintro _ ⟨x', hx', rfl⟩
      exact le_trans (Matrix.dotProduct_le_dotProduct_of_mulVec_le hx' hy hyA) hgap

end LPOptimize

section RationalLPWrappers

/-- Exact feasibility test for rational linear inequality systems `A *ᵥ x ≤ b`. -/
@[expose] def ratLpFeasible (P : RatLPIneq) : Bool :=
  lpFeasible (clearRatLP P)

/-- Exact feasible-point finder for rational linear inequality systems `A *ᵥ x ≤ b`. -/
@[expose] def ratLpFindSolution (P : RatLPIneq) : Option (List ℚ) :=
  lpFindSolution (clearRatLP P)

/-- Exact optimizer for `max { c ⬝ᵥ x : A *ᵥ x ≤ b }` with rational `A, b, c`. -/
@[expose] def ratLpOptimize (P : RatLPIneq) (c : List ℚ) : Option (List ℚ) :=
  lpOptimize (clearRatLP P)
    (Cslib.LinearAlgebra.clearRow ((List.range P.numCols).map fun j ↦ c.getD j 0))

theorem ratLpFeasible_iff (P : RatLPIneq) :
    ratLpFeasible P = true ↔ ∃ x : Fin P.numCols → ℚ, P.toMatrix *ᵥ x ≤ P.toRhs := by
  rw [ratLpFeasible, lpFeasible_iff]
  exact exists_congr fun x ↦ clearRatLP_feasible_iff P x

theorem ratLpFindSolution_spec (P : RatLPIneq) :
    (∀ x, ratLpFindSolution P = some x →
      x.length = P.numCols ∧
      P.toMatrix *ᵥ (fun j : Fin P.numCols ↦ x.getD j.val 0) ≤ P.toRhs) ∧
    (ratLpFindSolution P = none ↔ ¬ ∃ x : Fin P.numCols → ℚ, P.toMatrix *ᵥ x ≤ P.toRhs) := by
  have h := lpFindSolution_spec (clearRatLP P)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hlen, hfeas⟩ := h.1 x hx
    exact ⟨hlen, (clearRatLP_feasible_iff P _).mp hfeas⟩
  · rw [ratLpFindSolution, h.2]
    exact not_congr (exists_congr fun x ↦ clearRatLP_feasible_iff P x)

theorem ratLpOptimize_spec (P : RatLPIneq) (c : List ℚ) :
    let cv : Fin P.numCols → ℚ := fun j ↦ c.getD j.val 0
    (∀ x, ratLpOptimize P c = some x →
      x.length = P.numCols ∧
      P.toMatrix *ᵥ (fun j : Fin P.numCols ↦ x.getD j.val 0) ≤ P.toRhs ∧
      ∀ x' : Fin P.numCols → ℚ, P.toMatrix *ᵥ x' ≤ P.toRhs →
        cv ⬝ᵥ x' ≤ cv ⬝ᵥ (fun j : Fin P.numCols ↦ x.getD j.val 0)) ∧
    (ratLpOptimize P c = none ↔
      ¬ ((∃ x : Fin P.numCols → ℚ, P.toMatrix *ᵥ x ≤ P.toRhs) ∧
         BddAbove ((cv ⬝ᵥ ·) '' {x : Fin P.numCols → ℚ | P.toMatrix *ᵥ x ≤ P.toRhs}))) := by
  intro cv
  set cNorm : List ℚ := (List.range P.numCols).map fun j ↦ c.getD j 0
  set d : ℕ := Cslib.LinearAlgebra.rowDenomProd cNorm
  have hd_pos : (0 : ℚ) < (d : ℚ) := by
    exact_mod_cast Cslib.LinearAlgebra.rowDenomProd_pos cNorm
  have hc_scale : ∀ j : Fin P.numCols,
      ((Cslib.LinearAlgebra.clearRow cNorm).getD j.val 0 : ℚ) = (d : ℚ) * cv j := by
    intro j
    have hj_len : j.val < cNorm.length := by simp [cNorm, j.isLt]
    unfold Cslib.LinearAlgebra.clearRow
    rw [getD_map_eq _ cNorm 0 0 j.val hj_len]
    have hget : cNorm.getD j.val 0 = cv j := by
      simp only [cNorm, cv]
      exact getD_map_range _ _ _ 0 j.isLt
    rw [hget]
    exact Cslib.LinearAlgebra.cast_clearRow_mem
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
  have hdot_scale : ∀ x : Fin P.numCols → ℚ,
      (fun j : Fin P.numCols ↦ ((Cslib.LinearAlgebra.clearRow cNorm).getD j.val 0 : ℚ)) ⬝ᵥ x =
        (d : ℚ) * (cv ⬝ᵥ x) := by
    intro x
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc_scale j, mul_assoc]
  have hopt := lpOptimize_spec (clearRatLP P) (Cslib.LinearAlgebra.clearRow cNorm)
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hlen, hfeas, hmax⟩ := hopt.1 x hx
    refine ⟨hlen, (clearRatLP_feasible_iff P _).mp hfeas, fun x' hx' ↦ ?_⟩
    have hle : (fun j : Fin P.numCols ↦ ((Cslib.LinearAlgebra.clearRow cNorm).getD j.val 0 : ℚ))
        ⬝ᵥ x' ≤ (fun j : Fin P.numCols ↦ ((Cslib.LinearAlgebra.clearRow cNorm).getD j.val 0 : ℚ))
          ⬝ᵥ (fun j : Fin P.numCols ↦ x.getD j.val 0) :=
      hmax x' ((clearRatLP_feasible_iff P x').mpr hx')
    rw [hdot_scale, hdot_scale] at hle
    exact le_of_mul_le_mul_left hle hd_pos
  · rw [ratLpOptimize, hopt.2]
    refine not_congr (and_congr (exists_congr fun x ↦ clearRatLP_feasible_iff P x) ?_)
    constructor
    · rintro ⟨U, hU⟩
      refine ⟨U / (d : ℚ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hle : (d : ℚ) * (cv ⬝ᵥ x) ≤ U := by
        rw [← hdot_scale]
        exact hU ⟨x, (clearRatLP_feasible_iff P x).mpr hx, rfl⟩
      exact (le_div_iff₀ hd_pos).mpr (by linarith)
    · rintro ⟨U, hU⟩
      refine ⟨(d : ℚ) * U, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (hdot_scale x).trans_le
        (mul_le_mul_of_nonneg_left (hU ⟨x, (clearRatLP_feasible_iff P x).mp hx, rfl⟩) hd_pos.le)

end RationalLPWrappers

end Papers.arxiv_2409_03681
