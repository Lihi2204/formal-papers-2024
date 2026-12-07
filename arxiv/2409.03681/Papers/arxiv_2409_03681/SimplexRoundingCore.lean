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

public import Papers.arxiv_2409_03681.AffineHull
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lenstra Simplex Rounding Core Definitions and Initial Simplex

Implements Lenstra's (1983) polynomial-time simplex rounding algorithm for a bounded
full-dimensional integer polytope `P = { x ∈ ℝ^d : A x ≤ b }` (`d ≥ 1`):

1. `cleanOptVertex` re-solves the active face of an LP-optimal rational point via
   `lpFindSolution (tightenedLP P active)` so every candidate vertex unconditionally satisfies a
   uniform `P`-only entry bound `vertexEntryBound P`
   (via `Cslib.LinearAlgebra.ratSolve_entry_bounds`).
2. `initSimplex` iteratively builds `d + 1` affinely independent vertices of `P` using
   `Cslib.LinearAlgebra.ratKernelBasis` and `lpOptimize`.
3. `simplexSwapLoop` performs Lenstra's `> 3/2` barycentric volume-boosting swaps for at most
   `maxSwaps P` iterations (polynomial in `d` and the bit-length of `P`), reaching a simplex
   whose barycentric coordinates satisfy `|α_i(x)| ≤ 3/2` for all `x ∈ P` and all `i`.
4. `simplexRound` outputs the rational affine map `T(x) = (d * (d + 1)) • M⁻¹ (x - c)` together
   with `T⁻¹` and the barycenter `c`, proved in `simplexRound_spec` to satisfy
   `B₂(0, 1) ⊆ T(P) ⊆ B₂(0, 4 d^{5/2})`.

Polynomial-time multi-tape TM certification lives in `SimplexRoundingPoly.lean`.

## Main definitions

* `Papers.arxiv_2409_03681.intLPMaxBits`, `Papers.arxiv_2409_03681.vertexEntryBound`
* `Papers.arxiv_2409_03681.cleanOptVertex`, `Papers.arxiv_2409_03681.optClean`
* `Papers.arxiv_2409_03681.initSimplex`, `Papers.arxiv_2409_03681.invertRatMat`
* `Papers.arxiv_2409_03681.swapStep`, `Papers.arxiv_2409_03681.maxSwaps`
* `Papers.arxiv_2409_03681.SimplexRoundResult`, `Papers.arxiv_2409_03681.simplexRound`

## Main results

* `Papers.arxiv_2409_03681.cleanOptVertex_uncond_bounds`
* `Papers.arxiv_2409_03681.optClean_uncond_bounds`
* `Papers.arxiv_2409_03681.optClean_spec_real`, `Papers.arxiv_2409_03681.initSimplex_spec`
* `Papers.arxiv_2409_03681.getD_map_range_sr`: range-map indexing helper shared across rounding
  and Lenstra–Kannan modules.
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Turing.MultiTapeTM Cslib.LinearAlgebra
open scoped BigOperators

/-- Indexing into `(List.range n).map f` below `n`. -/
theorem getD_map_range_sr {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Sum of `(List.range n).map g` over `ℚ` equals `Fin n` sum. -/
theorem sum_map_range_rat_sr (n : ℕ) (g : ℕ → ℚ) :
    ((List.range n).map g).sum = ∑ t : Fin n, g t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Convert a row-major `List (List ℚ)` to a `d × d` rational matrix, padding with `0`. -/
@[expose] def listToRatMat (m n : ℕ) (M : List (List ℚ)) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j ↦ (M.getD i.val []).getD j.val 0

/-- Entrywise evaluation of `listToRatMat m n M`. -/
theorem listToRatMat_apply (m n : ℕ) (M : List (List ℚ)) (i : Fin m) (j : Fin n) :
    listToRatMat m n M i j = (M.getD i.val []).getD j.val 0 := rfl

/-- Convert a `List ℚ` to a `Fin d → ℚ` vector, padding with `0`. -/
@[expose] def listToRatVec (d : ℕ) (v : List ℚ) : Fin d → ℚ :=
  fun i ↦ v.getD i.val 0

/-- Entrywise evaluation of `listToRatVec d v`. -/
theorem listToRatVec_apply (d : ℕ) (v : List ℚ) (i : Fin d) :
    listToRatVec d v i = v.getD i.val 0 := rfl

/-! ### Uniform entry bounds and `cleanOptVertex` -/

section CleanOptVertex

/-- Maximum binary bit-length (at least `1`) among all entries of `P.rows` and `P.rhs`. -/
@[expose] def intLPMaxBits (P : IntLPIneq) : ℕ :=
  ((P.rows.flatten ++ P.rhs).map fun z : ℤ ↦ z.natAbs.size).foldl max 1

/-- Upper bound for `intLPMaxBits P` from a uniform entry bit-size bound `B ≥ 1`. -/
theorem intLPMaxBits_le_of_forall (P : IntLPIneq) {B : ℕ} (hB : 1 ≤ B)
    (hrows : ∀ row ∈ P.rows, ∀ z ∈ row, z.natAbs.size ≤ B)
    (hrhs : ∀ z ∈ P.rhs, z.natAbs.size ≤ B) :
    intLPMaxBits P ≤ B := by
  unfold intLPMaxBits
  suffices ∀ (l : List ℕ) (init : ℕ), init ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max init ≤ B from
    this _ 1 hB fun s hs ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp hz with hflat | hr
      · obtain ⟨row, hrow, hzrow⟩ := List.mem_flatten.mp hflat
        exact hrows row hrow z hzrow
      · exact hrhs z hr
  intro l
  induction l with
  | nil => exact fun _ hi _ ↦ hi
  | cons hd tl ih =>
    intro init hi hall
    exact ih (max init hd) (max_le hi (hall hd List.mem_cons_self))
      fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)

/-- Uniform numerator/denominator magnitude bound for vertices produced by `cleanOptVertex P`. -/
@[expose] def vertexEntryBound (P : IntLPIneq) : ℕ :=
  stageEntryBound (P.numCols + 1) (P.numCols + 1) (2 ^ ((P.numCols + 2) * intLPMaxBits P))

/-- Formula for `vertexEntryBound P` in terms of `stageEntryBound` and `intLPMaxBits P`. -/
theorem vertexEntryBound_eq (P : IntLPIneq) :
    vertexEntryBound P =
      stageEntryBound (P.numCols + 1) (P.numCols + 1) (2 ^ ((P.numCols + 2) * intLPMaxBits P)) :=
  rfl

/-- Indices of inequalities of `P` satisfied with equality by rational point `v`. -/
@[expose] def activeRows (P : IntLPIneq) (v : List ℚ) : List ℕ :=
  (List.range P.numRows).filter fun i ↦
    decide (ratListSum ((List.range P.numCols).map fun j ↦
      ((P.rows.getD i []).getD j 0 : ℚ) * v.getD j 0) = (P.rhs.getD i 0 : ℚ))

/-- Re-solve the minimal face of `P` containing `v` via `lpFindSolution (tightenedLP P active)`,
falling back to the zero vector of length `P.numCols` so the output unconditionally has length
`P.numCols` and entries bounded by `vertexEntryBound P`. -/
@[expose] def cleanOptVertex (P : IntLPIneq) (v : List ℚ) : List ℚ :=
  (lpFindSolution (tightenedLP P (activeRows P v))).getD (List.replicate P.numCols 0)

/-- Characterization of `cleanOptVertex` via `Option.getD` on `lpFindSolution`. -/
theorem cleanOptVertex_eq_getD (P : IntLPIneq) (v : List ℚ) :
    cleanOptVertex P v =
      (lpFindSolution (tightenedLP P (activeRows P v))).getD (List.replicate P.numCols 0) := rfl

/-- Maximize integer linear objective `c` over `P` and clean the optimal point onto its active
face with uniform `P`-only entry bounds. -/
@[expose] def optClean (P : IntLPIneq) (c : List ℤ) : List ℚ :=
  Option.elim (lpOptimize P c) (List.replicate P.numCols 0) (cleanOptVertex P)

private lemma foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih => exact (le_max_left init hd).trans (ih (max init hd))

private lemma mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (init : ℕ) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (le_max_right init x).trans (foldl_max_ge_init tl (max init x))
    · exact ih htl _

/-- `intLPMaxBits P` is at least `1` and bounds the bit-size of every entry of `P`. -/
theorem intLPMaxBits_spec (P : IntLPIneq) :
    1 ≤ intLPMaxBits P ∧
    (∀ (i : Fin P.numRows) (j : Fin P.numCols), (P.toMatrix i j).natAbs ≤ 2 ^ intLPMaxBits P) ∧
    (∀ i : Fin P.numRows, (P.toRhs i).natAbs ≤ 2 ^ intLPMaxBits P) := by
  have h1 : 1 ≤ intLPMaxBits P := foldl_max_ge_init _ 1
  refine ⟨h1, fun i j ↦ ?_, fun i ↦ ?_⟩
  · change ((P.rows.getD i.val []).getD j.val 0).natAbs ≤ 2 ^ intLPMaxBits P
    by_cases hi : i.val < P.rows.length
    · rw [List.getD_eq_getElem _ _ hi]
      by_cases hj : j.val < P.rows[i.val].length
      · rw [List.getD_eq_getElem _ _ hj]
        have hmem : P.rows[i.val][j.val] ∈ P.rows.flatten ++ P.rhs :=
          List.mem_append_left _ (List.mem_flatten.mpr ⟨P.rows[i.val], List.getElem_mem hi,
            List.getElem_mem hj⟩)
        have hs : P.rows[i.val][j.val].natAbs.size ≤ intLPMaxBits P :=
          mem_le_foldl_max
            ((List.mem_map (f := fun z : ℤ ↦ z.natAbs.size)).mpr ⟨_, hmem, rfl⟩) 1
        exact (Nat.size_le.mp hs).le
      · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp
  · change (P.rhs.getD i.val 0).natAbs ≤ 2 ^ intLPMaxBits P
    by_cases hi : i.val < P.rhs.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hmem : P.rhs[i.val] ∈ P.rows.flatten ++ P.rhs :=
        List.mem_append_right _ (List.getElem_mem hi)
      have hs : P.rhs[i.val].natAbs.size ≤ intLPMaxBits P :=
        mem_le_foldl_max
          ((List.mem_map (f := fun z : ℤ ↦ z.natAbs.size)).mpr ⟨_, hmem, rfl⟩) 1
      exact (Nat.size_le.mp hs).le
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp

private lemma stageEntryBound_mono_m (m n B : ℕ) :
    stageEntryBound m n B ≤ stageEntryBound n n B := by
  unfold stageEntryBound
  have hmin : min m n + 1 ≤ min n n + 1 := by omega
  exact Nat.mul_le_mul (Nat.factorial_le hmin) (Nat.pow_le_pow_right B.succ_pos hmin)

private lemma lpFindSolution_entry_bounds (Q : IntLPIneq) {b : ℕ}
    (hA : ∀ (i : Fin Q.numRows) (j : Fin Q.numCols), (Q.toMatrix i j).natAbs ≤ 2 ^ b)
    (hb : ∀ i : Fin Q.numRows, (Q.toRhs i).natAbs ≤ 2 ^ b)
    {x : List ℚ} (hx : lpFindSolution Q = some x) :
    let B := stageEntryBound (Q.numCols + 1) (Q.numCols + 1) (2 ^ ((Q.numCols + 2) * b))
    x.length = Q.numCols ∧ ∀ q ∈ x, q.num.natAbs ≤ B ∧ q.den ≤ B := by
  intro B
  have hlen : x.length = Q.numCols := ((lpFindSolution_spec Q).1 x hx).1
  refine ⟨hlen, ?_⟩
  have hrat : (Cslib.LinearAlgebra.ratSolve (tightEqSystem Q (findTightRows Q))).solution =
    some x :=
    lpFindSolution_eq_some_iff_ratSolve Q x hx
  set tight := findTightRows Q
  have htight_lt : ∀ k ∈ tight, k < Q.numRows := findTightRows_mem_lt Q
  set sys := tightEqSystem Q tight
  have hbA : ∀ (i : Fin sys.matrix.numRows) (j : Fin sys.matrix.numCols),
      (sys.matrix.toMatrix i j).num.natAbs ≤ 2 ^ b ∧ (sys.matrix.toMatrix i j).den ≤ 2 ^ b := by
    intro i j
    have hi_lt : i.val < tight.length := i.isLt
    have hk_lt : tight[i.val] < Q.numRows := htight_lt _ (List.getElem_mem hi_lt)
    have hentry : sys.matrix.toMatrix i j = (Q.toMatrix ⟨tight[i.val], hk_lt⟩ j : ℚ) := by
      change ((tight.map fun k ↦ (intLPNormRow Q k).map (Int.cast : ℤ → ℚ)).getD i.val []).getD
        j.val 0 = _
      have hrow : (tight.map fun k ↦ (intLPNormRow Q k).map (Int.cast : ℤ → ℚ)).getD i.val [] =
          (intLPNormRow Q tight[i.val]).map (Int.cast : ℤ → ℚ) := by
        rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map]
      rw [hrow]
      have hlenr : (intLPNormRow Q tight[i.val]).length = Q.numCols :=
        intLPNormRow_length Q tight[i.val]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlenr]; exact j.isLt),
        List.getElem_map, intLPNormRow_getElem]; rfl
    rw [hentry, Rat.num_intCast, Rat.den_intCast]
    exact ⟨hA ⟨tight[i.val], hk_lt⟩ j, Nat.one_le_two_pow⟩
  have hbrhs : ∀ i : Fin sys.matrix.numRows,
      (sys.rhs.getD i.val 0).num.natAbs ≤ 2 ^ b ∧ (sys.rhs.getD i.val 0).den ≤ 2 ^ b := by
    intro i
    have hi_lt : i.val < tight.length := i.isLt
    have hk_lt : tight[i.val] < Q.numRows := htight_lt _ (List.getElem_mem hi_lt)
    have hget : sys.rhs.getD i.val 0 = (Q.toRhs ⟨tight[i.val], hk_lt⟩ : ℚ) := by
      change (tight.map fun k ↦ (Q.rhs.getD k 0 : ℚ)).getD i.val 0 = _
      rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map]; rfl
    rw [hget, Rat.num_intCast, Rat.den_intCast]
    exact ⟨hb ⟨tight[i.val], hk_lt⟩, Nat.one_le_two_pow⟩
  have hbd := ratSolve_entry_bounds sys hbA hbrhs x hrat
  intro q hq
  obtain ⟨h1, h2⟩ := hbd q hq
  have hmono : stageEntryBound sys.matrix.numRows (Q.numCols + 1) (2 ^ ((Q.numCols + 2) * b)) ≤
      B := stageEntryBound_mono_m _ _ _
  exact ⟨h1.trans hmono, h2.trans hmono⟩

private lemma tightenedLP_entry_bounds (P : IntLPIneq) (tight : List ℕ)
    (ht : ∀ k ∈ tight, k < P.numRows) :
    (∀ (i : Fin (tightenedLP P tight).numRows) (j : Fin (tightenedLP P tight).numCols),
      ((tightenedLP P tight).toMatrix i j).natAbs ≤ 2 ^ intLPMaxBits P) ∧
    (∀ i : Fin (tightenedLP P tight).numRows,
      ((tightenedLP P tight).toRhs i).natAbs ≤ 2 ^ intLPMaxBits P) := by
  obtain ⟨_, hA, hb⟩ := intLPMaxBits_spec P
  constructor
  · intro i j
    change ((((List.range P.numRows).map (intLPNormRow P) ++
      tight.map fun k ↦ (intLPNormRow P k).map (-·)).getD i.val []).getD j.val 0).natAbs ≤ _
    have hlen1 : ((List.range P.numRows).map (intLPNormRow P)).length = P.numRows := by simp
    by_cases hi : i.val < P.numRows
    · rw [List.getD_append _ _ _ _ (by omega), getD_map_range_sr _ _ _ [] hi,
        intLPNormRow_getD P i.val j.val j.isLt]
      exact hA ⟨i.val, hi⟩ j
    · have ht_lt : i.val - P.numRows < tight.length := by
        have hlt := i.isLt; change i.val < P.numRows + tight.length at hlt; omega
      have hrow : (tight.map fun k ↦ (intLPNormRow P k).map (-·)).getD (i.val - P.numRows) [] =
          (intLPNormRow P tight[i.val - P.numRows]).map (-·) := by
        rw [List.getD_eq_getElem _ _ (by simp [ht_lt]), List.getElem_map]
      rw [List.getD_append_right _ _ _ _ (by omega), hlen1, hrow]
      have hlen2 : (intLPNormRow P tight[i.val - P.numRows]).length = P.numCols :=
        intLPNormRow_length P _
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen2]; exact j.isLt),
        List.getElem_map, intLPNormRow_getElem, Int.natAbs_neg]
      exact hA ⟨tight[i.val - P.numRows], ht _ (List.getElem_mem ht_lt)⟩ j
  · intro i
    change (((List.range P.numRows).map (fun r ↦ P.rhs.getD r 0) ++
      tight.map fun k ↦ -(P.rhs.getD k 0)).getD i.val 0).natAbs ≤ _
    have hlen1 : ((List.range P.numRows).map (fun r ↦ P.rhs.getD r 0)).length = P.numRows := by simp
    by_cases hi : i.val < P.numRows
    · rw [List.getD_append _ _ _ _ (by omega), getD_map_range_sr _ _ _ 0 hi]
      exact hb ⟨i.val, hi⟩
    · have ht_lt : i.val - P.numRows < tight.length := by
        have hlt := i.isLt; change i.val < P.numRows + tight.length at hlt; omega
      rw [List.getD_append_right _ _ _ _ (by omega), hlen1,
        List.getD_eq_getElem _ _ (by simp [ht_lt]), List.getElem_map, Int.natAbs_neg]
      exact hb ⟨tight[i.val - P.numRows], ht _ (List.getElem_mem ht_lt)⟩

/-- Unconditionally (for arbitrary `P` and `v`), `cleanOptVertex P v` has length `P.numCols` and
every entry has numerator and denominator bounded by `vertexEntryBound P`. -/
theorem cleanOptVertex_uncond_bounds (P : IntLPIneq) (v : List ℚ) :
    (cleanOptVertex P v).length = P.numCols ∧
    ∀ q ∈ cleanOptVertex P v,
      q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P := by
  have hact_lt : ∀ k ∈ activeRows P v, k < P.numRows := fun k hk ↦ by
    simp only [activeRows, List.mem_filter, List.mem_range] at hk; exact hk.1
  obtain ⟨hA, hb⟩ := tightenedLP_entry_bounds P (activeRows P v) hact_lt
  unfold cleanOptVertex
  rcases h : lpFindSolution (tightenedLP P (activeRows P v)) with _ | x
  · refine ⟨by simp, fun q hq ↦ ?_⟩
    simp only [Option.getD_none, List.mem_replicate] at hq
    rcases hq with ⟨_, rfl⟩
    have h1 : 1 ≤ vertexEntryBound P := one_le_stageEntryBound _ _ _
    simp [h1]
  · simp only [Option.getD_some]
    exact lpFindSolution_entry_bounds (tightenedLP P (activeRows P v)) hA hb h

/-- Unconditionally (for arbitrary `P` and `c`), `optClean P c` has length `P.numCols` and
every entry has numerator and denominator bounded by `vertexEntryBound P`. -/
theorem optClean_uncond_bounds (P : IntLPIneq) (c : List ℤ) :
    (optClean P c).length = P.numCols ∧
    ∀ q ∈ optClean P c,
      q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P := by
  unfold optClean
  rcases lpOptimize P c with _ | v
  · refine ⟨by simp, fun q hq ↦ ?_⟩
    simp only [Option.elim_none, List.mem_replicate] at hq
    rcases hq with ⟨_, rfl⟩
    have h1 : 1 ≤ vertexEntryBound P := one_le_stageEntryBound _ _ _
    simp [h1]
  · exact cleanOptVertex_uncond_bounds P v

private lemma activeRows_mem_iff (P : IntLPIneq) (v : List ℚ) (i : Fin P.numRows) :
    i.val ∈ activeRows P v ↔
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec P.numCols v) i = (P.toRhs i : ℚ) := by
  simp only [activeRows, List.mem_filter, List.mem_range, i.isLt, true_and, decide_eq_true_eq]
  rw [ratListSum_eq_sum, sum_map_range_rat_sr]
  rfl

/-- If `v` maximizes `c ⬝ᵥ x` over `P` (over `ℚ`), then `cleanOptVertex P v` is feasible in `P`
and achieves the exact same optimal objective value. -/
private lemma cleanOptVertex_opt_spec (P : IntLPIneq) (c : List ℤ) (v : List ℚ)
    (hv_feas : P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec P.numCols v ≤
      fun i ↦ (P.toRhs i : ℚ))
    (hv_opt : ∀ x : Fin P.numCols → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) →
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℚ)) ⬝ᵥ x ≤
        (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℚ)) ⬝ᵥ listToRatVec P.numCols v) :
    P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec P.numCols (cleanOptVertex P v) ≤
      (fun i ↦ (P.toRhs i : ℚ)) ∧
    (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℚ)) ⬝ᵥ
        listToRatVec P.numCols (cleanOptVertex P v) =
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℚ)) ⬝ᵥ listToRatVec P.numCols v := by
  set AQ := P.toMatrix.map (Int.cast : ℤ → ℚ)
  set bQ : Fin P.numRows → ℚ := fun i ↦ (P.toRhs i : ℚ)
  set cQ : Fin P.numCols → ℚ := fun j ↦ (c.getD j.val 0 : ℚ)
  set act := activeRows P v
  have hact_lt : ∀ k ∈ act, k < P.numRows := fun k hk ↦ by
    simp only [act, activeRows, List.mem_filter, List.mem_range] at hk; exact hk.1
  have htight_feas : ∃ x : Fin P.numCols → ℚ,
      (tightenedLP P act).toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i ↦ ((tightenedLP P act).toRhs i : ℚ) := by
    refine ⟨listToRatVec P.numCols v, (tightenedLP_feasible_iff P act hact_lt _).mpr ⟨hv_feas, ?_⟩⟩
    intro k hk
    exact (activeRows_mem_iff P v ⟨k, hact_lt k hk⟩).mp hk
  have hfind := lpFindSolution_spec (tightenedLP P act)
  rcases hsol : lpFindSolution (tightenedLP P act) with _ | v'
  · exact absurd htight_feas (hfind.2.mp hsol)
  · have hclean_eq : cleanOptVertex P v = v' := by simp [cleanOptVertex, act, hsol]
    rw [hclean_eq]
    obtain ⟨_, hv'tight⟩ := hfind.1 v' hsol
    obtain ⟨hv'feas, hv'act⟩ := (tightenedLP_feasible_iff P act hact_lt _).mp hv'tight
    refine ⟨hv'feas, le_antisymm (hv_opt _ hv'feas) ?_⟩
    -- Pure `ℚ` reverse-ray perturbation: `z = v - ε • (v' - v) ∈ P` for small `ε > 0`.
    set vQ := listToRatVec P.numCols v
    set v'Q := listToRatVec P.numCols v'
    set strictSet : Finset (Fin P.numRows) := Finset.univ.filter fun i ↦ (AQ *ᵥ vQ) i < bQ i
    have hδ_ex : ∃ δ : ℚ, 0 < δ ∧ ∀ i ∈ strictSet, δ ≤ bQ i - (AQ *ᵥ vQ) i := by
      by_cases hne : strictSet.Nonempty
      · refine ⟨strictSet.inf' hne fun i ↦ bQ i - (AQ *ᵥ vQ) i, ?_, fun i hi ↦
          Finset.inf'_le (fun i ↦ bQ i - (AQ *ᵥ vQ) i) hi⟩
        rw [Finset.lt_inf'_iff]
        intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        linarith
      · exact ⟨1, one_pos, fun i hi ↦ absurd ⟨i, hi⟩ hne⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
    set M : ℚ := 1 + ∑ i : Fin P.numRows, |(AQ *ᵥ (v'Q - vQ)) i|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin P.numRows, |(AQ *ᵥ (v'Q - vQ)) i| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    have hM_ge : ∀ i : Fin P.numRows, |(AQ *ᵥ (v'Q - vQ)) i| ≤ M := fun i ↦ by
      have h1 : |(AQ *ᵥ (v'Q - vQ)) i| ≤ ∑ r : Fin P.numRows, |(AQ *ᵥ (v'Q - vQ)) r| :=
        Finset.single_le_sum (f := fun r ↦ |(AQ *ᵥ (v'Q - vQ)) r|) (fun r _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      linarith
    set ε : ℚ := δ / M
    have hε_pos : 0 < ε := div_pos hδ_pos hM_pos
    set z : Fin P.numCols → ℚ := vQ - ε • (v'Q - vQ)
    have hz_feas : AQ *ᵥ z ≤ bQ := by
      intro i
      have hmul : (AQ *ᵥ z) i = (AQ *ᵥ vQ) i - ε * (AQ *ᵥ (v'Q - vQ)) i := by
        simp [z, mulVec_sub, mulVec_smul]
      rw [hmul]
      by_cases heq : (AQ *ᵥ vQ) i = bQ i
      · have hi_act : i.val ∈ act := (activeRows_mem_iff P v i).mpr heq
        have hv'i : (AQ *ᵥ v'Q) i = bQ i := hv'act i.val hi_act
        have hdiff : (AQ *ᵥ (v'Q - vQ)) i = 0 := by
          rw [mulVec_sub, Pi.sub_apply, hv'i, heq, sub_self]
        rw [hdiff, mul_zero, sub_zero, heq]
      · have hlt : (AQ *ᵥ vQ) i < bQ i := lt_of_le_of_ne (hv_feas i) heq
        have hi_st : i ∈ strictSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have h1 : -(ε * (AQ *ᵥ (v'Q - vQ)) i) ≤ ε * |(AQ *ᵥ (v'Q - vQ)) i| := by
          have := neg_le_abs ((AQ *ᵥ (v'Q - vQ)) i)
          nlinarith
        have h2 : ε * |(AQ *ᵥ (v'Q - vQ)) i| ≤ ε * M :=
          mul_le_mul_of_nonneg_left (hM_ge i) hε_pos.le
        have h3 : ε * M = δ := div_mul_cancel₀ δ hM_pos.ne'
        have h4 : δ ≤ bQ i - (AQ *ᵥ vQ) i := hδ_le i hi_st
        linarith
    have hopt_z := hv_opt z hz_feas
    have hdot_z : cQ ⬝ᵥ z = cQ ⬝ᵥ vQ - ε * (cQ ⬝ᵥ v'Q - cQ ⬝ᵥ vQ) := by
      simp [z, dotProduct_sub, dotProduct_smul]
    rw [hdot_z] at hopt_z
    nlinarith

/-- If `P` is feasible and bounded over `ℝ`, then `optClean P c` is a feasible rational point of
`P` that maximizes `c ⬝ᵥ x` over all real feasible points `x ∈ P_ℝ`. -/
theorem optClean_spec_real (P : IntLPIneq) (c : List ℤ)
    (hfeas : ∃ x : Fin P.numCols → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (P.toRhs i : ℚ))
    (hbdd : ∃ M : ℝ, ∀ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      ∀ j : Fin P.numCols, |x j| ≤ M) :
    let v := optClean P c
    v.length = P.numCols ∧
    P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec P.numCols v ≤ (fun i ↦ (P.toRhs i : ℚ)) ∧
    ∀ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ x ≤
        (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ
          (fun j : Fin P.numCols ↦ (v.getD j.val 0 : ℝ)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_c : ∃ B : ℝ, ∀ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ x ≤ B := by
    refine ⟨∑ j : Fin P.numCols, |(c.getD j.val 0 : ℝ)| * max M 0, fun x hx ↦ ?_⟩
    simp only [dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : (c.getD j.val 0 : ℝ) * x j ≤ |(c.getD j.val 0 : ℝ) * x j| := le_abs_self _
    rw [abs_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((hM x hx j).trans (le_max_left M 0)) (abs_nonneg _))
  have hne := lpOptimize_ne_none_of_bddAbove_real P c hfeas hbdd_c
  obtain ⟨v0, hv0⟩ := Option.ne_none_iff_exists'.mp hne
  have hopt_eq : optClean P c = cleanOptVertex P v0 := by simp [optClean, hv0]
  obtain ⟨_, hv0_feasQ, hv0_optQ⟩ := (lpOptimize_spec P c).1 v0 hv0
  obtain ⟨_, _, hv0_optR⟩ := lpOptimize_spec_real P c hv0
  obtain ⟨hclean_feas, hclean_dotQ⟩ := cleanOptVertex_opt_spec P c v0 hv0_feasQ hv0_optQ
  refine ⟨by rw [hopt_eq]; exact (cleanOptVertex_uncond_bounds P v0).1,
    by rw [hopt_eq]; exact hclean_feas, fun x hx ↦ ?_⟩
  rw [hopt_eq]
  have hdotR : (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ
        (fun j : Fin P.numCols ↦ ((cleanOptVertex P v0).getD j.val 0 : ℝ)) =
      (fun j : Fin P.numCols ↦ (c.getD j.val 0 : ℝ)) ⬝ᵥ
        (fun j : Fin P.numCols ↦ (v0.getD j.val 0 : ℝ)) := by
    simp only [dotProduct, listToRatVec] at hclean_dotQ ⊢
    exact_mod_cast hclean_dotQ
  rw [hdotR]
  exact hv0_optR x hx

end CleanOptVertex

/-! ### Initial simplex, rational matrix inversion, and Lenstra swap loop -/

section SimplexAlgorithm

/-- One step of `initSimplex`: given affinely independent vertices `verts = v₀ :: rest`, find a
nonzero integer vector orthogonal to `v_r - v₀` (`r ≥ 1`), optimize `±u` via `optClean`, and
append a vertex outside the affine span of `verts`. -/
@[expose] def initSimplexStep (P : IntLPIneq) (verts : List (List ℚ)) : List (List ℚ) :=
  let d := P.numCols
  let v0 := verts.getD 0 (List.replicate d 0)
  let rest := verts.drop 1
  let D : RatTable :=
    ⟨rest.length, d, rest.map fun v ↦ (List.range d).map fun j ↦ v.getD j 0 - v0.getD j 0⟩
  let uQ : List ℚ := (ratKernelBasis D).headD []
  let uZ : List ℤ := clearRow uQ
  let vP := optClean P uZ
  let vM := optClean P (uZ.map (-·))
  let dot0 := ratListSum ((List.range d).map fun j ↦ (uZ.getD j 0 : ℚ) * v0.getD j 0)
  let dotP := ratListSum ((List.range d).map fun j ↦ (uZ.getD j 0 : ℚ) * vP.getD j 0)
  let vNext := if decide (dotP ≠ dot0) then vP else vM
  verts ++ [vNext]

/-- Build `d + 1` affinely independent vertices of `P` cleaned by `cleanOptVertex`. -/
@[expose] def initSimplex (P : IntLPIneq) : List (List ℚ) :=
  let d := P.numCols
  let e0 : List ℤ := (List.range d).map fun j ↦ if j == 0 then 1 else 0
  let v0 := optClean P e0
  (List.range d).foldl (fun verts _ ↦ initSimplexStep P verts) [v0]

/-- Invert a `d × d` row-major rational matrix `M` by solving `M *ᵥ x = e_j` via `ratSolve`
for each column `j`, returning row-major `M⁻¹`. -/
@[expose] def invertRatMat (d : ℕ) (M : List (List ℚ)) : List (List ℚ) :=
  let cols : List (List ℚ) := (List.range d).map fun j ↦
    let ej : List ℚ := (List.range d).map fun i ↦ if i == j then 1 else 0
    (ratSolve ⟨⟨d, d, M⟩, ej⟩).solution.getD (List.replicate d 0)
  (List.range d).map fun i ↦ (List.range d).map fun j ↦ (cols.getD j []).getD i 0

/-- Row-major `d × d` edge matrix `M` whose column `c` is `v_{c+1} - v₀`. -/
@[expose] def simplexEdgeMatList (d : ℕ) (verts : List (List ℚ)) : List (List ℚ) :=
  let v0 := verts.getD 0 []
  (List.range d).map fun r ↦
    (List.range d).map fun c ↦ (verts.getD (c + 1) []).getD r 0 - v0.getD r 0

/-- Barycentric linear functional `φ_i` for vertex `i ∈ {0, ..., d}` given `Minv = M⁻¹`. -/
@[expose] def baryFunc (d : ℕ) (Minv : List (List ℚ)) (i : ℕ) : List ℚ :=
  if i == 0 then
    (List.range d).map fun r ↦ -ratListSum ((List.range d).map fun k ↦ (Minv.getD k []).getD r 0)
  else
    (List.range d).map fun r ↦ (Minv.getD (i - 1) []).getD r 0

/-- Length of `baryFunc d Minv i` equals `d`. -/
theorem baryFunc_length (d : ℕ) (Minv : List (List ℚ)) (i : ℕ) :
    (baryFunc d Minv i).length = d := by
  unfold baryFunc; split_ifs <;> simp

/-- Entry `r < d` of `baryFunc d Minv 0`. -/
theorem baryFunc_getD_zero (d : ℕ) (Minv : List (List ℚ)) {r : ℕ} (hr : r < d) :
    (baryFunc d Minv 0).getD r 0 =
      -ratListSum ((List.range d).map fun k ↦ (Minv.getD k []).getD r 0) := by
  simp only [baryFunc, beq_self_eq_true, ↓reduceIte]
  exact getD_map_range_sr _ d r 0 hr

/-- Entry `r < d` of `baryFunc d Minv i` when `i ≠ 0`. -/
theorem baryFunc_getD_ne_zero (d : ℕ) (Minv : List (List ℚ)) {i r : ℕ} (hi : i ≠ 0) (hr : r < d) :
    (baryFunc d Minv i).getD r 0 = (Minv.getD (i - 1) []).getD r 0 := by
  simp only [baryFunc, beq_iff_eq, hi, ↓reduceIte]
  exact getD_map_range_sr _ d r 0 hr

/-- Evaluate the `i`-th barycentric coordinate `α_i(v)` using `φ_i` and `v₀`. -/
@[expose] def evalBary (d : ℕ) (v0 φi v : List ℚ) (i : ℕ) : ℚ :=
  let base : ℚ := if i == 0 then 1 else 0
  base + ratListSum ((List.range d).map fun r ↦ φi.getD r 0 * (v.getD r 0 - v0.getD r 0))

/-- Evaluation formula for `evalBary d v0 φi v i`. -/
theorem evalBary_eq (d : ℕ) (v0 φi v : List ℚ) (i : ℕ) :
    evalBary d v0 φi v i =
      (if i = 0 then (1 : ℚ) else 0) +
        ratListSum ((List.range d).map fun r ↦ φi.getD r 0 * (v.getD r 0 - v0.getD r 0)) := by
  simp [evalBary]

/-- Test whether optimizing `±φ_i` yields a cleaned vertex `v` with `|α_i(v)| > 3/2`. -/
@[expose] def findSwapForIdx (P : IntLPIneq) (v0 : List ℚ) (Minv : List (List ℚ)) (i : ℕ) :
    Option (List ℚ) :=
  let d := P.numCols
  let φi := baryFunc d Minv i
  let cZ := clearRow φi
  let vP := optClean P cZ
  let vM := optClean P (cZ.map (-·))
  let aP := evalBary d v0 φi vP i
  let aM := evalBary d v0 φi vM i
  let absP := if decide (aP < 0) then -aP else aP
  let absM := if decide (aM < 0) then -aM else aM
  if decide ((3 : ℚ) / 2 < absP) then some vP
  else if decide ((3 : ℚ) / 2 < absM) then some vM
  else none

/-- When `findSwapForIdx` returns `none`, both `±φ_i` cleaned optima have `|α_i| ≤ 3/2`. -/
theorem findSwapForIdx_eq_none_bounds (P : IntLPIneq) (v0 : List ℚ) (Minv : List (List ℚ)) (i : ℕ)
    (hnone : findSwapForIdx P v0 Minv i = none) :
    let φi := baryFunc P.numCols Minv i
    let cZ := clearRow φi
    |evalBary P.numCols v0 φi (optClean P cZ) i| ≤ (3 : ℚ) / 2 ∧
    |evalBary P.numCols v0 φi (optClean P (cZ.map (-·))) i| ≤ (3 : ℚ) / 2 := by
  unfold findSwapForIdx at hnone
  dsimp only at hnone ⊢
  have habs : ∀ q : ℚ, (if decide (q < 0) then -q else q) = |q| := fun q ↦ by
    by_cases h : q < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.mp h)]
  simp only [habs] at hnone
  by_cases h1 : (3 : ℚ) / 2 < |evalBary P.numCols v0 (baryFunc P.numCols Minv i)
      (optClean P (clearRow (baryFunc P.numCols Minv i))) i|
  · simp [h1] at hnone
  · by_cases h2 : (3 : ℚ) / 2 < |evalBary P.numCols v0 (baryFunc P.numCols Minv i)
        (optClean P ((clearRow (baryFunc P.numCols Minv i)).map (-·))) i|
    · simp [h1, h2] at hnone
    · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

/-- When `findSwapForIdx` returns `some vNew`, `vNew` is one of the two cleaned optima `vP` or `vM`
and satisfies `|α_i(vNew)| > 3/2`. -/
theorem findSwapForIdx_eq_some_cases (P : IntLPIneq) (v0 : List ℚ) (Minv : List (List ℚ)) (i : ℕ)
    {vNew : List ℚ} (hsome : findSwapForIdx P v0 Minv i = some vNew) :
    let φi := baryFunc P.numCols Minv i
    let cZ := clearRow φi
    (vNew = optClean P cZ ∨ vNew = optClean P (cZ.map (-·))) ∧
    (3 : ℚ) / 2 < |evalBary P.numCols v0 φi vNew i| := by
  unfold findSwapForIdx at hsome
  dsimp only at hsome ⊢
  have habs : ∀ q : ℚ, (if decide (q < 0) then -q else q) = |q| := fun q ↦ by
    by_cases h : q < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.mp h)]
  simp only [habs] at hsome
  by_cases h1 : (3 : ℚ) / 2 < |evalBary P.numCols v0 (baryFunc P.numCols Minv i)
      (optClean P (clearRow (baryFunc P.numCols Minv i))) i|
  · simp only [h1, decide_true, ↓reduceIte, Option.some.injEq] at hsome
    exact ⟨Or.inl hsome.symm, hsome ▸ h1⟩
  · by_cases h2 : (3 : ℚ) / 2 < |evalBary P.numCols v0 (baryFunc P.numCols Minv i)
        (optClean P ((clearRow (baryFunc P.numCols Minv i)).map (-·))) i|
    · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hsome
      exact ⟨Or.inr hsome.symm, hsome ▸ h2⟩
    · simp [h1, h2] at hsome

/-- Any vertex returned by `findSwapForIdx` unconditionally satisfies `optClean_uncond_bounds`. -/
theorem findSwapForIdx_uncond_bounds (P : IntLPIneq) (v0 : List ℚ) (Minv : List (List ℚ)) (i : ℕ)
    {vNew : List ℚ} (hsome : findSwapForIdx P v0 Minv i = some vNew) :
    vNew.length = P.numCols ∧
    ∀ q ∈ vNew, q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P := by
  rcases (findSwapForIdx_eq_some_cases P v0 Minv i hsome).1 with rfl | rfl <;>
    exact optClean_uncond_bounds P _

/-- Perform one Lenstra volume-boosting swap if any barycentric coordinate exceeds `3/2`. -/
@[expose] def swapStep (P : IntLPIneq) (verts : List (List ℚ)) : List (List ℚ) :=
  let d := P.numCols
  let v0 := verts.getD 0 []
  let M := simplexEdgeMatList d verts
  let Minv := invertRatMat d M
  let hit : Option (ℕ × List ℚ) := (List.range (d + 1)).foldl
    (fun acc i ↦
      Option.elim acc
        (Option.elim (findSwapForIdx P v0 Minv i) none fun vNew ↦ some (i, vNew))
        fun prev ↦ some prev)
    none
  Option.elim hit verts fun p ↦ verts.set p.1 p.2

/-- Polynomial unary iteration cap sufficient to terminate Lenstra's `> 3/2` swap loop. -/
@[expose] def maxSwaps (P : IntLPIneq) : ℕ :=
  let d := P.numCols
  let b := intLPMaxBits P
  let sBV := (d + 2) * ((d + 2) + ((d + 2) * b + 2)) + 2
  2 * (d * (d + 1) + (2 * d * d + d) * sBV) + 1

/-- Run `maxSwaps P` Lenstra swap steps starting from `initSimplex P`. -/
@[expose] def roundedSimplex (P : IntLPIneq) : List (List ℚ) :=
  (List.range (maxSwaps P)).foldl (fun verts _ ↦ swapStep P verts) (initSimplex P)

/-- Output of `simplexRound`: rational affine transformation `T(x) = linMap *ᵥ (x - center)`
together with `invLinMap = linMap⁻¹` satisfying `B₂(0, 1) ⊆ T(P) ⊆ B₂(0, 4 d^{5/2})`. -/
structure SimplexRoundResult where
  /-- Rational linear part `T_lin = d (d + 1) M⁻¹ ∈ ℚ^{d × d}` stored row-major. -/
  linMap : List (List ℚ)
  /-- Rational inverse linear part `T_lin⁻¹ = (d (d + 1))⁻¹ M ∈ ℚ^{d × d}` stored row-major. -/
  invLinMap : List (List ℚ)
  /-- Rational barycenter `c ∈ ℚ^d` of the rounded simplex (`c ∈ P`). -/
  center : List ℚ
  deriving DecidableEq, Repr

namespace SimplexRoundResult

/-- Canonical binary encoding of `SimplexRoundResult`. -/
enc_structure enc : SimplexRoundResult where
  linMap : (encList (encList encRat)),
  invLinMap : (encList (encList encRat)),
  center : (encList encRat)

end SimplexRoundResult

open scoped SimplexRoundResult

/-- Compute Lenstra's rounding affine transformation `T(x) = linMap *ᵥ (x - center)` for a
bounded full-dimensional polytope `P`. -/
@[expose] def simplexRound (P : IntLPIneq) : SimplexRoundResult :=
  let d := P.numCols
  let verts := roundedSimplex P
  let M := simplexEdgeMatList d verts
  let Minv := invertRatMat d M
  let scale : ℚ := ((d * (d + 1) : ℕ) : ℚ)
  let linMap : List (List ℚ) := (List.range d).map fun i ↦
    (List.range d).map fun j ↦ scale * (Minv.getD i []).getD j 0
  let invLinMap : List (List ℚ) := (List.range d).map fun i ↦
    (List.range d).map fun j ↦ (M.getD i []).getD j 0 / scale
  let center : List ℚ := (List.range d).map fun j ↦
    ratListSum (verts.map fun v ↦ v.getD j 0) / ((d + 1 : ℕ) : ℚ)
  ⟨linMap, invLinMap, center⟩

/-- Linear-map component of `simplexRound P`. -/
theorem simplexRound_linMap (P : IntLPIneq) :
    (simplexRound P).linMap =
      let d := P.numCols
      let Minv := invertRatMat d (simplexEdgeMatList d (roundedSimplex P))
      (List.range d).map fun i ↦ (List.range d).map fun j ↦
        ((d * (d + 1) : ℕ) : ℚ) * (Minv.getD i []).getD j 0 := rfl

/-- Inverse linear-map component of `simplexRound P`. -/
theorem simplexRound_invLinMap (P : IntLPIneq) :
    (simplexRound P).invLinMap =
      let d := P.numCols
      let M := simplexEdgeMatList d (roundedSimplex P)
      (List.range d).map fun i ↦ (List.range d).map fun j ↦
        (M.getD i []).getD j 0 / ((d * (d + 1) : ℕ) : ℚ) := rfl

/-- Barycenter component of `simplexRound P`. -/
theorem simplexRound_center (P : IntLPIneq) :
    (simplexRound P).center =
      let d := P.numCols
      (List.range d).map fun j ↦
        ratListSum ((roundedSimplex P).map fun v ↦ v.getD j 0) / ((d + 1 : ℕ) : ℚ) := rfl

end SimplexAlgorithm

/-! ### Determinant identities and correctness proofs -/

section RoundingProofs

/-- Matrix determinant lemma via Schur complements: `det (1 - C * B) = 1 - ∑ r, u r * w r`. -/
private lemma det_one_sub_rankOne {d : ℕ} (u w : Fin d → ℚ) :
    (1 - Matrix.of fun r c : Fin d ↦ u r * w c).det = 1 - ∑ r : Fin d, w r * u r := by
  let B : Matrix Unit (Fin d) ℚ := Matrix.of fun _ c ↦ w c
  let C : Matrix (Fin d) Unit ℚ := Matrix.of fun r _ ↦ u r
  have hCB : C * B = Matrix.of fun r c : Fin d ↦ u r * w c := by
    ext r c; simp [Matrix.mul_apply, B, C]
  have hBC : B * C = Matrix.of fun _ _ : Unit ↦ ∑ r : Fin d, w r * u r := by
    ext _ _; simp [Matrix.mul_apply, B, C]
  have h1 := Matrix.det_fromBlocks_one₁₁ B C (1 : Matrix (Fin d) (Fin d) ℚ)
  have h2 := Matrix.det_fromBlocks_one₂₂ (1 : Matrix Unit Unit ℚ) B C
  rw [hCB] at h1
  rw [← h1, h2, hBC]
  simp [Matrix.det_unique]

/-- Replacing column `k` of `M` by `M *ᵥ α` multiplies `det M` by `α k`. -/
theorem det_replace_col {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (α : Fin d → ℚ) (k : Fin d) :
    (Matrix.of fun r c : Fin d ↦ if c = k then (M *ᵥ α) r else M r c).det = α k * M.det := by
  let N : Matrix (Fin d) (Fin d) ℚ :=
    Matrix.of fun r c ↦ if c = k then α r else if r = c then 1 else 0
  have hMN : Matrix.of (fun r c : Fin d ↦ if c = k then (M *ᵥ α) r else M r c) = M * N := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, N]
    split_ifs with hc
    · subst hc; rfl
    · simp
  have hN_eq : N = 1 - Matrix.of fun r c : Fin d ↦
      ((if r = k then (1 : ℚ) else 0) - α r) * (if c = k then (1 : ℚ) else 0) := by
    ext r c
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, N]
    by_cases hc : c = k <;> by_cases hr : r = k <;> by_cases hrc : r = c <;> simp_all
  rw [hMN, Matrix.det_mul, hN_eq, det_one_sub_rankOne]
  have hsum : ∑ r : Fin d, (if r = k then (1 : ℚ) else 0) * ((if r = k then 1 else 0) - α r) =
      1 - α k := by
    simp
  rw [hsum]; ring

/-- Replacing vertex `v₀` by `v = v₀ + M *ᵥ α` multiplies `det M` by `1 - ∑ r, α r`. -/
theorem det_replace_origin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (α : Fin d → ℚ) :
    (Matrix.of fun r c : Fin d ↦ M r c - (M *ᵥ α) r).det = (1 - ∑ r : Fin d, α r) * M.det := by
  let N : Matrix (Fin d) (Fin d) ℚ := 1 - Matrix.of fun r (_ : Fin d) ↦ α r * 1
  have hMN : Matrix.of (fun r c : Fin d ↦ M r c - (M *ᵥ α) r) = M * N := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, N, Matrix.sub_apply, Matrix.one_apply, mul_one,
      mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rfl
  rw [hMN, Matrix.det_mul, det_one_sub_rankOne]
  simp only [one_mul]; ring

/-- Unconditional entry bound invariant preserved by `initSimplexStep` and `swapStep`. -/
@[expose] def VertsBounded (P : IntLPIneq) (verts : List (List ℚ)) : Prop :=
  ∀ v ∈ verts, v.length = P.numCols ∧
    ∀ q ∈ v, q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P

/-- `initSimplexStep` appends exactly one vertex to `verts`. -/
theorem initSimplexStep_length (P : IntLPIneq) (verts : List (List ℚ)) :
    (initSimplexStep P verts).length = verts.length + 1 := by
  rw [show initSimplexStep P verts = verts ++ [_] from rfl,
    List.length_append, List.length_singleton]

/-- `initSimplexStep` preserves the uniform `VertsBounded P` entry bound invariant. -/
theorem initSimplexStep_preserves_bounded (P : IntLPIneq) {verts : List (List ℚ)}
    (hb : VertsBounded P verts) : VertsBounded P (initSimplexStep P verts) := by
  intro v hv
  unfold initSimplexStep at hv
  rcases List.mem_append.mp hv with h1 | h2
  · exact hb v h1
  · simp only [List.mem_singleton] at h2; subst h2
    split_ifs <;> exact optClean_uncond_bounds P _

/-- Every element of `l.set i a` is either an element of `l` or equal to `a`. -/
theorem mem_of_mem_set {α : Type*} {l : List α} {i : ℕ} {a x : α}
    (hx : x ∈ l.set i a) : x ∈ l ∨ x = a := by
  induction l generalizing i with
  | nil => simp at hx
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ htl)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact Or.inl List.mem_cons_self
      · rcases ih htl with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Unconditional length and uniform `vertexEntryBound P` invariant of `initSimplex P`. -/
theorem initSimplex_uncond_bounds (P : IntLPIneq) :
    (initSimplex P).length = P.numCols + 1 ∧ VertsBounded P (initSimplex P) := by
  unfold initSimplex
  have hstep : ∀ (n : ℕ) (verts : List (List ℚ)),
      VertsBounded P verts →
      ((List.range n).foldl (fun vs _ ↦ initSimplexStep P vs) verts).length = verts.length + n ∧
      VertsBounded P ((List.range n).foldl (fun vs _ ↦ initSimplexStep P vs) verts) := by
    intro n
    induction n with
    | zero => intro verts hb; exact ⟨by simp, hb⟩
    | succ m ih =>
      intro verts hb
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hlen, hbm⟩ := ih verts hb
      refine ⟨?_, initSimplexStep_preserves_bounded P hbm⟩
      have hstep_len : ∀ vs : List (List ℚ), (initSimplexStep P vs).length = vs.length + 1 :=
        fun vs ↦ by unfold initSimplexStep; simp
      rw [hstep_len, hlen]; omega
  have hinit : VertsBounded P [optClean P ((List.range P.numCols).map fun j ↦
      if j == 0 then 1 else 0)] := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact optClean_uncond_bounds P _
  obtain ⟨hlen, hbd⟩ := hstep P.numCols _ hinit
  refine ⟨?_, hbd⟩
  simpa only [List.length_singleton, Nat.add_comm 1] using hlen

private lemma findSwapForIdx_bounds (P : IntLPIneq) (v0 : List ℚ) (Minv : List (List ℚ)) (i : ℕ)
    {v : List ℚ} (hv : findSwapForIdx P v0 Minv i = some v) :
    v.length = P.numCols ∧
    ∀ q ∈ v, q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P := by
  unfold findSwapForIdx at hv
  dsimp only at hv
  split_ifs at hv <;> cases hv <;> exact optClean_uncond_bounds P _

/-- Unconditional length and uniform `vertexEntryBound P` invariant of `swapStep`. -/
theorem swapStep_uncond_bounds (P : IntLPIneq) {verts : List (List ℚ)}
    (hb : VertsBounded P verts) :
    (swapStep P verts).length = verts.length ∧ VertsBounded P (swapStep P verts) := by
  set v0 := verts.getD 0 []
  set Minv := invertRatMat P.numCols (simplexEdgeMatList P.numCols verts)
  set hit := (List.range (P.numCols + 1)).foldl
    (fun acc i ↦
      Option.elim acc
        (Option.elim (findSwapForIdx P v0 Minv i) none fun vNew ↦ some (i, vNew))
        fun prev ↦ some prev)
    none
  have hhit_bd : ∀ p : ℕ × List ℚ, hit = some p →
      p.2.length = P.numCols ∧
      ∀ q ∈ p.2, q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P := by
    suffices ∀ (l : List ℕ) (acc : Option (ℕ × List ℚ)),
        (∀ p, acc = some p → p.2.length = P.numCols ∧
          ∀ q ∈ p.2, q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P) →
        ∀ p, l.foldl (fun a i ↦ Option.elim a
          (Option.elim (findSwapForIdx P v0 Minv i) none fun vNew ↦ some (i, vNew))
          fun prev ↦ some prev) acc = some p →
        p.2.length = P.numCols ∧
        ∀ q ∈ p.2, q.num.natAbs ≤ vertexEntryBound P ∧ q.den ≤ vertexEntryBound P by
      exact this (List.range (P.numCols + 1)) none (fun _ h ↦ by cases h)
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons hd tl ih =>
      intro acc hacc
      refine ih _ fun p hp ↦ ?_
      cases acc with
      | some prev =>
        simp only [Option.elim_some, Option.some.injEq] at hp; subst hp; exact hacc _ rfl
      | none =>
        simp only [Option.elim_none] at hp
        rcases hfi : findSwapForIdx P v0 Minv hd with _ | vNew
        · rw [hfi] at hp; cases hp
        · rw [hfi, Option.elim_some, Option.some.injEq] at hp
          subst hp; exact findSwapForIdx_bounds P v0 Minv hd hfi
  have hswap_eq : swapStep P verts = Option.elim hit verts fun p ↦ verts.set p.1 p.2 := rfl
  rw [hswap_eq]
  cases h : hit with
  | none => exact ⟨rfl, hb⟩
  | some p =>
    refine ⟨List.length_set, fun v hv ↦ ?_⟩
    rcases mem_of_mem_set hv with h1 | rfl
    · exact hb v h1
    · exact hhit_bd p h

/-- `invertRatMat d M` computes the exact two-sided inverse when `det M ≠ 0`. -/
theorem invertRatMat_spec {d : ℕ} (M : List (List ℚ))
    (hdet : (listToRatMat d d M).det ≠ 0) :
    listToRatMat d d M * listToRatMat d d (invertRatMat d M) = 1 ∧
    listToRatMat d d (invertRatMat d M) * listToRatMat d d M = 1 := by
  set MQ := listToRatMat d d M
  have hunit : IsUnit MQ.det := isUnit_iff_ne_zero.mpr hdet
  have hcol : ∀ j : Fin d,
      MQ *ᵥ (fun i : Fin d ↦ (listToRatMat d d (invertRatMat d M)) i j) = Pi.single j 1 := by
    intro j
    set ej : List ℚ := (List.range d).map fun i ↦ if i == j.val then (1 : ℚ) else 0
    have hej_get : ∀ i : Fin d, ej.getD i.val 0 = (Pi.single j (1 : ℚ) : Fin d → ℚ) i := fun i ↦ by
      dsimp only [ej]
      rw [getD_map_range_sr _ _ _ 0 i.isLt]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [Pi.single_eq_of_ne hij, hne]
    have hMtable : ({ numRows := d, numCols := d, rows := M } : RatTable).toMatrix = MQ := rfl
    have hrat := ratSolve_spec ⟨⟨d, d, M⟩, ej⟩
    have hex : ∃ x : Fin d → ℚ, MQ *ᵥ x = fun i ↦ ej.getD i.val 0 := by
      refine ⟨MQ⁻¹ *ᵥ Pi.single j 1, ?_⟩
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv MQ hunit, one_mulVec]
      funext i; exact (hej_get i).symm
    rcases hsol : (ratSolve ⟨⟨d, d, M⟩, ej⟩).solution with _ | xj
    · exact absurd hex (by simpa [hMtable] using hrat.2.mp hsol)
    · obtain ⟨_, hxj_eq⟩ := hrat.1 xj hsol
      have hvec : (fun i : Fin d ↦ (listToRatMat d d (invertRatMat d M)) i j) =
          fun i : Fin d ↦ xj.getD i.val 0 := by
        funext i
        change (((invertRatMat d M).getD i.val []).getD j.val 0) = _
        unfold invertRatMat
        rw [getD_map_range_sr _ _ _ [] i.isLt, getD_map_range_sr _ _ _ 0 j.isLt,
          getD_map_range_sr _ _ _ [] j.isLt]
        dsimp only
        change ((ratSolve ⟨⟨d, d, M⟩, ej⟩).solution.getD (List.replicate d 0)).getD i.val 0 = _
        rw [hsol, Option.getD_some]
      rw [hvec]
      funext i
      have hi := congrFun hxj_eq i
      rw [hMtable] at hi
      exact hi.trans (hej_get i)
  have hmul : MQ * listToRatMat d d (invertRatMat d M) = 1 := by
    ext i j
    have hi := congrFun (hcol j) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hi
  have hmul_left : listToRatMat d d (invertRatMat d M) * MQ = 1 := by
    have heq : listToRatMat d d (invertRatMat d M) = MQ⁻¹ := by
      calc listToRatMat d d (invertRatMat d M)
          = (MQ⁻¹ * MQ) * listToRatMat d d (invertRatMat d M) := by
            rw [Matrix.nonsing_inv_mul MQ hunit, one_mul]
        _ = MQ⁻¹ * (MQ * listToRatMat d d (invertRatMat d M)) := Matrix.mul_assoc _ _ _
        _ = MQ⁻¹ := by rw [hmul, mul_one]
    rw [heq, Matrix.nonsing_inv_mul MQ hunit]
  exact ⟨hmul, hmul_left⟩

/-- Entry `(r, c)` of `simplexEdgeMatList d verts` is `v_{c+1}[r] - v₀[r]`. -/
theorem simplexEdgeMat_apply (d : ℕ) (verts : List (List ℚ)) (r c : Fin d) :
    listToRatMat d d (simplexEdgeMatList d verts) r c =
      (verts.getD (c.val + 1) []).getD r.val 0 - (verts.getD 0 []).getD r.val 0 := by
  change ((simplexEdgeMatList d verts).getD r.val []).getD c.val 0 = _
  unfold simplexEdgeMatList
  rw [getD_map_range_sr _ _ _ [] r.isLt, getD_map_range_sr _ _ _ 0 c.isLt]

/-- Correctness of `initSimplex P`: `d + 1` feasible affinely independent vertices. -/
theorem initSimplex_spec (P : IntLPIneq)
    (wInt : Fin P.numCols → ℚ)
    (hwInt : ∀ i : Fin P.numRows,
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ wInt) i < (P.toRhs i : ℚ))
    (hbdd : ∃ M : ℝ, ∀ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      ∀ j : Fin P.numCols, |x j| ≤ M) :
    let verts := initSimplex P
    verts.length = P.numCols + 1 ∧
    (∀ v ∈ verts, P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec P.numCols v ≤
      fun i ↦ (P.toRhs i : ℚ)) ∧
    (listToRatMat P.numCols P.numCols (simplexEdgeMatList P.numCols verts)).det ≠ 0 := by
  let d := P.numCols
  have hfeasQ : ∃ x : Fin d → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (P.toRhs i : ℚ) :=
    ⟨wInt, fun i ↦ (hwInt i).le⟩
  -- For any nonzero integer vector `u`, `wInt ± ε • u ∈ P` for small `ε > 0`, so `optClean P u`
  -- and `optClean P (-u)` have strictly distinct inner products with `u`.
  have hstrict_sep : ∀ (u : List ℤ), (∃ j : Fin d, u.getD j.val 0 ≠ 0) →
      (fun j : Fin d ↦ (u.getD j.val 0 : ℚ)) ⬝ᵥ listToRatVec d (optClean P (u.map (-·))) <
      (fun j : Fin d ↦ (u.getD j.val 0 : ℚ)) ⬝ᵥ listToRatVec d (optClean P u) := by
    intro u ⟨j0, hj0⟩
    set uQ : Fin d → ℚ := fun j ↦ (u.getD j.val 0 : ℚ)
    have hu_sq : 0 < uQ ⬝ᵥ uQ := by
      have hpos : 0 < uQ j0 * uQ j0 := by
        have hne : uQ j0 ≠ 0 := by dsimp only [uQ]; exact_mod_cast hj0
        exact mul_self_pos.mpr hne
      have hle : uQ j0 * uQ j0 ≤ ∑ j : Fin d, uQ j * uQ j :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (uQ j)) (Finset.mem_univ j0)
      exact lt_of_lt_of_le hpos hle
    have hδ_ex : ∃ δ : ℚ, 0 < δ ∧ ∀ i : Fin P.numRows,
        δ ≤ (P.toRhs i : ℚ) - (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ wInt) i := by
      by_cases hm : (Finset.univ : Finset (Fin P.numRows)).Nonempty
      · refine ⟨Finset.univ.inf' hm fun i ↦
            (P.toRhs i : ℚ) - (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ wInt) i, ?_,
          fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
        rw [Finset.lt_inf'_iff]; intro i _; linarith [hwInt i]
      · exact ⟨1, one_pos, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ hm⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
    set Au := P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ uQ
    set M : ℚ := 1 + ∑ i : Fin P.numRows, |Au i|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin P.numRows, |Au i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hM_ge : ∀ i : Fin P.numRows, |Au i| ≤ M := fun i ↦ by
      have := Finset.single_le_sum (fun r _ ↦ abs_nonneg (Au r)) (Finset.mem_univ i)
      linarith
    set ε : ℚ := δ / M
    have hε_pos : 0 < ε := div_pos hδ_pos hM_pos
    have hplus_feas : P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (wInt + ε • uQ) ≤
        fun i ↦ (P.toRhs i : ℚ) := fun i ↦ by
      rw [mulVec_add, Pi.add_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h1 : ε * Au i ≤ ε * |Au i| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      have h2 : ε * |Au i| ≤ ε * M := mul_le_mul_of_nonneg_left (hM_ge i) hε_pos.le
      have h3 : ε * M = δ := div_mul_cancel₀ δ hM_pos.ne'
      linarith [hδ_le i]
    have hminus_feas : P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ (wInt - ε • uQ) ≤
        fun i ↦ (P.toRhs i : ℚ) := fun i ↦ by
      rw [mulVec_sub, Pi.sub_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h1 : -(ε * Au i) ≤ ε * |Au i| := by
        have := neg_le_abs (Au i); nlinarith
      have h2 : ε * |Au i| ≤ ε * M := mul_le_mul_of_nonneg_left (hM_ge i) hε_pos.le
      have h3 : ε * M = δ := div_mul_cancel₀ δ hM_pos.ne'
      linarith [hδ_le i]
    have hoptP := (optClean_spec_real P u hfeasQ hbdd).2.2
    have hoptM := (optClean_spec_real P (u.map (-·)) hfeasQ hbdd).2.2
    have hfeasR : ∀ x : Fin d → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℚ)) →
        P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ (x j : ℝ)) ≤ fun i ↦ (P.toRhs i : ℝ) :=
      fun x hx i ↦ by
        have hi := hx i; simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢; exact_mod_cast hi
    have hleP : uQ ⬝ᵥ (wInt + ε • uQ) ≤ uQ ⬝ᵥ listToRatVec d (optClean P u) := by
      have hR := hoptP (fun j ↦ ((wInt + ε • uQ) j : ℝ)) (hfeasR _ hplus_feas)
      simp only [uQ, listToRatVec, dotProduct] at hR ⊢; exact_mod_cast hR
    have hleM : uQ ⬝ᵥ listToRatVec d (optClean P (u.map (-·))) ≤ uQ ⬝ᵥ (wInt - ε • uQ) := by
      have hR := hoptM (fun j ↦ ((wInt - ε • uQ) j : ℝ)) (hfeasR _ hminus_feas)
      have hneg_get : ∀ j : Fin d, ((u.map (-·)).getD j.val 0 : ℝ) = -(u.getD j.val 0 : ℝ) := by
        intro j
        by_cases hj : j.val < u.length
        · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
            List.getD_eq_getElem _ _ hj, Int.cast_neg]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; simp
      simp only [dotProduct, hneg_get, neg_mul, Finset.sum_neg_distrib] at hR
      have hR' : (fun j : Fin d ↦ (u.getD j.val 0 : ℝ)) ⬝ᵥ
            (fun j ↦ ((optClean P (u.map (-·))).getD j.val 0 : ℝ)) ≤
          (fun j : Fin d ↦ (u.getD j.val 0 : ℝ)) ⬝ᵥ (fun j ↦ ((wInt - ε • uQ) j : ℝ)) := by
        simp only [dotProduct]; linarith
      simp only [uQ, listToRatVec, dotProduct] at hR' ⊢; exact_mod_cast hR'
    have hgap : uQ ⬝ᵥ (wInt - ε • uQ) < uQ ⬝ᵥ (wInt + ε • uQ) := by
      rw [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith
    exact lt_of_le_of_lt hleM (lt_of_lt_of_le hgap hleP)
  -- Inductive invariant for `k ≤ d` steps: `verts.length = k + 1`, all feasible, and differences
  -- `v_{r+1} - v₀` (`r : Fin k`) are linearly independent over `ℚ`.
  have hind : ∀ k ≤ d,
      let verts := (List.range k).foldl (fun vs _ ↦ initSimplexStep P vs)
        [optClean P ((List.range d).map fun j ↦ if j == 0 then 1 else 0)]
      verts.length = k + 1 ∧
      (∀ v ∈ verts, P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec d v ≤
        fun i ↦ (P.toRhs i : ℚ)) ∧
      LinearIndependent ℚ (fun r : Fin k ↦ fun j : Fin d ↦
        (verts.getD (r.val + 1) []).getD j.val 0 - (verts.getD 0 []).getD j.val 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, fun v hv ↦ ?_, linearIndependent_empty_type⟩
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hv
      subst hv
      exact (optClean_spec_real P _ hfeasQ hbdd).2.1
    | succ m ih =>
      intro hm_le
      obtain ⟨hlen, hfeas_m, hli_m⟩ := ih (Nat.le_of_succ_le hm_le)
      set verts := (List.range m).foldl (fun vs _ ↦ initSimplexStep P vs)
        [optClean P ((List.range d).map fun j ↦ if j == 0 then 1 else 0)]
      have hfold : (List.range (m + 1)).foldl (fun vs _ ↦ initSimplexStep P vs)
          [optClean P ((List.range d).map fun j ↦ if j == 0 then 1 else 0)] =
          initSimplexStep P verts := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      set v0 := verts.getD 0 (List.replicate d 0)
      set rest := verts.drop 1
      have hrest_len : rest.length = m := by simp [rest, hlen]
      let D : RatTable :=
        ⟨rest.length, d, rest.map fun v ↦ (List.range d).map fun j ↦ v.getD j 0 - v0.getD j 0⟩
      set uQ : List ℚ := (ratKernelBasis D).headD []
      set uZ : List ℤ := clearRow uQ
      have helim := rationalElim_spec D
      have hker_len : (ratKernelBasis D).length = d - D.toMatrix.rank := by
        unfold ratKernelBasis
        rw [helim.2.2.2.2.2.2.2.2.2.2.1, helim.2.2.2.2.1]
      have hrank_le : D.toMatrix.rank ≤ m := by
        have h1 := Matrix.rank_le_height D.toMatrix
        simpa [D, hrest_len] using h1
      have hker_pos : 0 < (ratKernelBasis D).length := by omega
      have hker_pos' : 0 < (rationalElim D).kernelBasis.length := hker_pos
      have huQ_eq : uQ = (rationalElim D).kernelBasis[0]'hker_pos' := by
        dsimp only [uQ]; unfold ratKernelBasis
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hker_pos']; rfl
      have huQ_len : uQ.length = d := by
        rw [huQ_eq]
        have hkb : (rationalElim D).kernelBasis =
            (computeNonPivotCols D.numCols (bareissElim (clearDenoms D)).pivotCols).map
              (buildKernelVec (bareissElim (clearDenoms D))) := rfl
        have hlen_lt : 0 < ((computeNonPivotCols D.numCols
            (bareissElim (clearDenoms D)).pivotCols).map
              (buildKernelVec (bareissElim (clearDenoms D)))).length := hkb ▸ hker_pos'
        have h0 : ((rationalElim D).kernelBasis[0]'hker_pos').length =
            (((computeNonPivotCols D.numCols (bareissElim (clearDenoms D)).pivotCols).map
              (buildKernelVec (bareissElim (clearDenoms D))))[0]'hlen_lt).length := rfl
        rw [h0, List.getElem_map]
        have hdim := (bareissElim_inv (clearDenoms_wellFormed D)).dims.2
        simpa [buildKernelVec, clearDenoms, D] using hdim
      have huQ_ker : D.toMatrix *ᵥ listToRatVec d uQ = 0 := by
        have hmem : (fun j : Fin d ↦ ((rationalElim D).kernelBasis[0]'hker_pos').getD j.val 0) ∈
            LinearMap.ker D.toMatrix.mulVecLin := by
          rw [← helim.2.2.2.2.2.2.2.2.2.2.2.2]
          exact Submodule.subset_span ⟨⟨0, hker_pos'⟩, rfl⟩
        have hfun : listToRatVec d uQ =
            fun j : Fin d ↦ ((rationalElim D).kernelBasis[0]'hker_pos').getD j.val 0 := by
          funext j; dsimp only [listToRatVec]; rw [huQ_eq]
        rw [hfun]; exact hmem
      have huQ_ne0 : ∃ j : Fin d, uQ.getD j.val 0 ≠ 0 := by
        have hli_ker := helim.2.2.2.2.2.2.2.2.2.2.2.1
        have hne := hli_ker.ne_zero ⟨0, hker_pos'⟩
        by_contra hall
        push Not at hall
        apply hne
        funext j
        change ((rationalElim D).kernelBasis[0]'hker_pos').getD j.val 0 = 0
        rw [← huQ_eq]; exact hall j
      have huZ_cast : ∀ j : Fin d, (uZ.getD j.val 0 : ℚ) =
          (rowDenomProd uQ : ℚ) * uQ.getD j.val 0 := by
        intro j
        have hj : j.val < uQ.length := by omega
        dsimp only [uZ, clearRow]
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getD_eq_getElem _ _ hj]
        exact cast_clearRow_mem (List.getElem_mem hj)
      have huZ_ne0 : ∃ j : Fin d, uZ.getD j.val 0 ≠ 0 := by
        obtain ⟨j0, hj0⟩ := huQ_ne0
        refine ⟨j0, fun h0 ↦ hj0 ?_⟩
        have h := huZ_cast j0
        rw [h0, Int.cast_zero] at h
        have hpos : (rowDenomProd uQ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (rowDenomProd_pos uQ).ne'
        exact (mul_eq_zero.mp h.symm).resolve_left hpos
      have huZ_orth : ∀ r : Fin m,
          (fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ
            (fun j : Fin d ↦ (verts.getD (r.val + 1) []).getD j.val 0 -
              (verts.getD 0 []).getD j.val 0) = 0 := by
        intro r
        have hr_lt : r.val < rest.length := by rw [hrest_len]; exact r.isLt
        have h0 := congrFun huQ_ker ⟨r.val, hr_lt⟩
        have hrow : ∀ j : Fin d, D.toMatrix ⟨r.val, hr_lt⟩ j =
            (verts.getD (r.val + 1) []).getD j.val 0 - (verts.getD 0 []).getD j.val 0 := by
          intro j
          change ((rest.map fun v ↦ (List.range d).map fun c ↦ v.getD c 0 - v0.getD c 0).getD
            r.val []).getD j.val 0 = _
          have hrow' : (rest.map fun v ↦ (List.range d).map fun c ↦ v.getD c 0 - v0.getD c 0).getD
              r.val [] = (List.range d).map fun c ↦ rest[r.val].getD c 0 - v0.getD c 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [hr_lt]), List.getElem_map]
          rw [hrow', getD_map_range_sr _ _ _ 0 j.isLt]
          have hget_r : verts.getD (r.val + 1) [] = rest[r.val] := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp [rest]
          have hget_0 : verts.getD 0 [] = v0 := by
            dsimp only [v0]
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          rw [hget_r, hget_0]
        simp only [dotProduct, huZ_cast, mul_assoc, ← Finset.mul_sum]
        have hsum0 : ∑ j : Fin d, uQ.getD j.val 0 *
            ((verts.getD (r.val + 1) []).getD j.val 0 - (verts.getD 0 []).getD j.val 0) = 0 := by
          have hcomm : ∑ j : Fin d, uQ.getD j.val 0 *
              ((verts.getD (r.val + 1) []).getD j.val 0 - (verts.getD 0 []).getD j.val 0) =
              ∑ j : Fin d, D.toMatrix ⟨r.val, hr_lt⟩ j * listToRatVec d uQ j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hrow j, mul_comm]; rfl
          rw [hcomm]
          exact h0
        rw [hsum0, mul_zero]
      have hsep := hstrict_sep uZ huZ_ne0
      set vP := optClean P uZ
      set vM := optClean P (uZ.map (-·))
      set dot0 := ratListSum ((List.range d).map fun j ↦ (uZ.getD j 0 : ℚ) * v0.getD j 0)
      set dotP := ratListSum ((List.range d).map fun j ↦ (uZ.getD j 0 : ℚ) * vP.getD j 0)
      set vNext := if decide (dotP ≠ dot0) then vP else vM
      have hdot0_eq : dot0 = (fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ listToRatVec d v0 := by
        dsimp only [dot0]; rw [ratListSum_eq_sum, sum_map_range_rat_sr]; rfl
      have hdotP_eq : dotP = (fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ listToRatVec d vP := by
        dsimp only [dotP]; rw [ratListSum_eq_sum, sum_map_range_rat_sr]; rfl
      have hvNext_ne : (fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ
          (fun j : Fin d ↦ vNext.getD j.val 0 - (verts.getD 0 []).getD j.val 0) ≠ 0 := by
        have hget0 : verts.getD 0 [] = v0 := by
          dsimp only [v0]
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [hget0]
        change (fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ
          (listToRatVec d vNext - listToRatVec d v0) ≠ 0
        rw [dotProduct_sub, sub_ne_zero]
        dsimp only [vNext]
        by_cases hneP : dotP ≠ dot0
        · simp only [decide_eq_true hneP, ↓reduceIte]; rwa [hdotP_eq, hdot0_eq] at hneP
        · simp only [decide_eq_false hneP, Bool.false_eq_true, ↓reduceIte]
          have heqP : dotP = dot0 := not_not.mp hneP
          rw [hdotP_eq, hdot0_eq] at heqP
          linarith
      refine ⟨by unfold initSimplexStep; simp [hlen], fun v hv ↦ ?_, ?_⟩
      · unfold initSimplexStep at hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hfeas_m v h1
        · simp only [List.mem_singleton] at h2; subst h2
          split_ifs
          · exact (optClean_spec_real P uZ hfeasQ hbdd).2.1
          · exact (optClean_spec_real P (uZ.map (-·)) hfeasQ hbdd).2.1
      · -- Linear independence of the `m + 1` difference vectors.
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hget_prev : ∀ r : Fin m,
            (initSimplexStep P verts).getD (r.val + 1) [] = verts.getD (r.val + 1) [] := fun r ↦ by
          unfold initSimplexStep
          rw [List.getD_append _ _ _ _ (by omega)]
        have hget_0 : (initSimplexStep P verts).getD 0 [] = verts.getD 0 [] := by
          unfold initSimplexStep
          rw [List.getD_append _ _ _ _ (by omega)]
        have hget_last : (initSimplexStep P verts).getD (m + 1) [] = vNext := by
          unfold initSimplexStep
          rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]; rfl
        have hlast_zero : g (Fin.last m) = 0 := by
          have hdot := congrArg ((fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ ·) hg
          rw [dotProduct_zero, dotProduct_sum, Fin.sum_univ_castSucc] at hdot
          have hsum_prev : ∑ r : Fin m, (fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ
              (g r.castSucc • fun j : Fin d ↦
                ((initSimplexStep P verts).getD (r.castSucc.val + 1) []).getD j.val 0 -
                  ((initSimplexStep P verts).getD 0 []).getD j.val 0) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [dotProduct_smul, smul_eq_mul]
              have hr : (fun j : Fin d ↦
                  ((initSimplexStep P verts).getD (r.castSucc.val + 1) []).getD j.val 0 -
                    ((initSimplexStep P verts).getD 0 []).getD j.val 0) =
                  fun j : Fin d ↦ (verts.getD (r.val + 1) []).getD j.val 0 -
                    (verts.getD 0 []).getD j.val 0 := by
                funext j; rw [Fin.val_castSucc, hget_prev r, hget_0]
              change _ * ((fun j : Fin d ↦ (uZ.getD j.val 0 : ℚ)) ⬝ᵥ _) = 0
              rw [hr, huZ_orth r, mul_zero]
          rw [hsum_prev, zero_add, dotProduct_smul, smul_eq_mul] at hdot
          have hlast_eq : (fun j : Fin d ↦
              ((initSimplexStep P verts).getD ((Fin.last m).val + 1) []).getD j.val 0 -
                ((initSimplexStep P verts).getD 0 []).getD j.val 0) =
              fun j : Fin d ↦ vNext.getD j.val 0 - (verts.getD 0 []).getD j.val 0 := by
            funext j; rw [Fin.val_last, hget_last, hget_0]
          rw [hlast_eq] at hdot
          exact (mul_eq_zero.mp hdot).resolve_right hvNext_ne
        have hprev_zero : ∀ r : Fin m, g r.castSucc = 0 := by
          have hsum' : ∑ r : Fin m, g r.castSucc •
              (fun j : Fin d ↦ (verts.getD (r.val + 1) []).getD j.val 0 -
                (verts.getD 0 []).getD j.val 0) = 0 := by
            rw [Fin.sum_univ_castSucc, hlast_zero, zero_smul, add_zero] at hg
            refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm.trans hg
            congr 1; funext j; rw [Fin.val_castSucc, hget_prev r, hget_0]
          exact Fintype.linearIndependent_iff.mp hli_m (fun r ↦ g r.castSucc) hsum'
        intro r
        refine Fin.lastCases hlast_zero hprev_zero r
  obtain ⟨hlen, hfeas, hli⟩ := hind d le_rfl
  refine ⟨hlen, hfeas, ?_⟩
  set M := listToRatMat d d (simplexEdgeMatList d (initSimplex P))
  intro hdet0
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  apply hc_ne
  funext r
  have hsum : ∑ cIdx : Fin d, c cIdx •
      (fun j : Fin d ↦ ((initSimplex P).getD (cIdx.val + 1) []).getD j.val 0 -
        ((initSimplex P).getD 0 []).getD j.val 0) = 0 := by
    funext j
    have hj := congrFun hc_mul j
    simp only [M, mulVec, dotProduct, simplexEdgeMat_apply, Pi.zero_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hj
  exact Fintype.linearIndependent_iff.mp hli c hsum r

end RoundingProofs

end Papers.arxiv_2409_03681
