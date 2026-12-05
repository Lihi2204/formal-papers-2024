module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Wheatman, Meghana Madhyastha, Randal
   Burns, "Masked Matrix Multiplication for Emergent Sparsity", arXiv:2402.14118,
   https://arxiv.org/abs/2402.14118. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Masked Matrix Multiplication: Core Definitions and Semantic API

Core mathematical definitions and cost-instrumented algorithm primitives for
*Masked Matrix Multiplication for Emergent Sparsity* (Brian Wheatman, Meghana Madhyastha,
and Randal Burns, `arXiv:2402.14118`, Sections 1 and 3, `main.tex:304,458-680`).

## Main definitions

- `maskMatrix`: entrywise masking `M(X)` zeroing entries where the runtime mask is `false`
  (`main.tex:304,458`).
- `nnzRow`, `nnzCol`, `nnz`: exact row, column, and total non-zero entry counts of a matrix.
- `vecSlice`, `vecNonZero`, `nnzVecRow`, `nnzVec`: vector-aligned slicing and block-vector
  non-zeroness metrics for matrix `B` (`main.tex:497-545`).
- `colIndex`, `regionVecNonZero`, `rowPattern`, `patternIndex`, `patternWeight`: pattern
  extraction mapping each region of `p` length-`v` vectors to `Cslib.BitString p` and
  `Fin (2 ^ p)` (`fig:preprocess_B`, `fig:fps`, `main.tex:515-561,634-655`).
- `foldlTimeM`, `mmmFmaCount`: cost-instrumented list fold via `Cslib.Algorithms.Lean.TimeM` and
  the exact MMM vector-FMA count formula (`main.tex:541,659-680`).
-/

public section

namespace Papers.arxiv_2402_14118

open Cslib
open Cslib.Algorithms.Lean

/-! ### Runtime Matrix Masking (Section 1, Section 3) -/

/-- Entrywise runtime masking `M(X)` of a dense matrix `X` by a Boolean mask: entries where the
mask is `true` are retained and entries where the mask is `false` are zeroed out
(`main.tex:304,458`). -/
def maskMatrix {m n : ℕ} {R : Type*} [Zero R]
    (mask : Matrix (Fin m) (Fin n) Bool) (X : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ if mask i j then X i j else 0

/-- Entry evaluation of `maskMatrix`. -/
theorem maskMatrix_apply {m n : ℕ} {R : Type*} [Zero R]
    (mask : Matrix (Fin m) (Fin n) Bool) (X : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    maskMatrix mask X i j = if mask i j then X i j else 0 := by
  rfl

/-- Masked-out entries (`mask i j = false`) evaluate to zero. -/
theorem maskMatrix_eq_zero_of_false {m n : ℕ} {R : Type*} [Zero R]
    {mask : Matrix (Fin m) (Fin n) Bool} {X : Matrix (Fin m) (Fin n) R}
    {i : Fin m} {j : Fin n} (h : mask i j = false) :
    maskMatrix mask X i j = 0 := by
  simp [maskMatrix_apply, h]

/-- Retained entries (`mask i j = true`) agree with the underlying dense matrix. -/
theorem maskMatrix_eq_self_of_true {m n : ℕ} {R : Type*} [Zero R]
    {mask : Matrix (Fin m) (Fin n) Bool} {X : Matrix (Fin m) (Fin n) R}
    {i : Fin m} {j : Fin n} (h : mask i j = true) :
    maskMatrix mask X i j = X i j := by
  simp [maskMatrix_apply, h]

/-- Applying the same runtime mask twice is idempotent. -/
theorem maskMatrix_idempotent {m n : ℕ} {R : Type*} [Zero R]
    (mask : Matrix (Fin m) (Fin n) Bool) (X : Matrix (Fin m) (Fin n) R) :
    maskMatrix mask (maskMatrix mask X) = maskMatrix mask X := by
  ext i j
  cases h : mask i j <;> simp [maskMatrix_apply, h]

/-- An all-`true` mask acts as the identity on dense matrices. -/
theorem maskMatrix_all_true {m n : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin m) (Fin n) R) :
    maskMatrix (Matrix.of fun _ _ ↦ true) X = X := by
  ext i j
  simp [maskMatrix_apply]

/-! ### Non-Zero Entry Counts -/

/-- Number of non-zero entries in row `i` of matrix `A`. -/
def nnzRow {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ A i j ≠ 0).card

/-- Number of non-zero entries in column `j` of matrix `A`. -/
def nnzCol {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).card

/-- Total number of non-zero entries in matrix `A`. -/
def nnz {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R] (A : Matrix (Fin m) (Fin k) R) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin k ↦ A p.1 p.2 ≠ 0).card

/-- Express `nnzRow` as a sum of `0`/`1` indicators. -/
theorem nnzRow_eq_sum {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    nnzRow A i = ∑ j : Fin k, if A i j ≠ 0 then 1 else 0 := by
  rw [nnzRow, Finset.card_filter]

/-- Express `nnzCol` as a sum of `0`/`1` indicators. -/
theorem nnzCol_eq_sum {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (j : Fin k) :
    nnzCol A j = ∑ i : Fin m, if A i j ≠ 0 then 1 else 0 := by
  rw [nnzCol, Finset.card_filter]

/-- Total non-zeros equal the sum of row non-zero counts. -/
theorem nnz_eq_sum_nnzRow {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) :
    nnz A = ∑ i : Fin m, nnzRow A i := by
  rw [nnz, Finset.card_filter]
  simp only [nnzRow_eq_sum]
  exact Fintype.sum_prod_type fun p : Fin m × Fin k ↦ if A p.1 p.2 ≠ 0 then 1 else 0

/-- Total non-zeros equal the sum of column non-zero counts. -/
theorem nnz_eq_sum_nnzCol {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) :
    nnz A = ∑ j : Fin k, nnzCol A j := by
  rw [nnz_eq_sum_nnzRow]
  simp only [nnzRow_eq_sum, nnzCol_eq_sum]
  exact Finset.sum_comm

/-- Each row has at most `k` non-zero entries. -/
theorem nnzRow_le {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    nnzRow A i ≤ k := by
  simpa [nnzRow] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun j ↦ A i j ≠ 0)

/-- Cardinality characterization of `nnzRow`. -/
theorem nnzRow_eq_card {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    nnzRow A i = (Finset.univ.filter fun j : Fin k ↦ A i j ≠ 0).card := by
  rfl

/-- Row `i` has `nnzRow A i = k` iff every entry in row `i` is non-zero. -/
theorem nnzRow_eq_cols_iff {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    nnzRow A i = k ↔ ∀ j : Fin k, A i j ≠ 0 := by
  rw [nnzRow]
  constructor
  · intro hCard j
    have hEq : (Finset.univ.filter fun j' : Fin k ↦ A i j' ≠ 0) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hCard])
    have hj : j ∈ Finset.univ.filter fun j' : Fin k ↦ A i j' ≠ 0 := hEq.symm ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · intro hAll
    have hEq : (Finset.univ.filter fun j' : Fin k ↦ A i j' ≠ 0) = Finset.univ := by
      ext j
      simp [hAll j]
    simp [hEq]

/-- Each column has at most `m` non-zero entries. -/
theorem nnzCol_le {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (j : Fin k) :
    nnzCol A j ≤ m := by
  simpa [nnzCol] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i ↦ A i j ≠ 0)

/-- A matrix of dimensions `m × k` has at most `m * k` non-zero entries. -/
theorem nnz_le {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) :
    nnz A ≤ m * k := by
  calc
    nnz A = ∑ i : Fin m, nnzRow A i := nnz_eq_sum_nnzRow A
    _ ≤ ∑ _ : Fin m, k := Finset.sum_le_sum fun i _ ↦ nnzRow_le A i
    _ = m * k := by simp

/-- The zero matrix has zero non-zero entries. -/
@[simp]
theorem nnz_zero {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R] :
    nnz (0 : Matrix (Fin m) (Fin k) R) = 0 := by
  simp [nnz]

/-- Masking a matrix never increases its non-zero entry count. -/
theorem nnz_maskMatrix_le {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (mask : Matrix (Fin m) (Fin k) Bool) (X : Matrix (Fin m) (Fin k) R) :
    nnz (maskMatrix mask X) ≤ nnz X := by
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskMatrix_apply] at hp ⊢
  cases h : mask p.1 p.2
  · simp [h] at hp
  · simpa [h] using hp

/-! ### Vector Slicing and Block-Vector Sparsity in `B` -/

/-- The `q`-th length-`v` vector slice of row `row` in matrix `B`. -/
def vecSlice {k nVec v : ℕ} {R : Type*}
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) (q : Fin nVec) : Fin v → R :=
  fun l ↦ B row (finProdFinEquiv (q, l))

/-- Entry evaluation of `vecSlice`. -/
theorem vecSlice_apply {k nVec v : ℕ} {R : Type*}
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) (q : Fin nVec) (l : Fin v) :
    vecSlice B row q l = B row (finProdFinEquiv (q, l)) := by
  rfl

/-- Boolean indicator testing whether the `q`-th length-`v` vector of row `row` in `B` contains at
least one non-zero entry (`main.tex:518,545`). -/
def vecNonZero {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) (q : Fin nVec) : Bool :=
  decide (∃ l : Fin v, B row (finProdFinEquiv (q, l)) ≠ 0)

/-- Characterization of `vecNonZero B row q = true`. -/
theorem vecNonZero_eq_true_iff {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) (q : Fin nVec) :
    vecNonZero B row q = true ↔ ∃ l : Fin v, B row (finProdFinEquiv (q, l)) ≠ 0 := by
  simp [vecNonZero]

/-- Characterization of `vecNonZero B row q = false`. -/
theorem vecNonZero_eq_false_iff {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) (q : Fin nVec) :
    vecNonZero B row q = false ↔ ∀ l : Fin v, B row (finProdFinEquiv (q, l)) = 0 := by
  simp [vecNonZero]

/-- Every lane in a vector slice with `vecNonZero = false` vanishes. -/
theorem entry_eq_zero_of_vecNonZero_false {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {B : Matrix (Fin k) (Fin (nVec * v)) R} {row : Fin k} {q : Fin nVec}
    (h : vecNonZero B row q = false) (l : Fin v) :
    B row (finProdFinEquiv (q, l)) = 0 :=
  (vecNonZero_eq_false_iff B row q).mp h l

/-- Congruence lemma for `vecNonZero` when two vector slices have identical entries. -/
theorem vecNonZero_congr {k₁ k₂ nVec₁ nVec₂ v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {B₁ : Matrix (Fin k₁) (Fin (nVec₁ * v)) R} {B₂ : Matrix (Fin k₂) (Fin (nVec₂ * v)) R}
    {row₁ : Fin k₁} {row₂ : Fin k₂} {q₁ : Fin nVec₁} {q₂ : Fin nVec₂}
    (h : ∀ l : Fin v, B₁ row₁ (finProdFinEquiv (q₁, l)) = B₂ row₂ (finProdFinEquiv (q₂, l))) :
    vecNonZero B₁ row₁ q₁ = vecNonZero B₂ row₂ q₂ := by
  simp only [vecNonZero]
  simp_rw [h]

/-- Number of non-zero length-`v` vectors in row `row` of `B`. -/
def nnzVecRow {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) : ℕ :=
  (Finset.univ.filter fun q : Fin nVec ↦ vecNonZero B row q = true).card

/-- Total number of non-zero length-`v` vectors across all rows of `B`. -/
def nnzVec {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) : ℕ :=
  ∑ row : Fin k, nnzVecRow B row

/-- Row-sum formula for `nnzVec`. -/
theorem nnzVec_eq_sum {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    nnzVec B = ∑ row : Fin k, nnzVecRow B row := by
  rfl

/-- Express `nnzVecRow` as a sum of `0`/`1` indicators. -/
theorem nnzVecRow_eq_sum {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) :
    nnzVecRow B row = ∑ q : Fin nVec, if vecNonZero B row q = true then 1 else 0 := by
  rw [nnzVecRow, Finset.card_filter]

/-- Each row of `B` has at most `nVec` non-zero vectors. -/
theorem nnzVecRow_le {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) (row : Fin k) :
    nnzVecRow B row ≤ nVec := by
  simpa [nnzVecRow] using
    Finset.card_filter_le (Finset.univ : Finset (Fin nVec)) (fun q ↦ vecNonZero B row q = true)

/-- Matrix `B` has at most `k * nVec` non-zero vectors in total. -/
theorem nnzVec_le {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    nnzVec B ≤ k * nVec := by
  calc
    nnzVec B = ∑ row : Fin k, nnzVecRow B row := rfl
    _ ≤ ∑ _ : Fin k, nVec := Finset.sum_le_sum fun row _ ↦ nnzVecRow_le B row
    _ = k * nVec := by simp

/-- The zero matrix has zero non-zero vectors. -/
@[simp]
theorem nnzVec_zero {k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R] :
    nnzVec (0 : Matrix (Fin k) (Fin (nVec * v)) R) = 0 := by
  simp [nnzVec, nnzVecRow, vecNonZero]

/-! ### Pattern Decomposition, Code Table, and Preprocessing of `B` -/

/-- Canonical column index for region `reg : Fin r`, vector bit `b : Fin p`, and lane
`l : Fin v` inside a row of length `r * (p * v)`. -/
def colIndex {r p v : ℕ} (reg : Fin r) (b : Fin p) (l : Fin v) : Fin (r * (p * v)) :=
  finProdFinEquiv (reg, finProdFinEquiv (b, l))

/-- Coordinate decomposition of `colIndex`. -/
theorem colIndex_eq {r p v : ℕ} (reg : Fin r) (b : Fin p) (l : Fin v) :
    colIndex reg b l = finProdFinEquiv (reg, finProdFinEquiv (b, l)) := by
  rfl

/-- Natural-number offset of `colIndex reg b l`. -/
theorem colIndex_val {r p v : ℕ} (reg : Fin r) (b : Fin p) (l : Fin v) :
    (colIndex reg b l : ℕ) = reg.val * (p * v) + (b.val * v + l.val) := by
  simp [colIndex]
  ring

/-- Canonical reindexing equating `(r * p) * v` columns with `r * (p * v)` columns. -/
def regionColCast (r p v : ℕ) : Fin ((r * p) * v) ≃ Fin (r * (p * v)) :=
  finCongr (Nat.mul_assoc r p v)

/-- `regionColCast` preserves natural-number index values. -/
theorem regionColCast_val (r p v : ℕ) (j : Fin ((r * p) * v)) :
    (regionColCast r p v j : ℕ) = (j : ℕ) := by
  simp [regionColCast]

/-- `regionColCast` maps flat `(reg, b, l)` coordinates to `colIndex reg b l`. -/
theorem regionColCast_finProd {r p v : ℕ} (reg : Fin r) (b : Fin p) (l : Fin v) :
    regionColCast r p v (finProdFinEquiv (finProdFinEquiv (reg, b), l)) =
      colIndex reg b l := by
  ext
  simp [regionColCast, colIndex]
  ring

/-- Reindex a matrix with `r * (p * v)` columns to `(r * p) * v` vector-sliced columns. -/
def asVecMatrix {k r p v : ℕ} {R : Type*}
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    Matrix (Fin k) (Fin ((r * p) * v)) R :=
  B.submatrix id (regionColCast r p v)

/-- Entry evaluation of `asVecMatrix`. -/
theorem asVecMatrix_apply {k r p v : ℕ} {R : Type*}
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (j : Fin ((r * p) * v)) :
    asVecMatrix B row j = B row (regionColCast r p v j) := by
  rfl

/-- Boolean indicator testing whether vector `b` in region `reg` of row `row` of `B` is non-zero. -/
def regionVecNonZero {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) (b : Fin p) : Bool :=
  decide (∃ l : Fin v, B row (colIndex reg b l) ≠ 0)

/-- `regionVecNonZero` agrees with `vecNonZero` on the reindexed matrix `asVecMatrix B`. -/
theorem regionVecNonZero_eq_vecNonZero {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) (b : Fin p) :
    regionVecNonZero B row reg b =
      vecNonZero (asVecMatrix B) row (finProdFinEquiv (reg, b)) := by
  simp only [regionVecNonZero, vecNonZero, asVecMatrix_apply, regionColCast_finProd]

/-- Extract the length-`p` sparsity bit-pattern (`Cslib.BitString p`) of region `reg` in row `row`
of matrix `B`: bit `b` is `true` iff vector `b` has at least one non-zero entry
(`fig:preprocess_B`, `main.tex:518,545`). -/
def rowPattern {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r) : BitString p :=
  fun b ↦ regionVecNonZero B row reg b

/-- Entry evaluation of `rowPattern`. -/
theorem rowPattern_apply {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r) (b : Fin p) :
    rowPattern B row reg b = regionVecNonZero B row reg b := by
  rfl

/-- Zero entries whenever the corresponding pattern bit is `false`. -/
theorem entry_eq_zero_of_rowPattern_false {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {B : Matrix (Fin k) (Fin (r * (p * v))) R} {row : Fin k} {reg : Fin r} {b : Fin p}
    (h : rowPattern B row reg b = false) (l : Fin v) :
    B row (colIndex reg b l) = 0 := by
  have h' : regionVecNonZero B row reg b = false := h
  simp only [regionVecNonZero, decide_eq_false_iff_not, not_exists, not_not] at h'
  exact h' l

/-- Integer lookup index in `Fin (2 ^ p)` corresponding to `rowPattern B row reg`, via
`Cslib.BitString.equivFin`. -/
def patternIndex {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r) : Fin (2 ^ p) :=
  BitString.equivFin p (rowPattern B row reg)

/-- Decoding `patternIndex B row reg` via `(BitString.equivFin p).symm` recovers
`rowPattern B row reg`. -/
@[simp]
theorem equivFin_symm_patternIndex {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r) :
    (BitString.equivFin p).symm (patternIndex B row reg) = rowPattern B row reg := by
  simp [patternIndex]

/-- Hamming weight (number of active non-zero vectors) of a length-`p` pattern. -/
def patternWeight {p : ℕ} (pat : BitString p) : ℕ :=
  (Finset.univ.filter fun b : Fin p ↦ pat b = true).card

/-- Cardinality characterization of `patternWeight`. -/
theorem patternWeight_eq_card {p : ℕ} (pat : BitString p) :
    patternWeight pat = (Finset.univ.filter fun b : Fin p ↦ pat b = true).card := by
  rfl

/-- Express `patternWeight` as a sum of `0`/`1` indicators. -/
theorem patternWeight_eq_sum {p : ℕ} (pat : BitString p) :
    patternWeight pat = ∑ b : Fin p, if pat b = true then 1 else 0 := by
  rw [patternWeight, Finset.card_filter]

/-- The weight of any length-`p` pattern is at most `p`. -/
theorem patternWeight_le {p : ℕ} (pat : BitString p) : patternWeight pat ≤ p := by
  simpa [patternWeight] using
    Finset.card_filter_le (Finset.univ : Finset (Fin p)) (fun b ↦ pat b = true)

/-- The all-zero pattern has weight `0`. -/
@[simp]
theorem patternWeight_zero {p : ℕ} : patternWeight (fun _ : Fin p ↦ false) = 0 := by
  simp [patternWeight]

/-- The all-one pattern has weight `p`. -/
@[simp]
theorem patternWeight_all_true {p : ℕ} : patternWeight (fun _ : Fin p ↦ true) = p := by
  simp [patternWeight]

/-- The number of distinct length-`p` patterns in the compile-time code table is `2 ^ p`
(`main.tex:561`), directly from `Cslib.BitString.card`. -/
theorem patternTableCard (p : ℕ) : Fintype.card (BitString p) = 2 ^ p :=
  BitString.card

/-- For the paper's default pattern size `p = 8`, the code table contains `256` patterns
(`main.tex:561`). -/
theorem patternTableCard_eight : Fintype.card (BitString 8) = 256 := by
  rw [patternTableCard]
  decide

/-- Sum of pattern weights across all regions in row `row` of `B` equals `nnzVecRow` of
`asVecMatrix B`. -/
theorem sum_patternWeight_eq_nnzVecRow {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) :
    ∑ reg : Fin r, patternWeight (rowPattern B row reg) =
      nnzVecRow (asVecMatrix B) row := by
  simp only [patternWeight_eq_sum, rowPattern_apply, regionVecNonZero_eq_vecNonZero,
    nnzVecRow_eq_sum]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finProdFinEquiv (m := r) (n := p)) _ _ (fun _ ↦ rfl)

/-! ### Cost-Instrumented Fold and Exact MMM FMA Count -/

/-- Cost-instrumented fold over a list in `Cslib.Algorithms.Lean.TimeM`. -/
def foldlTimeM {α β : Type*} (f : α → β → TimeM ℕ α) : α → List β → TimeM ℕ α
  | acc, [] => pure acc
  | acc, x :: xs => do
      let acc' ← f acc x
      foldlTimeM f acc' xs

/-- Evaluation of `foldlTimeM` on empty list. -/
@[simp]
theorem foldlTimeM_nil {α β : Type*} (f : α → β → TimeM ℕ α) (acc : α) :
    foldlTimeM f acc [] = pure acc := by
  rfl

/-- Expansion of `foldlTimeM` on cons. -/
@[simp]
theorem foldlTimeM_cons {α β : Type*} (f : α → β → TimeM ℕ α) (acc : α) (x : β) (xs : List β) :
    foldlTimeM f acc (x :: xs) = (f acc x >>= fun acc' ↦ foldlTimeM f acc' xs) := by
  rfl

/-- Return value of `foldlTimeM` is the pure `List.foldl` of `.ret`. -/
theorem foldlTimeM_ret {α β : Type*} (f : α → β → TimeM ℕ α) (acc : α) (xs : List β) :
    (foldlTimeM f acc xs).ret = xs.foldl (fun a b ↦ (f a b).ret) acc := by
  induction xs generalizing acc with
  | nil => simp [TimeM.ret_pure]
  | cons x xs ih =>
      simp only [foldlTimeM_cons, TimeM.ret_bind, List.foldl_cons]
      exact ih (f acc x).ret

/-- When each step's cost depends only on the list element, total time of `foldlTimeM` is the sum
of step costs. -/
theorem foldlTimeM_time_of_indep {α β : Type*} (f : α → β → TimeM ℕ α) (cost : β → ℕ)
    (hcost : ∀ a x, (f a x).time = cost x) (acc : α) (xs : List β) :
    (foldlTimeM f acc xs).time = (xs.map cost).sum := by
  induction xs generalizing acc with
  | nil => simp [TimeM.time_pure]
  | cons x xs ih =>
      simp only [foldlTimeM_cons, TimeM.time_bind, List.map_cons, List.sum_cons]
      rw [hcost, ih]

/-- Exact vector-FMA count of MMM on matrices `A` and `B`: for each column `row` of `A` and
corresponding row `row` of `B`, multiplies the non-zero count in column `row` of `A` by the
non-zero vector count in row `row` of `B`. -/
def mmmFmaCount {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) : ℕ :=
  ∑ row : Fin k, nnzCol A row * nnzVecRow B row

/-- Column-sum formula for `mmmFmaCount`. -/
theorem mmmFmaCount_eq_sum_cols {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    mmmFmaCount A B = ∑ row : Fin k, nnzCol A row * nnzVecRow B row := by
  rfl

/-- Alternative double-sum formula for `mmmFmaCount` matching the `(i, row)` loop structure of
`fig:MMM`. -/
theorem mmmFmaCount_eq_sum_rows {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    mmmFmaCount A B =
      ∑ i : Fin m, ∑ row : Fin k, if A i row = 0 then 0 else nnzVecRow B row := by
  rw [mmmFmaCount, Finset.sum_comm]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  rw [nnzCol_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : A i row = 0 <;> simp [h]

end Papers.arxiv_2402_14118
