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
public import Papers.arxiv_2402_14118.Background
public import Papers.arxiv_2402_14118.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Masked Matrix Multiplication: Correctness, Code Generation, and Blocked Sparse Rows

Full correctness and operation-count proofs for Section 3 of
*Masked Matrix Multiplication for Emergent Sparsity* (`arXiv:2402.14118`, `main.tex:452-699`).

## Main definitions

- `patternKernel`, `codeTable`, `preprocessB`, `mmmRowStepM`, `mmmWithFpsM`, `mmmM`: compile-time
  pattern code table, single-pass `B` preprocessing (`fig:fps`), and MMM execution (`fig:MMM`).
- `mmmCallCountM`: indirect function-pointer dispatch counter for `fig:MMM`.
- `VecInstr`, `VecRegState`, `execVecCode`, `compilePatternCode`: straight-line branchless
  vector-register ISA modeling `fig:row_code` (`main.tex:576-612`).
- `BlockedSparseRow`, `IsBSROf`, `preprocessBSR`, `mmmBSRM`: memory-aligned blocked sparse row
  preprocessing of `A` and branch-reduced BSR-MMM (`fig:block_csr`, `main.tex:686-699`).
- `literalFpsPattern`: verbatim bit-shift model of `fig:fps` (`main.tex:642-649`) for formalization
  notes.

## Main results

- `patternKernel_ret_of_rowPattern`, `patternKernel_time`: exactness and Hamming-weight FMA count
  of each compile-time pattern kernel.
- `mmmM_ret`, `mmmM_ret_zero`, `mmmM_masked_ret`, `mmmM_time`: end-to-end correctness `C + A * B`
  and exact vector-FMA count `mmmFmaCount A (asVecMatrix B)`.
- `mmmM_time_independent_of_patternSize`: invariance of vector-FMA count with respect to pattern
  width `p`.
- `mmmCallCountM_time`: exact indirect function-pointer call count `nnz A * r`.
- `recursiveMM_mmm_ret`: correctness of recursive 4-quadrant blocking with MMM at the base leaves.
- `compilePatternCode_length`, `execVecCode_compilePatternCode`, `execVecCode_rowPattern_correct`:
  instruction count `3 * patternWeight pat + 1` (0 branches) and exact equivalence between
  straight-line vector-register execution and `patternKernel`.
- `preprocessBSR_isBSROf`, `bsr_full_row_iff`, `mmmBSRM_ret`, `mmmBSRM_time`: exactness, full-row
  shortcut, and FMA count of BSR-MMM.
- `literalFpsPattern_out_of_bounds`, `invertedPolarity_fails_correctness`: formalization-note
  theorems documenting the off-by-one shift and zero/non-zero bit polarity in `fig:fps`.
-/

public section

namespace Papers.arxiv_2402_14118

open Cslib
open Cslib.Algorithms.Lean

/-! ### Pattern Kernels, Code Table, and Preprocessing of `B` -/

/-- Apply one vectorized fused multiply-add (`C[reg, b, :] += a * B[reg, b, :]`) to vector `b`
within a region slice of length `p * v`. -/
def applyVecFMA {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bReg cReg : Fin (p * v) → R) (b : Fin p) : Fin (p * v) → R :=
  fun off ↦
    if (finProdFinEquiv.symm off).1 = b then
      cReg off + a * bReg off
    else
      cReg off

/-- Entry evaluation of `applyVecFMA` at coordinates `(b', l)`. -/
theorem applyVecFMA_apply {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bReg cReg : Fin (p * v) → R) (b b' : Fin p) (l : Fin v) :
    applyVecFMA a bReg cReg b (finProdFinEquiv (b', l)) =
      if b' = b then
        cReg (finProdFinEquiv (b', l)) + a * bReg (finProdFinEquiv (b', l))
      else
        cReg (finProdFinEquiv (b', l)) := by
  unfold applyVecFMA
  rw [Equiv.symm_apply_apply]

/-- Compile-time specialized pattern kernel (`fig:row_code`, `main.tex:557-612`): executes vector
FMA only on vector positions `b : Fin p` where `pat b = true`, ticking `1` vector FMA per active
bit and skipping zero vectors with no branches at runtime. -/
def patternKernel {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (pat : BitString p) (a : R) (bReg cReg : Fin (p * v) → R) :
    TimeM ℕ (Fin (p * v) → R) :=
  foldlTimeM
    (fun acc b ↦
      if pat b = true then do
        TimeM.tick 1
        pure (applyVecFMA a bReg acc b)
      else
        pure acc)
    cReg (List.finRange p)

/-- Compile-time function pointer table (`function_pointer_table`, `fig:fps`, `main.tex:559,651`)
indexed by `Fin (2 ^ p)` via `Cslib.BitString.equivFin`. -/
def codeTable {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (idx : Fin (2 ^ p)) (a : R) (bReg cReg : Fin (p * v) → R) :
    TimeM ℕ (Fin (p * v) → R) :=
  patternKernel ((BitString.equivFin p).symm idx) a bReg cReg

/-- Looking up `patternIndex B row reg` in `codeTable` recovers `patternKernel` for
`rowPattern B row reg`. -/
theorem codeTable_patternIndex {k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r)
    (a : R) (bReg cReg : Fin (p * v) → R) :
    codeTable (p := p) (v := v) (patternIndex B row reg) a bReg cReg =
      patternKernel (rowPattern B row reg) a bReg cReg := by
  simp [codeTable]

/-- Inner vector comparison loop of `fig:fps` (`main.tex:647`): scans the `v` lanes of vector `b`
in region `reg` of row `row` of `B`, ticking `1` per entry comparison. -/
private def vecNonZeroM {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) (b : Fin p) : TimeM ℕ Bool :=
  foldlTimeM
    (fun acc l ↦ do
      TimeM.tick 1
      pure (acc || decide (B row (colIndex reg b l) ≠ 0)))
    false (List.finRange v)

private theorem vecNonZeroM_foldl_ret {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) (b : Fin p) (init : Bool) (xs : List (Fin v)) :
    xs.foldl (fun acc l ↦ acc || decide (B row (colIndex reg b l) ≠ 0)) init =
      (init || decide (∃ l ∈ xs, B row (colIndex reg b l) ≠ 0)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
      rw [ih]
      cases init <;> by_cases hx : B row (colIndex reg b x) ≠ 0 <;> simp [hx]

private theorem vecNonZeroM_ret {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) (b : Fin p) :
    (vecNonZeroM B row reg b).ret = regionVecNonZero B row reg b := by
  unfold vecNonZeroM
  rw [foldlTimeM_ret]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [vecNonZeroM_foldl_ret, Bool.false_or, regionVecNonZero_eq_vecNonZero, Bool.eq_iff_iff]
  rw [decide_eq_true_iff, vecNonZero_eq_true_iff]
  simp only [List.mem_finRange, true_and, asVecMatrix_apply, regionColCast_finProd]

private theorem vecNonZeroM_time {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) (b : Fin p) :
    (vecNonZeroM B row reg b).time = v := by
  unfold vecNonZeroM
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ 1) (fun _ _ ↦ by simp)]
  simp

/-- Region pattern extraction loop of `fig:fps` (`main.tex:642-651`): checks each of the `p`
vectors in region `reg` of row `row` and looks up the resulting pattern index in `Fin (2 ^ p)`. -/
private def rowPatternM {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) : TimeM ℕ (Fin (2 ^ p)) := do
  let pat ← foldlTimeM
    (fun pat b ↦ do
      let nz ← vecNonZeroM B row reg b
      pure (fun b' ↦ if b' = b then nz else pat b'))
    (fun _ ↦ false) (List.finRange p)
  pure (BitString.equivFin p pat)

private theorem rowPatternM_foldl_ret {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) (xs : List (Fin p)) (init : BitString p) (b' : Fin p) :
    xs.foldl (fun pat b c ↦ if c = b then (vecNonZeroM B row reg b).ret else pat c) init b' =
      if b' ∈ xs then (vecNonZeroM B row reg b').ret else init b' := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hmem : b' ∈ xs
      · simp [hmem]
      · by_cases hEq : b' = x
        · simp [hEq]
        · simp [hmem, hEq]

private theorem rowPatternM_ret {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) :
    (rowPatternM B row reg).ret = patternIndex B row reg := by
  unfold rowPatternM
  rw [TimeM.ret_bind, foldlTimeM_ret, TimeM.ret_pure]
  apply (BitString.equivFin p).symm.injective
  rw [Equiv.symm_apply_apply, equivFin_symm_patternIndex]
  funext b'
  have h := rowPatternM_foldl_ret B row reg (List.finRange p) (fun _ ↦ false) b'
  simpa [List.mem_finRange, vecNonZeroM_ret, rowPattern_apply] using h

private theorem rowPatternM_time {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (row : Fin k) (reg : Fin r) :
    (rowPatternM B row reg).time = p * v := by
  unfold rowPatternM
  rw [TimeM.time_bind, TimeM.time_pure, add_zero]
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ v) (fun _ b ↦ by simp [vecNonZeroM_time])]
  simp

/-- Single-pass preprocessing of `B` (`fig:fps`, `main.tex:617-655`): scans all `k * (r * (p * v))`
entries of `B` sequentially across `(row, reg, b, l)` and stores the flat row-major array of
pattern indices `fps : Fin (k * r) → Fin (2 ^ p)`. -/
def preprocessB {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    TimeM ℕ (Fin (k * r) → Fin (2 ^ p)) :=
  foldlTimeM
    (fun fpsRow row ↦
      foldlTimeM
        (fun fpsReg reg ↦ do
          let idx ← rowPatternM B row reg
          let pos := finProdFinEquiv (row, reg)
          pure (fun i ↦ if i = pos then idx else fpsReg i))
        fpsRow (List.finRange r))
    (fun _ ↦ 0) (List.finRange k)

private theorem preprocessB_inner_foldl_ret {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k)
    (xs : List (Fin r)) (init : Fin (k * r) → Fin (2 ^ p)) (pos : Fin (k * r)) :
    xs.foldl
      (fun fpsReg reg i ↦
        if i = finProdFinEquiv (row, reg) then (rowPatternM B row reg).ret else fpsReg i)
      init pos =
      let coords := finProdFinEquiv.symm pos
      if coords.1 = row ∧ coords.2 ∈ xs then patternIndex B row coords.2 else init pos := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih]
      dsimp only
      by_cases hPos : pos = finProdFinEquiv (row, x)
      · subst hPos
        have hSymm : finProdFinEquiv.symm (finProdFinEquiv (row, x)) = (row, x) :=
          Equiv.symm_apply_apply _ _
        by_cases hmem : x ∈ xs
        · simp [hSymm, hmem]
        · simp [hSymm, hmem, rowPatternM_ret]
      · have hPairNe : ¬ ((finProdFinEquiv.symm pos).1 = row ∧
            (finProdFinEquiv.symm pos).2 = x) := by
          rintro ⟨h1, h2⟩
          exact hPos ((finProdFinEquiv.symm_apply_eq).mp (Prod.ext h1 h2))
        have hMem : ((finProdFinEquiv.symm pos).1 = row ∧
            (finProdFinEquiv.symm pos).2 ∈ x :: xs) ↔
            ((finProdFinEquiv.symm pos).1 = row ∧
            (finProdFinEquiv.symm pos).2 ∈ xs) := by
          simp only [List.mem_cons]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left (fun hx ↦ hPairNe ⟨h1, hx⟩)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
        simp only [hPos, hMem, ↓reduceIte]

private theorem preprocessB_outer_foldl_ret {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (xs : List (Fin k)) (init : Fin (k * r) → Fin (2 ^ p)) (row : Fin k) (reg : Fin r) :
    xs.foldl
      (fun fpsRow row' ↦
        (foldlTimeM
          (fun fpsReg reg' ↦ do
            let idx ← rowPatternM B row' reg'
            let pos := finProdFinEquiv (row', reg')
            pure (fun i ↦ if i = pos then idx else fpsReg i))
          fpsRow (List.finRange r)).ret)
      init (finProdFinEquiv (row, reg)) =
      if row ∈ xs then patternIndex B row reg else init (finProdFinEquiv (row, reg)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hmem : row ∈ xs
      · simp [hmem]
      · rw [foldlTimeM_ret]
        have hIn := preprocessB_inner_foldl_ret B x (List.finRange r) init
          (finProdFinEquiv (row, reg))
        simp only [TimeM.ret_bind, TimeM.ret_pure] at hIn ⊢
        rw [hIn]
        simp only [Equiv.symm_apply_apply, List.mem_finRange, and_true]
        by_cases hEq : row = x
        · simp [hEq]
        · simp [hmem, hEq]

/-- Return value of `preprocessB` at flat index `finProdFinEquiv (row, reg)`. -/
@[simp]
theorem preprocessB_ret_apply {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r) :
    (preprocessB B).ret (finProdFinEquiv (row, reg)) = patternIndex B row reg := by
  unfold preprocessB
  rw [foldlTimeM_ret]
  have h := preprocessB_outer_foldl_ret B (List.finRange k) (fun _ ↦ 0) row reg
  simpa [List.mem_finRange] using h

/-- Preprocessing `B` scans each entry once: exact entry-comparison cost `k * (r * (p * v))`. -/
@[simp]
theorem preprocessB_time {k r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (preprocessB B).time = k * (r * (p * v)) := by
  unfold preprocessB
  have hRow : ∀ (fpsRow : Fin (k * r) → Fin (2 ^ p)) (row : Fin k),
      (foldlTimeM
        (fun fpsReg reg ↦ do
          let idx ← rowPatternM B row reg
          let pos := finProdFinEquiv (row, reg)
          pure (fun i ↦ if i = pos then idx else fpsReg i))
        fpsRow (List.finRange r)).time = r * (p * v) := by
    intro fpsRow row
    rw [foldlTimeM_time_of_indep _ (fun _ ↦ p * v) (fun _ reg ↦ by simp [rowPatternM_time])]
    simp
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ r * (p * v)) hRow]
  simp

/-- Extract region `reg` of row `row` as a length-`p * v` slice. -/
def rowRegion {k r p v : ℕ} {R : Type*}
    (M : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r) :
    Fin (p * v) → R :=
  fun off ↦ M row (finProdFinEquiv (reg, off))

/-- Entry evaluation of `rowRegion`. -/
theorem rowRegion_apply {k r p v : ℕ} {R : Type*}
    (M : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r) (off : Fin (p * v)) :
    rowRegion M row reg off = M row (finProdFinEquiv (reg, off)) := by
  rfl

/-- Replace region `reg` of row `i` in `C` with `newReg`. -/
def updateRowRegion {m r p v : ℕ} {R : Type*}
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (i : Fin m) (reg : Fin r) (newReg : Fin (p * v) → R) :
    Matrix (Fin m) (Fin (r * (p * v))) R :=
  Matrix.of fun i' j ↦
    if i' = i ∧ (finProdFinEquiv.symm j).1 = reg then
      newReg (finProdFinEquiv.symm j).2
    else
      C i' j

/-- Entry evaluation of `updateRowRegion` at `(i', finProdFinEquiv (reg', off))`. -/
theorem updateRowRegion_apply {m r p v : ℕ} {R : Type*}
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (i i' : Fin m) (reg reg' : Fin r) (off : Fin (p * v)) (newReg : Fin (p * v) → R) :
    updateRowRegion C i reg newReg i' (finProdFinEquiv (reg', off)) =
      if i' = i ∧ reg' = reg then newReg off else C i' (finProdFinEquiv (reg', off)) := by
  change (if i' = i ∧ (finProdFinEquiv.symm (finProdFinEquiv (reg', off))).1 = reg then
      newReg (finProdFinEquiv.symm (finProdFinEquiv (reg', off))).2
    else C i' (finProdFinEquiv (reg', off))) = _
  rw [Equiv.symm_apply_apply]

/-- Update row `i` of `C` using scalar `a = A[i, row]` and all `r` regions of row `row` of `B`,
dispatching each region through the preprocessed function-pointer array `fps`
(`fig:MMM`, `main.tex:673-675`). -/
def mmmRowStepM {m k r p v : ℕ} {R : Type*} [Add R] [Mul R]
    (fps : Fin (k * r) → Fin (2 ^ p)) (B : Matrix (Fin k) (Fin (r * (p * v))) R)
    (i : Fin m) (row : Fin k) (a : R)
    (C : Matrix (Fin m) (Fin (r * (p * v))) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (r * (p * v))) R) :=
  foldlTimeM
    (fun acc reg ↦ do
      let idx := fps (finProdFinEquiv (row, reg))
      let newReg ← codeTable (p := p) (v := v) idx a (rowRegion B row reg) (rowRegion acc i reg)
      pure (updateRowRegion acc i reg newReg))
    C (List.finRange r)

/-- Masked Matrix Multiplication (`fig:MMM`, `main.tex:659-680`): given preprocessed `fps`, skips
zero entries `A[i, row] = 0` in the middle loop and dispatches non-zero rows through `codeTable`.
The `TimeM ℕ` cost records the exact number of executed vector FMAs. -/
def mmmWithFpsM {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (fps : Fin (k * r) → Fin (2 ^ p))
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (r * (p * v))) R) :=
  foldlTimeM
    (fun accI i ↦
      foldlTimeM
        (fun accK row ↦
          if A i row = 0 then
            pure accK
          else
            mmmRowStepM fps B i row (A i row) accK)
        accI (List.finRange k))
    C (List.finRange m)

/-- End-to-end Masked Matrix Multiplication (`sec:MMM`, `fig:fps` + `fig:MMM`): builds `fps` via
`preprocessB` and executes `mmmWithFpsM`. The `TimeM ℕ` cost tracks exact multiplication vector
FMAs. -/
def mmmM {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (r * (p * v))) R) :=
  mmmWithFpsM (preprocessB B).ret C A B

/-! ### Correctness and Vector-FMA Count of `patternKernel` and `mmmM` -/

private theorem patternKernel_foldl_apply {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (pat : BitString p) (a : R) (bReg : Fin (p * v) → R)
    (xs : List (Fin p)) (hnd : xs.Nodup) (cReg : Fin (p * v) → R) (b : Fin p) (l : Fin v) :
    xs.foldl
      (fun acc b' ↦ if pat b' = true then applyVecFMA a bReg acc b' else acc)
      cReg (finProdFinEquiv (b, l)) =
      if b ∈ xs ∧ pat b = true then
        cReg (finProdFinEquiv (b, l)) + a * bReg (finProdFinEquiv (b, l))
      else
        cReg (finProdFinEquiv (b, l)) := by
  induction xs generalizing cReg with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hxNotMem, hnd'⟩
      simp only [List.foldl_cons]
      rw [ih hnd']
      by_cases hbx : b = x
      · subst hbx
        simp only [hxNotMem, false_and, ↓reduceIte, List.mem_cons, true_or, true_and]
        by_cases hp : pat b = true
        · simp [hp, applyVecFMA_apply]
        · simp [hp]
      · simp only [List.mem_cons, hbx, false_or]
        by_cases hp : pat x = true
        · simp [hp, applyVecFMA_apply, hbx]
        · simp [hp]

/-- Entrywise semantics of `patternKernel`: updates vector `b` iff `pat b = true` and leaves all
other vectors untouched. -/
theorem patternKernel_ret_apply {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (pat : BitString p) (a : R) (bReg cReg : Fin (p * v) → R) (b : Fin p) (l : Fin v) :
    (patternKernel pat a bReg cReg).ret (finProdFinEquiv (b, l)) =
      if pat b = true then
        cReg (finProdFinEquiv (b, l)) + a * bReg (finProdFinEquiv (b, l))
      else
        cReg (finProdFinEquiv (b, l)) := by
  unfold patternKernel
  rw [foldlTimeM_ret]
  have hFn :
      (fun acc b' ↦
        (if pat b' = true then
          (do TimeM.tick 1; pure (applyVecFMA a bReg acc b') : TimeM ℕ (Fin (p * v) → R))
        else pure acc).ret) =
        fun acc b' ↦ if pat b' = true then applyVecFMA a bReg acc b' else acc := by
    funext acc b'
    by_cases hp : pat b' = true <;> simp [hp]
  rw [hFn, patternKernel_foldl_apply pat a bReg (List.finRange p) (List.nodup_finRange p)]
  simp [List.mem_finRange]

/-- When `pat = rowPattern B row reg`, `patternKernel` computes the exact dense region update
`cReg + a * B[row, reg, :]` without losing any non-zero terms. -/
theorem patternKernel_ret_of_rowPattern {k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r)
    (a : R) (cReg : Fin (p * v) → R) (off : Fin (p * v)) :
    (patternKernel (rowPattern B row reg) a (rowRegion B row reg) cReg).ret off =
      cReg off + a * rowRegion B row reg off := by
  obtain ⟨⟨b, l⟩, rfl⟩ := finProdFinEquiv.surjective off
  rw [patternKernel_ret_apply]
  cases hp : rowPattern B row reg b
  · have hZero : B row (colIndex reg b l) = 0 := entry_eq_zero_of_rowPattern_false hp l
    have hRegZero : rowRegion B row reg (finProdFinEquiv (b, l)) = 0 := by
      rw [rowRegion_apply, ← colIndex_eq]
      exact hZero
    simp [hRegZero]
  · simp

/-- Exact vector-FMA count of `patternKernel`: equals the Hamming weight `patternWeight pat`. -/
theorem patternKernel_time {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (pat : BitString p) (a : R) (bReg cReg : Fin (p * v) → R) :
    (patternKernel pat a bReg cReg).time = patternWeight pat := by
  unfold patternKernel
  have hCost : ∀ (acc : Fin (p * v) → R) (b : Fin p),
      (if pat b = true then
        (do TimeM.tick 1; pure (applyVecFMA a bReg acc b) : TimeM ℕ (Fin (p * v) → R))
      else pure acc).time = if pat b = true then 1 else 0 := by
    intro acc b
    by_cases hp : pat b = true <;> simp [hp]
  rw [foldlTimeM_time_of_indep _ (fun b ↦ if pat b = true then 1 else 0) hCost,
    ← Fin.sum_univ_def, patternWeight_eq_sum]

private theorem mmmRowStepM_foldl_apply {m k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (i : Fin m) (row : Fin k) (a : R)
    (xs : List (Fin r)) (hnd : xs.Nodup) (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (i' : Fin m) (reg : Fin r) (off : Fin (p * v)) :
    xs.foldl
      (fun acc reg' ↦
        updateRowRegion acc i reg'
          (patternKernel (rowPattern B row reg') a (rowRegion B row reg')
            (rowRegion acc i reg')).ret)
      C i' (finProdFinEquiv (reg, off)) =
      if i' = i ∧ reg ∈ xs then
        C i' (finProdFinEquiv (reg, off)) + a * B row (finProdFinEquiv (reg, off))
      else
        C i' (finProdFinEquiv (reg, off)) := by
  induction xs generalizing C with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hxNotMem, hnd'⟩
      simp only [List.foldl_cons]
      rw [ih hnd']
      by_cases hrx : reg = x
      · subst hrx
        simp only [hxNotMem, and_false, ↓reduceIte, List.mem_cons, true_or, and_true]
        rw [updateRowRegion_apply]
        by_cases hi : i' = i
        · subst hi
          simp only [and_self, ↓reduceIte]
          rw [patternKernel_ret_of_rowPattern, rowRegion_apply, rowRegion_apply]
        · simp [hi]
      · simp only [List.mem_cons, hrx, false_or]
        rw [updateRowRegion_apply]
        simp [hrx]

/-- Return value of `mmmRowStepM` with preprocessed `fps`: adds `a * B[row, :]` into row `i`. -/
theorem mmmRowStepM_ret {m k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (i : Fin m) (row : Fin k) (a : R)
    (C : Matrix (Fin m) (Fin (r * (p * v))) R) :
    (mmmRowStepM (preprocessB B).ret B i row a C).ret =
      C + Matrix.of fun i' j ↦ if i' = i then a * B row j else 0 := by
  unfold mmmRowStepM
  rw [foldlTimeM_ret]
  have hStep :
      (fun acc reg ↦
        (do
          let idx := (preprocessB B).ret (finProdFinEquiv (row, reg))
          let newReg ← codeTable (p := p) (v := v) idx a (rowRegion B row reg) (rowRegion acc i reg)
          pure (updateRowRegion acc i reg newReg)).ret) =
        fun acc reg ↦
          updateRowRegion acc i reg
            (patternKernel (rowPattern B row reg) a (rowRegion B row reg)
              (rowRegion acc i reg)).ret := by
    funext acc reg
    simp [preprocessB_ret_apply, codeTable_patternIndex]
  rw [hStep]
  ext i' j
  obtain ⟨⟨reg, off⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [mmmRowStepM_foldl_apply B i row a (List.finRange r) (List.nodup_finRange r)]
  simp only [List.mem_finRange, and_true, Matrix.add_apply, Matrix.of_apply]
  by_cases hi : i' = i <;> simp [hi]

/-- Exact vector-FMA count of `mmmRowStepM` with preprocessed `fps`: equals the number of non-zero
length-`v` vectors in row `row` of `B`. -/
theorem mmmRowStepM_time {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (i : Fin m) (row : Fin k) (a : R)
    (C : Matrix (Fin m) (Fin (r * (p * v))) R) :
    (mmmRowStepM (preprocessB B).ret B i row a C).time =
      nnzVecRow (asVecMatrix B) row := by
  unfold mmmRowStepM
  have hStep : ∀ (acc : Matrix (Fin m) (Fin (r * (p * v))) R) (reg : Fin r),
      (do
        let idx := (preprocessB B).ret (finProdFinEquiv (row, reg))
        let newReg ← codeTable (p := p) (v := v) idx a (rowRegion B row reg) (rowRegion acc i reg)
        pure (updateRowRegion acc i reg newReg)).time =
        patternWeight (rowPattern B row reg) := by
    intro acc reg
    simp [preprocessB_ret_apply, codeTable_patternIndex, patternKernel_time]
  rw [foldlTimeM_time_of_indep _ (fun reg ↦ patternWeight (rowPattern B row reg)) hStep,
    ← Fin.sum_univ_def, sum_patternWeight_eq_nnzVecRow]

/-- Main correctness theorem of Masked Matrix Multiplication (`sec:MMM`, `fig:fps` + `fig:MMM`,
`main.tex:452-680`): for any semiring `R` with decidable equality and any matrices `C`, `A`, `B`,
`mmmM C A B` computes `C + A * B` identically. -/
theorem mmmM_ret {m k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmM C A B).ret = C + A * B := by
  unfold mmmM mmmWithFpsM
  rw [foldlTimeM_ret]
  have hRow : ∀ (accI : Matrix (Fin m) (Fin (r * (p * v))) R) (i : Fin m),
      (foldlTimeM
        (fun accK row ↦
          if A i row = 0 then pure accK
          else mmmRowStepM (preprocessB B).ret B i row (A i row) accK)
        accI (List.finRange k)).ret =
        accI + ∑ row : Fin k, Matrix.of fun i' j ↦ if i' = i then A i row * B row j else 0 := by
    intro accI i
    rw [foldlTimeM_ret]
    have hK : ∀ (accK : Matrix (Fin m) (Fin (r * (p * v))) R) (row : Fin k),
        (if A i row = 0 then pure accK
          else mmmRowStepM (preprocessB B).ret B i row (A i row) accK).ret =
          accK + Matrix.of fun i' j ↦ if i' = i then A i row * B row j else 0 := by
      intro accK row
      by_cases h0 : A i row = 0
      · simp only [h0, ↓reduceIte, TimeM.ret_pure, zero_mul]
        ext i' j
        simp
      · simp only [h0, ↓reduceIte, mmmRowStepM_ret]
    simp_rw [hK]
    rw [foldl_add_list, ← Fin.sum_univ_def]
  simp_rw [hRow]
  rw [foldl_add_list, ← Fin.sum_univ_def]
  ext i' j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  simp

/-- Starting from `C = 0`, MMM computes `A * B`. -/
theorem mmmM_ret_zero {m k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmM 0 A B).ret = A * B := by
  rw [mmmM_ret, zero_add]

/-- Masked formulation (`main.tex:304,458`): `mmmM 0 (M(X)) (N(Y)) = M(X) * N(Y)`. -/
theorem mmmM_masked_ret {m k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (maskA : Matrix (Fin m) (Fin k) Bool) (X : Matrix (Fin m) (Fin k) R)
    (maskB : Matrix (Fin k) (Fin (r * (p * v))) Bool)
    (Y : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmM 0 (maskMatrix maskA X) (maskMatrix maskB Y)).ret =
      maskMatrix maskA X * maskMatrix maskB Y :=
  mmmM_ret_zero (maskMatrix maskA X) (maskMatrix maskB Y)

/-- Exact vector-FMA count of `mmmM`: equals `mmmFmaCount A (asVecMatrix B)`. -/
theorem mmmM_time {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmM C A B).time = mmmFmaCount A (asVecMatrix B) := by
  unfold mmmM mmmWithFpsM
  have hStep : ∀ (i : Fin m) (row : Fin k) (accK : Matrix (Fin m) (Fin (r * (p * v))) R),
      (if A i row = 0 then pure accK
        else mmmRowStepM (preprocessB B).ret B i row (A i row) accK).time =
        if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row := by
    intro i row accK
    by_cases h0 : A i row = 0
    · simp [h0]
    · simp [h0, mmmRowStepM_time]
  have hRow : ∀ (i : Fin m) (accI : Matrix (Fin m) (Fin (r * (p * v))) R),
      (foldlTimeM
        (fun accK row ↦
          if A i row = 0 then pure accK
          else mmmRowStepM (preprocessB B).ret B i row (A i row) accK)
        accI (List.finRange k)).time =
        ∑ row : Fin k, if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row := by
    intro i accI
    rw [foldlTimeM_time_of_indep _
      (fun row ↦ if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row)
      (fun a row ↦ hStep i row a), ← Fin.sum_univ_def]
  rw [foldlTimeM_time_of_indep _
    (fun i ↦ ∑ row : Fin k, if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row)
    (fun a i ↦ hRow i a), ← Fin.sum_univ_def, mmmFmaCount_eq_sum_rows]

/-- Pattern-size invariance (`main.tex:561`): changing the pattern size `p₁` vs `p₂` while keeping
the base vector width `v` and total columns `r₁ * p₁ = r₂ * p₂` fixed executes the exact same
number of vector FMAs. -/
theorem mmmM_time_independent_of_patternSize {m k r₁ p₁ r₂ p₂ v : ℕ} {R : Type*}
    [Zero R] [Add R] [Mul R] [DecidableEq R]
    (hEq : r₁ * p₁ = r₂ * p₂)
    (C₁ : Matrix (Fin m) (Fin (r₁ * (p₁ * v))) R)
    (C₂ : Matrix (Fin m) (Fin (r₂ * (p₂ * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin ((r₁ * p₁) * v)) R) :
    (mmmM C₁ A (B.submatrix id (regionColCast r₁ p₁ v).symm)).time =
      (mmmM C₂ A
        ((B.submatrix id (finCongr (by rw [hEq]))).submatrix id
          (regionColCast r₂ p₂ v).symm)).time := by
  rw [mmmM_time, mmmM_time]
  have h1 : asVecMatrix (B.submatrix id (regionColCast r₁ p₁ v).symm) = B := by
    ext row j
    simp [asVecMatrix_apply, Matrix.submatrix_apply]
  have h2 :
      asVecMatrix
        ((B.submatrix id (finCongr (by rw [hEq]))).submatrix id (regionColCast r₂ p₂ v).symm) =
        B.submatrix id (finCongr (by rw [hEq])) := by
    ext row j
    simp [asVecMatrix_apply, Matrix.submatrix_apply]
  rw [h1, h2, mmmFmaCount_eq_sum_cols, mmmFmaCount_eq_sum_cols]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  congr 1
  simp only [nnzVecRow_eq_sum]
  refine Fintype.sum_equiv (finCongr hEq) _ _ fun q ↦ ?_
  have hVec :
      vecNonZero B row q =
        vecNonZero (B.submatrix id (finCongr (by rw [hEq]))) row (finCongr hEq q) := by
    refine vecNonZero_congr fun l ↦ ?_
    simp only [Matrix.submatrix_apply, id_eq]
    congr 1
  rw [hVec]

/-! ### Indirect Function-Pointer Dispatch Count (`main.tex:541,659`) -/

/-- MMM instrumented to count indirect function-pointer calls (`fps[fp_index](...)`, `fig:MMM`,
`main.tex:674`), ticking `1` per region call. -/
def mmmCallCountM {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (r * (p * v))) R) :=
  let fps := (preprocessB B).ret
  foldlTimeM
    (fun accI i ↦
      foldlTimeM
        (fun accK row ↦
          if A i row = 0 then
            pure accK
          else
            foldlTimeM
              (fun acc reg ↦ do
                TimeM.tick 1
                let idx := fps (finProdFinEquiv (row, reg))
                let newReg :=
                  (codeTable (p := p) (v := v) idx (A i row)
                    (rowRegion B row reg) (rowRegion acc i reg)).ret
                pure (updateRowRegion acc i reg newReg))
              accK (List.finRange r))
        accI (List.finRange k))
    C (List.finRange m)

/-- Exact indirect function-pointer call count of MMM: `nnz A * r` (`main.tex:541,659`). -/
theorem mmmCallCountM_time {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmCallCountM C A B).time = nnz A * r := by
  unfold mmmCallCountM
  have hStep : ∀ (i : Fin m) (row : Fin k) (accK : Matrix (Fin m) (Fin (r * (p * v))) R),
      (if A i row = 0 then
        pure accK
      else
        foldlTimeM
          (fun acc reg ↦ do
            TimeM.tick 1
            let idx := (preprocessB B).ret (finProdFinEquiv (row, reg))
            let newReg :=
              (codeTable (p := p) (v := v) idx (A i row)
                (rowRegion B row reg) (rowRegion acc i reg)).ret
            pure (updateRowRegion acc i reg newReg))
          accK (List.finRange r)).time = if A i row ≠ 0 then r else 0 := by
    intro i row accK
    by_cases h0 : A i row = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [foldlTimeM_time_of_indep _ (fun _ ↦ 1) (fun _ _ ↦ by simp), ← Fin.sum_univ_def]
      simp
  have hRow : ∀ (i : Fin m) (accI : Matrix (Fin m) (Fin (r * (p * v))) R),
      (foldlTimeM
        (fun accK row ↦
          if A i row = 0 then
            pure accK
          else
            foldlTimeM
              (fun acc reg ↦ do
                TimeM.tick 1
                let idx := (preprocessB B).ret (finProdFinEquiv (row, reg))
                let newReg :=
                  (codeTable (p := p) (v := v) idx (A i row)
                    (rowRegion B row reg) (rowRegion acc i reg)).ret
                pure (updateRowRegion acc i reg newReg))
              accK (List.finRange r))
        accI (List.finRange k)).time = nnzRow A i * r := by
    intro i accI
    rw [foldlTimeM_time_of_indep _ (fun row ↦ if A i row ≠ 0 then r else 0)
      (fun a row ↦ hStep i row a), ← Fin.sum_univ_def, nnzRow_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    by_cases h0 : A i row = 0 <;> simp [h0]
  rw [foldlTimeM_time_of_indep _ (fun i ↦ nnzRow A i * r) (fun a i ↦ hRow i a),
    ← Fin.sum_univ_def, nnz_eq_sum_nnzRow, Finset.sum_mul]

/-! ### Hybrid Recursive 4-Quadrant + MMM Correctness (`main.tex:617,829`) -/

/-- Base-level square MMM adapter for `2 ^ d × 2 ^ d` sub-matrices using pattern size `p = 1`
and vector size `v = 1` when `d < d₀`, or full `p * v = 2 ^ d₀` regions when `d ≥ d₀`. -/
def mmmPow2Base {R : Type*} [Semiring R] [DecidableEq R] (d₀ : ℕ) (p v : ℕ)
    (hpv : p * v = 2 ^ d₀) (d : ℕ)
    (C A B : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R) :
    TimeM ℕ (Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R) :=
  if h : d₀ ≤ d then
    let e : Fin (2 ^ (d - d₀) * (p * v)) ≃ Fin (2 ^ d) :=
      finCongr (by rw [hpv, ← pow_add, Nat.sub_add_cancel h])
    do
      let out ← mmmM (C.submatrix id e) A (B.submatrix id e)
      pure (out.submatrix id e.symm)
  else
    matrixMultiplySimpleM C A B

/-- Correctness of the hybrid recursive-MMM algorithm (`main.tex:617,829`): running `recursiveMM`
with `mmmPow2Base` at the recursion leaves computes `C + A * B` identically. -/
theorem recursiveMM_mmm_ret {R : Type*} [Semiring R] [DecidableEq R]
    (threshold d₀ p v : ℕ) (hpv : p * v = 2 ^ d₀) (d : ℕ)
    (C A B : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R) :
    (recursiveMM threshold (mmmPow2Base d₀ p v hpv) d C A B).ret = C + A * B := by
  refine recursiveMM_ret threshold (mmmPow2Base d₀ p v hpv) ?_ d C A B
  intro d' C' A' B'
  unfold mmmPow2Base
  split_ifs with h
  · simp only [TimeM.ret_bind, TimeM.ret_pure, mmmM_ret]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply, id_eq]
    simp
  · exact matrixMultiplySimpleM_ret C' A' B'

/-! ### Branchless Vector-Register Machine Model (`fig:row_code`, `main.tex:557-612`) -/

/-- Straight-line vector-register instructions corresponding 1-to-1 to the AVX2 assembly template
in `fig:row_code` (`main.tex:580-606`): vector load (`vmovupsLoad`), vector FMA (`vfmadd213`),
vector store (`vmovupsStore`), and `ret` (`retInstr`). Contains zero branch instructions. -/
inductive VecInstr (p : ℕ) : Type
  | vmovupsLoad (b : Fin p)
  | vfmadd213 (b : Fin p)
  | vmovupsStore (b : Fin p)
  | retInstr
  deriving DecidableEq

/-- Machine state for straight-line pattern execution (`fig:row_code`, `main.tex:609-610`):
vector register file `regs` (`ymm1..ymmp`) and destination row-region memory `cMem` (`[rdi]`). -/
@[ext]
structure VecRegState (p v : ℕ) (R : Type*) where
  /-- Vector register bank (`ymm1..ymmp`), each holding `v` scalar lanes. -/
  regs : Fin p → Fin v → R
  /-- Destination region memory slice of row `C[i, :]` (`p * v` entries). -/
  cMem : Fin (p * v) → R

/-- Execute one straight-line vector instruction with broadcast scalar `a` (`ymm0`) and source
region memory `bMem` (`[rsi]`). -/
def execVecInstr {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bMem : Fin (p * v) → R) (st : VecRegState p v R) :
    VecInstr p → VecRegState p v R
  | .vmovupsLoad b =>
      { st with
        regs := fun b' l ↦ if b' = b then bMem (finProdFinEquiv (b, l)) else st.regs b' l }
  | .vfmadd213 b =>
      { st with
        regs := fun b' l ↦
          if b' = b then
            st.cMem (finProdFinEquiv (b, l)) + a * st.regs b l
          else
            st.regs b' l }
  | .vmovupsStore b =>
      { st with
        cMem := fun off ↦
          if (finProdFinEquiv.symm off).1 = b then
            st.regs b (finProdFinEquiv.symm off).2
          else
            st.cMem off }
  | .retInstr => st

/-- Execute a compiled straight-line instruction sequence sequentially. -/
def execVecCode {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bMem : Fin (p * v) → R) (st : VecRegState p v R) (code : List (VecInstr p)) :
    VecRegState p v R :=
  code.foldl (execVecInstr a bMem) st

/-- Active vector indices of a pattern in ascending order. -/
def activeBits {p : ℕ} (pat : BitString p) : List (Fin p) :=
  (List.finRange p).filter fun b ↦ pat b

/-- Compile a pattern `pat : BitString p` into the branchless straight-line instruction list of
`fig:row_code` (`main.tex:558,580-606`): loads for active bits, FMAs for active bits, stores for
active bits, followed by `ret`. -/
def compilePatternCode {p : ℕ} (pat : BitString p) : List (VecInstr p) :=
  (activeBits pat).map VecInstr.vmovupsLoad ++
    (activeBits pat).map VecInstr.vfmadd213 ++
    (activeBits pat).map VecInstr.vmovupsStore ++
    [VecInstr.retInstr]

/-- Number of active bits equals `patternWeight pat`. -/
theorem activeBits_length {p : ℕ} (pat : BitString p) :
    (activeBits pat).length = patternWeight pat := by
  rw [activeBits, patternWeight_eq_card]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange p).filter _)]
  congr 1
  ext b
  simp

/-- Exact instruction count of `compilePatternCode pat` (`fig:row_code`,
`main.tex:558-559,580-606`): `3 * patternWeight pat + 1` (load, FMA, and store per active vector
plus `ret`). -/
theorem compilePatternCode_length {p : ℕ} (pat : BitString p) :
    (compilePatternCode pat).length = 3 * patternWeight pat + 1 := by
  unfold compilePatternCode
  simp only [List.length_append, List.length_map, List.length_singleton, activeBits_length]
  ring

/-- Empty pattern `00...0` compiles to a single `ret` instruction (`main.tex:559`). -/
theorem compilePatternCode_empty {p : ℕ} :
    compilePatternCode (fun _ : Fin p ↦ false) = [VecInstr.retInstr] := by
  have hEmpty : activeBits (fun _ : Fin p ↦ false) = [] := by
    simp [activeBits]
  simp [compilePatternCode, hEmpty]

/-- Full 8-bit pattern `11111111` compiles to `25` instructions (`3 * 8 + 1`, `fig:row_code`). -/
theorem compilePatternCode_full_eight :
    (compilePatternCode (fun _ : Fin 8 ↦ true)).length = 25 := by
  rw [compilePatternCode_length, patternWeight_all_true]

/-- Paper example (`main.tex:558`): pattern `01010000` (bits 1 and 3 active, corresponding to lines
B and D) compiles to the exact 7-instruction sequence `B, D` loads, `B, D` FMAs, `B, D` stores,
and `ret` (`BDBDBD` + `ret`). -/
theorem compilePatternCode_example_01010000 :
    compilePatternCode (fun b : Fin 8 ↦ decide (b.val = 1 ∨ b.val = 3)) =
      [VecInstr.vmovupsLoad ⟨1, by omega⟩, VecInstr.vmovupsLoad ⟨3, by omega⟩,
       VecInstr.vfmadd213 ⟨1, by omega⟩, VecInstr.vfmadd213 ⟨3, by omega⟩,
       VecInstr.vmovupsStore ⟨1, by omega⟩, VecInstr.vmovupsStore ⟨3, by omega⟩,
       VecInstr.retInstr] := by
  decide

private theorem execVecCode_append {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bMem : Fin (p * v) → R) (st : VecRegState p v R)
    (c₁ c₂ : List (VecInstr p)) :
    execVecCode a bMem st (c₁ ++ c₂) = execVecCode a bMem (execVecCode a bMem st c₁) c₂ := by
  simp [execVecCode, List.foldl_append]

private theorem execVecCode_loads {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bMem : Fin (p * v) → R) (xs : List (Fin p)) (st : VecRegState p v R) :
    execVecCode a bMem st (xs.map VecInstr.vmovupsLoad) =
      { regs := fun b l ↦ if b ∈ xs then bMem (finProdFinEquiv (b, l)) else st.regs b l
        cMem := st.cMem } := by
  induction xs generalizing st with
  | nil =>
      ext b l <;> simp [execVecCode]
  | cons x xs ih =>
      simp only [List.map_cons, execVecCode, List.foldl_cons] at ih ⊢
      rw [ih]
      ext b l
      · simp only [List.mem_cons, execVecInstr]
        by_cases hmem : b ∈ xs
        · simp [hmem]
        · by_cases hbx : b = x <;> simp [hmem, hbx]
      · simp [execVecInstr]

private theorem execVecCode_fmadds {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bMem : Fin (p * v) → R) (xs : List (Fin p)) (hnd : xs.Nodup)
    (st : VecRegState p v R) :
    execVecCode a bMem st (xs.map VecInstr.vfmadd213) =
      { regs := fun b l ↦
          if b ∈ xs then st.cMem (finProdFinEquiv (b, l)) + a * st.regs b l else st.regs b l
        cMem := st.cMem } := by
  induction xs generalizing st with
  | nil =>
      ext b l <;> simp [execVecCode]
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hxNotMem, hnd'⟩
      simp only [List.map_cons, execVecCode, List.foldl_cons] at ih ⊢
      rw [ih hnd']
      ext b l
      · simp only [List.mem_cons, execVecInstr]
        by_cases hmem : b ∈ xs
        · have hne : b ≠ x := fun h ↦ hxNotMem (h ▸ hmem)
          simp [hmem, hne]
        · by_cases hbx : b = x
          · subst hbx
            simp [hmem]
          · simp [hmem, hbx]
      · simp [execVecInstr]

private theorem execVecCode_stores {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (a : R) (bMem : Fin (p * v) → R) (xs : List (Fin p)) (st : VecRegState p v R)
    (b : Fin p) (l : Fin v) :
    (execVecCode a bMem st (xs.map VecInstr.vmovupsStore)).cMem (finProdFinEquiv (b, l)) =
      if b ∈ xs then st.regs b l else st.cMem (finProdFinEquiv (b, l)) := by
  induction xs generalizing st with
  | nil => simp [execVecCode]
  | cons x xs ih =>
      simp only [List.map_cons, execVecCode, List.foldl_cons] at ih ⊢
      rw [ih]
      simp only [execVecInstr, Equiv.symm_apply_apply, List.mem_cons]
      by_cases hmem : b ∈ xs
      · simp [hmem]
      · by_cases hbx : b = x <;> simp [hmem, hbx]

/-- Semantic equivalence of the straight-line register code (`fig:row_code`) and `patternKernel`:
executing `compilePatternCode pat` updates destination memory `cMem` identically to
`(patternKernel pat a bMem cMem).ret`, independent of the initial register contents. -/
theorem execVecCode_compilePatternCode {p v : ℕ} {R : Type*} [Add R] [Mul R]
    (pat : BitString p) (a : R) (bMem cMem : Fin (p * v) → R) (initRegs : Fin p → Fin v → R) :
    (execVecCode a bMem ⟨initRegs, cMem⟩ (compilePatternCode pat)).cMem =
      (patternKernel pat a bMem cMem).ret := by
  funext off
  obtain ⟨⟨b, l⟩, rfl⟩ := finProdFinEquiv.surjective off
  have hnd : (activeBits pat).Nodup := (List.nodup_finRange p).filter _
  unfold compilePatternCode
  rw [execVecCode_append, execVecCode_append, execVecCode_append]
  change (execVecCode a bMem _ ((activeBits pat).map VecInstr.vmovupsStore)).cMem _ = _
  rw [execVecCode_stores, execVecCode_fmadds _ _ _ hnd, execVecCode_loads,
    patternKernel_ret_apply]
  have hMem : b ∈ activeBits pat ↔ pat b = true := by
    simp [activeBits, List.mem_finRange]
  by_cases hp : pat b = true
  · have hb : b ∈ activeBits pat := hMem.mpr hp
    simp [hb, hp]
  · have hb : b ∉ activeBits pat := fun h ↦ hp (hMem.mp h)
    simp [hb, hp]

/-- Executing `compilePatternCode (rowPattern B row reg)` computes the exact region update
`cMem + a * B[row, reg, :]`. -/
theorem execVecCode_rowPattern_correct {k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) (row : Fin k) (reg : Fin r)
    (a : R) (cMem : Fin (p * v) → R) (initRegs : Fin p → Fin v → R) (off : Fin (p * v)) :
    (execVecCode a (rowRegion B row reg) ⟨initRegs, cMem⟩
        (compilePatternCode (rowPattern B row reg))).cMem off =
      cMem off + a * rowRegion B row reg off := by
  rw [execVecCode_compilePatternCode, patternKernel_ret_of_rowPattern]

/-! ### Blocked Sparse Row Preprocessing of `A` (`fig:block_csr`, `main.tex:686-699`) -/

/-- Memory-aligned blocked sparse row representation of an `m × k` sub-matrix of `A`
(`fig:block_csr`, `main.tex:686-699`): stores per-row non-zero counts and column offsets without
cross-row prefix sums. -/
@[ext]
structure BlockedSparseRow (m k : ℕ) where
  /-- Number of non-zero entries in each row `i`. -/
  count : Fin m → ℕ
  /-- Column offsets of the non-zero entries in each row `i`. -/
  offsets : Fin m → List (Fin k)

/-- Validity predicate stating that `bsr` faithfully encodes the non-zero support of `A`. -/
def IsBSROf {m k : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin m) (Fin k) R) (bsr : BlockedSparseRow m k) : Prop :=
  ∀ i : Fin m,
    (bsr.offsets i).Nodup ∧
    (bsr.offsets i).length = bsr.count i ∧
    ∀ j : Fin k, j ∈ bsr.offsets i ↔ A i j ≠ 0

/-- Row-scanning inner loop of `preprocessBSR` (`fig:block_csr`, `main.tex:686-699`): inspects
each column `j` of row `i` in `A`, ticking `1` per entry check and appending non-zero column
offsets in ascending order. -/
private def preprocessBSRRow {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) : TimeM ℕ (List (Fin k)) :=
  foldlTimeM
    (fun acc j ↦ do
      TimeM.tick 1
      pure (if A i j ≠ 0 then acc ++ [j] else acc))
    [] (List.finRange k)

private theorem preprocessBSRRow_foldl_ret {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) (init xs : List (Fin k)) :
    xs.foldl (fun acc j ↦ if A i j ≠ 0 then acc ++ [j] else acc) init =
      init ++ xs.filter (fun j ↦ decide (A i j ≠ 0)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, List.filter_cons, ih]
      by_cases hx : A i x ≠ 0
      · simp [hx]
      · simp [hx]

private theorem preprocessBSRRow_ret {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    (preprocessBSRRow A i).ret = (List.finRange k).filter (fun j ↦ decide (A i j ≠ 0)) := by
  unfold preprocessBSRRow
  rw [foldlTimeM_ret]
  simpa using preprocessBSRRow_foldl_ret A i [] (List.finRange k)

private theorem preprocessBSRRow_time {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    (preprocessBSRRow A i).time = k := by
  unfold preprocessBSRRow
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ 1) (fun _ _ ↦ by simp)]
  simp

/-- Single-pass blocked sparse row preprocessing of `A` (`fig:block_csr`, `main.tex:686-699`),
scanning all `m * k` entries sequentially row-by-row and entry-by-entry. -/
def preprocessBSR {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) : TimeM ℕ (BlockedSparseRow m k) :=
  foldlTimeM
    (fun bsr i ↦ do
      let offs ← preprocessBSRRow A i
      pure
        { count := fun i' ↦ if i' = i then offs.length else bsr.count i'
          offsets := fun i' ↦ if i' = i then offs else bsr.offsets i' })
    ⟨fun _ ↦ 0, fun _ ↦ []⟩ (List.finRange m)

private theorem preprocessBSR_foldl_ret {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (xs : List (Fin m))
    (init : BlockedSparseRow m k) (i : Fin m) :
    let res := xs.foldl
      (fun bsr r ↦
        let offs := (preprocessBSRRow A r).ret
        { count := fun i' ↦ if i' = r then offs.length else bsr.count i'
          offsets := fun i' ↦ if i' = r then offs else bsr.offsets i' })
      init
    res.offsets i = (if i ∈ xs then (preprocessBSRRow A i).ret else init.offsets i) ∧
      res.count i =
        (if i ∈ xs then ((preprocessBSRRow A i).ret).length else init.count i) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons]
      have h := ih
        { count := fun i' ↦ if i' = x then (preprocessBSRRow A x).ret.length else init.count i'
          offsets := fun i' ↦ if i' = x then (preprocessBSRRow A x).ret else init.offsets i' }
      rcases h with ⟨hOff, hCnt⟩
      constructor
      · rw [hOff]
        by_cases hmem : i ∈ xs
        · simp [hmem]
        · by_cases hEq : i = x <;> simp [hmem, hEq]
      · rw [hCnt]
        by_cases hmem : i ∈ xs
        · simp [hmem]
        · by_cases hEq : i = x <;> simp [hmem, hEq]

private theorem preprocessBSR_ret_offsets {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    (preprocessBSR A).ret.offsets i = (List.finRange k).filter (fun j ↦ decide (A i j ≠ 0)) := by
  unfold preprocessBSR
  rw [foldlTimeM_ret]
  have h := (preprocessBSR_foldl_ret A (List.finRange m) ⟨fun _ ↦ 0, fun _ ↦ []⟩ i).1
  simpa [TimeM.ret_bind, TimeM.ret_pure, List.mem_finRange, preprocessBSRRow_ret] using h

private theorem preprocessBSR_ret_count {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m) :
    (preprocessBSR A).ret.count i = ((preprocessBSR A).ret.offsets i).length := by
  unfold preprocessBSR
  rw [foldlTimeM_ret]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have h := preprocessBSR_foldl_ret A (List.finRange m) ⟨fun _ ↦ 0, fun _ ↦ []⟩ i
  simp only [List.mem_finRange, ↓reduceIte] at h
  rw [h.1, h.2]

/-- Preprocessing `A` into blocked sparse row format takes `m * k` entry checks (`O(n^2)` for
square matrices). -/
@[simp]
theorem preprocessBSR_time {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) :
    (preprocessBSR A).time = m * k := by
  unfold preprocessBSR
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ k) (fun _ i ↦ by simp [preprocessBSRRow_time])]
  simp

/-- `preprocessBSR A` produces a valid blocked sparse row encoding of `A`. -/
theorem preprocessBSR_isBSROf {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) :
    IsBSROf A (preprocessBSR A).ret := by
  intro i
  rw [preprocessBSR_ret_count, preprocessBSR_ret_offsets]
  refine ⟨(List.nodup_finRange k).filter _, rfl, fun j ↦ ?_⟩
  simp [List.mem_finRange]

/-- In any valid BSR encoding of `A`, row `i`'s count equals `nnzRow A i`. -/
theorem bsr_count_eq_nnzRow {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {A : Matrix (Fin m) (Fin k) R} {bsr : BlockedSparseRow m k}
    (hbsr : IsBSROf A bsr) (i : Fin m) :
    bsr.count i = nnzRow A i := by
  obtain ⟨hnd, hlen, hmem⟩ := hbsr i
  rw [← hlen, ← List.toFinset_card_of_nodup hnd, nnzRow_eq_card]
  congr 1
  ext j
  simp [hmem j]

/-- Total stored offsets across all rows equal `nnz A` (loop iterations scale with non-zeros
rather than columns, `main.tex:686`). -/
theorem bsr_sum_count_eq_nnz {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {A : Matrix (Fin m) (Fin k) R} {bsr : BlockedSparseRow m k}
    (hbsr : IsBSROf A bsr) :
    ∑ i : Fin m, bsr.count i = nnz A := by
  rw [nnz_eq_sum_nnzRow]
  exact Finset.sum_congr rfl fun i _ ↦ bsr_count_eq_nnzRow hbsr i

/-- Full-row shortcut (`fig:block_csr` caption, `main.tex:696`): a row has `count i = k` iff all
entries in row `i` are non-zero. -/
theorem bsr_full_row_iff {m k : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m) (Fin k) R} {bsr : BlockedSparseRow m k}
    (hbsr : IsBSROf A bsr) (i : Fin m) :
    bsr.count i = k ↔ ∀ j : Fin k, A i j ≠ 0 := by
  classical
  rw [bsr_count_eq_nnzRow hbsr i, nnzRow_eq_cols_iff]

/-- On a full row (`count i = k`), `(preprocessBSR A).ret.offsets i = List.finRange k`, so offsets
need not be stored explicitly (`fig:block_csr`, `main.tex:696`). -/
theorem preprocessBSR_full_row_offsets {m k : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (i : Fin m)
    (hFull : (preprocessBSR A).ret.count i = k) :
    (preprocessBSR A).ret.offsets i = List.finRange k := by
  have hAll : ∀ j : Fin k, A i j ≠ 0 :=
    (bsr_full_row_iff (preprocessBSR_isBSROf A) i).mp hFull
  rw [preprocessBSR_ret_offsets]
  exact List.filter_eq_self.mpr fun j _ ↦ decide_eq_true (hAll j)

/-- BSR-optimized MMM (`fig:block_csr`, `main.tex:686-699`): iterates directly over the precomputed
non-zero offsets `bsr.offsets i` in each row of `A`, eliminating the `if A[i, k] == 0` branch. -/
def mmmBSRM {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (r * (p * v))) R) :=
  let bsr := (preprocessBSR A).ret
  let fps := (preprocessB B).ret
  foldlTimeM
    (fun accI i ↦
      foldlTimeM
        (fun accK row ↦ mmmRowStepM fps B i row (A i row) accK)
        accI (bsr.offsets i))
    C (List.finRange m)

/-- Functional correctness of BSR-MMM (`fig:block_csr`, `main.tex:686-699`): computes `C + A * B`
identically to dense matrix multiplication and `mmmM`. -/
theorem mmmBSRM_ret {m k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmBSRM C A B).ret = C + A * B := by
  unfold mmmBSRM
  rw [foldlTimeM_ret]
  have hRow : ∀ (accI : Matrix (Fin m) (Fin (r * (p * v))) R) (i : Fin m),
      (foldlTimeM
        (fun accK row ↦ mmmRowStepM (preprocessB B).ret B i row (A i row) accK)
        accI ((preprocessBSR A).ret.offsets i)).ret =
        accI + ∑ row : Fin k, Matrix.of fun i' j ↦ if i' = i then A i row * B row j else 0 := by
    intro accI i
    rw [foldlTimeM_ret]
    simp_rw [mmmRowStepM_ret]
    rw [foldl_add_list]
    congr 1
    obtain ⟨hnd, _, hmem⟩ := preprocessBSR_isBSROf A i
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro row _ hNotMem
    have hZero : A i row = 0 := by
      by_contra hne
      exact hNotMem (List.mem_toFinset.mpr ((hmem row).mpr hne))
    ext i' j
    simp [hZero]
  simp_rw [hRow]
  rw [foldl_add_list, ← Fin.sum_univ_def]
  ext i' j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  simp

/-- Exact vector-FMA count of BSR-MMM: identical to `mmmM`'s `mmmFmaCount A (asVecMatrix B)`. -/
theorem mmmBSRM_time {m k r p v : ℕ} {R : Type*} [Zero R] [Add R] [Mul R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmBSRM C A B).time = mmmFmaCount A (asVecMatrix B) := by
  unfold mmmBSRM
  have hRow : ∀ (i : Fin m) (accI : Matrix (Fin m) (Fin (r * (p * v))) R),
      (foldlTimeM
        (fun accK row ↦ mmmRowStepM (preprocessB B).ret B i row (A i row) accK)
        accI ((preprocessBSR A).ret.offsets i)).time =
        ∑ row : Fin k, if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row := by
    intro i accI
    rw [foldlTimeM_time_of_indep _ (fun row ↦ nnzVecRow (asVecMatrix B) row)
      (fun a row ↦ mmmRowStepM_time B i row (A i row) a)]
    obtain ⟨hnd, _, hmem⟩ := preprocessBSR_isBSROf A i
    rw [← List.sum_toFinset _ hnd]
    have hEq :
        ∑ row ∈ ((preprocessBSR A).ret.offsets i).toFinset, nnzVecRow (asVecMatrix B) row =
          ∑ row ∈ ((preprocessBSR A).ret.offsets i).toFinset,
            if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row := by
      refine Finset.sum_congr rfl fun row hrow ↦ ?_
      have hA : A i row ≠ 0 := (hmem row).mp (List.mem_toFinset.mp hrow)
      simp [hA]
    rw [hEq]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro row _ hNotMem
    have hZero : A i row = 0 := by
      by_contra hne
      exact hNotMem (List.mem_toFinset.mpr ((hmem row).mpr hne))
    simp [hZero]
  rw [foldlTimeM_time_of_indep _
    (fun i ↦ ∑ row : Fin k, if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row)
    (fun a i ↦ hRow i a), ← Fin.sum_univ_def, mmmFmaCount_eq_sum_rows]

/-! ### Formalization Notes on `fig:fps` Pseudocode (`main.tex:634-655`) -/

/-- Literal bit-shift pattern extraction from `fig:fps` (`main.tex:642-649`): initializes
`pattern_index = 1 <<< p`, sets bit `pattern_index` when vector `b` is all-zero (`pat b = false`),
and shifts `pattern_index` right by 1 each iteration. -/
def literalFpsPattern {p : ℕ} (pat : BitString p) : ℕ :=
  (List.finRange p).foldl
    (fun (st : ℕ × ℕ) (b : Fin p) ↦
      let patVal := if pat b = false then st.1 ||| st.2 else st.1
      (patVal, st.2 >>> 1))
    (0, 1 <<< p)
  |>.1

/-- Formalization note (`fig:fps`, `main.tex:643,647`): in the compiled pseudocode of `fig:fps`,
initializing `pattern_index = 1 << pattern_size` (rather than `1 << (pattern_size - 1)`) sets the
`2 ^ p` bit whenever vector `0` triggers the condition, producing an index `≥ 2 ^ p` that lies
outside the `2 ^ p`-entry `function_pointer_table`. -/
theorem literalFpsPattern_out_of_bounds {p : ℕ} (hp : 0 < p) (pat : BitString p)
    (hZero0 : pat ⟨0, hp⟩ = false) :
    2 ^ p ≤ literalFpsPattern pat := by
  have hBit : ∀ (xs : List (Fin p)) (a idx : ℕ),
      a.testBit p = true →
      (xs.foldl
        (fun (st : ℕ × ℕ) (b : Fin p) ↦
          let patVal := if pat b = false then st.1 ||| st.2 else st.1
          (patVal, st.2 >>> 1))
        (a, idx)).1.testBit p = true := by
    intro xs
    induction xs with
    | nil => intro a idx ha; exact ha
    | cons x xs ih =>
        intro a idx ha
        simp only [List.foldl_cons]
        refine ih _ _ ?_
        by_cases hx : pat x = false
        · simp [hx, Nat.testBit_or, ha]
        · simp [hx, ha]
  cases p with
  | zero => omega
  | succ p' =>
      have hTest : (literalFpsPattern pat).testBit (p' + 1) = true := by
        unfold literalFpsPattern
        have hRange : List.finRange (p' + 1) = ⟨0, hp⟩ :: (List.finRange p').map Fin.succ := by
          simp [List.finRange_succ]
        rw [hRange, List.foldl_cons]
        simp only [hZero0, ↓reduceIte, Nat.zero_or, Nat.shiftLeft_eq, one_mul]
        refine hBit _ (2 ^ (p' + 1)) _ ?_
        simp
      have hMod : (literalFpsPattern pat / 2 ^ (p' + 1)) % 2 = 1 := by
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hTest
      have hDivNe : literalFpsPattern pat / 2 ^ (p' + 1) ≠ 0 := by
        intro h0
        simp [h0] at hMod
      have hDivPos : 0 < literalFpsPattern pat / 2 ^ (p' + 1) := Nat.pos_of_ne_zero hDivNe
      exact (Nat.div_pos_iff.mp hDivPos).2

/-- Formalization note (`fig:fps`, `main.tex:647` vs `main.tex:518,545,558`): pairing inverted-bit
patterns (`1` for all-zero vectors, `0` for non-zero vectors) with the prose code table skips
non-zero vectors and fails to compute `A * B`. -/
theorem invertedPolarity_fails_correctness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℤ) (B : Matrix (Fin 1) (Fin (1 * (2 * 1))) ℤ),
      (mmmWithFpsM
        (fun _ : Fin (1 * 1) ↦ BitString.equivFin 2 (fun b ↦ !(rowPattern B 0 0 b)))
        0 A B).ret ≠ A * B := by
  let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 1) (Fin (1 * (2 * 1))) ℤ :=
    Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro hEq
  have hEntry :
      (mmmWithFpsM
        (fun _ : Fin (1 * 1) ↦ BitString.equivFin 2 (fun b ↦ !(rowPattern B 0 0 b)))
        0 A B).ret 0 0 = (A * B) 0 0 :=
    congrFun (congrFun hEq 0) 0
  have hRHS : (A * B) 0 0 = 1 := by
    simp [A, B, Matrix.mul_apply]
  have hPat0 : rowPattern B 0 0 0 = true := by
    rw [rowPattern_apply, regionVecNonZero_eq_vecNonZero, vecNonZero_eq_true_iff]
    refine ⟨0, ?_⟩
    rw [asVecMatrix_apply, regionColCast_finProd]
    have hVal : (colIndex (r := 1) (p := 2) (v := 1) 0 0 0 : ℕ) = 0 := by
      simp [colIndex_val]
    simp only [B, Matrix.of_apply, hVal, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  have hRange1 : List.finRange 1 = [0] := rfl
  have hLHS :
      (mmmWithFpsM
        (fun _ : Fin (1 * 1) ↦ BitString.equivFin 2 (fun b ↦ !(rowPattern B 0 0 b)))
        0 A B).ret 0 0 = 0 := by
    unfold mmmWithFpsM mmmRowStepM
    rw [hRange1]
    simp only [foldlTimeM_cons, foldlTimeM_nil, TimeM.ret_bind, TimeM.ret_pure,
      A, Matrix.of_apply, one_ne_zero, ↓reduceIte, codeTable, Equiv.symm_apply_apply]
    have h00 : (0 : Fin (1 * (2 * 1))) = finProdFinEquiv ((0 : Fin 1), (0 : Fin (2 * 1))) := by
      decide
    have hOff0 : (0 : Fin (2 * 1)) = finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) := by
      decide
    rw [h00, updateRowRegion_apply]
    simp only [and_self, ↓reduceIte]
    rw [hOff0, patternKernel_ret_apply, hPat0]
    simp [rowRegion_apply]
  omega

end Papers.arxiv_2402_14118
