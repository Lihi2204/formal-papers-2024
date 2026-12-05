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
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2402_14118.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Background Matrix Multiplication Baselines and Recursive Blocking

Formalization of the baseline dense, cache-oblivious recursive, `A`-masked, and vectorized matrix
multiplication algorithms from Sections 2 and 3 of *Masked Matrix Multiplication for Emergent
Sparsity* (`arXiv:2402.14118`, `main.tex:392-513`).

## Main definitions

- `matrixMultiplySimpleM`: triple-loop `(i, k, j)` row-major dense matrix multiplication
  (`fig:mat-simple`, `main.tex:397-411`).
- `splitHalfEquiv`, `quadUL`, `quadUR`, `quadLL`, `quadLR`, `assembleQuads`, `recursiveMM`:
  cache-oblivious 4-quadrant / 8-multiplication recursive matrix multiplication parameterized over
  any base kernel (`fig:mat-recursive`, `main.tex:414-442`).
- `maskAMulM`: scalar row-skipping multiplication avoiding zero entries of `A`
  (`fig:mask_A`, `main.tex:462-485`).
- `denseVecMulM`, `maskAVecMulM`: vectorized dense and `A`-masked baselines
  (`fig:vector_base`, `main.tex:502-513`).

## Main results

- `matrixMultiplySimpleM_ret`, `matrixMultiplySimpleM_time`, `matrixMultiplySimpleM_time_square`:
  exact correctness `C + A * B` and `m * k * n` (`n ^ 3` for square matrices) FMA count.
- `recursiveMM_ret`, `recursiveMM_simple_ret`, `recursiveMM_simple_time`: exact correctness for
  any sound base kernel (including `matrixMultiplySimpleM` and MMM) and exact `(2 ^ d) ^ 3` FMA
  count for recursive dense multiplication.
- `maskAMulM_ret`, `maskAMulM_time`, `denseVecMulM_ret`, `denseVecMulM_time`, `maskAVecMulM_ret`,
  `maskAVecMulM_time`: exact correctness and work counts of the `A`-masked and vectorized
  baselines.
-/

public section

namespace Papers.arxiv_2402_14118

open Cslib.Algorithms.Lean

/-! ### Generic Fold-Accumulation Helpers -/

/-- Left-folding additive increments over a list adds their mapped sum. -/
theorem foldl_add_list {α β : Type*} [AddMonoid α] (g : β → α) (init : α) (xs : List β) :
    xs.foldl (fun acc x ↦ acc + g x) init = init + (xs.map g).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

/-! ### Simple Dense Triple-Loop Multiplication (`fig:mat-simple`) -/

/-- Matrix with a single entry `val` at `(i, j)` and `0` elsewhere. -/
private def singleMatrix {m n : ℕ} {R : Type*} [Zero R] (i : Fin m) (j : Fin n) (val : R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then val else 0

/-- Simple dense triple-loop `(i, k, j)` row-major matrix multiplication
(`fig:mat-simple`, `main.tex:397-411`), instrumented in `TimeM ℕ` by scalar FMA count. -/
def matrixMultiplySimpleM {m k n : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    TimeM ℕ (Matrix (Fin m) (Fin n) R) :=
  foldlTimeM
    (fun accI i ↦
      foldlTimeM
        (fun accK r ↦
          foldlTimeM
            (fun accJ j ↦ do
              TimeM.tick 1
              pure (accJ + singleMatrix i j (A i r * B r j)))
            accK (List.finRange n))
        accI (List.finRange k))
    C (List.finRange m)

private theorem rowRankOne_sum {m n : ℕ} {R : Type*} [Semiring R]
    (i : Fin m) (a : R) (bRow : Fin n → R) (i' : Fin m) (j' : Fin n) :
    (∑ j : Fin n, singleMatrix i j (a * bRow j)) i' j' =
      if i' = i then a * bRow j' else 0 := by
  rw [Matrix.sum_apply]
  by_cases hi : i' = i
  · subst hi
    simp [singleMatrix]
  · simp [singleMatrix, hi]

private theorem sum_row_ite_eq {m k n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) (i' : Fin m) (j' : Fin n) :
    (∑ i : Fin m, ∑ r : Fin k, if i' = i then A i r * B r j' else 0) = (A * B) i' j' := by
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

private theorem sum_singleMatrix_eq {m k n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) (i' : Fin m) (j' : Fin n) :
    (∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin n, singleMatrix i j (A i r * B r j)) i' j' =
      (A * B) i' j' := by
  rw [← sum_row_ite_eq A B i' j']
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.sum_apply]
  exact rowRankOne_sum i (A i r) (B r) i' j'

/-- Functional correctness of `matrixMultiplySimpleM` (`fig:mat-simple`, `main.tex:397-411`):
computes `C + A * B`. -/
theorem matrixMultiplySimpleM_ret {m k n : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    (matrixMultiplySimpleM C A B).ret = C + A * B := by
  unfold matrixMultiplySimpleM
  rw [foldlTimeM_ret]
  have hInner :
      ∀ (accI : Matrix (Fin m) (Fin n) R) (i : Fin m),
        (foldlTimeM
          (fun accK r ↦
            foldlTimeM
              (fun accJ j ↦ do
                TimeM.tick 1
                pure (accJ + singleMatrix i j (A i r * B r j)))
              accK (List.finRange n))
          accI (List.finRange k)).ret =
          accI + ∑ r : Fin k, ∑ j : Fin n, singleMatrix i j (A i r * B r j) := by
    intro accI i
    rw [foldlTimeM_ret]
    have hStep :
        ∀ (accK : Matrix (Fin m) (Fin n) R) (r : Fin k),
          (foldlTimeM
            (fun accJ j ↦ do
              TimeM.tick 1
              pure (accJ + singleMatrix i j (A i r * B r j)))
            accK (List.finRange n)).ret =
            accK + ∑ j : Fin n, singleMatrix i j (A i r * B r j) := by
      intro accK r
      rw [foldlTimeM_ret]
      have hJ :
          (fun a (j : Fin n) ↦
            ((do TimeM.tick 1; pure (a + singleMatrix i j (A i r * B r j))) :
              TimeM ℕ (Matrix (Fin m) (Fin n) R)).ret) =
            fun a j ↦ a + singleMatrix i j (A i r * B r j) := by
        funext a j
        simp
      rw [hJ, foldl_add_list, ← Fin.sum_univ_def]
    simp_rw [hStep]
    rw [foldl_add_list, ← Fin.sum_univ_def]
  simp_rw [hInner]
  rw [foldl_add_list, ← Fin.sum_univ_def]
  ext i' j'
  rw [Matrix.add_apply, Matrix.add_apply, sum_singleMatrix_eq]

/-- Starting from `C = 0`, `matrixMultiplySimpleM` computes `A * B`. -/
theorem matrixMultiplySimpleM_ret_zero {m k n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    (matrixMultiplySimpleM 0 A B).ret = A * B := by
  rw [matrixMultiplySimpleM_ret, zero_add]

/-- Exact scalar FMA count of `matrixMultiplySimpleM`: `m * k * n`. -/
theorem matrixMultiplySimpleM_time {m k n : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    (matrixMultiplySimpleM C A B).time = m * k * n := by
  unfold matrixMultiplySimpleM
  have hJ : ∀ (i : Fin m) (r : Fin k) (accK : Matrix (Fin m) (Fin n) R),
      (foldlTimeM
        (fun accJ j ↦ do
          TimeM.tick 1
          pure (accJ + singleMatrix i j (A i r * B r j)))
        accK (List.finRange n)).time = n := by
    intro i r accK
    rw [foldlTimeM_time_of_indep _ (fun _ ↦ 1) (fun _ _ ↦ by simp) accK (List.finRange n)]
    rw [← Fin.sum_univ_def]
    simp
  have hK : ∀ (i : Fin m) (accI : Matrix (Fin m) (Fin n) R),
      (foldlTimeM
        (fun accK r ↦
          foldlTimeM
            (fun accJ j ↦ do
              TimeM.tick 1
              pure (accJ + singleMatrix i j (A i r * B r j)))
            accK (List.finRange n))
        accI (List.finRange k)).time = k * n := by
    intro i accI
    rw [foldlTimeM_time_of_indep _ (fun _ ↦ n) (fun a r ↦ hJ i r a) accI (List.finRange k)]
    rw [← Fin.sum_univ_def]
    simp
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ k * n) (fun a i ↦ hK i a) C (List.finRange m)]
  rw [← Fin.sum_univ_def]
  simp [mul_assoc]

/-- For `n × n` square matrices, `matrixMultiplySimpleM` executes exactly `n ^ 3` scalar FMAs
(`main.tex:442`). -/
theorem matrixMultiplySimpleM_time_square {n : ℕ} {R : Type*} [Semiring R]
    (C A B : Matrix (Fin n) (Fin n) R) :
    (matrixMultiplySimpleM C A B).time = n ^ 3 := by
  rw [matrixMultiplySimpleM_time]
  ring

/-! ### Recursive Cache-Oblivious 4-Quadrant Multiplication (`fig:mat-recursive`) -/

/-- Canonical equivalence splitting `Fin (2 ^ (d + 1))` into upper (`Sum.inl`) and lower
(`Sum.inr`) halves of size `2 ^ d`. -/
def splitHalfEquiv (d : ℕ) : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

/-- Upper-left `2 ^ d × 2 ^ d` quadrant (`UL`) of a `2 ^ (d + 1) × 2 ^ (d + 1)` matrix. -/
def quadUL {d : ℕ} {R : Type*} (M : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) R) :
    Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R :=
  (M.submatrix (splitHalfEquiv d) (splitHalfEquiv d)).toBlocks₁₁

/-- Upper-right `2 ^ d × 2 ^ d` quadrant (`UR`). -/
def quadUR {d : ℕ} {R : Type*} (M : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) R) :
    Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R :=
  (M.submatrix (splitHalfEquiv d) (splitHalfEquiv d)).toBlocks₁₂

/-- Lower-left `2 ^ d × 2 ^ d` quadrant (`LL`). -/
def quadLL {d : ℕ} {R : Type*} (M : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) R) :
    Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R :=
  (M.submatrix (splitHalfEquiv d) (splitHalfEquiv d)).toBlocks₂₁

/-- Lower-right `2 ^ d × 2 ^ d` quadrant (`LR`). -/
def quadLR {d : ℕ} {R : Type*} (M : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) R) :
    Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R :=
  (M.submatrix (splitHalfEquiv d) (splitHalfEquiv d)).toBlocks₂₂

/-- Reassemble four `2 ^ d × 2 ^ d` quadrants into a `2 ^ (d + 1) × 2 ^ (d + 1)` matrix using
Mathlib's `Matrix.fromBlocks`. -/
def assembleQuads {d : ℕ} {R : Type*}
    (ul ur ll lr : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R) :
    Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) R :=
  (Matrix.fromBlocks ul ur ll lr).submatrix (splitHalfEquiv d).symm (splitHalfEquiv d).symm

/-- Reassembling the four quadrants of `M` recovers `M`. -/
theorem assembleQuads_quads {d : ℕ} {R : Type*}
    (M : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) R) :
    assembleQuads (quadUL M) (quadUR M) (quadLL M) (quadLR M) = M := by
  unfold assembleQuads quadUL quadUR quadLL quadLR
  rw [Matrix.fromBlocks_toBlocks]
  ext i j
  simp [Matrix.submatrix_apply]

/-- Quadrant-block expansion of `C + A * B` via `Matrix.fromBlocks_multiply`. -/
theorem add_mul_eq_assembleQuads {d : ℕ} {R : Type*} [Semiring R]
    (C A B : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) R) :
    C + A * B =
      assembleQuads
        (quadUL C + quadUL A * quadUL B + quadUR A * quadLL B)
        (quadUR C + quadUL A * quadUR B + quadUR A * quadLR B)
        (quadLL C + quadLL A * quadUL B + quadLR A * quadLL B)
        (quadLR C + quadLL A * quadUR B + quadLR A * quadLR B) := by
  let e := splitHalfEquiv d
  have hC : C.submatrix e e = Matrix.fromBlocks (quadUL C) (quadUR C) (quadLL C) (quadLR C) :=
    (Matrix.fromBlocks_toBlocks _).symm
  have hA : A.submatrix e e = Matrix.fromBlocks (quadUL A) (quadUR A) (quadLL A) (quadLR A) :=
    (Matrix.fromBlocks_toBlocks _).symm
  have hB : B.submatrix e e = Matrix.fromBlocks (quadUL B) (quadUR B) (quadLL B) (quadLR B) :=
    (Matrix.fromBlocks_toBlocks _).symm
  have hSub :
      (C + A * B).submatrix e e =
        Matrix.fromBlocks
          (quadUL C + quadUL A * quadUL B + quadUR A * quadLL B)
          (quadUR C + quadUL A * quadUR B + quadUR A * quadLR B)
          (quadLL C + quadLL A * quadUL B + quadLR A * quadLL B)
          (quadLR C + quadLL A * quadUR B + quadLR A * quadLR B) := by
    have hAdd : (C + A * B).submatrix e e = C.submatrix e e + (A * B).submatrix e e := rfl
    rw [hAdd, ← Matrix.submatrix_mul_equiv A B e e e, hC, hA, hB,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [add_assoc]
  unfold assembleQuads
  rw [← hSub]
  ext i j
  simp [Matrix.submatrix_apply, e]

/-- Cache-oblivious recursive matrix multiplication (`fig:mat-recursive`, `main.tex:414-440`):
recursively partitions `2 ^ d × 2 ^ d` matrices into four quadrants and executes the exact 8
recursive sub-matrix multiplications down to `d ≤ threshold`, calling `base` at the leaves. -/
def recursiveMM {R : Type*}
    (threshold : ℕ)
    (base : ∀ d : ℕ,
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      TimeM ℕ (Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R)) :
    ∀ d : ℕ,
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      TimeM ℕ (Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R)
  | 0, C, A, B => base 0 C A B
  | d + 1, C, A, B =>
      if d + 1 ≤ threshold then
        base (d + 1) C A B
      else do
        let ul₁ ← recursiveMM threshold base d (quadUL C) (quadUL A) (quadUL B)
        let ll₁ ← recursiveMM threshold base d (quadLL C) (quadLL A) (quadUL B)
        let ur₁ ← recursiveMM threshold base d (quadUR C) (quadUL A) (quadUR B)
        let lr₁ ← recursiveMM threshold base d (quadLR C) (quadLL A) (quadUR B)
        let ul₂ ← recursiveMM threshold base d ul₁ (quadUR A) (quadLL B)
        let ll₂ ← recursiveMM threshold base d ll₁ (quadLR A) (quadLL B)
        let ur₂ ← recursiveMM threshold base d ur₁ (quadUR A) (quadLR B)
        let lr₂ ← recursiveMM threshold base d lr₁ (quadLR A) (quadLR B)
        pure (assembleQuads ul₂ ur₂ ll₂ lr₂)

/-- Functional correctness of `recursiveMM` (`fig:mat-recursive`, `main.tex:414-440`): for any
base kernel computing `C + A * B` (such as `matrixMultiplySimpleM` or MMM), `recursiveMM` computes
`C + A * B` identically at every scale `2 ^ d` and every threshold. -/
theorem recursiveMM_ret {R : Type*} [Semiring R]
    (threshold : ℕ)
    (base : ∀ d : ℕ,
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R →
      TimeM ℕ (Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R))
    (hbase : ∀ d C A B, (base d C A B).ret = C + A * B) :
    ∀ (d : ℕ) (C A B : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R),
      (recursiveMM threshold base d C A B).ret = C + A * B
  | 0, C, A, B => hbase 0 C A B
  | d + 1, C, A, B => by
      unfold recursiveMM
      split_ifs with h
      · exact hbase (d + 1) C A B
      · have ih := recursiveMM_ret threshold base hbase d
        simp only [TimeM.ret_bind, TimeM.ret_pure, ih]
        exact (add_mul_eq_assembleQuads C A B).symm

/-- Recursive dense matrix multiplication with `matrixMultiplySimpleM` at the threshold leaves
computes `C + A * B`. -/
theorem recursiveMM_simple_ret {R : Type*} [Semiring R]
    (threshold d : ℕ) (C A B : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R) :
    (recursiveMM threshold (fun _ ↦ matrixMultiplySimpleM) d C A B).ret = C + A * B :=
  recursiveMM_ret threshold (fun _ ↦ matrixMultiplySimpleM)
    (fun _ ↦ matrixMultiplySimpleM_ret) d C A B

/-- Exact scalar FMA count of recursive dense matrix multiplication (`fig:mat-recursive`,
`main.tex:442`): executes exactly `(2 ^ d) ^ 3` scalar FMAs regardless of recursion threshold
(since `8 * (2 ^ d) ^ 3 = (2 ^ (d + 1)) ^ 3`). -/
theorem recursiveMM_simple_time {R : Type*} [Semiring R] (threshold : ℕ) :
    ∀ (d : ℕ) (C A B : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) R),
      (recursiveMM threshold (fun _ ↦ matrixMultiplySimpleM) d C A B).time = (2 ^ d) ^ 3
  | 0, C, A, B => by
      simpa [recursiveMM] using matrixMultiplySimpleM_time_square C A B
  | d + 1, C, A, B => by
      unfold recursiveMM
      split_ifs with h
      · exact matrixMultiplySimpleM_time_square C A B
      · have ih := recursiveMM_simple_time (R := R) threshold d
        simp only [TimeM.time_bind, TimeM.time_pure, ih]
        ring

/-! ### `A`-Masked Row-Skipping Multiplication (`fig:mask_A`) -/

/-- Matrix multiplication skipping zero entries of `A` in the middle loop
(`fig:mask_A`, `main.tex:462-485`), instrumented by scalar FMA count. -/
def maskAMulM {m k n : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    TimeM ℕ (Matrix (Fin m) (Fin n) R) :=
  foldlTimeM
    (fun accI i ↦
      foldlTimeM
        (fun accK r ↦
          if A i r = 0 then
            pure accK
          else
            foldlTimeM
              (fun accJ j ↦ do
                TimeM.tick 1
                pure (accJ + singleMatrix i j (A i r * B r j)))
              accK (List.finRange n))
        accI (List.finRange k))
    C (List.finRange m)

/-- Functional correctness of `maskAMulM` (`fig:mask_A`, `main.tex:462-485`): skipping rows when
`A[i, r] = 0` computes `C + A * B` identically. -/
theorem maskAMulM_ret {m k n : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    (maskAMulM C A B).ret = C + A * B := by
  unfold maskAMulM
  rw [foldlTimeM_ret]
  have hInner :
      ∀ (accI : Matrix (Fin m) (Fin n) R) (i : Fin m),
        (foldlTimeM
          (fun accK r ↦
            if A i r = 0 then
              pure accK
            else
              foldlTimeM
                (fun accJ j ↦ do
                  TimeM.tick 1
                  pure (accJ + singleMatrix i j (A i r * B r j)))
                accK (List.finRange n))
          accI (List.finRange k)).ret =
          accI + ∑ r : Fin k, ∑ j : Fin n, singleMatrix i j (A i r * B r j) := by
    intro accI i
    rw [foldlTimeM_ret]
    have hStep :
        ∀ (accK : Matrix (Fin m) (Fin n) R) (r : Fin k),
          (if A i r = 0 then
            pure accK
          else
            foldlTimeM
              (fun accJ j ↦ do
                TimeM.tick 1
                pure (accJ + singleMatrix i j (A i r * B r j)))
              accK (List.finRange n)).ret =
            accK + ∑ j : Fin n, singleMatrix i j (A i r * B r j) := by
      intro accK r
      by_cases h0 : A i r = 0
      · simp only [h0, ↓reduceIte, TimeM.ret_pure, zero_mul]
        have hZero : (∑ j : Fin n, singleMatrix i j (0 : R)) = 0 := by
          ext i' j'
          simp [singleMatrix]
        rw [hZero, add_zero]
      · simp only [h0, ↓reduceIte]
        rw [foldlTimeM_ret]
        have hJ :
            (fun a (j : Fin n) ↦
              ((do TimeM.tick 1; pure (a + singleMatrix i j (A i r * B r j))) :
                TimeM ℕ (Matrix (Fin m) (Fin n) R)).ret) =
              fun a j ↦ a + singleMatrix i j (A i r * B r j) := by
          funext a j
          simp
        rw [hJ, foldl_add_list, ← Fin.sum_univ_def]
    simp_rw [hStep]
    rw [foldl_add_list, ← Fin.sum_univ_def]
  simp_rw [hInner]
  rw [foldl_add_list, ← Fin.sum_univ_def]
  ext i' j'
  rw [Matrix.add_apply, Matrix.add_apply, sum_singleMatrix_eq]

/-- Exact scalar FMA count of `maskAMulM` (`fig:mask_A`): `nnz A * n`. -/
theorem maskAMulM_time {m k n : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    (maskAMulM C A B).time = nnz A * n := by
  unfold maskAMulM
  have hStep : ∀ (i : Fin m) (r : Fin k) (accK : Matrix (Fin m) (Fin n) R),
      (if A i r = 0 then
        pure accK
      else
        foldlTimeM
          (fun accJ j ↦ do
            TimeM.tick 1
            pure (accJ + singleMatrix i j (A i r * B r j)))
          accK (List.finRange n)).time = if A i r ≠ 0 then n else 0 := by
    intro i r accK
    by_cases h0 : A i r = 0
    · simp [h0, TimeM.time_pure]
    · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [foldlTimeM_time_of_indep _ (fun _ ↦ 1) (fun _ _ ↦ by simp) accK (List.finRange n)]
      rw [← Fin.sum_univ_def]
      simp
  have hRow : ∀ (i : Fin m) (accI : Matrix (Fin m) (Fin n) R),
      (foldlTimeM
        (fun accK r ↦
          if A i r = 0 then
            pure accK
          else
            foldlTimeM
              (fun accJ j ↦ do
                TimeM.tick 1
                pure (accJ + singleMatrix i j (A i r * B r j)))
              accK (List.finRange n))
        accI (List.finRange k)).time = nnzRow A i * n := by
    intro i accI
    rw [foldlTimeM_time_of_indep _ (fun r ↦ if A i r ≠ 0 then n else 0)
      (fun a r ↦ hStep i r a) accI (List.finRange k)]
    rw [← Fin.sum_univ_def, nnzRow_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h0 : A i r = 0 <;> simp [h0]
  rw [foldlTimeM_time_of_indep _ (fun i ↦ nnzRow A i * n)
    (fun a i ↦ hRow i a) C (List.finRange m)]
  rw [← Fin.sum_univ_def, nnz_eq_sum_nnzRow, Finset.sum_mul]

/-! ### Vectorized Dense and `A`-Masked Baselines (`fig:vector_base`) -/

/-- Matrix with one length-`v` vector increment `a * bRow` in row `i`, vector slot `q`. -/
private def vecBlockMatrix {m nVec v : ℕ} {R : Type*} [Zero R] [Mul R]
    (i : Fin m) (q : Fin nVec) (a : R) (bRow : Fin (nVec * v) → R) :
    Matrix (Fin m) (Fin (nVec * v)) R :=
  Matrix.of fun i' j ↦
    if i' = i ∧ (finProdFinEquiv.symm j).1 = q then a * bRow j else 0

/-- Base vectorized row multiplication loop (`fig:vector_base`, `main.tex:502-513`): iterates
over all `nVec` length-`v` vectors in row `i`, ticking `1` vector FMA per vector. -/
def vecRowLoopM {m nVec v : ℕ} {R : Type*} [Semiring R]
    (i : Fin m) (a : R) (bRow : Fin (nVec * v) → R)
    (C : Matrix (Fin m) (Fin (nVec * v)) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (nVec * v)) R) :=
  foldlTimeM
    (fun acc q ↦ do
      TimeM.tick 1
      pure (acc + vecBlockMatrix i q a bRow))
    C (List.finRange nVec)

/-- Return value of `vecRowLoopM`: adds `a * bRow j` across row `i`. -/
theorem vecRowLoopM_ret {m nVec v : ℕ} {R : Type*} [Semiring R]
    (i : Fin m) (a : R) (bRow : Fin (nVec * v) → R)
    (C : Matrix (Fin m) (Fin (nVec * v)) R) :
    (vecRowLoopM i a bRow C).ret =
      C + Matrix.of fun i' j ↦ if i' = i then a * bRow j else 0 := by
  unfold vecRowLoopM
  rw [foldlTimeM_ret]
  have hStep :
      (fun acc (q : Fin nVec) ↦
        ((do TimeM.tick 1; pure (acc + vecBlockMatrix i q a bRow)) :
          TimeM ℕ (Matrix (Fin m) (Fin (nVec * v)) R)).ret) =
        fun acc q ↦ acc + vecBlockMatrix i q a bRow := by
    funext acc q
    simp
  rw [hStep, foldl_add_list, ← Fin.sum_univ_def]
  ext i' j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, vecBlockMatrix]
  by_cases hi : i' = i
  · subst hi
    simp only [true_and, ↓reduceIte]
    rw [Finset.sum_ite_eq Finset.univ (finProdFinEquiv.symm j).1]
    simp
  · simp [hi]

/-- Exact vector FMA count of `vecRowLoopM`: `nVec`. -/
theorem vecRowLoopM_time {m nVec v : ℕ} {R : Type*} [Semiring R]
    (i : Fin m) (a : R) (bRow : Fin (nVec * v) → R)
    (C : Matrix (Fin m) (Fin (nVec * v)) R) :
    (vecRowLoopM i a bRow C).time = nVec := by
  unfold vecRowLoopM
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ 1) (fun _ _ ↦ by simp) C (List.finRange nVec)]
  rw [← Fin.sum_univ_def]
  simp

/-- Dense vectorized matrix multiplication using `vecRowLoopM` (`fig:vector_base`). -/
def denseVecMulM {m k nVec v : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin (nVec * v)) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (nVec * v)) R) :=
  foldlTimeM
    (fun accI i ↦
      foldlTimeM
        (fun accK r ↦ vecRowLoopM i (A i r) (B r) accK)
        accI (List.finRange k))
    C (List.finRange m)

/-- `A`-masked vectorized matrix multiplication (`fig:mask_A` + `fig:vector_base`). -/
def maskAVecMulM {m k nVec v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (nVec * v)) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    TimeM ℕ (Matrix (Fin m) (Fin (nVec * v)) R) :=
  foldlTimeM
    (fun accI i ↦
      foldlTimeM
        (fun accK r ↦
          if A i r = 0 then pure accK else vecRowLoopM i (A i r) (B r) accK)
        accI (List.finRange k))
    C (List.finRange m)

/-- Functional correctness of `denseVecMulM`: computes `C + A * B`. -/
theorem denseVecMulM_ret {m k nVec v : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin (nVec * v)) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    (denseVecMulM C A B).ret = C + A * B := by
  unfold denseVecMulM
  rw [foldlTimeM_ret]
  have hI : ∀ (accI : Matrix (Fin m) (Fin (nVec * v)) R) (i : Fin m),
      (foldlTimeM (fun accK r ↦ vecRowLoopM i (A i r) (B r) accK) accI (List.finRange k)).ret =
        accI + ∑ r : Fin k, Matrix.of fun i' j ↦ if i' = i then A i r * B r j else 0 := by
    intro accI i
    rw [foldlTimeM_ret]
    simp_rw [vecRowLoopM_ret]
    rw [foldl_add_list, ← Fin.sum_univ_def]
  simp_rw [hI]
  rw [foldl_add_list, ← Fin.sum_univ_def]
  ext i' j
  rw [Matrix.add_apply, Matrix.add_apply, ← sum_row_ite_eq A B i' j]
  simp only [Matrix.sum_apply, Matrix.of_apply]

/-- Exact vector FMA count of `denseVecMulM`: `m * k * nVec`. -/
theorem denseVecMulM_time {m k nVec v : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin (nVec * v)) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    (denseVecMulM C A B).time = m * k * nVec := by
  unfold denseVecMulM
  have hI : ∀ (i : Fin m) (accI : Matrix (Fin m) (Fin (nVec * v)) R),
      (foldlTimeM (fun accK r ↦ vecRowLoopM i (A i r) (B r) accK)
        accI (List.finRange k)).time = k * nVec := by
    intro i accI
    rw [foldlTimeM_time_of_indep _ (fun _ ↦ nVec) (fun a r ↦ vecRowLoopM_time i (A i r) (B r) a)]
    rw [← Fin.sum_univ_def]
    simp
  rw [foldlTimeM_time_of_indep _ (fun _ ↦ k * nVec) (fun a i ↦ hI i a)]
  rw [← Fin.sum_univ_def]
  simp [mul_assoc]

/-- Functional correctness of `maskAVecMulM`: computes `C + A * B`. -/
theorem maskAVecMulM_ret {m k nVec v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (nVec * v)) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    (maskAVecMulM C A B).ret = C + A * B := by
  unfold maskAVecMulM
  rw [foldlTimeM_ret]
  have hI : ∀ (accI : Matrix (Fin m) (Fin (nVec * v)) R) (i : Fin m),
      (foldlTimeM
        (fun accK r ↦ if A i r = 0 then pure accK else vecRowLoopM i (A i r) (B r) accK)
        accI (List.finRange k)).ret =
        accI + ∑ r : Fin k, Matrix.of fun i' j ↦ if i' = i then A i r * B r j else 0 := by
    intro accI i
    rw [foldlTimeM_ret]
    have hStep : ∀ (accK : Matrix (Fin m) (Fin (nVec * v)) R) (r : Fin k),
        (if A i r = 0 then pure accK else vecRowLoopM i (A i r) (B r) accK).ret =
          accK + Matrix.of fun i' j ↦ if i' = i then A i r * B r j else 0 := by
      intro accK r
      by_cases h0 : A i r = 0
      · simp only [h0, ↓reduceIte, TimeM.ret_pure, zero_mul]
        ext i' j
        simp
      · simp only [h0, ↓reduceIte, vecRowLoopM_ret]
    simp_rw [hStep]
    rw [foldl_add_list, ← Fin.sum_univ_def]
  simp_rw [hI]
  rw [foldl_add_list, ← Fin.sum_univ_def]
  ext i' j
  rw [Matrix.add_apply, Matrix.add_apply, ← sum_row_ite_eq A B i' j]
  simp only [Matrix.sum_apply, Matrix.of_apply]

/-- Exact vector FMA count of `maskAVecMulM`: `nnz A * nVec`. -/
theorem maskAVecMulM_time {m k nVec v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (nVec * v)) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    (maskAVecMulM C A B).time = nnz A * nVec := by
  unfold maskAVecMulM
  have hStep : ∀ (i : Fin m) (r : Fin k) (accK : Matrix (Fin m) (Fin (nVec * v)) R),
      (if A i r = 0 then pure accK else vecRowLoopM i (A i r) (B r) accK).time =
        if A i r ≠ 0 then nVec else 0 := by
    intro i r accK
    by_cases h0 : A i r = 0
    · simp [h0, TimeM.time_pure]
    · simp [h0, vecRowLoopM_time]
  have hRow : ∀ (i : Fin m) (accI : Matrix (Fin m) (Fin (nVec * v)) R),
      (foldlTimeM
        (fun accK r ↦ if A i r = 0 then pure accK else vecRowLoopM i (A i r) (B r) accK)
        accI (List.finRange k)).time = nnzRow A i * nVec := by
    intro i accI
    rw [foldlTimeM_time_of_indep _ (fun r ↦ if A i r ≠ 0 then nVec else 0)
      (fun a r ↦ hStep i r a)]
    rw [← Fin.sum_univ_def, nnzRow_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h0 : A i r = 0 <;> simp [h0]
  rw [foldlTimeM_time_of_indep _ (fun i ↦ nnzRow A i * nVec) (fun a i ↦ hRow i a)]
  rw [← Fin.sum_univ_def, nnz_eq_sum_nnzRow, Finset.sum_mul]

end Papers.arxiv_2402_14118
