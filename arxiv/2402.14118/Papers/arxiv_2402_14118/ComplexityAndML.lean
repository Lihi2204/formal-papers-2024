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

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2402_14118.Background
public import Papers.arxiv_2402_14118.Defs
public import Papers.arxiv_2402_14118.MMMCorrectness
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import CslibFrontier.Probability.PMF.Bool
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Hierarchy, Amortization, Random-Sparsity Expectation, and Deja Vu Sparse MLP

Analytical work bounds, asymptotic preprocessing amortization, base-vector coarsening tradeoffs,
probabilistic expected FMA counts under independent random sparsity, Deja Vu sparse MLP
structural theorems, and non-vacuity witnesses for *Masked Matrix Multiplication for Emergent
Sparsity* (`arXiv:2402.14118`, Sections 3 and 4, `main.tex:617-699,747-965`).

## Main definitions

- `preprocessWork`, `denseWork`: square `n × n` preprocessing (`n ^ 2`) and dense multiplication
  (`n ^ 3`) work functions (`main.tex:621,827`).
- `coarseMatrix`: reindexing grouping `g` consecutive base vectors of width `v` into super-vectors
  of width `g * v` (`main.tex:691`).
- `bernoulliMaskDist`, `maskFmaCount`: independent Bernoulli sparsity distribution via
  `Cslib.Probability.PMF.pi` and `PMF.bernoulli` (`main.tex:458,749`).
- `colMask`, `relu`, `gelu`, `mlpSparse`: Deja Vu sparse MLP formulation
  `MLP_{SM}(Y) = σ(Y W^1_{SM}) (W^2_{SM})^T` using `TauCeti.Real.erf` (Eq. (1), `main.tex:935-941`).

## Main results

- `mmmFmaCount_le_maskA`, `maskA_le_denseVec`, `mmmFmaCount_le_B_bound`,
  `mmmM_time_le_maskAVecMulM_time`, `mmmFmaCount_lt_maskA_iff`: complete work-reduction hierarchy
  and sharp strict-reduction characterization.
- `preprocessWork_isBigO_sq`, `denseWork_isTheta_cube`, `preprocess_over_dense_tendsto_zero`,
  `preprocess_over_dense_lt`: `O(n^2)` vs. `Θ(n^3)` asymptotic preprocessing amortization.
- `mmmFmaCount_fine_le_coarse`, `coarse_indirectCalls_eq`, `coarsening_strict_increase_witness`:
  base-vector coarsening tradeoff (`main.tex:691`).
- `maskFmaCount_eq_mmmFmaCount`, `expected_mmmFmaCount_eq`, `expected_mmmFmaCount_eighty_percent`:
  exact multiplicative expected FMA law `(1 - s_A)(1 - s_B) · m · k · nVec`.
- `mlpSparse_first_colSparse`, `mlpSparse_second_rowSparse`, `mlpSparse_apply_eq_sum_active`,
  `mlpSparse_eq_mmm`, `mlpSparse_gelu_mmmFmaCount_le`, `mlpSparse_relu_mmmFmaCount_le`: structural
  sparsity and MMM work bounds for Deja Vu MLP layers (Eq. (1), `main.tex:935-941`).
- `nonvacuity_mmm_strict_reduction`, `nonvacuity_mlp_sparse_gelu`: non-degenerate intended-domain
  joint witnesses.
-/

public section

namespace Papers.arxiv_2402_14118

open Asymptotics Filter Topology NNReal
open scoped Matrix
open Cslib.Probability.PMF

/-! ### Work-Reduction Hierarchy and Strict Reduction Characterization -/

/-- MMM never executes more vector FMAs than `A`-masked vectorized multiplication (`fig:mask_A` +
`fig:vector_base`). -/
theorem mmmFmaCount_le_maskA {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    mmmFmaCount A B ≤ nnz A * nVec := by
  rw [mmmFmaCount_eq_sum_cols, nnz_eq_sum_nnzCol, Finset.sum_mul]
  exact Finset.sum_le_sum fun row _ ↦ Nat.mul_le_mul_left (nnzCol A row) (nnzVecRow_le B row)

/-- `A`-masked vectorized multiplication never executes more vector FMAs than dense vectorized
multiplication. -/
theorem maskA_le_denseVec {m k nVec : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) :
    nnz A * nVec ≤ m * k * nVec :=
  Nat.mul_le_mul_right nVec (nnz_le A)

/-- MMM never executes more vector FMAs than dense vectorized multiplication. -/
theorem mmmFmaCount_le_denseVec {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    mmmFmaCount A B ≤ m * k * nVec :=
  le_trans (mmmFmaCount_le_maskA A B) (maskA_le_denseVec A)

/-- Dual sparsity bound: MMM vector FMAs are also bounded by `m * nnzVec B`. -/
theorem mmmFmaCount_le_B_bound {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    mmmFmaCount A B ≤ m * nnzVec B := by
  rw [mmmFmaCount_eq_sum_cols]
  calc
    ∑ row : Fin k, nnzCol A row * nnzVecRow B row
      ≤ ∑ row : Fin k, m * nnzVecRow B row :=
        Finset.sum_le_sum fun row _ ↦ Nat.mul_le_mul_right (nnzVecRow B row) (nnzCol_le A row)
    _ = m * ∑ row : Fin k, nnzVecRow B row := (Finset.mul_sum _ _ _).symm
    _ = m * nnzVec B := by rw [nnzVec_eq_sum]

/-- End-to-end execution-time chain comparing the actual `TimeM` instrumented algorithms:
`mmmM.time ≤ maskAVecMulM.time ≤ denseVecMulM.time`. -/
theorem mmmM_time_le_maskAVecMulM_time {m k r p v : ℕ} {R : Type*} [Semiring R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin (r * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin (r * (p * v))) R) :
    (mmmM C A B).time ≤ (maskAVecMulM (asVecMatrix C) A (asVecMatrix B)).time ∧
      (maskAVecMulM (asVecMatrix C) A (asVecMatrix B)).time ≤
        (denseVecMulM (asVecMatrix C) A (asVecMatrix B)).time := by
  rw [mmmM_time, maskAVecMulM_time, denseVecMulM_time]
  exact ⟨mmmFmaCount_le_maskA A (asVecMatrix B), maskA_le_denseVec A⟩

/-- Sharp characterization of strict work reduction over `A`-masked skipping: MMM executes
strictly fewer vector FMAs than `A`-masked multiplication iff there exists a non-zero entry
`A[i, row] ≠ 0` paired with at least one all-zero length-`v` vector in row `row` of `B`. -/
theorem mmmFmaCount_lt_maskA_iff {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    mmmFmaCount A B < nnz A * nVec ↔
      ∃ (i : Fin m) (row : Fin k) (q : Fin nVec),
        A i row ≠ 0 ∧ vecNonZero B row q = false := by
  rw [mmmFmaCount_eq_sum_cols, nnz_eq_sum_nnzCol, Finset.sum_mul]
  constructor
  · intro hLt
    have hEx : ∃ row ∈ (Finset.univ : Finset (Fin k)),
        nnzCol A row * nnzVecRow B row < nnzCol A row * nVec := by
      by_contra hAll
      push Not at hAll
      exact not_le_of_gt hLt (Finset.sum_le_sum fun row hrow ↦ hAll row hrow)
    rcases hEx with ⟨row, _, hRowLt⟩
    have hColPos : 0 < nnzCol A row := by
      by_contra h0
      have hEq0 : nnzCol A row = 0 := by omega
      simp [hEq0] at hRowLt
    have hVecLt : nnzVecRow B row < nVec := by
      by_contra hGe
      have hLe : nVec ≤ nnzVecRow B row := Nat.le_of_not_lt hGe
      exact not_le_of_gt hRowLt (Nat.mul_le_mul_left (nnzCol A row) hLe)
    have hExI : ∃ i : Fin m, A i row ≠ 0 := by
      by_contra hNone
      push Not at hNone
      have hZero : nnzCol A row = 0 := by
        rw [nnzCol_eq_sum]
        simp [hNone]
      omega
    have hExQ : ∃ q : Fin nVec, vecNonZero B row q = false := by
      by_contra hAllTrue
      push Not at hAllTrue
      have hFull : nnzVecRow B row = nVec := by
        rw [nnzVecRow_eq_sum]
        have h1 : ∀ q : Fin nVec, vecNonZero B row q = true := fun q ↦ by
          cases hq : vecNonZero B row q
          · exact False.elim (hAllTrue q hq)
          · rfl
        simp [h1]
      omega
    rcases hExI with ⟨i, hi⟩
    rcases hExQ with ⟨q, hq⟩
    exact ⟨i, row, q, hi, hq⟩
  · rintro ⟨i, row, q, hi, hq⟩
    have hColPos : 0 < nnzCol A row := by
      rw [nnzCol_eq_sum]
      have hTerm : (if A i row ≠ 0 then 1 else 0) ≤
          ∑ i' : Fin m, if A i' row ≠ 0 then 1 else 0 :=
        Finset.single_le_sum (f := fun i' : Fin m ↦ if A i' row ≠ 0 then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte] at hTerm
      exact lt_of_lt_of_le Nat.zero_lt_one hTerm
    have hVecLt : nnzVecRow B row < nVec := by
      calc
        nnzVecRow B row
          = ∑ q' : Fin nVec, if vecNonZero B row q' = true then 1 else 0 := nnzVecRow_eq_sum B row
        _ < ∑ _ : Fin nVec, 1 := by
            refine Finset.sum_lt_sum (fun q' _ ↦ by split_ifs <;> omega)
              ⟨q, Finset.mem_univ q, ?_⟩
            simp [hq]
        _ = nVec := by simp
    refine Finset.sum_lt_sum
      (fun r _ ↦ Nat.mul_le_mul_left (nnzCol A r) (nnzVecRow_le B r))
      ⟨row, Finset.mem_univ row, Nat.mul_lt_mul_of_pos_left hVecLt hColPos⟩

/-- MMM executes zero vector FMAs iff for every `(i, row)`, either `A[i, row] = 0` or row `row`
of `B` has no non-zero vectors. -/
theorem mmmFmaCount_eq_zero_iff {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R) :
    mmmFmaCount A B = 0 ↔
      ∀ (i : Fin m) (row : Fin k), A i row = 0 ∨ nnzVecRow B row = 0 := by
  rw [mmmFmaCount_eq_sum_rows]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, ite_eq_left_iff]
  constructor
  · intro h i row
    by_cases hA : A i row = 0
    · exact Or.inl hA
    · exact Or.inr (h i row hA)
  · intro h i row hA
    exact (h i row).resolve_left hA

/-- Uniform deterministic sparsity bound: if every column of `A` has at most `aMax` non-zeros and
every row of `B` has at most `bMax` non-zero vectors, then `mmmFmaCount A B ≤ k * aMax * bMax`. -/
theorem mmmFmaCount_le_uniform {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R)
    (aMax bMax : ℕ)
    (hA : ∀ row : Fin k, nnzCol A row ≤ aMax)
    (hB : ∀ row : Fin k, nnzVecRow B row ≤ bMax) :
    mmmFmaCount A B ≤ k * aMax * bMax := by
  rw [mmmFmaCount_eq_sum_cols]
  calc
    ∑ row : Fin k, nnzCol A row * nnzVecRow B row
      ≤ ∑ _ : Fin k, aMax * bMax :=
        Finset.sum_le_sum fun row _ ↦ Nat.mul_le_mul (hA row) (hB row)
    _ = k * (aMax * bMax) := by simp
    _ = k * aMax * bMax := by ring

/-! ### Asymptotic `O(n^2)` Preprocessing Amortization vs. `Θ(n^3)` Multiplication -/

/-- Single-pass preprocessing work on an `n × n` matrix (`main.tex:621,827`). -/
def preprocessWork (n : ℕ) : ℕ := n * n

/-- Dense matrix multiplication work on an `n × n` matrix (`main.tex:442,827`). -/
def denseWork (n : ℕ) : ℕ := n ^ 3

/-- On a square `n × n` matrix (`r * (p * v) = n`), `(preprocessB B).time = preprocessWork n`. -/
theorem preprocessB_time_square {n r p v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (hSq : r * (p * v) = n) (B : Matrix (Fin n) (Fin (r * (p * v))) R) :
    (preprocessB B).time = preprocessWork n := by
  rw [preprocessB_time, hSq, preprocessWork]

/-- On a square `n × n` matrix, `(preprocessBSR A).time = preprocessWork n`. -/
theorem preprocessBSR_time_square {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin n) (Fin n) R) :
    (preprocessBSR A).time = preprocessWork n := by
  rw [preprocessBSR_time, preprocessWork]

/-- Preprocessing complexity is `O(n^2)` (`main.tex:621,827`). -/
theorem preprocessWork_isBigO_sq :
    (fun n : ℕ ↦ (preprocessWork n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards with n
  simp [preprocessWork, sq]

/-- Combined preprocessing of both `A` (BSR) and `B` (patterns) remains `O(n^2)`. -/
theorem combinedPreprocessWork_isBigO_sq :
    (fun n : ℕ ↦ (preprocessWork n + preprocessWork n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards with n
  have hNonneg : (0 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by positivity
  simp only [preprocessWork, Nat.cast_mul, Real.norm_eq_abs, sq]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg hNonneg]
  linarith

/-- Dense multiplication complexity is `Θ(n^3)` (`main.tex:442,827`). -/
theorem denseWork_isTheta_cube :
    (fun n : ℕ ↦ (denseWork n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  have hEq : (fun n : ℕ ↦ (denseWork n : ℝ)) = fun n : ℕ ↦ (n : ℝ) ^ 3 := by
    funext n
    simp [denseWork]
  rw [hEq]

/-- Asymptotic amortization (`main.tex:621,827`): the ratio of `O(n^2)` preprocessing cost to
`O(n^3)` multiplication cost converges to `0` as matrix dimension `n → ∞`. -/
theorem preprocess_over_dense_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (preprocessWork n : ℝ) / (denseWork n : ℝ)) atTop (𝓝 0) := by
  have hEv :
      (fun n : ℕ ↦ (preprocessWork n : ℝ) / (denseWork n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hPos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [preprocessWork, denseWork, Nat.cast_mul, Nat.cast_pow]
    field_simp [hPos]
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.congr' hEv.symm

/-- Quantitative preprocessing crossover bound: for any target relative overhead `ε > 0`, once
`n > 1 / ε`, preprocessing work is strictly less than an `ε`-fraction of dense work. -/
theorem preprocess_over_dense_lt {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 / ε < (n : ℝ)) :
    (preprocessWork n : ℝ) / (denseWork n : ℝ) < ε := by
  have hPos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
  have hNe : (n : ℝ) ≠ 0 := ne_of_gt hPos
  have hSimp : (preprocessWork n : ℝ) / (denseWork n : ℝ) = 1 / (n : ℝ) := by
    simp only [preprocessWork, denseWork, Nat.cast_mul, Nat.cast_pow]
    field_simp [hNe]
  rw [hSimp, div_lt_iff₀ hPos]
  have hMul := (div_lt_iff₀ hε).mp hn
  linarith

/-! ### Base-Vector Coarsening Tradeoff (`main.tex:691`) -/

/-- Reindex a matrix of `nCoarse * g` base vectors of width `v` into `nCoarse` coarse super-vectors
of width `g * v` (`main.tex:691`). -/
def coarseMatrix {k nCoarse g v : ℕ} {R : Type*}
    (B : Matrix (Fin k) (Fin ((nCoarse * g) * v)) R) :
    Matrix (Fin k) (Fin (nCoarse * (g * v))) R :=
  B.submatrix id (finCongr (Nat.mul_assoc nCoarse g v).symm)

/-- If a fine base vector `(c, d)` is non-zero, then its enclosing coarse super-vector `c` is
non-zero. -/
theorem vecNonZero_coarse_of_fine {k nCoarse g v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin ((nCoarse * g) * v)) R)
    (row : Fin k) (c : Fin nCoarse) (d : Fin g)
    (hFine : vecNonZero B row (finProdFinEquiv (c, d)) = true) :
    vecNonZero (coarseMatrix B) row c = true := by
  rw [vecNonZero_eq_true_iff] at hFine ⊢
  rcases hFine with ⟨l, hl⟩
  refine ⟨finProdFinEquiv (d, l), ?_⟩
  have hIdx :
      finCongr (Nat.mul_assoc nCoarse g v).symm
          (finProdFinEquiv (c, finProdFinEquiv (d, l))) =
        finProdFinEquiv (finProdFinEquiv (c, d), l) := by
    ext
    simp
    ring
  simpa [coarseMatrix, Matrix.submatrix_apply, hIdx] using hl

/-- In each row, the number of non-zero fine base vectors is at most `g` times the number of
non-zero coarse super-vectors. -/
theorem nnzVecRow_fine_le_coarse {k nCoarse g v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (B : Matrix (Fin k) (Fin ((nCoarse * g) * v)) R) (row : Fin k) :
    nnzVecRow B row ≤ g * nnzVecRow (coarseMatrix B) row := by
  rw [nnzVecRow_eq_sum, nnzVecRow_eq_sum, Finset.mul_sum]
  rw [← Fintype.sum_equiv (finProdFinEquiv (m := nCoarse) (n := g))
    (fun p : Fin nCoarse × Fin g ↦
      if vecNonZero B row (finProdFinEquiv p) = true then 1 else 0)
    (fun q : Fin (nCoarse * g) ↦ if vecNonZero B row q = true then 1 else 0)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases hCoarse : vecNonZero (coarseMatrix B) row c = true
  · simp only [hCoarse, ↓reduceIte, mul_one]
    calc
      ∑ d : Fin g, (if vecNonZero B row (finProdFinEquiv (c, d)) = true then 1 else 0)
        ≤ ∑ _ : Fin g, 1 := Finset.sum_le_sum fun d _ ↦ by split_ifs <;> omega
      _ = g := by simp
  · simp only [hCoarse]
    have hZero : ∀ d : Fin g, vecNonZero B row (finProdFinEquiv (c, d)) ≠ true := fun d hFine ↦
      hCoarse (vecNonZero_coarse_of_fine B row c d hFine)
    simp [hZero]

/-- Coarsening base vectors by factor `g` never decreases the total number of executed base-vector
FMAs (`main.tex:691`). -/
theorem mmmFmaCount_fine_le_coarse {m k nCoarse g v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin ((nCoarse * g) * v)) R) :
    mmmFmaCount A B ≤ g * mmmFmaCount A (coarseMatrix B) := by
  rw [mmmFmaCount_eq_sum_cols, mmmFmaCount_eq_sum_cols, Finset.mul_sum]
  refine Finset.sum_le_sum fun row _ ↦ ?_
  have hRow := nnzVecRow_fine_le_coarse B row
  calc
    nnzCol A row * nnzVecRow B row
      ≤ nnzCol A row * (g * nnzVecRow (coarseMatrix B) row) :=
        Nat.mul_le_mul_left (nnzCol A row) hRow
    _ = g * (nnzCol A row * nnzVecRow (coarseMatrix B) row) := by ring

/-- Coarsening base vectors by factor `g` (from width `v` to `g * v` with fixed pattern width
`p`) divides the number of indirect function-pointer calls in `mmmCallCountM` by factor `g`
(`main.tex:691`: doubling base vector size halves calls). -/
theorem coarse_indirectCalls_eq {m k r p g v : ℕ} {R : Type*}
    [Zero R] [Add R] [Mul R] [DecidableEq R]
    (C : Matrix (Fin m) (Fin ((r * g) * (p * v))) R)
    (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin ((r * g) * (p * v))) R) :
    let e : Fin (r * (p * (g * v))) ≃ Fin ((r * g) * (p * v)) := finCongr (by ring)
    g * (mmmCallCountM (C.submatrix id e) A (B.submatrix id e)).time =
      (mmmCallCountM C A B).time := by
  intro e
  rw [mmmCallCountM_time, mmmCallCountM_time]
  ring

/-- Strict coarsening witness (`main.tex:691`): grouping `g = 2` base vectors of width `v = 2`
strictly increases base-vector FMAs when a super-vector mixes one non-zero and one all-zero base
vector, while halving the number of pattern regions. -/
theorem coarsening_strict_increase_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin ((1 * 2) * 2)) ℤ),
      mmmFmaCount A B < 2 * mmmFmaCount A (coarseMatrix B) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let B : Matrix (Fin 2) (Fin ((1 * 2) * 2)) ℤ :=
    Matrix.of fun _ j ↦ if j.val < 2 then 1 else 0
  refine ⟨A, B, ?_⟩
  have hCol : ∀ row : Fin 2, nnzCol A row = 1 := by
    intro row
    rw [nnzCol_eq_sum]
    fin_cases row <;> simp [A]
  have hFine : ∀ row : Fin 2, nnzVecRow B row = 1 := by
    intro row
    rw [nnzVecRow_eq_sum]
    have h0 : vecNonZero B row 0 = true := by
      rw [vecNonZero_eq_true_iff]
      refine ⟨0, ?_⟩
      have hLt : (finProdFinEquiv ((0 : Fin (1 * 2)), (0 : Fin 2)) : ℕ) < 2 := by decide
      simp [B]
      omega
    have h1 : vecNonZero B row 1 = false := by
      rw [vecNonZero_eq_false_iff]
      intro l
      have hNotLt : ¬ (finProdFinEquiv ((1 : Fin (1 * 2)), l) : ℕ) < 2 := by
        fin_cases l <;> decide
      simp [B]
      omega
    rw [Fin.sum_univ_two, h0, h1]
    simp
  have hCoarse : ∀ row : Fin 2, nnzVecRow (coarseMatrix B) row = 1 := by
    intro row
    rw [nnzVecRow_eq_sum]
    have h0 : vecNonZero (coarseMatrix B) row 0 = true := by
      rw [vecNonZero_eq_true_iff]
      refine ⟨0, ?_⟩
      have hLt : (finProdFinEquiv ((0 : Fin 1), (0 : Fin (2 * 2))) : ℕ) < 2 := by decide
      simp [coarseMatrix, B]
      omega
    rw [Fin.sum_univ_one, h0]
    simp
  rw [mmmFmaCount_eq_sum_cols, mmmFmaCount_eq_sum_cols]
  simp [hCol, hFine, hCoarse]

/-! ### Probabilistic Random-Sparsity Expected Work Model (`main.tex:458,749`) -/

/-- Bernoulli `PMF Bool` assigning probability `d` to `true` and `1 - d` to `false`. -/
noncomputable def bernoulliPMF (d : ℝ≥0) (hd : d ≤ 1) : PMF Bool :=
  ⟨fun b ↦ cond b (d : ENNReal) (1 - (d : ENNReal)), by
    convert hasSum_fintype (fun b : Bool ↦ cond b (d : ENNReal) (1 - (d : ENNReal))) using 1
    rw [Fintype.sum_bool]
    simpa using (add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hd)).symm⟩

/-- Pointwise evaluation of `bernoulliPMF`. -/
theorem bernoulliPMF_apply (d : ℝ≥0) (hd : d ≤ 1) (b : Bool) :
    bernoulliPMF d hd b = cond b (d : ENNReal) (1 - (d : ENNReal)) := by
  rfl

/-- Independent Bernoulli product mask distribution on a finite index set `α` with non-zero entry
(or block) density `d : ℝ≥0` (`d ≤ 1`, i.e., sparsity `1 - d`), built directly on
`Cslib.Probability.PMF.pi`. -/
noncomputable def bernoulliMaskDist (α : Type*) [Fintype α] (d : ℝ≥0) (hd : d ≤ 1) :
    PMF (α → Bool) :=
  pi fun _ : α ↦ bernoulliPMF d hd

/-- Vector-FMA count determined solely by the Boolean non-zero support mask `mA` of `A` and the
Boolean non-zero vector mask `mB` of `B`. -/
def maskFmaCount {m k nVec : ℕ}
    (mA : Fin m × Fin k → Bool) (mB : Fin k × Fin nVec → Bool) : ℕ :=
  ∑ i : Fin m, ∑ row : Fin k, ∑ q : Fin nVec,
    if mA (i, row) = true ∧ mB (row, q) = true then 1 else 0

/-- Exact bridge between `mmmFmaCount A B` and `maskFmaCount mA mB` when `mA` and `mB` encode
the exact supports of `A` and `B`. -/
theorem maskFmaCount_eq_mmmFmaCount {m k nVec v : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin (nVec * v)) R)
    (mA : Fin m × Fin k → Bool) (mB : Fin k × Fin nVec → Bool)
    (hA : ∀ i row, A i row ≠ 0 ↔ mA (i, row) = true)
    (hB : ∀ row q, vecNonZero B row q = mB (row, q)) :
    mmmFmaCount A B = maskFmaCount mA mB := by
  rw [mmmFmaCount_eq_sum_rows, maskFmaCount]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun row _ ↦ ?_
  by_cases h0 : A i row = 0
  · have hF : mA (i, row) = false := by
      cases hm : mA (i, row)
      · rfl
      · exact False.elim (((hA i row).mpr hm) h0)
    simp [h0, hF]
  · have hT : mA (i, row) = true := (hA i row).mp h0
    simp only [h0, ↓reduceIte, hT, true_and, nnzVecRow_eq_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hB row q]

private theorem sum_toReal_bernoulliMaskDist_ind {α : Type*} [Fintype α] [DecidableEq α]
    (d : ℝ≥0) (hd : d ≤ 1) (a₀ : α) :
    ∑ x : α → Bool, ((bernoulliMaskDist α d hd x).toReal) *
        (if x a₀ = true then (1 : ℝ) else 0) = (d : ℝ) := by
  let f : α → Bool → ℝ := fun a b ↦
    (bernoulliPMF d hd b).toReal * (if a = a₀ then (if b = true then (1 : ℝ) else 0) else 1)
  have hTerm : ∀ x : α → Bool,
      (bernoulliMaskDist α d hd x).toReal * (if x a₀ = true then (1 : ℝ) else 0) =
        ∏ a : α, f a (x a) := by
    intro x
    rw [bernoulliMaskDist, pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ a₀]
    simp
  simp_rw [hTerm]
  rw [← Fintype.prod_sum f]
  have hFactor : ∀ a : α, (∑ b : Bool, f a b) = if a = a₀ then (d : ℝ) else 1 := by
    intro a
    by_cases ha : a = a₀
    · simp [f, ha, bernoulliPMF_apply]
    · simp only [f, ha, ↓reduceIte, mul_one, Fintype.sum_bool]
      exact toReal_true_add_toReal_false (bernoulliPMF d hd)
  simp_rw [hFactor]
  rw [Finset.prod_ite_eq' Finset.univ a₀]
  simp

/-- Exact multiplicative expected-work theorem (`main.tex:458,749`): under independent random bit
sparsity `s_A = 1 - d_A` in `A` and independent block-random vector sparsity `s_B = 1 - d_B` in
`B`, the expected number of vector FMAs executed by MMM is exactly
`d_A · d_B · (m · k · nVec)`. -/
theorem expected_mmmFmaCount_eq {m k nVec : ℕ}
    (dA dB : ℝ≥0) (hdA : dA ≤ 1) (hdB : dB ≤ 1) :
    ∑ mA : Fin m × Fin k → Bool, ∑ mB : Fin k × Fin nVec → Bool,
        (bernoulliMaskDist (Fin m × Fin k) dA hdA mA).toReal *
          (bernoulliMaskDist (Fin k × Fin nVec) dB hdB mB).toReal *
          (maskFmaCount mA mB : ℝ) =
      (dA : ℝ) * (dB : ℝ) * (m * k * nVec : ℝ) := by
  let μA := bernoulliMaskDist (Fin m × Fin k) dA hdA
  let μB := bernoulliMaskDist (Fin k × Fin nVec) dB hdB
  have hSwap :
      ∑ mA : Fin m × Fin k → Bool, ∑ mB : Fin k × Fin nVec → Bool,
          (μA mA).toReal * (μB mB).toReal * (maskFmaCount mA mB : ℝ) =
        ∑ i : Fin m, ∑ row : Fin k, ∑ q : Fin nVec,
          (∑ mA : Fin m × Fin k → Bool,
              (μA mA).toReal * (if mA (i, row) = true then (1 : ℝ) else 0)) *
            (∑ mB : Fin k × Fin nVec → Bool,
              (μB mB).toReal * (if mB (row, q) = true then (1 : ℝ) else 0)) := by
    have hExpand : ∀ (mA : Fin m × Fin k → Bool) (mB : Fin k × Fin nVec → Bool),
        (μA mA).toReal * (μB mB).toReal * (maskFmaCount mA mB : ℝ) =
          ∑ i : Fin m, ∑ row : Fin k, ∑ q : Fin nVec,
            ((μA mA).toReal * (if mA (i, row) = true then (1 : ℝ) else 0)) *
              ((μB mB).toReal * (if mB (row, q) = true then (1 : ℝ) else 0)) := by
      intro mA mB
      simp only [maskFmaCount, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun row _ ↦
        Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases h1 : mA (i, row) = true <;> by_cases h2 : mB (row, q) = true <;>
        simp [h1, h2]
    simp_rw [hExpand]
    calc
      ∑ mA, ∑ mB, ∑ i, ∑ row, ∑ q,
          ((μA mA).toReal * (if mA (i, row) = true then (1 : ℝ) else 0)) *
            ((μB mB).toReal * (if mB (row, q) = true then (1 : ℝ) else 0))
        = ∑ mA, ∑ i, ∑ row, ∑ q, ∑ mB,
            ((μA mA).toReal * (if mA (i, row) = true then (1 : ℝ) else 0)) *
              ((μB mB).toReal * (if mB (row, q) = true then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun mA _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun row _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ row, ∑ q, ∑ mA, ∑ mB,
            ((μA mA).toReal * (if mA (i, row) = true then (1 : ℝ) else 0)) *
              ((μB mB).toReal * (if mB (row, q) = true then (1 : ℝ) else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun row _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun row _ ↦
            Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun mA _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hSwap]
  dsimp only [μA, μB]
  simp_rw [sum_toReal_bernoulliMaskDist_ind dA hdA, sum_toReal_bernoulliMaskDist_ind dB hdB]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- At 80% sparsity in both `A` and `B` (`d_A = d_B = 1 / 5`, `main.tex:344,825`), the expected
MMM vector-FMA count is `1 / 25` of dense vectorized multiplication. -/
theorem expected_mmmFmaCount_eighty_percent {m k nVec : ℕ} :
    let d : ℝ≥0 := ⟨(1 : ℝ) / 5, by norm_num⟩
    have hd : d ≤ 1 := by
      change ((1 : ℝ) / 5) ≤ (1 : ℝ)
      norm_num
    ∑ mA : Fin m × Fin k → Bool, ∑ mB : Fin k × Fin nVec → Bool,
        (bernoulliMaskDist (Fin m × Fin k) d hd mA).toReal *
          (bernoulliMaskDist (Fin k × Fin nVec) d hd mB).toReal *
          (maskFmaCount mA mB : ℝ) =
      ((1 : ℝ) / 25) * (m * k * nVec : ℝ) := by
  intro d hd
  rw [expected_mmmFmaCount_eq d d hd hd]
  change ((1 : ℝ) / 5) * ((1 : ℝ) / 5) * (m * k * nVec : ℝ) = ((1 : ℝ) / 25) * (m * k * nVec : ℝ)
  ring

/-! ### Deja Vu Sparse MLP Structural Theorem (Section 4, Eq. (1), `main.tex:932-946`) -/

/-- Column-masked weight matrix `W_{SM}` zeroing all columns outside the active neuron set
`SM : Finset (Fin h)` (`main.tex:939`). -/
def colMask {d h : ℕ} {R : Type*} [Zero R]
    (W : Matrix (Fin d) (Fin h) R) (SM : Finset (Fin h)) : Matrix (Fin d) (Fin h) R :=
  Matrix.of fun i k ↦ if k ∈ SM then W i k else 0

/-- Entry evaluation of `colMask`. -/
theorem colMask_apply {d h : ℕ} {R : Type*} [Zero R]
    (W : Matrix (Fin d) (Fin h) R) (SM : Finset (Fin h)) (i : Fin d) (k : Fin h) :
    colMask W SM i k = if k ∈ SM then W i k else 0 := by
  rfl

/-- Rectified Linear Unit activation `ReLU(x) = max 0 x` (`main.tex:299,940`). -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Gaussian Error Linear Unit activation `GeLU(x) = x · (1 + erf(x / √2)) / 2` using
`TauCeti.Real.erf` (`main.tex:939`). -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2

/-- `ReLU(0) = 0`. -/
@[simp]
theorem relu_zero : relu 0 = 0 := by
  simp [relu]

/-- `GeLU(0) = 0`. -/
@[simp]
theorem gelu_zero : gelu 0 = 0 := by
  simp [gelu]

/-- Sparsified Deja Vu MLP layer (`main.tex:937`, Eq. (1)):
`MLP_{SM}(Y) = σ(Y W^1_{SM}) (W^2_{SM})^T`. -/
def mlpSparse {b d h : ℕ} (σ : ℝ → ℝ)
    (Y : Matrix (Fin b) (Fin d) ℝ)
    (W₁ W₂ : Matrix (Fin d) (Fin h) ℝ) (SM : Finset (Fin h)) :
    Matrix (Fin b) (Fin d) ℝ :=
  ((Y * colMask W₁ SM).map σ) * (colMask W₂ SM)ᵀ

/-- Column sparsity of the first factor `σ(Y W^1_{SM})` (`main.tex:939`): when `σ 0 = 0`, every
column `k ∉ SM` vanishes identically. -/
theorem mlpSparse_first_colSparse {b d h : ℕ} {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    (Y : Matrix (Fin b) (Fin d) ℝ) (W₁ : Matrix (Fin d) (Fin h) ℝ) (SM : Finset (Fin h))
    (i : Fin b) {k : Fin h} (hk : k ∉ SM) :
    ((Y * colMask W₁ SM).map σ) i k = 0 := by
  have hProd : (Y * colMask W₁ SM) i k = 0 := by
    simp [Matrix.mul_apply, colMask_apply, hk]
  simp [Matrix.map_apply, hProd, hσ]

/-- Row sparsity of the second factor `(W^2_{SM})^T` (`main.tex:941`): every row `k ∉ SM` vanishes
identically. -/
theorem mlpSparse_second_rowSparse {d h : ℕ} {R : Type*} [Zero R]
    (W₂ : Matrix (Fin d) (Fin h) R) (SM : Finset (Fin h))
    {k : Fin h} (hk : k ∉ SM) (j : Fin d) :
    (colMask W₂ SM)ᵀ k j = 0 := by
  simp [Matrix.transpose_apply, colMask_apply, hk]

/-- Exact active-neuron reduction of Eq. (1): entries of `MLP_{SM}(Y)` depend only on active
neurons `k ∈ SM` (since `(W^2_{SM})^T` vanishes on every row `k ∉ SM`). -/
theorem mlpSparse_apply_eq_sum_active {b d h : ℕ} (σ : ℝ → ℝ)
    (Y : Matrix (Fin b) (Fin d) ℝ) (W₁ W₂ : Matrix (Fin d) (Fin h) ℝ) (SM : Finset (Fin h))
    (i : Fin b) (j : Fin d) :
    mlpSparse σ Y W₁ W₂ SM i j = ∑ k ∈ SM, σ ((Y * W₁) i k) * W₂ j k := by
  unfold mlpSparse
  rw [Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ SM)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hProd : (Y * colMask W₁ SM) i k = (Y * W₁) i k := by
      simp [Matrix.mul_apply, colMask_apply, hk]
    simp [Matrix.map_apply, Matrix.transpose_apply, colMask_apply, hk, hProd]
  · intro k _ hk
    rw [mlpSparse_second_rowSparse W₂ SM hk j, mul_zero]

/-- Masked Matrix Multiplication computes `MLP_{SM}(Y)` identically (`main.tex:935-946`). -/
theorem mlpSparse_eq_mmm {b r p v h : ℕ} (σ : ℝ → ℝ)
    (Y : Matrix (Fin b) (Fin (r * (p * v))) ℝ)
    (W₁ W₂ : Matrix (Fin (r * (p * v))) (Fin h) ℝ) (SM : Finset (Fin h)) :
    (mmmM 0 ((Y * colMask W₁ SM).map σ) (colMask W₂ SM)ᵀ).ret =
      mlpSparse σ Y W₁ W₂ SM :=
  mmmM_ret_zero ((Y * colMask W₁ SM).map σ) (colMask W₂ SM)ᵀ

/-- MMM vector-FMA count on `MLP_{SM}(Y)` scales with the number of active neurons `SM.card`
rather than the full hidden dimension `h` (`main.tex:299,935-946`). -/
theorem mlpSparse_mmmFmaCount_le {b nVec v h : ℕ} {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    (Y : Matrix (Fin b) (Fin (nVec * v)) ℝ)
    (W₁ W₂ : Matrix (Fin (nVec * v)) (Fin h) ℝ) (SM : Finset (Fin h)) :
    mmmFmaCount ((Y * colMask W₁ SM).map σ) (colMask W₂ SM)ᵀ ≤
      b * SM.card * nVec := by
  rw [mmmFmaCount_eq_sum_cols]
  have hSubset :
      ∑ k : Fin h, nnzCol ((Y * colMask W₁ SM).map σ) k * nnzVecRow (colMask W₂ SM)ᵀ k =
        ∑ k ∈ SM, nnzCol ((Y * colMask W₁ SM).map σ) k * nnzVecRow (colMask W₂ SM)ᵀ k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ SM) fun k _ hk ↦ ?_
    have hCol0 : nnzCol ((Y * colMask W₁ SM).map σ) k = 0 := by
      rw [nnzCol_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mlpSparse_first_colSparse hσ Y W₁ SM i hk]
      simp
    simp [hCol0]
  rw [hSubset]
  calc
    ∑ k ∈ SM, nnzCol ((Y * colMask W₁ SM).map σ) k * nnzVecRow (colMask W₂ SM)ᵀ k
      ≤ ∑ _ ∈ SM, b * nVec :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul (nnzCol_le _ k) (nnzVecRow_le _ k)
    _ = SM.card * (b * nVec) := by simp
    _ = b * SM.card * nVec := by ring

/-- Deja Vu `GeLU` instantiation of the sparse MLP work bound (`main.tex:939`). -/
theorem mlpSparse_gelu_mmmFmaCount_le {b nVec v h : ℕ}
    (Y : Matrix (Fin b) (Fin (nVec * v)) ℝ)
    (W₁ W₂ : Matrix (Fin (nVec * v)) (Fin h) ℝ) (SM : Finset (Fin h)) :
    mmmFmaCount ((Y * colMask W₁ SM).map gelu) (colMask W₂ SM)ᵀ ≤
      b * SM.card * nVec :=
  mlpSparse_mmmFmaCount_le gelu_zero Y W₁ W₂ SM

/-- Deja Vu `ReLU` instantiation of the sparse MLP work bound (`main.tex:299,940`). -/
theorem mlpSparse_relu_mmmFmaCount_le {b nVec v h : ℕ}
    (Y : Matrix (Fin b) (Fin (nVec * v)) ℝ)
    (W₁ W₂ : Matrix (Fin (nVec * v)) (Fin h) ℝ) (SM : Finset (Fin h)) :
    mmmFmaCount ((Y * colMask W₁ SM).map relu) (colMask W₂ SM)ᵀ ≤
      b * SM.card * nVec :=
  mlpSparse_mmmFmaCount_le relu_zero Y W₁ W₂ SM

/-! ### Intended-Domain Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate joint witness (`4 × 4`, `r = 1`, `p = 2`, `v = 2`) showing MMM and BSR-MMM
produce a non-zero exact matrix product while strictly reducing vector FMAs relative to both
`A`-masked and dense vectorized baselines (`0 < mmm < maskA < dense`). -/
theorem nonvacuity_mmm_strict_reduction :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (B : Matrix (Fin 4) (Fin (1 * (2 * 2))) ℤ),
      (mmmM 0 A B).ret = A * B ∧
      (mmmBSRM 0 A B).ret = A * B ∧
      A * B ≠ 0 ∧
      0 < (mmmM 0 A B).time ∧
      (mmmM 0 A B).time < (maskAVecMulM 0 A (asVecMatrix B)).time ∧
      (maskAVecMulM 0 A (asVecMatrix B)).time < (denseVecMulM 0 A (asVecMatrix B)).time := by
  let A : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i k ↦ if i.val < 2 ∧ k.val < 2 then 1 else 0
  let B : Matrix (Fin 4) (Fin (1 * (2 * 2))) ℤ :=
    Matrix.of fun k j ↦ if k.val < 2 ∧ j.val < 2 then 1 else 0
  refine ⟨A, B, mmmM_ret_zero A B, by rw [mmmBSRM_ret, zero_add], ?_, ?_, ?_, ?_⟩
  · intro hZero
    have h00 : (A * B) 0 0 = 0 := congrFun (congrFun hZero 0) 0
    have hVal : (A * B) 0 0 = 2 := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
    omega
  · rw [mmmM_time, mmmFmaCount_eq_sum_rows]
    have hPos : 0 < (if A 0 0 = 0 then 0 else nnzVecRow (asVecMatrix B) 0) := by
      have hA00 : A 0 0 ≠ 0 := by simp [A]
      simp only [hA00, ↓reduceIte]
      rw [nnzVecRow_eq_sum]
      have hV0 : vecNonZero (asVecMatrix B) 0 0 = true := by
        rw [vecNonZero_eq_true_iff]
        refine ⟨0, ?_⟩
        rw [asVecMatrix_apply]
        have hLt :
            (regionColCast 1 2 2 (finProdFinEquiv ((0 : Fin (1 * 2)), (0 : Fin 2))) : ℕ) < 2 := by
          rw [regionColCast_val]
          decide
        simp [B]
        omega
      rw [Fin.sum_univ_two, hV0]
      simp
    have hGe : (if A 0 0 = 0 then 0 else nnzVecRow (asVecMatrix B) 0) ≤
        ∑ i : Fin 4, ∑ row : Fin 4, if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row := by
      have h1 : (if A 0 0 = 0 then 0 else nnzVecRow (asVecMatrix B) 0) ≤
          ∑ row : Fin 4, if A 0 row = 0 then 0 else nnzVecRow (asVecMatrix B) row :=
        Finset.single_le_sum
          (f := fun row : Fin 4 ↦ if A 0 row = 0 then 0 else nnzVecRow (asVecMatrix B) row)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
      have h2 : (∑ row : Fin 4, if A 0 row = 0 then 0 else nnzVecRow (asVecMatrix B) row) ≤
          ∑ i : Fin 4, ∑ row : Fin 4, if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row :=
        Finset.single_le_sum
          (f := fun i : Fin 4 ↦
            ∑ row : Fin 4, if A i row = 0 then 0 else nnzVecRow (asVecMatrix B) row)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 4))
      exact le_trans h1 h2
    omega
  · rw [mmmM_time, maskAVecMulM_time, mmmFmaCount_lt_maskA_iff]
    refine ⟨0, 0, 1, by simp [A], ?_⟩
    rw [vecNonZero_eq_false_iff]
    intro l
    have hNotLt : ¬ (regionColCast 1 2 2 (finProdFinEquiv ((1 : Fin (1 * 2)), l)) : ℕ) < 2 := by
      rw [regionColCast_val]
      fin_cases l <;> decide
    simp [asVecMatrix_apply, B]
    omega
  · rw [maskAVecMulM_time, denseVecMulM_time]
    have hNnz : nnz A = 4 := by
      rw [nnz_eq_sum_nnzRow]
      simp only [nnzRow_eq_sum, Fin.sum_univ_four, A, Matrix.of_apply]
      decide
    rw [hNnz]
    omega

/-- Non-degenerate Deja Vu sparse MLP witness (`b = 2`, `d = 2`, `h = 4d = 8`, `|SM| = 2 < 8`)
with `GeLU` activation demonstrating strict work reduction `mmmFmaCount ≤ 4 < 16`. -/
theorem nonvacuity_mlp_sparse_gelu :
    ∃ (Y : Matrix (Fin 2) (Fin (1 * 2)) ℝ)
      (W₁ W₂ : Matrix (Fin (1 * 2)) (Fin 8) ℝ) (SM : Finset (Fin 8)),
      SM.Nonempty ∧ SM.card < 8 ∧
      mmmFmaCount ((Y * colMask W₁ SM).map gelu) (colMask W₂ SM)ᵀ ≤ 2 * SM.card * 1 ∧
      2 * SM.card * 1 < 2 * 8 * 1 := by
  let Y : Matrix (Fin 2) (Fin (1 * 2)) ℝ := Matrix.of fun _ _ ↦ 1
  let W₁ : Matrix (Fin (1 * 2)) (Fin 8) ℝ := Matrix.of fun _ _ ↦ 1
  let W₂ : Matrix (Fin (1 * 2)) (Fin 8) ℝ := Matrix.of fun _ _ ↦ 1
  let SM : Finset (Fin 8) := {⟨0, by omega⟩, ⟨3, by omega⟩}
  refine ⟨Y, W₁, W₂, SM, ?_, ?_, mlpSparse_gelu_mmmFmaCount_le Y W₁ W₂ SM, ?_⟩
  · exact ⟨⟨0, by omega⟩, by simp [SM]⟩
  · have hCard : SM.card = 2 := by decide
    omega
  · have hCard : SM.card = 2 := by decide
    omega

end Papers.arxiv_2402_14118
