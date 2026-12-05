module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Shpilrain and Bianca Sosnovski, "Cayley hashing with cookies", arXiv:2402.04943 (v1),
https://arxiv.org/abs/2402.04943v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Matrix Entry Growth, Zémor Semigroup Freeness, and Generalized Pell Bounds

This module formalizes the 2-generator matrix growth theory, Zémor/Sanov semigroup freeness over
`ℤ`, generalized Pell recurrence bounds, and alternating-word attainment for `2 × 2` elementary
matrices from `arXiv:2402.04943v1` (*"Cayley hashing with cookies"* by Vladimir Shpilrain and
Bianca Sosnovski).

## Main declarations (in `namespace Papers.arxiv_2402_04943`)

* `matParamA`, `matParamB`: the parametric `2 × 2` elementary matrices
  `A(k) = ![![1, k], ![0, 1]]` and `B(m) = ![![1, 0], ![m, 1]]`.
* `evalParamWord`: product evaluation of a boolean word in `{A(k), B(m)}`
  (`false ↦ A(k)`, `true ↦ B(m)`).
* `maxMatrixEntry`: maximum entry of a `2 × 2` integer matrix.
* `evalXYWord`, `evalXYWord_injective`: evaluation in the Zémor/Sanov generators
  `X = A(1)`, `Y = B(1)` and freeness of `{X, Y}` over `ℤ`.
* `genPell`: generalized Pell sequence `P_{k, n+2} = k P_{k, n+1} + P_{k, n}`
  (`k = 1` gives `Nat.fib`, `k = 2` gives canonical `Nat.pell`).
* `evalParamWord_entry_le_genPell`, `maxMatrixEntry_evalParamWord_le_genPell`: universal entry
  upper bound `P_{k, |w| + 1}` for products of `A(k)` and `B(k)` (`k ≥ 1`).
* `altBitWord`, `maxMatrixEntry_evalParamWord_altBitWord`: exact attainment of the maximum
  entry `P_{k, n + 1}` by alternating products of `A(k)` and `B(k)`.

## Source correspondence

* `\label{free}` (Section 3, proof lines 189–193): `evalXYWord_injective`.
* `\label{growth}` (Section 5, item 1, line 241):
  `maxMatrixEntry_evalParamWord_le_genPell`,
  `maxMatrixEntry_evalParamWord_altBitWord`,
  `evalParamWord_altBitWord_two_mul`.
* `\label{growth}` (Section 5, item 2, line 245):
  `genPell_mono_left`, `maxMatrixEntry_evalParamWord_one_le`.
-/

public section

namespace Papers.arxiv_2402_04943

/-! ### Parametric `2 × 2` Elementary Matrices `A(k)` and `B(m)` -/

section ParametricMatrices

/-- The upper unitriangular `2 × 2` matrix `A(k) = ![![1, k], ![0, 1]]`. -/
def matParamA {R : Type*} [Zero R] [One R] (k : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, k], ![0, 1]]

/-- The lower unitriangular `2 × 2` matrix `B(m) = ![![1, 0], ![m, 1]]`. -/
def matParamB {R : Type*} [Zero R] [One R] (m : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![m, 1]]

@[simp]
theorem matParamA_zero_zero {R : Type*} [Zero R] [One R] (k : R) :
    matParamA k 0 0 = 1 := by rfl

@[simp]
theorem matParamA_zero_one {R : Type*} [Zero R] [One R] (k : R) :
    matParamA k 0 1 = k := by rfl

@[simp]
theorem matParamA_one_zero {R : Type*} [Zero R] [One R] (k : R) :
    matParamA k 1 0 = 0 := by rfl

@[simp]
theorem matParamA_one_one {R : Type*} [Zero R] [One R] (k : R) :
    matParamA k 1 1 = 1 := by rfl

@[simp]
theorem matParamB_zero_zero {R : Type*} [Zero R] [One R] (m : R) :
    matParamB m 0 0 = 1 := by rfl

@[simp]
theorem matParamB_zero_one {R : Type*} [Zero R] [One R] (m : R) :
    matParamB m 0 1 = 0 := by rfl

@[simp]
theorem matParamB_one_zero {R : Type*} [Zero R] [One R] (m : R) :
    matParamB m 1 0 = m := by rfl

@[simp]
theorem matParamB_one_one {R : Type*} [Zero R] [One R] (m : R) :
    matParamB m 1 1 = 1 := by rfl

private lemma mul_apply_fin2 {R : Type*} [Semiring R]
    (M N : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma ext_fin2 {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Multiplication of upper unitriangular matrices `A(k)` adds parameters:
`A(k₁) * A(k₂) = A(k₁ + k₂)`. -/
theorem matParamA_mul {R : Type*} [Semiring R] (k₁ k₂ : R) :
    matParamA k₁ * matParamA k₂ = matParamA (k₁ + k₂) := by
  apply ext_fin2 <;> simp [mul_apply_fin2, add_comm]

/-- Multiplication of lower unitriangular matrices `B(m)` adds parameters:
`B(m₁) * B(m₂) = B(m₁ + m₂)`. -/
theorem matParamB_mul {R : Type*} [Semiring R] (m₁ m₂ : R) :
    matParamB m₁ * matParamB m₂ = matParamB (m₁ + m₂) := by
  apply ext_fin2 <;> simp [mul_apply_fin2, add_comm]

@[simp]
theorem matParamA_zero {R : Type*} [Semiring R] :
    matParamA (0 : R) = 1 := by
  apply ext_fin2 <;> rfl

@[simp]
theorem matParamB_zero {R : Type*} [Semiring R] :
    matParamB (0 : R) = 1 := by
  apply ext_fin2 <;> rfl

/-- Left inverse identity `A(-k) * A(k) = 1`. -/
@[simp]
theorem matParamA_neg_mul_self {R : Type*} [Ring R] (k : R) :
    matParamA (-k) * matParamA k = 1 := by
  rw [matParamA_mul, neg_add_cancel, matParamA_zero]

/-- Right inverse identity `A(k) * A(-k) = 1`. -/
@[simp]
theorem matParamA_mul_neg_self {R : Type*} [Ring R] (k : R) :
    matParamA k * matParamA (-k) = 1 := by
  rw [matParamA_mul, add_neg_cancel, matParamA_zero]

/-- Left inverse identity `B(-m) * B(m) = 1`. -/
@[simp]
theorem matParamB_neg_mul_self {R : Type*} [Ring R] (m : R) :
    matParamB (-m) * matParamB m = 1 := by
  rw [matParamB_mul, neg_add_cancel, matParamB_zero]

/-- Right inverse identity `B(m) * B(-m) = 1`. -/
@[simp]
theorem matParamB_mul_neg_self {R : Type*} [Ring R] (m : R) :
    matParamB m * matParamB (-m) = 1 := by
  rw [matParamB_mul, add_neg_cancel, matParamB_zero]

/-- Evaluation of a boolean word `w` in the 2-generator matrix semigroup `{A(k), B(m)}`,
mapping `false ↦ A(k)` and `true ↦ B(m)`. -/
def evalParamWord {R : Type*} [Semiring R] (k m : R) (w : List Bool) :
    Matrix (Fin 2) (Fin 2) R :=
  (w.map (fun b ↦ cond b (matParamB m) (matParamA k))).prod

@[simp]
theorem evalParamWord_nil {R : Type*} [Semiring R] (k m : R) :
    evalParamWord k m [] = 1 := by rfl

@[simp]
theorem evalParamWord_cons_false {R : Type*} [Semiring R] (k m : R) (w : List Bool) :
    evalParamWord k m (false :: w) = matParamA k * evalParamWord k m w := by rfl

@[simp]
theorem evalParamWord_cons_true {R : Type*} [Semiring R] (k m : R) (w : List Bool) :
    evalParamWord k m (true :: w) = matParamB m * evalParamWord k m w := by rfl

/-- `evalParamWord` is a monoid homomorphism from word concatenation to matrix multiplication. -/
theorem evalParamWord_append {R : Type*} [Semiring R] (k m : R) (w₁ w₂ : List Bool) :
    evalParamWord k m (w₁ ++ w₂) = evalParamWord k m w₁ * evalParamWord k m w₂ := by
  simp [evalParamWord, List.prod_append]

/-- The maximum entry of a `2 × 2` integer matrix. -/
def maxMatrixEntry (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  max (max (M 0 0) (M 0 1)) (max (M 1 0) (M 1 1))

/-- Explicit definition of `maxMatrixEntry`. -/
theorem maxMatrixEntry_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    maxMatrixEntry M = max (max (M 0 0) (M 0 1)) (max (M 1 0) (M 1 1)) := by rfl

/-- Every entry of a `2 × 2` integer matrix is bounded above by `maxMatrixEntry M`. -/
theorem entry_le_maxMatrixEntry (M : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    M i j ≤ maxMatrixEntry M := by
  fin_cases i <;> fin_cases j <;> simp [maxMatrixEntry]

/-- `maxMatrixEntry M ≤ c` if and only if all four entries of `M` are at most `c`. -/
theorem maxMatrixEntry_le_iff (M : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) :
    maxMatrixEntry M ≤ c ↔ ∀ i j : Fin 2, M i j ≤ c := by
  constructor
  · intro h i j
    exact (entry_le_maxMatrixEntry M i j).trans h
  · intro h
    simp only [maxMatrixEntry, max_le_iff]
    exact ⟨⟨h 0 0, h 0 1⟩, ⟨h 1 0, h 1 1⟩⟩

end ParametricMatrices

/-! ### Freeness of the Zémor/Sanov Semigroup `{X = A(1), Y = B(1)}` over `ℤ` -/

section ZemorSemigroupFreeness

/-- Evaluation of a boolean word in the Zémor/Sanov generators `X = A(1)` (`false`) and
`Y = B(1)` (`true`) over `ℤ`. -/
abbrev evalXYWord (w : List Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  evalParamWord (1 : ℤ) (1 : ℤ) w

/-- Every entry of `evalParamWord k m w` for `0 ≤ k` and `0 ≤ m` is non-negative. -/
theorem evalParamWord_entry_nonneg {k m : ℤ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (w : List Bool) (i j : Fin 2) :
    0 ≤ evalParamWord k m w i j := by
  induction w generalizing i j with
  | nil =>
    rw [evalParamWord_nil]
    fin_cases i <;> fin_cases j <;> decide
  | cons b w ih =>
    have h0j := ih 0 j
    have h1j := ih 1 j
    cases b <;> fin_cases i <;> simp [mul_apply_fin2] <;> nlinarith

/-- Every entry of `evalXYWord w` is non-negative. -/
theorem evalXYWord_entry_nonneg (w : List Bool) (i j : Fin 2) :
    0 ≤ evalXYWord w i j :=
  evalParamWord_entry_nonneg zero_le_one zero_le_one w i j

/-- Both row sums of `evalXYWord w` are at least `1`. -/
theorem evalXYWord_row_sum_pos (w : List Bool) :
    1 ≤ evalXYWord w 0 0 + evalXYWord w 0 1 ∧
      1 ≤ evalXYWord w 1 0 + evalXYWord w 1 1 := by
  dsimp only [evalXYWord]
  induction w with
  | nil => decide
  | cons b w ih =>
    rcases ih with ⟨h0, h1⟩
    cases b <;> simp [mul_apply_fin2] <;> omega

/-- The top row sum of `evalXYWord w` is at least `1`. -/
theorem evalXYWord_row_zero_sum_pos (w : List Bool) :
    1 ≤ evalXYWord w 0 0 + evalXYWord w 0 1 :=
  (evalXYWord_row_sum_pos w).1

/-- The bottom row sum of `evalXYWord w` is at least `1`. -/
theorem evalXYWord_row_one_sum_pos (w : List Bool) :
    1 ≤ evalXYWord w 1 0 + evalXYWord w 1 1 :=
  (evalXYWord_row_sum_pos w).2

/-- For a word starting with `false` (`X = A(1)`), the top row sum of `evalXYWord (false :: w)`
strictly exceeds the bottom row sum. -/
theorem evalXYWord_cons_false_row_sum_lt (w : List Bool) :
    evalXYWord (false :: w) 1 0 + evalXYWord (false :: w) 1 1 <
      evalXYWord (false :: w) 0 0 + evalXYWord (false :: w) 0 1 := by
  have h0 := evalXYWord_row_zero_sum_pos w
  dsimp only [evalXYWord] at h0 ⊢
  simp only [evalParamWord_cons_false, mul_apply_fin2, matParamA_one_zero, zero_mul,
    matParamA_one_one, one_mul, zero_add, matParamA_zero_zero, matParamA_zero_one]
  omega

/-- For a word starting with `true` (`Y = B(1)`), the bottom row sum of `evalXYWord (true :: w)`
strictly exceeds the top row sum. -/
theorem evalXYWord_cons_true_row_sum_lt (w : List Bool) :
    evalXYWord (true :: w) 0 0 + evalXYWord (true :: w) 0 1 <
      evalXYWord (true :: w) 1 0 + evalXYWord (true :: w) 1 1 := by
  have h1 := evalXYWord_row_one_sum_pos w
  dsimp only [evalXYWord] at h1 ⊢
  simp only [evalParamWord_cons_true, mul_apply_fin2, matParamB_zero_zero, one_mul,
    matParamB_zero_one, zero_mul, add_zero, matParamB_one_zero, matParamB_one_one]
  omega

private lemma evalXYWord_nil_row_sums :
    evalXYWord [] 0 0 + evalXYWord [] 0 1 = 1 ∧
      evalXYWord [] 1 0 + evalXYWord [] 1 1 = 1 := by
  decide

/-- The matrices `X = A(1)` and `Y = B(1)` generate a free semigroup over `ℤ`:
`evalXYWord` is injective on `List Bool`. -/
theorem evalXYWord_injective : Function.Injective evalXYWord := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b w₂ =>
      have hnil := evalXYWord_nil_row_sums
      cases b
      · have hlt := evalXYWord_cons_false_row_sum_lt w₂
        rw [← h] at hlt
        omega
      · have hlt := evalXYWord_cons_true_row_sum_lt w₂
        rw [← h] at hlt
        omega
  | cons b₁ w₁ ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      have hnil := evalXYWord_nil_row_sums
      cases b₁
      · have hlt := evalXYWord_cons_false_row_sum_lt w₁
        rw [h] at hlt
        omega
      · have hlt := evalXYWord_cons_true_row_sum_lt w₁
        rw [h] at hlt
        omega
    | cons b₂ w₂ =>
      cases b₁ <;> cases b₂
      · apply congrArg (List.cons false)
        apply ih
        have hmul := congrArg (matParamA (-1 : ℤ) * ·) h
        simpa [← Matrix.mul_assoc] using hmul
      · exfalso
        have hlt₁ := evalXYWord_cons_false_row_sum_lt w₁
        have hlt₂ := evalXYWord_cons_true_row_sum_lt w₂
        rw [h] at hlt₁
        omega
      · exfalso
        have hlt₁ := evalXYWord_cons_true_row_sum_lt w₁
        have hlt₂ := evalXYWord_cons_false_row_sum_lt w₂
        rw [h] at hlt₁
        omega
      · apply congrArg (List.cons true)
        apply ih
        have hmul := congrArg (matParamB (-1 : ℤ) * ·) h
        simpa [← Matrix.mul_assoc] using hmul

end ZemorSemigroupFreeness

/-! ### Generalized Pell Numbers `genPell` and Universal Upper Bounds for `{A(k), B(k)}` -/

section GeneralizedPellBounds

/-- The generalized Pell sequence with parameter `k : ℕ`:
`P_{k, 0} = 0`, `P_{k, 1} = 1`, and `P_{k, n + 2} = k * P_{k, n + 1} + P_{k, n}`.
For `k = 1` this is the Fibonacci sequence `Nat.fib`; for `k = 2` it is the classical Pell
sequence. -/
def genPell (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => k * genPell k (n + 1) + genPell k n

/-- Unfolded recursion equation for `genPell`. -/
theorem genPell_def (k n : ℕ) :
    genPell k n =
      match n with
      | 0 => 0
      | 1 => 1
      | m + 2 => k * genPell k (m + 1) + genPell k m := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m <;> rfl

@[simp]
theorem genPell_zero (k : ℕ) : genPell k 0 = 0 := by rfl

@[simp]
theorem genPell_one (k : ℕ) : genPell k 1 = 1 := by rfl

@[simp]
theorem genPell_add_two (k n : ℕ) :
    genPell k (n + 2) = k * genPell k (n + 1) + genPell k n := by rfl

/-- The second generalized Pell number is `genPell k 2 = k`. -/
theorem genPell_two (k : ℕ) : genPell k 2 = k := by
  rw [genPell_add_two, genPell_one, genPell_zero]
  omega

/-- At parameter `k = 1`, `genPell 1` coincides with the Fibonacci numbers `Nat.fib`. -/
@[simp]
theorem genPell_one_eq_fib (n : ℕ) : genPell 1 n = Nat.fib n := by
  suffices h : genPell 1 n = Nat.fib n ∧ genPell 1 (n + 1) = Nat.fib (n + 1) from h.1
  induction n with
  | zero => decide
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [genPell_add_two, one_mul, ih.2, ih.1, Nat.fib_add_two]
    omega

/-- At parameter `k = 2`, `genPell 2` coincides with the canonical Pell sequence `Nat.pell`
from `PaperLib.NumberTheory.FibonacciPolynomial.Lucas`. -/
@[simp]
theorem genPell_two_eq_pell (n : ℕ) : genPell 2 n = Nat.pell n := by
  suffices h : genPell 2 n = Nat.pell n ∧ genPell 2 (n + 1) = Nat.pell (n + 1) from h.1
  induction n with
  | zero => simp [Nat.pell_zero, Nat.pell_one]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [genPell_add_two, Nat.pell_add_two, ih.2, ih.1]

/-- Entrywise monotonicity of `evalParamWord` in non-negative parameters `k, m`. -/
theorem evalParamWord_entry_mono_left {k₁ k₂ m₁ m₂ : ℤ}
    (h0k : 0 ≤ k₁) (hk : k₁ ≤ k₂) (h0m : 0 ≤ m₁) (hm : m₁ ≤ m₂)
    (w : List Bool) (i j : Fin 2) :
    evalParamWord k₁ m₁ w i j ≤ evalParamWord k₂ m₂ w i j := by
  have h0k₂ : 0 ≤ k₂ := h0k.trans hk
  have h0m₂ : 0 ≤ m₂ := h0m.trans hm
  induction w generalizing i j with
  | nil => simp
  | cons b w ih =>
    have h00_1 := evalParamWord_entry_nonneg h0k h0m w 0 j
    have h10_1 := evalParamWord_entry_nonneg h0k h0m w 1 j
    have h00_2 := evalParamWord_entry_nonneg h0k₂ h0m₂ w 0 j
    have h10_2 := evalParamWord_entry_nonneg h0k₂ h0m₂ w 1 j
    have ih0 := ih 0 j
    have ih1 := ih 1 j
    cases b <;> fin_cases i <;> simp [mul_apply_fin2] <;> nlinarith

/-- Section 5 item 2 (`main.tex` line 245): among all `k ≥ 1`, products in `{A(1), B(1)}` have the
slowest entry growth for every boolean word `w`. -/
theorem maxMatrixEntry_evalParamWord_one_le {k : ℕ} (hk : 1 ≤ k) (w : List Bool) :
    maxMatrixEntry (evalParamWord (1 : ℤ) (1 : ℤ) w) ≤
      maxMatrixEntry (evalParamWord (k : ℤ) (k : ℤ) w) := by
  rw [maxMatrixEntry_le_iff]
  intro i j
  have hk' : (1 : ℤ) ≤ (k : ℤ) := Nat.one_le_cast.mpr hk
  exact (evalParamWord_entry_mono_left zero_le_one hk' zero_le_one hk' w i j).trans
    (entry_le_maxMatrixEntry _ i j)

/-- `genPell k n` is monotone in the parameter `k`. -/
theorem genPell_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    genPell k₁ n ≤ genPell k₂ n := by
  suffices h : genPell k₁ n ≤ genPell k₂ n ∧ genPell k₁ (n + 1) ≤ genPell k₂ (n + 1) from h.1
  induction n with
  | zero => simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [genPell_add_two]
    exact Nat.add_le_add (Nat.mul_le_mul hk ih.2) ih.1

/-- For `1 ≤ k`, `genPell k` is monotone non-decreasing in the index `n`. -/
theorem genPell_mono_right {k : ℕ} (hk : 1 ≤ k) : Monotone (genPell k) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simp
  | succ m =>
    rw [genPell_add_two]
    have hmul : 1 * genPell k (m + 1) ≤ k * genPell k (m + 1) :=
      Nat.mul_le_mul_right _ hk
    omega

private lemma row_step_max_min_le {k : ℕ} (hk : 1 ≤ k) {u v A B : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hmax : max u v ≤ A) (hmin : min u v ≤ B) :
    (max u ((k : ℤ) * u + v) ≤ (k : ℤ) * A + B ∧ min u ((k : ℤ) * u + v) ≤ A) ∧
      (max (u + (k : ℤ) * v) v ≤ (k : ℤ) * A + B ∧ min (u + (k : ℤ) * v) v ≤ A) := by
  have hk' : (1 : ℤ) ≤ (k : ℤ) := Nat.one_le_cast.mpr hk
  have hAB : B ≥ min u v := hmin
  have hmax_u : u ≤ max u v := le_max_left u v
  have hmax_v : v ≤ max u v := le_max_right u v
  have hsum : max u v + min u v = u + v := max_add_min u v
  have h1 : (k : ℤ) * u + v ≤ (k : ℤ) * max u v + min u v := by
    have hdiff : (0 : ℤ) ≤ ((k : ℤ) - 1) * (max u v - u) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have h2 : u + (k : ℤ) * v ≤ (k : ℤ) * max u v + min u v := by
    have hdiff : (0 : ℤ) ≤ ((k : ℤ) - 1) * (max u v - v) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have h3 : (k : ℤ) * max u v + min u v ≤ (k : ℤ) * A + B := by
    nlinarith
  have hku : u ≤ (k : ℤ) * u + v := by nlinarith
  have hkv : v ≤ u + (k : ℤ) * v := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [max_eq_right hku]
    exact h1.trans h3
  · rw [min_eq_left hku]
    exact hmax_u.trans hmax
  · rw [max_eq_left hkv]
    exact h2.trans h3
  · rw [min_eq_right hkv]
    exact hmax_v.trans hmax

/-- General row-bound lemma for products of `A(k)` and `B(k)` (`1 ≤ k`): if row `i` of a matrix `M`
has non-negative entries with maximum at most `A` and minimum at most `B`, then after multiplying
on the right by `evalParamWord k k w`, row `i` has non-negative entries with maximum at most
`A * genPell k (|w| + 1) + B * genPell k |w|`. -/
theorem mul_evalParamWord_row_max_le {k : ℕ} (hk : 1 ≤ k) (w : List Bool)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (i : Fin 2) (A B : ℤ)
    (h0 : 0 ≤ M i 0) (h1 : 0 ≤ M i 1)
    (hmax : max (M i 0) (M i 1) ≤ A) (hmin : min (M i 0) (M i 1) ≤ B) :
    0 ≤ (M * evalParamWord (k : ℤ) (k : ℤ) w) i 0 ∧
      0 ≤ (M * evalParamWord (k : ℤ) (k : ℤ) w) i 1 ∧
      max ((M * evalParamWord (k : ℤ) (k : ℤ) w) i 0)
        ((M * evalParamWord (k : ℤ) (k : ℤ) w) i 1) ≤
        A * (genPell k (w.length + 1) : ℤ) + B * (genPell k w.length : ℤ) := by
  induction w generalizing M A B with
  | nil =>
    simp only [evalParamWord_nil, List.length_nil, zero_add, genPell_one,
      Nat.cast_one, mul_one, genPell_zero, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨h0, h1, hmax⟩
  | cons b w ih =>
    have hstep := row_step_max_min_le hk h0 h1 hmax hmin
    cases b
    · let M' := M * matParamA (k : ℤ)
      have hM'0 : M' i 0 = M i 0 := by simp [M', mul_apply_fin2]
      have hM'1 : M' i 1 = (k : ℤ) * M i 0 + M i 1 := by
        simp [M', mul_apply_fin2, mul_comm]
      have h0' : 0 ≤ M' i 0 := by rw [hM'0]; exact h0
      have h1' : 0 ≤ M' i 1 := by rw [hM'1]; positivity
      have hmax' : max (M' i 0) (M' i 1) ≤ (k : ℤ) * A + B := by
        rw [hM'0, hM'1]; exact hstep.1.1
      have hmin' : min (M' i 0) (M' i 1) ≤ A := by
        rw [hM'0, hM'1]; exact hstep.1.2
      have hrec := ih M' ((k : ℤ) * A + B) A h0' h1' hmax' hmin'
      simp only [evalParamWord_cons_false, ← Matrix.mul_assoc, List.length_cons,
        genPell_add_two, Nat.cast_add, Nat.cast_mul]
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      calc
        max ((M' * evalParamWord (k : ℤ) (k : ℤ) w) i 0)
            ((M' * evalParamWord (k : ℤ) (k : ℤ) w) i 1)
          ≤ ((k : ℤ) * A + B) * (genPell k (w.length + 1) : ℤ) +
              A * (genPell k w.length : ℤ) := hrec.2.2
        _ = A * ((k : ℤ) * (genPell k (w.length + 1) : ℤ) + (genPell k w.length : ℤ)) +
              B * (genPell k (w.length + 1) : ℤ) := by ring
    · let M' := M * matParamB (k : ℤ)
      have hM'0 : M' i 0 = M i 0 + (k : ℤ) * M i 1 := by
        simp [M', mul_apply_fin2, mul_comm]
      have hM'1 : M' i 1 = M i 1 := by simp [M', mul_apply_fin2]
      have h0' : 0 ≤ M' i 0 := by rw [hM'0]; positivity
      have h1' : 0 ≤ M' i 1 := by rw [hM'1]; exact h1
      have hmax' : max (M' i 0) (M' i 1) ≤ (k : ℤ) * A + B := by
        rw [hM'0, hM'1]; exact hstep.2.1
      have hmin' : min (M' i 0) (M' i 1) ≤ A := by
        rw [hM'0, hM'1]; exact hstep.2.2
      have hrec := ih M' ((k : ℤ) * A + B) A h0' h1' hmax' hmin'
      simp only [evalParamWord_cons_true, ← Matrix.mul_assoc, List.length_cons,
        genPell_add_two, Nat.cast_add, Nat.cast_mul]
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      calc
        max ((M' * evalParamWord (k : ℤ) (k : ℤ) w) i 0)
            ((M' * evalParamWord (k : ℤ) (k : ℤ) w) i 1)
          ≤ ((k : ℤ) * A + B) * (genPell k (w.length + 1) : ℤ) +
              A * (genPell k w.length : ℤ) := hrec.2.2
        _ = A * ((k : ℤ) * (genPell k (w.length + 1) : ℤ) + (genPell k w.length : ℤ)) +
              B * (genPell k (w.length + 1) : ℤ) := by ring

/-- Universal entry upper bound for 2-generator words in `{A(k), B(k)}` (`1 ≤ k`):
every entry of `evalParamWord k k w` is at most `genPell k (w.length + 1)`. -/
theorem evalParamWord_entry_le_genPell {k : ℕ} (hk : 1 ≤ k) (w : List Bool) (i j : Fin 2) :
    evalParamWord (k : ℤ) (k : ℤ) w i j ≤ (genPell k (w.length + 1) : ℤ) := by
  have h10 : 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℤ) i 0 := by fin_cases i <;> decide
  have h11 : 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℤ) i 1 := by fin_cases i <;> decide
  have hmax :
      max ((1 : Matrix (Fin 2) (Fin 2) ℤ) i 0) ((1 : Matrix (Fin 2) (Fin 2) ℤ) i 1) ≤ 1 := by
    fin_cases i <;> decide
  have hmin :
      min ((1 : Matrix (Fin 2) (Fin 2) ℤ) i 0) ((1 : Matrix (Fin 2) (Fin 2) ℤ) i 1) ≤ 0 := by
    fin_cases i <;> decide
  have hbound := (mul_evalParamWord_row_max_le hk w 1 i 1 0 h10 h11 hmax hmin).2.2
  rw [Matrix.one_mul, one_mul, zero_mul, add_zero] at hbound
  fin_cases j
  · exact (le_max_left _ _).trans hbound
  · exact (le_max_right _ _).trans hbound

/-- For `1 ≤ k` and any boolean word `w`, the maximum entry of `evalParamWord k k w` is bounded
above by `genPell k (w.length + 1)`. -/
theorem maxMatrixEntry_evalParamWord_le_genPell {k : ℕ} (hk : 1 ≤ k) (w : List Bool) :
    maxMatrixEntry (evalParamWord (k : ℤ) (k : ℤ) w) ≤ (genPell k (w.length + 1) : ℤ) := by
  rw [maxMatrixEntry_le_iff]
  exact evalParamWord_entry_le_genPell hk w

/-! ### Exact Achievement of Maximum Growth by Alternating Words `altBitWord` -/

/-- The alternating bit word `[false, true, false, true, ...]` of length `n`, corresponding to
the alternating matrix product `A(k) B(k) A(k) B(k) ...`. -/
def altBitWord (n : ℕ) : List Bool :=
  (List.range n).map (fun i ↦ i % 2 == 1)

@[simp]
theorem altBitWord_length (n : ℕ) : (altBitWord n).length = n := by
  simp [altBitWord]

@[simp]
theorem altBitWord_zero : altBitWord 0 = [] := by rfl

theorem altBitWord_succ (n : ℕ) :
    altBitWord (n + 1) = altBitWord n ++ [n % 2 == 1] := by
  simp [altBitWord, List.range_succ]

/-- Explicit matrix formula for odd-length alternating words `altBitWord (2 * m + 1)` and
even-length alternating words `altBitWord (2 * m)` in `{A(k), B(k)}`. -/
theorem evalParamWord_altBitWord_odd_and_even (k m : ℕ) :
    evalParamWord (k : ℤ) (k : ℤ) (altBitWord (2 * m + 1)) =
      Matrix.of ![![(genPell k (2 * m + 1) : ℤ), (genPell k (2 * m + 2) : ℤ)],
        ![(genPell k (2 * m) : ℤ), (genPell k (2 * m + 1) : ℤ)]] ∧
    evalParamWord (k : ℤ) (k : ℤ) (altBitWord (2 * m)) =
      (matParamA (k : ℤ) * matParamB (k : ℤ)) ^ m := by
  induction m with
  | zero =>
    constructor
    · apply ext_fin2 <;> simp [altBitWord, mul_apply_fin2]
    · rfl
  | succ m ih =>
    have h_even_step : altBitWord (2 * m + 2) = altBitWord (2 * m + 1) ++ [true] := by
      rw [altBitWord_succ]
      have hmod : ((2 * m + 1) % 2 == 1) = true := by
        simp [Nat.add_mod]
      rw [hmod]
    have h_odd_step : altBitWord (2 * (m + 1) + 1) = altBitWord (2 * m + 2) ++ [false] := by
      change altBitWord ((2 * m + 2) + 1) = altBitWord (2 * m + 2) ++ [false]
      rw [altBitWord_succ]
      have hmod : ((2 * m + 2) % 2 == 1) = false := by
        have : (2 * m + 2) % 2 = 0 := by omega
        simp [this]
      rw [hmod]
    have hp3 : (genPell k (2 * m + 3) : ℤ) =
        (k : ℤ) * (genPell k (2 * m + 2) : ℤ) + (genPell k (2 * m + 1) : ℤ) := by
      exact_mod_cast genPell_add_two k (2 * m + 1)
    have hp2 : (genPell k (2 * m + 2) : ℤ) =
        (k : ℤ) * (genPell k (2 * m + 1) : ℤ) + (genPell k (2 * m) : ℤ) := by
      exact_mod_cast genPell_add_two k (2 * m)
    have h_even_mat :
        evalParamWord (k : ℤ) (k : ℤ) (altBitWord (2 * m + 2)) =
          Matrix.of ![![(genPell k (2 * m + 3) : ℤ), (genPell k (2 * m + 2) : ℤ)],
            ![(genPell k (2 * m + 2) : ℤ), (genPell k (2 * m + 1) : ℤ)]] := by
      rw [h_even_step, evalParamWord_append, ih.1]
      change Matrix.of ![![(genPell k (2 * m + 1) : ℤ), (genPell k (2 * m + 2) : ℤ)],
          ![(genPell k (2 * m) : ℤ), (genPell k (2 * m + 1) : ℤ)]] *
        (matParamB (k : ℤ) * 1) = _
      rw [Matrix.mul_one]
      apply ext_fin2
      · simp only [mul_apply_fin2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          matParamB_zero_zero, mul_one, matParamB_one_zero]
        linarith [hp3]
      · simp [mul_apply_fin2]
      · simp only [mul_apply_fin2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          matParamB_zero_zero, mul_one, matParamB_one_zero]
        linarith [hp2]
      · simp [mul_apply_fin2]
    constructor
    · rw [h_odd_step, evalParamWord_append, h_even_mat]
      change Matrix.of ![![(genPell k (2 * m + 3) : ℤ), (genPell k (2 * m + 2) : ℤ)],
          ![(genPell k (2 * m + 2) : ℤ), (genPell k (2 * m + 1) : ℤ)]] *
        (matParamA (k : ℤ) * 1) = _
      rw [Matrix.mul_one]
      have hp4 : (genPell k (2 * (m + 1) + 2) : ℤ) =
          (k : ℤ) * (genPell k (2 * m + 3) : ℤ) + (genPell k (2 * m + 2) : ℤ) := by
        exact_mod_cast genPell_add_two k (2 * m + 2)
      have hp3_eq : genPell k (2 * (m + 1) + 1) = genPell k (2 * m + 3) := rfl
      have hp2_eq : genPell k (2 * (m + 1)) = genPell k (2 * m + 2) := rfl
      apply ext_fin2
      · simp [mul_apply_fin2, hp3_eq]
      · simp only [mul_apply_fin2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          matParamA_zero_one, matParamA_one_one, mul_one]
        linarith [hp4]
      · simp [mul_apply_fin2, hp2_eq]
      · simp only [mul_apply_fin2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          matParamA_zero_one, matParamA_one_one, mul_one, hp3_eq]
        linarith [hp3]
    · have h2 : altBitWord (2 * (m + 1)) = altBitWord (2 * m) ++ [false, true] := by
        change altBitWord (2 * m + 2) = _
        rw [h_even_step, altBitWord_succ, List.append_assoc]
        have hmod : ((2 * m) % 2 == 1) = false := by
          have : (2 * m) % 2 = 0 := by omega
          simp [this]
        rw [hmod]
        rfl
      rw [h2, evalParamWord_append, ih.2, pow_succ]
      congr 1
      change matParamA (k : ℤ) * (matParamB (k : ℤ) * 1) = _
      rw [Matrix.mul_one]

/-- For an even length `2 * m`, the alternating word `altBitWord (2 * m)` evaluates to
`(A(k) * B(k)) ^ m`. -/
theorem evalParamWord_altBitWord_two_mul (k m : ℕ) :
    evalParamWord (k : ℤ) (k : ℤ) (altBitWord (2 * m)) =
      (matParamA (k : ℤ) * matParamB (k : ℤ)) ^ m :=
  (evalParamWord_altBitWord_odd_and_even k m).2

/-- The `(0, 0)` and `(0, 1)` entries of `(A(k) * B(k)) ^ m` are `genPell k (2 * m + 1)` and
`genPell k (2 * m)`. -/
theorem matParamA_mul_matParamB_pow_row_zero (k m : ℕ) :
    ((matParamA (k : ℤ) * matParamB (k : ℤ)) ^ m) 0 0 = (genPell k (2 * m + 1) : ℤ) ∧
      ((matParamA (k : ℤ) * matParamB (k : ℤ)) ^ m) 0 1 = (genPell k (2 * m) : ℤ) := by
  rw [← evalParamWord_altBitWord_two_mul]
  induction m with
  | zero => simp
  | succ m _ =>
    have h_even_step : altBitWord (2 * (m + 1)) = altBitWord (2 * m + 1) ++ [true] := by
      change altBitWord ((2 * m + 1) + 1) = _
      rw [altBitWord_succ]
      have hmod : ((2 * m + 1) % 2 == 1) = true := by simp [Nat.add_mod]
      rw [hmod]
    rw [h_even_step, evalParamWord_append, (evalParamWord_altBitWord_odd_and_even k m).1]
    have hp3 : (genPell k (2 * (m + 1) + 1) : ℤ) =
        (k : ℤ) * (genPell k (2 * m + 2) : ℤ) + (genPell k (2 * m + 1) : ℤ) := by
      exact_mod_cast genPell_add_two k (2 * m + 1)
    have hp2_eq : genPell k (2 * (m + 1)) = genPell k (2 * m + 2) := rfl
    constructor
    · simp only [evalParamWord_cons_true, evalParamWord_nil, mul_apply_fin2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, matParamB_zero_zero,
        mul_one, matParamB_one_zero]
      linarith [hp3]
    · simp [mul_apply_fin2, hp2_eq]

/-- The alternating word `altBitWord n` achieves the universal upper bound `genPell k (n + 1)`
among all words of length `n` in `{A(k), B(k)}` (`1 ≤ k`). -/
theorem maxMatrixEntry_evalParamWord_altBitWord {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    maxMatrixEntry (evalParamWord (k : ℤ) (k : ℤ) (altBitWord n)) =
      (genPell k (n + 1) : ℤ) := by
  apply le_antisymm
  · simpa using maxMatrixEntry_evalParamWord_le_genPell hk (altBitWord n)
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h00 := (matParamA_mul_matParamB_pow_row_zero k m).1
      rw [← evalParamWord_altBitWord_two_mul] at h00
      rw [← h00]
      exact entry_le_maxMatrixEntry _ 0 0
    · have h01 : evalParamWord (k : ℤ) (k : ℤ) (altBitWord (2 * m + 1)) 0 1 =
          (genPell k (2 * m + 2) : ℤ) := by
        rw [(evalParamWord_altBitWord_odd_and_even k m).1]
        rfl
      rw [← h01]
      exact entry_le_maxMatrixEntry _ 0 1

end GeneralizedPellBounds

end Papers.arxiv_2402_04943

end
