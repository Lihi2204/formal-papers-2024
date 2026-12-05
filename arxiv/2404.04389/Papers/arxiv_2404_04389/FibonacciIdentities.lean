module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Fibonacci

/-!
# Matrix Recurrences, Telescoping Sums, and Asymptotics for Fibonacci Disks

This module establishes the linear-algebraic, combinatorial-summation, Binet, asymptotic, and
isoperimetric identities for Fibonacci numbers underlying the combinatorial perimeter and area of
disks in the $7$-valent equilateral triangle complex $X_7$.

## Main declarations

- `Papers.arxiv_2404_04389.fibMatrix`,
  `Papers.arxiv_2404_04389.diskRecMatrix`: the $2 \times 2$ transition matrices
  $\begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$ and
  $\begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix}$ over `ℕ`.
- `Papers.arxiv_2404_04389.fibMatrix_sq`,
  `Papers.arxiv_2404_04389.fibMatrix_pow_two_mul`,
  `Papers.arxiv_2404_04389.fibMatrix_pow_mulVec`,
  `Papers.arxiv_2404_04389.diskRecMatrix_pow_mulVec_one_zero`,
  `Papers.arxiv_2404_04389.diskRecMatrix_pow_mulVec_seven_zero`,
  `Papers.arxiv_2404_04389.diskRecMatrix_pow_mulVec_seven_zero_eq_fib`: matrix power
  and column-vector identities linking powers of `diskRecMatrix` to even- and odd-indexed
  Fibonacci numbers.
- `Papers.arxiv_2404_04389.diskRec_vec_succ_eq_mulVec`,
  `Papers.arxiv_2404_04389.diskRec_vec_succ_eq_pow_mulVec`,
  `Papers.arxiv_2404_04389.diskRec_fst_succ_eq_seven_mul_fib`,
  `Papers.arxiv_2404_04389.diskRec_snd_succ_eq_seven_mul_fib`,
  `Papers.arxiv_2404_04389.diskRec_fst_eq_seven_mul_fib`,
  `Papers.arxiv_2404_04389.diskRec_snd_eq_seven_mul_fib`,
  `Papers.arxiv_2404_04389.diskRec_add_succ_eq_seven_mul_fib`,
  `Papers.arxiv_2404_04389.diskRec_add_eq_seven_mul_fib`: closed-form Fibonacci
  evaluations for sequences `B, Y : ℕ → ℕ` satisfying the blue-yellow vertex recurrence.
- `Papers.arxiv_2404_04389.sum_fib_two_mul_Icc_add_one`,
  `Papers.arxiv_2404_04389.sum_fib_two_mul_Icc`,
  `Papers.arxiv_2404_04389.sum_fib_two_mul_sub_one_Icc`,
  `Papers.arxiv_2404_04389.sum_fib_two_mul_sub_two_Icc_add_one`,
  `Papers.arxiv_2404_04389.sum_fib_two_mul_sub_two_Icc`: finite summation identities
  for even- and odd-indexed Fibonacci numbers over `Finset.Icc 1 r`.
- `Papers.arxiv_2404_04389.two_le_four_mul_fib_add_three_mul_fib`,
  `Papers.arxiv_2404_04389.area_sum_eq_nat`,
  `Papers.arxiv_2404_04389.area_intFib_zero`,
  `Papers.arxiv_2404_04389.area_intFib_one`,
  `Papers.arxiv_2404_04389.area_intFib_succ_sub`,
  `Papers.arxiv_2404_04389.area_sum_eq_intFib`,
  `Papers.arxiv_2404_04389.natCast_area_eq_intFib`,
  `Papers.arxiv_2404_04389.area_seq_eq_sum`,
  `Papers.arxiv_2404_04389.area_seq_intCast_eq_intFib`,
  `Papers.arxiv_2404_04389.area_seq_eq_nat`: telescoping area formulas in both `Nat.fib`
  (for `2 ≤ r`) and signed `Int.fib` (valid for all `r : ℕ`, including `r = 0` and `r = 1`).
- `Papers.arxiv_2404_04389.coe_fib_eq_sub_div_sqrt_five`,
  `Papers.arxiv_2404_04389.fib_ne_sub_div_two`,
  `Papers.arxiv_2404_04389.fib_one_ne_sub_div_two`,
  `Papers.arxiv_2404_04389.tendsto_fib_div_fib_add`,
  `Papers.arxiv_2404_04389.tendsto_fib_two_mul_sub_two_div_fib_two_mul`,
  `Papers.arxiv_2404_04389.tendsto_fib_two_mul_sub_three_div_fib_two_mul`,
  `Papers.arxiv_2404_04389.four_div_goldenRatio_sq_add_three_div_goldenRatio_cube`,
  `Papers.arxiv_2404_04389.tendsto_area_expr_div_perim_expr`,
  `Papers.arxiv_2404_04389.tendsto_nat_area_expr_div_perim_expr`: Binet's formula,
  golden-ratio algebraic identities, and the asymptotic area-to-perimeter limit $\sqrt{5}$.
- `Papers.arxiv_2404_04389.goldenRatio_pow_le_fib_add_two`,
  `Papers.arxiv_2404_04389.goldenRatio_pow_two_mul_sub_two_le_fib_two_mul`,
  `Papers.arxiv_2404_04389.seven_mul_goldenRatio_pow_le_perim_expr`,
  `Papers.arxiv_2404_04389.fib_div_fib_le_one`,
  `Papers.arxiv_2404_04389.area_intFib_le_seven_mul_perim_expr`,
  `Papers.arxiv_2404_04389.area_nat_le_seven_mul_perim_expr`,
  `Papers.arxiv_2404_04389.area_intFib_div_perim_expr_le_seven`,
  `Papers.arxiv_2404_04389.four_mul_intFib_add_three_mul_intFib_eq_pow_add_pow`,
  `Papers.arxiv_2404_04389.area_intFib_lt_sqrt_five_mul_perim_expr`,
  `Papers.arxiv_2404_04389.area_intFib_div_perim_expr_lt_sqrt_five`: exponential lower
  bounds on perimeter and linear isoperimetric inequalities (both the paper's constant $7$ and
  the sharp strict constant $\sqrt{5}$).

## Source correspondence

Corresponds to `main.tex` (arXiv:2404.04389v1):
- `eqn:matrix_form` and Section 2 matrix recurrences: `fibMatrix`, `diskRecMatrix`,
  `fibMatrix_pow_two_mul`, `diskRecMatrix_pow_mulVec_seven_zero_eq_fib`,
  `diskRec_add_succ_eq_seven_mul_fib`.
- `thm:fib_area` telescoping summation and Section 4 asymptotics/isoperimetry:
  `sum_fib_two_mul_Icc`, `sum_fib_two_mul_sub_one_Icc`, `area_sum_eq_nat`, `area_sum_eq_intFib`,
  `tendsto_area_expr_div_perim_expr`, `area_intFib_le_seven_mul_perim_expr`.

## Formalization Notes

- In Section 4 (`main.tex` line 243), Binet's formula is written with denominator $2$, i.e.
  $F_r = (\phi^r - \psi^r) / 2$, rather than $\sqrt{5}$; the constant factor cancels in the
  subsequent Fibonacci ratios, so the limit calculation $\lim_{r \to \infty} A(r)/P(r) = \sqrt{5}$
  is unaffected. Here `coe_fib_eq_sub_div_sqrt_five` states the $\sqrt{5}$-normalized formula and
  `fib_ne_sub_div_two` records that the denominator-$2$ expression differs from $F_r$ for all
  $r \geq 1$.
- In Section 4 (`main.tex` line 245), the middle step of the limit display prints
  $- 2 \frac{-2}{F_{2r}}$ in place of $-\frac{2}{F_{2r}}$; both expressions tend to $0$ as
  $r \to \infty$.
- For `thm:fib_area` ($A(r) = 7(4F_{2r-2} + 3F_{2r-3} - 2)$), evaluating at $r = 0$ or $r = 1$
  requires the signed integer extension `Int.fib` ($F_{-1} = 1$, $F_{-2} = -1$, $F_{-3} = 2$),
  under which the formula holds for all $r \geq 0$ (`area_intFib_zero`, `area_intFib_one`,
  `area_sum_eq_intFib`), while over `Nat.fib` it holds for all $r \geq 2$ (`area_sum_eq_nat`).
-/

public section

namespace Papers.arxiv_2404_04389

/-! ### Section 1: Matrix Recurrences -/

/-- The $2 \times 2$ Fibonacci transition matrix
$\begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix}$ over `ℕ`. -/
def fibMatrix : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of ![![1, 1], ![1, 0]]

/-- Unfolding equation for `fibMatrix`. -/
theorem fibMatrix_def : fibMatrix = Matrix.of ![![1, 1], ![1, 0]] := by
  rfl

@[simp, grind =]
theorem fibMatrix_zero_zero : fibMatrix 0 0 = 1 := by
  rfl

@[simp, grind =]
theorem fibMatrix_zero_one : fibMatrix 0 1 = 1 := by
  rfl

@[simp, grind =]
theorem fibMatrix_one_zero : fibMatrix 1 0 = 1 := by
  rfl

@[simp, grind =]
theorem fibMatrix_one_one : fibMatrix 1 1 = 0 := by
  rfl

/-- Explicit matrix-vector action of `fibMatrix` on `![x, y]`. -/
theorem fibMatrix_mulVec (x y : ℕ) : fibMatrix.mulVec ![x, y] = ![x + y, x] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The $2 \times 2$ boundary vertex recurrence matrix
$\begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix}$ over `ℕ`. -/
def diskRecMatrix : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of ![![2, 1], ![1, 1]]

/-- Unfolding equation for `diskRecMatrix`. -/
theorem diskRecMatrix_def : diskRecMatrix = Matrix.of ![![2, 1], ![1, 1]] := by
  rfl

@[simp, grind =]
theorem diskRecMatrix_zero_zero : diskRecMatrix 0 0 = 2 := by
  rfl

@[simp, grind =]
theorem diskRecMatrix_zero_one : diskRecMatrix 0 1 = 1 := by
  rfl

@[simp, grind =]
theorem diskRecMatrix_one_zero : diskRecMatrix 1 0 = 1 := by
  rfl

@[simp, grind =]
theorem diskRecMatrix_one_one : diskRecMatrix 1 1 = 1 := by
  rfl

/-- Explicit matrix-vector action of `diskRecMatrix` on `![x, y]`. -/
theorem diskRecMatrix_mulVec (x y : ℕ) :
    diskRecMatrix.mulVec ![x, y] = ![2 * x + y, x + y] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The square of `fibMatrix` equals `diskRecMatrix`. -/
theorem fibMatrix_sq : fibMatrix ^ 2 = diskRecMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Even powers of `fibMatrix` equal powers of `diskRecMatrix`:
`fibMatrix ^ (2 * r) = diskRecMatrix ^ r`. -/
theorem fibMatrix_pow_two_mul (r : ℕ) : fibMatrix ^ (2 * r) = diskRecMatrix ^ r := by
  rw [pow_mul, fibMatrix_sq]

/-- Applying `fibMatrix ^ r` to `![1, 0]` produces `![Nat.fib (r + 1), Nat.fib r]`. -/
theorem fibMatrix_pow_mulVec (r : ℕ) :
    (fibMatrix ^ r).mulVec ![1, 0] = ![Nat.fib (r + 1), Nat.fib r] := by
  induction r with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, fibMatrix_mulVec, add_comm, ← Nat.fib_add_two]

/-- Applying `diskRecMatrix ^ r` to `![1, 0]` produces
`![Nat.fib (2 * r + 1), Nat.fib (2 * r)]`. -/
theorem diskRecMatrix_pow_mulVec_one_zero (r : ℕ) :
    (diskRecMatrix ^ r).mulVec ![1, 0] = ![Nat.fib (2 * r + 1), Nat.fib (2 * r)] := by
  rw [← fibMatrix_pow_two_mul, fibMatrix_pow_mulVec]

/-- Applying `diskRecMatrix ^ r` to `![7, 0]` factors out the scalar `7`. -/
theorem diskRecMatrix_pow_mulVec_seven_zero (r : ℕ) :
    (diskRecMatrix ^ r).mulVec ![7, 0] = 7 • (diskRecMatrix ^ r).mulVec ![1, 0] := by
  have hvec : (![7, 0] : Fin 2 → ℕ) = (7 : ℕ) • ![1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [hvec, Matrix.mulVec_smul]

/-- Applying `diskRecMatrix ^ r` to `![7, 0]` yields
`![7 * Nat.fib (2 * r + 1), 7 * Nat.fib (2 * r)]`. -/
theorem diskRecMatrix_pow_mulVec_seven_zero_eq_fib (r : ℕ) :
    (diskRecMatrix ^ r).mulVec ![7, 0] =
      ![7 * Nat.fib (2 * r + 1), 7 * Nat.fib (2 * r)] := by
  rw [diskRecMatrix_pow_mulVec_seven_zero, diskRecMatrix_pow_mulVec_one_zero]
  ext i
  fin_cases i <;> simp

/-- One step of the blue-yellow vertex recurrence `B (r + 1) = 2 * B r + Y r` and
`Y (r + 1) = B r + Y r` written in matrix-vector form via `diskRecMatrix`. -/
theorem diskRec_vec_succ_eq_mulVec {B Y : ℕ → ℕ}
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    {r : ℕ} (hr : 1 ≤ r) :
    ![B (r + 1), Y (r + 1)] = diskRecMatrix.mulVec ![B r, Y r] := by
  obtain ⟨hB, hY⟩ := hrec r hr
  rw [diskRecMatrix_mulVec, hB, hY]

/-- Any sequences `B, Y : ℕ → ℕ` with `B 1 = 7`, `Y 1 = 0`, and recurrence
`B (k + 1) = 2 * B k + Y k`, `Y (k + 1) = B k + Y k` for `1 ≤ k` satisfy
`![B (r + 1), Y (r + 1)] = (diskRecMatrix ^ r).mulVec ![7, 0]` for all `r : ℕ`. -/
theorem diskRec_vec_succ_eq_pow_mulVec {B Y : ℕ → ℕ}
    (hB1 : B 1 = 7) (hY1 : Y 1 = 0)
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    (r : ℕ) :
    ![B (r + 1), Y (r + 1)] = (diskRecMatrix ^ r).mulVec ![7, 0] := by
  induction r with
  | zero =>
    ext i
    fin_cases i <;> simp [hB1, hY1]
  | succ r ih =>
    rw [diskRec_vec_succ_eq_mulVec hrec (Nat.le_add_left 1 r), ih, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- For sequences `B, Y : ℕ → ℕ` satisfying `B 1 = 7`, `Y 1 = 0`, and the `diskRecMatrix`
recurrence from index `1` onward, `B (r + 1) = 7 * Nat.fib (2 * r + 1)` for all `r : ℕ`. -/
theorem diskRec_fst_succ_eq_seven_mul_fib {B Y : ℕ → ℕ}
    (hB1 : B 1 = 7) (hY1 : Y 1 = 0)
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    (r : ℕ) :
    B (r + 1) = 7 * Nat.fib (2 * r + 1) := by
  have h := congr_fun (diskRec_vec_succ_eq_pow_mulVec hB1 hY1 hrec r) 0
  rw [diskRecMatrix_pow_mulVec_seven_zero_eq_fib] at h
  simpa using h

/-- For sequences `B, Y : ℕ → ℕ` satisfying `B 1 = 7`, `Y 1 = 0`, and the `diskRecMatrix`
recurrence from index `1` onward, `Y (r + 1) = 7 * Nat.fib (2 * r)` for all `r : ℕ`. -/
theorem diskRec_snd_succ_eq_seven_mul_fib {B Y : ℕ → ℕ}
    (hB1 : B 1 = 7) (hY1 : Y 1 = 0)
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    (r : ℕ) :
    Y (r + 1) = 7 * Nat.fib (2 * r) := by
  have h := congr_fun (diskRec_vec_succ_eq_pow_mulVec hB1 hY1 hrec r) 1
  rw [diskRecMatrix_pow_mulVec_seven_zero_eq_fib] at h
  simpa using h

/-- For sequences `B, Y : ℕ → ℕ` satisfying `B 1 = 7`, `Y 1 = 0`, and the `diskRecMatrix`
recurrence, `B r = 7 * Nat.fib (2 * r - 1)` for every `1 ≤ r`. -/
theorem diskRec_fst_eq_seven_mul_fib {B Y : ℕ → ℕ}
    (hB1 : B 1 = 7) (hY1 : Y 1 = 0)
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    {r : ℕ} (hr : 1 ≤ r) :
    B r = 7 * Nat.fib (2 * r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hk, diskRec_fst_succ_eq_seven_mul_fib hB1 hY1 hrec k]

/-- For sequences `B, Y : ℕ → ℕ` satisfying `B 1 = 7`, `Y 1 = 0`, and the `diskRecMatrix`
recurrence, `Y r = 7 * Nat.fib (2 * r - 2)` for every `1 ≤ r`. -/
theorem diskRec_snd_eq_seven_mul_fib {B Y : ℕ → ℕ}
    (hB1 : B 1 = 7) (hY1 : Y 1 = 0)
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    {r : ℕ} (hr : 1 ≤ r) :
    Y r = 7 * Nat.fib (2 * r - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hk : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [hk, diskRec_snd_succ_eq_seven_mul_fib hB1 hY1 hrec k]

/-- For sequences `B, Y : ℕ → ℕ` satisfying `B 1 = 7`, `Y 1 = 0`, and the `diskRecMatrix`
recurrence, `B (r + 1) + Y (r + 1) = 7 * Nat.fib (2 * r + 2)` for all `r : ℕ`. -/
theorem diskRec_add_succ_eq_seven_mul_fib {B Y : ℕ → ℕ}
    (hB1 : B 1 = 7) (hY1 : Y 1 = 0)
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    (r : ℕ) :
    B (r + 1) + Y (r + 1) = 7 * Nat.fib (2 * r + 2) := by
  rw [diskRec_fst_succ_eq_seven_mul_fib hB1 hY1 hrec r,
    diskRec_snd_succ_eq_seven_mul_fib hB1 hY1 hrec r, ← mul_add, add_comm, ← Nat.fib_add_two]

/-- For sequences `B, Y : ℕ → ℕ` satisfying `B 1 = 7`, `Y 1 = 0`, and the `diskRecMatrix`
recurrence, `B r + Y r = 7 * Nat.fib (2 * r)` for every `1 ≤ r`. -/
theorem diskRec_add_eq_seven_mul_fib {B Y : ℕ → ℕ}
    (hB1 : B 1 = 7) (hY1 : Y 1 = 0)
    (hrec : ∀ k, 1 ≤ k → B (k + 1) = 2 * B k + Y k ∧ Y (k + 1) = B k + Y k)
    {r : ℕ} (hr : 1 ≤ r) :
    B r + Y r = 7 * Nat.fib (2 * r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hk : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [hk, diskRec_add_succ_eq_seven_mul_fib hB1 hY1 hrec k]

/-! ### Section 2: Even/Odd Fibonacci Summations & Area Telescoping -/

/-- Addition form of the even-indexed Fibonacci sum:
`(∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i)) + 1 = Nat.fib (2 * r + 1)`. -/
theorem sum_fib_two_mul_Icc_add_one (r : ℕ) :
    (∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i)) + 1 = Nat.fib (2 * r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 r), add_right_comm, ih]
    have hidx : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [hidx, ← Nat.fib_add_two]

/-- Sum of the first `r` positive even-indexed Fibonacci numbers:
`∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i) = Nat.fib (2 * r + 1) - 1`. -/
theorem sum_fib_two_mul_Icc (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i) = Nat.fib (2 * r + 1) - 1 :=
  Nat.eq_sub_of_add_eq (sum_fib_two_mul_Icc_add_one r)

/-- Sum of the first `r` odd-indexed Fibonacci numbers:
`∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i - 1) = Nat.fib (2 * r)`. -/
theorem sum_fib_two_mul_sub_one_Icc (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i - 1) = Nat.fib (2 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 r), ih]
    have hidx : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have hidx' : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [hidx, hidx', Nat.fib_add_two]

/-- Addition form of the shifted even-indexed Fibonacci sum for `1 ≤ r`:
`(∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i - 2)) + 1 = Nat.fib (2 * r - 1)`. -/
theorem sum_fib_two_mul_sub_two_Icc_add_one {r : ℕ} (hr : 1 ≤ r) :
    (∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i - 2)) + 1 = Nat.fib (2 * r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), add_right_comm, ih]
    have h1 : 2 * (m + 1) - 2 = (2 * m - 1) + 1 := by omega
    have h2 : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
    rw [h1, h2, Nat.fib_add_two]

/-- Shifted even-indexed Fibonacci sum for `1 ≤ r`:
`∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i - 2) = Nat.fib (2 * r - 1) - 1`. -/
theorem sum_fib_two_mul_sub_two_Icc {r : ℕ} (hr : 1 ≤ r) :
    ∑ i ∈ Finset.Icc 1 r, Nat.fib (2 * i - 2) = Nat.fib (2 * r - 1) - 1 :=
  Nat.eq_sub_of_add_eq (sum_fib_two_mul_sub_two_Icc_add_one hr)

/-- Non-truncation guard for the `ℕ` combinatorial area expression when `2 ≤ r`:
`2 ≤ 4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3)`. -/
theorem two_le_four_mul_fib_add_three_mul_fib {r : ℕ} (hr : 2 ≤ r) :
    2 ≤ 4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) := by
  have hpos : 1 ≤ Nat.fib (2 * r - 2) := Nat.fib_pos.mpr (by omega)
  omega

/-- Closed-form evaluation of the telescoping combinatorial area sum over `ℕ` for `2 ≤ r`. -/
theorem area_sum_eq_nat {r : ℕ} (hr : 2 ≤ r) :
    7 + 7 * ∑ i ∈ Finset.Icc 1 (r - 1), (4 * Nat.fib (2 * i - 1) + 3 * Nat.fib (2 * i - 2)) =
      7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) := by
  have hr1 : 1 ≤ r - 1 := by omega
  have hsum1 := sum_fib_two_mul_sub_one_Icc (r - 1)
  have hsum2 := sum_fib_two_mul_sub_two_Icc_add_one hr1
  have hidx1 : 2 * (r - 1) = 2 * r - 2 := by omega
  have hidx2 : 2 * (r - 1) - 1 = 2 * r - 3 := by omega
  rw [hidx1] at hsum1
  rw [hidx2] at hsum2
  have hsplit :
      ∑ i ∈ Finset.Icc 1 (r - 1), (4 * Nat.fib (2 * i - 1) + 3 * Nat.fib (2 * i - 2)) =
        4 * (∑ i ∈ Finset.Icc 1 (r - 1), Nat.fib (2 * i - 1)) +
          3 * (∑ i ∈ Finset.Icc 1 (r - 1), Nat.fib (2 * i - 2)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit, hsum1]
  omega

/-- At `r = 0`, the signed `Int.fib` combinatorial area expression evaluates to `0`. -/
theorem area_intFib_zero :
    7 * (4 * Int.fib (2 * (0 : ℤ) - 2) + 3 * Int.fib (2 * (0 : ℤ) - 3) - 2) = 0 := by
  have hneg3 : Int.fib (-3) = 2 := by
    have h := Int.fib_add_two (-3)
    norm_num at h ⊢
    omega
  norm_num [hneg3]

/-- At `r = 1`, the signed `Int.fib` combinatorial area expression evaluates to `7`. -/
theorem area_intFib_one :
    7 * (4 * Int.fib (2 * (1 : ℤ) - 2) + 3 * Int.fib (2 * (1 : ℤ) - 3) - 2) = 7 := by
  norm_num

/-- Step difference of the signed `Int.fib` combinatorial area expression for `1 ≤ r`. -/
theorem area_intFib_succ_sub {r : ℕ} (hr : 1 ≤ r) :
    7 * (4 * Int.fib (2 * ((r + 1 : ℕ) : ℤ) - 2) + 3 * Int.fib (2 * ((r + 1 : ℕ) : ℤ) - 3) - 2) -
        7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) =
      7 * (4 * (Nat.fib (2 * r - 1) : ℤ) + 3 * (Nat.fib (2 * r - 2) : ℤ)) := by
  have hf1 : Int.fib (2 * ((r + 1 : ℕ) : ℤ) - 2) =
      Int.fib (2 * (r : ℤ) - 2) + Int.fib (2 * (r : ℤ) - 1) := by
    have h := Int.fib_add_two (2 * (r : ℤ) - 2)
    have heq1 : 2 * (r : ℤ) - 2 + 2 = 2 * ((r + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    have heq2 : 2 * (r : ℤ) - 2 + 1 = 2 * (r : ℤ) - 1 := by ring
    rwa [heq1, heq2] at h
  have hf2 : Int.fib (2 * ((r + 1 : ℕ) : ℤ) - 3) =
      Int.fib (2 * (r : ℤ) - 3) + Int.fib (2 * (r : ℤ) - 2) := by
    have h := Int.fib_add_two (2 * (r : ℤ) - 3)
    have heq1 : 2 * (r : ℤ) - 3 + 2 = 2 * ((r + 1 : ℕ) : ℤ) - 3 := by push_cast; ring
    have heq2 : 2 * (r : ℤ) - 3 + 1 = 2 * (r : ℤ) - 2 := by ring
    rwa [heq1, heq2] at h
  have hc1 : 2 * (r : ℤ) - 1 = ((2 * r - 1 : ℕ) : ℤ) := by omega
  have hc2 : 2 * (r : ℤ) - 2 = ((2 * r - 2 : ℕ) : ℤ) := by omega
  rw [hf1, hf2, hc1, hc2, Int.fib_natCast, Int.fib_natCast]
  ring

/-- Closed-form evaluation of the telescoping combinatorial area sum in `ℤ` via `Int.fib`,
valid for all `1 ≤ r` (including `r = 1`). -/
theorem area_sum_eq_intFib {r : ℕ} (hr : 1 ≤ r) :
    (7 : ℤ) + 7 * ∑ i ∈ Finset.Icc 1 (r - 1),
        (4 * (Nat.fib (2 * i - 1) : ℤ) + 3 * (Nat.fib (2 * i - 2) : ℤ)) =
      7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have htop : m + 1 - 1 = m := by omega
    have hprev : m = (m - 1) + 1 := by omega
    rw [htop, hprev, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (m - 1)), ← hprev, mul_add,
      ← add_assoc, ih]
    have hstep := area_intFib_succ_sub hm
    linarith

/-- Compatibility between the `ℕ` combinatorial area expression and the signed `Int.fib`
expression for all `2 ≤ r`. -/
theorem natCast_area_eq_intFib {r : ℕ} (hr : 2 ≤ r) :
    ((7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) : ℕ) : ℤ) =
      7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) := by
  have hguard := two_le_four_mul_fib_add_three_mul_fib hr
  have hc1 : 2 * (r : ℤ) - 2 = ((2 * r - 2 : ℕ) : ℤ) := by omega
  have hc2 : 2 * (r : ℤ) - 3 = ((2 * r - 3 : ℕ) : ℤ) := by omega
  rw [Nat.cast_mul, Nat.cast_sub hguard, hc1, hc2, Int.fib_natCast, Int.fib_natCast]
  push_cast
  ring

/-- Any sequence `A : ℕ → ℕ` with `A 1 = 7` and step increment
`A (k + 1) = A k + 7 * (4 * Nat.fib (2 * k - 1) + 3 * Nat.fib (2 * k - 2))` for `1 ≤ k`
telescopes over `Finset.Icc 1 (r - 1)` for all `1 ≤ r`. -/
theorem area_seq_eq_sum {A : ℕ → ℕ}
    (hA1 : A 1 = 7)
    (hstep : ∀ k, 1 ≤ k →
      A (k + 1) = A k + 7 * (4 * Nat.fib (2 * k - 1) + 3 * Nat.fib (2 * k - 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    A r = 7 + 7 * ∑ i ∈ Finset.Icc 1 (r - 1),
      (4 * Nat.fib (2 * i - 1) + 3 * Nat.fib (2 * i - 2)) := by
  induction r, hr using Nat.le_induction with
  | base => simp [hA1]
  | succ m hm ih =>
    rw [hstep m hm, ih]
    have htop : m + 1 - 1 = m := by omega
    have hprev : m = (m - 1) + 1 := by omega
    rw [htop, hprev, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (m - 1)), ← hprev]
    ring

/-- Any sequence `A : ℕ → ℕ` with `A 0 = 0`, `A 1 = 7`, and step increment
`A (k + 1) = A k + 7 * (4 * Nat.fib (2 * k - 1) + 3 * Nat.fib (2 * k - 2))` for `1 ≤ k`
satisfies `(A r : ℤ) = 7 * (4 * Int.fib (2 * r - 2) + 3 * Int.fib (2 * r - 3) - 2)` for all
`r : ℕ` (including `r = 0` and `r = 1`). -/
theorem area_seq_intCast_eq_intFib {A : ℕ → ℕ}
    (hA0 : A 0 = 0) (hA1 : A 1 = 7)
    (hstep : ∀ k, 1 ≤ k →
      A (k + 1) = A k + 7 * (4 * Nat.fib (2 * k - 1) + 3 * Nat.fib (2 * k - 2)))
    (r : ℕ) :
    (A r : ℤ) = 7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [hA0, Nat.cast_zero, area_intFib_zero]
  · rw [area_seq_eq_sum hA1 hstep hr]
    push_cast
    exact area_sum_eq_intFib hr

/-- Any sequence `A : ℕ → ℕ` with `A 1 = 7` and step increment
`A (k + 1) = A k + 7 * (4 * Nat.fib (2 * k - 1) + 3 * Nat.fib (2 * k - 2))` for `1 ≤ k`
equals `7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2)` for every `2 ≤ r`. -/
theorem area_seq_eq_nat {A : ℕ → ℕ}
    (hA1 : A 1 = 7)
    (hstep : ∀ k, 1 ≤ k →
      A (k + 1) = A k + 7 * (4 * Nat.fib (2 * k - 1) + 3 * Nat.fib (2 * k - 2)))
    {r : ℕ} (hr : 2 ≤ r) :
    A r = 7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) := by
  rw [area_seq_eq_sum hA1 hstep (by omega), area_sum_eq_nat hr]

/-! ### Section 3: Binet's Formula, Golden Ratio Limits, Exponential Growth & Isoperimetry -/

/-- Binet's formula expressing `Nat.fib r` in terms of `Real.goldenRatio` and `Real.goldenConj`
with denominator `Real.sqrt 5`. -/
theorem coe_fib_eq_sub_div_sqrt_five (r : ℕ) :
    (Nat.fib r : ℝ) = (Real.goldenRatio ^ r - Real.goldenConj ^ r) / Real.sqrt 5 :=
  Real.coe_fib_eq r

/-- For every `1 ≤ r`, `Nat.fib r` is not equal to
`(Real.goldenRatio ^ r - Real.goldenConj ^ r) / 2`
(recording the denominator `Real.sqrt 5` versus `2` normalization). -/
theorem fib_ne_sub_div_two {r : ℕ} (hr : 1 ≤ r) :
    (Nat.fib r : ℝ) ≠ (Real.goldenRatio ^ r - Real.goldenConj ^ r) / 2 := by
  intro h
  have hfib_pos : (0 : ℝ) < (Nat.fib r : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr hr
  have hbinet := Real.coe_fib_eq r
  have hmul2 : 2 * (Nat.fib r : ℝ) = Real.goldenRatio ^ r - Real.goldenConj ^ r := by linarith
  have hmul5 : Real.sqrt 5 * (Nat.fib r : ℝ) = Real.goldenRatio ^ r - Real.goldenConj ^ r := by
    have h5ne : Real.sqrt 5 ≠ 0 := by positivity
    rw [hbinet, mul_div_cancel₀ _ h5ne]
  have heq : (2 : ℝ) = Real.sqrt 5 := mul_right_cancel₀ hfib_pos.ne' (hmul2.trans hmul5.symm)
  have hsq : (2 : ℝ) ^ 2 = Real.sqrt 5 ^ 2 := congr_arg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Specialization of `fib_ne_sub_div_two` at `r = 1`. -/
theorem fib_one_ne_sub_div_two :
    (Nat.fib 1 : ℝ) ≠ (Real.goldenRatio ^ 1 - Real.goldenConj ^ 1) / 2 :=
  fib_ne_sub_div_two le_rfl

/-- For any fixed shift `k : ℕ`, the ratio `Nat.fib n / Nat.fib (n + k)` tends to
`1 / Real.goldenRatio ^ k` as `n → ∞`. -/
theorem tendsto_fib_div_fib_add (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ) / (Nat.fib (n + k) : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, div_one]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hne : (Nat.fib n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.fib_pos.mpr hn).ne'
    simp [hne]
  | succ k ih =>
    have hstep : Filter.Tendsto
        (fun n : ℕ ↦ (Nat.fib (n + k) : ℝ) / (Nat.fib (n + k + 1) : ℝ))
        Filter.atTop (nhds (1 / Real.goldenRatio)) := by
      have hlim := tendsto_fib_div_fib_succ_atTop.comp (Filter.tendsto_add_atTop_nat k)
      rwa [← Real.inv_goldenRatio, inv_eq_one_div] at hlim
    have hprod := ih.mul hstep
    have hlim_eq : (1 / Real.goldenRatio ^ k) * (1 / Real.goldenRatio) =
        1 / Real.goldenRatio ^ (k + 1) := by
      have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
      rw [pow_succ]
      field_simp [hφ]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    have hnk : (Nat.fib (n + k) : ℝ) ≠ 0 := by
      have hpos : 0 < n + k := by omega
      exact_mod_cast (Nat.fib_pos.mpr hpos).ne'
    have hassoc : n + (k + 1) = n + k + 1 := by omega
    rw [hassoc]
    field_simp [hnk]

/-- The even-index Fibonacci ratio `Nat.fib (2 * r - 2) / Nat.fib (2 * r)` tends to
`1 / Real.goldenRatio ^ 2` as `r → ∞`. -/
theorem tendsto_fib_two_mul_sub_two_div_fib_two_mul :
    Filter.Tendsto (fun r : ℕ ↦ (Nat.fib (2 * r - 2) : ℝ) / (Nat.fib (2 * r) : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) := by
  have hsub : Filter.Tendsto (fun r : ℕ ↦ 2 * r - 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun r hr ↦ by omega⟩
  refine ((tendsto_fib_div_fib_add 2).comp hsub).congr' ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
  dsimp only [Function.comp_apply]
  have hidx : 2 * r - 2 + 2 = 2 * r := by omega
  rw [hidx]

/-- The shifted Fibonacci ratio `Nat.fib (2 * r - 3) / Nat.fib (2 * r)` tends to
`1 / Real.goldenRatio ^ 3` as `r → ∞`. -/
theorem tendsto_fib_two_mul_sub_three_div_fib_two_mul :
    Filter.Tendsto (fun r : ℕ ↦ (Nat.fib (2 * r - 3) : ℝ) / (Nat.fib (2 * r) : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 3)) := by
  have hsub : Filter.Tendsto (fun r : ℕ ↦ 2 * r - 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun r hr ↦ by omega⟩
  refine ((tendsto_fib_div_fib_add 3).comp hsub).congr' ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
  dsimp only [Function.comp_apply]
  have hidx : 2 * r - 3 + 3 = 2 * r := by omega
  rw [hidx]

private lemma four_div_sq_add_three_div_cube_of_sq_eq {x : ℝ}
    (hx : x ≠ 0) (hx2 : x ^ 2 = x + 1) :
    4 / x ^ 2 + 3 / x ^ 3 = 2 * x - 1 := by
  refine mul_right_cancel₀ (pow_ne_zero 3 hx) ?_
  have hlhs : (4 / x ^ 2 + 3 / x ^ 3) * x ^ 3 = 4 * x + 3 := by
    field_simp [hx]
  have hx3 : x ^ 3 = 2 * x + 1 := by
    calc
      x ^ 3 = x * x ^ 2 := by ring
      _ = x * (x + 1) := by rw [hx2]
      _ = x ^ 2 + x := by ring
      _ = 2 * x + 1 := by rw [hx2]; ring
  rw [hlhs, hx3]
  calc
    4 * x + 3 = 4 * (x + 1) - 1 := by ring
    _ = 4 * x ^ 2 - 1 := by rw [← hx2]
    _ = (2 * x - 1) * (2 * x + 1) := by ring

/-- Algebraic golden-ratio identity `4 / φ ^ 2 + 3 / φ ^ 3 = √5`. -/
theorem four_div_goldenRatio_sq_add_three_div_goldenRatio_cube :
    4 / Real.goldenRatio ^ 2 + 3 / Real.goldenRatio ^ 3 = Real.sqrt 5 := by
  rw [four_div_sq_add_three_div_cube_of_sq_eq Real.goldenRatio_ne_zero Real.goldenRatio_sq]
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sub_goldenConj]

private lemma tendsto_const_div_fib_two_mul (c : ℝ) :
    Filter.Tendsto (fun r : ℕ ↦ c / (Nat.fib (2 * r) : ℝ)) Filter.atTop (nhds 0) := by
  have hfib_atTop : Filter.Tendsto (fun r : ℕ ↦ (Nat.fib (2 * r) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
    refine Filter.eventually_atTop.mpr ⟨3, fun r hr ↦ ?_⟩
    dsimp only
    have hle : r ≤ Nat.fib (2 * r) := by
      have h5 : 5 ≤ 2 * r := by omega
      exact le_trans (by omega : r ≤ 2 * r) (Nat.le_fib_self h5)
    exact_mod_cast hle
  exact tendsto_const_nhds.div_atTop hfib_atTop

/-- The ratio of the `Int.fib` combinatorial area expression to the combinatorial perimeter
expression `7 * Nat.fib (2 * r)` tends to `Real.sqrt 5` as `r → ∞`. -/
theorem tendsto_area_expr_div_perim_expr :
    Filter.Tendsto
      (fun r : ℕ ↦
        ((7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) : ℤ) : ℝ) /
          (7 * (Nat.fib (2 * r) : ℝ)))
      Filter.atTop (nhds (Real.sqrt 5)) := by
  have hmain : Filter.Tendsto
      (fun r : ℕ ↦
        4 * ((Nat.fib (2 * r - 2) : ℝ) / (Nat.fib (2 * r) : ℝ)) +
          3 * ((Nat.fib (2 * r - 3) : ℝ) / (Nat.fib (2 * r) : ℝ)) -
          2 / (Nat.fib (2 * r) : ℝ))
      Filter.atTop
      (nhds (4 * (1 / Real.goldenRatio ^ 2) + 3 * (1 / Real.goldenRatio ^ 3) - 0)) :=
    ((tendsto_fib_two_mul_sub_two_div_fib_two_mul.const_mul 4).add
      (tendsto_fib_two_mul_sub_three_div_fib_two_mul.const_mul 3)).sub
      (tendsto_const_div_fib_two_mul 2)
  have hval : 4 * (1 / Real.goldenRatio ^ 2) + 3 * (1 / Real.goldenRatio ^ 3) - 0 =
      Real.sqrt 5 := by
    rw [← four_div_goldenRatio_sq_add_three_div_goldenRatio_cube]
    ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
  dsimp only
  have hc1 : 2 * (r : ℤ) - 2 = ((2 * r - 2 : ℕ) : ℤ) := by omega
  have hc2 : 2 * (r : ℤ) - 3 = ((2 * r - 3 : ℕ) : ℤ) := by omega
  have hfib_ne : (Nat.fib (2 * r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < 2 * r)).ne'
  rw [hc1, hc2, Int.fib_natCast, Int.fib_natCast]
  push_cast
  field_simp [hfib_ne]

/-- `Nat.fib` formulation of the asymptotic area-to-perimeter limit `Real.sqrt 5`. -/
theorem tendsto_nat_area_expr_div_perim_expr :
    Filter.Tendsto
      (fun r : ℕ ↦
        ((7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) : ℕ) : ℝ) /
          (7 * (Nat.fib (2 * r) : ℝ)))
      Filter.atTop (nhds (Real.sqrt 5)) := by
  refine tendsto_area_expr_div_perim_expr.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
  dsimp only
  have hcast : ((7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) : ℕ) : ℝ) =
      ((7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) : ℤ) : ℝ) := by
    exact_mod_cast natCast_area_eq_intFib hr
  rw [hcast]

/-- Exponential lower bound `Real.goldenRatio ^ k ≤ Nat.fib (k + 2)` for all `k : ℕ`. -/
theorem goldenRatio_pow_le_fib_add_two :
    ∀ k : ℕ, Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ)
  | 0 => by simp
  | 1 => by
    have hfib3 : Nat.fib 3 = 2 := rfl
    rw [pow_one, show (1 + 2 : ℕ) = 3 from rfl, hfib3, Nat.cast_ofNat]
    exact Real.goldenRatio_lt_two.le
  | k + 2 => by
    have ih0 := goldenRatio_pow_le_fib_add_two k
    have ih1 := goldenRatio_pow_le_fib_add_two (k + 1)
    have hpow : Real.goldenRatio ^ (k + 2) =
        Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
      calc
        Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := pow_add _ k 2
        _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by rw [pow_succ]; ring
    have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 1 + 2) := Nat.fib_add_two
    rw [hpow, hfib, Nat.cast_add]
    linarith

/-- Exponential lower bound `Real.goldenRatio ^ (2 * r - 2) ≤ Nat.fib (2 * r)` for `1 ≤ r`. -/
theorem goldenRatio_pow_two_mul_sub_two_le_fib_two_mul {r : ℕ} (hr : 1 ≤ r) :
    Real.goldenRatio ^ (2 * r - 2) ≤ (Nat.fib (2 * r) : ℝ) := by
  have hidx : 2 * r - 2 + 2 = 2 * r := by omega
  simpa [hidx] using goldenRatio_pow_le_fib_add_two (2 * r - 2)

/-- Exponential lower bound `7 * Real.goldenRatio ^ (2 * r - 2) ≤ 7 * Nat.fib (2 * r)` on the
combinatorial perimeter expression for `1 ≤ r`. -/
theorem seven_mul_goldenRatio_pow_le_perim_expr {r : ℕ} (hr : 1 ≤ r) :
    7 * Real.goldenRatio ^ (2 * r - 2) ≤ 7 * (Nat.fib (2 * r) : ℝ) :=
  mul_le_mul_of_nonneg_left (goldenRatio_pow_two_mul_sub_two_le_fib_two_mul hr) (by norm_num)

/-- Monotonicity ratio bound `Nat.fib q / Nat.fib r ≤ 1` whenever `q ≤ r` and `1 ≤ r`. -/
theorem fib_div_fib_le_one {q r : ℕ} (hqr : q ≤ r) (hr : 1 ≤ r) :
    (Nat.fib q : ℝ) / (Nat.fib r : ℝ) ≤ 1 := by
  rw [div_le_one (by exact_mod_cast Nat.fib_pos.mpr hr)]
  exact_mod_cast Nat.fib_mono hqr

/-- All-radius integer linear isoperimetric inequality:
`7 * (4 * Int.fib (2 * r - 2) + 3 * Int.fib (2 * r - 3) - 2) ≤ 7 * (7 * Nat.fib (2 * r))`
for every `r : ℕ` (including `r = 0` and `r = 1`). -/
theorem area_intFib_le_seven_mul_perim_expr (r : ℕ) :
    7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) ≤
      7 * (7 * (Nat.fib (2 * r) : ℤ)) := by
  rcases r with _ | _ | k
  · rw [Nat.cast_zero, area_intFib_zero]
    simp
  · rw [Nat.zero_add, Nat.cast_one, area_intFib_one]
    norm_num
  · set r := k + 2
    have hr : 2 ≤ r := by omega
    have hc1 : 2 * (r : ℤ) - 2 = ((2 * r - 2 : ℕ) : ℤ) := by omega
    have hc2 : 2 * (r : ℤ) - 3 = ((2 * r - 3 : ℕ) : ℤ) := by omega
    have hm1 : (Nat.fib (2 * r - 2) : ℤ) ≤ (Nat.fib (2 * r) : ℤ) :=
      Int.ofNat_le.mpr (Nat.fib_mono (by omega))
    have hm2 : (Nat.fib (2 * r - 3) : ℤ) ≤ (Nat.fib (2 * r) : ℤ) :=
      Int.ofNat_le.mpr (Nat.fib_mono (by omega))
    rw [hc1, hc2, Int.fib_natCast, Int.fib_natCast]
    linarith

/-- Natural-number linear isoperimetric inequality for `2 ≤ r`. -/
theorem area_nat_le_seven_mul_perim_expr {r : ℕ} (hr : 2 ≤ r) :
    7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) ≤
      7 * (7 * Nat.fib (2 * r)) := by
  have h := area_intFib_le_seven_mul_perim_expr r
  rw [← natCast_area_eq_intFib hr] at h
  exact_mod_cast h

/-- Real ratio form of the linear isoperimetric inequality (`A(r) / P(r) ≤ 7`) for `1 ≤ r`. -/
theorem area_intFib_div_perim_expr_le_seven {r : ℕ} (hr : 1 ≤ r) :
    ((7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) : ℤ) : ℝ) /
        (7 * (Nat.fib (2 * r) : ℝ)) ≤ 7 := by
  have hperim_pos : (0 : ℝ) < 7 * (Nat.fib (2 * r) : ℝ) := by
    have hfib : (0 : ℝ) < (Nat.fib (2 * r) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    linarith
  rw [div_le_iff₀ hperim_pos]
  exact_mod_cast area_intFib_le_seven_mul_perim_expr r

private lemma four_div_goldenConj_sq_add_three_div_goldenConj_cube :
    4 / Real.goldenConj ^ 2 + 3 / Real.goldenConj ^ 3 = -Real.sqrt 5 := by
  rw [four_div_sq_add_three_div_cube_of_sq_eq Real.goldenConj_ne_zero Real.goldenConj_sq]
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sub_goldenConj]

/-- Exact Binet-Lucas identity
`4 * Int.fib (2 * r - 2) + 3 * Int.fib (2 * r - 3) = φ ^ (2 * r) + ψ ^ (2 * r)`
for all `r : ℕ`. -/
theorem four_mul_intFib_add_three_mul_intFib_eq_pow_add_pow (r : ℕ) :
    4 * (Int.fib (2 * (r : ℤ) - 2) : ℝ) + 3 * (Int.fib (2 * (r : ℤ) - 3) : ℝ) =
      Real.goldenRatio ^ (2 * r) + Real.goldenConj ^ (2 * r) := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hψ : Real.goldenConj ≠ 0 := Real.goldenConj_ne_zero
  have h5ne : Real.sqrt 5 ≠ 0 := by positivity
  rw [Real.coe_intFib_eq, Real.coe_intFib_eq]
  have hφ2 : Real.goldenRatio ^ (2 * (r : ℤ) - 2) =
      Real.goldenRatio ^ (2 * r) / Real.goldenRatio ^ 2 := by
    rw [zpow_sub₀ hφ]
    norm_cast
  have hφ3 : Real.goldenRatio ^ (2 * (r : ℤ) - 3) =
      Real.goldenRatio ^ (2 * r) / Real.goldenRatio ^ 3 := by
    rw [zpow_sub₀ hφ]
    norm_cast
  have hψ2 : Real.goldenConj ^ (2 * (r : ℤ) - 2) =
      Real.goldenConj ^ (2 * r) / Real.goldenConj ^ 2 := by
    rw [zpow_sub₀ hψ]
    norm_cast
  have hψ3 : Real.goldenConj ^ (2 * (r : ℤ) - 3) =
      Real.goldenConj ^ (2 * r) / Real.goldenConj ^ 3 := by
    rw [zpow_sub₀ hψ]
    norm_cast
  rw [hφ2, hφ3, hψ2, hψ3]
  calc
    4 * ((Real.goldenRatio ^ (2 * r) / Real.goldenRatio ^ 2 -
          Real.goldenConj ^ (2 * r) / Real.goldenConj ^ 2) / Real.sqrt 5) +
        3 * ((Real.goldenRatio ^ (2 * r) / Real.goldenRatio ^ 3 -
          Real.goldenConj ^ (2 * r) / Real.goldenConj ^ 3) / Real.sqrt 5)
      = (Real.goldenRatio ^ (2 * r) * (4 / Real.goldenRatio ^ 2 + 3 / Real.goldenRatio ^ 3) -
          Real.goldenConj ^ (2 * r) * (4 / Real.goldenConj ^ 2 + 3 / Real.goldenConj ^ 3)) /
          Real.sqrt 5 := by ring
    _ = (Real.goldenRatio ^ (2 * r) * Real.sqrt 5 -
          Real.goldenConj ^ (2 * r) * (-Real.sqrt 5)) / Real.sqrt 5 := by
        rw [four_div_goldenRatio_sq_add_three_div_goldenRatio_cube,
          four_div_goldenConj_sq_add_three_div_goldenConj_cube]
    _ = Real.goldenRatio ^ (2 * r) + Real.goldenConj ^ (2 * r) := by
        field_simp [h5ne]
        ring

/-- Sharp strict linear isoperimetric bound: for every `1 ≤ r`, the combinatorial area expression
is strictly bounded above by `Real.sqrt 5` times `7 * Nat.fib (2 * r)`. -/
theorem area_intFib_lt_sqrt_five_mul_perim_expr {r : ℕ} (hr : 1 ≤ r) :
    ((7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) : ℤ) : ℝ) <
      Real.sqrt 5 * (7 * (Nat.fib (2 * r) : ℝ)) := by
  have hlucas := four_mul_intFib_add_three_mul_intFib_eq_pow_add_pow r
  have hbinet : Real.sqrt 5 * (Nat.fib (2 * r) : ℝ) =
      Real.goldenRatio ^ (2 * r) - Real.goldenConj ^ (2 * r) := by
    have h5ne : Real.sqrt 5 ≠ 0 := by positivity
    rw [Real.coe_fib_eq, mul_div_cancel₀ _ h5ne]
  have hψ_sq_lt_one : Real.goldenConj ^ 2 < 1 := by
    rw [Real.goldenConj_sq]
    linarith [Real.goldenConj_neg]
  have hψ_pow_lt_one : Real.goldenConj ^ (2 * r) < 1 := by
    rw [pow_mul]
    exact pow_lt_one₀ (sq_nonneg _) hψ_sq_lt_one (by omega)
  push_cast
  linarith

/-- Sharp strict ratio bound `A(r) / P(r) < Real.sqrt 5` for every `1 ≤ r`. -/
theorem area_intFib_div_perim_expr_lt_sqrt_five {r : ℕ} (hr : 1 ≤ r) :
    ((7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) : ℤ) : ℝ) /
        (7 * (Nat.fib (2 * r) : ℝ)) < Real.sqrt 5 := by
  have hperim_pos : (0 : ℝ) < 7 * (Nat.fib (2 * r) : ℝ) := by
    have hfib : (0 : ℝ) < (Nat.fib (2 * r) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    linarith
  rw [div_lt_iff₀ hperim_pos]
  exact area_intFib_lt_sqrt_five_mul_perim_expr hr

end Papers.arxiv_2404_04389
