module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Shpilrain and Bianca Sosnovski, "Cayley hashing with cookies", arXiv:2402.04943 (v1),
https://arxiv.org/abs/2402.04943v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2402_04943.MatrixGrowth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Growth Constants, Pell-Fibonacci Comparisons, and `L¹`-Norm Preimage Reduction

This module formalizes the golden-ratio growth constants, Pell closed-form and 256-bit threshold
bounds, `(A(2) B(-2) B(-2) A(2))^m` entry bounds, Pell-Fibonacci comparisons, concrete 256-bit
and 512-bit collision thresholds, and unique `L¹`-norm preimage reduction for `{A(2), B(2)}` from
`arXiv:2402.04943v1` (*"Cayley hashing with cookies"* by Vladimir Shpilrain and Bianca Sosnovski).

## Main declarations (in `namespace Papers.arxiv_2402_04943`)

* `cookieGrowthBase`, `cookieGrowthBase_eq_goldenRatio_sq`, `goldenRatio_bounds`,
  `cookieGrowthBase_bounds`, `cookieGrowthBase_sq_eq`, `cookieGrowthBase_sq_gt`: exact growth base
  `(3 + √5) / 2 = Real.goldenRatio ^ 2 ≈ 2.618` and numerical bounds.
* `pell_succ_eq_closed_form`, `pell_succ_le_one_add_sqrt_two_pow`, `pell_add_one`,
  `pell_201_lt_two_pow_255`, `pell_202_lt_two_pow_256`, `two_pow_256_lt_pell_203`:
  closed-form formula, exponential bound, addition formula, and exact 256-bit Pell thresholds.
* `matABBA_eq`, `sqrt_two_add_sqrt_three_bounds`, `matABBA_pow_entry_abs_le`,
  `matBBAA_entry_abs_gt_matABBA`: exact growth bound `O((√(2 + √3))^n)` for
  `(A(2) B(-2) B(-2) A(2))^m` and finite-length `n = 4` comparison with `B(-2)^2 A(2)^2`
  (Section 5 item 4).
* `pell_le_fib_two_mul`, `pell_succ_le_fib_two_mul_add_one`, `cookie_bound_step_le`,
  `pell_succ_le_cookieMax_of_ge_fifteen`: comparison inequalities between `Nat.pell` and `Nat.fib`.
* `fib_succ_le_goldenRatio_pow`, `goldenRatio_pow_div_two_le_fib_succ`,
  `maxMatrixEntry_evalParamWord_one_altBitWord_le_goldenRatio_pow`,
  `fib_two_mul_add_one_le_cookieGrowthBase_pow`, `cookieGrowthBase_pow_div_two_le_fib`,
  `cookieMax_184_lt_two_pow_255`, `fib_two_mul_184_add_one_lt`,
  `fib_two_mul_368_add_one_lt_two_pow_511`, `fib_two_mul_368_add_one_lt`:
  two-sided exponential growth and concrete 256-bit (`n = 184`) and 512-bit (`n = 368`) bounds.
* `matrixL1Norm`, `matrixL1Norm_mul_inv_of_append_false`,
  `matrixL1Norm_mul_inv_of_append_true`, `matrixL1Norm_mul_inv_lt_xor_of_ne_nil`:
  unique `L¹`-norm reduction step for products in `{A(2), B(2)}`.

## Source correspondence

* `\label{growth}` (Section 5, item 2, line 245 & Section 5.1, line 294 & Section 9, line 504):
  `maxMatrixEntry_evalParamWord_one_altBitWord_le_goldenRatio_pow`,
  `cookieGrowthBase_eq_goldenRatio_sq`, `goldenRatio_bounds`, `cookieGrowthBase_bounds`,
  `cookieGrowthBase_sq_eq`, `cookieGrowthBase_sq_gt`.
* `\label{growth}` (Section 5, item 3, lines 250–255):
  `pell_succ_eq_closed_form`, `pell_succ_le_one_add_sqrt_two_pow`,
  `pell_201_lt_two_pow_255`, `pell_202_lt_two_pow_256`, `two_pow_256_lt_pell_203`.
* `\label{growth}` (Section 5, item 4, lines 261–265):
  `matABBA_eq`, `sqrt_two_add_sqrt_three_bounds`, `matABBA_pow_entry_abs_le`,
  `matBBAA_entry_abs_gt_matABBA`.
* `\label{fastest}` (Section 5.1, lines 281–299 & Section 9, lines 503–506):
  `cookie_bound_step_le`, `pell_succ_le_cookieMax_of_ge_fifteen`,
  `fib_two_mul_add_one_le_cookieGrowthBase_pow`, `cookieGrowthBase_pow_div_two_le_fib`,
  `cookieMax_184_lt_two_pow_255`, `fib_two_mul_184_add_one_lt`,
  `fib_two_mul_368_add_one_lt_two_pow_511`, `fib_two_mul_368_add_one_lt`.
* `\label{security}` (Section 6, lines 308–309):
  `matrixL1Norm_mul_inv_of_append_false`, `matrixL1Norm_mul_inv_of_append_true`,
  `matrixL1Norm_mul_inv_lt_xor_of_ne_nil`.

## Formalization Notes

* In Section 5 item 2 (`main.tex` line 245, `arXiv:2402.04943v1`), the paper writes
  `(3 / 2 + √5 / 2) ≈ 1.618`; in fact `Real.goldenRatio = (1 + √5) / 2 ≈ 1.618`
  (`goldenRatio_bounds`), while `cookieGrowthBase = (3 + √5) / 2 = Real.goldenRatio ^ 2 ≈ 2.618`
  (`cookieGrowthBase_bounds`). Similarly, in Section 5.1 (line 294) and Section 9 (line 504),
  the paper writes `(7 / 2 + 3 √5 / 2) ≈ 2.618`; in fact
  `7 / 2 + 3 * √5 / 2 = cookieGrowthBase ^ 2 ≈ 6.854` (`cookieGrowthBase_sq_eq`,
  `cookieGrowthBase_sq_gt`), whereas the actual growth base per step of `C = X Y` is
  `cookieGrowthBase = (3 + √5) / 2 ≈ 2.618` (`fib_two_mul_add_one_le_cookieGrowthBase_pow`),
  consistent with the paper's numerical threshold `184 ≈ 256 log_{2.618} 2`.
* In Section 5 item 3 (`main.tex` lines 250–255, `arXiv:2402.04943v1`), the closed-form maximal
  entry for a length-`n` word in `{A(2), B(2)}` is `Nat.pell (n + 1)` (`pell_succ_eq_closed_form`).
  Exact integer evaluation gives `Nat.pell 201 < 2 ^ 255` (`pell_201_lt_two_pow_255`, covering
  every 256-bit prime `p ≥ 2 ^ 255` for length `≤ 200`), `Nat.pell 202 < 2 ^ 256`
  (`pell_202_lt_two_pow_256`, for length `≤ 201` with `p ≥ 2 ^ 256`), and
  `2 ^ 256 < Nat.pell 203` (`two_pow_256_lt_pell_203`, exact upper sharpness at length `n = 202`,
  since `256 log_{1 + √2}(2) ≈ 201.33`).
* In Section 5 item 4 (`main.tex` line 261, `arXiv:2402.04943v1`), `(A(2) B(-2) B(-2) A(2))^m`
  grows as `O((√(2 + √3))^(4m))` (`matABBA_pow_entry_abs_le`), while at finite length `n = 4` the
  word `B(-2) B(-2) A(2) A(2)` evaluates to `![![1, 4], ![-4, -15]]` with entry magnitude
  `15 > 12` exceeding both `A(2) B(-2) B(-2) A(2)` and `(√(2 + √3))^4 = 7 + 4√3`
  (`matBBAA_entry_abs_gt_matABBA`).
-/

public section

namespace Papers.arxiv_2402_04943

private lemma mul_apply_fin2 {R : Type*} [Semiring R]
    (M N : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma ext_fin2 {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-! ### Golden Ratio, Cookie Growth Base, and Pell Closed-Form Formula -/

section GrowthConstantsAndPellClosedForm

/-- The growth base `(3 + √5) / 2 = φ^2 ≈ 2.618` per matrix factor `C = X Y = A(1) B(1)`. -/
noncomputable def cookieGrowthBase : ℝ := (3 + Real.sqrt 5) / 2

/-- The cookie growth base `(3 + √5) / 2` equals the square of Mathlib's `Real.goldenRatio`. -/
theorem cookieGrowthBase_eq_goldenRatio_sq : cookieGrowthBase = Real.goldenRatio ^ 2 := by
  rw [Real.goldenRatio_sq, cookieGrowthBase, Real.goldenRatio]
  ring

/-- Numerical bounds `1.618 < Real.goldenRatio < 1.619`. -/
theorem goldenRatio_bounds :
    (1.618 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < (1.619 : ℝ) := by
  have h_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h_hi : Real.sqrt 5 < (2.238 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [Real.goldenRatio]
  constructor <;> linarith

/-- Numerical bounds `2.618 < cookieGrowthBase < 2.619`. -/
theorem cookieGrowthBase_bounds :
    (2.618 : ℝ) < cookieGrowthBase ∧ cookieGrowthBase < (2.619 : ℝ) := by
  have h := goldenRatio_bounds
  have heq : cookieGrowthBase = Real.goldenRatio + 1 := by
    rw [cookieGrowthBase, Real.goldenRatio]
    ring
  rw [heq]
  constructor <;> linarith

/-- The square of `cookieGrowthBase` is `7 / 2 + 3 * √5 / 2`. -/
theorem cookieGrowthBase_sq_eq : cookieGrowthBase ^ 2 = 7 / 2 + 3 * Real.sqrt 5 / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold cookieGrowthBase
  linear_combination (1 / 4 : ℝ) * h5

/-- Numerical lower bound `6.85 < 7 / 2 + 3 * √5 / 2`, clarifying that `7 / 2 + 3 * √5 / 2` is
`cookieGrowthBase ^ 2 ≈ 6.854` whereas `cookieGrowthBase = (3 + √5) / 2 ≈ 2.618`. -/
theorem cookieGrowthBase_sq_gt : (6.85 : ℝ) < 7 / 2 + 3 * Real.sqrt 5 / 2 := by
  have h_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Exact closed-form expression for the maximum entry `Nat.pell (n + 1)` of alternating products
of length `n` in `{A(2), B(2)}` (Section 5 item 3). -/
theorem pell_succ_eq_closed_form (n : ℕ) :
    (Nat.pell (n + 1) : ℝ) =
      (1 / 2 + 1 / Real.sqrt 8) * (1 + Real.sqrt 2) ^ n +
        (1 / 2 - 1 / Real.sqrt 8) * (1 - Real.sqrt 2) ^ n := by
  suffices h :
      (Nat.pell (n + 1) : ℝ) =
        (1 / 2 + 1 / Real.sqrt 8) * (1 + Real.sqrt 2) ^ n +
          (1 / 2 - 1 / Real.sqrt 8) * (1 - Real.sqrt 2) ^ n ∧
      (Nat.pell (n + 2) : ℝ) =
        (1 / 2 + 1 / Real.sqrt 8) * (1 + Real.sqrt 2) ^ (n + 1) +
          (1 / 2 - 1 / Real.sqrt 8) * (1 - Real.sqrt 2) ^ (n + 1) from h.1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h8_eq : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  induction n with
  | zero =>
    constructor
    · simp only [zero_add, Nat.pell_one, Nat.cast_one, pow_zero, mul_one]
      ring
    · simp only [zero_add, Nat.pell_two, Nat.cast_ofNat, pow_one, h8]
      field_simp [hsqrt2_ne]
      ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hp : (Nat.pell (m + 3) : ℝ) = 2 * (Nat.pell (m + 2) : ℝ) + (Nat.pell (m + 1) : ℝ) := by
      have := Nat.pell_add_two (m + 1)
      push_cast [this]
      ring
    rw [hp, ih.2, ih.1]
    have h_alpha : (1 + Real.sqrt 2) ^ (m + 2) =
        2 * (1 + Real.sqrt 2) ^ (m + 1) + (1 + Real.sqrt 2) ^ m := by
      rw [pow_succ, pow_succ]
      linear_combination ((1 + Real.sqrt 2) ^ m) * h2
    have h_beta : (1 - Real.sqrt 2) ^ (m + 2) =
        2 * (1 - Real.sqrt 2) ^ (m + 1) + (1 - Real.sqrt 2) ^ m := by
      rw [pow_succ, pow_succ]
      linear_combination ((1 - Real.sqrt 2) ^ m) * h2
    rw [h_alpha, h_beta]
    ring

/-- Exponential upper bound `(Nat.pell (n + 1) : ℝ) ≤ (1 + √2) ^ n` (Section 5 item 3). -/
theorem pell_succ_le_one_add_sqrt_two_pow (n : ℕ) :
    (Nat.pell (n + 1) : ℝ) ≤ (1 + Real.sqrt 2) ^ n := by
  suffices h :
      (Nat.pell (n + 1) : ℝ) ≤ (1 + Real.sqrt 2) ^ n ∧
      (Nat.pell (n + 2) : ℝ) ≤ (1 + Real.sqrt 2) ^ (n + 1) from h.1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  induction n with
  | zero =>
    simp only [zero_add, Nat.pell_one, Nat.cast_one, pow_zero, le_refl, Nat.pell_two,
      Nat.cast_ofNat, pow_one, true_and]
    linarith
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hp : (Nat.pell (m + 3) : ℝ) = 2 * (Nat.pell (m + 2) : ℝ) + (Nat.pell (m + 1) : ℝ) := by
      have := Nat.pell_add_two (m + 1)
      push_cast [this]
      ring
    have hpow : (1 + Real.sqrt 2) ^ (m + 2) =
        2 * (1 + Real.sqrt 2) ^ (m + 1) + (1 + Real.sqrt 2) ^ m := by
      rw [pow_succ, pow_succ]
      linear_combination ((1 + Real.sqrt 2) ^ m) * h2
    rw [hp, hpow]
    linarith [ih.1, ih.2]

/-- Addition formula `Nat.pell (m + n + 1) = Nat.pell (m + 1) * Nat.pell (n + 1) +
Nat.pell m * Nat.pell n`. -/
theorem pell_add_one (m n : ℕ) :
    Nat.pell (m + n + 1) = Nat.pell (m + 1) * Nat.pell (n + 1) + Nat.pell m * Nat.pell n := by
  suffices h :
      Nat.pell (m + n + 1) = Nat.pell (m + 1) * Nat.pell (n + 1) + Nat.pell m * Nat.pell n ∧
      Nat.pell (m + n + 2) = Nat.pell (m + 1) * Nat.pell (n + 2) + Nat.pell m * Nat.pell (n + 1)
      from h.1
  induction n with
  | zero =>
    constructor
    · simp [Nat.pell_zero, Nat.pell_one]
    · simp [Nat.pell_one, Nat.pell_add_two, mul_comm]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : Nat.pell (m + (n + 1) + 2) =
        2 * Nat.pell (m + n + 2) + Nat.pell (m + n + 1) := by
      rw [show m + (n + 1) + 2 = (m + n + 1) + 2 by omega, Nat.pell_add_two]
    have h2 : Nat.pell (n + 1 + 2) = 2 * Nat.pell (n + 2) + Nat.pell (n + 1) :=
      Nat.pell_add_two (n + 1)
    have h3 : Nat.pell (n + 2) = 2 * Nat.pell (n + 1) + Nat.pell n :=
      Nat.pell_add_two n
    rw [h1, ih.2, ih.1, h2, h3]
    ring

private lemma pell_201_202_203_bounds :
    Nat.pell 201 < 2 ^ 255 ∧ Nat.pell 202 < 2 ^ 256 ∧ 2 ^ 256 < Nat.pell 203 := by
  have h5 : Nat.pell 5 = 29 := by decide
  have h6 : Nat.pell 6 = 70 := by decide
  have h7 : Nat.pell 7 = 169 := by decide
  have h11 : Nat.pell 11 = 5741 := by
    rw [show (11 : ℕ) = 5 + 5 + 1 by rfl, pell_add_one, h5, h6]
  have h12 : Nat.pell 12 = 13860 := by
    rw [show (12 : ℕ) = 5 + 6 + 1 by rfl, pell_add_one, h5, h6, h7]
  have h13 : Nat.pell 13 = 33461 := by
    rw [show (13 : ℕ) = 11 + 2 by rfl, Nat.pell_add_two, h11, h12]
  have h24 : Nat.pell 24 = 543339720 := by
    rw [show (24 : ℕ) = 11 + 12 + 1 by rfl, pell_add_one, h11, h12, h13]
  have h25 : Nat.pell 25 = 1311738121 := by
    rw [show (25 : ℕ) = 12 + 12 + 1 by rfl, pell_add_one, h12, h13]
  have h26 : Nat.pell 26 = 3166815962 := by
    rw [show (26 : ℕ) = 24 + 2 by rfl, Nat.pell_add_two, h24, h25]
  have h49 : Nat.pell 49 = 2015874949414289041 := by
    rw [show (49 : ℕ) = 24 + 24 + 1 by rfl, pell_add_one, h24, h25]
  have h50 : Nat.pell 50 = 4866752642924153522 := by
    rw [show (50 : ℕ) = 24 + 25 + 1 by rfl, pell_add_one, h24, h25, h26]
  have h51 : Nat.pell 51 = 11749380235262596085 := by
    rw [show (51 : ℕ) = 49 + 2 by rfl, Nat.pell_add_two, h49, h50]
  have h100 : Nat.pell 100 = 66992092050551637663438906713182313772 := by
    rw [show (100 : ℕ) = 49 + 50 + 1 by rfl, pell_add_one, h49, h50, h51]
  have h101 : Nat.pell 101 = 161733217200188571081311986634082331709 := by
    rw [show (101 : ℕ) = 50 + 50 + 1 by rfl, pell_add_one, h50, h51]
  have h102 : Nat.pell 102 = 390458526450928779826062879981346977190 := by
    rw [show (102 : ℕ) = 100 + 2 by rfl, Nat.pell_add_two, h100, h101]
  have h201 : Nat.pell 201 =
      30645573943232956180057972969833245887630954508753693529117371074705767728665 := by
    rw [show (201 : ℕ) = 100 + 100 + 1 by rfl, pell_add_one, h100, h101]
  have h202 : Nat.pell 202 =
      73984960240460532841153932428405860215661360046152624221280755059383459714058 := by
    rw [show (202 : ℕ) = 100 + 101 + 1 by rfl, pell_add_one, h100, h101, h102]
  have h203 : Nat.pell 203 =
      178615494424154021862365837826644966318953674601058941971678881193472687156781 := by
    rw [show (203 : ℕ) = 201 + 2 by rfl, Nat.pell_add_two, h201, h202]
  refine ⟨?_, ?_, ?_⟩
  · rw [h201]; norm_num
  · rw [h202]; norm_num
  · rw [h203]; norm_num

/-- Sharp 256-bit prime Pell threshold (`p ≥ 2 ^ 255`): `Nat.pell (200 + 1) < 2 ^ 255`
(Section 5 item 3). -/
theorem pell_201_lt_two_pow_255 : Nat.pell (200 + 1) < 2 ^ 255 :=
  pell_201_202_203_bounds.1

/-- Sharp `2 ^ 256` Pell threshold: `Nat.pell (201 + 1) < 2 ^ 256` (Section 5 item 3). -/
theorem pell_202_lt_two_pow_256 : Nat.pell (201 + 1) < 2 ^ 256 :=
  pell_201_202_203_bounds.2.1

/-- Exact upper sharpness for Section 5 item 3 (`main.tex` line 255):
at word length `n = 202`, `Nat.pell (202 + 1) > 2 ^ 256`. -/
theorem two_pow_256_lt_pell_203 : 2 ^ 256 < Nat.pell (202 + 1) :=
  pell_201_202_203_bounds.2.2

/-- Section 5 item 4 (`main.tex` line 261): the 4-factor block `A(2) B(-2) B(-2) A(2)` evaluates
explicitly to `[[-7, -12], [-4, -7]]`. -/
theorem matABBA_eq :
    matParamA (2 : ℤ) * matParamB (-2 : ℤ) * matParamB (-2 : ℤ) * matParamA (2 : ℤ) =
      Matrix.of ![![-7, -12], ![-4, -7]] := by
  apply ext_fin2 <;> simp [mul_apply_fin2]

/-- Numerical bounds `1.93 < √(2 + √3) < 1.94` (Section 5 item 4, line 261). -/
theorem sqrt_two_add_sqrt_three_bounds :
    (1.93 : ℝ) < Real.sqrt (2 + Real.sqrt 3) ∧ Real.sqrt (2 + Real.sqrt 3) < (1.94 : ℝ) := by
  have h3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3_hi : Real.sqrt 3 < (1.733 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

private lemma neg_matrix_pow {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    (-M) ^ m = ((-1 : R) ^ m) • (M ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ (-1), pow_succ M, mul_neg, smul_mul_assoc, ← neg_smul, mul_neg_one]

private lemma neg_matABBA_pow_form (m : ℕ) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 - 3 * b ^ 2 = 1 ∧
      (Matrix.of ![![(7 : ℤ), 12], ![4, 7]]) ^ m = Matrix.of ![![a, 3 * b], ![b, a]] ∧
      (a : ℝ) + Real.sqrt 3 * (b : ℝ) = (Real.sqrt (2 + Real.sqrt 3)) ^ (4 * m) := by
  have hsqrt3_pos : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbase4 : (Real.sqrt (2 + Real.sqrt 3)) ^ 4 = 7 + 4 * Real.sqrt 3 := by
    have h2 : (Real.sqrt (2 + Real.sqrt 3)) ^ 2 = 2 + Real.sqrt 3 := Real.sq_sqrt (by linarith)
    calc
      (Real.sqrt (2 + Real.sqrt 3)) ^ 4 = ((Real.sqrt (2 + Real.sqrt 3)) ^ 2) ^ 2 := by ring
      _ = (2 + Real.sqrt 3) ^ 2 := by rw [h2]
      _ = 7 + 4 * Real.sqrt 3 := by linear_combination h3
  induction m with
  | zero =>
    refine ⟨1, 0, by decide, by decide, by decide, ?_, by simp⟩
    apply ext_fin2 <;> simp
  | succ m ih =>
    rcases ih with ⟨a, b, ha, hb, hpell, hmat, hval⟩
    refine ⟨7 * a + 12 * b, 4 * a + 7 * b, by omega, by omega, by linear_combination hpell, ?_, ?_⟩
    · rw [pow_succ, hmat]
      apply ext_fin2 <;> simp [mul_apply_fin2] <;> ring
    · have hpow : (Real.sqrt (2 + Real.sqrt 3)) ^ (4 * (m + 1)) =
          (Real.sqrt (2 + Real.sqrt 3)) ^ (4 * m) * (7 + 4 * Real.sqrt 3) := by
        rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add, hbase4]
      rw [hpow, ← hval]
      push_cast
      linear_combination -4 * (b : ℝ) * h3

/-- Section 5 item 4 (`main.tex` line 261): every entry of `(A(2) B(-2) B(-2) A(2))^m` has
absolute value bounded above by `(√(2 + √3))^(4 * m)`. -/
theorem matABBA_pow_entry_abs_le (m : ℕ) (i j : Fin 2) :
    (|((matParamA (2 : ℤ) * matParamB (-2 : ℤ) * matParamB (-2 : ℤ) * matParamA (2 : ℤ)) ^ m)
      i j| : ℝ) ≤ (Real.sqrt (2 + Real.sqrt 3)) ^ (4 * m) := by
  rw [matABBA_eq]
  have hneg : Matrix.of ![![(-7 : ℤ), -12], ![-4, -7]] =
      -Matrix.of ![![(7 : ℤ), 12], ![4, 7]] := by
    apply ext_fin2 <;> simp
  rw [hneg, neg_matrix_pow]
  rcases neg_matABBA_pow_form m with ⟨a, b, ha, hb, hpell, hmat, hval⟩
  rw [hmat]
  have habs_sign : ∀ x : ℤ, |(((-1 : ℤ) ^ m * x : ℤ) : ℝ)| = |(x : ℝ)| := by
    intro x
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsqrt3_nonneg : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_real : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_real : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsqrt3b_le_a : Real.sqrt 3 * (b : ℝ) ≤ (a : ℝ) := by
    have hpellR : (a : ℝ) ^ 2 - 3 * (b : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
    have hsq : (Real.sqrt 3 * (b : ℝ)) ^ 2 ≤ (a : ℝ) ^ 2 := by rw [mul_pow, h3_sq]; linarith
    nlinarith [mul_nonneg hsqrt3_nonneg hb_real]
  have h3_le_two_sqrt3 : (3 : ℝ) ≤ 2 * Real.sqrt 3 := by nlinarith
  have ha_le : (a : ℝ) ≤ (Real.sqrt (2 + Real.sqrt 3)) ^ (4 * m) := by
    rw [← hval]; nlinarith [mul_nonneg hsqrt3_nonneg hb_real]
  have h3b_le : (3 * (b : ℝ)) ≤ (Real.sqrt (2 + Real.sqrt 3)) ^ (4 * m) := by
    rw [← hval]; nlinarith
  have hb_le : (b : ℝ) ≤ (Real.sqrt (2 + Real.sqrt 3)) ^ (4 * m) := by linarith
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, smul_eq_mul]
  · change |(((-1 : ℤ) ^ m * a : ℤ) : ℝ)| ≤ _
    rw [habs_sign, abs_of_nonneg ha_real]; exact ha_le
  · change |(((-1 : ℤ) ^ m * (3 * b) : ℤ) : ℝ)| ≤ _
    rw [habs_sign]; push_cast; rw [abs_of_nonneg (by linarith)]; exact h3b_le
  · change |(((-1 : ℤ) ^ m * b : ℤ) : ℝ)| ≤ _
    rw [habs_sign, abs_of_nonneg hb_real]; exact hb_le
  · change |(((-1 : ℤ) ^ m * a : ℤ) : ℝ)| ≤ _
    rw [habs_sign, abs_of_nonneg ha_real]; exact ha_le

/-- Section 5 item 4 (`main.tex` line 261) finite-length comparison at `n = 4`:
the length-4 word `B(-2) B(-2) A(2) A(2)` (`[true, true, false, false]`) evaluates to
`![![1, 4], ![-4, -15]]`, whose entry magnitude `15` strictly exceeds both the maximal entry
magnitude `12` of `A(2) B(-2) B(-2) A(2)` (`[false, true, true, false]`) and
`(√(2 + √3))^4 = 7 + 4√3`. -/
theorem matBBAA_entry_abs_gt_matABBA :
    evalParamWord (2 : ℤ) (-2 : ℤ) [true, true, false, false] =
      Matrix.of ![![1, 4], ![-4, -15]] ∧
    |evalParamWord (2 : ℤ) (-2 : ℤ) [true, true, false, false] 1 1| = 15 ∧
    (∀ i j : Fin 2,
      |evalParamWord (2 : ℤ) (-2 : ℤ) [false, true, true, false] i j| ≤ 12) ∧
    (Real.sqrt (2 + Real.sqrt 3)) ^ 4 < 15 := by
  have hBBAA : evalParamWord (2 : ℤ) (-2 : ℤ) [true, true, false, false] =
      Matrix.of ![![1, 4], ![-4, -15]] := by
    apply ext_fin2 <;> simp [mul_apply_fin2]
  have hABBA : evalParamWord (2 : ℤ) (-2 : ℤ) [false, true, true, false] =
      Matrix.of ![![-7, -12], ![-4, -7]] := by
    apply ext_fin2 <;> simp [mul_apply_fin2]
  refine ⟨hBBAA, ?_, ?_, ?_⟩
  · rw [hBBAA]; decide
  · intro i j
    rw [hABBA]
    fin_cases i <;> fin_cases j <;> decide
  · have h3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : (Real.sqrt (2 + Real.sqrt 3)) ^ 2 = 2 + Real.sqrt 3 :=
      Real.sq_sqrt (by linarith [Real.sqrt_nonneg 3])
    have h4 : (Real.sqrt (2 + Real.sqrt 3)) ^ 4 = 7 + 4 * Real.sqrt 3 := by
      calc
        (Real.sqrt (2 + Real.sqrt 3)) ^ 4 = ((Real.sqrt (2 + Real.sqrt 3)) ^ 2) ^ 2 := by ring
        _ = (2 + Real.sqrt 3) ^ 2 := by rw [h2]
        _ = 7 + 4 * Real.sqrt 3 := by linear_combination h3_sq
    linarith

end GrowthConstantsAndPellClosedForm

/-! ### Comparison Inequalities Between Pell and Fibonacci Numbers & Collision Thresholds -/

section PellFibonacciComparisons

/-- Joint comparison `Nat.pell m ≤ Nat.fib (2 * m)` and `Nat.pell (m + 1) ≤ Nat.fib (2 * m + 1)`. -/
theorem pell_le_fib_two_mul_and_succ (m : ℕ) :
    Nat.pell m ≤ Nat.fib (2 * m) ∧ Nat.pell (m + 1) ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => simp [Nat.pell_zero, Nat.pell_one]
  | succ m ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hfib_even : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) :=
      Nat.fib_add_two
    have hfib_odd : Nat.fib (2 * (m + 1) + 1) =
        Nat.fib (2 * m + 1) + Nat.fib (2 * (m + 1)) :=
      Nat.fib_add_two
    have hpell : Nat.pell (m + 1 + 1) = 2 * Nat.pell (m + 1) + Nat.pell m := Nat.pell_add_two m
    omega

/-- For all `m : ℕ`, `Nat.pell m ≤ Nat.fib (2 * m)`. -/
theorem pell_le_fib_two_mul (m : ℕ) : Nat.pell m ≤ Nat.fib (2 * m) :=
  (pell_le_fib_two_mul_and_succ m).1

/-- For all `m : ℕ`, `Nat.pell (m + 1) ≤ Nat.fib (2 * m + 1)`. -/
theorem pell_succ_le_fib_two_mul_add_one (m : ℕ) : Nat.pell (m + 1) ≤ Nat.fib (2 * m + 1) :=
  (pell_le_fib_two_mul_and_succ m).2

private lemma cookie_bound_step_aux (m r : ℕ) :
    (6 * Nat.pell (m + 1) + Nat.pell m) * Nat.fib (r + 1) + Nat.pell (m + 1) * Nat.fib r ≤
      6 * Nat.fib (2 * m + r + 1) + Nat.fib (2 * m + r) := by
  suffices h :
      (6 * Nat.pell (m + 1) + Nat.pell m) * Nat.fib (r + 1) + Nat.pell (m + 1) * Nat.fib r ≤
        6 * Nat.fib (2 * m + r + 1) + Nat.fib (2 * m + r) ∧
      (6 * Nat.pell (m + 1) + Nat.pell m) * Nat.fib (r + 2) + Nat.pell (m + 1) * Nat.fib (r + 1) ≤
        6 * Nat.fib (2 * m + r + 2) + Nat.fib (2 * m + r + 1) from h.1
  induction r with
  | zero =>
    have h0 := pell_le_fib_two_mul m
    have h1 := pell_succ_le_fib_two_mul_add_one m
    have hfib2 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
    simp only [zero_add, add_zero, Nat.fib_zero, Nat.fib_one, Nat.fib_two, hfib2]
    omega
  | succ r ih =>
    refine ⟨ih.2, ?_⟩
    have hfr2 : Nat.fib (r + 1 + 1) = Nat.fib r + Nat.fib (r + 1) := Nat.fib_add_two
    have hfr3 : Nat.fib (r + 1 + 2) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
    have hfm2 : Nat.fib (2 * m + r + 2) = Nat.fib (2 * m + r) + Nat.fib (2 * m + r + 1) :=
      Nat.fib_add_two
    have hfm3 : Nat.fib (2 * m + r + 1 + 2) =
        Nat.fib (2 * m + r + 1) + Nat.fib (2 * m + r + 2) := Nat.fib_add_two
    have heq1 : 2 * m + (r + 1) + 1 = 2 * m + r + 2 := by omega
    have heq2 : 2 * m + (r + 1) + 2 = 2 * m + r + 1 + 2 := by omega
    rw [heq1, heq2, hfr3, hfm3, hfr2, hfm2]
    nlinarith [ih.1, ih.2]

/-- Step inequality comparing a cookie segment followed by a non-cookie `{A, B}` segment of length
`m ≥ 1` and another cookie segment of length `k` against a single combined cookie run of length
`m + k`. -/
theorem cookie_bound_step_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (6 * Nat.pell (m + 1) + Nat.pell m) * Nat.fib (2 * k + 1) +
        Nat.pell (m + 1) * Nat.fib (2 * k) ≤
      6 * Nat.fib (2 * (m + k) + 1) + Nat.fib (2 * (m + k)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := cookie_bound_step_aux (1 + m') (2 * k)
  have heq : 2 * (1 + m') + 2 * k = 2 * (1 + m' + k) := by ring
  simpa [heq] using h

private lemma two_mul_fib_add_three_add_fib_add_one_le (a : ℕ) :
    2 * Nat.fib (a + 3) + Nat.fib (a + 1) ≤ Nat.fib (a + 5) := by
  have h5 : Nat.fib (a + 5) = Nat.fib (a + 3) + Nat.fib (a + 4) := Nat.fib_add_two
  have h4 : Nat.fib (a + 4) = Nat.fib (a + 2) + Nat.fib (a + 3) := Nat.fib_add_two
  have h2 : Nat.fib (a + 2) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
  omega

private lemma pell_add_sixteen_le (m : ℕ) :
    Nat.pell (m + 16) ≤ 6 * Nat.fib (2 * (m + 12) + 1) + Nat.fib (2 * (m + 12)) := by
  suffices h :
      Nat.pell (m + 16) ≤ 6 * Nat.fib (2 * (m + 12) + 1) + Nat.fib (2 * (m + 12)) ∧
      Nat.pell (m + 17) ≤ 6 * Nat.fib (2 * (m + 13) + 1) + Nat.fib (2 * (m + 13)) from h.1
  induction m with
  | zero =>
    have h7 : Nat.pell 7 = 169 := by decide
    have h8 : Nat.pell 8 = 408 := by decide
    have h9 : Nat.pell 9 = 985 := by decide
    have hp16 : Nat.pell 16 = 470832 := by
      rw [show (16 : ℕ) = 7 + 8 + 1 by rfl, pell_add_one, h7, h8, h9]
    have hp17 : Nat.pell 17 = 1136689 := by
      rw [show (17 : ℕ) = 8 + 8 + 1 by rfl, pell_add_one, h8, h9]
    have hf24 : Nat.fib 24 = 46368 := by rfl
    have hf25 : Nat.fib 25 = 75025 := by rfl
    have hf26 : Nat.fib 26 = 121393 := by
      rw [show (26 : ℕ) = 24 + 2 by rfl, Nat.fib_add_two, hf24, hf25]
    have hf27 : Nat.fib 27 = 196418 := by
      rw [show (27 : ℕ) = 25 + 2 by rfl, Nat.fib_add_two, hf25, hf26]
    simp only [zero_add, hp16, hp17, hf24, hf25, hf26, hf27]
    omega
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hp : Nat.pell (m + 1 + 17) = 2 * Nat.pell (m + 17) + Nat.pell (m + 16) :=
      Nat.pell_add_two (m + 16)
    have hf1 := two_mul_fib_add_three_add_fib_add_one_le (2 * m + 24)
    have hf2 := two_mul_fib_add_three_add_fib_add_one_le (2 * m + 23)
    rw [show 2 * (m + 12) + 1 = 2 * m + 24 + 1 by omega,
      show 2 * (m + 12) = 2 * m + 23 + 1 by omega,
      show 2 * (m + 13) + 1 = 2 * m + 24 + 3 by omega,
      show 2 * (m + 13) = 2 * m + 23 + 3 by omega] at ih
    rw [show 2 * (m + 1 + 13) + 1 = 2 * m + 24 + 5 by omega,
      show 2 * (m + 1 + 13) = 2 * m + 23 + 5 by omega, hp]
    omega

/-- For all `n ≥ 15`, the maximum entry `Nat.pell (n + 1)` of a pure `{A, B}` word of length `n`
is strictly dominated by the maximum entry `6 * F_{2(n-3)+1} + F_{2(n-3)}` of the all-ones bit
string `1^n` of the same length `n`. -/
theorem pell_succ_le_cookieMax_of_ge_fifteen {n : ℕ} (hn : 15 ≤ n) :
    Nat.pell (n + 1) ≤ 6 * Nat.fib (2 * (n - 3) + 1) + Nat.fib (2 * (n - 3)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 15 + m - 3 = m + 12 by omega, show 15 + m + 1 = m + 16 by omega]
  exact pell_add_sixteen_le m

private lemma goldenRatio_pow_add_two (k : ℕ) :
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
  calc
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
    _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by ring

/-- For all `k : ℕ`, `(Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k`. -/
theorem fib_succ_le_goldenRatio_pow (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k := by
  suffices h :
      (Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k ∧
      (Nat.fib (k + 2) : ℝ) ≤ Real.goldenRatio ^ (k + 1) from h.1
  induction k with
  | zero =>
    simp only [zero_add, Nat.fib_one, Nat.cast_one, pow_zero, le_refl, Nat.fib_two, pow_one,
      true_and]
    exact Real.one_lt_goldenRatio.le
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hfib : (Nat.fib (k + 1 + 2) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    rw [hfib, goldenRatio_pow_add_two]
    linarith [ih.1, ih.2]

/-- Matching exponential lower bound `Real.goldenRatio ^ k / 2 ≤ (Nat.fib (k + 1) : ℝ)`. -/
theorem goldenRatio_pow_div_two_le_fib_succ (k : ℕ) :
    Real.goldenRatio ^ k / 2 ≤ (Nat.fib (k + 1) : ℝ) := by
  suffices h :
      Real.goldenRatio ^ k / 2 ≤ (Nat.fib (k + 1) : ℝ) ∧
      Real.goldenRatio ^ (k + 1) / 2 ≤ (Nat.fib (k + 2) : ℝ) from h.1
  induction k with
  | zero =>
    simp only [zero_add, pow_zero, Nat.fib_one, Nat.cast_one, pow_one, Nat.fib_two]
    exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hfib : (Nat.fib (k + 1 + 2) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    rw [hfib, goldenRatio_pow_add_two]
    linarith [ih.1, ih.2]

/-- Section 5 item 2 (`main.tex` line 245, corrected base): the maximal entry of the length-`n`
alternating word in `{A(1), B(1)}` satisfies `≤ Real.goldenRatio ^ n`. -/
theorem maxMatrixEntry_evalParamWord_one_altBitWord_le_goldenRatio_pow (n : ℕ) :
    (maxMatrixEntry (evalParamWord (1 : ℤ) (1 : ℤ) (altBitWord n)) : ℝ) ≤
      Real.goldenRatio ^ n := by
  have h := maxMatrixEntry_evalParamWord_altBitWord (k := 1) (by decide) n
  simp only [Nat.cast_one, genPell_one_eq_fib] at h
  rw [h]
  exact_mod_cast fib_succ_le_goldenRatio_pow n

/-- Exponential upper bound `(Nat.fib (2 * n + 1) : ℝ) ≤ cookieGrowthBase ^ n` where
`cookieGrowthBase = (3 + √5) / 2 ≈ 2.618`. -/
theorem fib_two_mul_add_one_le_cookieGrowthBase_pow (n : ℕ) :
    (Nat.fib (2 * n + 1) : ℝ) ≤ cookieGrowthBase ^ n := by
  rw [cookieGrowthBase_eq_goldenRatio_sq, ← pow_mul]
  exact fib_succ_le_goldenRatio_pow (2 * n)

/-- Matching exponential lower bound `cookieGrowthBase ^ n / 2 ≤ (Nat.fib (2 * n + 1) : ℝ)`. -/
theorem cookieGrowthBase_pow_div_two_le_fib (n : ℕ) :
    cookieGrowthBase ^ n / 2 ≤ (Nat.fib (2 * n + 1) : ℝ) := by
  rw [cookieGrowthBase_eq_goldenRatio_sq, ← pow_mul]
  exact goldenRatio_pow_div_two_le_fib_succ (2 * n)

private lemma fib_362_363_368_369_bounds :
    6 * Nat.fib 363 + Nat.fib 362 < 2 ^ 255 ∧
      Nat.fib 368 < 5 * 2 ^ 252 ∧
      Nat.fib (368 + 1) < 9 * 2 ^ 252 ∧
      Nat.fib (2 * 184 + 1) < 2 ^ 256 := by
  have h22 : Nat.fib 22 = 17711 := by rfl
  have h23 : Nat.fib 23 = 28657 := by rfl
  have h24 : Nat.fib 24 = 46368 := by rfl
  have h45 : Nat.fib 45 = 1134903170 := by
    rw [show (45 : ℕ) = 22 + 22 + 1 by rfl, Nat.fib_add, h22, h23]
  have h46 : Nat.fib 46 = 1836311903 := by
    rw [show (46 : ℕ) = 22 + 23 + 1 by rfl, Nat.fib_add, h22, h23, h24]
  have h47 : Nat.fib 47 = 2971215073 := by
    rw [show (47 : ℕ) = 23 + 23 + 1 by rfl, Nat.fib_add, h23, h24]
  have h91 : Nat.fib 91 = 4660046610375530309 := by
    rw [show (91 : ℕ) = 45 + 45 + 1 by rfl, Nat.fib_add, h45, h46]
  have h92 : Nat.fib 92 = 7540113804746346429 := by
    rw [show (92 : ℕ) = 45 + 46 + 1 by rfl, Nat.fib_add, h45, h46, h47]
  have h93 : Nat.fib 93 = 12200160415121876738 := by
    rw [show (93 : ℕ) = 46 + 46 + 1 by rfl, Nat.fib_add, h46, h47]
  have h183 : Nat.fib 183 = 78569350599398894027251472817058687522 := by
    rw [show (183 : ℕ) = 91 + 91 + 1 by rfl, Nat.fib_add, h91, h92]
  have h184 : Nat.fib 184 = 127127879743834334146972278486287885163 := by
    rw [show (184 : ℕ) = 91 + 92 + 1 by rfl, Nat.fib_add, h91, h92, h93]
  have h185 : Nat.fib 185 = 205697230343233228174223751303346572685 := by
    rw [show (185 : ℕ) = 92 + 92 + 1 by rfl, Nat.fib_add, h92, h93]
  have h182 : Nat.fib 182 = 48558529144435440119720805669229197641 := by
    have h : Nat.fib 184 = Nat.fib 182 + Nat.fib 183 := Nat.fib_add_two
    omega
  have h181 : Nat.fib 181 = 30010821454963453907530667147829489881 := by
    have h : Nat.fib 183 = Nat.fib 181 + Nat.fib 182 := Nat.fib_add_two
    omega
  have h180 : Nat.fib 180 = 18547707689471986212190138521399707760 := by
    have h : Nat.fib 182 = Nat.fib 180 + Nat.fib 181 := Nat.fib_add_two
    omega
  have h362_363 : 6 * Nat.fib 363 + Nat.fib 362 < 2 ^ 255 := by
    rw [show (363 : ℕ) = 181 + 181 + 1 by rfl, show (362 : ℕ) = 180 + 181 + 1 by rfl,
      Nat.fib_add, Nat.fib_add, h180, h181, h182]
    norm_num
  have h368' : Nat.fib 368 < 5 * 2 ^ 252 := by
    rw [show (368 : ℕ) = 183 + 184 + 1 by rfl, Nat.fib_add, h183, h184, h185]
    norm_num
  have h369' : Nat.fib (368 + 1) < 9 * 2 ^ 252 := by
    rw [show (368 + 1 : ℕ) = 184 + 184 + 1 by rfl, Nat.fib_add, h184, h185]
    norm_num
  have h369'' : Nat.fib (2 * 184 + 1) < 2 ^ 256 := by
    rw [show 2 * 184 + 1 = 184 + 184 + 1 by rfl, Nat.fib_add, h184, h185]
    norm_num
  exact ⟨h362_363, h368', h369', h369''⟩

/-- Sharp 256-bit prime cookie-hash threshold (Section 5.1 lines 298–299 and Section 9
lines 505–506): for EVERY 256-bit prime `p ≥ 2 ^ 255`, the maximal entry of `H(1^184)` satisfies
`6 * Nat.fib (2 * (184 - 3) + 1) + Nat.fib (2 * (184 - 3)) < 2 ^ 255`. -/
theorem cookieMax_184_lt_two_pow_255 :
    6 * Nat.fib (2 * (184 - 3) + 1) + Nat.fib (2 * (184 - 3)) < 2 ^ 255 := by
  simpa only [show 2 * (184 - 3) + 1 = 363 by rfl, show 2 * (184 - 3) = 362 by rfl] using
    fib_362_363_368_369_bounds.1

/-- Concrete `2 ^ 256` Fibonacci threshold bound (Section 5.1 lines 298–299 and Section 9
lines 505–506): `Nat.fib (2 * 184 + 1) < 2 ^ 256`. -/
theorem fib_two_mul_184_add_one_lt : Nat.fib (2 * 184 + 1) < 2 ^ 256 :=
  fib_362_363_368_369_bounds.2.2.2

private lemma five_sq_add_nine_sq_mul (B : ℕ) :
    (5 * B) * (5 * B) + (9 * B) * (9 * B) = 106 * (B * B) := by ring

/-- Sharp 512-bit prime Fibonacci threshold bound (Section 9 line 506): for EVERY 512-bit prime
`p ≥ 2 ^ 511`, `Nat.fib (2 * 368 + 1) < 2 ^ 511`. -/
theorem fib_two_mul_368_add_one_lt_two_pow_511 : Nat.fib (2 * 368 + 1) < 2 ^ 511 := by
  have h_eq : Nat.fib (2 * 368 + 1) = Nat.fib (368 + 368 + 1) :=
    congrArg Nat.fib rfl
  rw [h_eq, Nat.fib_add 368 368]
  have h1 : Nat.fib 368 < 5 * 2 ^ 252 := fib_362_363_368_369_bounds.2.1
  have h2 : Nat.fib (368 + 1) < 9 * 2 ^ 252 := fib_362_363_368_369_bounds.2.2.1
  have hsq1 : Nat.fib 368 * Nat.fib 368 < (5 * 2 ^ 252) * (5 * 2 ^ 252) :=
    Nat.mul_lt_mul_of_lt_of_le h1 (le_of_lt h1) (Nat.zero_lt_of_lt h1)
  have hsq2 : Nat.fib (368 + 1) * Nat.fib (368 + 1) < (9 * 2 ^ 252) * (9 * 2 ^ 252) :=
    Nat.mul_lt_mul_of_lt_of_le h2 (le_of_lt h2) (Nat.zero_lt_of_lt h2)
  have h106 : (5 * 2 ^ 252) * (5 * 2 ^ 252) + (9 * 2 ^ 252) * (9 * 2 ^ 252) ≤ 2 ^ 511 := by
    calc
      (5 * 2 ^ 252) * (5 * 2 ^ 252) + (9 * 2 ^ 252) * (9 * 2 ^ 252)
        = 106 * (2 ^ 252 * 2 ^ 252) := five_sq_add_nine_sq_mul (2 ^ 252)
      _ ≤ 2 ^ 7 * (2 ^ 252 * 2 ^ 252) := Nat.mul_le_mul_right _ (by decide : 106 ≤ 2 ^ 7)
      _ = 2 ^ (7 + 252 + 252) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ 511 := congrArg (2 ^ ·) rfl
  exact (Nat.add_lt_add hsq1 hsq2).trans_le h106

/-- Concrete `2 ^ 512` Fibonacci threshold bound (Section 9 line 506):
`Nat.fib (2 * 368 + 1) < 2 ^ 512`. -/
theorem fib_two_mul_368_add_one_lt : Nat.fib (2 * 368 + 1) < 2 ^ 512 := by
  have hlt : ∀ {m n : ℕ}, m < n → (2 : ℕ) ^ m < 2 ^ n := fun h ↦
    Nat.pow_lt_pow_right (by omega) h
  exact fib_two_mul_368_add_one_lt_two_pow_511.trans (hlt (by omega))

end PellFibonacciComparisons

/-! ### Euclidean `L¹`-Norm Preimage Reduction for `{A(2), B(2)}` -/

section L1NormPreimageReduction

/-- The `L¹`-norm (sum of absolute values of the entries) of a `2 × 2` integer matrix. -/
def matrixL1Norm (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|

/-- Explicit definition of `matrixL1Norm`. -/
theorem matrixL1Norm_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    matrixL1Norm M = |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by rfl

/-- Both column sums of `evalParamWord 2 2 w` are at least `1`. -/
theorem evalParamWord_two_col_sum_pos (w : List Bool) :
    1 ≤ evalParamWord (2 : ℤ) (2 : ℤ) w 0 0 + evalParamWord (2 : ℤ) (2 : ℤ) w 1 0 ∧
      1 ≤ evalParamWord (2 : ℤ) (2 : ℤ) w 0 1 + evalParamWord (2 : ℤ) (2 : ℤ) w 1 1 := by
  have h2 : (0 : ℤ) ≤ 2 := by decide
  induction w with
  | nil => simp [evalParamWord_nil]
  | cons b w ih =>
    rcases ih with ⟨hc0, hc1⟩
    have h00 := evalParamWord_entry_nonneg h2 h2 w 0 0
    have h01 := evalParamWord_entry_nonneg h2 h2 w 0 1
    have h10 := evalParamWord_entry_nonneg h2 h2 w 1 0
    have h11 := evalParamWord_entry_nonneg h2 h2 w 1 1
    cases b <;> simp [mul_apply_fin2] <;> omega

/-- If `W = evalParamWord 2 2 (w ++ [false])` ends with `A(2)`, then multiplying on the right by
`A(2)⁻¹ = A(-2)` strictly decreases `matrixL1Norm`, whereas multiplying on the right by
`B(2)⁻¹ = B(-2)` strictly increases `matrixL1Norm`. -/
theorem matrixL1Norm_mul_inv_of_append_false (w : List Bool) :
    let W := evalParamWord (2 : ℤ) (2 : ℤ) (w ++ [false])
    matrixL1Norm (W * matParamA (-2 : ℤ)) < matrixL1Norm W ∧
      matrixL1Norm W < matrixL1Norm (W * matParamB (-2 : ℤ)) := by
  intro W
  let M := evalParamWord (2 : ℤ) (2 : ℤ) w
  have h2 : (0 : ℤ) ≤ 2 := by decide
  have hW : W = M * matParamA (2 : ℤ) := by simp [W, M, evalParamWord_append]
  have hWA : W * matParamA (-2 : ℤ) = M := by
    rw [hW, Matrix.mul_assoc, matParamA_mul_neg_self, Matrix.mul_one]
  have h00 : 0 ≤ M 0 0 := evalParamWord_entry_nonneg h2 h2 w 0 0
  have h01 : 0 ≤ M 0 1 := evalParamWord_entry_nonneg h2 h2 w 0 1
  have h10 : 0 ≤ M 1 0 := evalParamWord_entry_nonneg h2 h2 w 1 0
  have h11 : 0 ≤ M 1 1 := evalParamWord_entry_nonneg h2 h2 w 1 1
  have hcol : 1 ≤ M 0 0 + M 1 0 ∧ 1 ≤ M 0 1 + M 1 1 := evalParamWord_two_col_sum_pos w
  rw [hWA, hW]
  simp only [matrixL1Norm, mul_apply_fin2, matParamA_zero_zero, mul_one,
    matParamA_one_zero, mul_zero, add_zero, zero_add, matParamA_zero_one,
    matParamA_one_one, matParamB_zero_zero, matParamB_one_zero, matParamB_zero_one,
    matParamB_one_one]
  rw [abs_of_nonneg h00, abs_of_nonneg h01, abs_of_nonneg h10, abs_of_nonneg h11,
    abs_of_nonneg (by omega : 0 ≤ M 0 0 * 2 + M 0 1),
    abs_of_nonneg (by omega : 0 ≤ M 1 0 * 2 + M 1 1),
    abs_of_nonpos (by omega : M 0 0 + (M 0 0 * 2 + M 0 1) * (-2) ≤ 0),
    abs_of_nonpos (by omega : M 1 0 + (M 1 0 * 2 + M 1 1) * (-2) ≤ 0)]
  omega

/-- If `W = evalParamWord 2 2 (w ++ [true])` ends with `B(2)`, then multiplying on the right by
`B(2)⁻¹ = B(-2)` strictly decreases `matrixL1Norm`, whereas multiplying on the right by
`A(2)⁻¹ = A(-2)` strictly increases `matrixL1Norm`. -/
theorem matrixL1Norm_mul_inv_of_append_true (w : List Bool) :
    let W := evalParamWord (2 : ℤ) (2 : ℤ) (w ++ [true])
    matrixL1Norm (W * matParamB (-2 : ℤ)) < matrixL1Norm W ∧
      matrixL1Norm W < matrixL1Norm (W * matParamA (-2 : ℤ)) := by
  intro W
  let M := evalParamWord (2 : ℤ) (2 : ℤ) w
  have h2 : (0 : ℤ) ≤ 2 := by decide
  have hW : W = M * matParamB (2 : ℤ) := by simp [W, M, evalParamWord_append]
  have hWB : W * matParamB (-2 : ℤ) = M := by
    rw [hW, Matrix.mul_assoc, matParamB_mul_neg_self, Matrix.mul_one]
  have h00 : 0 ≤ M 0 0 := evalParamWord_entry_nonneg h2 h2 w 0 0
  have h01 : 0 ≤ M 0 1 := evalParamWord_entry_nonneg h2 h2 w 0 1
  have h10 : 0 ≤ M 1 0 := evalParamWord_entry_nonneg h2 h2 w 1 0
  have h11 : 0 ≤ M 1 1 := evalParamWord_entry_nonneg h2 h2 w 1 1
  have hcol : 1 ≤ M 0 0 + M 1 0 ∧ 1 ≤ M 0 1 + M 1 1 := evalParamWord_two_col_sum_pos w
  rw [hWB, hW]
  simp only [matrixL1Norm, mul_apply_fin2, matParamB_zero_zero, mul_one,
    matParamB_one_zero, matParamB_zero_one, mul_zero, add_zero, zero_add,
    matParamB_one_one, matParamA_zero_zero, matParamA_one_zero, matParamA_zero_one,
    matParamA_one_one]
  rw [abs_of_nonneg h00, abs_of_nonneg h01, abs_of_nonneg h10, abs_of_nonneg h11,
    abs_of_nonneg (by omega : 0 ≤ M 0 0 + M 0 1 * 2),
    abs_of_nonneg (by omega : 0 ≤ M 1 0 + M 1 1 * 2),
    abs_of_nonpos (by omega : (M 0 0 + M 0 1 * 2) * (-2) + M 0 1 ≤ 0),
    abs_of_nonpos (by omega : (M 1 0 + M 1 1 * 2) * (-2) + M 1 1 ≤ 0)]
  omega

/-- Section 6 (`\label{security}`, lines 308–309): for any non-empty word `w` in `{A(2), B(2)}`,
with `W = evalParamWord 2 2 w`, **exactly one** of `W * A(2)⁻¹` and `W * B(2)⁻¹` has strictly
smaller `L¹`-norm than `W`. -/
theorem matrixL1Norm_mul_inv_lt_xor_of_ne_nil {w : List Bool} (hw : w ≠ []) :
    let W := evalParamWord (2 : ℤ) (2 : ℤ) w
    Xor (matrixL1Norm (W * matParamA (-2 : ℤ)) < matrixL1Norm W)
      (matrixL1Norm (W * matParamB (-2 : ℤ)) < matrixL1Norm W) := by
  rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hw) with ⟨b, w', hrev⟩
  have hw_eq : w = w'.reverse ++ [b] := by
    have := congrArg List.reverse hrev
    simpa using this
  subst hw_eq
  intro W
  cases b
  · have h := matrixL1Norm_mul_inv_of_append_false w'.reverse
    exact Or.inl ⟨h.1, not_lt_of_gt h.2⟩
  · have h := matrixL1Norm_mul_inv_of_append_true w'.reverse
    exact Or.inr ⟨h.1, not_lt_of_gt h.2⟩

end L1NormPreimageReduction

end Papers.arxiv_2402_04943

end
