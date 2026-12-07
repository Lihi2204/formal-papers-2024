module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, "Remark on Pascal's
   Triangle", arXiv:2405.13060 (v2), https://arxiv.org/abs/2405.13060. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pascal's Triangle and Factorial Coordinates

This module formalizes the first section of Chaim Goodman-Strauss, *Remark on Pascal's
Triangle* (`arXiv:2405.13060v2`, `remarkonpascalstriangle.tex`, lines 43–123), defining the
rational factorial entry `n! / (i! * j!)` at coordinates `(n, i, j)` with `n = i + j`, proving
Pascal's recurrence (Theorem 1), and deducing by induction that every entry is an integer equal to
the binomial coefficient `Nat.choose n i` (Theorem 2).

## Main declarations

* `Papers.«arxiv-2405.13060».factorialEntry`: the rational factorial ratio `n! / (i! * j!)`.
* `Papers.«arxiv-2405.13060».factorialEntry_add_of_pos`: Theorem 1, Pascal's recurrence for
  `factorialEntry` on interior coordinates `0 < i` and `0 < j` with `n = i + j`.
* `Papers.«arxiv-2405.13060».choose_eq_choose_add_of_pos`: Theorem 1 in terms of `Nat.choose`.
* `Papers.«arxiv-2405.13060».factorial_mul_factorial_dvd_of_add`: divisibility `(i! * j!) ∣ n!`
  for `n = i + j`, proved inductively via Theorem 1.
* `Papers.«arxiv-2405.13060».factorialEntry_eq_choose`: Theorem 2, showing `factorialEntry n i j`
  equals the integer `Nat.choose n i` for all `n = i + j`.

## Source correspondence

* `remarkonpascalstriangle.tex:46`: definition of the entry `n! / (i! * j!)`.
* `remarkonpascalstriangle.tex:102-106`: Theorem 1 (Pascal's addition rule).
* `remarkonpascalstriangle.tex:108`: concrete example
  `8! / (5! * 3!) = 7! / (5! * 2!) + 7! / (4! * 3!)`.
* `remarkonpascalstriangle.tex:117-122`: Theorem 2 (integrality of `n! / (i! * j!)`).
-/

public section

namespace Papers.arxiv_2405_13060

/-- The rational factorial ratio `n! / (i! * j!)` assigned to coordinates `(n, i, j)` in Pascal's
triangle (`remarkonpascalstriangle.tex:46`). -/
@[expose] def factorialEntry (n i j : ℕ) : ℚ :=
  (n.factorial : ℚ) / ((i.factorial : ℚ) * (j.factorial : ℚ))

theorem factorialEntry_def (n i j : ℕ) :
    factorialEntry n i j = (n.factorial : ℚ) / ((i.factorial : ℚ) * (j.factorial : ℚ)) :=
  rfl

@[simp]
theorem factorialEntry_zero_left (n : ℕ) : factorialEntry n 0 n = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [factorialEntry_def, hn]

@[simp]
theorem factorialEntry_zero_right (n : ℕ) : factorialEntry n n 0 = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [factorialEntry_def, hn]

/-- **Theorem 1** (`remarkonpascalstriangle.tex:102-106`, factorial form): for interior coordinates
`n, i, j ∈ ℕ` with `n = i + j`, `0 < i`, and `0 < j`,
`n! / (i! * j!) = (n - 1)! / (i! * (j - 1)!) + (n - 1)! / ((i - 1)! * j!)`. -/
theorem factorialEntry_add_of_pos {n i j : ℕ} (hn : n = i + j) (hi : 0 < i) (hj : 0 < j) :
    factorialEntry n i j =
      factorialEntry (n - 1) i (j - 1) + factorialEntry (n - 1) (i - 1) j := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  subst hn
  have hsub : i'.succ + j'.succ - 1 = i' + j' + 1 := by omega
  have hfac_n : (i'.succ + j'.succ).factorial =
      (i' + j' + 2) * (i' + j' + 1).factorial := by
    have hsucc : i'.succ + j'.succ = (i' + j' + 1) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
  have hfac_i : i'.succ.factorial = (i' + 1) * i'.factorial := Nat.factorial_succ i'
  have hfac_j : j'.succ.factorial = (j' + 1) * j'.factorial := Nat.factorial_succ j'
  simp only [factorialEntry_def, hsub, Nat.succ_sub_one]
  have hi_ne : (i'.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i')
  have hj_ne : (j'.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j')
  have hi1_ne : ((i' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hj1_ne : ((j' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hfac_n, hfac_i, hfac_j]
  push_cast
  field_simp [hi_ne, hj_ne, hi1_ne, hj1_ne]
  ring

/-- **Theorem 1** (`remarkonpascalstriangle.tex:102-103`, `Nat.choose` form): for `n, i, j ∈ ℕ`
with `n = i + j`, `0 < i`, and `0 < j`, `Nat.choose n i = Nat.choose (n - 1) i +
Nat.choose (n - 1) (i - 1)`. -/
theorem choose_eq_choose_add_of_pos {n i j : ℕ} (hn : n = i + j) (hi : 0 < i) (hj : 0 < j) :
    Nat.choose n i = Nat.choose (n - 1) i + Nat.choose (n - 1) (i - 1) := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  subst hn
  have hsub : i'.succ + j'.succ - 1 = i' + j' + 1 := by omega
  have hsum : i'.succ + j'.succ = (i' + j' + 1) + 1 := by omega
  rw [hsub, hsum, Nat.choose_succ_succ, add_comm]
  rfl

/-- Concrete verification of Theorem 1 on the paper's example (`remarkonpascalstriangle.tex:108`):
`8! / (5! * 3!) = 7! / (5! * 2!) + 7! / (4! * 3!)`. -/
theorem factorialEntry_example_eight_five_three :
    factorialEntry 8 5 3 = factorialEntry 7 5 2 + factorialEntry 7 4 3 :=
  factorialEntry_add_of_pos (by decide) (by decide) (by decide)

/-- Boundary counterexample illustrating why Theorem 1 (`remarkonpascalstriangle.tex:102-106`)
requires `0 < i` and `0 < j` (in addition to `n = i + j > 1`): at `(n, i, j) = (2, 0, 2)`,
`i - 1 = 0` in `ℕ`, and neither the factorial identity nor the `Nat.choose` recurrence holds
without the out-of-bounds zero convention. -/
theorem factorialEntry_boundary_counterexample :
    factorialEntry 2 0 2 ≠ factorialEntry 1 0 1 + factorialEntry 1 0 2 ∧
      Nat.choose 2 0 ≠ Nat.choose 1 0 + Nat.choose 1 (0 - 1) := by
  simp only [factorialEntry_def]
  norm_num

/-- Inductive divisibility step for Theorem 2 (`remarkonpascalstriangle.tex:117-122`): for all
`n, i, j ∈ ℕ` with `n = i + j`, the product `i! * j!` divides `n!`, with quotient `Nat.choose n i`.
The proof follows the paper's induction on `n` using Pascal's recurrence (Theorem 1). -/
theorem factorial_eq_choose_mul_factorial {n i j : ℕ} (hn : n = i + j) :
    n.factorial = Nat.choose n i * (i.factorial * j.factorial) := by
  induction n generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp
  | succ n ih =>
    rcases eq_or_ne i 0 with rfl | hi
    · have hj : j = n + 1 := by omega
      subst hj
      simp
    · rcases eq_or_ne j 0 with rfl | hj
      · have hi' : i = n + 1 := by omega
        subst hi'
        simp
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hsum : n = (i' + 1) + j' := by omega
        have hsum' : n = i' + (j' + 1) := by omega
        have ih1 := ih hsum
        have ih2 := ih hsum'
        rw [Nat.choose_succ_succ, add_mul, add_comm (Nat.choose n i' * _)]
        have h1 : Nat.choose n (i' + 1) * (i'.succ.factorial * j'.succ.factorial) =
            n.factorial * (j' + 1) := by
          calc
            Nat.choose n (i' + 1) * (i'.succ.factorial * j'.succ.factorial) =
                Nat.choose n (i' + 1) * ((i' + 1).factorial * j'.factorial) * (j' + 1) := by
              rw [Nat.factorial_succ j']
              ring
            _ = n.factorial * (j' + 1) := by rw [← ih1]
        have h2 : Nat.choose n i' * (i'.succ.factorial * j'.succ.factorial) =
            n.factorial * (i' + 1) := by
          calc
            Nat.choose n i' * (i'.succ.factorial * j'.succ.factorial) =
                Nat.choose n i' * (i'.factorial * (j' + 1).factorial) * (i' + 1) := by
              rw [Nat.factorial_succ i']
              ring
            _ = n.factorial * (i' + 1) := by rw [← ih2]
        rw [h1, h2, ← mul_add, Nat.factorial_succ n]
        have hnij : n + 1 = (j' + 1) + (i' + 1) := by omega
        rw [hnij, mul_comm]

/-- For all `n, i, j ∈ ℕ` with `n = i + j`, `i! * j!` divides `n!`. -/
theorem factorial_mul_factorial_dvd_of_add {n i j : ℕ} (hn : n = i + j) :
    i.factorial * j.factorial ∣ n.factorial :=
  ⟨Nat.choose n i, by rw [mul_comm, ← factorial_eq_choose_mul_factorial hn]⟩

/-- **Theorem 2** (`remarkonpascalstriangle.tex:117`): for all `n, i, j ∈ ℕ` with `n = i + j`,
the factorial ratio `n! / (i! * j!)` equals the natural number `Nat.choose n i`, hence is an
integer. -/
theorem factorialEntry_eq_choose {n i j : ℕ} (hn : n = i + j) :
    factorialEntry n i j = (Nat.choose n i : ℚ) := by
  rw [factorialEntry_def, factorial_eq_choose_mul_factorial hn]
  push_cast
  have hne : (i.factorial : ℚ) * (j.factorial : ℚ) ≠ 0 := by
    have hi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    exact mul_ne_zero hi hj
  field_simp [hne]

/-- Integer existence form of **Theorem 2** (`remarkonpascalstriangle.tex:117`): for all
`n, i, j ∈ ℕ` with `n = i + j`, there exists `m : ℤ` such that `n! / (i! * j!) = m`. -/
theorem exists_int_eq_factorialEntry {n i j : ℕ} (hn : n = i + j) :
    ∃ m : ℤ, factorialEntry n i j = (m : ℚ) :=
  ⟨(Nat.choose n i : ℤ), by simpa using factorialEntry_eq_choose hn⟩

end Papers.arxiv_2405_13060
