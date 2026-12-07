module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. S. Chung, H. Hassanabadi, L. M. Nieto,
   S. Zarrinkamar, "Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum
   Optics and Quantum Communications Applications", arXiv:2407.12157 (v3),
   https://arxiv.org/abs/2407.12157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import Mathlib.Algebra.Ring.Int.Parity

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Parity-Deformed Numbers `[n]_ν`

Properties and algebraic identities for the $\nu$-deformed (Wigner–Dunkl) numbers
$[n]_\nu = n + \nu(1 - (-1)^n)$, reusing `Polynomial.dunklGamma` on $\mathbb{N}$ and extending
to $\mathbb{Z}$ via `dunklNumZ`.

## Main declarations

* `Papers.«arxiv-2407.12157».dunklNumZ`: $\mathbb{Z}$-indexed $\nu$-deformed number
  $[n]_\nu = n + \nu (1 - (-1)^n)$ over any commutative ring.
* `Papers.«arxiv-2407.12157».dunklGamma_eq_pow`: parity formula
  $[n]_\nu = n + \nu(1 - (-1)^n)$ matching `Polynomial.dunklGamma`, with small-index
  evaluations `dunklGamma_one`, `dunklGamma_two`, `dunklGamma_three`, `dunklGamma_four`.
* `Papers.«arxiv-2407.12157».dunklGamma_add_two`,
  `Papers.«arxiv-2407.12157».dunklNumZ_add_two_mul_add_one`,
  `Papers.«arxiv-2407.12157».dunklNumZ_add_two_mul`: additive shift identities.
* `Papers.«arxiv-2407.12157».dunklGamma_comm_diff`,
  `Papers.«arxiv-2407.12157».dunklNumZ_comm_diff`, and the four-case parity split
  `dunklNumZ_comm_diff_even_even`, `dunklNumZ_comm_diff_even_odd`,
  `dunklNumZ_comm_diff_odd_even`, `dunklNumZ_comm_diff_odd_odd`.

## Source correspondence

`main.tex` (`arXiv:2407.12157v3`), Section 2 (eqs. (5)–(10),
`deformednumbers` and `15`).
-/

public section

namespace Papers.arxiv_2407_12157

open Polynomial

section NatDeformedNumbers

variable {R : Type*} [CommRing R]

/-- Formula `[n]_ν = n + ν * (1 - (-1)^n)` matching `Polynomial.dunklGamma ν n` over any
commutative ring `R`. -/
theorem dunklGamma_eq_pow (ν : R) (n : ℕ) :
    dunklGamma ν n = (n : R) + ν * (1 - (-1 : R) ^ n) := by
  rw [dunklGamma_def]
  rcases Nat.even_or_odd n with hn | hn
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), hn.neg_one_pow]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)), hn.neg_one_pow]
    ring

/-- Explicit value `[1]_ν = 1 + 2ν`. -/
theorem dunklGamma_one (ν : R) : dunklGamma ν 1 = 1 + 2 * ν := by
  simpa using dunklGamma_two_mul_add_one ν 0

/-- Explicit value `[2]_ν = 2`. -/
theorem dunklGamma_two (ν : R) : dunklGamma ν 2 = 2 := by
  simpa using dunklGamma_two_mul ν 1

/-- Explicit value `[3]_ν = 3 + 2ν`. -/
theorem dunklGamma_three (ν : R) : dunklGamma ν 3 = 3 + 2 * ν := by
  have h := dunklGamma_two_mul_add_one ν 1
  norm_num at h
  exact h

/-- Explicit value `[4]_ν = 4`. -/
theorem dunklGamma_four (ν : R) : dunklGamma ν 4 = 4 := by
  have h := dunklGamma_two_mul ν 2
  norm_num at h
  exact h

/-- Step-2 difference identity `[n + 2]_ν - [n]_ν = 2` on `ℕ`. -/
theorem dunklGamma_add_two_sub (ν : R) (n : ℕ) :
    dunklGamma ν (n + 2) - dunklGamma ν n = 2 := by
  rw [dunklGamma_eq_pow, dunklGamma_eq_pow, pow_add]
  norm_num

/-- Step-`2k` difference identity `[n + 2 * k]_ν - [n]_ν = 2 * k` on `ℕ`. -/
theorem dunklGamma_add_two_mul_sub (ν : R) (n k : ℕ) :
    dunklGamma ν (n + 2 * k) - dunklGamma ν n = 2 * (k : R) := by
  rw [dunklGamma_eq_pow, dunklGamma_eq_pow, pow_add, pow_mul]
  norm_num

/-- Odd-shift sum identity `[n]_ν + [n + 2 * k + 1]_ν = 2 * n + 2 * k + 1 + 2 * ν` on `ℕ`. -/
theorem dunklGamma_add_odd_shift (ν : R) (n k : ℕ) :
    dunklGamma ν n + dunklGamma ν (n + 2 * k + 1) =
      2 * (n : R) + 2 * (k : R) + 1 + 2 * ν := by
  rw [dunklGamma_eq_pow, dunklGamma_eq_pow, add_assoc n (2 * k) 1, pow_add, pow_add, pow_mul]
  norm_num
  ring

/-- Cross-commutator identity on `ℕ`:
`[m]_ν * [n + 1]_ν - [n]_ν * [m + 1]_ν = m - n - ν(2n + 1)(-1)^m + ν(2m + 1)(-1)^n -
2ν^2((-1)^m - (-1)^n)`. -/
theorem dunklGamma_comm_diff (ν : R) (m n : ℕ) :
    dunklGamma ν m * dunklGamma ν (n + 1) - dunklGamma ν n * dunklGamma ν (m + 1) =
      (m : R) - n - ν * (2 * n + 1) * (-1 : R) ^ m + ν * (2 * m + 1) * (-1 : R) ^ n -
        2 * ν ^ 2 * ((-1 : R) ^ m - (-1 : R) ^ n) := by
  simp only [dunklGamma_eq_pow, pow_succ]
  push_cast
  ring

end NatDeformedNumbers

section IntDeformedNumbers

variable {R : Type*} [CommRing R]

/-- Integer-indexed `ν`-deformed number `[n]_ν = n + ν * (1 - (-1)^n)` for `n : ℤ`. -/
def dunklNumZ (ν : R) (n : ℤ) : R :=
  if Even n then (n : R) else (n : R) + 2 * ν

/-- Definitional unfolding of `dunklNumZ`. -/
theorem dunklNumZ_def (ν : R) (n : ℤ) :
    dunklNumZ ν n = if Even n then (n : R) else (n : R) + 2 * ν := by rfl

/-- Parity power formula `dunklNumZ ν n = n + ν * (1 - (-1)^n)` on `ℤ`. -/
theorem dunklNumZ_eq_pow (ν : R) (n : ℤ) :
    dunklNumZ ν n = (n : R) + ν * (1 - (n.negOnePow : R)) := by
  rw [dunklNumZ_def]
  rcases Int.even_or_odd n with hn | hn
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), Int.negOnePow_even _ hn]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr hn)),
      Int.negOnePow_odd _ hn]
    push_cast
    ring

/-- On natural numbers `m : ℕ`, `dunklNumZ ν (m : ℤ)` equals `Polynomial.dunklGamma ν m`. -/
@[simp, grind =]
theorem dunklNumZ_natCast (ν : R) (m : ℕ) :
    dunklNumZ ν (m : ℤ) = dunklGamma ν m := by
  rw [dunklNumZ_def, dunklGamma_def]
  simp only [Int.even_natCast, Int.cast_natCast]

/-- At `n = 2 * k`, `[2k]_ν = 2k`. -/
@[simp, grind =]
theorem dunklNumZ_two_mul (ν : R) (k : ℤ) : dunklNumZ ν (2 * k) = 2 * (k : R) := by
  rw [dunklNumZ_def, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul k) h)]
  push_cast
  ring

/-- At `n = 2 * k + 1`, `[2k + 1]_ν = 2k + 1 + 2ν`. -/
@[simp, grind =]
theorem dunklNumZ_two_mul_add_one (ν : R) (k : ℤ) :
    dunklNumZ ν (2 * k + 1) = 2 * (k : R) + 1 + 2 * ν := by
  rw [dunklNumZ_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr (odd_two_mul_add_one k)))]
  push_cast
  ring

/-- At `ν = 0`, `[n]_0 = n`. -/
@[simp, grind =]
theorem dunklNumZ_zero_param (n : ℤ) : dunklNumZ (0 : R) n = (n : R) := by
  simp [dunklNumZ_def]

/-- Consecutive sum identity `[n]_ν + [n + 1]_ν = 2n + 1 + 2ν` on `ℤ`. -/
theorem dunklNumZ_add_succ (ν : R) (n : ℤ) :
    dunklNumZ ν n + dunklNumZ ν (n + 1) = 2 * (n : R) + 1 + 2 * ν := by
  rw [dunklNumZ_eq_pow, dunklNumZ_eq_pow, Int.negOnePow_add, Int.negOnePow_one]
  push_cast
  ring

/-- Step-2 difference `[n + 2]_ν - [n]_ν = 2` on `ℤ`. -/
theorem dunklNumZ_add_two_sub (ν : R) (n : ℤ) :
    dunklNumZ ν (n + 2) - dunklNumZ ν n = 2 := by
  rw [dunklNumZ_eq_pow, dunklNumZ_eq_pow, Int.negOnePow_add]
  have h2 : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even 2 even_two
  rw [h2]
  push_cast
  ring

/-- General odd-shift sum identity `[n]_ν + [n + 2k + 1]_ν = 2n + 2k + 1 + 2ν` for `n, k : ℤ`. -/
theorem dunklNumZ_add_two_mul_add_one (ν : R) (n k : ℤ) :
    dunklNumZ ν n + dunklNumZ ν (n + 2 * k + 1) =
      2 * (n : R) + 2 * (k : R) + 1 + 2 * ν := by
  rw [dunklNumZ_eq_pow, dunklNumZ_eq_pow, add_assoc n (2 * k) 1, Int.negOnePow_add,
    Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul k), Int.negOnePow_one]
  push_cast
  ring

/-- General even-shift difference `[n + 2k]_ν - [n]_ν = 2k` for `n, k : ℤ`. -/
theorem dunklNumZ_add_two_mul_sub (ν : R) (n k : ℤ) :
    dunklNumZ ν (n + 2 * k) - dunklNumZ ν n = 2 * (k : R) := by
  rw [dunklNumZ_eq_pow, dunklNumZ_eq_pow, Int.negOnePow_add,
    Int.negOnePow_even _ (even_two_mul k)]
  push_cast
  ring

/-- Cross-commutator identity on `ℤ`:
`[m]_ν * [n + 1]_ν - [n]_ν * [m + 1]_ν = m - n - ν(2n + 1)(-1)^m + ν(2m + 1)(-1)^n -
2ν^2((-1)^m - (-1)^n)`. -/
theorem dunklNumZ_comm_diff (ν : R) (m n : ℤ) :
    dunklNumZ ν m * dunklNumZ ν (n + 1) - dunklNumZ ν n * dunklNumZ ν (m + 1) =
      (m : R) - n - ν * (2 * n + 1) * (m.negOnePow : R) +
        ν * (2 * m + 1) * (n.negOnePow : R) -
        2 * ν ^ 2 * ((m.negOnePow : R) - (n.negOnePow : R)) := by
  simp only [dunklNumZ_eq_pow, Int.negOnePow_add, Int.negOnePow_one]
  push_cast
  ring

/-- Parity split of `dunklNumZ_comm_diff` when `n` is even and `m` is even. -/
theorem dunklNumZ_comm_diff_even_even (ν : R) {m n : ℤ} (hm : Even m) (hn : Even n) :
    dunklNumZ ν m * dunklNumZ ν (n + 1) - dunklNumZ ν n * dunklNumZ ν (m + 1) =
      ((m : R) - n) * (1 + 2 * ν) := by
  rw [dunklNumZ_comm_diff, Int.negOnePow_even _ hm, Int.negOnePow_even _ hn]
  push_cast
  ring

/-- Parity split of `dunklNumZ_comm_diff` when `n` is even and `m` is odd. -/
theorem dunklNumZ_comm_diff_odd_even (ν : R) {m n : ℤ} (hm : Odd m) (hn : Even n) :
    dunklNumZ ν m * dunklNumZ ν (n + 1) - dunklNumZ ν n * dunklNumZ ν (m + 1) =
      (m : R) - n + 2 * ν * ((m : R) + n + 1) + 4 * ν ^ 2 := by
  rw [dunklNumZ_comm_diff, Int.negOnePow_odd _ hm, Int.negOnePow_even _ hn]
  push_cast
  ring

/-- Parity split of `dunklNumZ_comm_diff` when `n` is odd and `m` is even. -/
theorem dunklNumZ_comm_diff_even_odd (ν : R) {m n : ℤ} (hm : Even m) (hn : Odd n) :
    dunklNumZ ν m * dunklNumZ ν (n + 1) - dunklNumZ ν n * dunklNumZ ν (m + 1) =
      (m : R) - n - 2 * ν * ((m : R) + n + 1) - 4 * ν ^ 2 := by
  rw [dunklNumZ_comm_diff, Int.negOnePow_even _ hm, Int.negOnePow_odd _ hn]
  push_cast
  ring

/-- Parity split of `dunklNumZ_comm_diff` when `n` is odd and `m` is odd. -/
theorem dunklNumZ_comm_diff_odd_odd (ν : R) {m n : ℤ} (hm : Odd m) (hn : Odd n) :
    dunklNumZ ν m * dunklNumZ ν (n + 1) - dunklNumZ ν n * dunklNumZ ν (m + 1) =
      ((m : R) - n) * (1 - 2 * ν) := by
  rw [dunklNumZ_comm_diff, Int.negOnePow_odd _ hm, Int.negOnePow_odd _ hn]
  push_cast
  ring

/-- Natural-number parity split when `m` is even and `n` is even. -/
theorem dunklGamma_comm_diff_even_even (ν : R) {m n : ℕ} (hm : Even m) (hn : Even n) :
    dunklGamma ν m * dunklGamma ν (n + 1) - dunklGamma ν n * dunklGamma ν (m + 1) =
      ((m : R) - n) * (1 + 2 * ν) := by
  rw [dunklGamma_comm_diff, hm.neg_one_pow, hn.neg_one_pow]
  ring

/-- Natural-number parity split when `m` is odd and `n` is even. -/
theorem dunklGamma_comm_diff_odd_even (ν : R) {m n : ℕ} (hm : Odd m) (hn : Even n) :
    dunklGamma ν m * dunklGamma ν (n + 1) - dunklGamma ν n * dunklGamma ν (m + 1) =
      (m : R) - n + 2 * ν * ((m : R) + n + 1) + 4 * ν ^ 2 := by
  rw [dunklGamma_comm_diff, hm.neg_one_pow, hn.neg_one_pow]
  ring

/-- Natural-number parity split when `m` is even and `n` is odd. -/
theorem dunklGamma_comm_diff_even_odd (ν : R) {m n : ℕ} (hm : Even m) (hn : Odd n) :
    dunklGamma ν m * dunklGamma ν (n + 1) - dunklGamma ν n * dunklGamma ν (m + 1) =
      (m : R) - n - 2 * ν * ((m : R) + n + 1) - 4 * ν ^ 2 := by
  rw [dunklGamma_comm_diff, hm.neg_one_pow, hn.neg_one_pow]
  ring

/-- Natural-number parity split when `m` is odd and `n` is odd. -/
theorem dunklGamma_comm_diff_odd_odd (ν : R) {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    dunklGamma ν m * dunklGamma ν (n + 1) - dunklGamma ν n * dunklGamma ν (m + 1) =
      ((m : R) - n) * (1 - 2 * ν) := by
  rw [dunklGamma_comm_diff, hm.neg_one_pow, hn.neg_one_pow]
  ring

end IntDeformedNumbers

end Papers.arxiv_2407_12157
