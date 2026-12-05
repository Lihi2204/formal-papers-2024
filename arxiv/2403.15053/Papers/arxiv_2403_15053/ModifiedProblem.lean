module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kálmán Liptai, László Németh, Tamás
   Szakács, László Szalay, "On certain Fibonacci representations", arXiv:2403.15053,
   https://arxiv.org/abs/2403.15053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Int.Fib.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modified Linear Fibonacci Representations

Formalization of Section 3 of *On certain Fibonacci representations* (`arXiv:2403.15053`)
by Kálmán Liptai, László Németh, Tamás Szakács, and László Szalay.

## Main declarations

- `seqMod`, `seqMod_def`, `seqMod_apply`, `seqMod_recurrence`: the modified sequence
  `w_n = (a n + b) F_n + (c n + d) F_{n - 1} + e + f (-1)^n` and its sixth-order linear
  recurrence.
- `modParamA`, `modParamB`, `modParamC`, `modParamD`, `modParamE`, `modParamF`: the repaired
  rational coefficient formulas in terms of initial integer values `w₀, ..., w₅`.
- `printedModParamC`, `printedModParamD`: the printed formulas for `c` and `d` in the source
  preprint.
- `printedTheorem4_forward_witness`, `printedTheorem4_forward_false`,
  `printedTheorem4_example_counterexample`, `printedTheorem4_reverse_nemeth_counterexample`,
  `printedTheorem4_reverse_unit_counterexample`, `printedTheorem4_reverse_false`: disproofs
  of both directions of the printed characterization, including on the paper's own example
  `(0, 1, 2, 6, 12, 26)`.
- `theorem4_repaired_forward`, `theorem4_repaired_reverse`, `theorem4_repaired_iff`,
  `theorem4_repaired_nat`: the repaired necessary and sufficient integrality conditions.
- `nemethSeq`, `nemethSeq_eq_seqMod_succ`, `forall_isInt_nemethSeq`: Németh's domino-tiling
  walk sequence `r_n = w_{n + 1}` and its integrality.
- `leonardo`, `leonardoZ`, `leonardo_eq`, `leonardo_coe_eq_seqMod`, `leonardoZ_recurrence`:
  the Leonardo numbers and their representation as a modified Fibonacci sequence with `f = 0`.

## Source correspondence

- Section 3, Németh's tiling-walk sequence: `nemethSeq`, `nemethSeq_eq_seqMod_succ`.
- Section 3, modified sequence definition: `seqMod`.
- Section 3, characterization of integer modified sequences: `theorem4_repaired_iff`.
- Section 3, worked example `(0, 1, 2, 6, 12, 26)`: `forall_isInt_nemethSeq`.
- Section 3, Leonardo numbers (`A001595`): `leonardo`, `leonardo_eq`, `leonardo_coe_eq_seqMod`.

## Formalization Notes

In Section 3 of `arXiv:2403.15053`, the displayed coefficient formulas in the main
characterization theorem contain two sign typos:
1. In the numerator of `c`, the final term is printed as `- 3 w₅` instead of `+ 3 w₅`.
2. In `d`, the leading term is printed as `2 w₁` instead of `-2 w₁`.

Both directions fail for the printed formulas: `(0, 0, 0, 0, 0, 1)` yields `-12 / 5` at
`n = 2` (and the paper's own example `(0, 1, 2, 6, 12, 26)` yields `4` at `n = 0` and
`-282 / 5` at `n = 2`), while `(4 / 5, -4 / 5, 3 / 5, 0, 1 / 2, -1 / 2)` generates an
integer sequence whose rational preimage has `17 w₅ = -14`.
-/

@[expose] public section

namespace Papers.arxiv_2403_15053

/-- Modified linear Fibonacci sequence
`w_n = (a n + b) F_n + (c n + d) F_{n - 1} + e + f (-1)^n`. -/
def seqMod (a b c d e f : ℚ) (n : ℤ) : ℚ :=
  (a * n + b) * Int.fib n + (c * n + d) * Int.fib (n - 1) + e + f * (-1 : ℚ) ^ n

/-- Defining equation for `seqMod`. -/
theorem seqMod_def (a b c d e f : ℚ) (n : ℤ) :
    seqMod a b c d e f n =
      (a * n + b) * Int.fib n + (c * n + d) * Int.fib (n - 1) + e + f * (-1 : ℚ) ^ n :=
  rfl

/-- Evaluation lemma for `seqMod`. -/
@[simp, grind =]
theorem seqMod_apply (a b c d e f : ℚ) (n : ℤ) :
    seqMod a b c d e f n =
      (a * n + b) * Int.fib n + (c * n + d) * Int.fib (n - 1) + e + f * (-1 : ℚ) ^ n :=
  rfl

private lemma fib_add_three_eq (m : ℤ) :
    Int.fib (m + 3) = Int.fib m + 2 * Int.fib (m + 1) := by
  have h2 := Int.fib_add_two m
  have h3 : Int.fib (m + 3) = Int.fib (m + 1) + Int.fib (m + 2) := by
    simpa [add_assoc] using Int.fib_add_two (m + 1)
  omega

private lemma fib_add_four_eq (m : ℤ) :
    Int.fib (m + 4) = 2 * Int.fib m + 3 * Int.fib (m + 1) := by
  have h2 := Int.fib_add_two m
  have h3 := fib_add_three_eq m
  have h4 : Int.fib (m + 4) = Int.fib (m + 2) + Int.fib (m + 3) := by
    simpa [add_assoc] using Int.fib_add_two (m + 2)
  omega

private lemma fib_add_five_eq (m : ℤ) :
    Int.fib (m + 5) = 3 * Int.fib m + 5 * Int.fib (m + 1) := by
  have h3 := fib_add_three_eq m
  have h4 := fib_add_four_eq m
  have h5 : Int.fib (m + 5) = Int.fib (m + 3) + Int.fib (m + 4) := by
    simpa [add_assoc] using Int.fib_add_two (m + 3)
  omega

private lemma fib_add_six_eq (m : ℤ) :
    Int.fib (m + 6) = 5 * Int.fib m + 8 * Int.fib (m + 1) := by
  have h4 := fib_add_four_eq m
  have h5 := fib_add_five_eq m
  have h6 : Int.fib (m + 6) = Int.fib (m + 4) + Int.fib (m + 5) := by
    simpa [add_assoc] using Int.fib_add_two (m + 4)
  omega

private lemma fib_add_seven_eq (m : ℤ) :
    Int.fib (m + 7) = 8 * Int.fib m + 13 * Int.fib (m + 1) := by
  have h5 := fib_add_five_eq m
  have h6 := fib_add_six_eq m
  have h7 : Int.fib (m + 7) = Int.fib (m + 5) + Int.fib (m + 6) := by
    simpa [add_assoc] using Int.fib_add_two (m + 5)
  omega

private lemma neg_one_zpow_shift (m k : ℤ) :
    (-1 : ℚ) ^ (m + k) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ k :=
  zpow_add₀ (by norm_num) m k

private lemma seqMod_shift_add_seven (a b c d e f : ℚ) (m : ℤ) :
    seqMod a b c d e f (m + 7) =
      2 * seqMod a b c d e f (m + 6) + 2 * seqMod a b c d e f (m + 5) -
        4 * seqMod a b c d e f (m + 4) - 2 * seqMod a b c d e f (m + 3) +
        2 * seqMod a b c d e f (m + 2) + seqMod a b c d e f (m + 1) := by
  simp only [seqMod_apply]
  have s1 : m + 1 - 1 = m := by omega
  have s2 : m + 2 - 1 = m + 1 := by omega
  have s3 : m + 3 - 1 = m + 2 := by omega
  have s4 : m + 4 - 1 = m + 3 := by omega
  have s5 : m + 5 - 1 = m + 4 := by omega
  have s6 : m + 6 - 1 = m + 5 := by omega
  have s7 : m + 7 - 1 = m + 6 := by omega
  rw [s1, s2, s3, s4, s5, s6, s7]
  rw [fib_add_seven_eq, fib_add_six_eq, fib_add_five_eq, fib_add_four_eq,
    fib_add_three_eq, Int.fib_add_two]
  rw [neg_one_zpow_shift m 7, neg_one_zpow_shift m 6, neg_one_zpow_shift m 5,
    neg_one_zpow_shift m 4, neg_one_zpow_shift m 3, neg_one_zpow_shift m 2,
    neg_one_zpow_shift m 1]
  norm_num
  ring

/-- Sixth-order homogeneous linear recurrence satisfied by `seqMod a b c d e f`. -/
theorem seqMod_recurrence (a b c d e f : ℚ) (n : ℤ) :
    seqMod a b c d e f n =
      2 * seqMod a b c d e f (n - 1) + 2 * seqMod a b c d e f (n - 2) -
        4 * seqMod a b c d e f (n - 3) - 2 * seqMod a b c d e f (n - 4) +
        2 * seqMod a b c d e f (n - 5) + seqMod a b c d e f (n - 6) := by
  have h := seqMod_shift_add_seven a b c d e f (n - 7)
  have t0 : n - 7 + 7 = n := by omega
  have t1 : n - 7 + 6 = n - 1 := by omega
  have t2 : n - 7 + 5 = n - 2 := by omega
  have t3 : n - 7 + 4 = n - 3 := by omega
  have t4 : n - 7 + 3 = n - 4 := by omega
  have t5 : n - 7 + 2 = n - 5 := by omega
  have t6 : n - 7 + 1 = n - 6 := by omega
  rwa [t0, t1, t2, t3, t4, t5, t6] at h

private lemma isInt_linear_comb6 {x₀ x₁ x₂ x₃ x₄ x₅ : ℚ}
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℤ)
    (h₀ : ∃ m : ℤ, x₀ = m) (h₁ : ∃ m : ℤ, x₁ = m) (h₂ : ∃ m : ℤ, x₂ = m)
    (h₃ : ∃ m : ℤ, x₃ = m) (h₄ : ∃ m : ℤ, x₄ = m) (h₅ : ∃ m : ℤ, x₅ = m) :
    ∃ m : ℤ, c₀ * x₀ + c₁ * x₁ + c₂ * x₂ + c₃ * x₃ + c₄ * x₄ + c₅ * x₅ = m := by
  rcases h₀ with ⟨m₀, rfl⟩
  rcases h₁ with ⟨m₁, rfl⟩
  rcases h₂ with ⟨m₂, rfl⟩
  rcases h₃ with ⟨m₃, rfl⟩
  rcases h₄ with ⟨m₄, rfl⟩
  rcases h₅ with ⟨m₅, rfl⟩
  refine ⟨c₀ * m₀ + c₁ * m₁ + c₂ * m₂ + c₃ * m₃ + c₄ * m₄ + c₅ * m₅, ?_⟩
  push_cast
  ring

private lemma int_of_recurrence6 (w : ℤ → ℚ)
    (hrec : ∀ n : ℤ, w n = 2 * w (n - 1) + 2 * w (n - 2) - 4 * w (n - 3) -
      2 * w (n - 4) + 2 * w (n - 5) + w (n - 6))
    (h0 : ∃ m : ℤ, w 0 = m) (h1 : ∃ m : ℤ, w 1 = m) (h2 : ∃ m : ℤ, w 2 = m)
    (h3 : ∃ m : ℤ, w 3 = m) (h4 : ∃ m : ℤ, w 4 = m) (h5 : ∃ m : ℤ, w 5 = m) :
    ∀ n : ℤ, ∃ m : ℤ, w n = m := by
  have hfwd : ∀ k : ℕ, (∃ m : ℤ, w k = m) ∧ (∃ m : ℤ, w (k + 1) = m) ∧
      (∃ m : ℤ, w (k + 2) = m) ∧ (∃ m : ℤ, w (k + 3) = m) ∧
      (∃ m : ℤ, w (k + 4) = m) ∧ (∃ m : ℤ, w (k + 5) = m) := by
    intro k
    induction k with
    | zero =>
      simpa using ⟨h0, h1, h2, h3, h4, h5⟩
    | succ k ih =>
      rcases ih with ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.cast_add, add_assoc] using hk1
      · simpa [Nat.cast_add, add_assoc] using hk2
      · simpa [Nat.cast_add, add_assoc] using hk3
      · simpa [Nat.cast_add, add_assoc] using hk4
      · simpa [Nat.cast_add, add_assoc] using hk5
      · have hstep := hrec ((k : ℤ) + 6)
        have hcomb := isInt_linear_comb6 2 2 (-4) (-2) 2 1 hk5 hk4 hk3 hk2 hk1 hk0
        have heq : w (((k + 1 : ℕ) : ℤ) + 5) =
            (2 : ℤ) * w (k + 5) + (2 : ℤ) * w (k + 4) + (-4 : ℤ) * w (k + 3) +
              (-2 : ℤ) * w (k + 2) + (2 : ℤ) * w (k + 1) + (1 : ℤ) * w k := by
          have hk6 : (((k + 1 : ℕ) : ℤ) + 5) = (k : ℤ) + 6 := by omega
          rw [hk6, hstep]
          have s1 : (k : ℤ) + 6 - 1 = k + 5 := by omega
          have s2 : (k : ℤ) + 6 - 2 = k + 4 := by omega
          have s3 : (k : ℤ) + 6 - 3 = k + 3 := by omega
          have s4 : (k : ℤ) + 6 - 4 = k + 2 := by omega
          have s5 : (k : ℤ) + 6 - 5 = k + 1 := by omega
          have s6 : (k : ℤ) + 6 - 6 = k := by omega
          rw [s1, s2, s3, s4, s5, s6]
          norm_num
          ring
        rw [heq]
        exact hcomb
  have hbwd : ∀ k : ℕ, (∃ m : ℤ, w (-k) = m) ∧ (∃ m : ℤ, w (1 - k) = m) ∧
      (∃ m : ℤ, w (2 - k) = m) ∧ (∃ m : ℤ, w (3 - k) = m) ∧
      (∃ m : ℤ, w (4 - k) = m) ∧ (∃ m : ℤ, w (5 - k) = m) := by
    intro k
    induction k with
    | zero =>
      simpa using ⟨h0, h1, h2, h3, h4, h5⟩
    | succ k ih =>
      rcases ih with ⟨hk0, hk1, hk2, hk3, hk4, hk5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hstep := hrec (5 - (k : ℤ))
        have hcomb := isInt_linear_comb6 1 (-2) (-2) 4 2 (-2) hk5 hk4 hk3 hk2 hk1 hk0
        have heq : w (-((k + 1 : ℕ) : ℤ)) =
            (1 : ℤ) * w (5 - k) + (-2 : ℤ) * w (4 - k) + (-2 : ℤ) * w (3 - k) +
              (4 : ℤ) * w (2 - k) + (2 : ℤ) * w (1 - k) + (-2 : ℤ) * w (-k) := by
          have s0 : -((k + 1 : ℕ) : ℤ) = 5 - (k : ℤ) - 6 := by omega
          have s1 : 5 - (k : ℤ) - 1 = 4 - k := by omega
          have s2 : 5 - (k : ℤ) - 2 = 3 - k := by omega
          have s3 : 5 - (k : ℤ) - 3 = 2 - k := by omega
          have s4 : 5 - (k : ℤ) - 4 = 1 - k := by omega
          have s5 : 5 - (k : ℤ) - 5 = -k := by omega
          rw [s0]
          rw [s1, s2, s3, s4, s5] at hstep
          norm_num
          linarith
        rw [heq]
        exact hcomb
      · have s1 : 1 - ((k + 1 : ℕ) : ℤ) = -k := by omega
        rw [s1]; exact hk0
      · have s2 : 2 - ((k + 1 : ℕ) : ℤ) = 1 - k := by omega
        rw [s2]; exact hk1
      · have s3 : 3 - ((k + 1 : ℕ) : ℤ) = 2 - k := by omega
        rw [s3]; exact hk2
      · have s4 : 4 - ((k + 1 : ℕ) : ℤ) = 3 - k := by omega
        rw [s4]; exact hk3
      · have s5 : 5 - ((k + 1 : ℕ) : ℤ) = 4 - k := by omega
        rw [s5]; exact hk4
  intro n
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact (hfwd k).1
  · exact (hbwd k).1

/-- Repaired rational parameter `a` in terms of initial integer values `w₀, ..., w₅`. -/
def modParamA (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) : ℚ :=
  (3 * (w₀ : ℚ) + 2 * w₁ - 7 * w₂ - w₃ + 4 * w₄ - w₅) / 5

/-- Repaired rational parameter `b` in terms of initial integer values `w₀, ..., w₅`. -/
def modParamB (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) : ℚ :=
  (-3 * (w₀ : ℚ) - 2 * w₁ - 3 * w₂ + 6 * w₃ + 6 * w₄ - 4 * w₅) / 5

/-- Repaired rational parameter `c` in terms of initial integer values `w₀, ..., w₅`. -/
def modParamC (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) : ℚ :=
  (-4 * (w₀ : ℚ) - w₁ + 11 * w₂ - 2 * w₃ - 7 * w₄ + 3 * w₅) / 5

/-- Repaired rational parameter `d` in terms of initial integer values `w₁, w₂, w₃, w₄`. -/
def modParamD (w₁ w₂ w₃ w₄ : ℤ) : ℚ :=
  -2 * (w₁ : ℚ) + w₂ + 2 * w₃ - w₄

/-- Repaired rational parameter `e` in terms of initial integer values `w₀, ..., w₅`. -/
def modParamE (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) : ℚ :=
  ((w₀ : ℚ) + 3 * w₁ + w₂ - 3 * w₃ - w₄ + w₅) / 2

/-- Repaired rational parameter `f` in terms of initial integer values `w₀, ..., w₅`. -/
def modParamF (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) : ℚ :=
  ((w₀ : ℚ) + w₁ - 3 * w₂ - w₃ + 3 * w₄ - w₅) / 2

/-- Printed rational parameter `c` in the source preprint (with `-3 w₅` in the numerator). -/
def printedModParamC (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) : ℚ :=
  (-4 * (w₀ : ℚ) - w₁ + 11 * w₂ - 2 * w₃ - 7 * w₄ - 3 * w₅) / 5

/-- Printed rational parameter `d` in the source preprint (with `+2 w₁` instead of `-2 w₁`). -/
def printedModParamD (w₁ w₂ w₃ w₄ : ℤ) : ℚ :=
  2 * (w₁ : ℚ) + w₂ + 2 * w₃ - w₄

/-- Defining equation for `modParamA`. -/
theorem modParamA_def (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    modParamA w₀ w₁ w₂ w₃ w₄ w₅ =
      (3 * (w₀ : ℚ) + 2 * w₁ - 7 * w₂ - w₃ + 4 * w₄ - w₅) / 5 :=
  rfl

/-- Defining equation for `modParamB`. -/
theorem modParamB_def (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    modParamB w₀ w₁ w₂ w₃ w₄ w₅ =
      (-3 * (w₀ : ℚ) - 2 * w₁ - 3 * w₂ + 6 * w₃ + 6 * w₄ - 4 * w₅) / 5 :=
  rfl

/-- Defining equation for `modParamC`. -/
theorem modParamC_def (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    modParamC w₀ w₁ w₂ w₃ w₄ w₅ =
      (-4 * (w₀ : ℚ) - w₁ + 11 * w₂ - 2 * w₃ - 7 * w₄ + 3 * w₅) / 5 :=
  rfl

/-- Defining equation for `modParamD`. -/
theorem modParamD_def (w₁ w₂ w₃ w₄ : ℤ) :
    modParamD w₁ w₂ w₃ w₄ = -2 * (w₁ : ℚ) + w₂ + 2 * w₃ - w₄ :=
  rfl

/-- Defining equation for `modParamE`. -/
theorem modParamE_def (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    modParamE w₀ w₁ w₂ w₃ w₄ w₅ =
      ((w₀ : ℚ) + 3 * w₁ + w₂ - 3 * w₃ - w₄ + w₅) / 2 :=
  rfl

/-- Defining equation for `modParamF`. -/
theorem modParamF_def (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    modParamF w₀ w₁ w₂ w₃ w₄ w₅ =
      ((w₀ : ℚ) + w₁ - 3 * w₂ - w₃ + 3 * w₄ - w₅) / 2 :=
  rfl

/-- Defining equation for `printedModParamC`. -/
theorem printedModParamC_def (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    printedModParamC w₀ w₁ w₂ w₃ w₄ w₅ =
      (-4 * (w₀ : ℚ) - w₁ + 11 * w₂ - 2 * w₃ - 7 * w₄ - 3 * w₅) / 5 :=
  rfl

/-- Defining equation for `printedModParamD`. -/
theorem printedModParamD_def (w₁ w₂ w₃ w₄ : ℤ) :
    printedModParamD w₁ w₂ w₃ w₄ = 2 * (w₁ : ℚ) + w₂ + 2 * w₃ - w₄ :=
  rfl

private lemma fib_eval_neg_one : Int.fib (-1) = 1 := by decide
private lemma fib_eval_zero : Int.fib 0 = 0 := by decide
private lemma fib_eval_one : Int.fib 1 = 1 := by decide
private lemma fib_eval_two : Int.fib 2 = 1 := by decide
private lemma fib_eval_three : Int.fib 3 = 2 := by decide
private lemma fib_eval_four : Int.fib 4 = 3 := by decide
private lemma fib_eval_five : Int.fib 5 = 5 := by decide

private lemma rat_not_int_of_mul_five {q : ℚ} (hq : 5 * q = -12) :
    ¬ ∃ m : ℤ, q = m := by
  rintro ⟨m, rfl⟩
  have h : (5 * m : ℤ) = -12 := by exact_mod_cast hq
  omega

private lemma rat_not_int_of_mul_five' {q : ℚ} (hq : 5 * q = -282) :
    ¬ ∃ m : ℤ, q = m := by
  rintro ⟨m, rfl⟩
  have h : (5 * m : ℤ) = -282 := by exact_mod_cast hq
  omega

/-- Explicit witness on `(0, 0, 0, 0, 0, 1)` at `n = 2`, where the printed formulas give `-12 / 5`
(which is not an integer). -/
theorem printedTheorem4_forward_witness :
    seqMod (modParamA 0 0 0 0 0 1) (modParamB 0 0 0 0 0 1)
      (printedModParamC 0 0 0 0 0 1) (printedModParamD 0 0 0 0)
      (modParamE 0 0 0 0 0 1) (modParamF 0 0 0 0 0 1) 2 = -12 / 5 ∧
    ¬ (∃ m : ℤ,
      seqMod (modParamA 0 0 0 0 0 1) (modParamB 0 0 0 0 0 1)
        (printedModParamC 0 0 0 0 0 1) (printedModParamD 0 0 0 0)
        (modParamE 0 0 0 0 0 1) (modParamF 0 0 0 0 0 1) 2 = m) := by
  have hval :
      seqMod (modParamA 0 0 0 0 0 1) (modParamB 0 0 0 0 0 1)
        (printedModParamC 0 0 0 0 0 1) (printedModParamD 0 0 0 0)
        (modParamE 0 0 0 0 0 1) (modParamF 0 0 0 0 0 1) 2 = -12 / 5 := by
    simp only [seqMod_apply, modParamA_def, modParamB_def, printedModParamC_def,
      printedModParamD_def, modParamE_def, modParamF_def]
    norm_num [fib_eval_two, fib_eval_one]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact rat_not_int_of_mul_five (by norm_num)

/-- Disproof of the forward direction of the printed characterization: the initial tuple
`(0, 0, 0, 0, 0, 1)` yields `-12 / 5` at `n = 2`. -/
theorem printedTheorem4_forward_false :
    ¬ (∀ w₀ w₁ w₂ w₃ w₄ w₅ : ℤ, ∀ n : ℤ, ∃ m : ℤ,
      seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
        (printedModParamC w₀ w₁ w₂ w₃ w₄ w₅) (printedModParamD w₁ w₂ w₃ w₄)
        (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) n = m) := by
  intro h
  exact printedTheorem4_forward_witness.2 (h 0 0 0 0 0 1 2)

/-- Counterexample on the paper's own example `(0, 1, 2, 6, 12, 26)`: the printed formulas
evaluate to `4` at `n = 0` (instead of `0`) and `-282 / 5` at `n = 2` (non-integer). -/
theorem printedTheorem4_example_counterexample :
    seqMod (modParamA 0 1 2 6 12 26) (modParamB 0 1 2 6 12 26)
      (printedModParamC 0 1 2 6 12 26) (printedModParamD 1 2 6 12)
      (modParamE 0 1 2 6 12 26) (modParamF 0 1 2 6 12 26) 0 = 4 ∧
    seqMod (modParamA 0 1 2 6 12 26) (modParamB 0 1 2 6 12 26)
      (printedModParamC 0 1 2 6 12 26) (printedModParamD 1 2 6 12)
      (modParamE 0 1 2 6 12 26) (modParamF 0 1 2 6 12 26) 2 = -282 / 5 ∧
    ¬ (∃ m : ℤ,
      seqMod (modParamA 0 1 2 6 12 26) (modParamB 0 1 2 6 12 26)
        (printedModParamC 0 1 2 6 12 26) (printedModParamD 1 2 6 12)
        (modParamE 0 1 2 6 12 26) (modParamF 0 1 2 6 12 26) 2 = m) := by
  have h0 :
      seqMod (modParamA 0 1 2 6 12 26) (modParamB 0 1 2 6 12 26)
        (printedModParamC 0 1 2 6 12 26) (printedModParamD 1 2 6 12)
        (modParamE 0 1 2 6 12 26) (modParamF 0 1 2 6 12 26) 0 = 4 := by
    simp only [seqMod_apply, modParamA_def, modParamB_def, printedModParamC_def,
      printedModParamD_def, modParamE_def, modParamF_def]
    norm_num [fib_eval_zero, fib_eval_neg_one]
  have h2 :
      seqMod (modParamA 0 1 2 6 12 26) (modParamB 0 1 2 6 12 26)
        (printedModParamC 0 1 2 6 12 26) (printedModParamD 1 2 6 12)
        (modParamE 0 1 2 6 12 26) (modParamF 0 1 2 6 12 26) 2 = -282 / 5 := by
    simp only [seqMod_apply, modParamA_def, modParamB_def, printedModParamC_def,
      printedModParamD_def, modParamE_def, modParamF_def]
    norm_num [fib_eval_two, fib_eval_one]
  refine ⟨h0, h2, ?_⟩
  rw [h2]
  exact rat_not_int_of_mul_five' (by norm_num)

private lemma printed_linear_w5 (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    -13 * modParamA w₀ w₁ w₂ w₃ w₄ w₅ + 7 * modParamB w₀ w₁ w₂ w₃ w₄ w₅ -
      15 * printedModParamC w₀ w₁ w₂ w₃ w₄ w₅ - 3 * printedModParamD w₁ w₂ w₃ w₄ +
      11 * modParamE w₀ w₁ w₂ w₃ w₄ w₅ - 11 * modParamF w₀ w₁ w₂ w₃ w₄ w₅ =
      17 * (w₅ : ℚ) := by
  simp only [modParamA_def, modParamB_def, printedModParamC_def, printedModParamD_def,
    modParamE_def, modParamF_def]
  ring

/-- Repaired initial values: `seqMod` with parameters `(modParamA, ..., modParamF)` matches
`w₀, ..., w₅` at `n = 0, ..., 5`. -/
theorem seqMod_repaired_initial (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) :
    seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
      (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
      (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) 0 = w₀ ∧
    seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
      (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
      (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) 1 = w₁ ∧
    seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
      (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
      (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) 2 = w₂ ∧
    seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
      (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
      (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) 3 = w₃ ∧
    seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
      (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
      (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) 4 = w₄ ∧
    seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
      (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
      (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) 5 = w₅ := by
  simp only [seqMod_apply, modParamA_def, modParamB_def, modParamC_def, modParamD_def,
    modParamE_def, modParamF_def, Int.reduceSub, fib_eval_neg_one, fib_eval_zero,
    fib_eval_one, fib_eval_two, fib_eval_three, fib_eval_four, fib_eval_five]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- Repaired sufficiency: for any integers `w₀, ..., w₅`, the sequence `seqMod` with parameters
`(modParamA, ..., modParamF)` is integer-valued for all `n : ℤ`. -/
theorem theorem4_repaired_forward (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) (n : ℤ) :
    ∃ m : ℤ,
      seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
        (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
        (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) n = m := by
  set a := modParamA w₀ w₁ w₂ w₃ w₄ w₅
  set b := modParamB w₀ w₁ w₂ w₃ w₄ w₅
  set c := modParamC w₀ w₁ w₂ w₃ w₄ w₅
  set d := modParamD w₁ w₂ w₃ w₄
  set e := modParamE w₀ w₁ w₂ w₃ w₄ w₅
  set f := modParamF w₀ w₁ w₂ w₃ w₄ w₅
  rcases seqMod_repaired_initial w₀ w₁ w₂ w₃ w₄ w₅ with ⟨h0, h1, h2, h3, h4, h5⟩
  exact int_of_recurrence6 (seqMod a b c d e f) (seqMod_recurrence a b c d e f)
    ⟨w₀, h0⟩ ⟨w₁, h1⟩ ⟨w₂, h2⟩ ⟨w₃, h3⟩ ⟨w₄, h4⟩ ⟨w₅, h5⟩ n

/-- Repaired necessity: if `seqMod a b c d e f n` is an integer for all `n : ℤ`, then
`(a, b, c, d, e, f)` is given by `(modParamA, ..., modParamF)` at `w_k = seqMod a b c d e f k`. -/
theorem theorem4_repaired_reverse (a b c d e f : ℚ)
    (h : ∀ n : ℤ, ∃ m : ℤ, seqMod a b c d e f n = m) :
    ∃ w₀ w₁ w₂ w₃ w₄ w₅ : ℤ,
      a = modParamA w₀ w₁ w₂ w₃ w₄ w₅ ∧
      b = modParamB w₀ w₁ w₂ w₃ w₄ w₅ ∧
      c = modParamC w₀ w₁ w₂ w₃ w₄ w₅ ∧
      d = modParamD w₁ w₂ w₃ w₄ ∧
      e = modParamE w₀ w₁ w₂ w₃ w₄ w₅ ∧
      f = modParamF w₀ w₁ w₂ w₃ w₄ w₅ := by
  rcases h 0 with ⟨w₀, hw₀⟩
  rcases h 1 with ⟨w₁, hw₁⟩
  rcases h 2 with ⟨w₂, hw₂⟩
  rcases h 3 with ⟨w₃, hw₃⟩
  rcases h 4 with ⟨w₄, hw₄⟩
  rcases h 5 with ⟨w₅, hw₅⟩
  refine ⟨w₀, w₁, w₂, w₃, w₄, w₅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [modParamA_def, modParamB_def, modParamC_def, modParamD_def,
      modParamE_def, modParamF_def, ← hw₀, ← hw₁, ← hw₂, ← hw₃, ← hw₄, ← hw₅,
      seqMod_apply, Int.reduceSub, fib_eval_neg_one, fib_eval_zero, fib_eval_one,
      fib_eval_two, fib_eval_three, fib_eval_four, fib_eval_five]
    norm_num
    ring

/-- Full repaired characterization: `seqMod a b c d e f` is an integer sequence over `ℤ` if
and only if `(a, b, c, d, e, f)` arises from integers `w₀, ..., w₅` via the repaired formulas. -/
theorem theorem4_repaired_iff (a b c d e f : ℚ) :
    (∀ n : ℤ, ∃ m : ℤ, seqMod a b c d e f n = m) ↔
    ∃ w₀ w₁ w₂ w₃ w₄ w₅ : ℤ,
      a = modParamA w₀ w₁ w₂ w₃ w₄ w₅ ∧
      b = modParamB w₀ w₁ w₂ w₃ w₄ w₅ ∧
      c = modParamC w₀ w₁ w₂ w₃ w₄ w₅ ∧
      d = modParamD w₁ w₂ w₃ w₄ ∧
      e = modParamE w₀ w₁ w₂ w₃ w₄ w₅ ∧
      f = modParamF w₀ w₁ w₂ w₃ w₄ w₅ := by
  constructor
  · exact theorem4_repaired_reverse a b c d e f
  · rintro ⟨w₀, w₁, w₂, w₃, w₄, w₅, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact theorem4_repaired_forward w₀ w₁ w₂ w₃ w₄ w₅

/-- Natural-number version of the repaired sufficiency theorem. -/
theorem theorem4_repaired_nat (w₀ w₁ w₂ w₃ w₄ w₅ : ℤ) (n : ℕ) :
    ∃ m : ℤ,
      seqMod (modParamA w₀ w₁ w₂ w₃ w₄ w₅) (modParamB w₀ w₁ w₂ w₃ w₄ w₅)
        (modParamC w₀ w₁ w₂ w₃ w₄ w₅) (modParamD w₁ w₂ w₃ w₄)
        (modParamE w₀ w₁ w₂ w₃ w₄ w₅) (modParamF w₀ w₁ w₂ w₃ w₄ w₅) n = m :=
  theorem4_repaired_forward w₀ w₁ w₂ w₃ w₄ w₅ n

private lemma modParams_nemeth :
    modParamA 0 1 2 6 12 26 = 4 / 5 ∧
    modParamB 0 1 2 6 12 26 = -4 / 5 ∧
    modParamC 0 1 2 6 12 26 = 3 / 5 ∧
    modParamD 1 2 6 12 = 0 ∧
    modParamE 0 1 2 6 12 26 = 1 / 2 ∧
    modParamF 0 1 2 6 12 26 = -1 / 2 := by
  simp only [modParamA_def, modParamB_def, modParamC_def, modParamD_def,
    modParamE_def, modParamF_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Németh-sequence witness `(4/5, -4/5, 3/5, 0, 1/2, -1/2)` (satisfying `a ≠ 0` and `c ≠ 0`)
for the failure of the printed reverse characterization, where any rational preimage satisfies
`17 w₅ = -14`. -/
theorem printedTheorem4_reverse_nemeth_counterexample :
    (∀ n : ℤ, ∃ m : ℤ, seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) n = m) ∧
    ¬ (∃ w₀ w₁ w₂ w₃ w₄ w₅ : ℤ,
      (4 / 5 : ℚ) = modParamA w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (-4 / 5 : ℚ) = modParamB w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (3 / 5 : ℚ) = printedModParamC w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (0 : ℚ) = printedModParamD w₁ w₂ w₃ w₄ ∧
      (1 / 2 : ℚ) = modParamE w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (-1 / 2 : ℚ) = modParamF w₀ w₁ w₂ w₃ w₄ w₅) := by
  rcases modParams_nemeth with ⟨ha, hb, hc, hd, he, hf⟩
  have hint : ∀ n : ℤ, ∃ m : ℤ, seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) n = m := by
    rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf]
    exact theorem4_repaired_forward 0 1 2 6 12 26
  refine ⟨hint, ?_⟩
  rintro ⟨w₀, w₁, w₂, w₃, w₄, w₅, ha', hb', hc', hd', he', hf'⟩
  have hlin := printed_linear_w5 w₀ w₁ w₂ w₃ w₄ w₅
  rw [← ha', ← hb', ← hc', ← hd', ← he', ← hf'] at hlin
  have h17 : (17 * w₅ : ℤ) = -14 := by exact_mod_cast (by linarith : (17 * (w₅ : ℚ)) = -14)
  omega

/-- Disproof of the reverse direction of the printed characterization: both Németh's
sequence `(4/5, -4/5, 3/5, 0, 1/2, -1/2)` (satisfying `a ≠ 0` and `c ≠ 0`) and the constant
sequence `(0, 0, 0, 0, 1, 0)` produce integer sequences with no integer preimage under the
printed parameter formulas. -/
theorem printedTheorem4_reverse_false :
    ¬ (∀ a b c d e f : ℚ,
      (∀ n : ℤ, ∃ m : ℤ, seqMod a b c d e f n = m) →
      ∃ w₀ w₁ w₂ w₃ w₄ w₅ : ℤ,
        a = modParamA w₀ w₁ w₂ w₃ w₄ w₅ ∧
        b = modParamB w₀ w₁ w₂ w₃ w₄ w₅ ∧
        c = printedModParamC w₀ w₁ w₂ w₃ w₄ w₅ ∧
        d = printedModParamD w₁ w₂ w₃ w₄ ∧
        e = modParamE w₀ w₁ w₂ w₃ w₄ w₅ ∧
        f = modParamF w₀ w₁ w₂ w₃ w₄ w₅) := by
  intro h
  exact printedTheorem4_reverse_nemeth_counterexample.2
    (h (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2)
      printedTheorem4_reverse_nemeth_counterexample.1)

/-- Constant-sequence witness `(0, 0, 0, 0, 1, 0)` for the failure of the printed reverse
characterization, where any rational preimage satisfies `17 w₅ = 11`. -/
theorem printedTheorem4_reverse_unit_counterexample :
    (∀ n : ℤ, ∃ m : ℤ, seqMod 0 0 0 0 1 0 n = m) ∧
    ¬ (∃ w₀ w₁ w₂ w₃ w₄ w₅ : ℤ,
      (0 : ℚ) = modParamA w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (0 : ℚ) = modParamB w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (0 : ℚ) = printedModParamC w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (0 : ℚ) = printedModParamD w₁ w₂ w₃ w₄ ∧
      (1 : ℚ) = modParamE w₀ w₁ w₂ w₃ w₄ w₅ ∧
      (0 : ℚ) = modParamF w₀ w₁ w₂ w₃ w₄ w₅) := by
  refine ⟨fun n => ⟨1, by simp [seqMod_apply]⟩, ?_⟩
  rintro ⟨w₀, w₁, w₂, w₃, w₄, w₅, ha, hb, hc, hd, he, hf⟩
  have hlin := printed_linear_w5 w₀ w₁ w₂ w₃ w₄ w₅
  rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf] at hlin
  have h17 : (17 * w₅ : ℤ) = 11 := by exact_mod_cast (by linarith : (17 * (w₅ : ℚ)) = 11)
  omega

/-- Németh's domino-tiling walk sequence on the `2 × n` board:
`r_n = (4n / 5) F_{n + 1} + ((3n + 3) / 5) F_n + 1/2 + (1/2) (-1)^n`. -/
def nemethSeq (n : ℤ) : ℚ :=
  (4 * (n : ℚ) / 5) * Int.fib (n + 1) + ((3 * (n : ℚ) + 3) / 5) * Int.fib n +
    1 / 2 + 1 / 2 * (-1 : ℚ) ^ n

/-- Defining equation for `nemethSeq`. -/
theorem nemethSeq_def (n : ℤ) :
    nemethSeq n =
      (4 * (n : ℚ) / 5) * Int.fib (n + 1) + ((3 * (n : ℚ) + 3) / 5) * Int.fib n +
        1 / 2 + 1 / 2 * (-1 : ℚ) ^ n :=
  rfl

/-- Evaluation lemma for `nemethSeq`. -/
@[simp, grind =]
theorem nemethSeq_apply (n : ℤ) :
    nemethSeq n =
      (4 * (n : ℚ) / 5) * Int.fib (n + 1) + ((3 * (n : ℚ) + 3) / 5) * Int.fib n +
        1 / 2 + 1 / 2 * (-1 : ℚ) ^ n :=
  rfl

/-- Németh's sequence `r_n` coincides with `w_{n + 1}` for the parameters
`(4/5, -4/5, 3/5, 0, 1/2, -1/2)`. -/
theorem nemethSeq_eq_seqMod_succ (n : ℤ) :
    nemethSeq n = seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) (n + 1) := by
  simp only [nemethSeq_apply, seqMod_apply]
  have hsub : (n + 1 : ℤ) - 1 = n := by omega
  have hpow : (-1 : ℚ) ^ (n + 1) = (-1 : ℚ) ^ n * (-1) := by
    rw [neg_one_zpow_shift]
    norm_num
  rw [hsub, hpow]
  push_cast
  ring

/-- Initial values `(0, 1, 2, 6, 12, 26)` of the shifted Németh sequence
`seqMod (4/5) (-4/5) (3/5) 0 (1/2) (-1/2)`. -/
theorem seqMod_nemeth_initial :
    seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) 0 = 0 ∧
    seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) 1 = 1 ∧
    seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) 2 = 2 ∧
    seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) 3 = 6 ∧
    seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) 4 = 12 ∧
    seqMod (4 / 5) (-4 / 5) (3 / 5) 0 (1 / 2) (-1 / 2) 5 = 26 := by
  simp only [seqMod_apply, Int.reduceSub, fib_eval_neg_one, fib_eval_zero, fib_eval_one,
    fib_eval_two, fib_eval_three, fib_eval_four, fib_eval_five]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Every term of Németh's sequence `nemethSeq n` is an integer. -/
theorem forall_isInt_nemethSeq (n : ℤ) : ∃ m : ℤ, nemethSeq n = m := by
  rw [nemethSeq_eq_seqMod_succ]
  rcases modParams_nemeth with ⟨ha, hb, hc, hd, he, hf⟩
  rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf]
  exact theorem4_repaired_forward 0 1 2 6 12 26 (n + 1)

/-- The sequence of Leonardo numbers (`A001595`), defined by `L₀ = 1`, `L₁ = 1`, and
`L_{n + 2} = L_{n + 1} + L_n + 1`. -/
def leonardo : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => leonardo (n + 1) + leonardo n + 1

/-- Base case `L₀ = 1` for Leonardo numbers. -/
@[simp]
theorem leonardo_zero : leonardo 0 = 1 :=
  rfl

/-- Base case `L₁ = 1` for Leonardo numbers. -/
@[simp]
theorem leonardo_one : leonardo 1 = 1 :=
  rfl

/-- Recurrence relation `L_{n + 2} = L_{n + 1} + L_n + 1` for Leonardo numbers. -/
@[simp]
theorem leonardo_add_two (n : ℕ) : leonardo (n + 2) = leonardo (n + 1) + leonardo n + 1 :=
  rfl

/-- Closed-form Fibonacci expression for Leonardo numbers: `L_n = 2 F_n + 2 F_{n - 1} - 1`. -/
theorem leonardo_eq (n : ℕ) :
    leonardo n = 2 * Int.fib n + 2 * Int.fib (n - 1) - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 =>
    rw [leonardo_add_two, ih1, ih0]
    have h1 : Int.fib ((k + 2 : ℕ) : ℤ) = Int.fib (k : ℤ) + Int.fib ((k + 1 : ℕ) : ℤ) := by
      have hk : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hk, hk1, Int.fib_add_two]
    have h2 : Int.fib (((k + 2 : ℕ) : ℤ) - 1) =
        Int.fib ((k : ℤ) - 1) + Int.fib (((k + 1 : ℕ) : ℤ) - 1) := by
      have hk2 : (((k + 2 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 2 := by omega
      have hk1 : (((k + 1 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 1 := by omega
      rw [hk2, hk1, Int.fib_add_two]
    omega

/-- Representation of Leonardo numbers as a modified Fibonacci sequence with `f = 0`. -/
theorem leonardo_coe_eq_seqMod (n : ℕ) :
    (leonardo n : ℚ) = seqMod 0 2 0 2 (-1) 0 n := by
  rw [leonardo_eq n]
  simp only [seqMod_apply]
  push_cast
  ring

/-- Two-sided rational extension of the Leonardo sequence:
`leonardoZ n = 2 F_n + 2 F_{n - 1} - 1`. -/
def leonardoZ (n : ℤ) : ℚ :=
  2 * Int.fib n + 2 * Int.fib (n - 1) - 1

/-- Defining equation for `leonardoZ`. -/
theorem leonardoZ_def (n : ℤ) :
    leonardoZ n = 2 * Int.fib n + 2 * Int.fib (n - 1) - 1 :=
  rfl

/-- Evaluation lemma for `leonardoZ`. -/
@[simp, grind =]
theorem leonardoZ_apply (n : ℤ) :
    leonardoZ n = 2 * Int.fib n + 2 * Int.fib (n - 1) - 1 :=
  rfl

/-- `leonardoZ` coincides with `seqMod 0 2 0 2 (-1) 0` on all of `ℤ`. -/
theorem leonardoZ_eq_seqMod (n : ℤ) :
    leonardoZ n = seqMod 0 2 0 2 (-1) 0 n := by
  simp only [leonardoZ_apply, seqMod_apply]
  ring

/-- Recurrence relation satisfied by `leonardoZ` across all integers `n : ℤ`. -/
theorem leonardoZ_recurrence (n : ℤ) :
    leonardoZ (n + 2) = leonardoZ (n + 1) + leonardoZ n + 1 := by
  simp only [leonardoZ_apply]
  have h1 : Int.fib (n + 2) = Int.fib n + Int.fib (n + 1) := Int.fib_add_two n
  have h2 : Int.fib (n + 2 - 1) = Int.fib (n - 1) + Int.fib (n + 1 - 1) := by
    have ha : n + 2 - 1 = (n - 1) + 2 := by omega
    have hb : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [ha, hb, Int.fib_add_two]
  rw [h1, h2]
  push_cast
  ring

end Papers.arxiv_2403_15053
