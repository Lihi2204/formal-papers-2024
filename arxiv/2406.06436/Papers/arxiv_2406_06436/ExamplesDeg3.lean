module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "On other two
   representations of the C-recursive integer sequences by terms in modular arithmetic",
   arXiv:2406.06436, https://arxiv.org/abs/2406.06436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06436.LowDegreeDeg3
public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio
public import PaperLib.NumberTheory.Real.SupergoldenRatio

/-!
# Section 9.4 Examples: Degree-3 Sequences with Nonpositive Coefficients

This module formalizes the explicit correction-free remainder–quotient and remainder–remainder
arithmetic term formulas in Section 9.4 of `arXiv:2406.06436` for three classical degree-`3`
C-recursive natural-number sequences satisfying `α₂ ≤ 0` and `α₃ < 0`:

* **Tribonacci numbers** (`tribonacciSeq`, OEIS A000073) with base `b = 2`, bridged to the
  recurrence `tribonacciRec`;
* **Padovan numbers** (`padovanSeq`, OEIS A000931) with base `b = 2`;
* **Narayana's cows sequence** (`narayanaCow`, OEIS A000930) with bases `b = 3` and `b = 2`,
  bridged to the canonical recurrence `LinearRecurrence.narayanaRec`.

## Main declarations

* `tribonacciSeq`, `tribonacciRec`, `isSolution_tribonacciRec_tribonacci`,
  `isHomogRecurrence_tribonacci`, `tribonacci_modDiv_two`, `floor_tribonacci_modDiv_two`,
  `tribonacci_modMod_two`: Tribonacci sequence, bridge to `tribonacciRec`, and base-`2` modular
  representations.
* `padovanSeq`, `isHomogRecurrence_padovanSeq`, `padovan_modDiv_two`,
  `floor_padovan_modDiv_two`, `padovan_modMod_two`: Padovan sequence and modular
  representations.
* `narayanaCow`, `isSolution_narayanaRec_narayanaCow`, `isHomogRecurrence_narayanaCow`,
  `narayana_modDiv_three`, `floor_narayana_modDiv_three`, `narayana_modMod_two`: Narayana's
  cows sequence, bridge to `LinearRecurrence.narayanaRec`, and modular representations.

## Source correspondence

* Section 9.4 (`arXiv:2406.06436`): all declarations in this module.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

section Helpers

private lemma threeStepInduction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hmore : ∀ n : ℕ, P n → P (n + 1) → P (n + 2) → P (n + 3)) (n : ℕ) : P n := by
  have h : ∀ m : ℕ, P m ∧ P (m + 1) ∧ P (m + 2) := by
    intro m
    induction m with
    | zero => exact ⟨h0, h1, h2⟩
    | succ m ih => exact ⟨ih.2.1, ih.2.2, hmore m ih.1 ih.2.1 ih.2.2⟩
  exact (h n).1

private lemma pow_two_mul_int (b : ℤ) (n : ℕ) : (b ^ n) ^ 2 = b ^ (2 * n) := by
  rw [← pow_mul, mul_comm n 2]

private lemma pow_three_mul_int (b : ℤ) (n : ℕ) : (b ^ n) ^ 3 = b ^ (3 * n) := by
  rw [← pow_mul, mul_comm n 3]

private lemma pow_sq_int (b : ℤ) (n : ℕ) : (b ^ n) ^ n = b ^ (n ^ 2) := by
  rw [← pow_mul, sq]

private lemma pow_mul_succ_int (b : ℤ) (n : ℕ) : (b ^ n) ^ (n + 1) = b ^ (n * (n + 1)) := by
  rw [← pow_mul]

private lemma deg3_two_modDiv_bounds_of_le {s : ℕ → ℕ} (hs : ∀ k : ℕ, s k ≤ 2 ^ (k - 2))
    (α₁ α₂ : ℤ) (hα₁ : -1 ≤ α₁) (hα₂_lo : -1 ≤ α₂) {n : ℕ} (hn : 3 ≤ n) :
    (((-α₂) * (s (n - 1) : ℤ) + (1 : ℤ) * (s (n - 2) : ℤ)) * (2 : ℤ) ^ n +
        (1 : ℤ) * (s (n - 1) : ℤ) < ((2 : ℤ) ^ n) ^ 2) ∧
      ((s n : ℤ) * ((2 : ℤ) ^ n) ^ 2 +
          ((-α₂) * (s (n - 1) : ℤ) + (1 : ℤ) * (s (n - 2) : ℤ)) * (2 : ℤ) ^ n +
          (1 : ℤ) * (s (n - 1) : ℤ) <
        ((2 : ℤ) ^ n) ^ 3 + α₁ * ((2 : ℤ) ^ n) ^ 2 + α₂ * (2 : ℤ) ^ n + (-1)) := by
  set t : ℤ := (2 : ℤ) ^ (n - 3)
  have ht_pos : 1 ≤ t := one_le_pow₀ (by omega)
  have ht12 : t ≤ t ^ 2 := by nlinarith
  have ht23 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have hx : (2 : ℤ) ^ n = 8 * t := by
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  have hsn : (s n : ℤ) ≤ 2 * t := by
    have h : s n ≤ 2 * 2 ^ (n - 3) := by
      refine (hs n).trans_eq ?_
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    change (s n : ℤ) ≤ 2 * (2 : ℤ) ^ (n - 3)
    exact_mod_cast h
  have hsn1 : (s (n - 1) : ℤ) ≤ t := by
    have h : s (n - 1) ≤ 2 ^ (n - 3) := by
      simpa [show n - 1 - 2 = n - 3 by omega] using hs (n - 1)
    change (s (n - 1) : ℤ) ≤ (2 : ℤ) ^ (n - 3)
    exact_mod_cast h
  have hsn2 : (s (n - 2) : ℤ) ≤ t := by
    have h : s (n - 2) ≤ 2 ^ (n - 3) :=
      (hs (n - 2)).trans (Nat.pow_le_pow_right (by omega) (by omega))
    change (s (n - 2) : ℤ) ≤ (2 : ℤ) ^ (n - 3)
    exact_mod_cast h
  have hα₂s : (-α₂) * (s (n - 1) : ℤ) ≤ t := by nlinarith
  rw [hx]
  have hα₁x : (-1 : ℤ) * (8 * t) ^ 2 ≤ α₁ * (8 * t) ^ 2 :=
    mul_le_mul_of_nonneg_right hα₁ (by positivity)
  have hα₂x : (-1 : ℤ) * (8 * t) ≤ α₂ * (8 * t) :=
    mul_le_mul_of_nonneg_right hα₂_lo (by positivity)
  have h1 : ((-α₂) * (s (n - 1) : ℤ) + (1 : ℤ) * (s (n - 2) : ℤ)) * (8 * t) ≤
      (t + t) * (8 * t) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (s n : ℤ) * (8 * t) ^ 2 ≤ (2 * t) * (8 * t) ^ 2 :=
    mul_le_mul_of_nonneg_right hsn (by positivity)
  refine ⟨by linarith, by linarith⟩

private lemma deg3_two_modMod_bounds_of_le {s : ℕ → ℕ} (hs : ∀ k : ℕ, s k ≤ 2 ^ (k - 2))
    (α₁ α₂ : ℤ) (hα₁ : -1 ≤ α₁) (hα₂_lo : -1 ≤ α₂) {n : ℕ} (hn : 2 ≤ n) :
    ((1 : ℤ) * (s n : ℤ) < (2 : ℤ) ^ n) ∧
      ((1 : ℤ) * (s n : ℤ) +
          ((-α₂) * (s n : ℤ) + (1 : ℤ) * (s (n - 1) : ℤ)) * (2 : ℤ) ^ n +
          (s (n + 1) : ℤ) * ((2 : ℤ) ^ n) ^ 2 <
        ((2 : ℤ) ^ n) ^ 3 + α₁ * ((2 : ℤ) ^ n) ^ 2 + α₂ * (2 : ℤ) ^ n + (-1)) := by
  set t : ℤ := (2 : ℤ) ^ (n - 2)
  have ht_pos : 1 ≤ t := one_le_pow₀ (by omega)
  have ht12 : t ≤ t ^ 2 := by nlinarith
  have ht23 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have hx : (2 : ℤ) ^ n = 4 * t := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    ring
  have hsn : (s n : ℤ) ≤ t := by
    change (s n : ℤ) ≤ (2 : ℤ) ^ (n - 2)
    exact_mod_cast hs n
  have hsn1 : (s (n - 1) : ℤ) ≤ t := by
    have h : s (n - 1) ≤ 2 ^ (n - 2) :=
      (hs (n - 1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
    change (s (n - 1) : ℤ) ≤ (2 : ℤ) ^ (n - 2)
    exact_mod_cast h
  have hssucc : (s (n + 1) : ℤ) ≤ 2 * t := by
    have h : s (n + 1) ≤ 2 * 2 ^ (n - 2) := by
      refine (hs (n + 1)).trans_eq ?_
      conv_lhs => rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']
    change (s (n + 1) : ℤ) ≤ 2 * (2 : ℤ) ^ (n - 2)
    exact_mod_cast h
  have hα₂s : (-α₂) * (s n : ℤ) ≤ t := by nlinarith
  rw [hx]
  have hα₁x : (-1 : ℤ) * (4 * t) ^ 2 ≤ α₁ * (4 * t) ^ 2 :=
    mul_le_mul_of_nonneg_right hα₁ (by positivity)
  have hα₂x : (-1 : ℤ) * (4 * t) ≤ α₂ * (4 * t) :=
    mul_le_mul_of_nonneg_right hα₂_lo (by positivity)
  have h1 : ((-α₂) * (s n : ℤ) + (1 : ℤ) * (s (n - 1) : ℤ)) * (4 * t) ≤ (t + t) * (4 * t) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (s (n + 1) : ℤ) * (4 * t) ^ 2 ≤ (2 * t) * (4 * t) ^ 2 :=
    mul_le_mul_of_nonneg_right hssucc (by positivity)
  refine ⟨by linarith, by linarith⟩

end Helpers

section Tribonacci

/-- The Tribonacci sequence (`OEIS A000073`): `s 0 = 0`, `s 1 = 0`, `s 2 = 1`, and
`s (n + 3) = s n + s (n + 1) + s (n + 2)` for all `n : ℕ`. -/
def tribonacciSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => tribonacciSeq n + tribonacciSeq (n + 1) + tribonacciSeq (n + 2)

/-- Initial value `tribonacciSeq 0 = 0`. -/
@[simp, grind =]
theorem tribonacciSeq_zero : tribonacciSeq 0 = 0 := rfl

/-- Initial value `tribonacciSeq 1 = 0`. -/
@[simp, grind =]
theorem tribonacciSeq_one : tribonacciSeq 1 = 0 := rfl

/-- Initial value `tribonacciSeq 2 = 1`. -/
@[simp, grind =]
theorem tribonacciSeq_two : tribonacciSeq 2 = 1 := rfl

/-- Recurrence relation
`tribonacciSeq (n + 3) = tribonacciSeq n + tribonacciSeq (n + 1) + tribonacciSeq (n + 2)`. -/
@[simp, grind =]
theorem tribonacciSeq_add_three (n : ℕ) :
    tribonacciSeq (n + 3) =
      tribonacciSeq n + tribonacciSeq (n + 1) + tribonacciSeq (n + 2) :=
  rfl

/-- The Tribonacci linear recurrence `s (n + 3) = s n + s (n + 1) + s (n + 2)` over a
commutative semiring `R`. -/
def tribonacciRec (R : Type*) [CommSemiring R] : LinearRecurrence R :=
  ⟨3, fun _ ↦ 1⟩

/-- `tribonacciSeq` solves `tribonacciRec ℤ`. -/
theorem isSolution_tribonacciRec_tribonacci :
    (tribonacciRec ℤ).IsSolution (fun n ↦ (tribonacciSeq n : ℤ)) := by
  intro n
  change (tribonacciSeq (n + 3) : ℤ) =
    ∑ i : Fin 3, (1 : ℤ) * (tribonacciSeq (n + (i : ℕ)) : ℤ)
  rw [Fin.sum_univ_three, tribonacciSeq_add_three]
  push_cast
  simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two, one_mul]

/-- `tribonacciSeq` satisfies `IsHomogRecurrence 3 ![-1, -1, -1]`. -/
theorem isHomogRecurrence_tribonacci :
    IsHomogRecurrence 3 ![-1, -1, -1] (fun n ↦ (tribonacciSeq n : ℤ)) := by
  rw [isHomogRecurrence_three_iff]
  intro n
  rw [tribonacciSeq_add_three]
  push_cast
  ring

private lemma tribonacci_le_two_pow_sub_two (n : ℕ) : tribonacciSeq n ≤ 2 ^ (n - 2) := by
  induction n using threeStepInduction with
  | h0 => simp [tribonacciSeq_zero]
  | h1 => simp [tribonacciSeq_one]
  | h2 => simp [tribonacciSeq_two]
  | hmore n ih0 ih1 ih2 =>
    rw [tribonacciSeq_add_three]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [tribonacciSeq_zero, tribonacciSeq_one, tribonacciSeq_two]
    · have h0 : tribonacciSeq n ≤ 2 ^ (n - 1) :=
        ih0.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hsub1 : n + 1 - 2 = n - 1 := by omega
      have hsub2 : n + 2 - 2 = n := by omega
      have hsub3 : n + 3 - 2 = n + 1 := by omega
      rw [hsub1] at ih1
      rw [hsub2] at ih2
      rw [hsub3]
      have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        ring
      calc
        tribonacciSeq n + tribonacciSeq (n + 1) + tribonacciSeq (n + 2)
          ≤ 2 ^ (n - 1) + 2 ^ (n - 1) + 2 ^ n := by omega
        _ = 2 ^ n + 2 ^ n := by rw [hpow]
        _ = 2 ^ (n + 1) := by ring

/-- Remainder–quotient representation for the Tribonacci numbers with base `2`: for all `n ≥ 1`,
`tribonacciSeq n = (2 ^ (n ^ 2) % (2 ^ (3 * n) - 2 ^ (2 * n) - 2 ^ n - 1)) / 2 ^ (2 * n)`. -/
theorem tribonacci_modDiv_two {n : ℕ} (hn : 1 ≤ n) :
    (tribonacciSeq n : ℤ) =
      ((2 : ℤ) ^ (n ^ 2) % ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1)) /
        (2 : ℤ) ^ (2 * n) := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · simp only [tribonacciSeq_one]; norm_num
    · simp only [tribonacciSeq_two]; norm_num
  · obtain ⟨hrx, hMB⟩ :=
      deg3_two_modDiv_bounds_of_le tribonacci_le_two_pow_sub_two (-1) (-1) (by decide)
        (by decide) hn3
    have hx : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    have h := deg3_modDiv_of_nonpos_neg_bounds (by decide : (-1 : ℤ) ≤ 0)
      (by decide : (-1 : ℤ) < 0) isHomogRecurrence_tribonacci hn3 ((2 : ℤ) ^ n) hx
      (by simpa using hrx) (by simpa using hMB)
    have hnum : ((2 : ℤ) ^ n) ^ n * ((tribonacciSeq 0 : ℤ) * ((2 : ℤ) ^ n) ^ 2 +
        (-1 * (tribonacciSeq 0 : ℤ) + (tribonacciSeq 1 : ℤ)) * (2 : ℤ) ^ n +
        (-1 * (tribonacciSeq 0 : ℤ) + -1 * (tribonacciSeq 1 : ℤ) + (tribonacciSeq 2 : ℤ))) =
        (2 : ℤ) ^ (n ^ 2) := by
      simp only [tribonacciSeq_zero, tribonacciSeq_one, tribonacciSeq_two, Nat.cast_zero,
        Nat.cast_one]
      rw [pow_sq_int]
      ring
    have hden : ((2 : ℤ) ^ n) ^ 3 + (-1) * ((2 : ℤ) ^ n) ^ 2 + (-1) * (2 : ℤ) ^ n + (-1) =
        (2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1 := by
      rw [pow_three_mul_int, pow_two_mul_int]
      ring
    have hpow2 : ((2 : ℤ) ^ n) ^ 2 = (2 : ℤ) ^ (2 * n) := pow_two_mul_int 2 n
    rw [hnum, hden, hpow2] at h
    exact h.symm

/-- Real-floor form of `tribonacci_modDiv_two`. -/
theorem floor_tribonacci_modDiv_two {n : ℕ} (hn : 1 ≤ n) :
    (tribonacciSeq n : ℤ) =
      ⌊((((2 : ℤ) ^ (n ^ 2) % ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1)) :
          ℤ) : ℝ) / ((2 : ℝ) ^ (2 * n))⌋ := by
  have h2 : ((2 : ℝ) ^ (2 * n)) = (((2 : ℤ) ^ (2 * n) : ℤ) : ℝ) := by push_cast; rfl
  rw [tribonacci_modDiv_two hn, h2, Int.floor_div_cast_of_nonneg (by positivity),
    Int.floor_intCast]

/-- Remainder–remainder representation for the Tribonacci numbers with base `2`: for all `n ≥ 1`,
`tribonacciSeq n =
  (2 ^ (n ^ 2 + n) % (2 ^ (3 * n) - 2 ^ (2 * n) - 2 ^ n - 1)) % 2 ^ n`. -/
theorem tribonacci_modMod_two {n : ℕ} (hn : 1 ≤ n) :
    (tribonacciSeq n : ℤ) =
      ((2 : ℤ) ^ (n ^ 2 + n) % ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1)) %
        (2 : ℤ) ^ n := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    simp only [tribonacciSeq_one]; norm_num
  · obtain ⟨hx, hMB⟩ :=
      deg3_two_modMod_bounds_of_le tribonacci_le_two_pow_sub_two (-1) (-1) (by decide)
        (by decide) hn2
    have h := deg3_modMod_of_nonpos_neg_bounds (by decide : (-1 : ℤ) ≤ 0)
      (by decide : (-1 : ℤ) < 0) isHomogRecurrence_tribonacci hn2 ((2 : ℤ) ^ n)
      (by simpa using hx) (by simpa using hMB)
    have hnum : ((2 : ℤ) ^ n) ^ (n + 1) * ((tribonacciSeq 0 : ℤ) * ((2 : ℤ) ^ n) ^ 2 +
        (-1 * (tribonacciSeq 0 : ℤ) + (tribonacciSeq 1 : ℤ)) * (2 : ℤ) ^ n +
        (-1 * (tribonacciSeq 0 : ℤ) + -1 * (tribonacciSeq 1 : ℤ) + (tribonacciSeq 2 : ℤ))) =
        (2 : ℤ) ^ (n ^ 2 + n) := by
      simp only [tribonacciSeq_zero, tribonacciSeq_one, tribonacciSeq_two, Nat.cast_zero,
        Nat.cast_one]
      rw [pow_mul_succ_int, show n * (n + 1) = n ^ 2 + n by ring]
      ring
    have hden : ((2 : ℤ) ^ n) ^ 3 + (-1) * ((2 : ℤ) ^ n) ^ 2 + (-1) * (2 : ℤ) ^ n + (-1) =
        (2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1 := by
      rw [pow_three_mul_int, pow_two_mul_int]
      ring
    rw [hnum, hden] at h
    simpa using h.symm

end Tribonacci

section Padovan

/-- The Padovan sequence (`OEIS A000931`): `s 0 = 1`, `s 1 = 0`, `s 2 = 0`, and
`s (n + 3) = s (n + 1) + s n` for all `n : ℕ`. -/
def padovanSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => padovanSeq (n + 1) + padovanSeq n

/-- Recursive defining equation for `padovanSeq`. -/
theorem padovanSeq_def (n : ℕ) :
    padovanSeq n = match n with
      | 0 => 1
      | 1 => 0
      | 2 => 0
      | k + 3 => padovanSeq (k + 1) + padovanSeq k := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n <;> rfl

/-- Initial value `padovanSeq 0 = 1`. -/
@[simp, grind =]
theorem padovanSeq_zero : padovanSeq 0 = 1 := by rfl

/-- Initial value `padovanSeq 1 = 0`. -/
@[simp, grind =]
theorem padovanSeq_one : padovanSeq 1 = 0 := by rfl

/-- Initial value `padovanSeq 2 = 0`. -/
@[simp, grind =]
theorem padovanSeq_two : padovanSeq 2 = 0 := by rfl

/-- Recurrence relation `padovanSeq (n + 3) = padovanSeq (n + 1) + padovanSeq n`. -/
@[simp, grind =]
theorem padovanSeq_add_three (n : ℕ) :
    padovanSeq (n + 3) = padovanSeq (n + 1) + padovanSeq n := by rfl

/-- The Padovan sequence satisfies `IsHomogRecurrence 3 ![0, -1, -1]`. -/
theorem isHomogRecurrence_padovanSeq :
    IsHomogRecurrence 3 ![0, -1, -1] (fun n ↦ (padovanSeq n : ℤ)) := by
  rw [isHomogRecurrence_three_iff]
  intro n
  rw [padovanSeq_add_three]
  push_cast
  ring

private lemma padovanSeq_le_two_pow_sub_two (n : ℕ) : padovanSeq n ≤ 2 ^ (n - 2) := by
  induction n using threeStepInduction with
  | h0 => simp
  | h1 => simp
  | h2 => simp
  | hmore n ih0 ih1 _ =>
    rw [padovanSeq_add_three]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h0 : padovanSeq n ≤ 2 ^ (n - 1) :=
        ih0.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hsub1 : n + 1 - 2 = n - 1 := by omega
      have hsub3 : n + 3 - 2 = n + 1 := by omega
      rw [hsub1] at ih1
      rw [hsub3]
      have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        ring
      have hpow_le : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        padovanSeq (n + 1) + padovanSeq n ≤ 2 ^ (n - 1) + 2 ^ (n - 1) := by omega
        _ = 2 ^ n := hpow
        _ ≤ 2 ^ (n + 1) := hpow_le

/-- Remainder–quotient representation for the Padovan numbers with base `2`: for all `n ≥ 1`,
`padovanSeq n = ((2 ^ (n ^ 2 + 2 * n) - 2 ^ (n ^ 2)) % (2 ^ (3 * n) - 2 ^ n - 1)) / 2 ^ (2 * n)`.
-/
theorem padovan_modDiv_two {n : ℕ} (hn : 1 ≤ n) :
    (padovanSeq n : ℤ) =
      (((2 : ℤ) ^ (n ^ 2 + 2 * n) - (2 : ℤ) ^ (n ^ 2)) %
        ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ n - 1)) / (2 : ℤ) ^ (2 * n) := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · simp only [padovanSeq_one]; norm_num
    · simp only [padovanSeq_two]; norm_num
  · obtain ⟨hrx, hMB⟩ :=
      deg3_two_modDiv_bounds_of_le padovanSeq_le_two_pow_sub_two 0 (-1) (by decide)
        (by decide) hn3
    have hx : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    have h := deg3_modDiv_of_nonpos_neg_bounds (by decide : (-1 : ℤ) ≤ 0)
      (by decide : (-1 : ℤ) < 0) isHomogRecurrence_padovanSeq hn3 ((2 : ℤ) ^ n) hx
      (by simpa using hrx) (by simpa using hMB)
    have hnum : ((2 : ℤ) ^ n) ^ n * ((padovanSeq 0 : ℤ) * ((2 : ℤ) ^ n) ^ 2 +
        ((0 : ℤ) * (padovanSeq 0 : ℤ) + (padovanSeq 1 : ℤ)) * (2 : ℤ) ^ n +
        (-1 * (padovanSeq 0 : ℤ) + (0 : ℤ) * (padovanSeq 1 : ℤ) + (padovanSeq 2 : ℤ))) =
        (2 : ℤ) ^ (n ^ 2 + 2 * n) - (2 : ℤ) ^ (n ^ 2) := by
      rw [padovanSeq_zero, padovanSeq_one, padovanSeq_two, pow_sq_int, pow_two_mul_int, pow_add]
      ring
    have hden : ((2 : ℤ) ^ n) ^ 3 + (0 : ℤ) * ((2 : ℤ) ^ n) ^ 2 + (-1) * (2 : ℤ) ^ n + (-1) =
        (2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ n - 1 := by
      rw [pow_three_mul_int]
      ring
    have hpow2 : ((2 : ℤ) ^ n) ^ 2 = (2 : ℤ) ^ (2 * n) := pow_two_mul_int 2 n
    rw [hnum, hden, hpow2] at h
    exact h.symm

/-- Real-floor form of `padovan_modDiv_two`. -/
theorem floor_padovan_modDiv_two {n : ℕ} (hn : 1 ≤ n) :
    (padovanSeq n : ℤ) =
      ⌊(((((2 : ℤ) ^ (n ^ 2 + 2 * n) - (2 : ℤ) ^ (n ^ 2)) %
          ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ n - 1)) : ℤ) : ℝ) / ((2 : ℝ) ^ (2 * n))⌋ := by
  have h2 : ((2 : ℝ) ^ (2 * n)) = (((2 : ℤ) ^ (2 * n) : ℤ) : ℝ) := by push_cast; rfl
  rw [padovan_modDiv_two hn, h2, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

/-- Remainder–remainder representation for the Padovan numbers with base `2`: for all `n ≥ 1`,
`padovanSeq n = ((2 ^ (n ^ 2 + 3 * n) - 2 ^ (n ^ 2 + n)) % (2 ^ (3 * n) - 2 ^ n - 1)) % 2 ^ n`.
-/
theorem padovan_modMod_two {n : ℕ} (hn : 1 ≤ n) :
    (padovanSeq n : ℤ) =
      (((2 : ℤ) ^ (n ^ 2 + 3 * n) - (2 : ℤ) ^ (n ^ 2 + n)) %
        ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ n - 1)) % (2 : ℤ) ^ n := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    simp only [padovanSeq_one]; norm_num
  · obtain ⟨hx, hMB⟩ :=
      deg3_two_modMod_bounds_of_le padovanSeq_le_two_pow_sub_two 0 (-1) (by decide)
        (by decide) hn2
    have h := deg3_modMod_of_nonpos_neg_bounds (by decide : (-1 : ℤ) ≤ 0)
      (by decide : (-1 : ℤ) < 0) isHomogRecurrence_padovanSeq hn2 ((2 : ℤ) ^ n)
      (by simpa using hx) (by simpa using hMB)
    have hnum : ((2 : ℤ) ^ n) ^ (n + 1) * ((padovanSeq 0 : ℤ) * ((2 : ℤ) ^ n) ^ 2 +
        ((0 : ℤ) * (padovanSeq 0 : ℤ) + (padovanSeq 1 : ℤ)) * (2 : ℤ) ^ n +
        (-1 * (padovanSeq 0 : ℤ) + (0 : ℤ) * (padovanSeq 1 : ℤ) + (padovanSeq 2 : ℤ))) =
        (2 : ℤ) ^ (n ^ 2 + 3 * n) - (2 : ℤ) ^ (n ^ 2 + n) := by
      rw [padovanSeq_zero, padovanSeq_one, padovanSeq_two, pow_mul_succ_int, pow_two_mul_int]
      have h1 : n ^ 2 + 3 * n = n * (n + 1) + 2 * n := by ring
      have h2 : n ^ 2 + n = n * (n + 1) := by ring
      rw [h1, h2, pow_add]
      ring
    have hden : ((2 : ℤ) ^ n) ^ 3 + (0 : ℤ) * ((2 : ℤ) ^ n) ^ 2 + (-1) * (2 : ℤ) ^ n + (-1) =
        (2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ n - 1 := by
      rw [pow_three_mul_int]
      ring
    rw [hnum, hden] at h
    simpa using h.symm

end Padovan

section NarayanaCows

/-- Narayana's cows sequence (`OEIS A000930`): `s 0 = 1`, `s 1 = 1`, `s 2 = 1`, and
`s (n + 3) = s (n + 2) + s n` for all `n : ℕ`. -/
def narayanaCow : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => narayanaCow (n + 2) + narayanaCow n

/-- Recursive defining equation for `narayanaCow`. -/
theorem narayanaCow_def (n : ℕ) :
    narayanaCow n = match n with
      | 0 => 1
      | 1 => 1
      | 2 => 1
      | k + 3 => narayanaCow (k + 2) + narayanaCow k := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n <;> rfl

/-- Initial value `narayanaCow 0 = 1`. -/
@[simp, grind =]
theorem narayanaCow_zero : narayanaCow 0 = 1 := by rfl

/-- Initial value `narayanaCow 1 = 1`. -/
@[simp, grind =]
theorem narayanaCow_one : narayanaCow 1 = 1 := by rfl

/-- Initial value `narayanaCow 2 = 1`. -/
@[simp, grind =]
theorem narayanaCow_two : narayanaCow 2 = 1 := by rfl

/-- Recurrence relation `narayanaCow (n + 3) = narayanaCow (n + 2) + narayanaCow n`. -/
@[simp, grind =]
theorem narayanaCow_add_three (n : ℕ) :
    narayanaCow (n + 3) = narayanaCow (n + 2) + narayanaCow n := by rfl

/-- Narayana's cows sequence solves the canonical `LinearRecurrence.narayanaRec ℤ`. -/
theorem isSolution_narayanaRec_narayanaCow :
    (LinearRecurrence.narayanaRec ℤ).IsSolution (fun n ↦ (narayanaCow n : ℤ)) := by
  rw [LinearRecurrence.isSolution_narayanaRec_iff]
  intro n
  rw [narayanaCow_add_three]
  push_cast
  rfl

/-- Narayana's cows sequence satisfies `IsHomogRecurrence 3 ![-1, 0, -1]`. -/
theorem isHomogRecurrence_narayanaCow :
    IsHomogRecurrence 3 ![-1, 0, -1] (fun n ↦ (narayanaCow n : ℤ)) := by
  rw [isHomogRecurrence_three_iff]
  intro n
  rw [narayanaCow_add_three]
  push_cast
  ring

private lemma narayanaCow_le_two_pow_sub_two_all (n : ℕ) : narayanaCow n ≤ 2 ^ (n - 2) := by
  induction n using threeStepInduction with
  | h0 => simp
  | h1 => simp
  | h2 => simp
  | hmore n ih0 _ ih2 =>
    rw [narayanaCow_add_three]
    have h0 : narayanaCow n ≤ 2 ^ n := ih0.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hsub2 : n + 2 - 2 = n := by omega
    have hsub3 : n + 3 - 2 = n + 1 := by omega
    rw [hsub2] at ih2
    rw [hsub3]
    calc
      narayanaCow (n + 2) + narayanaCow n ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

private lemma narayanaCow_le_two_pow_sub_two {n : ℕ} (_hn : 2 ≤ n) :
    narayanaCow n ≤ 2 ^ (n - 2) :=
  narayanaCow_le_two_pow_sub_two_all n

private lemma narayana_three_modDiv_bounds {n : ℕ} (hn : 3 ≤ n) :
    (narayanaCow (n - 2) : ℤ) * (3 : ℤ) ^ n + (narayanaCow (n - 1) : ℤ) < ((3 : ℤ) ^ n) ^ 2 ∧
      (narayanaCow n : ℤ) * ((3 : ℤ) ^ n) ^ 2 +
          (narayanaCow (n - 2) : ℤ) * (3 : ℤ) ^ n + (narayanaCow (n - 1) : ℤ) <
        ((3 : ℤ) ^ n) ^ 3 + (-1) * ((3 : ℤ) ^ n) ^ 2 + (0 : ℤ) * (3 : ℤ) ^ n + (-1) := by
  set t : ℤ := (3 : ℤ) ^ (n - 3)
  have ht_pos : 1 ≤ t := one_le_pow₀ (by omega)
  have ht12 : t ≤ t ^ 2 := by nlinarith
  have ht23 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have hx : (3 : ℤ) ^ n = 27 * t := by
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  have hsn : (narayanaCow n : ℤ) ≤ 3 * t := by
    have h : narayanaCow n ≤ 3 * 3 ^ (n - 3) := by
      refine (narayanaCow_le_two_pow_sub_two (by omega)).trans ?_
      refine (Nat.pow_le_pow_left (by omega : 2 ≤ 3) (n - 2)).trans_eq ?_
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    change (narayanaCow n : ℤ) ≤ 3 * (3 : ℤ) ^ (n - 3)
    exact_mod_cast h
  have hsn1 : (narayanaCow (n - 1) : ℤ) ≤ t := by
    have h : narayanaCow (n - 1) ≤ 3 ^ (n - 3) := by
      refine (narayanaCow_le_two_pow_sub_two (by omega)).trans ?_
      simpa [show n - 1 - 2 = n - 3 by omega] using Nat.pow_le_pow_left (by omega : 2 ≤ 3) (n - 3)
    change (narayanaCow (n - 1) : ℤ) ≤ (3 : ℤ) ^ (n - 3)
    exact_mod_cast h
  have hsn2 : (narayanaCow (n - 2) : ℤ) ≤ t := by
    have h : narayanaCow (n - 2) ≤ 3 ^ (n - 3) :=
      (narayanaCow_le_two_pow_sub_two_all (n - 2)).trans
        ((Nat.pow_le_pow_left (by omega : 2 ≤ 3) (n - 2 - 2)).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
    change (narayanaCow (n - 2) : ℤ) ≤ (3 : ℤ) ^ (n - 3)
    exact_mod_cast h
  rw [hx]
  refine ⟨?_, ?_⟩
  · have h1 : (narayanaCow (n - 2) : ℤ) * (27 * t) ≤ t * (27 * t) :=
      mul_le_mul_of_nonneg_right hsn2 (by positivity)
    linarith
  · have h1 : (narayanaCow n : ℤ) * (27 * t) ^ 2 ≤ (3 * t) * (27 * t) ^ 2 :=
      mul_le_mul_of_nonneg_right hsn (by positivity)
    have h2 : (narayanaCow (n - 2) : ℤ) * (27 * t) ≤ t * (27 * t) :=
      mul_le_mul_of_nonneg_right hsn2 (by positivity)
    linarith

/-- Remainder–quotient representation for Narayana's cows sequence with base `3`: for all
`n ≥ 1`, `narayanaCow n = (3 ^ (n ^ 2 + 2 * n) % (3 ^ (3 * n) - 3 ^ (2 * n) - 1)) / 3 ^ (2 * n)`.
-/
theorem narayana_modDiv_three {n : ℕ} (hn : 1 ≤ n) :
    (narayanaCow n : ℤ) =
      ((3 : ℤ) ^ (n ^ 2 + 2 * n) % ((3 : ℤ) ^ (3 * n) - (3 : ℤ) ^ (2 * n) - 1)) /
        (3 : ℤ) ^ (2 * n) := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · simp only [narayanaCow_one]; norm_num
    · simp only [narayanaCow_two]; norm_num
  · obtain ⟨hrx, hMB⟩ := narayana_three_modDiv_bounds hn3
    have hx : (0 : ℤ) < (3 : ℤ) ^ n := by positivity
    have h := deg3_modDiv_of_nonpos_neg_bounds (by decide : (0 : ℤ) ≤ 0)
      (by decide : (-1 : ℤ) < 0) isHomogRecurrence_narayanaCow hn3 ((3 : ℤ) ^ n) hx
      (by simpa using hrx) (by simpa using hMB)
    have hnum : ((3 : ℤ) ^ n) ^ n * ((narayanaCow 0 : ℤ) * ((3 : ℤ) ^ n) ^ 2 +
        (-1 * (narayanaCow 0 : ℤ) + (narayanaCow 1 : ℤ)) * (3 : ℤ) ^ n +
        ((0 : ℤ) * (narayanaCow 0 : ℤ) + -1 * (narayanaCow 1 : ℤ) + (narayanaCow 2 : ℤ))) =
        (3 : ℤ) ^ (n ^ 2 + 2 * n) := by
      simp [pow_sq_int, pow_two_mul_int, ← pow_add]
    have hden : ((3 : ℤ) ^ n) ^ 3 + (-1) * ((3 : ℤ) ^ n) ^ 2 + (0 : ℤ) * (3 : ℤ) ^ n + (-1) =
        (3 : ℤ) ^ (3 * n) - (3 : ℤ) ^ (2 * n) - 1 := by
      rw [pow_three_mul_int, pow_two_mul_int]
      ring
    have hpow2 : ((3 : ℤ) ^ n) ^ 2 = (3 : ℤ) ^ (2 * n) := pow_two_mul_int 3 n
    rw [hnum, hden, hpow2] at h
    exact h.symm

/-- Real-floor form of `narayana_modDiv_three`. -/
theorem floor_narayana_modDiv_three {n : ℕ} (hn : 1 ≤ n) :
    (narayanaCow n : ℤ) =
      ⌊((((3 : ℤ) ^ (n ^ 2 + 2 * n) % ((3 : ℤ) ^ (3 * n) - (3 : ℤ) ^ (2 * n) - 1)) : ℤ) : ℝ) /
        ((3 : ℝ) ^ (2 * n))⌋ := by
  have h3 : ((3 : ℝ) ^ (2 * n)) = (((3 : ℤ) ^ (2 * n) : ℤ) : ℝ) := by push_cast; rfl
  rw [narayana_modDiv_three hn, h3, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

/-- Remainder–remainder representation for Narayana's cows sequence with base `2`: for all `n ≥ 1`,
`narayanaCow n = (2 ^ (n ^ 2 + 3 * n) % (2 ^ (3 * n) - 2 ^ (2 * n) - 1)) % 2 ^ n`. -/
theorem narayana_modMod_two {n : ℕ} (hn : 1 ≤ n) :
    (narayanaCow n : ℤ) =
      ((2 : ℤ) ^ (n ^ 2 + 3 * n) % ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - 1)) %
        (2 : ℤ) ^ n := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    simp only [narayanaCow_one]; norm_num
  · obtain ⟨hx, hMB⟩ :=
      deg3_two_modMod_bounds_of_le narayanaCow_le_two_pow_sub_two_all (-1) 0 (by decide)
        (by decide) hn2
    have h := deg3_modMod_of_nonpos_neg_bounds (by decide : (0 : ℤ) ≤ 0)
      (by decide : (-1 : ℤ) < 0) isHomogRecurrence_narayanaCow hn2 ((2 : ℤ) ^ n)
      (by simpa using hx) (by simpa using hMB)
    have hnum : ((2 : ℤ) ^ n) ^ (n + 1) * ((narayanaCow 0 : ℤ) * ((2 : ℤ) ^ n) ^ 2 +
        (-1 * (narayanaCow 0 : ℤ) + (narayanaCow 1 : ℤ)) * (2 : ℤ) ^ n +
        ((0 : ℤ) * (narayanaCow 0 : ℤ) + -1 * (narayanaCow 1 : ℤ) + (narayanaCow 2 : ℤ))) =
        (2 : ℤ) ^ (n ^ 2 + 3 * n) := by
      simp [pow_mul_succ_int, pow_two_mul_int, ← pow_add,
        show n * (n + 1) + 2 * n = n ^ 2 + 3 * n by ring]
    have hden : ((2 : ℤ) ^ n) ^ 3 + (-1) * ((2 : ℤ) ^ n) ^ 2 + (0 : ℤ) * (2 : ℤ) ^ n + (-1) =
        (2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - 1 := by
      rw [pow_three_mul_int, pow_two_mul_int]
      ring
    rw [hnum, hden] at h
    simpa using h.symm

end NarayanaCows

end Papers.arxiv_2406_06436

end
