module

/- Source paper attribution (adapted work):
Title: On other two representations of the C-recursive integer sequences by terms in modular
arithmetic
Authors: Mihai Prunescu
Source: arXiv:2406.06436, https://arxiv.org/abs/2406.06436
Copyright: Copyright (c) 2024 Mihai Prunescu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2406_06436.LowDegreeDeg2
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Section 9.1 Examples: Degree-2 Sequences with Negative Free Coefficient

This module formalizes the explicit remainder–quotient and remainder–remainder arithmetic term
formulas in Section 9.1 of `arXiv:2406.06436` for classical degree-`2` sequences with positive
terms and negative trailing recurrence coefficient (`α₂ < 0`):

* **Fibonacci numbers** (`Nat.fib`, OEIS A000045) with `b = 3` and the `b = 2` shifted identity;
* **Lucas numbers** (`Nat.lucas` and `LinearRecurrence.lucasV 1 (-1)`, OEIS A000032) with
  `b = 4` and `b = 5`;
* **Pell numbers** (`Nat.pell` and `LinearRecurrence.lucasU 2 (-1)`, OEIS A000129) with `b = 4`
  and `b = 3`;
* **Pell–Lucas numbers** (`Nat.pellLucas` and `LinearRecurrence.lucasV 2 (-1)`, OEIS A002203) with
  `b = 5` and `b = 9`.

## Main declarations

* `isHomogRecurrence_fib`: degree-`2` recurrence for `Nat.fib`.
* `fib_modDiv_three`, `floor_fib_modDiv_three`, `fib_modMod_three`, `fib_pred_modMod_two`:
  explicit modular formulas for Fibonacci numbers.
* `natLucas_cast_eq_lucasV`, `lucas_modDiv_four`, `floor_lucas_modDiv_four`, `lucas_modMod_five`,
  `natLucas_modDiv_four`, `floor_natLucas_modDiv_four`, `natLucas_modMod_five`: canonical
  `Nat.lucas` bridge and explicit modular formulas for Lucas numbers.
* `natPell_cast_eq_lucasU`, `pellNum_modDiv_four`, `floor_pellNum_modDiv_four`,
  `pellNum_modMod_three`, `natPell_modDiv_four`, `floor_natPell_modDiv_four`,
  `natPell_modMod_three`: canonical `Nat.pell` bridge and explicit modular formulas for Pell
  numbers.
* `natPellLucas_cast_eq_lucasV`, `pellLucas_modDiv_five`, `floor_pellLucas_modDiv_five`,
  `pellLucas_modMod_nine`, `natPellLucas_modDiv_five`, `floor_natPellLucas_modDiv_five`,
  `natPellLucas_modMod_nine`: canonical `Nat.pellLucas` bridge and explicit modular formulas for
  Pell–Lucas numbers.

## Source correspondence

* Section 9.1 (`arXiv:2406.06436`, `PropFormulaFibonacci`, `PropFormulaLucas`,
  `PropFormulaPellNumbers`, and unlabelled Pell–Lucas proposition): all declarations in this
  module.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial LinearRecurrence

section Helpers

private lemma lucasU_nonneg_of_nonneg {p q : ℤ} (hp : 0 ≤ p) (hq : q ≤ 0) (n : ℕ) :
    0 ≤ lucasU p q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasU_add_two]
    have h1 : 0 ≤ p * lucasU p q (n + 1) := mul_nonneg hp ih1
    have h2 : 0 ≤ (-q) * lucasU p q n := mul_nonneg (by omega) ih0
    linarith

private lemma lucasV_nonneg_of_nonneg {p q : ℤ} (hp : 0 ≤ p) (hq : q ≤ 0) (n : ℕ) :
    0 ≤ lucasV p q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hp
  | more n ih0 ih1 =>
    rw [lucasV_add_two]
    have h1 : 0 ≤ p * lucasV p q (n + 1) := mul_nonneg hp ih1
    have h2 : 0 ≤ (-q) * lucasV p q n := mul_nonneg (by omega) ih0
    linarith

private lemma isHomogRecurrence_lucasU_int (p q : ℤ) :
    IsHomogRecurrence 2 ![-p, q] (lucasU p q) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  rw [lucasU_add_two]
  ring

private lemma isHomogRecurrence_lucasV_int (p q : ℤ) :
    IsHomogRecurrence 2 ![-p, q] (lucasV p q) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  rw [lucasV_add_two]
  ring

private lemma pow_sq_int (b : ℤ) (n : ℕ) : (b ^ n) ^ n = b ^ (n ^ 2) := by
  rw [← pow_mul, sq]

private lemma pow_mul_succ_int (b : ℤ) (n : ℕ) : (b ^ n) ^ (n + 1) = b ^ (n * (n + 1)) := by
  rw [← pow_mul]

private lemma pow_two_mul_int (b : ℤ) (n : ℕ) : (b ^ n) ^ 2 = b ^ (2 * n) := by
  rw [← pow_mul, mul_comm n 2]

end Helpers

section Fibonacci

/-- The Fibonacci sequence `Nat.fib` satisfies `s (n + 2) - s (n + 1) - s n = 0`. -/
theorem isHomogRecurrence_fib :
    IsHomogRecurrence 2 ![-1, -1] (fun n ↦ (Nat.fib n : ℤ)) := by
  rw [isHomogRecurrence_two_iff]
  intro n
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma fib_le_two_pow_pred {n : ℕ} (hn : 1 ≤ n) : Nat.fib n ≤ 2 ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more n ih0 ih1 =>
    rw [Nat.fib_add_two]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have h0 := ih0 hn_pos
      have h1 := ih1 (by omega)
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub2 : n + 2 - 1 = n + 1 := by omega
      rw [hsub1] at h1
      rw [hsub2]
      calc
        Nat.fib n + Nat.fib (n + 1) ≤ 2 ^ (n - 1) + 2 ^ n := Nat.add_le_add h0 h1
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) _
        _ = 2 ^ (n + 1) := by ring

private lemma fib_lt_two_pow (n : ℕ) : Nat.fib n < 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (fib_le_two_pow_pred hn).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))

private lemma fib_three_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) * (3 : ℤ) ^ n + (Nat.fib (n - 1) : ℤ) <
      ((3 : ℤ) ^ n) ^ 2 + (-1) * (3 : ℤ) ^ n + (-1) ∧
    (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) * (3 : ℤ) ^ n <
      ((3 : ℤ) ^ n) ^ 2 + (-1) * (3 : ℤ) ^ n + (-1) := by
  have hfn : Nat.fib n ≤ 2 ^ (n - 1) := fib_le_two_pow_pred hn
  have hfn1 : Nat.fib (n - 1) ≤ 2 ^ (n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · exact (fib_le_two_pow_pred (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hfsucc : Nat.fib (n + 1) ≤ 2 ^ n := by
    simpa using fib_le_two_pow_pred (by omega : 1 ≤ n + 1)
  have h2_le_3 : (2 : ℤ) ^ (n - 1) ≤ (3 : ℤ) ^ (n - 1) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 3) (n - 1)
  have h2n_le_3n : (2 : ℤ) ^ n ≤ (3 : ℤ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 3) n
  have hpow3 : (3 : ℤ) ^ n = 3 * (3 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (n - 1) := by positivity
  have h3n_ge3 : (3 : ℤ) ≤ (3 : ℤ) ^ n := by
    calc (3 : ℤ) = 3 ^ 1 := by ring
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by omega) hn
  refine ⟨?_, ?_⟩
  · have h1 : (Nat.fib n : ℤ) * (3 : ℤ) ^ n ≤ (3 : ℤ) ^ (n - 1) * (3 : ℤ) ^ n :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hfn).trans h2_le_3) (by positivity)
    have h2 : (Nat.fib (n - 1) : ℤ) ≤ (3 : ℤ) ^ (n - 1) := (Nat.cast_le.mpr hfn1).trans h2_le_3
    nlinarith
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num [Nat.fib_add_two]
    · have h1 : (Nat.fib n : ℤ) ≤ (3 : ℤ) ^ (n - 1) := (Nat.cast_le.mpr hfn).trans h2_le_3
      have h2 : (Nat.fib (n + 1) : ℤ) * (3 : ℤ) ^ n ≤ (2 : ℤ) ^ n * (3 : ℤ) ^ n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfsucc) (by positivity)
      have h6_le : (2 : ℤ) ^ n * (3 : ℤ) ^ n ≤ 2 * (3 : ℤ) ^ (n - 1) * (3 : ℤ) ^ n := by
        have : (2 : ℤ) ^ n ≤ 2 * (3 : ℤ) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
          exact mul_le_mul_of_nonneg_left h2_le_3 (by omega)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h3n_ge9 : (9 : ℤ) ≤ (3 : ℤ) ^ n := by
        calc (9 : ℤ) = 3 ^ 2 := by ring
          _ ≤ 3 ^ n := pow_le_pow_right₀ (by omega) hn2
      nlinarith

/-- **`PropFormulaFibonacci` (remainder–quotient):** for all `n ≥ 1`,
`Nat.fib n = (3 ^ (n ^ 2) % (3 ^ (2 * n) - 3 ^ n - 1)) / 3 ^ n`. -/
theorem fib_modDiv_three {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) =
      ((3 : ℤ) ^ (n ^ 2) % ((3 : ℤ) ^ (2 * n) - (3 : ℤ) ^ n - 1)) / (3 : ℤ) ^ n := by
  have hr0 : 0 ≤ (-(-1 : ℤ)) * (Nat.fib (n - 1) : ℤ) := by positivity
  have hrx : (-(-1 : ℤ)) * (Nat.fib (n - 1) : ℤ) < (3 : ℤ) ^ n := by
    have hlt : Nat.fib (n - 1) < 3 ^ n :=
      (fib_lt_two_pow (n - 1)).trans_le
        ((Nat.pow_le_pow_left (by omega : 2 ≤ 3) (n - 1)).trans
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)))
    simpa using (Int.ofNat_lt.mpr hlt)
  have h := deg2_modDiv_of_neg_bounds isHomogRecurrence_fib hn ((3 : ℤ) ^ n) hr0 hrx
    (by simpa using (fib_three_bounds hn).1)
  have hnum : ((3 : ℤ) ^ n) ^ n * ((Nat.fib 0 : ℤ) * (3 : ℤ) ^ n +
      (-1 * (Nat.fib 0 : ℤ) + (Nat.fib 1 : ℤ))) = (3 : ℤ) ^ (n ^ 2) := by
    simp [pow_sq_int]
  have hden : ((3 : ℤ) ^ n) ^ 2 + (-1) * (3 : ℤ) ^ n + (-1) =
      (3 : ℤ) ^ (2 * n) - (3 : ℤ) ^ n - 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden] at h
  exact h.symm

/-- Real-floor form of `fib_modDiv_three`. -/
theorem floor_fib_modDiv_three {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) =
      ⌊((((3 : ℤ) ^ (n ^ 2) % ((3 : ℤ) ^ (2 * n) - (3 : ℤ) ^ n - 1)) : ℤ) : ℝ) /
        ((3 : ℝ) ^ n)⌋ := by
  have h3 : ((3 : ℝ) ^ n) = (((3 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [fib_modDiv_three hn, h3, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

/-- **`PropFormulaFibonacci` (remainder–remainder):** for all `n ≥ 1`,
`Nat.fib n = (3 ^ (n ^ 2 + n) % (3 ^ (2 * n) - 3 ^ n - 1)) % 3 ^ n`. -/
theorem fib_modMod_three {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) =
      ((3 : ℤ) ^ (n ^ 2 + n) % ((3 : ℤ) ^ (2 * n) - (3 : ℤ) ^ n - 1)) % (3 : ℤ) ^ n := by
  have hx : (-(-1 : ℤ)) * (Nat.fib n : ℤ) < (3 : ℤ) ^ n := by
    have hlt : Nat.fib n < 3 ^ n :=
      (fib_lt_two_pow n).trans (Nat.pow_lt_pow_left (by omega : 2 < 3) (by omega))
    simpa using (Int.ofNat_lt.mpr hlt)
  have h := deg2_modMod_of_neg_bounds (by decide : (-1 : ℤ) < 0) isHomogRecurrence_fib hn
    ((3 : ℤ) ^ n) hx (by simpa using (fib_three_bounds hn).2)
  have hnum : ((3 : ℤ) ^ n) ^ (n + 1) * ((Nat.fib 0 : ℤ) * (3 : ℤ) ^ n +
      (-1 * (Nat.fib 0 : ℤ) + (Nat.fib 1 : ℤ))) = (3 : ℤ) ^ (n ^ 2 + n) := by
    rw [Nat.fib_zero, Nat.fib_one, pow_mul_succ_int, show n * (n + 1) = n ^ 2 + n by ring]
    simp
  have hden : ((3 : ℤ) ^ n) ^ 2 + (-1) * (3 : ℤ) ^ n + (-1) =
      (3 : ℤ) ^ (2 * n) - (3 : ℤ) ^ n - 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden] at h
  simpa using h.symm

/-- Shifted base-`2` remainder–remainder formula for Fibonacci numbers (`arXiv:2406.06436`,
Section 9.1): for all `n ≥ 1`,
`Nat.fib (n - 1) = (2 ^ (n ^ 2) % (2 ^ (2 * n) - 2 ^ n - 1)) % 2 ^ n`. -/
theorem fib_pred_modMod_two {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (n - 1) : ℤ) =
      ((2 : ℤ) ^ (n ^ 2) % ((2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1)) % (2 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have hm : 1 ≤ n - 1 := by omega
    have hx : (-(-1 : ℤ)) * (Nat.fib (n - 1) : ℤ) < (2 : ℤ) ^ n := by
      have hlt : Nat.fib (n - 1) < 2 ^ n :=
        (fib_lt_two_pow (n - 1)).trans (Nat.pow_lt_pow_right (by omega) (by omega))
      simpa using (Int.ofNat_lt.mpr hlt)
    have hMB : (-(-1 : ℤ)) * (Nat.fib (n - 1) : ℤ) + (Nat.fib (n - 1 + 1) : ℤ) * (2 : ℤ) ^ n <
        ((2 : ℤ) ^ n) ^ 2 + (-1) * (2 : ℤ) ^ n + (-1) := by
      have hnk : n - 1 + 1 = n := by omega
      rw [hnk]
      have hfn1 : Nat.fib (n - 1) ≤ 2 ^ (n - 2) := by
        simpa [show n - 1 - 1 = n - 2 by omega] using fib_le_two_pow_pred hm
      have hfn : Nat.fib n ≤ 2 ^ (n - 1) := fib_le_two_pow_pred hn
      have h2_le : (2 : ℤ) ^ (n - 2) ≤ (2 : ℤ) ^ (n - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have h2_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by
        calc (2 : ℤ) = 2 ^ 1 := by ring
          _ ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by omega) (by omega)
      have h1 : (Nat.fib (n - 1) : ℤ) ≤ (2 : ℤ) ^ (n - 1) := (Nat.cast_le.mpr hfn1).trans h2_le
      have h2 : (Nat.fib n : ℤ) * (2 : ℤ) ^ n ≤ (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfn) (by positivity)
      nlinarith
    have h := deg2_modMod_of_neg_bounds (by decide : (-1 : ℤ) < 0) isHomogRecurrence_fib hm
      ((2 : ℤ) ^ n) hx hMB
    have hnum : ((2 : ℤ) ^ n) ^ (n - 1 + 1) * ((Nat.fib 0 : ℤ) * (2 : ℤ) ^ n +
        (-1 * (Nat.fib 0 : ℤ) + (Nat.fib 1 : ℤ))) = (2 : ℤ) ^ (n ^ 2) := by
      rw [show n - 1 + 1 = n by omega, pow_sq_int]
      simp
    have hden : ((2 : ℤ) ^ n) ^ 2 + (-1) * (2 : ℤ) ^ n + (-1) =
        (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden] at h
    simpa using h.symm

end Fibonacci

section Lucas

private lemma lucas_le_two_pow {n : ℕ} (hn : 1 ≤ n) : lucasV (1 : ℤ) (-1) n ≤ 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => norm_num
  | more n ih0 ih1 =>
    rw [lucasV_add_two]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · norm_num
    · have h0 := ih0 hn_pos
      have h1 := ih1 (by omega)
      have hpow : (2 : ℤ) ^ n ≤ (2 : ℤ) ^ (n + 1) := pow_le_pow_right₀ (by omega) (by omega)
      calc
        1 * lucasV 1 (-1) (n + 1) - -1 * lucasV 1 (-1) n
          ≤ 2 ^ (n + 1) + 2 ^ n := by linarith
        _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := by linarith
        _ = 2 ^ (n + 2) := by ring

private lemma lucas_four_bounds {n : ℕ} (hn : 1 ≤ n) :
    (lucasV (1 : ℤ) (-1) n) * (4 : ℤ) ^ n + (lucasV (1 : ℤ) (-1) (n - 1)) <
      ((4 : ℤ) ^ n) ^ 2 + (-1) * (4 : ℤ) ^ n + (-1) := by
  have hln : lucasV (1 : ℤ) (-1) n ≤ 2 ^ n := lucas_le_two_pow hn
  have hln1 : lucasV (1 : ℤ) (-1) (n - 1) ≤ 2 ^ n := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · exact (lucas_le_two_pow (by omega)).trans (pow_le_pow_right₀ (by omega) (by omega))
  have h2_le_4 : (2 : ℤ) ^ n ≤ (4 : ℤ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 4) n
  have h4_ge4 : (4 : ℤ) ≤ (4 : ℤ) ^ n := by
    calc (4 : ℤ) = 4 ^ 1 := by ring
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by omega) hn
  have h1 : lucasV (1 : ℤ) (-1) n * (4 : ℤ) ^ n ≤ (2 : ℤ) ^ n * (4 : ℤ) ^ n :=
    mul_le_mul_of_nonneg_right hln (by positivity)
  have h2 : (2 : ℤ) ^ n * (4 : ℤ) ^ n ≤ (4 : ℤ) ^ (n - 1) * 2 * (4 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n ≤ 2 * (4 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 4) (n - 1)) (by omega)
    nlinarith [show (0 : ℤ) < (4 : ℤ) ^ n by positivity]
  have hpow4 : (4 : ℤ) ^ n = 4 * (4 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have h4p_pos : (0 : ℤ) < (4 : ℤ) ^ (n - 1) := by positivity
  nlinarith

private lemma lucas_five_bounds {n : ℕ} (hn : 1 ≤ n) :
    (lucasV (1 : ℤ) (-1) n) + (lucasV (1 : ℤ) (-1) (n + 1)) * (5 : ℤ) ^ n <
      ((5 : ℤ) ^ n) ^ 2 + (-1) * (5 : ℤ) ^ n + (-1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num [lucasV_add_two]
  · have hln : lucasV (1 : ℤ) (-1) n ≤ 2 ^ n := lucas_le_two_pow hn
    have hlsucc : lucasV (1 : ℤ) (-1) (n + 1) ≤ 2 ^ (n + 1) := lucas_le_two_pow (by omega)
    have h2_le_5p : (2 : ℤ) ^ n ≤ 2 * (5 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 5) (n - 1)) (by omega)
    have hpow5 : (5 : ℤ) ^ n = 5 * (5 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h5p_pos : (0 : ℤ) < (5 : ℤ) ^ (n - 1) := by positivity
    have h5_ge25 : (25 : ℤ) ≤ (5 : ℤ) ^ n := by
      calc (25 : ℤ) = 5 ^ 2 := by ring
        _ ≤ 5 ^ n := pow_le_pow_right₀ (by omega) hn2
    have h1 : lucasV (1 : ℤ) (-1) (n + 1) * (5 : ℤ) ^ n ≤
        (4 * (5 : ℤ) ^ (n - 1)) * (5 : ℤ) ^ n := by
      have hl2 : lucasV (1 : ℤ) (-1) (n + 1) ≤ 4 * (5 : ℤ) ^ (n - 1) := by
        have hpow2 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ']
        linarith
      exact mul_le_mul_of_nonneg_right hl2 (by positivity)
    nlinarith

/-- **`PropFormulaLucas` (remainder–quotient):** for all `n ≥ 1`,
`lucasV 1 (-1) n = ((2 * 4 ^ (n ^ 2 + n) - 4 ^ (n ^ 2)) % (4 ^ (2 * n) - 4 ^ n - 1)) / 4 ^ n`. -/
theorem lucas_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    lucasV (1 : ℤ) (-1) n =
      ((2 * (4 : ℤ) ^ (n ^ 2 + n) - (4 : ℤ) ^ (n ^ 2)) %
        ((4 : ℤ) ^ (2 * n) - (4 : ℤ) ^ n - 1)) / (4 : ℤ) ^ n := by
  let s : ℕ → ℕ := fun m ↦ (lucasV (1 : ℤ) (-1) m).toNat
  have hs_cast : ∀ m : ℕ, (s m : ℤ) = lucasV (1 : ℤ) (-1) m := fun m ↦
    Int.toNat_of_nonneg (lucasV_nonneg_of_nonneg (by decide) (by decide) m)
  have hrec : IsHomogRecurrence 2 ![-1, -1] (fun m ↦ (s m : ℤ)) := by
    simpa only [hs_cast] using isHomogRecurrence_lucasV_int 1 (-1)
  have hr0 : 0 ≤ (-(-1 : ℤ)) * (s (n - 1) : ℤ) := by positivity
  have hrx : (-(-1 : ℤ)) * (s (n - 1) : ℤ) < (4 : ℤ) ^ n := by
    rw [hs_cast]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · have hlt : lucasV (1 : ℤ) (-1) (n - 1) < (4 : ℤ) ^ n :=
        (lucas_le_two_pow (by omega)).trans_lt
          ((by exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 4) (n - 1) :
              (2 : ℤ) ^ (n - 1) ≤ (4 : ℤ) ^ (n - 1)).trans_lt
            (pow_lt_pow_right₀ (by omega) (by omega)))
      linarith
  have hMB : (s n : ℤ) * (4 : ℤ) ^ n + (-(-1 : ℤ)) * (s (n - 1) : ℤ) <
      ((4 : ℤ) ^ n) ^ 2 + (-1) * (4 : ℤ) ^ n + (-1) := by
    simpa only [hs_cast, neg_neg, one_mul] using lucas_four_bounds hn
  have h := deg2_modDiv_of_neg_bounds hrec hn ((4 : ℤ) ^ n) hr0 hrx hMB
  have hnum : ((4 : ℤ) ^ n) ^ n * ((s 0 : ℤ) * (4 : ℤ) ^ n + (-1 * (s 0 : ℤ) + (s 1 : ℤ))) =
      2 * (4 : ℤ) ^ (n ^ 2 + n) - (4 : ℤ) ^ (n ^ 2) := by
    rw [hs_cast 0, hs_cast 1, lucasV_zero, lucasV_one, pow_sq_int, pow_add]
    ring
  have hden : ((4 : ℤ) ^ n) ^ 2 + (-1) * (4 : ℤ) ^ n + (-1) =
      (4 : ℤ) ^ (2 * n) - (4 : ℤ) ^ n - 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden, hs_cast] at h
  exact h.symm

/-- Real-floor form of `lucas_modDiv_four`. -/
theorem floor_lucas_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    lucasV (1 : ℤ) (-1) n =
      ⌊((((2 * (4 : ℤ) ^ (n ^ 2 + n) - (4 : ℤ) ^ (n ^ 2)) %
          ((4 : ℤ) ^ (2 * n) - (4 : ℤ) ^ n - 1)) : ℤ) : ℝ) / ((4 : ℝ) ^ n)⌋ := by
  have h4 : ((4 : ℝ) ^ n) = (((4 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [lucas_modDiv_four hn, h4, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

/-- **`PropFormulaLucas` (remainder–remainder):** for all `n ≥ 1`,
`lucasV 1 (-1) n =
  ((2 * 5 ^ (n ^ 2 + 2 * n) - 5 ^ (n ^ 2 + n)) % (5 ^ (2 * n) - 5 ^ n - 1)) % 5 ^ n`. -/
theorem lucas_modMod_five {n : ℕ} (hn : 1 ≤ n) :
    lucasV (1 : ℤ) (-1) n =
      ((2 * (5 : ℤ) ^ (n ^ 2 + 2 * n) - (5 : ℤ) ^ (n ^ 2 + n)) %
        ((5 : ℤ) ^ (2 * n) - (5 : ℤ) ^ n - 1)) % (5 : ℤ) ^ n := by
  let s : ℕ → ℕ := fun m ↦ (lucasV (1 : ℤ) (-1) m).toNat
  have hs_cast : ∀ m : ℕ, (s m : ℤ) = lucasV (1 : ℤ) (-1) m := fun m ↦
    Int.toNat_of_nonneg (lucasV_nonneg_of_nonneg (by decide) (by decide) m)
  have hrec : IsHomogRecurrence 2 ![-1, -1] (fun m ↦ (s m : ℤ)) := by
    simpa only [hs_cast] using isHomogRecurrence_lucasV_int 1 (-1)
  have hx : (-(-1 : ℤ)) * (s n : ℤ) < (5 : ℤ) ^ n := by
    rw [hs_cast]
    have hlt : lucasV (1 : ℤ) (-1) n < (5 : ℤ) ^ n :=
      (lucas_le_two_pow hn).trans_lt (pow_lt_pow_left₀ (by omega) (by positivity) (by omega))
    linarith
  have hMB : (-(-1 : ℤ)) * (s n : ℤ) + (s (n + 1) : ℤ) * (5 : ℤ) ^ n <
      ((5 : ℤ) ^ n) ^ 2 + (-1) * (5 : ℤ) ^ n + (-1) := by
    simpa only [hs_cast, neg_neg, one_mul] using lucas_five_bounds hn
  have h := deg2_modMod_of_neg_bounds (by decide : (-1 : ℤ) < 0) hrec hn ((5 : ℤ) ^ n) hx hMB
  have hnum : ((5 : ℤ) ^ n) ^ (n + 1) * ((s 0 : ℤ) * (5 : ℤ) ^ n + (-1 * (s 0 : ℤ) + (s 1 : ℤ))) =
      2 * (5 : ℤ) ^ (n ^ 2 + 2 * n) - (5 : ℤ) ^ (n ^ 2 + n) := by
    rw [hs_cast 0, hs_cast 1, lucasV_zero, lucasV_one, pow_mul_succ_int]
    have he1 : n ^ 2 + 2 * n = n * (n + 1) + n := by ring
    have he2 : n ^ 2 + n = n * (n + 1) := by ring
    rw [he1, he2, pow_add]
    ring
  have hden : ((5 : ℤ) ^ n) ^ 2 + (-1) * (5 : ℤ) ^ n + (-1) =
      (5 : ℤ) ^ (2 * n) - (5 : ℤ) ^ n - 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden, hs_cast] at h
  simpa using h.symm

/-- Canonical `Nat.lucas` cast to `ℤ` equals `LinearRecurrence.lucasV 1 (-1)`. -/
theorem natLucas_cast_eq_lucasV (n : ℕ) :
    (Nat.lucas n : ℤ) = lucasV (1 : ℤ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.lucas_zero]
  | one => simp [Nat.lucas_one]
  | more k ih0 ih1 =>
    rw [Nat.lucas_add_two, lucasV_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Canonical `Nat.lucas` remainder–quotient formula with base `4` for `n ≥ 1`. -/
theorem natLucas_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℤ) =
      ((2 * (4 : ℤ) ^ (n ^ 2 + n) - (4 : ℤ) ^ (n ^ 2)) %
        ((4 : ℤ) ^ (2 * n) - (4 : ℤ) ^ n - 1)) / (4 : ℤ) ^ n :=
  (natLucas_cast_eq_lucasV n).trans (lucas_modDiv_four hn)

/-- Real-floor form of `natLucas_modDiv_four`. -/
theorem floor_natLucas_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℤ) =
      ⌊((((2 * (4 : ℤ) ^ (n ^ 2 + n) - (4 : ℤ) ^ (n ^ 2)) %
          ((4 : ℤ) ^ (2 * n) - (4 : ℤ) ^ n - 1)) : ℤ) : ℝ) / ((4 : ℝ) ^ n)⌋ :=
  (natLucas_cast_eq_lucasV n).trans (floor_lucas_modDiv_four hn)

/-- Canonical `Nat.lucas` remainder–remainder formula with base `5` for `n ≥ 1`. -/
theorem natLucas_modMod_five {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℤ) =
      ((2 * (5 : ℤ) ^ (n ^ 2 + 2 * n) - (5 : ℤ) ^ (n ^ 2 + n)) %
        ((5 : ℤ) ^ (2 * n) - (5 : ℤ) ^ n - 1)) % (5 : ℤ) ^ n :=
  (natLucas_cast_eq_lucasV n).trans (lucas_modMod_five hn)

end Lucas

section PellNumbers

private lemma pellNum_two_pow_pred_mul_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) * lucasU (2 : ℤ) (-1) n ≤ 5 ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => norm_num
  | more n ih0 ih1 =>
    rw [lucasU_add_two]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · norm_num
    · have h0 := ih0 hn_pos
      have h1 := ih1 (by omega)
      rw [show n + 1 - 1 = n by omega] at h1
      rw [show n + 2 - 1 = n + 1 by omega]
      have hstep : (2 : ℤ) ^ (n + 1) * (2 * lucasU 2 (-1) (n + 1) - -1 * lucasU 2 (-1) n) =
          4 * ((2 : ℤ) ^ n * lucasU 2 (-1) (n + 1)) +
            4 * ((2 : ℤ) ^ (n - 1) * lucasU 2 (-1) n) := by
        have hp2 : (2 : ℤ) ^ (n + 1) = 4 * (2 : ℤ) ^ (n - 1) := by
          conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
          ring
        have hp1 : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add]
          ring
        rw [hp2, hp1]; ring
      rw [hstep]
      have h5 : (5 : ℤ) ^ (n + 1) = 25 * (5 : ℤ) ^ (n - 1) := by
        conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
        ring
      have h51 : (5 : ℤ) ^ n = 5 * (5 : ℤ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      have h5_nn : (0 : ℤ) ≤ (5 : ℤ) ^ (n - 1) := by positivity
      linarith

private lemma pellNum_le_three_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    lucasU (2 : ℤ) (-1) n ≤ 3 ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => norm_num
  | more n ih0 ih1 =>
    rw [lucasU_add_two]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · norm_num
    · have h0 := ih0 hn_pos
      have h1 := ih1 (by omega)
      rw [show n + 1 - 1 = n by omega] at h1
      rw [show n + 2 - 1 = n + 1 by omega]
      have hpow : (3 : ℤ) ^ (n - 1) ≤ (3 : ℤ) ^ n := pow_le_pow_right₀ (by omega) (by omega)
      calc
        2 * lucasU 2 (-1) (n + 1) - -1 * lucasU 2 (-1) n
          ≤ 2 * 3 ^ n + 3 ^ (n - 1) := by linarith
        _ ≤ 2 * 3 ^ n + 3 ^ n := by linarith
        _ = 3 ^ (n + 1) := by ring

private lemma pellNum_four_bounds {n : ℕ} (hn : 1 ≤ n) :
    (lucasU (2 : ℤ) (-1) n) * (4 : ℤ) ^ n + (lucasU (2 : ℤ) (-1) (n - 1)) <
      ((4 : ℤ) ^ n) ^ 2 + (-2) * (4 : ℤ) ^ n + (-1) := by
  have hpn : lucasU (2 : ℤ) (-1) n ≤ 3 ^ (n - 1) := pellNum_le_three_pow_pred hn
  have hpn1 : lucasU (2 : ℤ) (-1) (n - 1) ≤ 3 ^ (n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · exact (pellNum_le_three_pow_pred (by omega)).trans (pow_le_pow_right₀ (by omega) (by omega))
  have h3_le_4 : (3 : ℤ) ^ (n - 1) ≤ (4 : ℤ) ^ (n - 1) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 3 ≤ 4) (n - 1)
  have hpow4 : (4 : ℤ) ^ n = 4 * (4 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have h4p_pos : (0 : ℤ) < (4 : ℤ) ^ (n - 1) := by positivity
  have h1 : lucasU (2 : ℤ) (-1) n * (4 : ℤ) ^ n ≤ (4 : ℤ) ^ (n - 1) * (4 : ℤ) ^ n :=
    mul_le_mul_of_nonneg_right (hpn.trans h3_le_4) (by positivity)
  have h2 : lucasU (2 : ℤ) (-1) (n - 1) ≤ (4 : ℤ) ^ (n - 1) := hpn1.trans h3_le_4
  nlinarith

private lemma pellNum_three_bounds {n : ℕ} (hn : 2 ≤ n) :
    (lucasU (2 : ℤ) (-1) n) + (lucasU (2 : ℤ) (-1) (n + 1)) * (3 : ℤ) ^ n <
      ((3 : ℤ) ^ n) ^ 2 + (-2) * (3 : ℤ) ^ n + (-1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num [lucasU_add_two]
  · have h2_pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    refine lt_of_mul_lt_mul_left ?_ h2_pos.le
    have hpn : (2 : ℤ) ^ (n - 1) * lucasU (2 : ℤ) (-1) n ≤ 5 ^ (n - 1) :=
      pellNum_two_pow_pred_mul_le (by omega)
    have hpsucc : (2 : ℤ) ^ n * lucasU (2 : ℤ) (-1) (n + 1) ≤ 5 ^ n := by
      simpa using pellNum_two_pow_pred_mul_le (by omega : 1 ≤ n + 1)
    have h2n_eq : (2 : ℤ) ^ n * lucasU 2 (-1) n =
        2 * ((2 : ℤ) ^ (n - 1) * lucasU 2 (-1) n) := by
      have hp : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      rw [hp]; ring
    have hterm1 : (2 : ℤ) ^ n * lucasU 2 (-1) n ≤ 2 * (5 : ℤ) ^ (n - 1) := by linarith
    have hterm2 : (2 : ℤ) ^ n * (lucasU 2 (-1) (n + 1) * (3 : ℤ) ^ n) ≤ (15 : ℤ) ^ n := by
      calc (2 : ℤ) ^ n * (lucasU 2 (-1) (n + 1) * (3 : ℤ) ^ n)
          = ((2 : ℤ) ^ n * lucasU 2 (-1) (n + 1)) * (3 : ℤ) ^ n := by ring
        _ ≤ (5 : ℤ) ^ n * (3 : ℤ) ^ n := mul_le_mul_of_nonneg_right hpsucc (by positivity)
        _ = (15 : ℤ) ^ n := by rw [← mul_pow]; norm_num
    have hpow6 : (2 : ℤ) ^ n * (3 : ℤ) ^ n = (6 : ℤ) ^ n := by rw [← mul_pow]; norm_num
    have h18_eq : (6 : ℤ) ^ n * (3 : ℤ) ^ n = (18 : ℤ) ^ n := by rw [← mul_pow]; norm_num
    have hrhs : (2 : ℤ) ^ n * (((3 : ℤ) ^ n) ^ 2 + (-2) * (3 : ℤ) ^ n + (-1)) =
        (18 : ℤ) ^ n - 2 * (6 : ℤ) ^ n - (2 : ℤ) ^ n := by
      calc (2 : ℤ) ^ n * (((3 : ℤ) ^ n) ^ 2 + (-2) * (3 : ℤ) ^ n + (-1))
          = ((2 : ℤ) ^ n * (3 : ℤ) ^ n) * (3 : ℤ) ^ n - 2 * ((2 : ℤ) ^ n * (3 : ℤ) ^ n) -
              (2 : ℤ) ^ n := by ring
        _ = (18 : ℤ) ^ n - 2 * (6 : ℤ) ^ n - (2 : ℤ) ^ n := by rw [hpow6, h18_eq]
    have h5_le : (5 : ℤ) ^ (n - 1) ≤ (6 : ℤ) ^ (n - 1) :=
      by exact_mod_cast Nat.pow_le_pow_left (by omega : 5 ≤ 6) (n - 1)
    have h2_le_6 : (2 : ℤ) ^ n ≤ 6 * (6 : ℤ) ^ (n - 1) := by
      have h6_split : (6 : ℤ) ^ n = 6 * (6 : ℤ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      rw [← h6_split]
      exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 6) n
    have h6_split : (6 : ℤ) ^ n = 6 * (6 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    have h15_split : (15 : ℤ) ^ n = 225 * (15 : ℤ) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    have h18_split : (18 : ℤ) ^ n = 324 * (18 : ℤ) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    have h6_split2 : (6 : ℤ) ^ (n - 1) = 6 * (6 : ℤ) ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    have h15_le_18 : (15 : ℤ) ^ (n - 2) ≤ (18 : ℤ) ^ (n - 2) :=
      by exact_mod_cast Nat.pow_le_pow_left (by omega : 15 ≤ 18) (n - 2)
    have h6_le_18 : (6 : ℤ) ^ (n - 2) ≤ (18 : ℤ) ^ (n - 2) :=
      by exact_mod_cast Nat.pow_le_pow_left (by omega : 6 ≤ 18) (n - 2)
    have h18_pos : (0 : ℤ) < (18 : ℤ) ^ (n - 2) := by positivity
    rw [mul_add, hrhs]
    nlinarith

/-- **`PropFormulaPellNumbers` (remainder–quotient):** for all `n ≥ 1`,
`lucasU 2 (-1) n = (4 ^ (n ^ 2) % (4 ^ (2 * n) - 2 * 4 ^ n - 1)) / 4 ^ n`. -/
theorem pellNum_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    lucasU (2 : ℤ) (-1) n =
      ((4 : ℤ) ^ (n ^ 2) % ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n - 1)) / (4 : ℤ) ^ n := by
  let s : ℕ → ℕ := fun m ↦ (lucasU (2 : ℤ) (-1) m).toNat
  have hs_cast : ∀ m : ℕ, (s m : ℤ) = lucasU (2 : ℤ) (-1) m := fun m ↦
    Int.toNat_of_nonneg (lucasU_nonneg_of_nonneg (by decide) (by decide) m)
  have hrec : IsHomogRecurrence 2 ![-2, -1] (fun m ↦ (s m : ℤ)) := by
    simpa only [hs_cast] using isHomogRecurrence_lucasU_int 2 (-1)
  have hr0 : 0 ≤ (-(-1 : ℤ)) * (s (n - 1) : ℤ) := by positivity
  have hrx : (-(-1 : ℤ)) * (s (n - 1) : ℤ) < (4 : ℤ) ^ n := by
    rw [hs_cast]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · have hlt : lucasU (2 : ℤ) (-1) (n - 1) < (4 : ℤ) ^ n :=
        (pellNum_le_three_pow_pred (by omega)).trans_lt
          ((by exact_mod_cast Nat.pow_le_pow_left (by omega : 3 ≤ 4) (n - 1 - 1) :
              (3 : ℤ) ^ (n - 1 - 1) ≤ (4 : ℤ) ^ (n - 1 - 1)).trans_lt
            (pow_lt_pow_right₀ (by omega) (by omega)))
      linarith
  have hMB : (s n : ℤ) * (4 : ℤ) ^ n + (-(-1 : ℤ)) * (s (n - 1) : ℤ) <
      ((4 : ℤ) ^ n) ^ 2 + (-2) * (4 : ℤ) ^ n + (-1) := by
    simpa only [hs_cast, neg_neg, one_mul] using pellNum_four_bounds hn
  have h := deg2_modDiv_of_neg_bounds hrec hn ((4 : ℤ) ^ n) hr0 hrx hMB
  have hnum : ((4 : ℤ) ^ n) ^ n * ((s 0 : ℤ) * (4 : ℤ) ^ n + (-2 * (s 0 : ℤ) + (s 1 : ℤ))) =
      (4 : ℤ) ^ (n ^ 2) := by
    rw [hs_cast 0, hs_cast 1, lucasU_zero, lucasU_one, pow_sq_int]
    ring
  have hden : ((4 : ℤ) ^ n) ^ 2 + (-2) * (4 : ℤ) ^ n + (-1) =
      (4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n - 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden, hs_cast] at h
  exact h.symm

/-- Real-floor form of `pellNum_modDiv_four`. -/
theorem floor_pellNum_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    lucasU (2 : ℤ) (-1) n =
      ⌊((((4 : ℤ) ^ (n ^ 2) % ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n - 1)) : ℤ) : ℝ) /
        ((4 : ℝ) ^ n)⌋ := by
  have h4 : ((4 : ℝ) ^ n) = (((4 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [pellNum_modDiv_four hn, h4, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

/-- **`PropFormulaPellNumbers` (remainder–remainder):** for all `n ≥ 1`,
`lucasU 2 (-1) n = (3 ^ (n ^ 2 + n) % (3 ^ (2 * n) - 2 * 3 ^ n - 1)) % 3 ^ n`. -/
theorem pellNum_modMod_three {n : ℕ} (hn : 1 ≤ n) :
    lucasU (2 : ℤ) (-1) n =
      ((3 : ℤ) ^ (n ^ 2 + n) % ((3 : ℤ) ^ (2 * n) - 2 * (3 : ℤ) ^ n - 1)) % (3 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · let s : ℕ → ℕ := fun m ↦ (lucasU (2 : ℤ) (-1) m).toNat
    have hs_cast : ∀ m : ℕ, (s m : ℤ) = lucasU (2 : ℤ) (-1) m := fun m ↦
      Int.toNat_of_nonneg (lucasU_nonneg_of_nonneg (by decide) (by decide) m)
    have hrec : IsHomogRecurrence 2 ![-2, -1] (fun m ↦ (s m : ℤ)) := by
      simpa only [hs_cast] using isHomogRecurrence_lucasU_int 2 (-1)
    have hx : (-(-1 : ℤ)) * (s n : ℤ) < (3 : ℤ) ^ n := by
      rw [hs_cast]
      have hlt : lucasU (2 : ℤ) (-1) n < (3 : ℤ) ^ n :=
        (pellNum_le_three_pow_pred hn).trans_lt (pow_lt_pow_right₀ (by omega) (by omega))
      linarith
    have hMB : (-(-1 : ℤ)) * (s n : ℤ) + (s (n + 1) : ℤ) * (3 : ℤ) ^ n <
        ((3 : ℤ) ^ n) ^ 2 + (-2) * (3 : ℤ) ^ n + (-1) := by
      simpa only [hs_cast, neg_neg, one_mul] using pellNum_three_bounds hn2
    have h := deg2_modMod_of_neg_bounds (by decide : (-1 : ℤ) < 0) hrec hn ((3 : ℤ) ^ n) hx hMB
    have hnum : ((3 : ℤ) ^ n) ^ (n + 1) * ((s 0 : ℤ) * (3 : ℤ) ^ n + (-2 * (s 0 : ℤ) + (s 1 : ℤ))) =
        (3 : ℤ) ^ (n ^ 2 + n) := by
      rw [hs_cast 0, hs_cast 1, lucasU_zero, lucasU_one, pow_mul_succ_int,
        show n * (n + 1) = n ^ 2 + n by ring]
      ring
    have hden : ((3 : ℤ) ^ n) ^ 2 + (-2) * (3 : ℤ) ^ n + (-1) =
        (3 : ℤ) ^ (2 * n) - 2 * (3 : ℤ) ^ n - 1 := by
      rw [pow_two_mul_int]; ring
    rw [hnum, hden, hs_cast] at h
    simpa using h.symm

/-- Canonical `Nat.pell` cast to `ℤ` equals `LinearRecurrence.lucasU 2 (-1)`. -/
theorem natPell_cast_eq_lucasU (n : ℕ) :
    (Nat.pell n : ℤ) = lucasU (2 : ℤ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.pell_zero]
  | one => simp [Nat.pell_one]
  | more k ih0 ih1 =>
    rw [Nat.pell_add_two, lucasU_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Canonical `Nat.pell` remainder–quotient formula with base `4` for `n ≥ 1`. -/
theorem natPell_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    (Nat.pell n : ℤ) =
      ((4 : ℤ) ^ (n ^ 2) % ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n - 1)) / (4 : ℤ) ^ n :=
  (natPell_cast_eq_lucasU n).trans (pellNum_modDiv_four hn)

/-- Real-floor form of `natPell_modDiv_four`. -/
theorem floor_natPell_modDiv_four {n : ℕ} (hn : 1 ≤ n) :
    (Nat.pell n : ℤ) =
      ⌊((((4 : ℤ) ^ (n ^ 2) % ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n - 1)) : ℤ) : ℝ) /
        ((4 : ℝ) ^ n)⌋ :=
  (natPell_cast_eq_lucasU n).trans (floor_pellNum_modDiv_four hn)

/-- Canonical `Nat.pell` remainder–remainder formula with base `3` for `n ≥ 1`. -/
theorem natPell_modMod_three {n : ℕ} (hn : 1 ≤ n) :
    (Nat.pell n : ℤ) =
      ((3 : ℤ) ^ (n ^ 2 + n) % ((3 : ℤ) ^ (2 * n) - 2 * (3 : ℤ) ^ n - 1)) % (3 : ℤ) ^ n :=
  (natPell_cast_eq_lucasU n).trans (pellNum_modMod_three hn)

end PellNumbers

section PellLucas

private lemma pellLucas_le_three_pow {n : ℕ} (hn : 1 ≤ n) :
    lucasV (2 : ℤ) (-1) n ≤ 3 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => norm_num
  | more n ih0 ih1 =>
    rw [lucasV_add_two]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · norm_num
    · have h0 := ih0 hn_pos
      have h1 := ih1 (by omega)
      have hpow : (3 : ℤ) ^ n ≤ (3 : ℤ) ^ (n + 1) := pow_le_pow_right₀ (by omega) (by omega)
      calc
        2 * lucasV 2 (-1) (n + 1) - -1 * lucasV 2 (-1) n
          ≤ 2 * 3 ^ (n + 1) + 3 ^ n := by linarith
        _ ≤ 2 * 3 ^ (n + 1) + 3 ^ (n + 1) := by linarith
        _ = 3 ^ (n + 2) := by ring

private lemma pellLucas_five_bounds {n : ℕ} (hn : 1 ≤ n) :
    (lucasV (2 : ℤ) (-1) n) * (5 : ℤ) ^ n + (lucasV (2 : ℤ) (-1) (n - 1)) <
      ((5 : ℤ) ^ n) ^ 2 + (-2) * (5 : ℤ) ^ n + (-1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num [lucasV_add_two]
  · have hqn : lucasV (2 : ℤ) (-1) n ≤ 3 ^ n := pellLucas_le_three_pow hn
    have hqn1 : lucasV (2 : ℤ) (-1) (n - 1) ≤ 3 ^ n :=
      (pellLucas_le_three_pow (by omega)).trans (pow_le_pow_right₀ (by omega) (by omega))
    have h3_le_5 : (3 : ℤ) ^ n ≤ (5 : ℤ) ^ n := by
      exact_mod_cast Nat.pow_le_pow_left (by omega : 3 ≤ 5) n
    have hpow5 : (5 : ℤ) ^ n = 5 * (5 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h5p_ge5 : (5 : ℤ) ≤ (5 : ℤ) ^ (n - 1) := by
      calc (5 : ℤ) = 5 ^ 1 := by ring
        _ ≤ 5 ^ (n - 1) := pow_le_pow_right₀ (by omega) (by omega)
    have h5_sq : 5 * (5 : ℤ) ^ (n - 1) * (5 : ℤ) ^ n = ((5 : ℤ) ^ n) ^ 2 := by
      rw [← hpow5, sq]
    have h5p_mul : 5 * (5 : ℤ) ^ n ≤ (5 : ℤ) ^ (n - 1) * (5 : ℤ) ^ n :=
      mul_le_mul_of_nonneg_right h5p_ge5 (by positivity)
    have h3_le_5p : (3 : ℤ) ^ n ≤ 3 * (5 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.pow_le_pow_left (by omega : 3 ≤ 5) (n - 1)) (by omega)
    have h1 : lucasV (2 : ℤ) (-1) n * (5 : ℤ) ^ n ≤ (3 * (5 : ℤ) ^ (n - 1)) * (5 : ℤ) ^ n :=
      mul_le_mul_of_nonneg_right (hqn.trans h3_le_5p) (by positivity)
    have h2 : lucasV (2 : ℤ) (-1) (n - 1) ≤ (5 : ℤ) ^ n := hqn1.trans h3_le_5
    have h5_ge25 : (25 : ℤ) ≤ (5 : ℤ) ^ n := by
      calc (25 : ℤ) = 5 ^ 2 := by ring
        _ ≤ 5 ^ n := pow_le_pow_right₀ (by omega) hn2
    nlinarith

private lemma three_pow_le_nine_pow_pred {n : ℕ} (hn : 2 ≤ n) :
    (3 : ℤ) ^ n ≤ (9 : ℤ) ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hstep : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
    have h9 : (9 : ℤ) ^ k = 9 * (9 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    have h9p_nn : (0 : ℤ) ≤ (9 : ℤ) ^ (k - 1) := by positivity
    linarith

private lemma pellLucas_nine_bounds {n : ℕ} (hn : 1 ≤ n) :
    (lucasV (2 : ℤ) (-1) n) + (lucasV (2 : ℤ) (-1) (n + 1)) * (9 : ℤ) ^ n <
      ((9 : ℤ) ^ n) ^ 2 + (-2) * (9 : ℤ) ^ n + (-1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num [lucasV_add_two]
  · have hqn : lucasV (2 : ℤ) (-1) n ≤ 3 ^ n := pellLucas_le_three_pow hn
    have hqsucc : lucasV (2 : ℤ) (-1) (n + 1) ≤ 3 ^ (n + 1) := pellLucas_le_three_pow (by omega)
    have h3_le_9 : (3 : ℤ) ^ n ≤ (9 : ℤ) ^ n := by
      exact_mod_cast Nat.pow_le_pow_left (by omega : 3 ≤ 9) n
    have h3_le_9p : (3 : ℤ) ^ (n + 1) ≤ 3 * (9 : ℤ) ^ (n - 1) := by
      have h1 := three_pow_le_nine_pow_pred hn2
      rw [pow_succ']
      linarith
    have hpow9 : (9 : ℤ) ^ n = 9 * (9 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h9p_ge9 : (9 : ℤ) ≤ (9 : ℤ) ^ (n - 1) := by
      calc (9 : ℤ) = 9 ^ 1 := by ring
        _ ≤ 9 ^ (n - 1) := pow_le_pow_right₀ (by omega) (by omega)
    have h9_sq : 9 * (9 : ℤ) ^ (n - 1) * (9 : ℤ) ^ n = ((9 : ℤ) ^ n) ^ 2 := by
      rw [← hpow9, sq]
    have h9p_mul : 9 * (9 : ℤ) ^ n ≤ (9 : ℤ) ^ (n - 1) * (9 : ℤ) ^ n :=
      mul_le_mul_of_nonneg_right h9p_ge9 (by positivity)
    have h9_ge81 : (81 : ℤ) ≤ (9 : ℤ) ^ n := by
      calc (81 : ℤ) = 9 ^ 2 := by ring
        _ ≤ 9 ^ n := pow_le_pow_right₀ (by omega) hn2
    have h1 : lucasV (2 : ℤ) (-1) (n + 1) * (9 : ℤ) ^ n ≤
        (3 * (9 : ℤ) ^ (n - 1)) * (9 : ℤ) ^ n :=
      mul_le_mul_of_nonneg_right (hqsucc.trans h3_le_9p) (by positivity)
    nlinarith

/-- Pell–Lucas remainder–quotient representation (`arXiv:2406.06436`, Section 9.1): for all
`n ≥ 1`,
`lucasV 2 (-1) n =
  ((2 * 5 ^ (n ^ 2 + n) - 2 * 5 ^ (n ^ 2)) % (5 ^ (2 * n) - 2 * 5 ^ n - 1)) / 5 ^ n`. -/
theorem pellLucas_modDiv_five {n : ℕ} (hn : 1 ≤ n) :
    lucasV (2 : ℤ) (-1) n =
      ((2 * (5 : ℤ) ^ (n ^ 2 + n) - 2 * (5 : ℤ) ^ (n ^ 2)) %
        ((5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n - 1)) / (5 : ℤ) ^ n := by
  let s : ℕ → ℕ := fun m ↦ (lucasV (2 : ℤ) (-1) m).toNat
  have hs_cast : ∀ m : ℕ, (s m : ℤ) = lucasV (2 : ℤ) (-1) m := fun m ↦
    Int.toNat_of_nonneg (lucasV_nonneg_of_nonneg (by decide) (by decide) m)
  have hrec : IsHomogRecurrence 2 ![-2, -1] (fun m ↦ (s m : ℤ)) := by
    simpa only [hs_cast] using isHomogRecurrence_lucasV_int 2 (-1)
  have hr0 : 0 ≤ (-(-1 : ℤ)) * (s (n - 1) : ℤ) := by positivity
  have hrx : (-(-1 : ℤ)) * (s (n - 1) : ℤ) < (5 : ℤ) ^ n := by
    rw [hs_cast]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · have hlt : lucasV (2 : ℤ) (-1) (n - 1) < (5 : ℤ) ^ n :=
        (pellLucas_le_three_pow (by omega)).trans_lt
          ((by exact_mod_cast Nat.pow_le_pow_left (by omega : 3 ≤ 5) (n - 1) :
              (3 : ℤ) ^ (n - 1) ≤ (5 : ℤ) ^ (n - 1)).trans_lt
            (pow_lt_pow_right₀ (by omega) (by omega)))
      linarith
  have hMB : (s n : ℤ) * (5 : ℤ) ^ n + (-(-1 : ℤ)) * (s (n - 1) : ℤ) <
      ((5 : ℤ) ^ n) ^ 2 + (-2) * (5 : ℤ) ^ n + (-1) := by
    simpa only [hs_cast, neg_neg, one_mul] using pellLucas_five_bounds hn
  have h := deg2_modDiv_of_neg_bounds hrec hn ((5 : ℤ) ^ n) hr0 hrx hMB
  have hnum : ((5 : ℤ) ^ n) ^ n * ((s 0 : ℤ) * (5 : ℤ) ^ n + (-2 * (s 0 : ℤ) + (s 1 : ℤ))) =
      2 * (5 : ℤ) ^ (n ^ 2 + n) - 2 * (5 : ℤ) ^ (n ^ 2) := by
    rw [hs_cast 0, hs_cast 1, lucasV_zero, lucasV_one, pow_sq_int, pow_add]
    ring
  have hden : ((5 : ℤ) ^ n) ^ 2 + (-2) * (5 : ℤ) ^ n + (-1) =
      (5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n - 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden, hs_cast] at h
  exact h.symm

/-- Real-floor form of `pellLucas_modDiv_five`. -/
theorem floor_pellLucas_modDiv_five {n : ℕ} (hn : 1 ≤ n) :
    lucasV (2 : ℤ) (-1) n =
      ⌊((((2 * (5 : ℤ) ^ (n ^ 2 + n) - 2 * (5 : ℤ) ^ (n ^ 2)) %
          ((5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n - 1)) : ℤ) : ℝ) / ((5 : ℝ) ^ n)⌋ := by
  have h5 : ((5 : ℝ) ^ n) = (((5 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; rfl
  rw [pellLucas_modDiv_five hn, h5, Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]

/-- Pell–Lucas remainder–remainder representation (`arXiv:2406.06436`, Section 9.1): for all
`n ≥ 1`,
`lucasV 2 (-1) n =
  ((2 * 9 ^ (n ^ 2 + 2 * n) - 2 * 9 ^ (n ^ 2 + n)) % (9 ^ (2 * n) - 2 * 9 ^ n - 1)) % 9 ^ n`. -/
theorem pellLucas_modMod_nine {n : ℕ} (hn : 1 ≤ n) :
    lucasV (2 : ℤ) (-1) n =
      ((2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) - 2 * (9 : ℤ) ^ (n ^ 2 + n)) %
        ((9 : ℤ) ^ (2 * n) - 2 * (9 : ℤ) ^ n - 1)) % (9 : ℤ) ^ n := by
  let s : ℕ → ℕ := fun m ↦ (lucasV (2 : ℤ) (-1) m).toNat
  have hs_cast : ∀ m : ℕ, (s m : ℤ) = lucasV (2 : ℤ) (-1) m := fun m ↦
    Int.toNat_of_nonneg (lucasV_nonneg_of_nonneg (by decide) (by decide) m)
  have hrec : IsHomogRecurrence 2 ![-2, -1] (fun m ↦ (s m : ℤ)) := by
    simpa only [hs_cast] using isHomogRecurrence_lucasV_int 2 (-1)
  have hx : (-(-1 : ℤ)) * (s n : ℤ) < (9 : ℤ) ^ n := by
    rw [hs_cast]
    have hlt : lucasV (2 : ℤ) (-1) n < (9 : ℤ) ^ n :=
      (pellLucas_le_three_pow hn).trans_lt (pow_lt_pow_left₀ (by omega) (by positivity) (by omega))
    linarith
  have hMB : (-(-1 : ℤ)) * (s n : ℤ) + (s (n + 1) : ℤ) * (9 : ℤ) ^ n <
      ((9 : ℤ) ^ n) ^ 2 + (-2) * (9 : ℤ) ^ n + (-1) := by
    simpa only [hs_cast, neg_neg, one_mul] using pellLucas_nine_bounds hn
  have h := deg2_modMod_of_neg_bounds (by decide : (-1 : ℤ) < 0) hrec hn ((9 : ℤ) ^ n) hx hMB
  have hnum : ((9 : ℤ) ^ n) ^ (n + 1) * ((s 0 : ℤ) * (9 : ℤ) ^ n + (-2 * (s 0 : ℤ) + (s 1 : ℤ))) =
      2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) - 2 * (9 : ℤ) ^ (n ^ 2 + n) := by
    rw [hs_cast 0, hs_cast 1, lucasV_zero, lucasV_one, pow_mul_succ_int]
    have he1 : n ^ 2 + 2 * n = n * (n + 1) + n := by ring
    have he2 : n ^ 2 + n = n * (n + 1) := by ring
    rw [he1, he2, pow_add]
    ring
  have hden : ((9 : ℤ) ^ n) ^ 2 + (-2) * (9 : ℤ) ^ n + (-1) =
      (9 : ℤ) ^ (2 * n) - 2 * (9 : ℤ) ^ n - 1 := by
    rw [pow_two_mul_int]; ring
  rw [hnum, hden, hs_cast] at h
  simpa using h.symm

/-- Canonical `Nat.pellLucas` cast to `ℤ` equals `LinearRecurrence.lucasV 2 (-1)`. -/
theorem natPellLucas_cast_eq_lucasV (n : ℕ) :
    (Nat.pellLucas n : ℤ) = lucasV (2 : ℤ) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.pellLucas_zero]
  | one => simp [Nat.pellLucas_one]
  | more k ih0 ih1 =>
    rw [Nat.pellLucas_add_two, lucasV_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Canonical `Nat.pellLucas` remainder–quotient formula with base `5` for `n ≥ 1`. -/
theorem natPellLucas_modDiv_five {n : ℕ} (hn : 1 ≤ n) :
    (Nat.pellLucas n : ℤ) =
      ((2 * (5 : ℤ) ^ (n ^ 2 + n) - 2 * (5 : ℤ) ^ (n ^ 2)) %
        ((5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n - 1)) / (5 : ℤ) ^ n :=
  (natPellLucas_cast_eq_lucasV n).trans (pellLucas_modDiv_five hn)

/-- Real-floor form of `natPellLucas_modDiv_five`. -/
theorem floor_natPellLucas_modDiv_five {n : ℕ} (hn : 1 ≤ n) :
    (Nat.pellLucas n : ℤ) =
      ⌊((((2 * (5 : ℤ) ^ (n ^ 2 + n) - 2 * (5 : ℤ) ^ (n ^ 2)) %
          ((5 : ℤ) ^ (2 * n) - 2 * (5 : ℤ) ^ n - 1)) : ℤ) : ℝ) / ((5 : ℝ) ^ n)⌋ :=
  (natPellLucas_cast_eq_lucasV n).trans (floor_pellLucas_modDiv_five hn)

/-- Canonical `Nat.pellLucas` remainder–remainder formula with base `9` for `n ≥ 1`. -/
theorem natPellLucas_modMod_nine {n : ℕ} (hn : 1 ≤ n) :
    (Nat.pellLucas n : ℤ) =
      ((2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) - 2 * (9 : ℤ) ^ (n ^ 2 + n)) %
        ((9 : ℤ) ^ (2 * n) - 2 * (9 : ℤ) ^ n - 1)) % (9 : ℤ) ^ n :=
  (natPellLucas_cast_eq_lucasV n).trans (pellLucas_modMod_nine hn)

end PellLucas

end Papers.arxiv_2406_06436

end
