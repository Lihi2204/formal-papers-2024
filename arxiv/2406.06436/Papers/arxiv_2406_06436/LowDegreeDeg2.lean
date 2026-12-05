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

public import Papers.arxiv_2406_06436.IntegerSequences

/-!
# Low-Degree Explicit Representations: Degree 2

This module formalizes the explicit remainder–quotient and remainder–remainder formulas for
degree-`2` C-recursive sequences over `ℕ` (both the general case and the correction-free shortcut
when `α₂ < 0`) and for general degree-`2` C-recursive sequences over `ℤ` via degree-`3` shifting.

## Main declarations

* `isHomogRecurrence_two_iff`, `eval_recurrencePoly_two`, `eval_numPoly_two`: degree-`2`
  recurrence and polynomial evaluation formulas.
* `modDiv_deg2_rep`, `floor_modDiv_deg2_rep`, `modMod_deg2_rep`, `real_modMod_deg2_rep`:
  general degree-`2` representations over `ℕ`.
* `deg2_modDiv_of_neg_bounds`, `floor_deg2_modDiv_of_neg_bounds`, `deg2_modMod_of_neg_bounds`,
  `real_deg2_modMod_of_neg_bounds`, `modDiv_deg2_neg_rep`, `floor_modDiv_deg2_neg_rep`,
  `modMod_deg2_neg_rep`, `real_modMod_deg2_neg_rep`: correction-free degree-`2` representations
  (`α₂ < 0`).
* `shiftPolyCoeffs_two`, `recurrencePoly_shiftPolyCoeffs_two`, `numPoly_shiftPolyCoeffs_two`,
  `modDiv_deg2_int_rep`, `floor_modDiv_deg2_int_rep`, `modMod_deg2_int_rep`,
  `real_modMod_deg2_int_rep`: degree-`2` integer sequences via degree-`3` shift.

## Source correspondence

* Section 7.1 (`arXiv:2406.06436`): `modDiv_deg2_rep`–`real_modMod_deg2_rep`,
  `deg2_modDiv_of_neg_bounds`, `deg2_modMod_of_neg_bounds`,
  `modDiv_deg2_neg_rep`–`real_modMod_deg2_neg_rep`.
* Section 7.3 (`arXiv:2406.06436`): `shiftPolyCoeffs_two`, `recurrencePoly_shiftPolyCoeffs_two`,
  `numPoly_shiftPolyCoeffs_two`, `modDiv_deg2_int_rep`–`real_modMod_deg2_int_rep`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Filter Polynomial Topology

section LowDegreeHelpers

private lemma pow_two_mul_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ 2 = b ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]

private lemma pow_three_mul_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ 3 = b ^ (3 * n) := by rw [← pow_mul, mul_comm n 3]

private lemma pow_sq_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ n = b ^ (n ^ 2) := by rw [← pow_mul, sq]

private lemma pow_mul_succ_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ (n + 1) = b ^ (n * (n + 1)) := by rw [← pow_mul]

/-- Characterization of a degree-`2` homogeneous linear recurrence `IsHomogRecurrence 2 ![α₁, α₂] s`
as `s (n + 2) + α₁ * s (n + 1) + α₂ * s n = 0` for all `n : ℕ`. -/
theorem isHomogRecurrence_two_iff {R : Type*} [Ring R] (α₁ α₂ : R) (s : ℕ → R) :
    IsHomogRecurrence 2 ![α₁, α₂] s ↔
      ∀ n : ℕ, s (n + 2) + α₁ * s (n + 1) + α₂ * s n = 0 := by
  simp [isHomogRecurrence_iff, Fin.sum_univ_two, add_assoc]

/-- Evaluation formula for `recurrencePoly 2 ![α₁, α₂]` over a commutative ring. -/
theorem eval_recurrencePoly_two {R : Type*} [CommRing R] (α₁ α₂ x : R) :
    (recurrencePoly 2 ![α₁, α₂]).eval x = x ^ 2 + α₁ * x + α₂ := by
  rw [recurrencePoly_two]; simp

/-- Evaluation formula for `numPoly 2 ![α₁, α₂] s` over a commutative ring. -/
theorem eval_numPoly_two {R : Type*} [CommRing R] (α₁ α₂ : R) (s : ℕ → R) (x : R) :
    (numPoly 2 ![α₁, α₂] s).eval x = s 0 * x + (α₁ * s 0 + s 1) := by
  rw [numPoly_two]; simp only [eval_add, eval_mul, eval_C, eval_X]; ring

private lemma exists_s_lt_rpow_div_three_of_deg {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ b₁ : ℕ, 2 ≤ b₁ ∧ ∀ n : ℕ, 1 ≤ n → (s n : ℝ) < (b₁ : ℝ) ^ ((n : ℝ) / 3) := by
  obtain ⟨b₁, hb₁, hs_lt, _⟩ := exists_abs_coeff_remPoly_lt_rpow_div_three hd hs
  exact ⟨b₁, hb₁, hs_lt⟩

private lemma rpow_div_three_le_of_le {b₁ b : ℕ} (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b) {m n : ℕ}
    (hmn : m ≤ n) :
    (b₁ : ℝ) ^ ((m : ℝ) / 3) ≤ (b : ℝ) ^ ((n : ℝ) / 3) := by
  have hb₁1 : (1 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
  calc
    (b₁ : ℝ) ^ ((m : ℝ) / 3) ≤ (b₁ : ℝ) ^ ((n : ℝ) / 3) := by
        refine Real.rpow_le_rpow_of_exponent_le hb₁1 ?_
        have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith
    _ ≤ (b : ℝ) ^ ((n : ℝ) / 3) :=
        Real.rpow_le_rpow (Nat.cast_nonneg b₁) (by exact_mod_cast hb) (by positivity)

private lemma nat_lt_rpow_one_third {C0 b : ℕ} (h : C0 ^ 3 + 1 ≤ b) :
    (C0 : ℝ) < (b : ℝ) ^ ((1 : ℝ) / 3) := by
  have h1 : (C0 : ℝ) ^ 3 < (b : ℝ) := by exact_mod_cast (Nat.lt_succ_self (C0 ^ 3)).trans_le h
  have h2 : (C0 : ℝ) = ((C0 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg C0)]
    norm_num
  rw [h2]
  exact Real.rpow_lt_rpow (by positivity) h1 (by norm_num)

private lemma neg_int_lt_rpow_one_third {a : ℤ} {C0 b : ℕ} (ha : a ≤ 0)
    (hC : (-a).natAbs < C0) (h : C0 ^ 3 + 1 ≤ b) :
    (-(a : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3) := by
  have habs : ((-a).natAbs : ℤ) = -a := Int.natAbs_of_nonneg (by omega)
  have hltZ : -a < (C0 : ℤ) := by omega
  have hltR : (-(a : ℝ)) < (C0 : ℝ) := by exact_mod_cast hltZ
  exact hltR.trans (nat_lt_rpow_one_third h)

private lemma rpow_div_three_eq_Y_one_third (b n : ℕ) :
    (b : ℝ) ^ ((n : ℝ) / 3) = ((b : ℝ) ^ n) ^ ((1 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
  congr 1; ring

private lemma rpow_succ_div_three_le_Y_two_thirds {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (b : ℝ) ^ (((n : ℝ) + 1) / 3) ≤ ((b : ℝ) ^ n) ^ ((2 : ℝ) / 3) := by
  have h1 : (b : ℝ) ^ (((n : ℝ) + 1) / 3) ≤ (b : ℝ) ^ (2 * (n : ℝ) / 3) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb) ?_
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine h1.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
  congr 1; ring

private lemma exists_asymptotic_base (b₁ C0 : ℕ) (hb₁ : 2 ≤ b₁) (yMax : ℝ) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b, b₀ ≤ b → ∀ n, 1 ≤ n →
      b₁ ≤ b ∧ C0 ^ 3 + 1 ≤ b ∧ (0 : ℝ) < (b : ℝ) ∧ 1 < (b : ℝ) ^ n ∧ yMax < (b : ℝ) ^ n := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt yMax
  refine ⟨max b₁ (max (C0 ^ 3 + 1) m₀), hb₁.trans (le_max_left _ _), fun b hb n hn ↦ ?_⟩
  have hb₁_b : b₁ ≤ b := (le_max_left _ _).trans hb
  have hC0_b : C0 ^ 3 + 1 ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hm₀_b : m₀ ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hY_gt1 : 1 < (b : ℝ) ^ n := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < b)) (by omega)
  have hY_gt : yMax < (b : ℝ) ^ n :=
    (hm₀.trans_le (by exact_mod_cast hm₀_b)).trans_le
      (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega))
  exact ⟨hb₁_b, hC0_b, hb_pos, hY_gt1, hY_gt⟩

private lemma deg2_eval_map_eq (α₁ α₂ : ℤ) (b n : ℕ) :
    (((((b : ℤ) ^ n) ^ 2 + α₁ * (b : ℤ) ^ n + α₂ : ℤ) : ℝ)) =
      ((recurrencePoly 2 ![α₁, α₂]).map (Int.castRingHom ℝ)).eval ((b : ℝ) ^ n) := by
  rw [← eval_recurrencePoly_two, recurrencePoly_two]; simp


private lemma Y_rpow_mul {Y : ℝ} (hY : 0 < Y) (r : ℝ) : Y ^ r * Y = Y ^ (r + 1) := by
  nth_rw 2 [← Real.rpow_one Y]; rw [← Real.rpow_add hY]

private lemma Y_rpow_mul_sq {Y : ℝ} (hY : 0 < Y) (r : ℝ) : Y ^ r * Y ^ 2 = Y ^ (r + 2) := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_add hY]; norm_num

private lemma rpow_one_third_lt_self {Y : ℝ} (hY : 1 < Y) (r : ℝ) (hr : r < 1) : Y ^ r < Y := by
  nth_rw 2 [← Real.rpow_one Y]; exact Real.rpow_lt_rpow_of_exponent_lt hY hr

private lemma isCanonical_single (deg r : ℝ) (hr0 : 0 < r) (hrd : r < deg) :
    (⟨deg, 0, [(1, r)]⟩ : GenMonicPoly).IsCanonical := by
  rw [GenMonicPoly.isCanonical_iff]; refine ⟨by linarith, fun t ht ↦ ?_⟩
  simp only [List.mem_singleton] at ht; subst ht; exact ⟨hr0, hrd⟩

end LowDegreeHelpers

section DegreeTwo

/-- General remainder–quotient representation specialized to degree `2` with
`B(X) = X ^ 2 + α₁ * X + α₂` and `A(X) = s 0 * X + (α₁ * s 0 + s 1)`. -/
theorem modDiv_deg2_rep (α₁ α₂ : ℤ) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        (((b : ℤ) ^ Nat.ceil ((n : ℝ) / 2) +
            (b : ℤ) ^ (n ^ 2) *
              ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
          ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) /
          (b : ℤ) ^ n := by
  obtain ⟨n₀, b₀, hrep⟩ := modDiv_rep (by decide : 2 ≤ 2) ![α₁, α₂] hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_two, eval_recurrencePoly_two, pow_two_mul_nat] using hrep b hb n hn

/-- Real-floor form of `modDiv_deg2_rep`. -/
theorem floor_modDiv_deg2_rep (α₁ α₂ : ℤ) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ⌊((((((b : ℤ) ^ Nat.ceil ((n : ℝ) / 2) +
              (b : ℤ) ^ (n ^ 2) *
                ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
            ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) : ℤ) : ℝ) /
          ((b : ℝ) ^ n))⌋ := by
  obtain ⟨n₀, b₀, hrep⟩ := floor_modDiv_rep (by decide : 2 ≤ 2) ![α₁, α₂] hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_two, eval_recurrencePoly_two, pow_two_mul_nat] using hrep b hb n hn

/-- General remainder–remainder representation specialized to degree `2` with
`B(X) = X ^ 2 + α₁ * X + α₂` and `A(X) = s 0 * X + (α₁ * s 0 + s 1)`. -/
theorem modMod_deg2_rep (α₁ α₂ : ℤ) (hα₂ : α₂ ≠ 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ((((b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) * Int.sign α₂ *
              ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
          ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) %
          (b : ℤ) ^ n) /
          |α₂| := by
  have hlast : (![α₁, α₂] : Fin 2 → ℤ) ⟨2 - 1, by decide⟩ ≠ 0 := by simpa using hα₂
  obtain ⟨n₀, b₀, hrep⟩ := modMod_rep (by decide : 2 ≤ 2) ![α₁, α₂] hlast hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_two, eval_recurrencePoly_two, pow_two_mul_nat] using hrep b hb n hn

/-- Real-division form of `modMod_deg2_rep`. -/
theorem real_modMod_deg2_rep (α₁ α₂ : ℤ) (hα₂ : α₂ ≠ 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      1 / |(α₂ : ℝ)| *
        (((((b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) * Int.sign α₂ *
              ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
            ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) %
          (b : ℤ) ^ n : ℤ) : ℝ) = (s n : ℝ) := by
  have hlast : (![α₁, α₂] : Fin 2 → ℤ) ⟨2 - 1, by decide⟩ ≠ 0 := by simpa using hα₂
  obtain ⟨n₀, b₀, hrep⟩ := real_modMod_rep (by decide : 2 ≤ 2) ![α₁, α₂] hlast hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_two, eval_recurrencePoly_two, pow_two_mul_nat] using hrep b hb n hn

private lemma deg2_modDiv_mod_eq {α₁ α₂ : ℤ} {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    (x ^ n * ((s 0 : ℤ) * x + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) % (x ^ 2 + α₁ * x + α₂) =
      ((s n : ℤ) * x + (-α₂) * (s (n - 1) : ℤ)) % (x ^ 2 + α₁ * x + α₂) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hrew :
        x ^ 1 * ((s 0 : ℤ) * x + (α₁ * (s 0 : ℤ) + (s 1 : ℤ))) =
          ((s 1 : ℤ) * x + (-α₂) * (s 0 : ℤ)) + (x ^ 2 + α₁ * x + α₂) * (s 0 : ℤ) := by ring
    rw [hrew, Int.add_mul_emod_self_left, Nat.sub_self]
  · have hk : 1 ≤ n - 1 := by omega
    have hnk : n - 1 + 1 = n := by omega
    have hmod := neg_remPoly_eval_add_emod_eq (by decide : 2 ≤ 2) hs hk 0 x
    rw [zero_add, zero_sub, hnk, eval_numPoly_two, eval_recurrencePoly_two] at hmod
    have hrem := congrArg (Polynomial.eval x) (remPoly_two α₁ α₂ hs hk)
    rw [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_C, hnk] at hrem
    have hneg : -(remPoly 2 ![α₁, α₂] (fun n ↦ (s n : ℤ)) (n - 1)).eval x =
        (s n : ℤ) * x + (-α₂) * (s (n - 1) : ℤ) := by rw [hrem]; ring
    rw [hmod, hneg]

private lemma deg2_modDiv_M_nonneg {s : ℕ → ℕ} {α₂ : ℤ} {n : ℕ} {x : ℤ}
    (hr0 : 0 ≤ (-α₂) * (s (n - 1) : ℤ)) (hrx : (-α₂) * (s (n - 1) : ℤ) < x) :
    0 ≤ (s n : ℤ) * x + (-α₂) * (s (n - 1) : ℤ) :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (lt_of_le_of_lt hr0 hrx).le) hr0

/-- Bounded correction-free remainder–quotient shortcut for degree-`2` sequences of natural
numbers, valid for every `n ≥ 1` and any integer `x` satisfying the remainder inequalities. -/
theorem deg2_modDiv_of_neg_bounds {α₁ α₂ : ℤ} {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 1 ≤ n) (x : ℤ)
    (hr0 : 0 ≤ (-α₂) * (s (n - 1) : ℤ)) (hrx : (-α₂) * (s (n - 1) : ℤ) < x)
    (hMB : (s n : ℤ) * x + (-α₂) * (s (n - 1) : ℤ) < x ^ 2 + α₁ * x + α₂) :
    ((x ^ n * ((s 0 : ℤ) * x + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) % (x ^ 2 + α₁ * x + α₂)) / x =
      (s n : ℤ) :=
  remDiv_eq_of_bounds (deg2_modDiv_mod_eq hs hn x) (deg2_modDiv_M_nonneg hr0 hrx) hMB rfl hr0 hrx

/-- Real-floor form of `deg2_modDiv_of_neg_bounds`. -/
theorem floor_deg2_modDiv_of_neg_bounds {α₁ α₂ : ℤ} {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 1 ≤ n) (x : ℤ)
    (hr0 : 0 ≤ (-α₂) * (s (n - 1) : ℤ)) (hrx : (-α₂) * (s (n - 1) : ℤ) < x)
    (hMB : (s n : ℤ) * x + (-α₂) * (s (n - 1) : ℤ) < x ^ 2 + α₁ * x + α₂) :
    ⌊(((x ^ n * ((s 0 : ℤ) * x + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
        (x ^ 2 + α₁ * x + α₂) : ℤ) : ℝ) / (x : ℝ)⌋ = (s n : ℤ) :=
  floor_remDiv_eq_of_bounds (deg2_modDiv_mod_eq hs hn x)
    (deg2_modDiv_M_nonneg hr0 hrx) hMB rfl hr0 hrx

private lemma deg2_modMod_mod_eq {α₁ α₂ : ℤ} {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    (x ^ (n + 1) * ((s 0 : ℤ) * x + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) % (x ^ 2 + α₁ * x + α₂) =
      ((-α₂) * (s n : ℤ) + (s (n + 1) : ℤ) * x) % (x ^ 2 + α₁ * x + α₂) := by
  have hmod := neg_remPoly_eval_add_emod_eq (by decide : 2 ≤ 2) hs hn 0 x
  rw [zero_add, zero_sub, eval_numPoly_two, eval_recurrencePoly_two] at hmod
  have hrem := congrArg (Polynomial.eval x) (remPoly_two α₁ α₂ hs hn)
  rw [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_C] at hrem
  have hneg : -(remPoly 2 ![α₁, α₂] (fun n ↦ (s n : ℤ)) n).eval x =
      (-α₂) * (s n : ℤ) + (s (n + 1) : ℤ) * x := by rw [hrem]; ring
  rw [hmod, hneg]

private lemma deg2_modMod_M_nonneg {s : ℕ → ℕ} {α₂ : ℤ} {n : ℕ} {x : ℤ}
    (hα₂ : α₂ < 0) (hx : (-α₂) * (s n : ℤ) < x) :
    0 ≤ (-α₂) * (s n : ℤ) + (s (n + 1) : ℤ) * x := by
  have hr0 : 0 ≤ (-α₂) * (s n : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
  exact add_nonneg hr0 (mul_nonneg (Nat.cast_nonneg _) (lt_of_le_of_lt hr0 hx).le)

/-- Bounded correction-free remainder–remainder shortcut for degree-`2` sequences of natural
numbers with `α₂ < 0`, valid for every `n ≥ 1` and any integer `x` satisfying the bounds. -/
theorem deg2_modMod_of_neg_bounds {α₁ α₂ : ℤ} (hα₂ : α₂ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 1 ≤ n) (x : ℤ)
    (hx : (-α₂) * (s n : ℤ) < x)
    (hMB : (-α₂) * (s n : ℤ) + (s (n + 1) : ℤ) * x < x ^ 2 + α₁ * x + α₂) :
    (((x ^ (n + 1) * ((s 0 : ℤ) * x + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
        (x ^ 2 + α₁ * x + α₂)) % x) / (-α₂) = (s n : ℤ) :=
  remRem_eq_of_bounds (Q := (s (n + 1) : ℤ)) (deg2_modMod_mod_eq hs hn x)
    (deg2_modMod_M_nonneg hα₂ hx) hMB (by ring) (by omega) (Nat.cast_nonneg _) hx

/-- Real-division form of `deg2_modMod_of_neg_bounds`. -/
theorem real_deg2_modMod_of_neg_bounds {α₁ α₂ : ℤ} (hα₂ : α₂ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 1 ≤ n) (x : ℤ)
    (hx : (-α₂) * (s n : ℤ) < x)
    (hMB : (-α₂) * (s n : ℤ) + (s (n + 1) : ℤ) * x < x ^ 2 + α₁ * x + α₂) :
    ((((x ^ (n + 1) * ((s 0 : ℤ) * x + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
        (x ^ 2 + α₁ * x + α₂)) % x : ℤ) : ℝ) / (-(α₂ : ℝ)) = (s n : ℝ) := by
  have hreal := real_remRem_eq_of_bounds (Q := (s (n + 1) : ℤ)) (deg2_modMod_mod_eq hs hn x)
    (deg2_modMod_M_nonneg hα₂ hx) hMB (by ring) (by omega) (Nat.cast_nonneg _) hx
  rw [Int.cast_neg, Int.cast_natCast] at hreal
  exact hreal

private lemma deg2_neg_bounds_asymptotic {α₁ α₂ : ℤ} (hα₂ : α₂ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b, b₀ ≤ b → ∀ n, 1 ≤ n →
      let x : ℤ := (b : ℤ) ^ n
      0 ≤ (-α₂) * (s (n - 1) : ℤ) ∧
      (-α₂) * (s (n - 1) : ℤ) < x ∧
      (s n : ℤ) * x + (-α₂) * (s (n - 1) : ℤ) < x ^ 2 + α₁ * x + α₂ ∧
      (-α₂) * (s n : ℤ) < x ∧
      (-α₂) * (s n : ℤ) + (s (n + 1) : ℤ) * x < x ^ 2 + α₁ * x + α₂ := by
  obtain ⟨b₁, hb₁, hs_lt⟩ := exists_s_lt_rpow_div_three_of_deg (by decide : 2 ≤ 2) ![α₁, α₂] hs
  let f₁ : GenMonicPoly := ⟨4 / 3, 0, [(1, 2 / 3)]⟩
  let f₂ : GenMonicPoly := ⟨5 / 3, 0, [(1, 2 / 3)]⟩
  have hf₁_can : f₁.IsCanonical := isCanonical_single (4 / 3) (2 / 3) (by norm_num) (by norm_num)
  have hf₂_can : f₂.IsCanonical := isCanonical_single (5 / 3) (2 / 3) (by norm_num) (by norm_num)
  have hdegB : (recurrencePoly 2 ![α₁, α₂] : ℤ[X]).natDegree = 2 :=
    natDegree_recurrencePoly 2 ![α₁, α₂]
  obtain ⟨y₁, hy₁⟩ :=
    exists_eval_gt_genMonicPoly_of_monic (monic_recurrencePoly 2 ![α₁, α₂]) hf₁_can
      (by rw [hdegB]; norm_num [f₁])
  obtain ⟨y₂, hy₂⟩ :=
    exists_eval_gt_genMonicPoly_of_monic (monic_recurrencePoly 2 ![α₁, α₂]) hf₂_can
      (by rw [hdegB]; norm_num [f₂])
  let C0 : ℕ := (-α₂).natAbs + s 0 + 1
  obtain ⟨b₀, hb₀, hbase⟩ := exists_asymptotic_base b₁ C0 hb₁ (max y₁ y₂)
  refine ⟨b₀, hb₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hb₁_b, hC0_b, hb_pos, hY_gt1, hY_gt⟩ := hbase b hb n hn
  set Y : ℝ := (b : ℝ) ^ n
  have hY_pos : 0 < Y := pow_pos hb_pos n
  have hb_cast : (((b : ℤ) ^ n : ℤ) : ℝ) = Y := by push_cast; rfl
  have hα₂R : (0 : ℝ) ≤ -(α₂ : ℝ) := by exact_mod_cast (by omega : 0 ≤ -α₂)
  have hα₂_lt : (-(α₂ : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3) :=
    neg_int_lt_rpow_one_third hα₂.le (by dsimp [C0]; omega) hC0_b
  have hs0_lt : (s 0 : ℝ) < (b : ℝ) ^ ((1 : ℝ) / 3) :=
    (by exact_mod_cast (by omega : s 0 < C0) : (s 0 : ℝ) < C0).trans (nat_lt_rpow_one_third hC0_b)
  have hs_n_b : (s n : ℝ) < (b : ℝ) ^ ((n : ℝ) / 3) :=
    (hs_lt n hn).trans_le (rpow_div_three_le_of_le (by omega) hb₁_b le_rfl)
  have hs_n_lt : (s n : ℝ) < Y ^ ((1 : ℝ) / 3) :=
    hs_n_b.trans_eq (rpow_div_three_eq_Y_one_third b n)
  have hs_prev_lt : (-(α₂ : ℝ)) * (s (n - 1) : ℝ) < Y ^ ((2 : ℝ) / 3) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · calc (-(α₂ : ℝ)) * (s 0 : ℝ) < (b : ℝ) ^ ((1 : ℝ) / 3) * (b : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_lt_mul'' hα₂_lt hs0_lt hα₂R (Nat.cast_nonneg _)
        _ = (b : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hb_pos]; norm_num
        _ ≤ Y ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (Nat.cast_nonneg b)
            (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)) (by positivity)
    · have h1 :=
        (hs_lt (n - 1) (by omega)).trans_le (rpow_div_three_le_of_le (by omega) hb₁_b le_rfl)
      have hnR : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (by omega : 1 + (n - 1) = n)
      calc (-(α₂ : ℝ)) * (s (n - 1) : ℝ)
          < (b : ℝ) ^ ((1 : ℝ) / 3) * (b : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3) :=
            mul_lt_mul'' hα₂_lt h1 hα₂R (Nat.cast_nonneg _)
        _ = (b : ℝ) ^ ((n : ℝ) / 3) := by rw [← Real.rpow_add hb_pos]; congr 1; linarith
        _ = Y ^ ((1 : ℝ) / 3) := rpow_div_three_eq_Y_one_third b n
        _ ≤ Y ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hY_gt1.le (by norm_num)
  have hs_n_mul_lt : (-(α₂ : ℝ)) * (s n : ℝ) < Y ^ ((2 : ℝ) / 3) := by
    calc (-(α₂ : ℝ)) * (s n : ℝ) < (b : ℝ) ^ ((1 : ℝ) / 3) * (b : ℝ) ^ ((n : ℝ) / 3) :=
          mul_lt_mul'' hα₂_lt hs_n_b hα₂R (Nat.cast_nonneg _)
      _ = (b : ℝ) ^ (((n : ℝ) + 1) / 3) := by rw [← Real.rpow_add hb_pos]; congr 1; ring
      _ ≤ Y ^ ((2 : ℝ) / 3) := rpow_succ_div_three_le_Y_two_thirds (by omega) hn
  have hs_succ_lt : (s (n + 1) : ℝ) < Y ^ ((2 : ℝ) / 3) := by
    have h1 :=
      (hs_lt (n + 1) (by omega)).trans_le (rpow_div_three_le_of_le (by omega) hb₁_b le_rfl)
    push_cast at h1; exact h1.trans_le (rpow_succ_div_three_le_Y_two_thirds (by omega) hn)
  have hf₁ := (hy₁ Y ((le_max_left _ _).trans_lt hY_gt)).1
  have hf₂ := (hy₂ Y ((le_max_right _ _).trans_lt hY_gt)).1
  rw [GenMonicPoly.eval_def] at hf₁ hf₂; simp [f₁] at hf₁; simp [f₂] at hf₂
  refine ⟨mul_nonneg (by omega) (Nat.cast_nonneg _), ?_, ?_, ?_, ?_⟩
  · refine (Int.cast_lt (R := ℝ)).mp ?_; push_cast [hb_cast]
    exact hs_prev_lt.trans (rpow_one_third_lt_self hY_gt1 (2 / 3) (by norm_num))
  · refine (Int.cast_lt (R := ℝ)).mp ?_; rw [deg2_eval_map_eq]; push_cast [hb_cast]
    have hmul := (mul_lt_mul_of_pos_right hs_n_lt hY_pos).trans_eq (Y_rpow_mul hY_pos (1 / 3))
    linarith [hf₁, hs_prev_lt, hmul]
  · refine (Int.cast_lt (R := ℝ)).mp ?_; push_cast [hb_cast]
    exact hs_n_mul_lt.trans (rpow_one_third_lt_self hY_gt1 (2 / 3) (by norm_num))
  · refine (Int.cast_lt (R := ℝ)).mp ?_; rw [deg2_eval_map_eq]; push_cast [hb_cast]
    have hmul := (mul_lt_mul_of_pos_right hs_succ_lt hY_pos).trans_eq (Y_rpow_mul hY_pos (2 / 3))
    linarith [hf₂, hs_n_mul_lt, hmul]

/-- Correction-free asymptotic remainder–quotient representation for degree-`2` sequences of
natural numbers with `α₂ < 0` (valid from `n₀ = 1`). -/
theorem modDiv_deg2_neg_rep (α₁ α₂ : ℤ) (hα₂ : α₂ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, 1 ≤ n₀ ∧ ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        (((b : ℤ) ^ (n ^ 2) * ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
          ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) /
          (b : ℤ) ^ n := by
  obtain ⟨b₀, _, hbounds⟩ := deg2_neg_bounds_asymptotic hα₂ hs
  refine ⟨1, b₀, le_rfl, fun b hb n hn ↦ ?_⟩
  obtain ⟨hr0, hrx, hMB, _, _⟩ := hbounds b hb n hn
  have h := deg2_modDiv_of_neg_bounds hs hn ((b : ℤ) ^ n) hr0 hrx
    (by simpa [pow_two_mul_nat] using hMB)
  simpa [pow_sq_nat, pow_two_mul_nat] using h.symm

/-- Real-floor form of `modDiv_deg2_neg_rep`. -/
theorem floor_modDiv_deg2_neg_rep (α₁ α₂ : ℤ) (hα₂ : α₂ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, 1 ≤ n₀ ∧ ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ⌊((((((b : ℤ) ^ (n ^ 2) *
                ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
            ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) : ℤ) : ℝ) /
          ((b : ℝ) ^ n))⌋ := by
  obtain ⟨b₀, _, hbounds⟩ := deg2_neg_bounds_asymptotic hα₂ hs
  refine ⟨1, b₀, le_rfl, fun b hb n hn ↦ ?_⟩
  obtain ⟨hr0, hrx, hMB, _, _⟩ := hbounds b hb n hn
  have h := floor_deg2_modDiv_of_neg_bounds hs hn ((b : ℤ) ^ n) hr0 hrx
    (by simpa [pow_two_mul_nat] using hMB)
  simpa [pow_sq_nat, pow_two_mul_nat] using h.symm

/-- Correction-free asymptotic remainder–remainder representation for degree-`2` sequences of
natural numbers with `α₂ < 0` (valid from `n₀ = 1`). -/
theorem modMod_deg2_neg_rep (α₁ α₂ : ℤ) (hα₂ : α₂ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, 1 ≤ n₀ ∧ ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ((((b : ℤ) ^ (n * (n + 1)) *
            ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
          ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) %
          (b : ℤ) ^ n) /
          |α₂| := by
  obtain ⟨b₀, _, hbounds⟩ := deg2_neg_bounds_asymptotic hα₂ hs
  refine ⟨1, b₀, le_rfl, fun b hb n hn ↦ ?_⟩
  obtain ⟨_, _, _, hx, hMB⟩ := hbounds b hb n hn
  have h := deg2_modMod_of_neg_bounds hα₂ hs hn ((b : ℤ) ^ n) hx
    (by simpa [pow_two_mul_nat] using hMB)
  have habs : |α₂| = -α₂ := abs_of_neg hα₂
  simpa [habs, pow_mul_succ_nat, pow_two_mul_nat] using h.symm

/-- Real-division form of `modMod_deg2_neg_rep`. -/
theorem real_modMod_deg2_neg_rep (α₁ α₂ : ℤ) (hα₂ : α₂ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, 1 ≤ n₀ ∧ ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      1 / |(α₂ : ℝ)| *
        (((((b : ℤ) ^ (n * (n + 1)) *
            ((s 0 : ℤ) * (b : ℤ) ^ n + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)))) %
            ((b : ℤ) ^ (2 * n) + α₁ * (b : ℤ) ^ n + α₂)) %
          (b : ℤ) ^ n : ℤ) : ℝ) = (s n : ℝ) := by
  obtain ⟨b₀, _, hbounds⟩ := deg2_neg_bounds_asymptotic hα₂ hs
  refine ⟨1, b₀, le_rfl, fun b hb n hn ↦ ?_⟩
  obtain ⟨_, _, _, hx, hMB⟩ := hbounds b hb n hn
  have h := real_deg2_modMod_of_neg_bounds hα₂ hs hn ((b : ℤ) ^ n) hx
    (by simpa only [pow_two_mul_nat] using hMB)
  have habs : |(α₂ : ℝ)| = -(α₂ : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hα₂)
  rw [habs, one_div_mul_eq_div]
  simpa only [pow_mul_succ_nat, pow_two_mul_nat, Int.cast_pow, Int.cast_natCast] using h

end DegreeTwo

section DegreeTwoInt

/-- Explicit coefficient vector `shiftPolyCoeffs 2 ![α₁, α₂] c = ![α₁ - c, α₂ - c * α₁, -(c * α₂)]`
over a commutative ring. -/
theorem shiftPolyCoeffs_two {R : Type*} [CommRing R] (α₁ α₂ c : R) :
    shiftPolyCoeffs 2 ![α₁, α₂] c = ![α₁ - c, α₂ - c * α₁, -(c * α₂)] := by
  ext k; fin_cases k <;> simp [shiftPolyCoeffs_apply, mul_comm]

/-- Explicit factorization of the shifted degree-`3` recurrence polynomial:
`recurrencePoly 3 (shiftPolyCoeffs 2 ![α₁, α₂] c) = (X ^ 2 + C α₁ * X + C α₂) * (X - C c)`. -/
theorem recurrencePoly_shiftPolyCoeffs_two {R : Type*} [Ring R] (α₁ α₂ c : R) :
    recurrencePoly 3 (shiftPolyCoeffs 2 ![α₁, α₂] c) =
      (Polynomial.X ^ 2 + Polynomial.C α₁ * Polynomial.X + Polynomial.C α₂) *
        (Polynomial.X - Polynomial.C c) := by
  rw [recurrencePoly_shiftPolyCoeffs, recurrencePoly_two]

/-- Simplified explicit numerator polynomial for the shifted sequence `m ↦ s m + c ^ (m + 1)`
associated to a degree-`2` recurrence `![α₁, α₂]` over a commutative ring. -/
theorem numPoly_shiftPolyCoeffs_two {R : Type*} [CommRing R] (α₁ α₂ c : R) (s : ℕ → R) :
    numPoly 3 (shiftPolyCoeffs 2 ![α₁, α₂] c) (fun m ↦ s m + c ^ (m + 1)) =
      Polynomial.C (s 0 + c) * Polynomial.X ^ 2 +
        Polynomial.C (α₁ * (s 0 + c) + (s 1 - s 0 * c)) * Polynomial.X +
        Polynomial.C (α₂ * (s 0 + c) + α₁ * (s 1 - s 0 * c) + (s 2 - s 1 * c)) := by
  rw [shiftPolyCoeffs_two, numPoly_three]; simp only [zero_add, pow_one]
  rw [show s 1 + c ^ (1 + 1) + (α₁ - c) * (s 0 + c) = α₁ * (s 0 + c) + (s 1 - s 0 * c) by ring,
    show s 2 + c ^ (2 + 1) + (α₁ - c) * (s 1 + c ^ (1 + 1)) + (α₂ - c * α₁) * (s 0 + c) =
      α₂ * (s 0 + c) + α₁ * (s 1 - s 0 * c) + (s 2 - s 1 * c) by ring]

private lemma eval_recurrencePoly_shiftPolyCoeffs_two {R : Type*} [CommRing R] (α₁ α₂ c x : R) :
    (recurrencePoly 3 (shiftPolyCoeffs 2 ![α₁, α₂] c)).eval x =
      x ^ 3 + (α₁ - c) * x ^ 2 + (α₂ - c * α₁) * x - c * α₂ := by
  rw [shiftPolyCoeffs_two, recurrencePoly_three]; simp; ring

private lemma eval_numPoly_shiftPolyCoeffs_two {R : Type*} [CommRing R] (α₁ α₂ c : R)
    (s : ℕ → R) (x : R) :
    (numPoly 3 (shiftPolyCoeffs 2 ![α₁, α₂] c) (fun m ↦ s m + c ^ (m + 1))).eval x =
      (s 0 + c) * x ^ 2 + (α₁ * (s 0 + c) + (s 1 - s 0 * c)) * x +
        (α₂ * (s 0 + c) + α₁ * (s 1 - s 0 * c) + (s 2 - s 1 * c)) := by
  rw [numPoly_shiftPolyCoeffs_two]; simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]

/-- Explicit remainder–quotient representation for an arbitrary integer sequence `s : ℕ → ℤ`
satisfying a degree-`2` homogeneous linear recurrence `IsHomogRecurrence 2 ![α₁, α₂] s`, shifted
by `c ^ (n + 1)`. -/
theorem modDiv_deg2_int_rep (α₁ α₂ : ℤ) {s : ℕ → ℤ} (hs : IsHomogRecurrence 2 ![α₁, α₂] s)
    {c : ℤ} (hc0 : 0 < c) (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      s n =
        (((b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
            (b : ℤ) ^ (n ^ 2) *
              ((s 0 + c) * (b : ℤ) ^ (2 * n) +
                (α₁ * (s 0 + c) + (s 1 - s 0 * c)) * (b : ℤ) ^ n +
                (α₂ * (s 0 + c) + α₁ * (s 1 - s 0 * c) + (s 2 - s 1 * c)))) %
          ((b : ℤ) ^ (3 * n) + (α₁ - c) * (b : ℤ) ^ (2 * n) +
            (α₂ - c * α₁) * (b : ℤ) ^ n - c * α₂)) /
          (b : ℤ) ^ (2 * n) - c ^ (n + 1) := by
  obtain ⟨n₀, b₀, hrep⟩ := modDiv_int_rep (by decide : 2 ≤ 2) ![α₁, α₂] hs hc0 hc
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_shiftPolyCoeffs_two, eval_recurrencePoly_shiftPolyCoeffs_two,
    pow_two_mul_nat, pow_three_mul_nat, mul_comm n 2] using hrep b hb n hn

/-- Real-floor form of `modDiv_deg2_int_rep`. -/
theorem floor_modDiv_deg2_int_rep (α₁ α₂ : ℤ) {s : ℕ → ℤ} (hs : IsHomogRecurrence 2 ![α₁, α₂] s)
    {c : ℤ} (hc0 : 0 < c) (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      s n =
        ⌊((((((b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
              (b : ℤ) ^ (n ^ 2) *
                ((s 0 + c) * (b : ℤ) ^ (2 * n) +
                  (α₁ * (s 0 + c) + (s 1 - s 0 * c)) * (b : ℤ) ^ n +
                  (α₂ * (s 0 + c) + α₁ * (s 1 - s 0 * c) + (s 2 - s 1 * c)))) %
            ((b : ℤ) ^ (3 * n) + (α₁ - c) * (b : ℤ) ^ (2 * n) +
              (α₂ - c * α₁) * (b : ℤ) ^ n - c * α₂)) : ℤ) : ℝ) /
          ((b : ℝ) ^ (2 * n)))⌋ - c ^ (n + 1) := by
  obtain ⟨n₀, b₀, hrep⟩ := floor_modDiv_int_rep (by decide : 2 ≤ 2) ![α₁, α₂] hs hc0 hc
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa only [Nat.reduceAdd, Nat.reduceSub, Nat.add_sub_cancel, mul_one,
    eval_numPoly_shiftPolyCoeffs_two, eval_recurrencePoly_shiftPolyCoeffs_two, pow_two_mul_nat,
    pow_three_mul_nat, mul_comm n 2] using hrep b hb n hn

private lemma shiftPolyCoeffs_two_last_sign_abs (α₁ α₂ : ℤ) {c : ℤ} (hc0 : 0 < c) :
    Int.sign (shiftPolyCoeffs 2 ![α₁, α₂] c ⟨2, by decide⟩) = -Int.sign α₂ ∧
      |shiftPolyCoeffs 2 ![α₁, α₂] c ⟨2, by decide⟩| = c * |α₂| := by
  rw [shiftPolyCoeffs_two]
  have hval : (![α₁ - c, α₂ - c * α₁, -(c * α₂)] : Fin 3 → ℤ) ⟨2, by decide⟩ = -(c * α₂) := rfl
  rw [hval, Int.sign_neg, Int.sign_mul, Int.sign_eq_one_of_pos hc0, one_mul,
    abs_neg, abs_mul, abs_of_pos hc0]
  exact ⟨rfl, rfl⟩

/-- Explicit remainder–remainder representation for an arbitrary integer sequence `s : ℕ → ℤ`
satisfying a degree-`2` homogeneous linear recurrence `IsHomogRecurrence 2 ![α₁, α₂] s` with
`α₂ ≠ 0`, shifted by `c ^ (n + 1)`. -/
theorem modMod_deg2_int_rep (α₁ α₂ : ℤ) (hα₂ : α₂ ≠ 0) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] s) {c : ℤ} (hc0 : 0 < c)
    (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      s n =
        ((((b : ℤ) ^ (2 * n + Nat.ceil ((n : ℝ) / 2)) +
            (b : ℤ) ^ (n * (n + 1)) * Int.sign α₂ *
              ((s 0 + c) * (b : ℤ) ^ (2 * n) +
                (α₁ * (s 0 + c) + (s 1 - s 0 * c)) * (b : ℤ) ^ n +
                (α₂ * (s 0 + c) + α₁ * (s 1 - s 0 * c) + (s 2 - s 1 * c)))) %
          ((b : ℤ) ^ (3 * n) + (α₁ - c) * (b : ℤ) ^ (2 * n) +
            (α₂ - c * α₁) * (b : ℤ) ^ n - c * α₂)) %
          (b : ℤ) ^ n) /
          (c * |α₂|) - c ^ (n + 1) := by
  have hlast : (![α₁, α₂] : Fin 2 → ℤ) ⟨2 - 1, by decide⟩ ≠ 0 := by simpa using hα₂
  obtain ⟨n₀, b₀, hrep⟩ := modMod_int_rep (by decide : 2 ≤ 2) ![α₁, α₂] hlast hs hc0 hc
  obtain ⟨hsign, habs⟩ := shiftPolyCoeffs_two_last_sign_abs α₁ α₂ hc0
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  have h := hrep b hb n hn
  rw [hsign, habs, eval_numPoly_shiftPolyCoeffs_two, eval_recurrencePoly_shiftPolyCoeffs_two,
    pow_two_mul_nat, pow_three_mul_nat] at h
  simpa [mul_comm n 2, mul_neg, sub_neg_eq_add] using h

/-- Real-division form of `modMod_deg2_int_rep`. -/
theorem real_modMod_deg2_int_rep (α₁ α₂ : ℤ) (hα₂ : α₂ ≠ 0) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence 2 ![α₁, α₂] s) {c : ℤ} (hc0 : 0 < c)
    (hc : ∀ n : ℕ, |s n| < c ^ (n + 1)) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      1 / ((c : ℝ) * |(α₂ : ℝ)|) *
        (((((b : ℤ) ^ (2 * n + Nat.ceil ((n : ℝ) / 2)) +
            (b : ℤ) ^ (n * (n + 1)) * Int.sign α₂ *
              ((s 0 + c) * (b : ℤ) ^ (2 * n) +
                (α₁ * (s 0 + c) + (s 1 - s 0 * c)) * (b : ℤ) ^ n +
                (α₂ * (s 0 + c) + α₁ * (s 1 - s 0 * c) + (s 2 - s 1 * c)))) %
            ((b : ℤ) ^ (3 * n) + (α₁ - c) * (b : ℤ) ^ (2 * n) +
              (α₂ - c * α₁) * (b : ℤ) ^ n - c * α₂)) %
          (b : ℤ) ^ n : ℤ) : ℝ) - (c : ℝ) ^ (n + 1) = (s n : ℝ) := by
  have hlast : (![α₁, α₂] : Fin 2 → ℤ) ⟨2 - 1, by decide⟩ ≠ 0 := by simpa using hα₂
  obtain ⟨n₀, b₀, hrep⟩ := real_modMod_int_rep (by decide : 2 ≤ 2) ![α₁, α₂] hlast hs hc0 hc
  obtain ⟨hsign, habs⟩ := shiftPolyCoeffs_two_last_sign_abs α₁ α₂ hc0
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  have h := hrep b hb n hn
  rw [← Int.cast_abs, hsign, habs, eval_numPoly_shiftPolyCoeffs_two,
    eval_recurrencePoly_shiftPolyCoeffs_two, pow_two_mul_nat, pow_three_mul_nat] at h
  simp only [Int.cast_mul, Int.cast_abs, mul_comm n 2, mul_neg] at h
  rw [neg_mul, sub_neg_eq_add] at h
  exact h

end DegreeTwoInt

end Papers.arxiv_2406_06436

end
