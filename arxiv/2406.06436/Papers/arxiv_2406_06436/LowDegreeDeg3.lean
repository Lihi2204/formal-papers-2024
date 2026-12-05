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

public import Papers.arxiv_2406_06436.Representations

/-!
# Low-Degree Explicit Representations: Degree 3

This module formalizes the explicit remainder–quotient and remainder–remainder formulas for
degree-`3` C-recursive sequences over `ℕ`, including both the general representation and the
correction-free shortcut representations when `α₂ ≤ 0` and `α₃ < 0`.

## Main declarations

* `isHomogRecurrence_three_iff`, `eval_recurrencePoly_three`, `eval_numPoly_three`: degree-`3`
  recurrence and polynomial evaluation formulas.
* `modDiv_deg3_rep`, `floor_modDiv_deg3_rep`, `modMod_deg3_rep`, `real_modMod_deg3_rep`:
  general degree-`3` representations over `ℕ`.
* `deg3_modDiv_of_nonpos_neg_bounds`, `floor_deg3_modDiv_of_nonpos_neg_bounds`,
  `deg3_modMod_of_nonpos_neg_bounds`, `real_deg3_modMod_of_nonpos_neg_bounds`,
  `modDiv_deg3_nonpos_neg_rep`, `floor_modDiv_deg3_nonpos_neg_rep`,
  `modMod_deg3_nonpos_neg_rep`, `real_modMod_deg3_nonpos_neg_rep`: correction-free degree-`3`
  representations (`α₂ ≤ 0`, `α₃ < 0`).

## Source correspondence

* Section 7.2 (`arXiv:2406.06436`): `modDiv_deg3_rep`–`real_modMod_deg3_rep`,
  `deg3_modDiv_of_nonpos_neg_bounds`, `deg3_modMod_of_nonpos_neg_bounds`,
  `modDiv_deg3_nonpos_neg_rep`–`real_modMod_deg3_nonpos_neg_rep`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Filter Polynomial Topology

section Deg3Helpers

private lemma pow_two_mul_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ 2 = b ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]

private lemma pow_three_mul_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ 3 = b ^ (3 * n) := by rw [← pow_mul, mul_comm n 3]

private lemma pow_sq_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ n = b ^ (n ^ 2) := by rw [← pow_mul, sq]

private lemma pow_mul_succ_nat {R : Type*} [Monoid R] (b : R) (n : ℕ) :
    (b ^ n) ^ (n + 1) = b ^ (n * (n + 1)) := by rw [← pow_mul]

/-- Characterization of a degree-`3` homogeneous linear recurrence
`IsHomogRecurrence 3 ![α₁, α₂, α₃] s` as
`s (n + 3) + α₁ * s (n + 2) + α₂ * s (n + 1) + α₃ * s n = 0` for all `n : ℕ`. -/
theorem isHomogRecurrence_three_iff {R : Type*} [Ring R] (α₁ α₂ α₃ : R) (s : ℕ → R) :
    IsHomogRecurrence 3 ![α₁, α₂, α₃] s ↔
      ∀ n : ℕ, s (n + 3) + α₁ * s (n + 2) + α₂ * s (n + 1) + α₃ * s n = 0 := by
  simp [isHomogRecurrence_iff, Fin.sum_univ_three, add_assoc]

/-- Evaluation formula for `recurrencePoly 3 ![α₁, α₂, α₃]` over a commutative ring. -/
theorem eval_recurrencePoly_three {R : Type*} [CommRing R] (α₁ α₂ α₃ x : R) :
    (recurrencePoly 3 ![α₁, α₂, α₃]).eval x = x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃ := by
  rw [recurrencePoly_three]; simp

/-- Evaluation formula for `numPoly 3 ![α₁, α₂, α₃] s` over a commutative ring. -/
theorem eval_numPoly_three {R : Type*} [CommRing R] (α₁ α₂ α₃ : R) (s : ℕ → R) (x : R) :
    (numPoly 3 ![α₁, α₂, α₃] s).eval x =
      s 0 * x ^ 2 + (α₁ * s 0 + s 1) * x + (α₂ * s 0 + α₁ * s 1 + s 2) := by
  rw [numPoly_three]; simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring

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


private lemma deg3_eval_map_eq (α₁ α₂ α₃ : ℤ) (b n : ℕ) :
    (((((b : ℤ) ^ n) ^ 3 + α₁ * ((b : ℤ) ^ n) ^ 2 + α₂ * (b : ℤ) ^ n + α₃ : ℤ) : ℝ)) =
      ((recurrencePoly 3 ![α₁, α₂, α₃]).map (Int.castRingHom ℝ)).eval ((b : ℝ) ^ n) := by
  rw [← eval_recurrencePoly_three, recurrencePoly_three]; simp

private lemma Y_rpow_mul {Y : ℝ} (hY : 0 < Y) (r : ℝ) : Y ^ r * Y = Y ^ (r + 1) := by
  nth_rw 2 [← Real.rpow_one Y]; rw [← Real.rpow_add hY]

private lemma Y_rpow_mul_sq {Y : ℝ} (hY : 0 < Y) (r : ℝ) : Y ^ r * Y ^ 2 = Y ^ (r + 2) := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_add hY]; norm_num

private lemma rpow_one_third_lt_self {Y : ℝ} (hY : 1 < Y) (r : ℝ) (hr : r < 1) : Y ^ r < Y := by
  nth_rw 2 [← Real.rpow_one Y]; exact Real.rpow_lt_rpow_of_exponent_lt hY hr


private lemma isCanonical_pair (deg c₁ c₂ r₁ r₂ : ℝ) (hr₁0 : 0 < r₁) (hr₁d : r₁ < deg)
    (hr₂0 : 0 < r₂) (hr₂d : r₂ < deg) :
    (⟨deg, 0, [(c₁, r₁), (c₂, r₂)]⟩ : GenMonicPoly).IsCanonical := by
  rw [GenMonicPoly.isCanonical_iff]; refine ⟨by linarith, fun t ht ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩

end Deg3Helpers

section DegreeThree

/-- General remainder–quotient representation specialized to degree `3` with
`B(X) = X ^ 3 + α₁ * X ^ 2 + α₂ * X + α₃` and
`A(X) = s 0 * X ^ 2 + (α₁ * s 0 + s 1) * X + (α₂ * s 0 + α₁ * s 1 + s 2)`. -/
theorem modDiv_deg3_rep (α₁ α₂ α₃ : ℤ) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        (((b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
            (b : ℤ) ^ (n ^ 2) *
              ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
                (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
                (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
          ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) /
          (b : ℤ) ^ (2 * n) := by
  obtain ⟨n₀, b₀, hrep⟩ := modDiv_rep (by decide : 2 ≤ 3) ![α₁, α₂, α₃] hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_three, eval_recurrencePoly_three, pow_two_mul_nat, pow_three_mul_nat,
    mul_comm n 2] using hrep b hb n hn

/-- Real-floor form of `modDiv_deg3_rep`. -/
theorem floor_modDiv_deg3_rep (α₁ α₂ α₃ : ℤ) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ⌊((((((b : ℤ) ^ (n + Nat.ceil ((n : ℝ) / 2)) +
              (b : ℤ) ^ (n ^ 2) *
                ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
                  (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
                  (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
            ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) : ℤ) : ℝ) /
          ((b : ℝ) ^ (2 * n)))⌋ := by
  obtain ⟨n₀, b₀, hrep⟩ := floor_modDiv_rep (by decide : 2 ≤ 3) ![α₁, α₂, α₃] hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_three, eval_recurrencePoly_three, pow_two_mul_nat, pow_three_mul_nat,
    mul_comm n 2] using hrep b hb n hn

/-- General remainder–remainder representation specialized to degree `3` with
`B(X) = X ^ 3 + α₁ * X ^ 2 + α₂ * X + α₃` and
`A(X) = s 0 * X ^ 2 + (α₁ * s 0 + s 1) * X + (α₂ * s 0 + α₁ * s 1 + s 2)`. -/
theorem modMod_deg3_rep (α₁ α₂ α₃ : ℤ) (hα₃ : α₃ ≠ 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ((((b : ℤ) ^ (2 * n + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) * Int.sign α₃ *
              ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
                (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
                (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
          ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) %
          (b : ℤ) ^ n) /
          |α₃| := by
  have hlast : (![α₁, α₂, α₃] : Fin 3 → ℤ) ⟨3 - 1, by decide⟩ ≠ 0 := by simpa using hα₃
  obtain ⟨n₀, b₀, hrep⟩ := modMod_rep (by decide : 2 ≤ 3) ![α₁, α₂, α₃] hlast hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_three, eval_recurrencePoly_three, pow_two_mul_nat, pow_three_mul_nat,
    mul_comm n 2] using hrep b hb n hn

/-- Real-division form of `modMod_deg3_rep`. -/
theorem real_modMod_deg3_rep (α₁ α₂ α₃ : ℤ) (hα₃ : α₃ ≠ 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      1 / |(α₃ : ℝ)| *
        (((((b : ℤ) ^ (2 * n + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) * Int.sign α₃ *
              ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
                (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
                (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
            ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) %
          (b : ℤ) ^ n : ℤ) : ℝ) = (s n : ℝ) := by
  have hlast : (![α₁, α₂, α₃] : Fin 3 → ℤ) ⟨3 - 1, by decide⟩ ≠ 0 := by simpa using hα₃
  obtain ⟨n₀, b₀, hrep⟩ := real_modMod_rep (by decide : 2 ≤ 3) ![α₁, α₂, α₃] hlast hs
  refine ⟨n₀, b₀, fun b hb n hn ↦ ?_⟩
  simpa [eval_numPoly_three, eval_recurrencePoly_three, pow_two_mul_nat, pow_three_mul_nat,
    mul_comm n 2] using hrep b hb n hn

private lemma deg3_modDiv_mod_eq {α₁ α₂ α₃ : ℤ} {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 3 ≤ n) (x : ℤ) :
    (x ^ n * ((s 0 : ℤ) * x ^ 2 + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * x +
        (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) =
      ((s n : ℤ) * x ^ 2 +
          ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
          (-α₃) * (s (n - 1) : ℤ)) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) := by
  have hk : 2 ≤ n - 1 := by omega
  have hnk : n - 1 + 1 = n := by omega
  have hnk1 : n - 1 - 1 = n - 2 := by omega
  have hmod := neg_remPoly_eval_add_emod_eq (by decide : 2 ≤ 3) hs hk 0 x
  rw [zero_add, zero_sub, hnk, eval_numPoly_three, eval_recurrencePoly_three] at hmod
  have hrem := congrArg (Polynomial.eval x) (remPoly_three α₁ α₂ α₃ hs hk)
  rw [eval_add, eval_add, eval_neg, eval_mul, eval_mul, eval_C, eval_C, eval_C, eval_pow,
    eval_X, hnk, hnk1] at hrem
  have hneg : -(remPoly 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ)) (n - 1)).eval x =
      (s n : ℤ) * x ^ 2 + ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
        (-α₃) * (s (n - 1) : ℤ) := by rw [hrem]; ring
  rw [hmod, hneg]

private lemma deg3_modDiv_r_nonneg {α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0) {s : ℕ → ℕ}
    {n : ℕ} {x : ℤ} (hx : 0 < x) :
    0 ≤ ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x + (-α₃) * (s (n - 1) : ℤ) ∧
      0 ≤ (s n : ℤ) * x ^ 2 +
        ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
          (-α₃) * (s (n - 1) : ℤ) := by
  have h1 : 0 ≤ (-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ) :=
    add_nonneg (mul_nonneg (by omega) (Nat.cast_nonneg _))
      (mul_nonneg (by omega) (Nat.cast_nonneg _))
  have h2 : 0 ≤ (-α₃) * (s (n - 1) : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
  have hr0 : 0 ≤ ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
      (-α₃) * (s (n - 1) : ℤ) :=
    add_nonneg (mul_nonneg h1 hx.le) h2
  refine ⟨hr0, ?_⟩
  rw [add_assoc]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg x)) hr0

/-- Bounded correction-free remainder–quotient shortcut for degree-`3` sequences of natural
numbers with `α₂ ≤ 0` and `α₃ < 0`, valid for every `n ≥ 3` and any positive integer `x`
satisfying the remainder bounds. -/
theorem deg3_modDiv_of_nonpos_neg_bounds {α₁ α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) {n : ℕ}
    (hn : 3 ≤ n) (x : ℤ) (hx : 0 < x)
    (hrx : ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
        (-α₃) * (s (n - 1) : ℤ) < x ^ 2)
    (hMB : (s n : ℤ) * x ^ 2 +
        ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
        (-α₃) * (s (n - 1) : ℤ) < x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) :
    ((x ^ n * ((s 0 : ℤ) * x ^ 2 + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * x +
        (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃)) / x ^ 2 = (s n : ℤ) := by
  obtain ⟨hr0, hM0⟩ := deg3_modDiv_r_nonneg hα₂ hα₃ hx (s := s) (n := n)
  exact remDiv_eq_of_bounds (deg3_modDiv_mod_eq hs hn x) hM0 hMB (by ring) hr0 hrx

/-- Real-floor form of `deg3_modDiv_of_nonpos_neg_bounds`. -/
theorem floor_deg3_modDiv_of_nonpos_neg_bounds {α₁ α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) {n : ℕ}
    (hn : 3 ≤ n) (x : ℤ) (hx : 0 < x)
    (hrx : ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
        (-α₃) * (s (n - 1) : ℤ) < x ^ 2)
    (hMB : (s n : ℤ) * x ^ 2 +
        ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
        (-α₃) * (s (n - 1) : ℤ) < x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) :
    ⌊(((x ^ n * ((s 0 : ℤ) * x ^ 2 + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * x +
        (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) : ℤ) : ℝ) / ((x : ℝ) ^ 2)⌋ = (s n : ℤ) := by
  obtain ⟨hr0, hM0⟩ := deg3_modDiv_r_nonneg hα₂ hα₃ hx (s := s) (n := n)
  have hfl := floor_remDiv_eq_of_bounds (deg3_modDiv_mod_eq hs hn x) hM0 hMB (by ring) hr0 hrx
  simpa only [Int.cast_pow] using hfl

private lemma deg3_modMod_mod_eq {α₁ α₂ α₃ : ℤ} {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) {n : ℕ} (hn : 2 ≤ n) (x : ℤ) :
    (x ^ (n + 1) * ((s 0 : ℤ) * x ^ 2 + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * x +
        (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) =
      ((-α₃) * (s n : ℤ) +
          ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) * x +
          (s (n + 1) : ℤ) * x ^ 2) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) := by
  have hmod := neg_remPoly_eval_add_emod_eq (by decide : 2 ≤ 3) hs hn 0 x
  rw [zero_add, zero_sub, eval_numPoly_three, eval_recurrencePoly_three] at hmod
  have hrem := congrArg (Polynomial.eval x) (remPoly_three α₁ α₂ α₃ hs hn)
  rw [eval_add, eval_add, eval_neg, eval_mul, eval_mul, eval_C, eval_C, eval_C, eval_pow,
    eval_X] at hrem
  have hneg : -(remPoly 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ)) n).eval x =
      (-α₃) * (s n : ℤ) + ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) * x +
        (s (n + 1) : ℤ) * x ^ 2 := by rw [hrem]; ring
  rw [hmod, hneg]

private lemma deg3_modMod_M_nonneg {α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0) {s : ℕ → ℕ}
    {n : ℕ} {x : ℤ} (hx : (-α₃) * (s n : ℤ) < x) :
    0 ≤ (-α₃) * (s n : ℤ) +
      ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) * x +
      (s (n + 1) : ℤ) * x ^ 2 := by
  have h1 : 0 ≤ (-α₃) * (s n : ℤ) := mul_nonneg (by omega) (Nat.cast_nonneg _)
  have hx0 : 0 < x := lt_of_le_of_lt h1 hx
  have h2 : 0 ≤ (-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ) :=
    add_nonneg (mul_nonneg (by omega) (Nat.cast_nonneg _))
      (mul_nonneg (by omega) (Nat.cast_nonneg _))
  exact add_nonneg (add_nonneg h1 (mul_nonneg h2 hx0.le))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg x))

/-- Bounded correction-free remainder–remainder shortcut for degree-`3` sequences of natural
numbers with `α₂ ≤ 0` and `α₃ < 0`, valid for every `n ≥ 2` and any integer `x` satisfying the
bounds. -/
theorem deg3_modMod_of_nonpos_neg_bounds {α₁ α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) {n : ℕ}
    (hn : 2 ≤ n) (x : ℤ) (hx : (-α₃) * (s n : ℤ) < x)
    (hMB : (-α₃) * (s n : ℤ) + ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) * x +
        (s (n + 1) : ℤ) * x ^ 2 < x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) :
    (((x ^ (n + 1) * ((s 0 : ℤ) * x ^ 2 + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * x +
        (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃)) % x) / (-α₃) = (s n : ℤ) :=
  remRem_eq_of_bounds (Q := ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) + (s (n + 1) : ℤ) * x)
    (deg3_modMod_mod_eq hs hn x) (deg3_modMod_M_nonneg hα₂ hα₃ hx) hMB (by ring) (by omega)
    (Nat.cast_nonneg _) hx

/-- Real-division form of `deg3_modMod_of_nonpos_neg_bounds`. -/
theorem real_deg3_modMod_of_nonpos_neg_bounds {α₁ α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) {n : ℕ}
    (hn : 2 ≤ n) (x : ℤ) (hx : (-α₃) * (s n : ℤ) < x)
    (hMB : (-α₃) * (s n : ℤ) + ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) * x +
        (s (n + 1) : ℤ) * x ^ 2 < x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃) :
    ((((x ^ (n + 1) * ((s 0 : ℤ) * x ^ 2 + (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * x +
        (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
        (x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃)) % x : ℤ) : ℝ) / (-(α₃ : ℝ)) = (s n : ℝ) := by
  have hreal := real_remRem_eq_of_bounds
    (Q := ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) + (s (n + 1) : ℤ) * x)
    (deg3_modMod_mod_eq hs hn x) (deg3_modMod_M_nonneg hα₂ hα₃ hx) hMB (by ring) (by omega)
    (Nat.cast_nonneg _) hx
  rw [Int.cast_neg, Int.cast_natCast] at hreal
  exact hreal

private lemma deg3_coeff_sum_lt_rpow {α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {b : ℕ} (hC0_b : ((-α₂).natAbs + (-α₃).natAbs + 1) ^ 3 + 1 ≤ b) :
    (-(α₂ : ℝ)) + (-(α₃ : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3) ∧
      (-(α₃ : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3) := by
  have hC0_lt := nat_lt_rpow_one_third hC0_b
  have hsum : (-(α₂ : ℝ)) + (-(α₃ : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3) := by
    have ha2 : ((-α₂).natAbs : ℤ) = -α₂ := Int.natAbs_of_nonneg (by omega)
    have ha3 : ((-α₃).natAbs : ℤ) = -α₃ := Int.natAbs_of_nonneg (by omega)
    have hltZ : -α₂ + -α₃ < (((-α₂).natAbs + (-α₃).natAbs + 1 : ℕ) : ℤ) := by omega
    have hltR : (-(α₂ : ℝ)) + (-(α₃ : ℝ)) < (((-α₂).natAbs + (-α₃).natAbs + 1 : ℕ) : ℝ) := by
      rw [← Int.cast_neg, ← Int.cast_neg, ← Int.cast_add, ← Int.cast_natCast]
      exact Int.cast_lt.mpr hltZ
    exact hltR.trans hC0_lt
  have h3 : (-(α₃ : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3) := by
    have h0 : (0 : ℝ) ≤ -(α₂ : ℝ) := by exact_mod_cast (by omega : 0 ≤ -α₂)
    linarith
  exact ⟨hsum, h3⟩

private lemma deg3_lin_const_lt {α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0) {s : ℕ → ℕ}
    {b b₁ : ℕ} (hb₁ : 1 ≤ b₁) (hb₁_b : b₁ ≤ b) (hb_pos : (0 : ℝ) < (b : ℝ))
    (hs_lt : ∀ m : ℕ, 1 ≤ m → (s m : ℝ) < (b₁ : ℝ) ^ ((m : ℝ) / 3))
    (hα_sum_lt : (-(α₂ : ℝ)) + (-(α₃ : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3))
    (hα3_lt : (-(α₃ : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3))
    {k : ℕ} (hk : 2 ≤ k) :
    (-(α₂ : ℝ)) * (s k : ℝ) + (-(α₃ : ℝ)) * (s (k - 1) : ℝ) < (b : ℝ) ^ (((k : ℝ) + 1) / 3) ∧
      (-(α₃ : ℝ)) * (s k : ℝ) < (b : ℝ) ^ (((k : ℝ) + 1) / 3) := by
  have hs_k_lt : (s k : ℝ) < (b : ℝ) ^ ((k : ℝ) / 3) :=
    (hs_lt k (by omega)).trans_le (rpow_div_three_le_of_le hb₁ hb₁_b le_rfl)
  have hs_k1_lt : (s (k - 1) : ℝ) < (b : ℝ) ^ ((k : ℝ) / 3) :=
    (hs_lt (k - 1) (by omega)).trans_le (rpow_div_three_le_of_le hb₁ hb₁_b (Nat.sub_le k 1))
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ ((k : ℝ) / 3) := Real.rpow_pos_of_pos hb_pos _
  refine ⟨?_, ?_⟩
  · have hle1 : (-(α₂ : ℝ)) * (s k : ℝ) ≤ (-(α₂ : ℝ)) * (b : ℝ) ^ ((k : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hs_k_lt.le (by exact_mod_cast (by omega : 0 ≤ -α₂))
    have hlt2 : (-(α₃ : ℝ)) * (s (k - 1) : ℝ) < (-(α₃ : ℝ)) * (b : ℝ) ^ ((k : ℝ) / 3) :=
      mul_lt_mul_of_pos_left hs_k1_lt (by exact_mod_cast (by omega : 0 < -α₃))
    calc
      (-(α₂ : ℝ)) * (s k : ℝ) + (-(α₃ : ℝ)) * (s (k - 1) : ℝ)
        < (-(α₂ : ℝ) + -(α₃ : ℝ)) * (b : ℝ) ^ ((k : ℝ) / 3) := by linarith
      _ < (b : ℝ) ^ ((1 : ℝ) / 3) * (b : ℝ) ^ ((k : ℝ) / 3) :=
          mul_lt_mul_of_pos_right hα_sum_lt hpow_pos
      _ = (b : ℝ) ^ (((k : ℝ) + 1) / 3) := by rw [← Real.rpow_add hb_pos]; congr 1; ring
  · calc
      (-(α₃ : ℝ)) * (s k : ℝ) < (b : ℝ) ^ ((1 : ℝ) / 3) * (b : ℝ) ^ ((k : ℝ) / 3) :=
        mul_lt_mul'' hα3_lt hs_k_lt (by exact_mod_cast (by omega : 0 ≤ -α₃)) (Nat.cast_nonneg _)
      _ = (b : ℝ) ^ (((k : ℝ) + 1) / 3) := by rw [← Real.rpow_add hb_pos]; congr 1; ring

private lemma deg3_nonpos_neg_modDiv_asymptotic {α₁ α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b, b₀ ≤ b → ∀ n, 3 ≤ n →
      let x : ℤ := (b : ℤ) ^ n
      0 < x ∧
      ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
        (-α₃) * (s (n - 1) : ℤ) < x ^ 2 ∧
      (s n : ℤ) * x ^ 2 +
        ((-α₂) * (s (n - 1) : ℤ) + (-α₃) * (s (n - 2) : ℤ)) * x +
        (-α₃) * (s (n - 1) : ℤ) < x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃ := by
  obtain ⟨b₁, hb₁, hs_lt⟩ := exists_s_lt_rpow_div_three_of_deg (by decide : 2 ≤ 3) ![α₁, α₂, α₃] hs
  let f₁ : GenMonicPoly := ⟨7 / 3, 0, [(1, 4 / 3), (1, 1 / 3)]⟩
  let g₁ : GenMonicPoly := ⟨2, 0, [(-1, 4 / 3), (-1, 1 / 3)]⟩
  have hf₁_can : f₁.IsCanonical :=
    isCanonical_pair (7 / 3) 1 1 (4 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg₁_can : g₁.IsCanonical :=
    isCanonical_pair 2 (-1) (-1) (4 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdegB : (recurrencePoly 3 ![α₁, α₂, α₃] : ℤ[X]).natDegree = 3 :=
    natDegree_recurrencePoly 3 ![α₁, α₂, α₃]
  obtain ⟨y₁, hy₁⟩ :=
    exists_eval_gt_genMonicPoly_of_monic (monic_recurrencePoly 3 ![α₁, α₂, α₃]) hf₁_can
      (by rw [hdegB]; norm_num [f₁])
  obtain ⟨y₂, hy₂⟩ := g₁.exists_pos hg₁_can
  obtain ⟨b₀, hb₀, hbase⟩ :=
    exists_asymptotic_base b₁ ((-α₂).natAbs + (-α₃).natAbs + 1) hb₁ (max y₁ y₂)
  refine ⟨b₀, hb₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hb₁_b, hC0_b, hb_pos, _, hY_gt⟩ := hbase b hb n (by omega)
  set Y : ℝ := (b : ℝ) ^ n
  have hY_pos : 0 < Y := pow_pos hb_pos n
  have hb_cast : (((b : ℤ) ^ n : ℤ) : ℝ) = Y := by push_cast; rfl
  obtain ⟨hα_sum_lt, hα3_lt⟩ := deg3_coeff_sum_lt_rpow hα₂ hα₃ hC0_b
  have hs_n_lt : (s n : ℝ) < Y ^ ((1 : ℝ) / 3) :=
    ((hs_lt n (by omega)).trans_le (rpow_div_three_le_of_le (by omega) hb₁_b le_rfl)).trans_eq
      (rpow_div_three_eq_Y_one_third b n)
  obtain ⟨hlin_b, hconst_b⟩ :=
    deg3_lin_const_lt hα₂ hα₃ (by omega) hb₁_b hb_pos hs_lt hα_sum_lt hα3_lt (k := n - 1)
      (by omega)
  have hpow_eq : (b : ℝ) ^ ((((n - 1 : ℕ) : ℝ) + 1) / 3) = Y ^ ((1 : ℝ) / 3) := by
    have hnR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [hnR, rpow_div_three_eq_Y_one_third b n]
  have hlin_lt := hlin_b.trans_eq hpow_eq
  rw [show n - 1 - 1 = n - 2 by omega] at hlin_lt
  have hconst_lt := hconst_b.trans_eq hpow_eq
  have hf₁ := (hy₁ Y ((le_max_left _ _).trans_lt hY_gt)).1
  have hg₁ := hy₂ Y ((le_max_right _ _).trans_lt hY_gt)
  rw [GenMonicPoly.eval_def] at hf₁ hg₁; simp [f₁] at hf₁; simp [g₁] at hg₁
  norm_num at hconst_lt
  refine ⟨pow_pos (by exact_mod_cast (by omega : 0 < b)) n, ?_, ?_⟩
  · refine (Int.cast_lt (R := ℝ)).mp ?_; push_cast [hb_cast]
    have hmul := (mul_lt_mul_of_pos_right hlin_lt hY_pos).trans_eq (Y_rpow_mul hY_pos (1 / 3))
    norm_num at hmul; linarith [hg₁, hmul, hconst_lt]
  · refine (Int.cast_lt (R := ℝ)).mp ?_; rw [deg3_eval_map_eq]; push_cast [hb_cast]
    have hmul1 :=
      (mul_lt_mul_of_pos_right hs_n_lt (pow_pos hY_pos 2)).trans_eq (Y_rpow_mul_sq hY_pos (1 / 3))
    have hmul2 := (mul_lt_mul_of_pos_right hlin_lt hY_pos).trans_eq (Y_rpow_mul hY_pos (1 / 3))
    norm_num at hmul1 hmul2; linarith [hf₁, hmul1, hmul2, hconst_lt]

private lemma deg3_nonpos_neg_modMod_asymptotic {α₁ α₂ α₃ : ℤ} (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b, b₀ ≤ b → ∀ n, 2 ≤ n →
      let x : ℤ := (b : ℤ) ^ n
      (-α₃) * (s n : ℤ) < x ∧
      (-α₃) * (s n : ℤ) + ((-α₂) * (s n : ℤ) + (-α₃) * (s (n - 1) : ℤ)) * x +
        (s (n + 1) : ℤ) * x ^ 2 < x ^ 3 + α₁ * x ^ 2 + α₂ * x + α₃ := by
  obtain ⟨b₁, hb₁, hs_lt⟩ := exists_s_lt_rpow_div_three_of_deg (by decide : 2 ≤ 3) ![α₁, α₂, α₃] hs
  let f₂ : GenMonicPoly := ⟨8 / 3, 0, [(1, 5 / 3), (1, 2 / 3)]⟩
  have hf₂_can : f₂.IsCanonical :=
    isCanonical_pair (8 / 3) 1 1 (5 / 3) (2 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdegB : (recurrencePoly 3 ![α₁, α₂, α₃] : ℤ[X]).natDegree = 3 :=
    natDegree_recurrencePoly 3 ![α₁, α₂, α₃]
  obtain ⟨y₂, hy₂⟩ :=
    exists_eval_gt_genMonicPoly_of_monic (monic_recurrencePoly 3 ![α₁, α₂, α₃]) hf₂_can
      (by rw [hdegB]; norm_num [f₂])
  obtain ⟨b₀, hb₀, hbase⟩ := exists_asymptotic_base b₁ ((-α₂).natAbs + (-α₃).natAbs + 1) hb₁ y₂
  refine ⟨b₀, hb₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hb₁_b, hC0_b, hb_pos, hY_gt1, hY_gt⟩ := hbase b hb n (by omega)
  set Y : ℝ := (b : ℝ) ^ n
  have hY_pos : 0 < Y := pow_pos hb_pos n
  have hb_cast : (((b : ℤ) ^ n : ℤ) : ℝ) = Y := by push_cast; rfl
  obtain ⟨hα_sum_lt, hα3_lt⟩ := deg3_coeff_sum_lt_rpow hα₂ hα₃ hC0_b
  have hbn_to_Y23 : (b : ℝ) ^ (((n : ℝ) + 1) / 3) ≤ Y ^ ((2 : ℝ) / 3) :=
    rpow_succ_div_three_le_Y_two_thirds (by omega) (by omega)
  have hs_succ_lt : (s (n + 1) : ℝ) < Y ^ ((2 : ℝ) / 3) := by
    have h1 := (hs_lt (n + 1) (by omega)).trans_le (rpow_div_three_le_of_le (by omega) hb₁_b le_rfl)
    push_cast at h1; exact h1.trans_le hbn_to_Y23
  obtain ⟨hlin_b, hconst_b⟩ :=
    deg3_lin_const_lt hα₂ hα₃ (by omega) hb₁_b hb_pos hs_lt hα_sum_lt hα3_lt (k := n) hn
  have hlin_lt := hlin_b.trans_le hbn_to_Y23
  have hconst_lt := hconst_b.trans_le hbn_to_Y23
  have hf₂ := (hy₂ Y hY_gt).1
  rw [GenMonicPoly.eval_def] at hf₂; simp [f₂] at hf₂
  refine ⟨?_, ?_⟩
  · refine (Int.cast_lt (R := ℝ)).mp ?_; push_cast [hb_cast]
    exact hconst_lt.trans (rpow_one_third_lt_self hY_gt1 (2 / 3) (by norm_num))
  · refine (Int.cast_lt (R := ℝ)).mp ?_; rw [deg3_eval_map_eq]; push_cast [hb_cast]
    have hmul1 := (mul_lt_mul_of_pos_right hs_succ_lt (pow_pos hY_pos 2)).trans_eq
      (Y_rpow_mul_sq hY_pos (2 / 3))
    have hmul2 := (mul_lt_mul_of_pos_right hlin_lt hY_pos).trans_eq (Y_rpow_mul hY_pos (2 / 3))
    norm_num at hmul1 hmul2; linarith [hf₂, hmul1, hmul2, hconst_lt]

/-- Correction-free asymptotic remainder–quotient representation for degree-`3` sequences of
natural numbers with `α₂ ≤ 0` and `α₃ < 0`. -/
theorem modDiv_deg3_nonpos_neg_rep (α₁ α₂ α₃ : ℤ) (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        (((b : ℤ) ^ (n ^ 2) *
            ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
              (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
              (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
          ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) /
          (b : ℤ) ^ (2 * n) := by
  obtain ⟨b₀, _, hbounds⟩ := deg3_nonpos_neg_modDiv_asymptotic hα₂ hα₃ hs
  refine ⟨3, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hx, hrx, hMB⟩ := hbounds b hb n hn
  have h := deg3_modDiv_of_nonpos_neg_bounds hα₂ hα₃ hs hn ((b : ℤ) ^ n) hx hrx hMB
  simpa [pow_sq_nat, pow_two_mul_nat, pow_three_mul_nat] using h.symm

/-- Real-floor form of `modDiv_deg3_nonpos_neg_rep`. -/
theorem floor_modDiv_deg3_nonpos_neg_rep (α₁ α₂ α₃ : ℤ) (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ⌊((((((b : ℤ) ^ (n ^ 2) *
                ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
                  (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
                  (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
            ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) : ℤ) : ℝ) /
          ((b : ℝ) ^ (2 * n)))⌋ := by
  obtain ⟨b₀, _, hbounds⟩ := deg3_nonpos_neg_modDiv_asymptotic hα₂ hα₃ hs
  refine ⟨3, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hx, hrx, hMB⟩ := hbounds b hb n hn
  have h := floor_deg3_modDiv_of_nonpos_neg_bounds hα₂ hα₃ hs hn ((b : ℤ) ^ n) hx hrx hMB
  simpa only [pow_sq_nat, pow_two_mul_nat, pow_three_mul_nat, Int.cast_pow, Int.cast_natCast]
    using h.symm

/-- Correction-free asymptotic remainder–remainder representation for degree-`3` sequences of
natural numbers with `α₂ ≤ 0` and `α₃ < 0`. -/
theorem modMod_deg3_nonpos_neg_rep (α₁ α₂ α₃ : ℤ) (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ((((b : ℤ) ^ (n * (n + 1)) *
            ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
              (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
              (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
          ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) %
          (b : ℤ) ^ n) /
          |α₃| := by
  obtain ⟨b₀, _, hbounds⟩ := deg3_nonpos_neg_modMod_asymptotic hα₂ hα₃ hs
  refine ⟨2, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hx, hMB⟩ := hbounds b hb n hn
  have h := deg3_modMod_of_nonpos_neg_bounds hα₂ hα₃ hs hn ((b : ℤ) ^ n) hx hMB
  have habs : |α₃| = -α₃ := abs_of_neg hα₃
  simpa [habs, pow_mul_succ_nat, pow_two_mul_nat, pow_three_mul_nat] using h.symm

/-- Real-division form of `modMod_deg3_nonpos_neg_rep`. -/
theorem real_modMod_deg3_nonpos_neg_rep (α₁ α₂ α₃ : ℤ) (hα₂ : α₂ ≤ 0) (hα₃ : α₃ < 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence 3 ![α₁, α₂, α₃] (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      1 / |(α₃ : ℝ)| *
        (((((b : ℤ) ^ (n * (n + 1)) *
            ((s 0 : ℤ) * (b : ℤ) ^ (2 * n) +
              (α₁ * (s 0 : ℤ) + (s 1 : ℤ)) * (b : ℤ) ^ n +
              (α₂ * (s 0 : ℤ) + α₁ * (s 1 : ℤ) + (s 2 : ℤ)))) %
            ((b : ℤ) ^ (3 * n) + α₁ * (b : ℤ) ^ (2 * n) + α₂ * (b : ℤ) ^ n + α₃)) %
          (b : ℤ) ^ n : ℤ) : ℝ) = (s n : ℝ) := by
  obtain ⟨b₀, _, hbounds⟩ := deg3_nonpos_neg_modMod_asymptotic hα₂ hα₃ hs
  refine ⟨2, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hx, hMB⟩ := hbounds b hb n hn
  have h := real_deg3_modMod_of_nonpos_neg_bounds hα₂ hα₃ hs hn ((b : ℤ) ^ n) hx hMB
  have habs : |(α₃ : ℝ)| = -(α₃ : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hα₃)
  rw [habs, one_div_mul_eq_div]
  simpa only [pow_mul_succ_nat, pow_two_mul_nat, pow_three_mul_nat, Int.cast_pow, Int.cast_natCast]
    using h

end DegreeThree

end Papers.arxiv_2406_06436

end
