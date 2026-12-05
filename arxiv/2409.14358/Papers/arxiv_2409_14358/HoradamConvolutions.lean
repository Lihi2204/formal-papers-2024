module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Segun Olofin Akerele, Robert
   Frontczak, "Convolutions of second order sequences: A direct approach", arXiv:2409.14358
   (v1), https://arxiv.org/abs/2409.14358. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14358.Basic

import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convolutions of Two Horadam and Lucas Sequences (Section 3)

This module formalizes Section 3 of Adegoke, Akerele, and Frontczak (`arXiv:2409.14358v1`,
`main.tex:420–604`), establishing the general convolution identity for two decimated Horadam
sequences and its specializations to Lucas sequences of the first and second kinds as well as
Fibonacci, Lucas, Pell, Jacobsthal, and Jacobsthal--Lucas sequences.

## Main declarations

* `Papers.arxiv_2409_14358.gammaHoradam`: denominator factor `\gamma(r)` in Theorem 7.
* `Papers.arxiv_2409_14358.thm_rtf6ne1`: general Horadam convolution identity (Theorem 7).
* `Papers.arxiv_2409_14358.thm_lwh48n4`,
  `Papers.arxiv_2409_14358.conv_lucas_jacobsthal_r1`,
  `Papers.arxiv_2409_14358.conv_lucas_jacobsthal_r2`,
  `conv_lucas_jacobsthal_r3`: Lucas--Jacobsthal convolution (Theorem 8) and its `r = 1, 2, 3`
  instances.
* `Papers.arxiv_2409_14358.thm_fib_pell`,
  `Papers.arxiv_2409_14358.conv_fib_pell_r1`,
  `Papers.arxiv_2409_14358.conv_fib_pell_r2`,
  `Papers.arxiv_2409_14358.conv_fib_pell_r3`: Fibonacci--Pell convolution (Theorem 9) and its
  repaired `r = 1, 2, 3` instances.
* `Papers.arxiv_2409_14358.cor_4tzg84a`: convolution of two Lucas sequences of the first kind
  (Theorem 10).
* `Papers.arxiv_2409_14358.thm_pell_jacobsthal`,
  `Papers.arxiv_2409_14358.conv_pell_jacobsthal_r1`,
  `Papers.arxiv_2409_14358.conv_pell_jacobsthal_r2`,
  `Papers.arxiv_2409_14358.conv_pell_jacobsthal_r3`: Pell--Jacobsthal convolution (Theorem 11)
  and its repaired `r = 1, 2, 3` instances.
* `Papers.arxiv_2409_14358.thm_lucasV_conv`: convolution of two Lucas sequences of the second
  kind (Theorem 12).
* `Papers.arxiv_2409_14358.thm_lucas_jacobsthalLucas`,
  `Papers.arxiv_2409_14358.conv_lucas_jacobsthalLucas_r1`,
  `Papers.arxiv_2409_14358.conv_lucas_jacobsthalLucas_r2`,
  `Papers.arxiv_2409_14358.conv_lucas_jacobsthalLucas_r3`: Lucas--Jacobsthal--Lucas
  convolution (Theorem 13) and its repaired `r = 1, 2, 3` instances.

## Source correspondence

* `main.tex` (`arXiv:2409.14358v1`), Section 3 (`main.tex:420–604`).

## Formalization Notes

* In Theorem 9 (`main.tex:496`), `(-2)^r L_r^2` in `\gamma(r)` should be `(-1)^r L_r^2`; in its
  example (`main.tex:505` and `main.tex:506`), the left-hand coefficients `12` and `106` should be
  `3` and `50`, respectively.
* In Theorem 11 (`main.tex:544`), `((-1)^r - Q_r j_r + j_{2r}) J_{2r}` should have `J_r` instead
  of `J_{2r}`; in its examples (`main.tex:555–557`), `2 \sum P_k J_{n-k} = 2 J_n - J_{n+1} - P_n -
  P_{n+1}` should be `-2 \sum P_k J_{n-k} = 2 J_n + J_{n+1} - P_n - P_{n+1}`, `51 P_{2n+2}` should
  be `3 P_{2n+2}`, and `-591 P_{3n+3}` should be `+21 P_{3n+3}`.
* In Theorem 13 (`main.tex:588`), a `+` sign is missing between `2((-2)^r - j_r L_r + L_{2r})` and
  `j_r L_r - L_{2r}`; in its example (`main.tex:601`), `140 \sum L_{3k} j_{3n-3k} = 35 L_{3n} +
  L_{3n+3} + 42 j_{3n+3} - 176 j_{3n}` should be `124 \sum L_{3k} j_{3n-3k} = -35 L_{3n} -
  L_{3n+3} + 22 j_{3n+3} + 208 j_{3n}`.
-/

public section

namespace Papers.arxiv_2409_14358

open Finset LinearRecurrence

/-! ### Private decimation and small-index evaluation helpers -/

private lemma two_mul_natCast (m : ℕ) : (2 : ℤ) * m = ((2 * m : ℕ) : ℤ) := by push_cast; ring

private lemma three_mul_natCast (m : ℕ) : (3 : ℤ) * m = ((3 * m : ℕ) : ℤ) := by push_cast; ring

section PrivateHelpers

variable {K : Type*} [Field K]

private lemma neg_one_ne_zero : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero

private lemma neg_two_ne_zero [NeZero (2 : K)] : (-2 : K) ≠ 0 := by
  intro h; apply two_ne_zero (α := K); linear_combination -h

private lemma neg_one_zpow_two_mul (r : ℤ) : (-1 : K) ^ (2 * r) = 1 := by
  rw [zpow_mul, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma neg_two_zpow_two_mul (r : ℤ) : (-2 : K) ^ (2 * r) = (4 : K) ^ r := by
  rw [zpow_mul, show (-2 : K) ^ (2 : ℤ) = 4 by norm_num]

private lemma lucasVZ_two_mul {p q : K} (hq : q ≠ 0) (r : ℤ) :
    lucasVZ p q (2 * r) = lucasVZ p q r ^ 2 - 2 * q ^ r := by
  have hmul := lucasVZ_mul_eq (p := p) hq r 2
  have hstep := lucasVZ_add_two (p := lucasVZ p q r) (zpow_ne_zero r hq) 0
  rw [show (0 : ℤ) + 2 = 2 by norm_num, zero_add, lucasVZ_one, lucasVZ_zero] at hstep
  rw [show 2 * r = r * 2 by ring, ← hmul, hstep]; ring

private lemma horadamZ_two_mul [NeZero (2 : K)] (a b p : K) {q : K} (hq : q ≠ 0) (r : ℤ) :
    horadamZ a b p q (2 * r) =
      lucasVZ p q r * horadamZ a b p q r - q ^ r * horadamZ a b p q 0 := by
  have h := horadamZ_decimate_add_two a b p hq r 0
  rw [show (0 : ℤ) + 2 = 2 by norm_num, zero_add, mul_zero,
    show r * 2 = 2 * r by ring, mul_one] at h; exact h

private lemma horadamZ_three_mul [NeZero (2 : K)] (a b p : K) {q : K} (hq : q ≠ 0) (r : ℤ) :
    horadamZ a b p q (3 * r) =
      (lucasVZ p q r ^ 2 - q ^ r) * horadamZ a b p q r -
        lucasVZ p q r * q ^ r * horadamZ a b p q 0 := by
  have h := horadamZ_decimate_add_two a b p hq r 1
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    show r * 3 = 3 * r by ring, show r * 2 = 2 * r by ring, mul_one,
    horadamZ_two_mul a b p hq r] at h; linear_combination h

private lemma horadamZ_mul_natCast_add_two [NeZero (2 : K)]
    (a b p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (m : ℕ) :
    horadamZ a b p q (r * (m + 2 : ℕ)) =
      lucasVZ p q r * horadamZ a b p q (r * (m + 1 : ℕ)) -
        q ^ r * horadamZ a b p q (r * m) := by
  have h := horadamZ_decimate_add_two a b p hq r (m : ℤ)
  rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring,
    show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
  exact h

private lemma horadamZ_mul_natCast_add_three [NeZero (2 : K)]
    (a b p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (m : ℕ) :
    horadamZ a b p q (r * (m + 3 : ℕ)) =
      (lucasVZ p q r ^ 2 - q ^ r) * horadamZ a b p q (r * (m + 1 : ℕ)) -
        lucasVZ p q r * q ^ r * horadamZ a b p q (r * m) := by
  have h1 := horadamZ_mul_natCast_add_two a b p hq r (m + 1)
  have h2 := horadamZ_mul_natCast_add_two a b p hq r m
  rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h1
  linear_combination h1 + lucasVZ p q r * h2

private lemma horadamZ_conv_add_two [NeZero (2 : K)]
    (aX bX pX qX aY bY pY qY : K) (hqX : qX ≠ 0) (r : ℤ) (m : ℕ) :
    ∑ k ∈ range (m + 3),
        horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m + 2 - k : ℕ)) =
      lucasVZ pX qX r *
          (∑ k ∈ range (m + 2),
              horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m + 1 - k : ℕ)) -
            horadamZ aX bX pX qX 0 * horadamZ aY bY pY qY (r * (m + 1 : ℕ))) -
        qX ^ r *
          ∑ k ∈ range (m + 1),
            horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m - k : ℕ)) +
        horadamZ aX bX pX qX r * horadamZ aY bY pY qY (r * (m + 1 : ℕ)) +
        horadamZ aX bX pX qX 0 * horadamZ aY bY pY qY (r * (m + 2 : ℕ)) := by
  have hsplit3 :
      ∑ k ∈ range (m + 3),
          horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m + 2 - k : ℕ)) =
        (∑ k ∈ range (m + 1),
            horadamZ aX bX pX qX (r * (k + 2 : ℕ)) *
              horadamZ aY bY pY qY (r * (m - k : ℕ))) +
          horadamZ aX bX pX qX r * horadamZ aY bY pY qY (r * (m + 1 : ℕ)) +
          horadamZ aX bX pX qX 0 * horadamZ aY bY pY qY (r * (m + 2 : ℕ)) := by
    rw [sum_range_succ', sum_range_succ']
    have h1 : (m + 2 - (0 + 1) : ℕ) = m + 1 := by omega
    have h0 : (m + 2 - 0 : ℕ) = m + 2 := by omega
    simp only [Nat.cast_zero, mul_zero, h1, h0]
    have hr1 : r * ((0 + 1 : ℕ) : ℤ) = r := by push_cast; ring
    have hcongr :
        ∑ k ∈ range (m + 1),
            horadamZ aX bX pX qX (r * ((k + 1 + 1 : ℕ) : ℤ)) *
              horadamZ aY bY pY qY (r * ((m + 2 - (k + 1 + 1) : ℕ) : ℤ)) =
          ∑ k ∈ range (m + 1),
            horadamZ aX bX pX qX (r * (k + 2 : ℕ)) *
              horadamZ aY bY pY qY (r * (m - k : ℕ)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      have hk1 : k + 1 + 1 = k + 2 := by omega
      have hk2 : m + 2 - (k + 1 + 1) = m - k := by omega
      rw [hk1, hk2]
    rw [hr1, hcongr]
  have hsplit2 :
      ∑ k ∈ range (m + 2),
          horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m + 1 - k : ℕ)) =
        (∑ k ∈ range (m + 1),
            horadamZ aX bX pX qX (r * (k + 1 : ℕ)) *
              horadamZ aY bY pY qY (r * (m - k : ℕ))) +
          horadamZ aX bX pX qX 0 * horadamZ aY bY pY qY (r * (m + 1 : ℕ)) := by
    rw [sum_range_succ']
    have h0 : (m + 1 - 0 : ℕ) = m + 1 := by omega
    simp only [Nat.cast_zero, mul_zero, h0]
    refine congrArg (· + _) (sum_congr rfl fun k _ ↦ ?_)
    have hk : m + 1 - (k + 1) = m - k := by omega
    rw [hk]
  have hstep :
      ∑ k ∈ range (m + 1),
          horadamZ aX bX pX qX (r * (k + 2 : ℕ)) * horadamZ aY bY pY qY (r * (m - k : ℕ)) =
        lucasVZ pX qX r *
            (∑ k ∈ range (m + 1),
              horadamZ aX bX pX qX (r * (k + 1 : ℕ)) * horadamZ aY bY pY qY (r * (m - k : ℕ))) -
          qX ^ r *
            ∑ k ∈ range (m + 1),
              horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m - k : ℕ)) := by
    have hterm (k : ℕ) :
        horadamZ aX bX pX qX (r * (k + 2 : ℕ)) * horadamZ aY bY pY qY (r * (m - k : ℕ)) =
          lucasVZ pX qX r *
              (horadamZ aX bX pX qX (r * (k + 1 : ℕ)) *
                horadamZ aY bY pY qY (r * (m - k : ℕ))) -
            qX ^ r *
              (horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m - k : ℕ))) := by
      rw [horadamZ_mul_natCast_add_two aX bX pX hqX r k]; ring
    simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  rw [hsplit3, hstep, hsplit2]; ring

private lemma sum_decimate_two (f g : ℤ → K) (n : ℕ) :
    ∑ k ∈ range (n + 1), f (2 * k : ℕ) * g (2 * n - 2 * k : ℕ) =
      ∑ k ∈ range (n + 1), f ((2 : ℤ) * k) * g ((2 : ℤ) * (n - k : ℕ)) := by
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.mul_sub]; push_cast; ring

private lemma sum_decimate_three (f g : ℤ → K) (n : ℕ) :
    ∑ k ∈ range (n + 1), f (3 * k : ℕ) * g (3 * n - 3 * k : ℕ) =
      ∑ k ∈ range (n + 1), f ((3 : ℤ) * k) * g ((3 : ℤ) * (n - k : ℕ)) := by
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.mul_sub]; push_cast; ring

private lemma lucasUZ_small {p q : K} (hq : q ≠ 0) :
    lucasUZ p q 2 = p ∧ lucasUZ p q 3 = p ^ 2 - q ∧ lucasUZ p q 4 = p ^ 3 - 2 * p * q ∧
      lucasUZ p q 6 = p ^ 5 - 4 * p ^ 3 * q + 3 * p * q ^ 2 ∧
      lucasUZ p q 9 =
        p ^ 8 - 7 * p ^ 6 * q + 15 * p ^ 4 * q ^ 2 - 10 * p ^ 2 * q ^ 3 + q ^ 4 := by
  have h2 : lucasUZ p q 2 = p := by
    simpa [lucasUZ_one, lucasUZ_zero] using lucasUZ_add_two (p := p) hq 0
  have h3 : lucasUZ p q 3 = p ^ 2 - q := by
    have h := lucasUZ_add_two (p := p) hq 1
    rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      h2, lucasUZ_one] at h; linear_combination h
  have h4 : lucasUZ p q 4 = p ^ 3 - 2 * p * q := by
    have h := lucasUZ_add_two (p := p) hq 2
    rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
      h3, h2] at h; linear_combination h
  have h5 : lucasUZ p q 5 = p ^ 4 - 3 * p ^ 2 * q + q ^ 2 := by
    have h := lucasUZ_add_two (p := p) hq 3
    rw [show (3 : ℤ) + 2 = 5 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num,
      h4, h3] at h; linear_combination h
  have h6 : lucasUZ p q 6 = p ^ 5 - 4 * p ^ 3 * q + 3 * p * q ^ 2 := by
    have h := lucasUZ_add_two (p := p) hq 4
    rw [show (4 : ℤ) + 2 = 6 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num,
      h5, h4] at h; linear_combination h
  have h7 : lucasUZ p q 7 = p ^ 6 - 5 * p ^ 4 * q + 6 * p ^ 2 * q ^ 2 - q ^ 3 := by
    have h := lucasUZ_add_two (p := p) hq 5
    rw [show (5 : ℤ) + 2 = 7 by norm_num, show (5 : ℤ) + 1 = 6 by norm_num,
      h6, h5] at h; linear_combination h
  have h8 : lucasUZ p q 8 = p ^ 7 - 6 * p ^ 5 * q + 10 * p ^ 3 * q ^ 2 - 4 * p * q ^ 3 := by
    have h := lucasUZ_add_two (p := p) hq 6
    rw [show (6 : ℤ) + 2 = 8 by norm_num, show (6 : ℤ) + 1 = 7 by norm_num,
      h7, h6] at h; linear_combination h
  have h9 : lucasUZ p q 9 =
      p ^ 8 - 7 * p ^ 6 * q + 15 * p ^ 4 * q ^ 2 - 10 * p ^ 2 * q ^ 3 + q ^ 4 := by
    have h := lucasUZ_add_two (p := p) hq 7
    rw [show (7 : ℤ) + 2 = 9 by norm_num, show (7 : ℤ) + 1 = 8 by norm_num,
      h8, h7] at h; linear_combination h
  exact ⟨h2, h3, h4, h6, h9⟩

private lemma lucasVZ_small {p q : K} (hq : q ≠ 0) :
    lucasVZ p q 2 = p ^ 2 - 2 * q ∧ lucasVZ p q 3 = p ^ 3 - 3 * p * q ∧
      lucasVZ p q 4 = p ^ 4 - 4 * p ^ 2 * q + 2 * q ^ 2 ∧
      lucasVZ p q 6 = p ^ 6 - 6 * p ^ 4 * q + 9 * p ^ 2 * q ^ 2 - 2 * q ^ 3 ∧
      lucasVZ p q 9 =
        p ^ 9 - 9 * p ^ 7 * q + 27 * p ^ 5 * q ^ 2 - 30 * p ^ 3 * q ^ 3 + 9 * p * q ^ 4 := by
  have h2 : lucasVZ p q 2 = p ^ 2 - 2 * q := by
    have h := lucasVZ_add_two (p := p) hq 0
    simp only [zero_add, lucasVZ_one, lucasVZ_zero] at h; linear_combination h
  have h3 : lucasVZ p q 3 = p ^ 3 - 3 * p * q := by
    have h := lucasVZ_add_two (p := p) hq 1
    rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      h2, lucasVZ_one] at h; linear_combination h
  have h4 : lucasVZ p q 4 = p ^ 4 - 4 * p ^ 2 * q + 2 * q ^ 2 := by
    have h := lucasVZ_add_two (p := p) hq 2
    rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
      h3, h2] at h; linear_combination h
  have h5 : lucasVZ p q 5 = p ^ 5 - 5 * p ^ 3 * q + 5 * p * q ^ 2 := by
    have h := lucasVZ_add_two (p := p) hq 3
    rw [show (3 : ℤ) + 2 = 5 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num,
      h4, h3] at h; linear_combination h
  have h6 : lucasVZ p q 6 = p ^ 6 - 6 * p ^ 4 * q + 9 * p ^ 2 * q ^ 2 - 2 * q ^ 3 := by
    have h := lucasVZ_add_two (p := p) hq 4
    rw [show (4 : ℤ) + 2 = 6 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num,
      h5, h4] at h; linear_combination h
  have h7 : lucasVZ p q 7 = p ^ 7 - 7 * p ^ 5 * q + 14 * p ^ 3 * q ^ 2 - 7 * p * q ^ 3 := by
    have h := lucasVZ_add_two (p := p) hq 5
    rw [show (5 : ℤ) + 2 = 7 by norm_num, show (5 : ℤ) + 1 = 6 by norm_num,
      h6, h5] at h; linear_combination h
  have h8 : lucasVZ p q 8 =
      p ^ 8 - 8 * p ^ 6 * q + 20 * p ^ 4 * q ^ 2 - 16 * p ^ 2 * q ^ 3 + 2 * q ^ 4 := by
    have h := lucasVZ_add_two (p := p) hq 6
    rw [show (6 : ℤ) + 2 = 8 by norm_num, show (6 : ℤ) + 1 = 7 by norm_num,
      h7, h6] at h; linear_combination h
  have h9 : lucasVZ p q 9 =
      p ^ 9 - 9 * p ^ 7 * q + 27 * p ^ 5 * q ^ 2 - 30 * p ^ 3 * q ^ 3 + 9 * p * q ^ 4 := by
    have h := lucasVZ_add_two (p := p) hq 7
    rw [show (7 : ℤ) + 2 = 9 by norm_num, show (7 : ℤ) + 1 = 8 by norm_num,
      h8, h7] at h; linear_combination h
  exact ⟨h2, h3, h4, h6, h9⟩

private lemma fibZ_vals :
    (fibZ 1 : K) = 1 ∧ (fibZ 2 : K) = 1 ∧ (fibZ 3 : K) = 2 ∧ (fibZ (2 * 2) : K) = 3 ∧
      (fibZ (2 * 3) : K) = 8 ∧ (fibZ (3 * 2) : K) = 8 ∧ (fibZ (3 * 3) : K) = 34 := by
  obtain ⟨u2, u3, u4, u6, u9⟩ := lucasUZ_small (p := (1 : K)) (q := (-1 : K)) neg_one_ne_zero
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 3 = 6 by norm_num,
    show (3 : ℤ) * 2 = 6 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num,
    fibZ_def, lucasUZ_one, u2, u3, u4, u6, u9]
  norm_num

private lemma lucasZ_vals :
    (lucasZ 1 : K) = 1 ∧ (lucasZ 2 : K) = 3 ∧ (lucasZ 3 : K) = 4 ∧ (lucasZ (2 * 2) : K) = 7 ∧
      (lucasZ (2 * 3) : K) = 18 ∧ (lucasZ (3 * 2) : K) = 18 ∧ (lucasZ (3 * 3) : K) = 76 := by
  obtain ⟨v2, v3, v4, v6, v9⟩ := lucasVZ_small (p := (1 : K)) (q := (-1 : K)) neg_one_ne_zero
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 3 = 6 by norm_num,
    show (3 : ℤ) * 2 = 6 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num,
    lucasZ_def, lucasVZ_one, v2, v3, v4, v6, v9]
  norm_num

private lemma pellZ_vals :
    (pellZ 1 : K) = 1 ∧ (pellZ 2 : K) = 2 ∧ (pellZ 3 : K) = 5 ∧ (pellZ (2 * 2) : K) = 12 ∧
      (pellZ (2 * 3) : K) = 70 ∧ (pellZ (3 * 2) : K) = 70 ∧ (pellZ (3 * 3) : K) = 985 := by
  obtain ⟨u2, u3, u4, u6, u9⟩ := lucasUZ_small (p := (2 : K)) (q := (-1 : K)) neg_one_ne_zero
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 3 = 6 by norm_num,
    show (3 : ℤ) * 2 = 6 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num,
    pellZ_def, lucasUZ_one, u2, u3, u4, u6, u9]
  norm_num

private lemma pellLucasZ_vals :
    (pellLucasZ 1 : K) = 2 ∧ (pellLucasZ 2 : K) = 6 ∧ (pellLucasZ 3 : K) = 14 ∧
      (pellLucasZ (2 * 2) : K) = 34 ∧ (pellLucasZ (2 * 3) : K) = 198 := by
  obtain ⟨v2, v3, v4, v6, _⟩ := lucasVZ_small (p := (2 : K)) (q := (-1 : K)) neg_one_ne_zero
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 3 = 6 by norm_num,
    pellLucasZ_def, lucasVZ_one, v2, v3, v4, v6]
  norm_num

private lemma jacobsthalZ_vals [NeZero (2 : K)] :
    (jacobsthalZ 1 : K) = 1 ∧ (jacobsthalZ 2 : K) = 1 ∧ (jacobsthalZ 3 : K) = 3 ∧
      (jacobsthalZ (2 * 2) : K) = 5 ∧ (jacobsthalZ (2 * 3) : K) = 21 ∧
      (jacobsthalZ (3 * 2) : K) = 21 ∧ (jacobsthalZ (3 * 3) : K) = 171 := by
  obtain ⟨u2, u3, u4, u6, u9⟩ := lucasUZ_small (p := (1 : K)) (q := (-2 : K)) neg_two_ne_zero
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 3 = 6 by norm_num,
    show (3 : ℤ) * 2 = 6 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num,
    jacobsthalZ_def, lucasUZ_one, u2, u3, u4, u6, u9]
  norm_num

private lemma jacobsthalLucasZ_vals [NeZero (2 : K)] :
    (jacobsthalLucasZ 1 : K) = 1 ∧ (jacobsthalLucasZ 2 : K) = 5 ∧ (jacobsthalLucasZ 3 : K) = 7 ∧
      (jacobsthalLucasZ (2 * 2) : K) = 17 ∧ (jacobsthalLucasZ (2 * 3) : K) = 65 ∧
      (jacobsthalLucasZ (3 * 2) : K) = 65 ∧ (jacobsthalLucasZ (3 * 3) : K) = 511 := by
  obtain ⟨v2, v3, v4, v6, v9⟩ := lucasVZ_small (p := (1 : K)) (q := (-2 : K)) neg_two_ne_zero
  simp only [show (2 : ℤ) * 2 = 4 by norm_num, show (2 : ℤ) * 3 = 6 by norm_num,
    show (3 : ℤ) * 2 = 6 by norm_num, show (3 : ℤ) * 3 = 9 by norm_num,
    jacobsthalLucasZ_def, lucasVZ_one, v2, v3, v4, v6, v9]
  norm_num

private lemma horadamZ_natCast_eq_intCast (a b p q : ℤ) (hq : (q : K) ≠ 0) (m : ℕ) :
    horadamZ (a : K) (b : K) (p : K) (q : K) m = ((horadam a b p (-q) m : ℤ) : K) := by
  rw [horadamZ_natCast _ _ _ hq m]
  simpa using (horadam_map (Int.castRingHom K) a b p (-q) m).symm

private lemma fibZ_natCast_eq_intCast (m : ℕ) :
    (fibZ (m : ℕ) : K) = ((horadam (0 : ℤ) 1 1 1 m : ℤ) : K) := by
  have h := horadamZ_natCast_eq_intCast (K := K) 0 1 1 (-1) (by norm_num) m
  push_cast at h; rwa [horadamZ_zero_one, ← fibZ_def] at h

private lemma lucasZ_natCast_eq_intCast (m : ℕ) :
    (lucasZ (m : ℕ) : K) = ((horadam (2 : ℤ) 1 1 1 m : ℤ) : K) := by
  have h := horadamZ_natCast_eq_intCast (K := K) 2 1 1 (-1) (by norm_num) m
  push_cast at h; rwa [horadamZ_two_p 1 neg_one_ne_zero, ← lucasZ_def] at h

private lemma pellZ_natCast_eq_intCast (m : ℕ) :
    (pellZ (m : ℕ) : K) = ((horadam (0 : ℤ) 1 2 1 m : ℤ) : K) := by
  have h := horadamZ_natCast_eq_intCast (K := K) 0 1 2 (-1) (by norm_num) m
  push_cast at h; rwa [horadamZ_zero_one, ← pellZ_def] at h

private lemma jacobsthalZ_natCast_eq_intCast [NeZero (2 : K)] (m : ℕ) :
    (jacobsthalZ (m : ℕ) : K) = ((horadam (0 : ℤ) 1 1 2 m : ℤ) : K) := by
  have h := horadamZ_natCast_eq_intCast (K := K) 0 1 1 (-2) (by push_cast; exact neg_two_ne_zero) m
  push_cast at h; rwa [horadamZ_zero_one, ← jacobsthalZ_def] at h

end PrivateHelpers

/-! ### General Horadam convolution (Theorem 7) -/

section HoradamConvolution

/-- Denominator multiplier `\gamma(r)` in Theorem 7 (`\label{thm.rtf6ne1}`, `main.tex:435`):
`\gamma(r) = q_X^{2r} + q_Y^{2r} - (q_X^r + q_Y^r) V_{X,r} V_{Y,r} + q_X^r V_{Y,2r} +
q_Y^r V_{X,r}^2`. -/
@[expose] def gammaHoradam {K : Type*} [Field K] (pX qX pY qY : K) (r : ℤ) : K :=
  qX ^ (2 * r) + qY ^ (2 * r) - (qX ^ r + qY ^ r) * lucasVZ pX qX r * lucasVZ pY qY r +
    qX ^ r * lucasVZ pY qY (2 * r) + qY ^ r * lucasVZ pX qX r ^ 2

/-- Definitional unfolding of `gammaHoradam`. -/
theorem gammaHoradam_def {K : Type*} [Field K] (pX qX pY qY : K) (r : ℤ) :
    gammaHoradam pX qX pY qY r =
      qX ^ (2 * r) + qY ^ (2 * r) - (qX ^ r + qY ^ r) * lucasVZ pX qX r * lucasVZ pY qY r +
        qX ^ r * lucasVZ pY qY (2 * r) + qY ^ r * lucasVZ pX qX r ^ 2 :=
  rfl

/-- **Theorem 7 (`\label{thm.rtf6ne1}`, `main.tex:422–437`).** General convolution identity for two
decimated Horadam sequences `X_j = w_j(a_X, b_X; p_X, q_X)` and `Y_j = w_j(a_Y, b_Y; p_Y, q_Y)`
over any field `K` with `2 ≠ 0` and `q_X, q_Y ≠ 0`. -/
theorem thm_rtf6ne1 {K : Type*} [Field K] [NeZero (2 : K)]
    (aX bX pX qX aY bY pY qY : K) (hqX : qX ≠ 0) (hqY : qY ≠ 0) (r : ℤ) (n : ℕ) :
    gammaHoradam pX qX pY qY r *
        ∑ k ∈ range (n + 1),
          horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (n - k : ℕ)) =
      qX ^ r * horadamZ aX bX pX qX (r * n) *
          ((qX ^ r - lucasVZ pX qX r * lucasVZ pY qY r + lucasVZ pY qY (2 * r)) *
              horadamZ aY bY pY qY 0 +
            lucasVZ pX qX r * horadamZ aY bY pY qY r - horadamZ aY bY pY qY (2 * r)) -
        horadamZ aX bX pX qX (r * (n + 1 : ℕ)) *
          ((qX ^ r - lucasVZ pX qX r * lucasVZ pY qY r + lucasVZ pY qY (2 * r)) *
              horadamZ aY bY pY qY r +
            lucasVZ pX qX r * horadamZ aY bY pY qY (2 * r) - horadamZ aY bY pY qY (3 * r)) +
        qY ^ r * horadamZ aY bY pY qY (r * n) *
          ((qY ^ r - lucasVZ pY qY r * lucasVZ pX qX r + lucasVZ pX qX (2 * r)) *
              horadamZ aX bX pX qX 0 +
            lucasVZ pY qY r * horadamZ aX bX pX qX r - horadamZ aX bX pX qX (2 * r)) -
        horadamZ aY bY pY qY (r * (n + 1 : ℕ)) *
          ((qY ^ r - lucasVZ pY qY r * lucasVZ pX qX r + lucasVZ pX qX (2 * r)) *
              horadamZ aX bX pX qX r +
            lucasVZ pY qY r * horadamZ aX bX pX qX (2 * r) - horadamZ aX bX pX qX (3 * r)) := by
  have hqX2 : qX ^ (2 * r) = (qX ^ r) ^ 2 := by rw [mul_comm, zpow_mul]; norm_num
  have hqY2 : qY ^ (2 * r) = (qY ^ r) ^ 2 := by rw [mul_comm, zpow_mul]; norm_num
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero,
      Nat.sub_self, Nat.cast_one, mul_one]
    rw [gammaHoradam_def, hqX2, hqY2, lucasVZ_two_mul hqX r, lucasVZ_two_mul hqY r,
      horadamZ_two_mul aX bX pX hqX r, horadamZ_three_mul aX bX pX hqX r,
      horadamZ_two_mul aY bY pY hqY r, horadamZ_three_mul aY bY pY hqY r]; ring
  | one =>
    rw [show 1 + 1 = 2 by norm_num, sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one,
      Nat.sub_self, show (2 : ℕ) - 1 = 1 by norm_num]
    rw [show r * ((2 : ℕ) : ℤ) = 2 * r by push_cast; ring, gammaHoradam_def, hqX2, hqY2,
      lucasVZ_two_mul hqX r, lucasVZ_two_mul hqY r,
      horadamZ_two_mul aX bX pX hqX r, horadamZ_three_mul aX bX pX hqX r,
      horadamZ_two_mul aY bY pY hqY r, horadamZ_three_mul aY bY pY hqY r]; ring
  | more m ih0 ih1 =>
    have hrec := horadamZ_conv_add_two aX bX pX qX aY bY pY qY hqX r m
    have hlhs :
        gammaHoradam pX qX pY qY r *
            ∑ k ∈ range (m + 2 + 1),
              horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m + 2 - k : ℕ)) =
          lucasVZ pX qX r *
              (gammaHoradam pX qX pY qY r *
                ∑ k ∈ range (m + 1 + 1),
                  horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m + 1 - k : ℕ))) -
            qX ^ r *
              (gammaHoradam pX qX pY qY r *
                ∑ k ∈ range (m + 1),
                  horadamZ aX bX pX qX (r * k) * horadamZ aY bY pY qY (r * (m - k : ℕ))) +
            gammaHoradam pX qX pY qY r *
              (-lucasVZ pX qX r * horadamZ aX bX pX qX 0 *
                  horadamZ aY bY pY qY (r * (m + 1 : ℕ)) +
                horadamZ aX bX pX qX r * horadamZ aY bY pY qY (r * (m + 1 : ℕ)) +
                horadamZ aX bX pX qX 0 * horadamZ aY bY pY qY (r * (m + 2 : ℕ))) := by
      rw [show m + 2 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega, hrec]; ring
    rw [hlhs, ih1, ih0, gammaHoradam_def, hqX2, hqY2,
      lucasVZ_two_mul hqX r, lucasVZ_two_mul hqY r,
      horadamZ_two_mul aX bX pX hqX r, horadamZ_three_mul aX bX pX hqX r,
      horadamZ_two_mul aY bY pY hqY r, horadamZ_three_mul aY bY pY hqY r,
      horadamZ_mul_natCast_add_two aX bX pX hqX r m,
      horadamZ_mul_natCast_add_three aX bX pX hqX r m,
      horadamZ_mul_natCast_add_two aY bY pY hqY r m,
      horadamZ_mul_natCast_add_three aY bY pY hqY r m]; ring

end HoradamConvolution

/-! ### Lucas–Jacobsthal convolution (Theorem 8 and examples) -/

section LucasJacobsthal

/-- **Theorem 8 (`\label{thm.lwh48n4}`, `main.tex:450–464`).** Convolution of decimated Lucas and
Jacobsthal sequences `L_{rk}` and `J_{r(n-k)}`. -/
theorem thm_lwh48n4 {K : Type*} [Field K] [NeZero (2 : K)] (r : ℤ) (n : ℕ) :
    (jacobsthalLucasZ (2 * r) * (1 + (-1 : K) ^ r) +
        (-1 : K) ^ r * (2 : K) ^ r * lucasZ r * (lucasZ r - jacobsthalLucasZ r) -
        (-1 : K) ^ r * lucasZ r * jacobsthalLucasZ r) *
      ∑ k ∈ range (n + 1), (lucasZ (r * k) : K) * jacobsthalZ (r * (n - k : ℕ)) =
      (-1 : K) ^ r * (lucasZ r - jacobsthalLucasZ r) * lucasZ (r * n) * jacobsthalZ r -
        (((-1 : K) ^ r + jacobsthalLucasZ (2 * r)) * jacobsthalZ r - jacobsthalZ (3 * r)) *
          lucasZ (r * (n + 1 : ℕ)) +
        (-1 : K) ^ r * (2 : K) ^ r * jacobsthalZ (r * n) *
          ((-1 : K) ^ r * (2 : K) ^ (r + 1) - lucasZ r * jacobsthalLucasZ r + lucasZ (2 * r)) -
        (-1 : K) ^ r * jacobsthalZ (r * (n + 1 : ℕ)) *
          ((lucasZ r - 2) * jacobsthalLucasZ r + (1 - (-1 : K) ^ r) * lucasZ r) := by
  have hm1 : (-1 : K) ≠ 0 := neg_one_ne_zero
  have hm2 : (-2 : K) ≠ 0 := neg_two_ne_zero
  have h := thm_rtf6ne1 2 1 1 (-1 : K) 0 1 1 (-2 : K) hm1 hm2 r n
  simp only [horadamZ_two_p 1 hm1, horadamZ_zero_one, ← lucasZ_def, ← jacobsthalZ_def,
    ← jacobsthalLucasZ_def, lucasVZ_zero, lucasUZ_zero, gammaHoradam_def] at h
  have hj2r : (jacobsthalLucasZ (2 * r) : K) = (4 : K) ^ r + 1 := by
    have h2 : (2 : K) ^ (2 * r) = ((2 : K) ^ (2 : ℤ)) ^ r := by rw [zpow_mul]
    rw [jacobsthalLucasZ_eq_add (2 * r), h2, show (2 : K) ^ (2 : ℤ) = 4 by norm_num,
      neg_one_zpow_two_mul r]
  have hJ2r : (jacobsthalZ (2 * r) : K) = jacobsthalLucasZ r * jacobsthalZ r := by
    have h0 := horadamZ_two_mul 0 1 1 hm2 r
    simp only [horadamZ_zero_one, ← jacobsthalZ_def, ← jacobsthalLucasZ_def, lucasUZ_zero] at h0
    linear_combination h0
  have hL3r : (lucasZ (3 * r) : K) = lucasZ r * lucasZ (2 * r) - (-1 : K) ^ r * lucasZ r := by
    have h0 := horadamZ_decimate_add_two 2 1 1 hm1 r 1
    simp only [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      show r * 3 = 3 * r by ring, show r * 2 = 2 * r by ring, mul_one,
      horadamZ_two_p 1 hm1, ← lucasZ_def] at h0; exact h0
  have hL2r : (lucasZ (2 * r) : K) = lucasZ r ^ 2 - 2 * (-1 : K) ^ r := by
    rw [lucasZ_def, lucasVZ_two_mul hm1 r, ← lucasZ_def]
  have hm2r : (-2 : K) ^ r = (-1 : K) ^ r * (2 : K) ^ r := by
    rw [show (-2 : K) = (-1 : K) * 2 by norm_num, mul_zpow]
  have hm1_sq : ((-1 : K) ^ r) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ hm1, show r + r = 2 * r by ring, neg_one_zpow_two_mul]
  rw [neg_one_zpow_two_mul, neg_two_zpow_two_mul, hm2r, hJ2r, hL3r] at h
  rw [hj2r, zpow_add_one₀ two_ne_zero r]
  rw [hj2r] at h
  rw [hL2r, jacobsthalLucasZ_eq_add r] at h ⊢
  ring_nf at h ⊢
  rw [hm1_sq] at h ⊢
  linear_combination h

/-- **Example (`main.tex:472`).** At `r = 1`: `\sum_{k=0}^n L_k J_{n-k} = j_{n+1} - L_{n+1}`. -/
theorem conv_lucas_jacobsthal_r1 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ k : K) * jacobsthalZ (n - k : ℕ) =
      jacobsthalLucasZ (n + 1 : ℕ) - lucasZ (n + 1 : ℕ) := by
  have hm2 : (-2 : K) ≠ 0 := neg_two_ne_zero
  obtain ⟨hL1, hL2, _, _, _, _, _⟩ := lucasZ_vals (K := K)
  obtain ⟨hJ1, _, hJ3, _, _, _, _⟩ := jacobsthalZ_vals (K := K)
  obtain ⟨hj1, hj2, _, _, _, _, _⟩ := jacobsthalLucasZ_vals (K := K)
  have h := thm_lwh48n4 (K := K) 1 n
  simp only [one_mul, mul_one, zpow_one] at h
  rw [hL1, hL2, hJ1, hJ3, hj1, hj2, show (2 : K) ^ (1 + 1 : ℤ) = 4 by norm_num] at h
  have hj_succ : (jacobsthalLucasZ (n + 1 : ℕ) : K) =
      jacobsthalZ (n + 1 : ℕ) + 4 * jacobsthalZ n := by
    have hv := lucasVZ_eq_sub (p := (1 : K)) hm2 (n + 1 : ℕ)
    have hu := lucasUZ_add_two (p := (1 : K)) hm2 n
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring] at hv
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
      jacobsthalLucasZ_def, jacobsthalZ_def, jacobsthalZ_def]
    linear_combination hv + hu
  rw [hj_succ]; linear_combination h

private lemma conv_lucas_jacobsthal_r2_rat (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ (2 * k : ℕ) : ℚ) * jacobsthalZ (2 * n - 2 * k : ℕ) =
      jacobsthalZ (2 * n + 2 : ℕ) - fibZ (2 * n + 2 : ℕ) := by
  have hm1 : (-1 : ℚ) ≠ 0 := by norm_num
  obtain ⟨_, hL2, _, hL4, _, _, _⟩ := lucasZ_vals (K := ℚ)
  obtain ⟨_, hJ2, _, _, _, hJ6, _⟩ := jacobsthalZ_vals (K := ℚ)
  obtain ⟨_, hj2, _, hj4, _, _, _⟩ := jacobsthalLucasZ_vals (K := ℚ)
  have h := thm_lwh48n4 (K := ℚ) 2 n
  rw [hL2, hL4, hJ2, hJ6, hj2, hj4, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num,
    show (2 : ℚ) ^ (2 : ℤ) = 4 by norm_num, show (2 : ℚ) ^ (2 + 1 : ℤ) = 8 by norm_num,
    ← sum_decimate_two (lucasZ (K := ℚ)) (jacobsthalZ (K := ℚ)) n,
    two_mul_natCast n, two_mul_natCast (n + 1)] at h
  have hfib : (5 : ℚ) * fibZ (2 * n + 2 : ℕ) =
      3 * lucasZ (2 * n + 2 : ℕ) - 2 * lucasZ (2 * n : ℕ) := by
    have hd := discriminant_mul_lucasUZ_eq_sub (p := (1 : ℚ)) hm1 (2 * n + 2 : ℕ)
    have hv1 := lucasVZ_add_two (p := (1 : ℚ)) hm1 (2 * n : ℕ)
    have hv2 := lucasVZ_add_two (p := (1 : ℚ)) hm1 (2 * n + 1 : ℕ)
    rw [show ((2 * n + 2 : ℕ) : ℤ) + 1 = ((2 * n : ℕ) : ℤ) + 3 by push_cast; ring,
      show ((2 * n + 2 : ℕ) : ℤ) - 1 = ((2 * n : ℕ) : ℤ) + 1 by push_cast; ring] at hd
    rw [show ((2 * n : ℕ) : ℤ) + 2 = ((2 * n + 2 : ℕ) : ℤ) by push_cast; ring] at hv1
    rw [show ((2 * n + 1 : ℕ) : ℤ) + 2 = ((2 * n : ℕ) : ℤ) + 3 by push_cast; ring,
      show ((2 * n + 1 : ℕ) : ℤ) + 1 = ((2 * n + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((2 * n + 1 : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) + 1 by push_cast; ring] at hv2
    rw [fibZ_def, lucasZ_def, lucasZ_def]; linear_combination hd + hv2 - 2 * hv1
  linear_combination (h - hfib) / (-5)

/-- **Example (`main.tex:475`).** At `r = 2`:
`\sum_{k=0}^n L_{2k} J_{2n-2k} = J_{2n+2} - F_{2n+2}`. -/
theorem conv_lucas_jacobsthal_r2 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ (2 * k : ℕ) : K) * jacobsthalZ (2 * n - 2 * k : ℕ) =
      jacobsthalZ (2 * n + 2 : ℕ) - fibZ (2 * n + 2 : ℕ) := by
  have hq := conv_lucas_jacobsthal_r2_rat n
  simp only [lucasZ_natCast_eq_intCast, jacobsthalZ_natCast_eq_intCast,
    fibZ_natCast_eq_intCast] at hq ⊢
  norm_cast at hq
  have hK := congr_arg (Int.cast : ℤ → K) hq; push_cast at hK; exact hK

/-- **Example (`main.tex:479`).** At `r = 3` (division-free form):
`124 \sum_{k=0}^n L_{3k} J_{3n-3k} = 2 (11 J_{3n+3} + 104 J_{3n}) - 3 (7 L_{3n+3} - 3 L_{3n})`. -/
theorem conv_lucas_jacobsthal_r3 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    124 * ∑ k ∈ range (n + 1), (lucasZ (3 * k : ℕ) : K) * jacobsthalZ (3 * n - 3 * k : ℕ) =
      2 * (11 * jacobsthalZ (3 * n + 3 : ℕ) + 104 * jacobsthalZ (3 * n : ℕ)) -
        3 * (7 * lucasZ (3 * n + 3 : ℕ) - 3 * lucasZ (3 * n : ℕ)) := by
  obtain ⟨_, _, hL3, _, hL6, _, _⟩ := lucasZ_vals (K := K)
  obtain ⟨_, _, hJ3, _, _, _, hJ9⟩ := jacobsthalZ_vals (K := K)
  obtain ⟨_, _, hj3, _, hj6, _, _⟩ := jacobsthalLucasZ_vals (K := K)
  have h := thm_lwh48n4 (K := K) 3 n
  rw [hL3, hL6, hJ3, hJ9, hj3, hj6, show (-1 : K) ^ (3 : ℤ) = -1 by norm_num,
    show (2 : K) ^ (3 : ℤ) = 8 by norm_num, show (2 : K) ^ (3 + 1 : ℤ) = 16 by norm_num,
    ← sum_decimate_three (lucasZ (K := K)) (jacobsthalZ (K := K)) n,
    three_mul_natCast n, three_mul_natCast (n + 1)] at h
  linear_combination h

/-- **Example (`main.tex:479`).** Quotient form at `r = 3` when `(31 : K) ≠ 0`:
`\sum_{k=0}^n L_{3k} J_{3n-3k} = \frac{1}{62}(11 J_{3n+3} + 104 J_{3n}) -
\frac{3}{124}(7 L_{3n+3} - 3 L_{3n})`. -/
theorem conv_lucas_jacobsthal_r3_div {K : Type*} [Field K] [NeZero (2 : K)]
    (h31 : (31 : K) ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ (3 * k : ℕ) : K) * jacobsthalZ (3 * n - 3 * k : ℕ) =
      (1 / 62) * (11 * jacobsthalZ (3 * n + 3 : ℕ) + 104 * jacobsthalZ (3 * n : ℕ)) -
        (3 / 124) * (7 * lucasZ (3 * n + 3 : ℕ) - 3 * lucasZ (3 * n : ℕ)) := by
  have h62 : (62 : K) ≠ 0 := by
    rw [show (62 : K) = 2 * 31 by norm_num]; exact mul_ne_zero two_ne_zero h31
  have h124 : (124 : K) ≠ 0 := by
    rw [show (124 : K) = 2 * 62 by norm_num]; exact mul_ne_zero two_ne_zero h62
  have h := conv_lucas_jacobsthal_r3 (K := K) n
  apply mul_left_cancel₀ h124
  rw [h, show (1 / 62 : K) = 2 / 124 by field_simp; ring]; field_simp

end LucasJacobsthal

/-! ### General Lucas first-kind convolution (Theorem 10) and Fibonacci–Pell / Pell–Jacobsthal
convolutions (Theorems 9 and 11) -/

section LucasUConvolution

/-- **Theorem 10 (`\label{cor.4tzg84a}`, `main.tex:521–537`).** General convolution identity for
two decimated Lucas sequences of the first kind `U_X(p_X, q_X)` and `U_Y(p_Y, q_Y)`. -/
theorem cor_4tzg84a {K : Type*} [Field K] [NeZero (2 : K)]
    (pX qX pY qY : K) (hqX : qX ≠ 0) (hqY : qY ≠ 0) (r : ℤ) (n : ℕ) :
    gammaHoradam pX qX pY qY r *
        ∑ k ∈ range (n + 1), lucasUZ pX qX (r * k) * lucasUZ pY qY (r * (n - k : ℕ)) =
      qX ^ r * lucasUZ pX qX (r * n) *
          (lucasVZ pX qX r * lucasUZ pY qY r - lucasUZ pY qY (2 * r)) -
        lucasUZ pX qX (r * (n + 1 : ℕ)) *
          ((qX ^ r - lucasVZ pX qX r * lucasVZ pY qY r + lucasVZ pY qY (2 * r)) *
              lucasUZ pY qY r +
            lucasVZ pX qX r * lucasUZ pY qY (2 * r) - lucasUZ pY qY (3 * r)) +
        qY ^ r * lucasUZ pY qY (r * n) *
          (lucasVZ pY qY r * lucasUZ pX qX r - lucasUZ pX qX (2 * r)) -
        lucasUZ pY qY (r * (n + 1 : ℕ)) *
          ((qY ^ r - lucasVZ pY qY r * lucasVZ pX qX r + lucasVZ pX qX (2 * r)) *
              lucasUZ pX qX r +
            lucasVZ pY qY r * lucasUZ pX qX (2 * r) - lucasUZ pX qX (3 * r)) := by
  have h := thm_rtf6ne1 0 1 pX qX 0 1 pY qY hqX hqY r n
  simp only [horadamZ_zero_one, lucasUZ_zero, mul_zero, zero_add] at h; exact h

/-- **Theorem 9 (`main.tex:486–496`, repaired Erratum 3).** Convolution of decimated Fibonacci and
Pell sequences `F_{rk}` and `P_{r(n-k)}`. -/
theorem thm_fib_pell {K : Type*} [Field K] [NeZero (2 : K)] (r : ℤ) (n : ℕ) :
    (2 - ((-1 : K) ^ r + (-1 : K) ^ r) * lucasZ r * pellLucasZ r +
        (-1 : K) ^ r * pellLucasZ (2 * r) + (-1 : K) ^ r * lucasZ r ^ 2) *
      ∑ k ∈ range (n + 1), (fibZ (r * k) : K) * pellZ (r * (n - k : ℕ)) =
      (-1 : K) ^ r * fibZ (r * n) * (lucasZ r * pellZ r - pellZ (2 * r)) -
        fibZ (r * (n + 1 : ℕ)) *
          (((-1 : K) ^ r - lucasZ r * pellLucasZ r + pellLucasZ (2 * r)) * pellZ r +
            lucasZ r * pellZ (2 * r) - pellZ (3 * r)) +
        (-1 : K) ^ r * pellZ (r * n) * (pellLucasZ r * fibZ r - fibZ (2 * r)) -
        pellZ (r * (n + 1 : ℕ)) *
          (((-1 : K) ^ r - pellLucasZ r * lucasZ r + lucasZ (2 * r)) * fibZ r +
            pellLucasZ r * fibZ (2 * r) - fibZ (3 * r)) := by
  have h := cor_4tzg84a 1 (-1 : K) 2 (-1 : K) neg_one_ne_zero neg_one_ne_zero r n
  simp only [← fibZ_def, ← lucasZ_def, ← pellZ_def, ← pellLucasZ_def,
    gammaHoradam_def, neg_one_zpow_two_mul] at h
  linear_combination h

/-- **Example (`main.tex:504`).** At `r = 1`: `\sum_{k=0}^n F_k P_{n-k} = P_n - F_n`. -/
theorem conv_fib_pell_r1 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    ∑ k ∈ range (n + 1), (fibZ k : K) * pellZ (n - k : ℕ) = pellZ n - fibZ n := by
  obtain ⟨hF1, hF2, hF3, _, _, _, _⟩ := fibZ_vals (K := K)
  obtain ⟨hL1, hL2, _, _, _, _, _⟩ := lucasZ_vals (K := K)
  obtain ⟨hP1, hP2, hP3, _, _, _, _⟩ := pellZ_vals (K := K)
  obtain ⟨hQ1, hQ2, _, _, _⟩ := pellLucasZ_vals (K := K)
  have h := thm_fib_pell (K := K) 1 n
  simp only [one_mul, mul_one, zpow_one] at h
  rw [hF1, hF2, hF3, hL1, hL2, hP1, hP2, hP3, hQ1, hQ2] at h; linear_combination -h

private lemma conv_fib_pell_r2_rat (n : ℕ) :
    3 * ∑ k ∈ range (n + 1), (fibZ (2 * k : ℕ) : ℚ) * pellZ (2 * n - 2 * k : ℕ) =
      pellZ (2 * n : ℕ) - 2 * fibZ (2 * n : ℕ) := by
  obtain ⟨_, hF2, _, hF4, _, hF6, _⟩ := fibZ_vals (K := ℚ)
  obtain ⟨_, hL2, _, hL4, _, _, _⟩ := lucasZ_vals (K := ℚ)
  obtain ⟨_, hP2, _, hP4, _, hP6, _⟩ := pellZ_vals (K := ℚ)
  obtain ⟨_, hQ2, _, hQ4, _⟩ := pellLucasZ_vals (K := ℚ)
  have h := thm_fib_pell (K := ℚ) 2 n
  rw [hF2, hF4, hF6, hL2, hL4, hP2, hP4, hP6, hQ2, hQ4,
    show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num,
    ← sum_decimate_two (fibZ (K := ℚ)) (pellZ (K := ℚ)) n, two_mul_natCast n] at h
  linear_combination h / 3

/-- **Example (`main.tex:505`, repaired).** At `r = 2`:
`3 \sum_{k=0}^n F_{2k} P_{2n-2k} = P_{2n} - 2 F_{2n}`. -/
theorem conv_fib_pell_r2 {K : Type*} [Field K] (n : ℕ) :
    3 * ∑ k ∈ range (n + 1), (fibZ (2 * k : ℕ) : K) * pellZ (2 * n - 2 * k : ℕ) =
      pellZ (2 * n : ℕ) - 2 * fibZ (2 * n : ℕ) := by
  have hq := conv_fib_pell_r2_rat n
  simp only [fibZ_natCast_eq_intCast, pellZ_natCast_eq_intCast] at hq ⊢
  norm_cast at hq
  have hK := congr_arg (Int.cast : ℤ → K) hq; push_cast at hK; exact hK

/-- **Example (`main.tex:506`, repaired Erratum 3).** At `r = 3`:
`50 \sum_{k=0}^n F_{3k} P_{3n-3k} = 10 P_{3n} - 25 F_{3n}`. -/
theorem conv_fib_pell_r3 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    50 * ∑ k ∈ range (n + 1), (fibZ (3 * k : ℕ) : K) * pellZ (3 * n - 3 * k : ℕ) =
      10 * pellZ (3 * n : ℕ) - 25 * fibZ (3 * n : ℕ) := by
  obtain ⟨_, _, hF3, _, hF6, _, hF9⟩ := fibZ_vals (K := K)
  obtain ⟨_, _, hL3, _, hL6, _, _⟩ := lucasZ_vals (K := K)
  obtain ⟨_, _, hP3, _, hP6, _, hP9⟩ := pellZ_vals (K := K)
  obtain ⟨_, _, hQ3, _, hQ6⟩ := pellLucasZ_vals (K := K)
  have h := thm_fib_pell (K := K) 3 n
  rw [hF3, hF6, hF9, hL3, hL6, hP3, hP6, hP9, hQ3, hQ6,
    show (-1 : K) ^ (3 : ℤ) = -1 by norm_num,
    ← sum_decimate_three (fibZ (K := K)) (pellZ (K := K)) n, three_mul_natCast n] at h
  apply mul_left_cancel₀ (two_ne_zero (α := K)); linear_combination -h

/-- **Theorem 11 (`main.tex:542–551`, repaired Erratum 4).** Convolution of decimated Pell and
Jacobsthal sequences `P_{rk}` and `J_{r(n-k)}`. -/
theorem thm_pell_jacobsthal {K : Type*} [Field K] [NeZero (2 : K)] (r : ℤ) (n : ℕ) :
    (1 + (4 : K) ^ r - ((-1 : K) ^ r + (-2 : K) ^ r) * pellLucasZ r * jacobsthalLucasZ r +
        (-1 : K) ^ r * jacobsthalLucasZ (2 * r) + (-2 : K) ^ r * pellLucasZ r ^ 2) *
      ∑ k ∈ range (n + 1), (pellZ (r * k) : K) * jacobsthalZ (r * (n - k : ℕ)) =
      (-1 : K) ^ r * pellZ (r * n) * (pellLucasZ r * jacobsthalZ r - jacobsthalZ (2 * r)) -
        pellZ (r * (n + 1 : ℕ)) *
          (((-1 : K) ^ r - pellLucasZ r * jacobsthalLucasZ r + jacobsthalLucasZ (2 * r)) *
              jacobsthalZ r +
            pellLucasZ r * jacobsthalZ (2 * r) - jacobsthalZ (3 * r)) +
        (-2 : K) ^ r * jacobsthalZ (r * n) * (jacobsthalLucasZ r * pellZ r - pellZ (2 * r)) -
        jacobsthalZ (r * (n + 1 : ℕ)) *
          (((-2 : K) ^ r - jacobsthalLucasZ r * pellLucasZ r + pellLucasZ (2 * r)) * pellZ r +
            jacobsthalLucasZ r * pellZ (2 * r) - pellZ (3 * r)) := by
  have h := cor_4tzg84a 2 (-1 : K) 1 (-2 : K) neg_one_ne_zero neg_two_ne_zero r n
  simp only [← pellZ_def, ← pellLucasZ_def, ← jacobsthalZ_def, ← jacobsthalLucasZ_def,
    gammaHoradam_def, neg_one_zpow_two_mul, neg_two_zpow_two_mul] at h; exact h

/-- **Example (`main.tex:555`, repaired).** At `r = 1`:
`-2 \sum_{k=0}^n P_k J_{n-k} = 2 J_n + J_{n+1} - P_n - P_{n+1}`. -/
theorem conv_pell_jacobsthal_r1 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    -2 * ∑ k ∈ range (n + 1), (pellZ k : K) * jacobsthalZ (n - k : ℕ) =
      2 * jacobsthalZ n + jacobsthalZ (n + 1 : ℕ) - pellZ n - pellZ (n + 1 : ℕ) := by
  obtain ⟨hP1, hP2, hP3, _, _, _, _⟩ := pellZ_vals (K := K)
  obtain ⟨hQ1, hQ2, _, _, _⟩ := pellLucasZ_vals (K := K)
  obtain ⟨hJ1, hJ2, hJ3, _, _, _, _⟩ := jacobsthalZ_vals (K := K)
  obtain ⟨hj1, hj2, _, _, _, _, _⟩ := jacobsthalLucasZ_vals (K := K)
  have h := thm_pell_jacobsthal (K := K) 1 n
  simp only [one_mul, mul_one, zpow_one] at h
  rw [hP1, hP2, hP3, hQ1, hQ2, hJ1, hJ2, hJ3, hj1, hj2] at h; linear_combination h

private lemma conv_pell_jacobsthal_r2_rat (n : ℕ) :
    28 * ∑ k ∈ range (n + 1), (pellZ (2 * k : ℕ) : ℚ) * jacobsthalZ (2 * n - 2 * k : ℕ) =
      pellZ (2 * n : ℕ) + 3 * pellZ (2 * n + 2 : ℕ) -
        6 * jacobsthalZ (2 * n + 2 : ℕ) - 8 * jacobsthalZ (2 * n : ℕ) := by
  obtain ⟨_, hP2, _, hP4, _, hP6, _⟩ := pellZ_vals (K := ℚ)
  obtain ⟨_, hQ2, _, hQ4, _⟩ := pellLucasZ_vals (K := ℚ)
  obtain ⟨_, hJ2, _, hJ4, _, hJ6, _⟩ := jacobsthalZ_vals (K := ℚ)
  obtain ⟨_, hj2, _, hj4, _, _, _⟩ := jacobsthalLucasZ_vals (K := ℚ)
  have h := thm_pell_jacobsthal (K := ℚ) 2 n
  rw [hP2, hP4, hP6, hQ2, hQ4, hJ2, hJ4, hJ6, hj2, hj4,
    show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, show (-2 : ℚ) ^ (2 : ℤ) = 4 by norm_num,
    show (4 : ℚ) ^ (2 : ℤ) = 16 by norm_num,
    ← sum_decimate_two (pellZ (K := ℚ)) (jacobsthalZ (K := ℚ)) n,
    two_mul_natCast n, two_mul_natCast (n + 1)] at h
  linear_combination h

/-- **Example (`main.tex:556`, repaired Erratum 4).** At `r = 2`:
`28 \sum_{k=0}^n P_{2k} J_{2n-2k} = P_{2n} + 3 P_{2n+2} - 6 J_{2n+2} - 8 J_{2n}`. -/
theorem conv_pell_jacobsthal_r2 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    28 * ∑ k ∈ range (n + 1), (pellZ (2 * k : ℕ) : K) * jacobsthalZ (2 * n - 2 * k : ℕ) =
      pellZ (2 * n : ℕ) + 3 * pellZ (2 * n + 2 : ℕ) -
        6 * jacobsthalZ (2 * n + 2 : ℕ) - 8 * jacobsthalZ (2 * n : ℕ) := by
  have hq := conv_pell_jacobsthal_r2_rat n
  simp only [pellZ_natCast_eq_intCast, jacobsthalZ_natCast_eq_intCast] at hq ⊢
  norm_cast at hq
  have hK := congr_arg (Int.cast : ℤ → K) hq; push_cast at hK; exact hK

/-- **Example (`main.tex:557`, repaired Erratum 4).** At `r = 3`:
`686 \sum_{k=0}^n P_{3k} J_{3n-3k} = 21 P_{3n} + 21 P_{3n+3} - 35 J_{3n+3} - 280 J_{3n}`. -/
theorem conv_pell_jacobsthal_r3 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    686 * ∑ k ∈ range (n + 1), (pellZ (3 * k : ℕ) : K) * jacobsthalZ (3 * n - 3 * k : ℕ) =
      21 * pellZ (3 * n : ℕ) + 21 * pellZ (3 * n + 3 : ℕ) -
        35 * jacobsthalZ (3 * n + 3 : ℕ) - 280 * jacobsthalZ (3 * n : ℕ) := by
  obtain ⟨_, _, hP3, _, hP6, _, hP9⟩ := pellZ_vals (K := K)
  obtain ⟨_, _, hQ3, _, hQ6⟩ := pellLucasZ_vals (K := K)
  obtain ⟨_, _, hJ3, _, hJ6, _, hJ9⟩ := jacobsthalZ_vals (K := K)
  obtain ⟨_, _, hj3, _, hj6, _, _⟩ := jacobsthalLucasZ_vals (K := K)
  have h := thm_pell_jacobsthal (K := K) 3 n
  rw [hP3, hP6, hP9, hQ3, hQ6, hJ3, hJ6, hJ9, hj3, hj6,
    show (-1 : K) ^ (3 : ℤ) = -1 by norm_num, show (-2 : K) ^ (3 : ℤ) = -8 by norm_num,
    show (4 : K) ^ (3 : ℤ) = 64 by norm_num,
    ← sum_decimate_three (pellZ (K := K)) (jacobsthalZ (K := K)) n,
    three_mul_natCast n, three_mul_natCast (n + 1)] at h
  linear_combination -h

end LucasUConvolution

/-! ### General Lucas second-kind convolution (Theorem 12) and Lucas–Jacobsthal–Lucas
convolution (Theorem 13) -/

section LucasVConvolution

/-- **Theorem 12 (`main.tex:565–580`).** General convolution identity for two decimated Lucas
sequences of the second kind `V_X(p_X, q_X)` and `V_Y(p_Y, q_Y)`. -/
theorem thm_lucasV_conv {K : Type*} [Field K] [NeZero (2 : K)]
    (pX qX pY qY : K) (hqX : qX ≠ 0) (hqY : qY ≠ 0) (r : ℤ) (n : ℕ) :
    gammaHoradam pX qX pY qY r *
        ∑ k ∈ range (n + 1), lucasVZ pX qX (r * k) * lucasVZ pY qY (r * (n - k : ℕ)) =
      qX ^ r * lucasVZ pX qX (r * n) *
          (2 * (qX ^ r - lucasVZ pX qX r * lucasVZ pY qY r + lucasVZ pY qY (2 * r)) +
            lucasVZ pX qX r * lucasVZ pY qY r - lucasVZ pY qY (2 * r)) -
        lucasVZ pX qX (r * (n + 1 : ℕ)) *
          ((qX ^ r - lucasVZ pX qX r * lucasVZ pY qY r + lucasVZ pY qY (2 * r)) *
              lucasVZ pY qY r +
            lucasVZ pX qX r * lucasVZ pY qY (2 * r) - lucasVZ pY qY (3 * r)) +
        qY ^ r * lucasVZ pY qY (r * n) *
          (2 * (qY ^ r - lucasVZ pY qY r * lucasVZ pX qX r + lucasVZ pX qX (2 * r)) +
            lucasVZ pY qY r * lucasVZ pX qX r - lucasVZ pX qX (2 * r)) -
        lucasVZ pY qY (r * (n + 1 : ℕ)) *
          ((qY ^ r - lucasVZ pY qY r * lucasVZ pX qX r + lucasVZ pX qX (2 * r)) *
              lucasVZ pX qX r +
            lucasVZ pY qY r * lucasVZ pX qX (2 * r) - lucasVZ pX qX (3 * r)) := by
  have h := thm_rtf6ne1 2 pX pX qX 2 pY pY qY hqX hqY r n
  simp only [horadamZ_two_p _ hqX, horadamZ_two_p _ hqY, lucasVZ_zero] at h; linear_combination h

/-- **Theorem 13 (`main.tex:585–595`, repaired Erratum 5).** Convolution of decimated Lucas and
Jacobsthal--Lucas sequences `L_{rk}` and `j_{r(n-k)}`. -/
theorem thm_lucas_jacobsthalLucas {K : Type*} [Field K] [NeZero (2 : K)] (r : ℤ) (n : ℕ) :
    (1 + (4 : K) ^ r - ((-1 : K) ^ r + (-2 : K) ^ r) * lucasZ r * jacobsthalLucasZ r +
        (-1 : K) ^ r * jacobsthalLucasZ (2 * r) + (-2 : K) ^ r * lucasZ r ^ 2) *
      ∑ k ∈ range (n + 1), (lucasZ (r * k) : K) * jacobsthalLucasZ (r * (n - k : ℕ)) =
      (-1 : K) ^ r * lucasZ (r * n) *
          (2 * ((-1 : K) ^ r - lucasZ r * jacobsthalLucasZ r + jacobsthalLucasZ (2 * r)) +
            lucasZ r * jacobsthalLucasZ r - jacobsthalLucasZ (2 * r)) -
        lucasZ (r * (n + 1 : ℕ)) *
          (((-1 : K) ^ r - lucasZ r * jacobsthalLucasZ r + jacobsthalLucasZ (2 * r)) *
              jacobsthalLucasZ r +
            lucasZ r * jacobsthalLucasZ (2 * r) - jacobsthalLucasZ (3 * r)) +
        (-2 : K) ^ r * jacobsthalLucasZ (r * n) *
          (2 * ((-2 : K) ^ r - jacobsthalLucasZ r * lucasZ r + lucasZ (2 * r)) +
            jacobsthalLucasZ r * lucasZ r - lucasZ (2 * r)) -
        jacobsthalLucasZ (r * (n + 1 : ℕ)) *
          (((-2 : K) ^ r - jacobsthalLucasZ r * lucasZ r + lucasZ (2 * r)) * lucasZ r +
            jacobsthalLucasZ r * lucasZ (2 * r) - lucasZ (3 * r)) := by
  have h := thm_lucasV_conv 1 (-1 : K) 1 (-2 : K) neg_one_ne_zero neg_two_ne_zero r n
  simp only [← lucasZ_def, ← jacobsthalLucasZ_def, gammaHoradam_def,
    neg_one_zpow_two_mul, neg_two_zpow_two_mul] at h; exact h

/-- **Example (`main.tex:599`).** At `r = 1`:
`\sum_{k=0}^n L_k j_{n-k} = 4 j_n + j_{n+1} - 2 L_n - L_{n+1}`. -/
theorem conv_lucas_jacobsthalLucas_r1 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    ∑ k ∈ range (n + 1), (lucasZ k : K) * jacobsthalLucasZ (n - k : ℕ) =
      4 * jacobsthalLucasZ n + jacobsthalLucasZ (n + 1 : ℕ) -
        2 * lucasZ n - lucasZ (n + 1 : ℕ) := by
  obtain ⟨hL1, hL2, hL3, _, _, _, _⟩ := lucasZ_vals (K := K)
  obtain ⟨hj1, hj2, hj3, _, _, _, _⟩ := jacobsthalLucasZ_vals (K := K)
  have h := thm_lucas_jacobsthalLucas (K := K) 1 n
  simp only [one_mul, mul_one, zpow_one] at h
  rw [hL1, hL2, hL3, hj1, hj2, hj3] at h; linear_combination h

/-- **Example (`main.tex:600`).** At `r = 2`:
`5 \sum_{k=0}^n L_{2k} j_{2n-2k} = 5 j_{2n+2} + L_{2n+2} - 4 L_{2n}`. -/
theorem conv_lucas_jacobsthalLucas_r2 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    5 * ∑ k ∈ range (n + 1), (lucasZ (2 * k : ℕ) : K) * jacobsthalLucasZ (2 * n - 2 * k : ℕ) =
      5 * jacobsthalLucasZ (2 * n + 2 : ℕ) + lucasZ (2 * n + 2 : ℕ) - 4 * lucasZ (2 * n : ℕ) := by
  obtain ⟨_, hL2, _, hL4, _, hL6, _⟩ := lucasZ_vals (K := K)
  obtain ⟨_, hj2, _, hj4, _, hj6, _⟩ := jacobsthalLucasZ_vals (K := K)
  have h := thm_lucas_jacobsthalLucas (K := K) 2 n
  rw [hL2, hL4, hL6, hj2, hj4, hj6,
    show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, show (-2 : K) ^ (2 : ℤ) = 4 by norm_num,
    show (4 : K) ^ (2 : ℤ) = 16 by norm_num,
    ← sum_decimate_two (lucasZ (K := K)) (jacobsthalLucasZ (K := K)) n,
    two_mul_natCast n, two_mul_natCast (n + 1)] at h
  linear_combination -h

/-- **Example (`main.tex:601`, repaired Erratum 5).** At `r = 3`:
`124 \sum_{k=0}^n L_{3k} j_{3n-3k} = -35 L_{3n} - L_{3n+3} + 22 j_{3n+3} + 208 j_{3n}`. -/
theorem conv_lucas_jacobsthalLucas_r3 {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    124 * ∑ k ∈ range (n + 1), (lucasZ (3 * k : ℕ) : K) * jacobsthalLucasZ (3 * n - 3 * k : ℕ) =
      -35 * lucasZ (3 * n : ℕ) - lucasZ (3 * n + 3 : ℕ) +
        22 * jacobsthalLucasZ (3 * n + 3 : ℕ) + 208 * jacobsthalLucasZ (3 * n : ℕ) := by
  obtain ⟨_, _, hL3, _, hL6, _, hL9⟩ := lucasZ_vals (K := K)
  obtain ⟨_, _, hj3, _, hj6, _, hj9⟩ := jacobsthalLucasZ_vals (K := K)
  have h := thm_lucas_jacobsthalLucas (K := K) 3 n
  rw [hL3, hL6, hL9, hj3, hj6, hj9,
    show (-1 : K) ^ (3 : ℤ) = -1 by norm_num, show (-2 : K) ^ (3 : ℤ) = -8 by norm_num,
    show (4 : K) ^ (3 : ℤ) = 64 by norm_num,
    ← sum_decimate_three (lucasZ (K := K)) (jacobsthalLucasZ (K := K)) n,
    three_mul_natCast n, three_mul_natCast (n + 1)] at h
  linear_combination h

end LucasVConvolution

end Papers.arxiv_2409_14358
