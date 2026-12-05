module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eudes Antonio Costa and Ronaldo Antônio Santos, "Reverse Divisors and Magic Numbers",
arXiv:2404.06656 (v1), https://arxiv.org/abs/2404.06656v1 (DOI: 10.2478/rmm-2025-0012).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_06656.ReverseDivisors

import PaperLib.Data.Nat.Repunit

/-!
# Reverse Divisors, Decimal Repunits, and Perfect Squares

This module formalizes Section 5 ("Reverse divisor and square number") of Costa and Santos's paper
"Reverse Divisors and Magic Numbers" (`arXiv:2404.06656v1`). We establish non-squareness of
`10 ^ n - 1`, decimal repunits `R_n`, and decimal monodigits for `n > 1`, the decimal repunit
recurrence and Euclidean GCD law `gcd(R_m, R_n) = R_{gcd(m, n)}`, unconditional non-squareness of
products of distinct decimal repunits `R_m * R_n` and `(10 ^ m - 1) * (10 ^ n - 1)`, non-squareness
of products of distinct single-block reverse divisors and of cross-multiplier reverse-divisor
pairs, and the identity showing that `D * revNum D` is always a perfect square.

## Main declarations

- Non-squareness of `10 ^ n - 1`, repunits, and monodigits, plus the repunit recurrence:
  `Papers.arxiv_2404_06656.not_isSquare_ten_pow_sub_one_of_one_lt`,
  `Papers.arxiv_2404_06656.not_isSquare_repunit_of_one_lt`,
  `Papers.arxiv_2404_06656.not_isSquare_monodigit`,
  `Papers.arxiv_2404_06656.repunit_ten_one`,
  `Papers.arxiv_2404_06656.repunit_ten_succ`.
- Greatest common divisor and product non-squareness for decimal repunits and `10 ^ m - 1`:
  `Papers.arxiv_2404_06656.gcd_repunit_ten`,
  `Papers.arxiv_2404_06656.not_isSquare_mul_repunit_of_ne`,
  `Papers.arxiv_2404_06656.not_isSquare_mul_repunit_of_lt`,
  `Papers.arxiv_2404_06656.not_isSquare_mul_ten_pow_sub_one_of_ne`,
  `Papers.arxiv_2404_06656.not_isSquare_mul_ten_pow_sub_one_of_lt`.
- Products of reverse divisors and reversal-product squares:
  `Papers.arxiv_2404_06656.not_isSquare_mul_eleven_pow_sub_one`,
  `Papers.arxiv_2404_06656.not_isSquare_mul_twentyTwo_pow_sub_one`,
  `Papers.arxiv_2404_06656.not_isSquare_eleven_mul_twentyTwo_pow_sub_one`,
  `Papers.arxiv_2404_06656.not_isSquare_mul_of_isBasicReverseDivisor`,
  `Papers.arxiv_2404_06656.not_isSquare_mul_of_nine_of_four`,
  `Papers.arxiv_2404_06656.isSquare_mul_revNum_of_isReverseDivisor`.

## Source correspondence

- Section 5 (`\ref{SDRQM}`, lines 1146–1177): non-squareness of `10 ^ n - 1`
  (`not_isSquare_ten_pow_sub_one_of_one_lt`), non-squareness of `R_n`
  (`not_isSquare_repunit_of_one_lt`), monodigit remark (`not_isSquare_monodigit`), and repunit
  recurrence `\ref{ERb10.1}` (`repunit_ten_one`, `repunit_ten_succ`).
- Lemma `\ref{Lmdc}` (line 1180): `gcd_repunit_ten` (generalizing `m ≥ n > 0` to all `m, n : ℕ`).
- Lemma `\ref{LRmn}` (line 1198): `not_isSquare_mul_repunit_of_lt` and
  `not_isSquare_mul_repunit_of_ne`.
- Proposition `\ref{Pprimos}` (line 1211): `not_isSquare_mul_ten_pow_sub_one_of_lt` and
  `not_isSquare_mul_ten_pow_sub_one_of_ne`.
- Section 5, lines 1223–1232: `not_isSquare_mul_of_isBasicReverseDivisor`,
  `not_isSquare_mul_eleven_pow_sub_one`, `not_isSquare_mul_twentyTwo_pow_sub_one`,
  `not_isSquare_eleven_mul_twentyTwo_pow_sub_one`, `not_isSquare_mul_of_nine_of_four`, and
  `isSquare_mul_revNum_of_isReverseDivisor`.

## Formalization Notes

- In Equation `\ref{ERb10.1}` (`arXiv:2404.06656v1`, line 1176), `R_{n + 1} = 10 * R_n + 1` is
  printed with side condition `n > 1` rather than `n ≥ 1`; `repunit_ten_succ` holds for all
  `n : ℕ`.
- In the proof of Lemma `\ref{LRmn}` (`arXiv:2404.06656v1`, line 1207), for `d = gcd(m, n) > 1`,
  factoring `R_m = R_d * q_1` and `R_n = R_d * q_2` yields base-`10 ^ d` repunits `q_1` and `q_2`
  rather than base-10 repunits, so their non-squareness requires an even-base Pell-descent argument
  rather than the base-10 lemma alone. Lemma `\ref{LRmn}` itself (`not_isSquare_mul_repunit_of_lt`)
  holds unconditionally via `PaperLib.Data.Nat.Repunit`.
- In the proof of the final theorem (`arXiv:2404.06656v1`, line 1229), reverse divisors are
  identified with the single-block families `11 * (10 ^ m - 1)` and `22 * (10 ^ m - 1)`
  (`IsBasicReverseDivisor`), and cross-family products (`11 * (10 ^ m - 1)` with
  `22 * (10 ^ n - 1)`, including `m = n`) are not separated from Proposition `\ref{Pprimos}`. We
  prove non-squareness for all distinct single-block reverse divisors
  (`not_isSquare_mul_of_isBasicReverseDivisor`) and for all cross-multiplier pairs of arbitrary
  reverse divisors (`not_isSquare_mul_of_nine_of_four`).
-/

public section

namespace Papers.arxiv_2404_06656

/-! ### Part 1: Non-squareness of `10 ^ n - 1`, repunits, and monodigits -/

/-- For every `n > 1`, `10 ^ n - 1` is not a perfect square. -/
theorem not_isSquare_ten_pow_sub_one_of_one_lt {n : ℕ} (hn : 1 < n) :
    ¬ IsSquare (10 ^ n - 1) :=
  Nat.not_isSquare_ten_pow_sub_one hn

/-- Every base-10 repunit `Nat.baseRepunit 10 n` with `n > 1` is not a perfect square. -/
theorem not_isSquare_repunit_of_one_lt {n : ℕ} (hn : 1 < n) :
    ¬ IsSquare (Nat.baseRepunit 10 n) :=
  Nat.not_isSquare_baseRepunit_ten hn

/-- No base-10 monodigit `d * Nat.baseRepunit 10 n` with `1 ≤ d ≤ 9` and `n > 1` is a perfect
square. -/
theorem not_isSquare_monodigit {d n : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (hn : 1 < n) :
    ¬ IsSquare (d * Nat.baseRepunit 10 n) :=
  Nat.not_isSquare_digit_mul_baseRepunit_ten hd1 hd9 hn

/-- Initial value `R_1 = 1` of the base-10 repunit sequence. -/
theorem repunit_ten_one : Nat.baseRepunit 10 1 = 1 :=
  Nat.baseRepunit_one 10

/-- Step recurrence `R_{n + 1} = 10 * R_n + 1` of the base-10 repunit sequence. -/
theorem repunit_ten_succ (n : ℕ) :
    Nat.baseRepunit 10 (n + 1) = 10 * Nat.baseRepunit 10 n + 1 := by
  rw [Nat.baseRepunit_succ, add_comm]

/-! ### Part 2: GCD law and product non-squareness for repunits and `10 ^ m - 1` -/

/-- Unconditional greatest common divisor identity for base-10 repunits:
`gcd(R_m, R_n) = R_{gcd(m, n)}`. -/
theorem gcd_repunit_ten (m n : ℕ) :
    Nat.gcd (Nat.baseRepunit 10 m) (Nat.baseRepunit 10 n) = Nat.baseRepunit 10 (Nat.gcd m n) :=
  Nat.gcd_baseRepunit 10 m n

/-- For all `1 ≤ m`, `1 ≤ n` with `m ≠ n`, the product `R_m * R_n` of distinct base-10 repunits is
never a perfect square. -/
theorem not_isSquare_mul_repunit_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    ¬ IsSquare (Nat.baseRepunit 10 m * Nat.baseRepunit 10 n) :=
  Nat.not_isSquare_mul_baseRepunit_ten hm hn hne

/-- For all integers `m > n > 1`, the product `R_m * R_n` of base-10 repunits is never a perfect
square. -/
theorem not_isSquare_mul_repunit_of_lt {m n : ℕ} (hn : 1 < n) (hnm : n < m) :
    ¬ IsSquare (Nat.baseRepunit 10 m * Nat.baseRepunit 10 n) :=
  not_isSquare_mul_repunit_of_ne (le_trans (le_of_lt hn) (le_of_lt hnm)) (le_of_lt hn)
    (ne_of_gt hnm)

/-- For all `1 ≤ m`, `1 ≤ n` with `m ≠ n`, `(10 ^ m - 1) * (10 ^ n - 1)` is never a perfect
square. -/
theorem not_isSquare_mul_ten_pow_sub_one_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    ¬ IsSquare ((10 ^ m - 1) * (10 ^ n - 1)) :=
  Nat.not_isSquare_mul_ten_pow_sub_one hm hn hne

/-- For all integers `m > n > 1`, `(10 ^ m - 1) * (10 ^ n - 1)` is never a perfect square. -/
theorem not_isSquare_mul_ten_pow_sub_one_of_lt {m n : ℕ} (hn : 1 < n) (hnm : n < m) :
    ¬ IsSquare ((10 ^ m - 1) * (10 ^ n - 1)) :=
  not_isSquare_mul_ten_pow_sub_one_of_ne (le_trans (le_of_lt hn) (le_of_lt hnm)) (le_of_lt hn)
    (ne_of_gt hnm)

/-! ### Part 3: Products of reverse divisors and reversal-product squares -/

private lemma isSquare_of_mul_sq_left {a x : ℕ} (ha : 0 < a) (hsq : IsSquare (a * a * x)) :
    IsSquare x := by
  obtain ⟨k, hk⟩ := hsq
  have hsq_dvd : a ^ 2 ∣ k ^ 2 := ⟨x, by simpa only [sq] using hk.symm⟩
  obtain ⟨q, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq_dvd
  refine ⟨q, ?_⟩
  have hmul : a * a * x = a * a * (q * q) := by
    calc
      a * a * x = a * q * (a * q) := hk
      _ = a * a * (q * q) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha ha) hmul

private lemma not_isSquare_of_mod_four_eq_two {x : ℕ} (h : x % 4 = 2) : ¬ IsSquare x := by
  rintro ⟨k, rfl⟩
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hEq : k = 2 * (k / 2) := by omega
    rw [hEq] at h
    have h4 : (2 * (k / 2)) * (2 * (k / 2)) = 4 * ((k / 2) * (k / 2)) := by ring
    omega
  · have hEq : k = 2 * (k / 2) + 1 := by omega
    rw [hEq] at h
    have h4 : (2 * (k / 2) + 1) * (2 * (k / 2) + 1) =
        4 * ((k / 2) * (k / 2) + k / 2) + 1 := by ring
    omega

private lemma ten_pow_sub_one_mod_two {m : ℕ} (hm : 1 ≤ m) : (10 ^ m - 1) % 2 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k, pow_succ']
  have hpos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
  omega

/-- For distinct exponents `m > 1` and `n > 1`, the product
`(11 * (10 ^ m - 1)) * (11 * (10 ^ n - 1))` of two `9`-family single-block reverse divisors is
never a perfect square. -/
theorem not_isSquare_mul_eleven_pow_sub_one {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hne : m ≠ n) :
    ¬ IsSquare ((11 * (10 ^ m - 1)) * (11 * (10 ^ n - 1))) := by
  intro hsq
  have hfac : (11 * (10 ^ m - 1)) * (11 * (10 ^ n - 1)) =
      11 * 11 * ((10 ^ m - 1) * (10 ^ n - 1)) := by ring
  exact not_isSquare_mul_ten_pow_sub_one_of_ne (le_of_lt hm) (le_of_lt hn) hne
    (isSquare_of_mul_sq_left (by decide : 0 < 11) (hfac ▸ hsq))

/-- For distinct exponents `m > 1` and `n > 1`, the product
`(22 * (10 ^ m - 1)) * (22 * (10 ^ n - 1))` of two `4`-family single-block reverse divisors is
never a perfect square. -/
theorem not_isSquare_mul_twentyTwo_pow_sub_one {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hne : m ≠ n) :
    ¬ IsSquare ((22 * (10 ^ m - 1)) * (22 * (10 ^ n - 1))) := by
  intro hsq
  have hfac : (22 * (10 ^ m - 1)) * (22 * (10 ^ n - 1)) =
      22 * 22 * ((10 ^ m - 1) * (10 ^ n - 1)) := by ring
  exact not_isSquare_mul_ten_pow_sub_one_of_ne (le_of_lt hm) (le_of_lt hn) hne
    (isSquare_of_mul_sq_left (by decide : 0 < 22) (hfac ▸ hsq))

/-- For all `1 ≤ m` and `1 ≤ n`, the cross-family product
`(11 * (10 ^ m - 1)) * (22 * (10 ^ n - 1))` is never a perfect square. -/
theorem not_isSquare_eleven_mul_twentyTwo_pow_sub_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ IsSquare ((11 * (10 ^ m - 1)) * (22 * (10 ^ n - 1))) := by
  refine not_isSquare_of_mod_four_eq_two ?_
  have ha : 10 ^ m - 1 = 2 * ((10 ^ m - 1) / 2) + 1 := by
    have := ten_pow_sub_one_mod_two hm
    omega
  have hb : 10 ^ n - 1 = 2 * ((10 ^ n - 1) / 2) + 1 := by
    have := ten_pow_sub_one_mod_two hn
    omega
  rw [ha, hb]
  set q₁ := (10 ^ m - 1) / 2
  set q₂ := (10 ^ n - 1) / 2
  have hexp : (11 * (2 * q₁ + 1)) * (22 * (2 * q₂ + 1)) =
      4 * (242 * (q₁ * q₂) + 121 * q₁ + 121 * q₂ + 60) + 2 := by ring
  rw [hexp]
  omega

/-- The product of any two distinct single-block reverse divisors is never a perfect square. -/
theorem not_isSquare_mul_of_isBasicReverseDivisor {D₁ D₂ : ℕ}
    (h₁ : IsBasicReverseDivisor D₁) (h₂ : IsBasicReverseDivisor D₂) (hne : D₁ ≠ D₂) :
    ¬ IsSquare (D₁ * D₂) := by
  rcases (isBasicReverseDivisor_def D₁).mp h₁ with ⟨m, hm, rfl | rfl⟩ <;>
    rcases (isBasicReverseDivisor_def D₂).mp h₂ with ⟨n, hn, rfl | rfl⟩
  · exact not_isSquare_mul_eleven_pow_sub_one hm hn (fun hmn ↦ hne (hmn ▸ rfl))
  · exact not_isSquare_eleven_mul_twentyTwo_pow_sub_one (le_of_lt hm) (le_of_lt hn)
  · rw [mul_comm]
    exact not_isSquare_eleven_mul_twentyTwo_pow_sub_one (le_of_lt hn) (le_of_lt hm)
  · exact not_isSquare_mul_twentyTwo_pow_sub_one hm hn (fun hmn ↦ hne (hmn ▸ rfl))

/-- The product of any `9`-multiplier reverse divisor and any `4`-multiplier reverse divisor
(including multi-block reverse divisors) is never a perfect square. -/
theorem not_isSquare_mul_of_nine_of_four {D₁ D₂ : ℕ}
    (h₁ : IsReverseDivisorWith 9 D₁) (h₂ : IsReverseDivisorWith 4 D₂) :
    ¬ IsSquare (D₁ * D₂) := by
  refine not_isSquare_of_mod_four_eq_two ?_
  rw [Nat.mul_mod, h₁.mod_four_of_nine, h₂.mod_four_of_four]

/-- For every reverse divisor `D` (including multi-block reverse divisors), the product
`D * revNum D` of `D` with its base-10 reversal is a perfect square. -/
theorem isSquare_mul_revNum_of_isReverseDivisor {D : ℕ} (h : IsReverseDivisor D) :
    IsSquare (D * revNum D) := by
  rcases (isReverseDivisor_iff D).mp h with h4 | h9
  · refine ⟨2 * D, ?_⟩
    rw [h4.revNum_eq_mul]
    ring
  · refine ⟨3 * D, ?_⟩
    rw [h9.revNum_eq_mul]
    ring

end Papers.arxiv_2404_06656
