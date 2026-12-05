module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eudes Antonio Costa and Ronaldo Antônio Santos, "Reverse Divisors and Magic Numbers",
arXiv:2404.06656 (v1), https://arxiv.org/abs/2404.06656v1 (DOI: 10.2478/rmm-2025-0012).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Computability.Automata.Substitution
public import Papers.arxiv_2404_06656.Defs

import PaperLib.Data.Nat.Repunit
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Reverse Divisors, Permultiples, and the Multiplier Dichotomy

This module formalizes Section 3 ("Reverse divisor", Subsections 3.1 and 3.2) of Costa and
Santos's paper "Reverse Divisors and Magic Numbers" (`arXiv:2404.06656v1`). We establish the cyclic
permultiple examples, prove that every reverse divisor forms a permultiple pair with its base-10
reversal, classify all possible multipliers and endpoint digits as `(k, a, b) ∈ {(9, 1, 9),
(4, 2, 8)}`, rule out `2`-digit and `3`-digit reverse divisors, establish the `9`-multiplier and
`4`-multiplier single-block families, and exhibit genuine multi-block reverse divisors outside
the single-block families.

## Main declarations

- Permultiples and digit-reversal structure:
  `Papers.arxiv_2404_06656.isPermultiple_142857_428571`,
  `Papers.arxiv_2404_06656.isPermultiple_142857_571428`,
  `Papers.arxiv_2404_06656.isPermultiple_142857_714285`,
  `Papers.arxiv_2404_06656.isPermultiple_142857_857142`,
  `Papers.arxiv_2404_06656.isPermultiple_1089_9801`,
  `Papers.arxiv_2404_06656.isPermultiple_10989_98901`,
  `Papers.arxiv_2404_06656.hasDigits_revDigits_of_eq_mul`,
  `Papers.arxiv_2404_06656.digits_revNum_of_revDigits_eq_mul`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.revNum_eq_mul`,
  `Papers.arxiv_2404_06656.IsReverseDivisor.isPermultiple_revNum`.
- Multiplier and endpoint-digit dichotomy and modular invariants:
  `Papers.arxiv_2404_06656.multiplier_and_digits_of_revDigits_eq_mul`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.eq_four_or_nine`,
  `Papers.arxiv_2404_06656.isReverseDivisor_iff`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.mod_ten_of_nine`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.mod_ten_of_four`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.mod_hundred_of_nine`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.mod_hundred_of_four`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.mod_four_of_nine`,
  `Papers.arxiv_2404_06656.IsReverseDivisorWith.mod_four_of_four`.
- Small-length non-existence:
  `Papers.arxiv_2404_06656.not_isReverseDivisor_of_hasDigits_two`,
  `Papers.arxiv_2404_06656.not_isReverseDivisor_of_hasDigits_three`,
  `Papers.arxiv_2404_06656.IsReverseDivisor.four_le_of_hasDigits`,
  `Papers.arxiv_2404_06656.IsReverseDivisor.thousand_le`.
- `9`-multiplier single-block family:
  `Papers.arxiv_2404_06656.fromDigitsMSB_replicate_nine`,
  `Papers.arxiv_2404_06656.eleven_mul_pow_sub_one_eq_nineFamily`,
  `Papers.arxiv_2404_06656.eleven_mul_pow_sub_one_eq_99_mul_baseRepunit`,
  `Papers.arxiv_2404_06656.nine_mul_nineFamily_eq_nineFamilyRev`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_nine_nineFamily`,
  `Papers.arxiv_2404_06656.isReverseDivisor_nineFamily`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_nine_eleven_mul_pow_sub_one`,
  `Papers.arxiv_2404_06656.isReverseDivisor_eleven_mul_pow_sub_one`.
- `4`-multiplier single-block family:
  `Papers.arxiv_2404_06656.two_mul_eleven_mul_pow_sub_one_eq_fourFamily`,
  `Papers.arxiv_2404_06656.twentyTwo_mul_pow_sub_one_eq_fourFamily`,
  `Papers.arxiv_2404_06656.four_mul_fourFamily_eq_fourFamilyRev`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_four_fourFamily`,
  `Papers.arxiv_2404_06656.isReverseDivisor_fourFamily`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_four_twentyTwo_mul_pow_sub_one`,
  `Papers.arxiv_2404_06656.isReverseDivisor_twentyTwo_mul_pow_sub_one`.
- Single-block reverse divisors and multi-block witnesses:
  `Papers.arxiv_2404_06656.IsBasicReverseDivisor`,
  `Papers.arxiv_2404_06656.IsBasicReverseDivisor.isReverseDivisor`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_nine_10891089`,
  `Papers.arxiv_2404_06656.isReverseDivisor_10891089`,
  `Papers.arxiv_2404_06656.not_isBasicReverseDivisor_10891089`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_four_21782178`,
  `Papers.arxiv_2404_06656.isReverseDivisor_21782178`,
  `Papers.arxiv_2404_06656.not_isBasicReverseDivisor_21782178`.

## Source correspondence

- Section 3 (`\ref{SDR}`, `\ref{Dper}`, `\ref{E142857}`, `\ref{EP}`, `\ref{Ddr}`, `\ref{Ewebs}`,
  `\ref{Exdnm}`): cyclic permultiples of `142857`, reversal permultiples `1089` and `10989`,
  and inclusion of reverse divisors in permultiples (`IsReverseDivisor.isPermultiple_revNum`).
- Section 3, lines 770–820: non-existence of `2`-digit and `3`-digit reverse divisors
  (`not_isReverseDivisor_of_hasDigits_two`, `not_isReverseDivisor_of_hasDigits_three`) and
  digit-length lower bound `n ≥ 4` (`IsReverseDivisor.four_le_of_hasDigits`,
  `IsReverseDivisor.thousand_le`).
- Subsection 3.1 (`\ref{Snm}`, `\ref{Pnm}`, `\ref{Pnr}`, `\ref{Tnm}`):
  `eleven_mul_pow_sub_one_eq_nineFamily`, `nine_mul_nineFamily_eq_nineFamilyRev`,
  `isReverseDivisorWith_nine_nineFamily`, and `isReverseDivisor_eleven_mul_pow_sub_one`.
- Subsection 3.2 (`\ref{Sdnm}`, `\ref{Pdnm}`, `\ref{Pdnr}`, `\ref{Tdnm}`):
  `two_mul_eleven_mul_pow_sub_one_eq_fourFamily`, `four_mul_fourFamily_eq_fourFamilyRev`,
  `isReverseDivisorWith_four_fourFamily`, and `isReverseDivisor_twentyTwo_mul_pow_sub_one`.
- Section 3, line 763 and Section 5, line 1229: `IsBasicReverseDivisor` and multi-block reverse
  divisors `10891089` and `21782178`.

## Formalization Notes

- In Subsection 3.1 (`arXiv:2404.06656v1`, proof of Proposition `\ref{Pnr}`, line 893), the final
  display prints `98 9...9 901` with `(k + 1) - 4` nines instead of `98 9...9 01` with
  `(k + 1) - 4` nines after absorbing the digit `9` into the block of nines; Proposition
  `\ref{Pnr}` itself (`nine_mul_nineFamily_eq_nineFamilyRev`) holds as stated.
- In Subsection 3.2 (`arXiv:2404.06656v1`, proof of Proposition `\ref{Pdnr}`, lines 970 and 972),
  two intermediate lines omit factors of `2` and `4` before recovering the display on line 976;
  Proposition `\ref{Pdnr}` itself (`four_mul_fourFamily_eq_fourFamilyRev`) holds as stated.
- On line 763 and in the proof on line 1229 of `arXiv:2404.06656v1`, the text treats the two
  single-block families `11 * (10 ^ m - 1)` and `22 * (10 ^ m - 1)` (`IsBasicReverseDivisor`) as
  exhausting all reverse divisors (`IsReverseDivisor`). Under Definition `\ref{Ddr}`, symmetric
  concatenations such as `10891089` (`9 * 10891089 = 98019801`) and `21782178`
  (`4 * 21782178 = 87128712`) are also reverse divisors (`isReverseDivisor_10891089`,
  `not_isBasicReverseDivisor_10891089`, `isReverseDivisor_21782178`,
  `not_isBasicReverseDivisor_21782178`).
-/

public section

namespace Papers.arxiv_2404_06656

/-! ### Part 1: Permultiple examples and reverse divisors as permultiples -/

private lemma isPermultiple_of_dvd_of_perm {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hperm : (Nat.digits 10 x).Perm (Nat.digits 10 y)) (hdvd : x ∣ y) :
    IsPermultiple x y :=
  (isPermultiple_def x y).mpr ⟨hx, hy, hperm, Or.inl hdvd⟩

/-- Concrete cyclic permultiple example: `142857` and `428571 = 3 * 142857`. -/
theorem isPermultiple_142857_428571 : IsPermultiple 142857 428571 := by
  refine isPermultiple_of_dvd_of_perm (by decide) (by decide) ?_ ⟨3, by decide⟩
  have h1 : Nat.digits 10 142857 = [7, 5, 8, 2, 4, 1] := by decide
  have h2 : Nat.digits 10 428571 = [1, 7, 5, 8, 2, 4] := by decide
  rw [h1, h2]; decide

/-- Concrete cyclic permultiple example: `142857` and `571428 = 4 * 142857`. -/
theorem isPermultiple_142857_571428 : IsPermultiple 142857 571428 := by
  refine isPermultiple_of_dvd_of_perm (by decide) (by decide) ?_ ⟨4, by decide⟩
  have h1 : Nat.digits 10 142857 = [7, 5, 8, 2, 4, 1] := by decide
  have h2 : Nat.digits 10 571428 = [8, 2, 4, 1, 7, 5] := by decide
  rw [h1, h2]; decide

/-- Concrete cyclic permultiple example: `142857` and `714285 = 5 * 142857`. -/
theorem isPermultiple_142857_714285 : IsPermultiple 142857 714285 := by
  refine isPermultiple_of_dvd_of_perm (by decide) (by decide) ?_ ⟨5, by decide⟩
  have h1 : Nat.digits 10 142857 = [7, 5, 8, 2, 4, 1] := by decide
  have h2 : Nat.digits 10 714285 = [5, 8, 2, 4, 1, 7] := by decide
  rw [h1, h2]; decide

/-- Concrete cyclic permultiple example: `142857` and `857142 = 6 * 142857`. -/
theorem isPermultiple_142857_857142 : IsPermultiple 142857 857142 := by
  refine isPermultiple_of_dvd_of_perm (by decide) (by decide) ?_ ⟨6, by decide⟩
  have h1 : Nat.digits 10 142857 = [7, 5, 8, 2, 4, 1] := by decide
  have h2 : Nat.digits 10 857142 = [2, 4, 1, 7, 5, 8] := by decide
  rw [h1, h2]; decide

/-- If `HasDigits n x`, `1 < k`, and `revDigits n x = k * x`, then `revDigits n x` also has exact
base-10 digit length `n`. -/
theorem hasDigits_revDigits_of_eq_mul {n k x : ℕ} (hx : HasDigits n x) (hk1 : 1 < k)
    (hrev : revDigits n x = k * x) : HasDigits n (revDigits n x) := by
  rw [hasDigits_def]
  refine ⟨hx.length_pos, ?_, revDigits_lt_pow n x⟩
  have hle : x ≤ k * x := Nat.le_mul_of_pos_left x (by omega)
  exact le_trans hx.pow_le (hrev ▸ hle)

/-- If `HasDigits n x`, `1 < k`, and `revDigits n x = k * x`, then the base-10 digit list of
`revDigits n x` is the reverse of `Nat.digits 10 x`. -/
theorem digits_revDigits_of_eq_mul {n k x : ℕ} (hx : HasDigits n x) (hk1 : 1 < k)
    (hrev : revDigits n x = k * x) :
    Nat.digits 10 (revDigits n x) = (Nat.digits 10 x).reverse := by
  have hrev_hd : HasDigits n (revDigits n x) := hasDigits_revDigits_of_eq_mul hx hk1 hrev
  have htop : 0 < digit (revDigits n x) (n - 1) := hrev_hd.top_digit_pos
  have hn0 : 0 < n := hx.length_pos
  have hd0_pos : 0 < digit x 0 := by
    have hEq := digit_revDigits (n := n) (x := x) (i := n - 1) (by omega)
    have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self (n - 1)
    rw [hsub] at hEq
    omega
  have hx0_ne : x % 10 ≠ 0 := by
    rw [digit_def, pow_zero, Nat.div_one] at hd0_pos
    omega
  rw [revDigits_eq_ofDigits_reverse hx]
  refine Nat.digits_ofDigits 10 (by decide) (Nat.digits 10 x).reverse
    (fun d hd ↦ Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)) (fun hne ↦ ?_)
  have hcons : Nat.digits 10 x = (x % 10) :: Nat.digits 10 (x / 10) :=
    Nat.digits_def' (by decide) hx.pos
  have hlast : (Nat.digits 10 x).reverse.getLast hne = x % 10 := by
    simp [hcons]
  rwa [hlast]

/-- If `HasDigits n x`, `1 < k`, and `revDigits n x = k * x`, then the base-10 digit list of
`revNum x` is the reverse of `Nat.digits 10 x`. -/
theorem digits_revNum_of_revDigits_eq_mul {n k x : ℕ} (hx : HasDigits n x) (hk1 : 1 < k)
    (hrev : revDigits n x = k * x) :
    Nat.digits 10 (revNum x) = (Nat.digits 10 x).reverse := by
  rw [← revDigits_eq_revNum_of_hasDigits hx]
  exact digits_revDigits_of_eq_mul hx hk1 hrev

/-- Every reverse divisor with multiplier `k` satisfies `revNum x = k * x`. -/
theorem IsReverseDivisorWith.revNum_eq_mul {k x : ℕ} (h : IsReverseDivisorWith k x) :
    revNum x = k * x := by
  rcases (isReverseDivisorWith_def k x).mp h with ⟨n, _, hx, _, _, _, hrev⟩
  rwa [← revDigits_eq_revNum_of_hasDigits hx]

/-- Every reverse divisor with multiplier `k` is strictly positive. -/
theorem IsReverseDivisorWith.pos {k x : ℕ} (h : IsReverseDivisorWith k x) : 0 < x := by
  rcases (isReverseDivisorWith_def k x).mp h with ⟨_, _, hx, _, _, _, _⟩
  exact hx.pos

/-- Every reverse divisor is strictly positive. -/
theorem IsReverseDivisor.pos {x : ℕ} (h : IsReverseDivisor x) : 0 < x := by
  rcases (isReverseDivisor_def x).mp h with ⟨_, hk⟩
  exact hk.pos

/-- For any reverse divisor with multiplier `k`, the base-10 digit list of `revNum x` is the
reverse of `Nat.digits 10 x`. -/
theorem IsReverseDivisorWith.digits_revNum {k x : ℕ} (h : IsReverseDivisorWith k x) :
    Nat.digits 10 (revNum x) = (Nat.digits 10 x).reverse := by
  rcases (isReverseDivisorWith_def k x).mp h with ⟨n, _, hx, _, hk1, _, hrev⟩
  exact digits_revNum_of_revDigits_eq_mul hx hk1 hrev

/-- Every reverse divisor forms a permultiple pair with its base-10 digit reversal `revNum x`. -/
theorem IsReverseDivisor.isPermultiple_revNum {x : ℕ} (h : IsReverseDivisor x) :
    IsPermultiple x (revNum x) := by
  rcases (isReverseDivisor_def x).mp h with ⟨k, hk⟩
  rcases (isReverseDivisorWith_def k x).mp hk with ⟨n, _, hx, _, hk1, _, hrev⟩
  have hrev_eq : revNum x = k * x := hk.revNum_eq_mul
  have hy_pos : 0 < revNum x := by
    have hx_pos := hx.pos
    have hkx : 0 < k * x := Nat.mul_pos (by omega) hx_pos
    omega
  refine isPermultiple_of_dvd_of_perm hx.pos hy_pos ?_ ⟨k, by rw [hrev_eq, mul_comm]⟩
  rw [digits_revNum_of_revDigits_eq_mul hx hk1 hrev]
  exact (List.reverse_perm _).symm

/-- Concrete permultiple example: `1089` and `9801 = 9 * 1089`. -/
theorem isPermultiple_1089_9801 : IsPermultiple 1089 9801 := by
  have h := isReverseDivisorWith_nine_1089.isReverseDivisor.isPermultiple_revNum
  have hrev : revNum 1089 = 9801 := by
    rw [isReverseDivisorWith_nine_1089.revNum_eq_mul]
  rwa [hrev] at h

/-- Concrete permultiple example: `10989` and `98901 = 9 * 10989`. -/
theorem isPermultiple_10989_98901 : IsPermultiple 10989 98901 := by
  have h := isReverseDivisorWith_nine_10989.isReverseDivisor.isPermultiple_revNum
  have hrev : revNum 10989 = 98901 := by
    rw [isReverseDivisorWith_nine_10989.revNum_eq_mul]
  rwa [hrev] at h

/-! ### Part 2: Multiplier and endpoint-digit dichotomy -/

private lemma top_digit_mul_pow_bounds {n y : ℕ} (hn : 0 < n) (hy : y < 10 ^ n) :
    digit y (n - 1) * 10 ^ (n - 1) ≤ y ∧ y < (digit y (n - 1) + 1) * 10 ^ (n - 1) := by
  set p := 10 ^ (n - 1)
  have hp : 0 < p := Nat.pow_pos (by decide)
  have hpow : 10 ^ n = 10 * p := by
    have hn1 : n = (n - 1) + 1 := by omega
    rw [hn1, pow_succ']
  have hq_lt : y / p < 10 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← hpow]; exact hy)
  have hdig : digit y (n - 1) = y / p := by
    rw [digit_def, Nat.mod_eq_of_lt hq_lt]
  have hdiv : p * (y / p) + y % p = y := Nat.div_add_mod y p
  have hmod : y % p < p := Nat.mod_lt y hp
  rw [hdig, mul_comm (y / p) p, add_mul, one_mul, mul_comm (y / p) p]
  omega

private lemma multiplier_endpoint_cases {k a b : ℕ} (hk1 : 1 < k) (hk10 : k < 10) (ha0 : 0 < a)
    (ha10 : a < 10) (hb10 : b < 10) (hlo : k * a ≤ b) (hhi : b < k * (a + 1))
    (hmod : a = (k * b) % 10) :
    (k = 9 ∧ a = 1 ∧ b = 9) ∨ (k = 4 ∧ a = 2 ∧ b = 8) := by
  interval_cases k <;> interval_cases b <;> omega

/-- If an `n`-digit number `x` satisfies `revDigits n x = k * x` with `1 < k < 10`, then either
`(k, digit x (n - 1), digit x 0) = (9, 1, 9)` or `(k, digit x (n - 1), digit x 0) = (4, 2, 8)`. -/
theorem multiplier_and_digits_of_revDigits_eq_mul {n k x : ℕ} (hx : HasDigits n x)
    (hk1 : 1 < k) (hk10 : k < 10) (hrev : revDigits n x = k * x) :
    (k = 9 ∧ digit x (n - 1) = 1 ∧ digit x 0 = 9) ∨
      (k = 4 ∧ digit x (n - 1) = 2 ∧ digit x 0 = 8) := by
  have hn0 : 0 < n := hx.length_pos
  set p := 10 ^ (n - 1)
  have hp : 0 < p := Nat.pow_pos (by decide)
  obtain ⟨hx_lo, hx_hi⟩ := top_digit_mul_pow_bounds hn0 hx.lt_pow
  obtain ⟨hr_lo, hr_hi⟩ := top_digit_mul_pow_bounds hn0 (revDigits_lt_pow n x)
  have hdr_top : digit (revDigits n x) (n - 1) = digit x 0 := by
    rw [digit_revDigits (by omega), Nat.sub_self]
  rw [hdr_top, hrev] at hr_lo hr_hi
  have hka_lt : (k * digit x (n - 1)) * p < (digit x 0 + 1) * p := by
    calc
      (k * digit x (n - 1)) * p = k * (digit x (n - 1) * p) := by ring
      _ ≤ k * x := Nat.mul_le_mul_left k hx_lo
      _ < (digit x 0 + 1) * p := hr_hi
  have hb_lt_ka : digit x 0 * p < (k * (digit x (n - 1) + 1)) * p := by
    calc
      digit x 0 * p ≤ k * x := hr_lo
      _ < k * ((digit x (n - 1) + 1) * p) := Nat.mul_lt_mul_of_pos_left hx_hi (by omega)
      _ = (k * (digit x (n - 1) + 1)) * p := by ring
  have hka_le_b : k * digit x (n - 1) ≤ digit x 0 :=
    Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hp).mp hka_lt)
  have hb_lt_ka1 : digit x 0 < k * (digit x (n - 1) + 1) :=
    (Nat.mul_lt_mul_right hp).mp hb_lt_ka
  have ha_mod : digit x (n - 1) = (k * digit x 0) % 10 := by
    have hdr0 : digit (revDigits n x) 0 = digit x (n - 1) := by
      simpa using digit_revDigits (n := n) (x := x) (i := 0) hn0
    rw [← hdr0, hrev, digit_def, digit_def, pow_zero, Nat.div_one, Nat.div_one, Nat.mul_mod,
      Nat.mod_eq_of_lt hk10]
  exact multiplier_endpoint_cases hk1 hk10 hx.top_digit_pos (digit_lt_ten x (n - 1))
    (digit_lt_ten x 0) hka_le_b hb_lt_ka1 ha_mod

/-- Every reverse divisor has multiplier `4` or `9`. -/
theorem IsReverseDivisorWith.eq_four_or_nine {k x : ℕ} (h : IsReverseDivisorWith k x) :
    k = 4 ∨ k = 9 := by
  rcases (isReverseDivisorWith_def k x).mp h with ⟨n, _, hx, _, hk1, hk10, hrev⟩
  rcases multiplier_and_digits_of_revDigits_eq_mul hx hk1 hk10 hrev with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A natural number is a reverse divisor if and only if it is a reverse divisor with multiplier
`4` or `9`. -/
@[grind =]
theorem isReverseDivisor_iff (x : ℕ) :
    IsReverseDivisor x ↔ IsReverseDivisorWith 4 x ∨ IsReverseDivisorWith 9 x := by
  rw [isReverseDivisor_def]
  constructor
  · rintro ⟨k, hk⟩
    rcases hk.eq_four_or_nine with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h4 | h9)
    · exact ⟨4, h4⟩
    · exact ⟨9, h9⟩

/-- Every reverse divisor with multiplier `9` has units digit `9` (`x % 10 = 9`). -/
theorem IsReverseDivisorWith.mod_ten_of_nine {x : ℕ} (h : IsReverseDivisorWith 9 x) :
    x % 10 = 9 := by
  rcases (isReverseDivisorWith_def 9 x).mp h with ⟨n, _, hx, _, hk1, hk10, hrev⟩
  rcases multiplier_and_digits_of_revDigits_eq_mul hx hk1 hk10 hrev with ⟨_, _, hb⟩ | ⟨hk, _, _⟩
  · simpa [digit_def] using hb
  · omega

/-- Every reverse divisor with multiplier `4` has units digit `8` (`x % 10 = 8`). -/
theorem IsReverseDivisorWith.mod_ten_of_four {x : ℕ} (h : IsReverseDivisorWith 4 x) :
    x % 10 = 8 := by
  rcases (isReverseDivisorWith_def 4 x).mp h with ⟨n, _, hx, _, hk1, hk10, hrev⟩
  rcases multiplier_and_digits_of_revDigits_eq_mul hx hk1 hk10 hrev with ⟨hk, _, _⟩ | ⟨_, _, hb⟩
  · omega
  · simpa [digit_def] using hb

/-! ### Part 3: Non-existence of 2- and 3-digit reverse divisors and `x % 4 = 2` for `k = 4` -/

private lemma hasDigits_unique {m n x : ℕ} (hm : HasDigits m x) (hn : HasDigits n x) : m = n := by
  have h1 := (hasDigits_iff_digits_length hm.length_pos hm.pos).mp hm
  have h2 := (hasDigits_iff_digits_length hn.length_pos hn.pos).mp hn
  omega

/-- No `2`-digit number is a reverse divisor. -/
theorem not_isReverseDivisor_of_hasDigits_two {x : ℕ} (h : HasDigits 2 x) :
    ¬ IsReverseDivisor x := by
  intro hrd
  rcases (isReverseDivisor_def x).mp hrd with ⟨k, hk⟩
  rcases (isReverseDivisorWith_def k x).mp hk with ⟨n, _, hx, _, hk1, hk10, hrev⟩
  obtain rfl : n = 2 := (hasDigits_unique h hx).symm
  have hx_sum : x = 10 * digit x 1 + digit x 0 := by
    have hs := sum_digit_mul_pow_eq 2 x h.lt_pow
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    omega
  have hcases := multiplier_and_digits_of_revDigits_eq_mul h hk1 hk10 hrev
  rw [revDigits_two] at hrev
  rcases hcases with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;> omega

/-- No `3`-digit number is a reverse divisor. -/
theorem not_isReverseDivisor_of_hasDigits_three {x : ℕ} (h : HasDigits 3 x) :
    ¬ IsReverseDivisor x := by
  intro hrd
  rcases (isReverseDivisor_def x).mp hrd with ⟨k, hk⟩
  rcases (isReverseDivisorWith_def k x).mp hk with ⟨n, _, hx, _, hk1, hk10, hrev⟩
  obtain rfl : n = 3 := (hasDigits_unique h hx).symm
  have hx_sum : x = 100 * digit x 2 + 10 * digit x 1 + digit x 0 := by
    have hs := sum_digit_mul_pow_eq 3 x h.lt_pow
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    omega
  have hd1 : digit x 1 < 10 := digit_lt_ten x 1
  have hcases := multiplier_and_digits_of_revDigits_eq_mul h hk1 hk10 hrev
  rw [revDigits_three] at hrev
  rcases hcases with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;> omega

/-- Every reverse divisor has base-10 digit length at least `4`. -/
theorem IsReverseDivisor.four_le_of_hasDigits {n x : ℕ} (h : IsReverseDivisor x)
    (hx : HasDigits n x) : 4 ≤ n := by
  rcases (isReverseDivisor_def x).mp h with ⟨k, hk⟩
  rcases (isReverseDivisorWith_def k x).mp hk with ⟨m, hm2, hxm, _, _, _, _⟩
  have hmn : m = n := hasDigits_unique hxm hx
  by_contra hlt
  have hcases : n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl
  · exact not_isReverseDivisor_of_hasDigits_two hx h
  · exact not_isReverseDivisor_of_hasDigits_three hx h

/-- Every reverse divisor has `(Nat.digits 10 x).length ≥ 4`. -/
theorem IsReverseDivisor.four_le_digits_length {x : ℕ} (h : IsReverseDivisor x) :
    4 ≤ (Nat.digits 10 x).length := by
  rcases (isReverseDivisor_def x).mp h with ⟨k, hk⟩
  rcases (isReverseDivisorWith_def k x).mp hk with ⟨n, _, hx, _, _, _, _⟩
  rw [(hasDigits_iff_digits_length hx.length_pos hx.pos).mp hx]
  exact h.four_le_of_hasDigits hx

/-- Every reverse divisor with multiplier `k` is at least `1000`. -/
theorem IsReverseDivisorWith.thousand_le {k x : ℕ} (h : IsReverseDivisorWith k x) : 1000 ≤ x := by
  rcases (isReverseDivisorWith_def k x).mp h with ⟨n, _, hx, _, _, _, _⟩
  have hn4 : 4 ≤ n := h.isReverseDivisor.four_le_of_hasDigits hx
  have hpow : 10 ^ 3 ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (by decide : 1000 ≤ 10 ^ 3) (le_trans hpow hx.pow_le)

/-- Every reverse divisor is at least `1000`. -/
theorem IsReverseDivisor.thousand_le {x : ℕ} (h : IsReverseDivisor x) : 1000 ≤ x := by
  rcases (isReverseDivisor_def x).mp h with ⟨_, hk⟩
  exact hk.thousand_le

private lemma mod_hundred_eq_digits (y : ℕ) : y % 100 = 10 * digit y 1 + digit y 0 := by
  rw [digit_def, digit_def]
  omega

private lemma top_two_digits_mul_pow_bounds {n y : ℕ} (hn : 2 ≤ n) (hy : y < 10 ^ n) :
    (10 * digit y (n - 1) + digit y (n - 2)) * 10 ^ (n - 2) ≤ y ∧
      y < (10 * digit y (n - 1) + digit y (n - 2) + 1) * 10 ^ (n - 2) := by
  set p := 10 ^ (n - 2)
  have hp : 0 < p := Nat.pow_pos (by decide)
  have hpow2 : 10 ^ n = 100 * p := by
    have hn2 : n = (n - 2) + 2 := by omega
    rw [hn2, pow_add]
    ring
  have hpow1 : 10 ^ (n - 1) = p * 10 := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, pow_succ]
  set q := y / p
  have hq_lt : q < 100 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← hpow2]; exact hy)
  have hd2 : digit y (n - 2) = q % 10 := by rw [digit_def]
  have hd1 : digit y (n - 1) = q / 10 := by
    rw [digit_def, hpow1, ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (by omega)]
  have hcomb : 10 * digit y (n - 1) + digit y (n - 2) = q := by
    rw [hd1, hd2]; omega
  have hdiv : p * q + y % p = y := Nat.div_add_mod y p
  have hmod : y % p < p := Nat.mod_lt y hp
  rw [hcomb, mul_comm q p, add_mul, one_mul, mul_comm q p]
  omega

private lemma second_digit_nine_eq {c d : ℕ} (hd : d < 10) (hbd : 9 * (10 + c) < 91 + d)
    (hmod : (9 * (10 * d + 9)) % 100 = 10 * c + 1) : d = 8 := by
  omega

private lemma second_digit_four_eq {c d : ℕ} (hd : d < 10) (hbd : 4 * (20 + c) < 81 + d)
    (hmod : (4 * (10 * d + 8)) % 100 = 10 * c + 2) : d = 7 := by
  interval_cases d <;> omega

/-- Every reverse divisor with multiplier `9` ends in the two base-10 digits `89`. -/
theorem IsReverseDivisorWith.mod_hundred_of_nine {x : ℕ} (h : IsReverseDivisorWith 9 x) :
    x % 100 = 89 := by
  rcases (isReverseDivisorWith_def 9 x).mp h with ⟨n, hn2, hx, _, hk1, hk10, hrev⟩
  rcases multiplier_and_digits_of_revDigits_eq_mul hx hk1 hk10 hrev with ⟨_, ha, hb⟩ | ⟨hk, _, _⟩
  · set p := 10 ^ (n - 2)
    have hp : 0 < p := Nat.pow_pos (by decide)
    obtain ⟨hx_lo, _⟩ := top_two_digits_mul_pow_bounds hn2 hx.lt_pow
    obtain ⟨_, hr_hi⟩ := top_two_digits_mul_pow_bounds hn2 (revDigits_lt_pow n x)
    have hr1 : digit (revDigits n x) (n - 1) = 9 := by
      rw [digit_revDigits (by omega), Nat.sub_self]; exact hb
    have hr2 : digit (revDigits n x) (n - 2) = digit x 1 := by
      rw [digit_revDigits (by omega), show n - 1 - (n - 2) = 1 by omega]
    rw [ha] at hx_lo
    rw [hr1, hr2, hrev] at hr_hi
    have hmul_lt : (9 * (10 + digit x (n - 2))) * p < (91 + digit x 1) * p := by
      calc
        (9 * (10 + digit x (n - 2))) * p = 9 * ((10 * 1 + digit x (n - 2)) * p) := by ring
        _ ≤ 9 * x := Nat.mul_le_mul_left 9 hx_lo
        _ < (10 * 9 + digit x 1 + 1) * p := hr_hi
        _ = (91 + digit x 1) * p := by ring
    have hc_bd : 9 * (10 + digit x (n - 2)) < 91 + digit x 1 :=
      (Nat.mul_lt_mul_right hp).mp hmul_lt
    have hmod_rev : (9 * x) % 100 = 10 * digit x (n - 2) + 1 := by
      rw [← hrev, mod_hundred_eq_digits, digit_revDigits (by omega), digit_revDigits (by omega),
        show n - 1 - 1 = n - 2 by omega, show n - 1 - 0 = n - 1 by omega, ha]
    have hx_mod : x % 100 = 10 * digit x 1 + 9 := by rw [mod_hundred_eq_digits, hb]
    have h9_mod : (9 * (10 * digit x 1 + 9)) % 100 = 10 * digit x (n - 2) + 1 := by
      rw [← hx_mod, ← Nat.mul_mod_mod]
      simpa using hmod_rev
    have hd8 := second_digit_nine_eq (digit_lt_ten x 1) hc_bd h9_mod
    rw [hx_mod, hd8]
  · omega

/-- Every reverse divisor with multiplier `4` ends in the two base-10 digits `78`. -/
theorem IsReverseDivisorWith.mod_hundred_of_four {x : ℕ} (h : IsReverseDivisorWith 4 x) :
    x % 100 = 78 := by
  rcases (isReverseDivisorWith_def 4 x).mp h with ⟨n, hn2, hx, _, hk1, hk10, hrev⟩
  rcases multiplier_and_digits_of_revDigits_eq_mul hx hk1 hk10 hrev with ⟨hk, _, _⟩ | ⟨_, ha, hb⟩
  · omega
  · set p := 10 ^ (n - 2)
    have hp : 0 < p := Nat.pow_pos (by decide)
    obtain ⟨hx_lo, _⟩ := top_two_digits_mul_pow_bounds hn2 hx.lt_pow
    obtain ⟨_, hr_hi⟩ := top_two_digits_mul_pow_bounds hn2 (revDigits_lt_pow n x)
    have hr1 : digit (revDigits n x) (n - 1) = 8 := by
      rw [digit_revDigits (by omega), Nat.sub_self]; exact hb
    have hr2 : digit (revDigits n x) (n - 2) = digit x 1 := by
      rw [digit_revDigits (by omega), show n - 1 - (n - 2) = 1 by omega]
    rw [ha] at hx_lo
    rw [hr1, hr2, hrev] at hr_hi
    have hmul_lt : (4 * (20 + digit x (n - 2))) * p < (81 + digit x 1) * p := by
      calc
        (4 * (20 + digit x (n - 2))) * p = 4 * ((10 * 2 + digit x (n - 2)) * p) := by ring
        _ ≤ 4 * x := Nat.mul_le_mul_left 4 hx_lo
        _ < (10 * 8 + digit x 1 + 1) * p := hr_hi
        _ = (81 + digit x 1) * p := by ring
    have hc_bd : 4 * (20 + digit x (n - 2)) < 81 + digit x 1 :=
      (Nat.mul_lt_mul_right hp).mp hmul_lt
    have hmod_rev : (4 * x) % 100 = 10 * digit x (n - 2) + 2 := by
      rw [← hrev, mod_hundred_eq_digits, digit_revDigits (by omega), digit_revDigits (by omega),
        show n - 1 - 1 = n - 2 by omega, show n - 1 - 0 = n - 1 by omega, ha]
    have hx_mod : x % 100 = 10 * digit x 1 + 8 := by rw [mod_hundred_eq_digits, hb]
    have h4_mod : (4 * (10 * digit x 1 + 8)) % 100 = 10 * digit x (n - 2) + 2 := by
      rw [← hx_mod, ← Nat.mul_mod_mod]
      simpa using hmod_rev
    have hd7 := second_digit_four_eq (digit_lt_ten x 1) hc_bd h4_mod
    rw [hx_mod, hd7]

/-- Every reverse divisor with multiplier `9` satisfies `x % 4 = 1`. -/
theorem IsReverseDivisorWith.mod_four_of_nine {x : ℕ} (h : IsReverseDivisorWith 9 x) :
    x % 4 = 1 := by
  have h100 := h.mod_hundred_of_nine
  omega

/-- Every reverse divisor with multiplier `4` satisfies `x % 4 = 2`. -/
theorem IsReverseDivisorWith.mod_four_of_four {x : ℕ} (h : IsReverseDivisorWith 4 x) :
    x % 4 = 2 := by
  have h100 := h.mod_hundred_of_four
  omega

/-! ### Part 4: The `9`-multiplier reverse-divisor family -/

/-- Decoding `k` base-10 nines `[9, ..., 9]` yields `10 ^ k - 1`. -/
@[simp, grind =]
theorem fromDigitsMSB_replicate_nine (k : ℕ) :
    fromDigitsMSB (List.replicate k 9) = 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, fromDigitsMSB_cons, List.length_replicate, ih, pow_succ']
    have hpos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    omega

private lemma fromDigitsMSB_pair_replicate_nine_pair (a b k c d : ℕ) :
    fromDigitsMSB ([a, b] ++ List.replicate k 9 ++ [c, d]) =
      ((10 * a + b) * 10 ^ k + (10 ^ k - 1)) * 100 + (10 * c + d) := by
  rw [fromDigitsMSB_append, fromDigitsMSB_append]
  simp only [fromDigitsMSB_cons, fromDigitsMSB_nil, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.length_replicate, fromDigitsMSB_replicate_nine]
  ring

/-- Closed form for the `n`-digit `9`-multiplier family (`n > 3`):
`11 * (10 ^ (n - 2) - 1) = fromDigitsMSB [1, 0, 9, ..., 9, 8, 9]`. -/
theorem eleven_mul_pow_sub_one_eq_nineFamily {n : ℕ} (hn : 3 < n) :
    11 * (10 ^ (n - 2) - 1) = fromDigitsMSB (nineFamilyDigits n) := by
  rw [nineFamilyDigits_def, fromDigitsMSB_pair_replicate_nine_pair]
  have hpow : 10 ^ (n - 2) = 100 * 10 ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
    ring
  have hpos : 1 ≤ 10 ^ (n - 4) := Nat.one_le_pow (n - 4) 10 (by decide)
  rw [hpow]
  omega

/-- Repunit factorization `11 * (10 ^ m - 1) = 99 * Nat.baseRepunit 10 m`. -/
theorem eleven_mul_pow_sub_one_eq_99_mul_baseRepunit (m : ℕ) :
    11 * (10 ^ m - 1) = 99 * Nat.baseRepunit 10 m := by
  rw [← Nat.mul_baseRepunit_eq_pow_sub_one 10 m]
  ring

/-- Multiplying the `n`-digit `9`-family number (`n > 3`) by `9` reverses its digits:
`9 * fromDigitsMSB (nineFamilyDigits n) = fromDigitsMSB (nineFamilyRevDigits n)`. -/
theorem nine_mul_nineFamily_eq_nineFamilyRev {n : ℕ} (hn : 3 < n) :
    9 * fromDigitsMSB (nineFamilyDigits n) = fromDigitsMSB (nineFamilyRevDigits n) := by
  rw [← eleven_mul_pow_sub_one_eq_nineFamily hn, nineFamilyRevDigits_def,
    fromDigitsMSB_pair_replicate_nine_pair]
  have hpow : 10 ^ (n - 2) = 100 * 10 ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
    ring
  have hpos : 1 ≤ 10 ^ (n - 4) := Nat.one_le_pow (n - 4) 10 (by decide)
  rw [hpow]
  omega

/-- For every `n > 3`, `fromDigitsMSB (nineFamilyDigits n)` is a reverse divisor with multiplier
`9`. -/
theorem isReverseDivisorWith_nine_nineFamily {n : ℕ} (hn : 3 < n) :
    IsReverseDivisorWith 9 (fromDigitsMSB (nineFamilyDigits n)) := by
  have hn4 : 4 ≤ n := by omega
  have hhd := hasDigits_fromDigitsMSB_nineFamily hn4
  have hrev : revDigits n (fromDigitsMSB (nineFamilyDigits n)) =
      9 * fromDigitsMSB (nineFamilyDigits n) := by
    rw [revDigits_fromDigitsMSB_nineFamily hn4, nine_mul_nineFamily_eq_nineFamilyRev hn]
  have hpos := hhd.pos
  rw [isReverseDivisorWith_def]
  exact ⟨n, by omega, hhd, by omega, by decide, by decide, hrev⟩

/-- For every `n > 3`, `fromDigitsMSB (nineFamilyDigits n)` is a reverse divisor. -/
theorem isReverseDivisor_nineFamily {n : ℕ} (hn : 3 < n) :
    IsReverseDivisor (fromDigitsMSB (nineFamilyDigits n)) :=
  (isReverseDivisorWith_nine_nineFamily hn).isReverseDivisor

/-- For every `m > 1`, `11 * (10 ^ m - 1)` is a reverse divisor with multiplier `9`. -/
theorem isReverseDivisorWith_nine_eleven_mul_pow_sub_one {m : ℕ} (hm : 1 < m) :
    IsReverseDivisorWith 9 (11 * (10 ^ m - 1)) := by
  have hn : 3 < m + 2 := by omega
  have hEq := eleven_mul_pow_sub_one_eq_nineFamily hn
  rw [Nat.add_sub_cancel] at hEq
  rw [hEq]
  exact isReverseDivisorWith_nine_nineFamily hn

/-- For every `m > 1`, `11 * (10 ^ m - 1)` is a reverse divisor. -/
theorem isReverseDivisor_eleven_mul_pow_sub_one {m : ℕ} (hm : 1 < m) :
    IsReverseDivisor (11 * (10 ^ m - 1)) :=
  (isReverseDivisorWith_nine_eleven_mul_pow_sub_one hm).isReverseDivisor

/-! ### Part 5: The `4`-multiplier reverse-divisor family -/

/-- Closed form for the `n`-digit `4`-multiplier family (`n > 3`):
`2 * 11 * (10 ^ (n - 2) - 1) = fromDigitsMSB [2, 1, 9, ..., 9, 7, 8]`. -/
theorem two_mul_eleven_mul_pow_sub_one_eq_fourFamily {n : ℕ} (hn : 3 < n) :
    2 * 11 * (10 ^ (n - 2) - 1) = fromDigitsMSB (fourFamilyDigits n) := by
  rw [fourFamilyDigits_def, fromDigitsMSB_pair_replicate_nine_pair]
  have hpow : 10 ^ (n - 2) = 100 * 10 ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
    ring
  have hpos : 1 ≤ 10 ^ (n - 4) := Nat.one_le_pow (n - 4) 10 (by decide)
  rw [hpow]
  omega

/-- Equivalent `22 * (10 ^ (n - 2) - 1)` closed form for `fromDigitsMSB (fourFamilyDigits n)`
(`n > 3`). -/
theorem twentyTwo_mul_pow_sub_one_eq_fourFamily {n : ℕ} (hn : 3 < n) :
    22 * (10 ^ (n - 2) - 1) = fromDigitsMSB (fourFamilyDigits n) :=
  two_mul_eleven_mul_pow_sub_one_eq_fourFamily hn

/-- Multiplying the `n`-digit `4`-family number (`n > 3`) by `4` reverses its digits:
`4 * fromDigitsMSB (fourFamilyDigits n) = fromDigitsMSB (fourFamilyRevDigits n)`. -/
theorem four_mul_fourFamily_eq_fourFamilyRev {n : ℕ} (hn : 3 < n) :
    4 * fromDigitsMSB (fourFamilyDigits n) = fromDigitsMSB (fourFamilyRevDigits n) := by
  rw [← twentyTwo_mul_pow_sub_one_eq_fourFamily hn, fourFamilyRevDigits_def,
    fromDigitsMSB_pair_replicate_nine_pair]
  have hpow : 10 ^ (n - 2) = 100 * 10 ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
    ring
  have hpos : 1 ≤ 10 ^ (n - 4) := Nat.one_le_pow (n - 4) 10 (by decide)
  rw [hpow]
  omega

/-- For every `n > 3`, `fromDigitsMSB (fourFamilyDigits n)` is a reverse divisor with multiplier
`4`. -/
theorem isReverseDivisorWith_four_fourFamily {n : ℕ} (hn : 3 < n) :
    IsReverseDivisorWith 4 (fromDigitsMSB (fourFamilyDigits n)) := by
  have hn4 : 4 ≤ n := by omega
  have hhd := hasDigits_fromDigitsMSB_fourFamily hn4
  have hrev : revDigits n (fromDigitsMSB (fourFamilyDigits n)) =
      4 * fromDigitsMSB (fourFamilyDigits n) := by
    rw [revDigits_fromDigitsMSB_fourFamily hn4, four_mul_fourFamily_eq_fourFamilyRev hn]
  have hpos := hhd.pos
  rw [isReverseDivisorWith_def]
  exact ⟨n, by omega, hhd, by omega, by decide, by decide, hrev⟩

/-- For every `n > 3`, `fromDigitsMSB (fourFamilyDigits n)` is a reverse divisor. -/
theorem isReverseDivisor_fourFamily {n : ℕ} (hn : 3 < n) :
    IsReverseDivisor (fromDigitsMSB (fourFamilyDigits n)) :=
  (isReverseDivisorWith_four_fourFamily hn).isReverseDivisor

/-- For every `m > 1`, `22 * (10 ^ m - 1)` is a reverse divisor with multiplier `4`. -/
theorem isReverseDivisorWith_four_twentyTwo_mul_pow_sub_one {m : ℕ} (hm : 1 < m) :
    IsReverseDivisorWith 4 (22 * (10 ^ m - 1)) := by
  have hn : 3 < m + 2 := by omega
  have hEq := twentyTwo_mul_pow_sub_one_eq_fourFamily hn
  rw [Nat.add_sub_cancel] at hEq
  rw [hEq]
  exact isReverseDivisorWith_four_fourFamily hn

/-- For every `m > 1`, `22 * (10 ^ m - 1)` is a reverse divisor. -/
theorem isReverseDivisor_twentyTwo_mul_pow_sub_one {m : ℕ} (hm : 1 < m) :
    IsReverseDivisor (22 * (10 ^ m - 1)) :=
  (isReverseDivisorWith_four_twentyTwo_mul_pow_sub_one hm).isReverseDivisor

/-! ### Part 6: Single-block reverse divisors and multi-block counterexamples -/

/-- A natural number is a basic (single-block) reverse divisor if it has the form
`11 * (10 ^ m - 1)` or `22 * (10 ^ m - 1)` for some `m > 1`. -/
def IsBasicReverseDivisor (x : ℕ) : Prop :=
  ∃ m, 1 < m ∧ (x = 11 * (10 ^ m - 1) ∨ x = 22 * (10 ^ m - 1))

/-- Definitional unfolding of `IsBasicReverseDivisor`. -/
theorem isBasicReverseDivisor_def (x : ℕ) :
    IsBasicReverseDivisor x ↔
      ∃ m, 1 < m ∧ (x = 11 * (10 ^ m - 1) ∨ x = 22 * (10 ^ m - 1)) := Iff.rfl

/-- Every basic (single-block) reverse divisor is a reverse divisor. -/
theorem IsBasicReverseDivisor.isReverseDivisor {x : ℕ} (h : IsBasicReverseDivisor x) :
    IsReverseDivisor x := by
  rcases (isBasicReverseDivisor_def x).mp h with ⟨m, hm, rfl | rfl⟩
  · exact isReverseDivisor_eleven_mul_pow_sub_one hm
  · exact isReverseDivisor_twentyTwo_mul_pow_sub_one hm

private lemma isReverseDivisorWith_of_ofDigits_reverse {n k x : ℕ} (hn : 2 ≤ n)
    (hx_lo : 10 ^ (n - 1) ≤ x) (hx_hi : x < 10 ^ n) (hk1 : 1 < k) (hk10 : k < 10)
    (hrev : Nat.ofDigits 10 (Nat.digits 10 x).reverse = k * x) :
    IsReverseDivisorWith k x := by
  have hx : HasDigits n x := (hasDigits_def n x).mpr ⟨by omega, hx_lo, hx_hi⟩
  have hrev' : revDigits n x = k * x := (revDigits_eq_ofDigits_reverse hx).trans hrev
  have h2x : 2 * x ≤ k * x := Nat.mul_le_mul_right x hk1
  have hx_pos : 0 < x := hx.pos
  have hne : x ≠ revDigits n x := by omega
  exact (isReverseDivisorWith_def k x).mpr ⟨n, hn, hx, hne, hk1, hk10, hrev'⟩

/-- The two-block number `10891089` is a reverse divisor with multiplier `9`
(`98019801 = 9 * 10891089`). -/
theorem isReverseDivisorWith_nine_10891089 : IsReverseDivisorWith 9 10891089 :=
  isReverseDivisorWith_of_ofDigits_reverse (n := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The two-block number `10891089` is a reverse divisor. -/
theorem isReverseDivisor_10891089 : IsReverseDivisor 10891089 :=
  isReverseDivisorWith_nine_10891089.isReverseDivisor

/-- The reverse divisor `10891089` does not belong to the single-block family
`IsBasicReverseDivisor`. -/
theorem not_isBasicReverseDivisor_10891089 : ¬ IsBasicReverseDivisor 10891089 := by
  rw [isBasicReverseDivisor_def]
  rintro ⟨m, _, hEq | hEq⟩
  · rcases le_or_gt m 5 with hm5 | hm6
    · have hp : 10 ^ m ≤ 10 ^ 5 := Nat.pow_le_pow_right (by decide) hm5
      omega
    · have hp : 10 ^ 6 ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hm6
      omega
  · omega

/-- The two-block number `21782178` is a reverse divisor with multiplier `4`
(`87128712 = 4 * 21782178`). -/
theorem isReverseDivisorWith_four_21782178 : IsReverseDivisorWith 4 21782178 :=
  isReverseDivisorWith_of_ofDigits_reverse (n := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The two-block number `21782178` is a reverse divisor. -/
theorem isReverseDivisor_21782178 : IsReverseDivisor 21782178 :=
  isReverseDivisorWith_four_21782178.isReverseDivisor

/-- The reverse divisor `21782178` does not belong to the single-block family
`IsBasicReverseDivisor`. -/
theorem not_isBasicReverseDivisor_21782178 : ¬ IsBasicReverseDivisor 21782178 := by
  rw [isBasicReverseDivisor_def]
  rintro ⟨m, _, hEq | hEq⟩
  · rcases le_or_gt m 6 with hm6 | hm7
    · have hp : 10 ^ m ≤ 10 ^ 6 := Nat.pow_le_pow_right (by decide) hm6
      omega
    · have hp : 10 ^ 7 ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hm7
      omega
  · rcases le_or_gt m 5 with hm5 | hm6
    · have hp : 10 ^ m ≤ 10 ^ 5 := Nat.pow_le_pow_right (by decide) hm5
      omega
    · have hp : 10 ^ 6 ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hm6
      omega

end Papers.arxiv_2404_06656
