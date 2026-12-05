module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias C. Relyea, "The Quadratic and Cubic
   Characters of 2", arXiv:2410.21646, https://arxiv.org/abs/2410.21646, DOI:
   https://doi.org/10.1080/0025570X.2025.2574223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.IntegralDomain

/-!
# The Quadratic Character of 2

This module formalizes the quadratic reciprocity laws and Gauss's *Disquisitiones Arithmeticae*
determination of the quadratic character of `2` from the first two sections ("From the Beginning"
and "The Quadratic Character of 2") of Matias C. Relyea, *The Quadratic and Cubic Characters of
2* (`arXiv:2410.21646`).

All statements are formulated on canonical Mathlib carriers (`legendreSym`, `ZMod`, `IsSquare`,
`Int.ModEq`, `Nat.Prime`, and `(ZMod p)ˣ`). In particular, Gauss's four-part characterization of
when `2` and `-2` are quadratic residues modulo an odd prime `p` is proved directly from Gauss's
elementary strong-induction descent on composite moduli and his primitive-root congruence argument
modulo primes of the form `8n + 1`, without appealing to quadratic Gauss sums.

## Main declarations

* `Papers.«arxiv-2410.21646».isSquare_zmod_iff_exists_sq_modEq`,
  `Papers.«arxiv-2410.21646».legendreSym_eq_one_iff_exists_sq`,
  `Papers.«arxiv-2410.21646».legendreSym_eq_neg_one_iff_not_exists_sq`,
  `Papers.«arxiv-2410.21646».legendreSym_eq_zero_iff_dvd`:
  equivalence between `IsSquare (a : ZMod p)`, integer congruence solvability
  `∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]`, and the values `1`, `-1`, `0` of `legendreSym p a`.
* `Papers.«arxiv-2410.21646».law_of_quadratic_reciprocity`:
  the Law of Quadratic Reciprocity `(p / q)(q / p) = (-1) ^ (((p - 1) / 2) * ((q - 1) / 2))` for
  distinct odd primes `p` and `q`.
* `Papers.«arxiv-2410.21646».second_supplement_quadratic_reciprocity`,
  `Papers.«arxiv-2410.21646».two_is_quadratic_residue_of_mod_eight_eq_one_or_seven`,
  `Papers.«arxiv-2410.21646».two_is_quadratic_nonresidue_of_mod_eight_eq_three_or_five`:
  the Second Supplement `(2 / p) = (-1) ^ ((p ^ 2 - 1) / 8)` and its congruence-class
  characterization modulo `8`.
* `Papers.«arxiv-2410.21646».exists_prime_factor_mod_eight_three_or_five`,
  `Papers.«arxiv-2410.21646».exists_prime_factor_mod_eight_five_or_seven`:
  prime-factor existence in residue classes `{3, 5}` and `{5, 7}` modulo `8`.
* `Papers.«arxiv-2410.21646».gauss_descent_two`,
  `Papers.«arxiv-2410.21646».not_exists_sq_congr_two_of_mod_eight_three_or_five`,
  `Papers.«arxiv-2410.21646».gauss_descent_neg_two`,
  `Papers.«arxiv-2410.21646».not_exists_sq_congr_neg_two_of_mod_eight_five_or_seven`:
  Gauss's strong-induction descent steps ruling out `x ^ 2 ≡ 2 (mod t)` for `t ≡ 3, 5 (mod 8)`
  and `x ^ 2 ≡ -2 (mod t)` for `t ≡ 5, 7 (mod 8)`.
* `Papers.«arxiv-2410.21646».gauss_primitive_root_identities`,
  `Papers.«arxiv-2410.21646».gauss_primitive_root_one_mod_eight`:
  Gauss's primitive-root congruence identities `(a ^ (2n) ± 1) ^ 2 = ±2 * a ^ (2n)` modulo a
  prime `p = 8n + 1`, deducing that both `2` and `-2` are quadratic residues modulo `p`.
* `Papers.«arxiv-2410.21646».gauss_form_quadratic_character_of_two`,
  `Papers.«arxiv-2410.21646».gauss_form_quadratic_character_of_two_modEq`,
  `Papers.«arxiv-2410.21646».second_supplement_of_gauss_form`:
  Gauss's four-part characterization of the quadratic characters of `2` and `-2` across
  `p = 8n + 3`, `8n + 5`, `8n + 7`, and `8n + 1`, together with an independent derivation of the
  Second Supplement directly from Gauss's inductive proof.
* `Papers.«arxiv-2410.21646».example_eleven_quadratic_nonresidue`:
  verification that `x ^ 2 ≡ 2 (mod 11)` has no integer solution via both `(2 / 11) = (-1) ^ 15`
  and `11 = 8 * 1 + 3`.

## Source correspondence

* `main.tex`, line 549 (Footnote 1): `isSquare_zmod_iff_exists_sq_modEq`,
  `legendreSym_eq_one_iff_exists_sq`, `legendreSym_eq_neg_one_iff_not_exists_sq`,
  `legendreSym_eq_zero_iff_dvd`, `legendreSym_eq_zero_iff_modEq_zero`.
* `main.tex`, lines 550–555 (`\label{the law of quadratic reciprocity}`):
  `two_dvd_sub_one_of_prime_ne_two`, `law_of_quadratic_reciprocity`.
* `main.tex`, lines 557–562 (`\label{supplement to quadratic reciprocity}`):
  `eight_dvd_sq_sub_one_of_prime_ne_two`, `second_supplement_quadratic_reciprocity`.
  (The introductory cubic statements `\label{The Law of Cubic Reciprocity}` on lines 577–582 and
  `\label{Theorem: MAIN THEOREM}` on lines 593–595 are formalized in `CubicReciprocity.lean` and
  `CubicCharacterTwo.lean`.)
* `main.tex`, line 602: `two_is_quadratic_residue_of_mod_eight_eq_one_or_seven`,
  `two_is_quadratic_nonresidue_of_mod_eight_eq_three_or_five`.
* `main.tex`, lines 603–627 (`\label{Proposition: Gauss form of quad char of 2}` and proof):
  `exists_prime_factor_mod_eight_three_or_five`, `exists_prime_factor_mod_eight_five_or_seven`,
  `gauss_descent_two`, `not_exists_sq_congr_two_of_mod_eight_three_or_five`,
  `gauss_descent_neg_two`, `not_exists_sq_congr_neg_two_of_mod_eight_five_or_seven`,
  `gauss_primitive_root_identities`, `gauss_primitive_root_one_mod_eight`,
  `gauss_form_quadratic_character_of_two`, `gauss_form_quadratic_character_of_two_modEq`,
  `second_supplement_of_gauss_form`.
* `main.tex`, lines 629–631 (Example 1, `p = 11`): `example_eleven_quadratic_nonresidue`.
-/

public section

namespace Papers.arxiv_2410_21646

/-! ### Legendre symbol and integer quadratic congruences -/

/-- An integer `a` is a square in `ZMod n` if and only if the quadratic congruence
`x ^ 2 ≡ a [ZMOD n]` admits an integer solution. -/
theorem isSquare_zmod_iff_exists_sq_modEq (n : ℕ) (a : ℤ) :
    IsSquare (a : ZMod n) ↔ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD n] := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨ZMod.cast y, (ZMod.intCast_eq_intCast_iff _ a n).mp ?_⟩
    rw [Int.cast_pow, ZMod.intCast_zmod_cast, sq, ← hy]
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod n), ?_⟩
    rw [← sq, ← Int.cast_pow]
    exact ((ZMod.intCast_eq_intCast_iff (x ^ 2) a n).mpr hx).symm

/-- For a prime `p`, the Legendre symbol `legendreSym p a` vanishes if and only if `p` divides
`a` in `ℤ`. -/
theorem legendreSym_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ↔ (p : ℤ) ∣ a := by
  rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For a prime `p`, the Legendre symbol `legendreSym p a` vanishes if and only if
`a ≡ 0 [ZMOD p]`. -/
theorem legendreSym_eq_zero_iff_modEq_zero {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ↔ a ≡ 0 [ZMOD p] := by
  rw [legendreSym_eq_zero_iff_dvd, Int.modEq_zero_iff_dvd]

/-- For a prime `p`, `legendreSym p a = 1` if and only if `p` does not divide `a` and the
quadratic congruence `x ^ 2 ≡ a [ZMOD p]` is solvable in `ℤ`. -/
theorem legendreSym_eq_one_iff_exists_sq {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 1 ↔ ¬(p : ℤ) ∣ a ∧ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p] := by
  by_cases hdvd : (p : ℤ) ∣ a
  · simp [(legendreSym_eq_zero_iff_dvd a).mpr hdvd, hdvd]
  · have ha0 : (a : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [legendreSym.eq_one_iff p ha0, isSquare_zmod_iff_exists_sq_modEq]
    simp [hdvd]

/-- For a prime `p`, `legendreSym p a = -1` if and only if the quadratic congruence
`x ^ 2 ≡ a [ZMOD p]` has no solution in `ℤ`. -/
theorem legendreSym_eq_neg_one_iff_not_exists_sq {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = -1 ↔ ¬∃ x : ℤ, x ^ 2 ≡ a [ZMOD p] := by
  rw [legendreSym.eq_neg_one_iff, isSquare_zmod_iff_exists_sq_modEq]

/-! ### The Law of Quadratic Reciprocity and its Second Supplement -/

/-- For an odd prime `p`, `p - 1` is divisible by `2`, so `(p - 1) / 2` is an exact quotient. -/
theorem two_dvd_sub_one_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    2 ∣ p - 1 := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  lia

/-- **The Law of Quadratic Reciprocity**: for distinct odd primes `p` and `q`, the product of
Legendre symbols `(p / q) * (q / p)` equals `(-1) ^ (((p - 1) / 2) * ((q - 1) / 2))`. -/
theorem law_of_quadratic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  have hq_odd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq
  have hp_div : (p - 1) / 2 = p / 2 := by lia
  have hq_div : (q - 1) / 2 = q / 2 := by lia
  rw [hp_div, hq_div]
  exact legendreSym.quadratic_reciprocity hp hq hpq

private lemma eight_dvd_sq_sub_one_of_mod_two_eq_one {n : ℕ} (hn : n % 2 = 1) :
    8 ∣ n ^ 2 - 1 := by
  set m := n / 8
  have hm : n = 8 * m + n % 8 := (Nat.div_add_mod n 8).symm
  have hr : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by lia
  rcases hr with h1 | h3 | h5 | h7
  · refine ⟨8 * m ^ 2 + 2 * m, ?_⟩
    have hsq : n ^ 2 = 8 * (8 * m ^ 2 + 2 * m) + 1 := by rw [hm, h1]; ring
    rw [hsq, Nat.add_sub_cancel]
  · refine ⟨8 * m ^ 2 + 6 * m + 1, ?_⟩
    have hsq : n ^ 2 = 8 * (8 * m ^ 2 + 6 * m + 1) + 1 := by rw [hm, h3]; ring
    rw [hsq, Nat.add_sub_cancel]
  · refine ⟨8 * m ^ 2 + 10 * m + 3, ?_⟩
    have hsq : n ^ 2 = 8 * (8 * m ^ 2 + 10 * m + 3) + 1 := by rw [hm, h5]; ring
    rw [hsq, Nat.add_sub_cancel]
  · refine ⟨8 * m ^ 2 + 14 * m + 6, ?_⟩
    have hsq : n ^ 2 = 8 * (8 * m ^ 2 + 14 * m + 6) + 1 := by rw [hm, h7]; ring
    rw [hsq, Nat.add_sub_cancel]

/-- For an odd prime `p`, `p ^ 2 - 1` is divisible by `8`, so `(p ^ 2 - 1) / 8` is an exact
quotient. -/
theorem eight_dvd_sq_sub_one_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    8 ∣ p ^ 2 - 1 :=
  eight_dvd_sq_sub_one_of_mod_two_eq_one ((Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp)

private lemma neg_one_pow_sq_sub_one_div_eight {n : ℕ} (hn : n % 2 = 1) :
    (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  set m := n / 8
  have hm : n = 8 * m + n % 8 := (Nat.div_add_mod n 8).symm
  have hr : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by lia
  rcases hr with h1 | h3 | h5 | h7
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + m)) := by
      have hsq : n ^ 2 = 8 * (2 * (4 * m ^ 2 + m)) + 1 := by rw [hm, h1]; ring
      rw [hsq, Nat.add_sub_cancel]
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * m ^ 2 + m) := by
      rw [hsub, Nat.mul_div_right _ (by decide)]
    simp [h1, hdiv, pow_mul]
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + 3 * m) + 1) := by
      have hsq : n ^ 2 = 8 * (2 * (4 * m ^ 2 + 3 * m) + 1) + 1 := by rw [hm, h3]; ring
      rw [hsq, Nat.add_sub_cancel]
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * m ^ 2 + 3 * m) + 1 := by
      rw [hsub, Nat.mul_div_right _ (by decide)]
    simp [h3, hdiv, pow_add, pow_mul]
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + 5 * m + 1) + 1) := by
      have hsq : n ^ 2 = 8 * (2 * (4 * m ^ 2 + 5 * m + 1) + 1) + 1 := by rw [hm, h5]; ring
      rw [hsq, Nat.add_sub_cancel]
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * m ^ 2 + 5 * m + 1) + 1 := by
      rw [hsub, Nat.mul_div_right _ (by decide)]
    simp [h5, hdiv, pow_add, pow_mul]
  · have hsub : n ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + 7 * m + 3)) := by
      have hsq : n ^ 2 = 8 * (2 * (4 * m ^ 2 + 7 * m + 3)) + 1 := by rw [hm, h7]; ring
      rw [hsq, Nat.add_sub_cancel]
    have hdiv : (n ^ 2 - 1) / 8 = 2 * (4 * m ^ 2 + 7 * m + 3) := by
      rw [hsub, Nat.mul_div_right _ (by decide)]
    simp [h7, hdiv, pow_mul]

/-- **Second Supplement to Quadratic Reciprocity**: for an odd prime `p`, the Legendre symbol of
`2` modulo `p` equals `(-1) ^ ((p ^ 2 - 1) / 8)`. -/
theorem second_supplement_quadratic_reciprocity {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight, neg_one_pow_sq_sub_one_div_eight hp_odd]
  simp [hp_odd]

/-- If a prime `p` satisfies `p ≡ 1` or `p ≡ 7` modulo `8`, then `2` is a quadratic residue
modulo `p` (`x ^ 2 ≡ 2 [ZMOD p]` is solvable). -/
theorem two_is_quadratic_residue_of_mod_eight_eq_one_or_seven {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) :
    ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD p] := by
  have hp2 : p ≠ 2 := by lia
  have hleg : legendreSym p 2 = 1 := by
    rw [second_supplement_quadratic_reciprocity hp2, neg_one_pow_sq_sub_one_div_eight (by lia)]
    simp [hp8]
  exact ((legendreSym_eq_one_iff_exists_sq 2).mp hleg).2

/-- If a prime `p` satisfies `p ≡ 3` or `p ≡ 5` modulo `8`, then `2` is a quadratic nonresidue
modulo `p` (`x ^ 2 ≡ 2 [ZMOD p]` has no integer solution). -/
theorem two_is_quadratic_nonresidue_of_mod_eight_eq_three_or_five {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    ¬∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD p] := by
  have hp2 : p ≠ 2 := by lia
  have hnot17 : ¬(p % 8 = 1 ∨ p % 8 = 7) := by lia
  have hleg : legendreSym p 2 = -1 := by
    rw [second_supplement_quadratic_reciprocity hp2, neg_one_pow_sq_sub_one_div_eight (by lia)]
    simp [hnot17]
  exact (legendreSym_eq_neg_one_iff_not_exists_sq 2).mp hleg

/-! ### Gauss's inductive descent and primitive-root proof of the quadratic character of 2 -/

private lemma mod_eight_three_or_five_of_mul :
    ∀ a < 8, ∀ b < 8, ¬(a = 3 ∨ a = 5) → ((a * b) % 8 = 3 ∨ (a * b) % 8 = 5) →
      b = 3 ∨ b = 5 := by
  decide

private lemma mod_eight_five_or_seven_of_mul :
    ∀ a < 8, ∀ b < 8, ¬(a = 5 ∨ a = 7) → ((a * b) % 8 = 5 ∨ (a * b) % 8 = 7) →
      b = 5 ∨ b = 7 := by
  decide

private lemma mod_eight_swap_three_five :
    ∀ a < 8, ∀ b < 8, (a * b) % 8 = 7 → (a = 3 → b = 5) ∧ (a = 5 → b = 3) := by
  decide

private lemma mod_eight_swap_five_seven :
    ∀ a < 8, ∀ b < 8, (a * b) % 8 = 3 → (a = 5 → b = 7) ∧ (a = 7 → b = 5) := by
  decide

/-- Every natural number congruent to `3` or `5` modulo `8` has a prime divisor congruent to
`3` or `5` modulo `8` (since a product of integers congruent to `1` or `7` modulo `8` remains
congruent to `1` or `7` modulo `8`). -/
theorem exists_prime_factor_mod_eight_three_or_five {t : ℕ} (ht : t % 8 = 3 ∨ t % 8 = 5) :
    ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ (q % 8 = 3 ∨ q % 8 = 5) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have ht1 : t ≠ 1 := by lia
    set q := t.minFac
    have hq_prime : q.Prime := Nat.minFac_prime ht1
    have hq_dvd : q ∣ t := Nat.minFac_dvd t
    obtain ⟨m, htm⟩ := hq_dvd
    by_cases hq8 : q % 8 = 3 ∨ q % 8 = 5
    · exact ⟨q, hq_prime, ⟨m, htm⟩, hq8⟩
    · have hq_ge : 2 ≤ q := hq_prime.two_le
      have hm_lt : m < t := by
        have ht_pos : 0 < t := by lia
        nlinarith
      have hm8 : m % 8 = 3 ∨ m % 8 = 5 := by
        have hmul : ((q % 8) * (m % 8)) % 8 = 3 ∨ ((q % 8) * (m % 8)) % 8 = 5 := by
          rw [← Nat.mul_mod, ← htm]
          exact ht
        exact mod_eight_three_or_five_of_mul (q % 8) (Nat.mod_lt q (by decide))
          (m % 8) (Nat.mod_lt m (by decide)) hq8 hmul
      obtain ⟨r, hr_prime, hr_dvd, hr8⟩ := ih m hm_lt hm8
      exact ⟨r, hr_prime, dvd_trans hr_dvd ⟨q, by lia⟩, hr8⟩

/-- Every natural number congruent to `5` or `7` modulo `8` has a prime divisor congruent to
`5` or `7` modulo `8` (since a product of integers congruent to `1` or `3` modulo `8` remains
congruent to `1` or `3` modulo `8`). -/
theorem exists_prime_factor_mod_eight_five_or_seven {t : ℕ} (ht : t % 8 = 5 ∨ t % 8 = 7) :
    ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ (q % 8 = 5 ∨ q % 8 = 7) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have ht1 : t ≠ 1 := by lia
    set q := t.minFac
    have hq_prime : q.Prime := Nat.minFac_prime ht1
    have hq_dvd : q ∣ t := Nat.minFac_dvd t
    obtain ⟨m, htm⟩ := hq_dvd
    by_cases hq8 : q % 8 = 5 ∨ q % 8 = 7
    · exact ⟨q, hq_prime, ⟨m, htm⟩, hq8⟩
    · have hq_ge : 2 ≤ q := hq_prime.two_le
      have hm_lt : m < t := by
        have ht_pos : 0 < t := by lia
        nlinarith
      have hm8 : m % 8 = 5 ∨ m % 8 = 7 := by
        have hmul : ((q % 8) * (m % 8)) % 8 = 5 ∨ ((q % 8) * (m % 8)) % 8 = 7 := by
          rw [← Nat.mul_mod, ← htm]
          exact ht
        exact mod_eight_five_or_seven_of_mul (q % 8) (Nat.mod_lt q (by decide))
          (m % 8) (Nat.mod_lt m (by decide)) hq8 hmul
      obtain ⟨r, hr_prime, hr_dvd, hr8⟩ := ih m hm_lt hm8
      exact ⟨r, hr_prime, dvd_trans hr_dvd ⟨q, by lia⟩, hr8⟩

private lemma exists_odd_lt_sq_modEq {t : ℕ} (ht_odd : t % 2 = 1) (ht_ge : 3 ≤ t) {c : ℤ}
    (hc_not_dvd : ¬(t : ℤ) ∣ c) (hx : ∃ x : ℤ, x ^ 2 ≡ c [ZMOD t]) :
    ∃ a : ℕ, Odd a ∧ a < t ∧ (a : ℤ) ^ 2 ≡ c [ZMOD t] := by
  obtain ⟨x, hx⟩ := hx
  have ht_pos : (0 : ℤ) < t := by lia
  set r : ℕ := (x % (t : ℤ)).toNat
  have hr_nonneg : 0 ≤ x % (t : ℤ) := Int.emod_nonneg x ht_pos.ne'
  have hr_lt_int : x % (t : ℤ) < t := Int.emod_lt_of_pos x ht_pos
  have hr_cast : (r : ℤ) = x % (t : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < t := by lia
  have hr_mod : (r : ℤ) ≡ x [ZMOD t] := by
    rw [hr_cast]
    exact Int.mod_modEq x t
  have hr_sq : (r : ℤ) ^ 2 ≡ c [ZMOD t] := (hr_mod.pow 2).trans hx
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hpos
    · exfalso
      apply hc_not_dvd
      rw [hr0] at hr_sq
      simpa using hr_sq.symm.dvd
    · exact hpos
  by_cases hodd : r % 2 = 1
  · exact ⟨r, Nat.odd_iff.mpr hodd, hr_lt, hr_sq⟩
  · refine ⟨t - r, ?_, by lia, ?_⟩
    · rw [Nat.odd_iff]
      lia
    · have hsub : ((t - r : ℕ) : ℤ) = (t : ℤ) - (r : ℤ) := Nat.cast_sub hr_lt.le
      have hcongr : ((t - r : ℕ) : ℤ) ≡ -(r : ℤ) [ZMOD t] := by
        rw [hsub, Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      have hsq : (-(r : ℤ)) ^ 2 = (r : ℤ) ^ 2 := by ring
      exact (hcongr.pow 2).trans (hsq ▸ hr_sq)

private lemma odd_sq_mod_eight {a : ℕ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  rcases ha with ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    · have h : (2 * (2 * m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 ∧
          (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by
        constructor <;> ring
      lia

/-- **Gauss's descent step for `+2`**: if `t ≡ 3` or `5 (mod 8)` and `x ^ 2 ≡ 2 [ZMOD t]` is
solvable, then there exist `a, u : ℕ` with `Odd a`, `a < t`, `0 < u < t`, `a ^ 2 = 2 + t * u`,
`u ≡ 5` or `3 (mod 8)` (swapping `3` and `5` relative to `t`), and `a ^ 2 ≡ 2 [ZMOD u]`. -/
theorem gauss_descent_two {t : ℕ} (ht : t % 8 = 3 ∨ t % 8 = 5)
    (hx : ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD t]) :
    ∃ a u : ℕ, Odd a ∧ a < t ∧ 0 < u ∧ u < t ∧ a ^ 2 = 2 + t * u ∧
      ((t % 8 = 3 → u % 8 = 5) ∧ (t % 8 = 5 → u % 8 = 3)) ∧
      (u % 8 = 3 ∨ u % 8 = 5) ∧ (a : ℤ) ^ 2 ≡ 2 [ZMOD u] := by
  have ht_ge : 3 ≤ t := by lia
  have ht_odd : t % 2 = 1 := by lia
  have hnot_dvd : ¬(t : ℤ) ∣ (2 : ℤ) := by
    intro hdvd
    have hle : (t : ℤ) ≤ 2 := Int.le_of_dvd (by lia) hdvd
    lia
  obtain ⟨a, ha_odd, ha_lt, ha_mod⟩ := exists_odd_lt_sq_modEq ht_odd ht_ge hnot_dvd hx
  have ha_ge : 3 ≤ a := by
    have ha1 : a ≠ 1 := by
      rintro rfl
      have hdvd1 : (t : ℤ) ∣ (2 - 1 : ℤ) := ha_mod.dvd
      have hle1 : (t : ℤ) ≤ 1 := Int.le_of_dvd (by lia) hdvd1
      lia
    rcases ha_odd with ⟨k, rfl⟩
    lia
  have ha_sq_ge : 9 ≤ a ^ 2 := by nlinarith
  have hdvd_int : (t : ℤ) ∣ ((a : ℤ) ^ 2 - 2) := ha_mod.symm.dvd
  have hdvd_nat : t ∣ a ^ 2 - 2 := by
    have hcast : ((a ^ 2 - 2 : ℕ) : ℤ) = (a : ℤ) ^ 2 - 2 := by lia
    exact Int.ofNat_dvd.mp (hcast ▸ hdvd_int)
  obtain ⟨u, hu_eq⟩ := hdvd_nat
  have ha2_eq : a ^ 2 = 2 + t * u := by lia
  have hu_pos : 0 < u := by nlinarith
  have hu_lt : u < t := by
    have hlt : t * u < t * t := by nlinarith
    exact (Nat.mul_lt_mul_left (by lia)).mp hlt
  have ha_mod8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha_odd
  have htu_mod8 : ((t % 8) * (u % 8)) % 8 = 7 := by
    rw [← Nat.mul_mod]
    lia
  have hswap : (t % 8 = 3 → u % 8 = 5) ∧ (t % 8 = 5 → u % 8 = 3) :=
    mod_eight_swap_three_five (t % 8) (Nat.mod_lt t (by decide))
      (u % 8) (Nat.mod_lt u (by decide)) htu_mod8
  have hu_mod8 : u % 8 = 3 ∨ u % 8 = 5 := by lia
  have ha_mod_u : (a : ℤ) ^ 2 ≡ 2 [ZMOD u] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(t : ℤ), ?_⟩
    have hcast : (a : ℤ) ^ 2 = 2 + (t : ℤ) * (u : ℤ) := by exact_mod_cast ha2_eq
    linarith
  exact ⟨a, u, ha_odd, ha_lt, hu_pos, hu_lt, ha2_eq, hswap, hu_mod8, ha_mod_u⟩

/-- By strong induction via `gauss_descent_two`, `2` is not a quadratic residue modulo any natural
number `t` congruent to `3` or `5` modulo `8`. -/
theorem not_exists_sq_congr_two_of_mod_eight_three_or_five {t : ℕ}
    (ht : t % 8 = 3 ∨ t % 8 = 5) :
    ¬∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD t] := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hx
    obtain ⟨a, u, -, -, -, hu_lt, -, -, hu_mod8, ha_mod_u⟩ := gauss_descent_two ht hx
    exact ih u hu_lt hu_mod8 ⟨a, ha_mod_u⟩

/-- **Gauss's descent step for `-2`**: if `t ≡ 5` or `7 (mod 8)` and `x ^ 2 ≡ -2 [ZMOD t]` is
solvable, then there exist `a, u : ℕ` with `Odd a`, `a < t`, `0 < u < t`, `a ^ 2 + 2 = t * u`,
`u ≡ 7` or `5 (mod 8)` (swapping `5` and `7` relative to `t`), and `a ^ 2 ≡ -2 [ZMOD u]`. -/
theorem gauss_descent_neg_two {t : ℕ} (ht : t % 8 = 5 ∨ t % 8 = 7)
    (hx : ∃ x : ℤ, x ^ 2 ≡ -2 [ZMOD t]) :
    ∃ a u : ℕ, Odd a ∧ a < t ∧ 0 < u ∧ u < t ∧ a ^ 2 + 2 = t * u ∧
      ((t % 8 = 5 → u % 8 = 7) ∧ (t % 8 = 7 → u % 8 = 5)) ∧
      (u % 8 = 5 ∨ u % 8 = 7) ∧ (a : ℤ) ^ 2 ≡ -2 [ZMOD u] := by
  have ht_ge : 5 ≤ t := by lia
  have ht_odd : t % 2 = 1 := by lia
  have hnot_dvd : ¬(t : ℤ) ∣ (-2 : ℤ) := by
    intro hdvd
    have hle : (t : ℤ) ≤ 2 := Int.le_of_dvd (by lia) (dvd_neg.mp hdvd)
    lia
  obtain ⟨a, ha_odd, ha_lt, ha_mod⟩ := exists_odd_lt_sq_modEq ht_odd (by lia) hnot_dvd hx
  have hdvd_int : (t : ℤ) ∣ ((a : ℤ) ^ 2 - (-2)) := ha_mod.symm.dvd
  have hdvd_nat : t ∣ a ^ 2 + 2 := by
    have hcast : ((a ^ 2 + 2 : ℕ) : ℤ) = (a : ℤ) ^ 2 - (-2) := by push_cast; ring
    exact Int.ofNat_dvd.mp (hcast ▸ hdvd_int)
  obtain ⟨u, hu_eq⟩ := hdvd_nat
  have hu_pos : 0 < u := by nlinarith
  have hu_lt : u < t := by
    have ha_le : a ≤ t - 1 := by lia
    have hlt : t * u < t * t := by nlinarith
    exact (Nat.mul_lt_mul_left (by lia)).mp hlt
  have ha_mod8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha_odd
  have htu_mod8 : ((t % 8) * (u % 8)) % 8 = 3 := by
    rw [← Nat.mul_mod, ← hu_eq]
    lia
  have hswap : (t % 8 = 5 → u % 8 = 7) ∧ (t % 8 = 7 → u % 8 = 5) :=
    mod_eight_swap_five_seven (t % 8) (Nat.mod_lt t (by decide))
      (u % 8) (Nat.mod_lt u (by decide)) htu_mod8
  have hu_mod8 : u % 8 = 5 ∨ u % 8 = 7 := by lia
  have ha_mod_u : (a : ℤ) ^ 2 ≡ -2 [ZMOD u] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(t : ℤ), ?_⟩
    have hcast : (a : ℤ) ^ 2 + 2 = (t : ℤ) * (u : ℤ) := by exact_mod_cast hu_eq
    linarith
  exact ⟨a, u, ha_odd, ha_lt, hu_pos, hu_lt, hu_eq, hswap, hu_mod8, ha_mod_u⟩

/-- By strong induction via `gauss_descent_neg_two`, `-2` is not a quadratic residue modulo any
natural number `t` congruent to `5` or `7` modulo `8`. -/
theorem not_exists_sq_congr_neg_two_of_mod_eight_five_or_seven {t : ℕ}
    (ht : t % 8 = 5 ∨ t % 8 = 7) :
    ¬∃ x : ℤ, x ^ 2 ≡ -2 [ZMOD t] := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hx
    obtain ⟨a, u, -, -, -, hu_lt, -, -, hu_mod8, ha_mod_u⟩ := gauss_descent_neg_two ht hx
    exact ih u hu_lt hu_mod8 ⟨a, ha_mod_u⟩

/-- **Gauss's primitive-root congruence identities modulo `p = 8n + 1`**: for any prime `p` of the
form `8n + 1` and any generator `a` of the cyclic unit group `(ZMod p)ˣ`, writing `k = n.toNat`
gives `a ^ (4k) = -1`, `(a ^ (2k) + 1) ^ 2 = 2 * a ^ (2k)`, and
`(a ^ (2k) - 1) ^ 2 = -2 * a ^ (2k)` in `ZMod p`, together with the Legendre-symbol identities
`legendreSym p (2 * a ^ (2k)) = legendreSym p 2 = 1` and
`legendreSym p (-2 * a ^ (2k)) = legendreSym p (-2) = 1`. -/
theorem gauss_primitive_root_identities {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hpn : (p : ℤ) = 8 * n + 1) {a : (ZMod p)ˣ}
    (ha : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers a) :
    (a : ZMod p) ^ (4 * n.toNat) = -1 ∧
      ((a : ZMod p) ^ (2 * n.toNat) + 1) ^ 2 = 2 * (a : ZMod p) ^ (2 * n.toNat) ∧
      ((a : ZMod p) ^ (2 * n.toNat) - 1) ^ 2 = -2 * (a : ZMod p) ^ (2 * n.toNat) ∧
      legendreSym p 2 = 1 ∧ legendreSym p (-2) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have hn_pos : 1 ≤ n := by lia
  set k : ℕ := n.toNat
  have hp_eq : p = 8 * k + 1 := by lia
  have hk_pos : 0 < k := by lia
  have hord : orderOf a = 8 * k := by
    have hzpow : Subgroup.zpowers a = ⊤ :=
      Subgroup.ext fun x ↦ ⟨fun _ ↦ Subgroup.mem_top x, fun _ ↦ ha x⟩
    calc
      orderOf a = Nat.card (Subgroup.zpowers a) := (Nat.card_zpowers a).symm
      _ = Nat.card (⊤ : Subgroup (ZMod p)ˣ) := by rw [hzpow]
      _ = Nat.card (ZMod p)ˣ := Subgroup.card_top
      _ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
      _ = Fintype.card (ZMod p) - 1 := Fintype.card_units (α := ZMod p)
      _ = p - 1 := by rw [ZMod.card p]
      _ = 8 * k := by lia
  have ha8k_units : a ^ (8 * k) = 1 := hord ▸ pow_orderOf_eq_one a
  have ha4k_sq : ((a : ZMod p) ^ (4 * k)) ^ 2 = 1 := by
    calc
      ((a : ZMod p) ^ (4 * k)) ^ 2 = (a : ZMod p) ^ (8 * k) := by
        rw [← pow_mul]
        congr 1
        lia
      _ = ((a ^ (8 * k) : (ZMod p)ˣ) : ZMod p) := (Units.val_pow_eq_pow_val a (8 * k)).symm
      _ = 1 := by rw [ha8k_units, Units.val_one]
  have ha4k_ne_one : (a : ZMod p) ^ (4 * k) ≠ 1 := by
    intro h1
    have h1_units : a ^ (4 * k) = 1 := by
      ext
      simpa [Units.val_pow_eq_pow_val] using h1
    have hdvd : orderOf a ∣ 4 * k := orderOf_dvd_iff_pow_eq_one.mpr h1_units
    rw [hord] at hdvd
    have hle : 8 * k ≤ 4 * k := Nat.le_of_dvd (by lia) hdvd
    lia
  have ha4k : (a : ZMod p) ^ (4 * k) = -1 :=
    (sq_eq_one_iff.mp ha4k_sq).resolve_left ha4k_ne_one
  have hpow4 : ((a : ZMod p) ^ (2 * k)) ^ 2 = (a : ZMod p) ^ (4 * k) := by
    rw [← pow_mul]
    congr 1
    lia
  have hplus : ((a : ZMod p) ^ (2 * k) + 1) ^ 2 = 2 * (a : ZMod p) ^ (2 * k) := by
    calc
      ((a : ZMod p) ^ (2 * k) + 1) ^ 2
          = ((a : ZMod p) ^ (2 * k)) ^ 2 + 2 * (a : ZMod p) ^ (2 * k) + 1 := by ring
      _ = -1 + 2 * (a : ZMod p) ^ (2 * k) + 1 := by rw [hpow4, ha4k]
      _ = 2 * (a : ZMod p) ^ (2 * k) := by ring
  have hminus : ((a : ZMod p) ^ (2 * k) - 1) ^ 2 = -2 * (a : ZMod p) ^ (2 * k) := by
    calc
      ((a : ZMod p) ^ (2 * k) - 1) ^ 2
          = ((a : ZMod p) ^ (2 * k)) ^ 2 - 2 * (a : ZMod p) ^ (2 * k) + 1 := by ring
      _ = -1 - 2 * (a : ZMod p) ^ (2 * k) + 1 := by rw [hpow4, ha4k]
      _ = -2 * (a : ZMod p) ^ (2 * k) := by ring
  -- Evaluate the Legendre symbols (2 * a^(2k) / p) and (-2 * a^(2k) / p) via multiplicativity
  set aZ : ℤ := ((a : ZMod p).val : ℤ)
  have haZ_cast : (aZ : ZMod p) = (a : ZMod p) := by
    simp [aZ]
  have ha_ne0 : (a : ZMod p) ≠ 0 := Units.ne_zero a
  have haZ_pow_ne0 : ((aZ ^ k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_pow, haZ_cast]
    exact pow_ne_zero k ha_ne0
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    lia
  have h_leg_ak_sq : legendreSym p ((aZ ^ k) ^ 2) = 1 :=
    legendreSym.sq_one' p haZ_pow_ne0
  have haZ_2k : aZ ^ (2 * k) = (aZ ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2]
  have h_leg_pos : legendreSym p 2 = 1 := by
    have hprod_ne0 : ((2 * aZ ^ (2 * k) : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [haZ_cast]
      exact mul_ne_zero h2_ne0 (pow_ne_zero (2 * k) ha_ne0)
    have hprod_sq : IsSquare ((2 * aZ ^ (2 * k) : ℤ) : ZMod p) := by
      refine ⟨(a : ZMod p) ^ (2 * k) + 1, ?_⟩
      push_cast
      rw [haZ_cast, ← sq, hplus]
    have h1 : legendreSym p (2 * aZ ^ (2 * k)) = 1 :=
      (legendreSym.eq_one_iff p hprod_ne0).mpr hprod_sq
    rw [legendreSym.mul, haZ_2k, h_leg_ak_sq, mul_one] at h1
    exact h1
  have h_leg_neg : legendreSym p (-2) = 1 := by
    have hneg2_ne0 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2_ne0
    have hprod_ne0 : ((-2 * aZ ^ (2 * k) : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [haZ_cast]
      exact mul_ne_zero hneg2_ne0 (pow_ne_zero (2 * k) ha_ne0)
    have hprod_sq : IsSquare ((-2 * aZ ^ (2 * k) : ℤ) : ZMod p) := by
      refine ⟨(a : ZMod p) ^ (2 * k) - 1, ?_⟩
      push_cast
      rw [haZ_cast, ← sq, hminus]
    have h1 : legendreSym p (-2 * aZ ^ (2 * k)) = 1 :=
      (legendreSym.eq_one_iff p hprod_ne0).mpr hprod_sq
    rw [legendreSym.mul, haZ_2k, h_leg_ak_sq, mul_one] at h1
    exact h1
  exact ⟨ha4k, hplus, hminus, h_leg_pos, h_leg_neg⟩

/-- **Gauss's primitive-root theorem for primes `p = 8n + 1`**: using a primitive root `a` of the
cyclic group `(ZMod p)ˣ`, both `2` and `-2` are squares in `ZMod p`. -/
theorem gauss_primitive_root_one_mod_eight {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hpn : (p : ℤ) = 8 * n + 1) :
    (∃ a : (ZMod p)ˣ, (∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers a) ∧
      (a : ZMod p) ^ (4 * n.toNat) = -1 ∧
      ((a : ZMod p) ^ (2 * n.toNat) + 1) ^ 2 = 2 * (a : ZMod p) ^ (2 * n.toNat) ∧
      ((a : ZMod p) ^ (2 * n.toNat) - 1) ^ 2 = -2 * (a : ZMod p) ^ (2 * n.toNat)) ∧
      IsSquare (2 : ZMod p) ∧ IsSquare (-2 : ZMod p) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨ha4k, hplus, hminus, hleg2, hleg_neg2⟩ := gauss_primitive_root_identities hpn ha
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by lia) hdvd
    lia
  have hneg2_ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr h2_ne0
  have hsq2 : IsSquare (2 : ZMod p) := by
    simpa using (legendreSym.eq_one_iff p h2_ne0).mp hleg2
  have hsq_neg2 : IsSquare (-2 : ZMod p) := by
    simpa using (legendreSym.eq_one_iff p hneg2_ne0).mp hleg_neg2
  exact ⟨⟨a, ha, ha4k, hplus, hminus⟩, hsq2, hsq_neg2⟩

private lemma legendreSym_neg_one_eq_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  have hp_div : (p - 1) / 2 = p / 2 := by lia
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow hp_odd, hp_div]

/-- **Gauss's four-part form of the quadratic character of `2` and `-2`**: for any integer `n` and
any prime `p`,
1. if `p = 8n + 3`, then `2` is a nonresidue and `-2` is a residue modulo `p`;
2. if `p = 8n + 5`, then both `2` and `-2` are nonresidues modulo `p`;
3. if `p = 8n + 7`, then `-2` is a nonresidue and `2` is a residue modulo `p`;
4. if `p = 8n + 1`, then both `2` and `-2` are residues modulo `p`. -/
theorem gauss_form_quadratic_character_of_two (n : ℤ) {p : ℕ} (hp : p.Prime) :
    ((p : ℤ) = 8 * n + 3 → ¬IsSquare (2 : ZMod p) ∧ IsSquare (-2 : ZMod p)) ∧
      ((p : ℤ) = 8 * n + 5 → ¬IsSquare (2 : ZMod p) ∧ ¬IsSquare (-2 : ZMod p)) ∧
      ((p : ℤ) = 8 * n + 7 → ¬IsSquare (-2 : ZMod p) ∧ IsSquare (2 : ZMod p)) ∧
      ((p : ℤ) = 8 * n + 1 → IsSquare (2 : ZMod p) ∧ IsSquare (-2 : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case (1): p = 8n + 3
    intro hpn
    have hp8 : p % 8 = 3 := by lia
    have hp2 : p ≠ 2 := by lia
    have hnot2 : ¬IsSquare (2 : ZMod p) := by
      have h := not_exists_sq_congr_two_of_mod_eight_three_or_five (Or.inl hp8)
      simpa [← isSquare_zmod_iff_exists_sq_modEq] using h
    have hleg2 : legendreSym p 2 = -1 := by
      exact (legendreSym.eq_neg_one_iff (p := p) (a := 2)).mpr (by simpa using hnot2)
    have hleg_neg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym_neg_one_eq_pow hp2]
      have hdiv : (p - 1) / 2 = 2 * (2 * n.toNat) + 1 := by lia
      simp [hdiv, pow_add, pow_mul]
    have hleg_neg2 : legendreSym p (-2) = 1 := by
      have hmul : legendreSym p (-1 * 2) = legendreSym p (-1) * legendreSym p 2 :=
        legendreSym.mul p (-1) 2
      norm_num [hleg_neg1, hleg2] at hmul
      exact hmul
    have hneg2_ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd
      have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by lia) (dvd_neg.mp hdvd)
      lia
    have hsq_neg2 : IsSquare (-2 : ZMod p) := by
      simpa using (legendreSym.eq_one_iff p hneg2_ne0).mp hleg_neg2
    exact ⟨hnot2, hsq_neg2⟩
  · -- Case (2): p = 8n + 5
    intro hpn
    have hp8 : p % 8 = 5 := by lia
    have hnot2 : ¬IsSquare (2 : ZMod p) := by
      have h := not_exists_sq_congr_two_of_mod_eight_three_or_five (Or.inr hp8)
      simpa [← isSquare_zmod_iff_exists_sq_modEq] using h
    have hnot_neg2 : ¬IsSquare (-2 : ZMod p) := by
      have h := not_exists_sq_congr_neg_two_of_mod_eight_five_or_seven (Or.inl hp8)
      simpa [← isSquare_zmod_iff_exists_sq_modEq] using h
    exact ⟨hnot2, hnot_neg2⟩
  · -- Case (3): p = 8n + 7
    intro hpn
    have hp8 : p % 8 = 7 := by lia
    have hp2 : p ≠ 2 := by lia
    have hnot_neg2 : ¬IsSquare (-2 : ZMod p) := by
      have h := not_exists_sq_congr_neg_two_of_mod_eight_five_or_seven (Or.inr hp8)
      simpa [← isSquare_zmod_iff_exists_sq_modEq] using h
    have hleg_neg2 : legendreSym p (-2) = -1 := by
      exact (legendreSym.eq_neg_one_iff (p := p) (a := -2)).mpr (by simpa using hnot_neg2)
    have hleg_neg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym_neg_one_eq_pow hp2]
      have hdiv : (p - 1) / 2 = 2 * (2 * n.toNat + 1) + 1 := by lia
      simp [hdiv, pow_add, pow_mul]
    have hleg2 : legendreSym p 2 = 1 := by
      have hmul : legendreSym p (-1 * 2) = legendreSym p (-1) * legendreSym p 2 :=
        legendreSym.mul p (-1) 2
      norm_num [hleg_neg1, hleg_neg2] at hmul
      linarith
    have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd
      have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by lia) hdvd
      lia
    have hsq2 : IsSquare (2 : ZMod p) := by
      simpa using (legendreSym.eq_one_iff p h2_ne0).mp hleg2
    exact ⟨hnot_neg2, hsq2⟩
  · -- Case (4): p = 8n + 1
    intro hpn
    exact (gauss_primitive_root_one_mod_eight hpn).2

/-- Integer-congruence formulation of `gauss_form_quadratic_character_of_two` in terms of
solvability of `x ^ 2 ≡ 2 [ZMOD p]` and `x ^ 2 ≡ -2 [ZMOD p]`. -/
theorem gauss_form_quadratic_character_of_two_modEq (n : ℤ) {p : ℕ} (hp : p.Prime) :
    ((p : ℤ) = 8 * n + 3 →
        (¬∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD p]) ∧ (∃ x : ℤ, x ^ 2 ≡ -2 [ZMOD p])) ∧
      ((p : ℤ) = 8 * n + 5 →
        (¬∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD p]) ∧ (¬∃ x : ℤ, x ^ 2 ≡ -2 [ZMOD p])) ∧
      ((p : ℤ) = 8 * n + 7 →
        (¬∃ x : ℤ, x ^ 2 ≡ -2 [ZMOD p]) ∧ (∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD p])) ∧
      ((p : ℤ) = 8 * n + 1 →
        (∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD p]) ∧ (∃ x : ℤ, x ^ 2 ≡ -2 [ZMOD p])) := by
  have h := gauss_form_quadratic_character_of_two n hp
  have h2 : IsSquare (2 : ZMod p) ↔ ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD p] := by
    simpa using isSquare_zmod_iff_exists_sq_modEq p 2
  have hneg2 : IsSquare (-2 : ZMod p) ↔ ∃ x : ℤ, x ^ 2 ≡ -2 [ZMOD p] := by
    simpa using isSquare_zmod_iff_exists_sq_modEq p (-2)
  simpa only [← h2, ← hneg2] using h

/-- Direct derivation of `(2 / p) = (-1) ^ ((p ^ 2 - 1) / 8)` from Gauss's four-part elementary
inductive characterization `gauss_form_quadratic_character_of_two`. -/
theorem second_supplement_of_gauss_form {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp_prime).mpr hp
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by lia) hdvd
    have hp_ge : 2 ≤ p := hp_prime.two_le
    lia
  set n : ℤ := ((p / 8 : ℕ) : ℤ)
  have hg := gauss_form_quadratic_character_of_two n hp_prime
  rw [neg_one_pow_sq_sub_one_div_eight hp_odd]
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by lia
  rcases hr with h1 | h3 | h5 | h7
  · have hsq : IsSquare (2 : ZMod p) := (hg.2.2.2 (by lia)).1
    have hleg : legendreSym p 2 = 1 := (legendreSym.eq_one_iff p h2_ne0).mpr (by simpa using hsq)
    simp [h1, hleg]
  · have hnsq : ¬IsSquare (2 : ZMod p) := (hg.1 (by lia)).1
    have hleg : legendreSym p 2 = -1 :=
      (legendreSym.eq_neg_one_iff (p := p) (a := 2)).mpr (by simpa using hnsq)
    simp [h3, hleg]
  · have hnsq : ¬IsSquare (2 : ZMod p) := (hg.2.1 (by lia)).1
    have hleg : legendreSym p 2 = -1 :=
      (legendreSym.eq_neg_one_iff (p := p) (a := 2)).mpr (by simpa using hnsq)
    simp [h5, hleg]
  · have hsq : IsSquare (2 : ZMod p) := (hg.2.2.1 (by lia)).2
    have hleg : legendreSym p 2 = 1 := (legendreSym.eq_one_iff p h2_ne0).mpr (by simpa using hsq)
    simp [h7, hleg]

/-! ### Concrete evaluation at `p = 11` -/

/-- Primality witness `Fact (Nat.Prime 11)` scoped to this namespace. -/
scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Modulo `11 = 8 * 1 + 3`, `(2 / 11) = (-1) ^ ((11 ^ 2 - 1) / 8) = (-1) ^ 15 = -1`, so `2` is a
quadratic nonresidue and `x ^ 2 ≡ 2 [ZMOD 11]` has no integer solution. -/
theorem example_eleven_quadratic_nonresidue :
    legendreSym 11 2 = -1 ∧ ¬IsSquare (2 : ZMod 11) ∧ ¬∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 11] := by
  have h11 : Nat.Prime 11 := Fact.out
  have hleg : legendreSym 11 2 = -1 := by
    rw [second_supplement_quadratic_reciprocity (p := 11) (by decide)]
    norm_num
  have hnsq : ¬IsSquare (2 : ZMod 11) :=
    ((gauss_form_quadratic_character_of_two 1 h11).1 (by norm_num)).1
  have hmod : ¬∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 11] :=
    (legendreSym_eq_neg_one_iff_not_exists_sq (p := 11) 2).mp hleg
  exact ⟨hleg, hnsq, hmod⟩

end Papers.arxiv_2410_21646
