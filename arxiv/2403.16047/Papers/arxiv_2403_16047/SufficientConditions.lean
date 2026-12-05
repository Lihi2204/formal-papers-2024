module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Bradford, "Elemental Patterns from the
   Erd\H{o}s Straus Conjecture", arXiv:2403.16047, https://arxiv.org/abs/2403.16047. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Floor

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sufficient Divisor Conditions for the Erdős–Straus Equation

This module formalizes the sufficient divisor conditions for Type I and Type II solutions of the
Erdős–Straus equation `(4 : ℚ) / p = 1 / x + 1 / y + 1 / z` for prime `p`, together with the
modular divisor conjecture and its sufficiency for `Nat.ErdosStrausConjecture`, from Kyle Bradford,
*Elemental Patterns from the Erdős Straus Conjecture* (`arXiv:2403.16047`).

Every declaration in this module is proved under standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- Ceiling and prime-bound helpers: `ceil_quarter_eq`, `ceil_half_eq`, `int_ceil_quarter_le_iff`,
  `le_int_ceil_half_iff`, `lt_four_mul_of_prime_of_ceil_quarter_le`,
  `lt_of_prime_of_le_ceil_half`, `not_dvd_of_prime_of_pos_of_le_ceil_half`.
- Divisor-witness predicates, closed-form denominators, and Bradford's conjecture:
  `IsTypeIDivisorWitness`, `IsTypeIIDivisorWitness`, `typeISnd`, `typeIThd`, `typeIISnd`,
  `typeIIThd`, `BradfordDivisorConjecture`, `bradfordDivisorConjecture_iff_witness`.
- Type I sufficiency: `IsTypeIDivisorWitness.isTypeI`, `prop_one`, `cor_one`, `cor_one_explicit`.
- Type II sufficiency: `IsTypeIIDivisorWitness.isTypeII`, `prop_two`, `cor_two`,
  `cor_two_explicit`.
- Conjecture implication and concrete witnesses:
  `erdosStrausConjecture_of_bradfordDivisorConjecture`, `isTypeIDivisorWitness_five_two_two`,
  `isTypeIIDivisorWitness_five_two_one`, `isTypeIIDivisorWitness_two_one_one`,
  `isTypeIDivisorWitness_seventyThree_twenty_ten`, `not_exists_isTypeIDivisorWitness_two`.

## Source correspondence

- `divisors.tex`:
  - Abstract (lines 17–27) and Conjecture 1 (`\label{conj: one}`, lines 136–144):
    `IsTypeIDivisorWitness`, `IsTypeIIDivisorWitness`, `BradfordDivisorConjecture`,
    `bradfordDivisorConjecture_iff_witness`, `erdosStrausConjecture_of_bradfordDivisorConjecture`.
  - Proposition 1 (`\label{prop: one}`, lines 45–59; proof lines 242–312):
    `typeISnd`, `typeIThd`, `IsTypeIDivisorWitness.sub_dvd_mul_add`,
    `IsTypeIDivisorWitness.sub_dvd_thd_num`, `IsTypeIDivisorWitness.cast_typeISnd_rat`,
    `IsTypeIDivisorWitness.cast_typeIThd_rat`, `prop_one`.
  - Corollary 1 (`\label{cor: one}`, lines 63–69; proof lines 316–336):
    `IsTypeIDivisorWitness.isTypeI`, `cor_one`, `cor_one_explicit`.
  - Proposition 2 (`\label{prop: two}`, lines 75–89; proof lines 340–382):
    `typeIISnd`, `typeIIThd`, `IsTypeIIDivisorWitness.sub_dvd_add`,
    `IsTypeIIDivisorWitness.sub_dvd_add_div_sq`, `IsTypeIIDivisorWitness.cast_typeIISnd_rat`,
    `IsTypeIIDivisorWitness.cast_typeIIThd_rat`, `prop_two`.
  - Corollary 2 (`\label{cor: two}`, lines 93–99; proof lines 386–404):
    `IsTypeIIDivisorWitness.isTypeII`, `cor_two`, `cor_two_explicit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16047

open PaperLib

/-! ### 1. Ceiling Identities and Prime Positivity Bounds -/

/-- Closed-form natural ceiling identity `⌈(p : ℚ) / 4⌉₊ = (p + 3) / 4`. -/
@[simp, grind =]
theorem ceil_quarter_eq (p : ℕ) : ⌈(p : ℚ) / 4⌉₊ = (p + 3) / 4 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Nat.ceil_eq_iff (by omega), lt_div_iff₀ (by positivity : (0 : ℚ) < 4),
      div_le_iff₀ (by positivity : (0 : ℚ) < 4)]
    exact ⟨by exact_mod_cast (show ((p + 3) / 4 - 1) * 4 < p by omega),
      by exact_mod_cast (show p ≤ (p + 3) / 4 * 4 by omega)⟩

/-- Closed-form natural ceiling identity `⌈(p : ℚ) / 2⌉₊ = (p + 1) / 2`. -/
@[simp, grind =]
theorem ceil_half_eq (p : ℕ) : ⌈(p : ℚ) / 2⌉₊ = (p + 1) / 2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Nat.ceil_eq_iff (by omega), lt_div_iff₀ (by positivity : (0 : ℚ) < 2),
      div_le_iff₀ (by positivity : (0 : ℚ) < 2)]
    exact ⟨by exact_mod_cast (show ((p + 1) / 2 - 1) * 2 < p by omega),
      by exact_mod_cast (show p ≤ (p + 1) / 2 * 2 by omega)⟩

/-- Compatibility between integer ceiling `⌈(p : ℚ) / 4⌉` and natural ceiling `⌈(p : ℚ) / 4⌉₊`. -/
@[simp]
theorem int_ceil_quarter_le_iff {p x : ℕ} :
    ⌈(p : ℚ) / 4⌉ ≤ (x : ℤ) ↔ ⌈(p : ℚ) / 4⌉₊ ≤ x := by
  rw [← Int.natCast_ceil_eq_ceil (by positivity : (0 : ℚ) ≤ (p : ℚ) / 4), Int.ofNat_le]

/-- Compatibility between integer ceiling `⌈(p : ℚ) / 2⌉` and natural ceiling `⌈(p : ℚ) / 2⌉₊`. -/
@[simp]
theorem le_int_ceil_half_iff {p x : ℕ} :
    (x : ℤ) ≤ ⌈(p : ℚ) / 2⌉ ↔ x ≤ ⌈(p : ℚ) / 2⌉₊ := by
  rw [← Int.natCast_ceil_eq_ceil (by positivity : (0 : ℚ) ≤ (p : ℚ) / 2), Int.ofNat_le]

/-- For a prime `p` and `⌈(p : ℚ) / 4⌉₊ ≤ x`, one has `p < 4 * x` (since `4 ∤ p`). -/
theorem lt_four_mul_of_prime_of_ceil_quarter_le {p x : ℕ} (hp : p.Prime)
    (hx : ⌈(p : ℚ) / 4⌉₊ ≤ x) : p < 4 * x := by
  rw [ceil_quarter_eq] at hx
  have hp2 : 2 ≤ p := hp.two_le
  have h4np : p % 4 ≠ 0 := by
    intro hm
    have hdvd : 4 ∣ p := Nat.dvd_of_mod_eq_zero hm
    rcases hp.eq_one_or_self_of_dvd 4 hdvd with h1 | h4
    · omega
    · subst h4; exact absurd hp (by decide)
  omega

/-- For a prime `p` and `x ≤ ⌈(p : ℚ) / 2⌉₊`, one has `x < p`. -/
theorem lt_of_prime_of_le_ceil_half {p x : ℕ} (hp : p.Prime)
    (hx : x ≤ ⌈(p : ℚ) / 2⌉₊) : x < p := by
  rw [ceil_half_eq] at hx
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- For a prime `p` and `0 < x ≤ ⌈(p : ℚ) / 2⌉₊`, `p` does not divide `x`. -/
theorem not_dvd_of_prime_of_pos_of_le_ceil_half {p x : ℕ} (hp : p.Prime) (hx0 : 0 < x)
    (hx : x ≤ ⌈(p : ℚ) / 2⌉₊) : ¬ p ∣ x := by
  have hlt : x < p := lt_of_prime_of_le_ceil_half hp hx
  exact fun hdvd ↦ absurd (Nat.le_of_dvd hx0 hdvd) (by omega)

/-! ### 2. Divisor-Witness Predicates, Closed-Form Denominators, and Bradford's Conjecture -/

/-- A *Type I divisor witness* for `(p, x, d)` satisfies `0 < x`, `⌈p / 4⌉₊ ≤ x ≤ ⌈p / 2⌉₊`,
`0 < d`, `d ∣ x ^ 2`, and `d ≡ -p * x (mod 4 * x - p)`. -/
@[expose]
def IsTypeIDivisorWitness (p x d : ℕ) : Prop :=
  0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
    0 < d ∧ d ∣ x ^ 2 ∧ (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)]

/-- Definitional equality for `IsTypeIDivisorWitness`. -/
lemma isTypeIDivisorWitness_def (p x d : ℕ) :
    IsTypeIDivisorWitness p x d =
      (0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
        0 < d ∧ d ∣ x ^ 2 ∧ (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)]) :=
  rfl

/-- Unfolding characterization of `IsTypeIDivisorWitness`. -/
@[simp, grind =]
theorem isTypeIDivisorWitness_iff {p x d : ℕ} :
    IsTypeIDivisorWitness p x d ↔
      0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
        0 < d ∧ d ∣ x ^ 2 ∧ (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] :=
  Iff.rfl

/-- Positivity `0 < x` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.pos_fst {p x d : ℕ} (h : IsTypeIDivisorWitness p x d) : 0 < x :=
  h.1

/-- Lower bound `⌈(p : ℚ) / 4⌉₊ ≤ x` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.ceil_quarter_le {p x d : ℕ} (h : IsTypeIDivisorWitness p x d) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x :=
  h.2.1

/-- Upper bound `x ≤ ⌈(p : ℚ) / 2⌉₊` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.le_ceil_half {p x d : ℕ} (h : IsTypeIDivisorWitness p x d) :
    x ≤ ⌈(p : ℚ) / 2⌉₊ :=
  h.2.2.1

/-- Positivity `0 < d` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.pos_snd {p x d : ℕ} (h : IsTypeIDivisorWitness p x d) : 0 < d :=
  h.2.2.2.1

/-- Square-divisibility `d ∣ x ^ 2` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.dvd_sq {p x d : ℕ} (h : IsTypeIDivisorWitness p x d) : d ∣ x ^ 2 :=
  h.2.2.2.2.1

/-- Modular congruence `d ≡ -p * x (mod 4 * x - p)` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.modEq {p x d : ℕ} (h : IsTypeIDivisorWitness p x d) :
    (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] :=
  h.2.2.2.2.2

/-- No Type I divisor witness can occur at `p = 2`: any `(p, x, d)` satisfying
`IsTypeIDivisorWitness p x d` has `p ≠ 2`. -/
theorem IsTypeIDivisorWitness.ne_two {p x d : ℕ}
    (h : IsTypeIDivisorWitness p x d) : p ≠ 2 := by
  rintro rfl
  have hxlo := h.ceil_quarter_le
  have hxhi := h.le_ceil_half
  rw [ceil_quarter_eq] at hxlo
  rw [ceil_half_eq] at hxhi
  have hx1 : x = 1 := by omega
  subst hx1
  have hdle : d ≤ 1 := Nat.le_of_dvd (by omega) (by simpa using h.dvd_sq)
  have hd1 : d = 1 := by have := h.pos_snd; omega
  subst hd1
  have hmod := h.modEq
  rw [Int.modEq_iff_dvd] at hmod
  norm_num at hmod

/-- A *Type II divisor witness* for `(p, x, d)` satisfies `0 < x`, `⌈p / 4⌉₊ ≤ x ≤ ⌈p / 2⌉₊`,
`0 < d`, `d ∣ x ^ 2`, `d ≤ x`, and `d ≡ -x (mod 4 * x - p)`. -/
@[expose]
def IsTypeIIDivisorWitness (p x d : ℕ) : Prop :=
  0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
    0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧ (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]

/-- Definitional equality for `IsTypeIIDivisorWitness`. -/
lemma isTypeIIDivisorWitness_def (p x d : ℕ) :
    IsTypeIIDivisorWitness p x d =
      (0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
        0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧ (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]) :=
  rfl

/-- Unfolding characterization of `IsTypeIIDivisorWitness`. -/
@[simp, grind =]
theorem isTypeIIDivisorWitness_iff {p x d : ℕ} :
    IsTypeIIDivisorWitness p x d ↔
      0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
        0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧ (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)] :=
  Iff.rfl

/-- Positivity `0 < x` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.pos_fst {p x d : ℕ} (h : IsTypeIIDivisorWitness p x d) : 0 < x :=
  h.1

/-- Lower bound `⌈(p : ℚ) / 4⌉₊ ≤ x` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.ceil_quarter_le {p x d : ℕ} (h : IsTypeIIDivisorWitness p x d) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x :=
  h.2.1

/-- Upper bound `x ≤ ⌈(p : ℚ) / 2⌉₊` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.le_ceil_half {p x d : ℕ} (h : IsTypeIIDivisorWitness p x d) :
    x ≤ ⌈(p : ℚ) / 2⌉₊ :=
  h.2.2.1

/-- Positivity `0 < d` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.pos_snd {p x d : ℕ} (h : IsTypeIIDivisorWitness p x d) : 0 < d :=
  h.2.2.2.1

/-- Square-divisibility `d ∣ x ^ 2` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.dvd_sq {p x d : ℕ} (h : IsTypeIIDivisorWitness p x d) : d ∣ x ^ 2 :=
  h.2.2.2.2.1

/-- Upper bound `d ≤ x` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.le_fst {p x d : ℕ} (h : IsTypeIIDivisorWitness p x d) : d ≤ x :=
  h.2.2.2.2.2.1

/-- Modular congruence `d ≡ -x (mod 4 * x - p)` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.modEq {p x d : ℕ} (h : IsTypeIIDivisorWitness p x d) :
    (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)] :=
  h.2.2.2.2.2.2

/-- Closed-form middle denominator `y = (p * x + d) / (4 * x - p)` for a Type I divisor witness. -/
@[expose]
def typeISnd (p x d : ℕ) : ℕ :=
  (p * x + d) / (4 * x - p)

/-- Definitional equality for `typeISnd`. -/
lemma typeISnd_def (p x d : ℕ) : typeISnd p x d = (p * x + d) / (4 * x - p) :=
  rfl

/-- Evaluation formula for `typeISnd`. -/
@[simp, grind =]
theorem typeISnd_apply (p x d : ℕ) : typeISnd p x d = (p * x + d) / (4 * x - p) :=
  rfl

/-- Closed-form largest denominator `z = p * (x + p * (x ^ 2 / d)) / (4 * x - p)` for a Type I
divisor witness. -/
@[expose]
def typeIThd (p x d : ℕ) : ℕ :=
  p * (x + p * (x ^ 2 / d)) / (4 * x - p)

/-- Definitional equality for `typeIThd`. -/
lemma typeIThd_def (p x d : ℕ) : typeIThd p x d = p * (x + p * (x ^ 2 / d)) / (4 * x - p) :=
  rfl

/-- Evaluation formula for `typeIThd`. -/
@[simp, grind =]
theorem typeIThd_apply (p x d : ℕ) : typeIThd p x d = p * (x + p * (x ^ 2 / d)) / (4 * x - p) :=
  rfl

/-- Closed-form middle denominator `y = p * (x + d) / (4 * x - p)` for a Type II divisor
witness. -/
@[expose]
def typeIISnd (p x d : ℕ) : ℕ :=
  p * (x + d) / (4 * x - p)

/-- Definitional equality for `typeIISnd`. -/
lemma typeIISnd_def (p x d : ℕ) : typeIISnd p x d = p * (x + d) / (4 * x - p) :=
  rfl

/-- Evaluation formula for `typeIISnd`. -/
@[simp, grind =]
theorem typeIISnd_apply (p x d : ℕ) : typeIISnd p x d = p * (x + d) / (4 * x - p) :=
  rfl

/-- Closed-form largest denominator `z = p * (x + x ^ 2 / d) / (4 * x - p)` for a Type II divisor
witness. -/
@[expose]
def typeIIThd (p x d : ℕ) : ℕ :=
  p * (x + x ^ 2 / d) / (4 * x - p)

/-- Definitional equality for `typeIIThd`. -/
lemma typeIIThd_def (p x d : ℕ) : typeIIThd p x d = p * (x + x ^ 2 / d) / (4 * x - p) :=
  rfl

/-- Evaluation formula for `typeIIThd`. -/
@[simp, grind =]
theorem typeIIThd_apply (p x d : ℕ) : typeIIThd p x d = p * (x + x ^ 2 / d) / (4 * x - p) :=
  rfl

/-- **Bradford's Modular Divisor Conjecture** (Kyle Bradford, *Elemental Patterns from the Erdős
Straus Conjecture*, `arXiv:2403.16047`, 2024): for every prime `p`, there exist positive integers
`x` and `d` with `⌈p / 4⌉₊ ≤ x ≤ ⌈p / 2⌉₊` and `d ∣ x ^ 2` such that either
`d ≡ -p * x (mod 4 * x - p)` or both `d ≤ x` and `d ≡ -x (mod 4 * x - p)`. -/
@[expose]
def BradfordDivisorConjecture : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ x : ℕ, 0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧
        ((d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] ∨
          (d ≤ x ∧ (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]))

/-- Definitional equality for `BradfordDivisorConjecture`. -/
lemma bradfordDivisorConjecture_def :
    BradfordDivisorConjecture =
      (∀ p : ℕ, p.Prime →
        ∃ x : ℕ, 0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
          ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧
            ((d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] ∨
              (d ≤ x ∧ (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]))) :=
  rfl

/-- Unfolding characterization of `BradfordDivisorConjecture`. -/
@[simp, grind =]
theorem bradfordDivisorConjecture_iff :
    BradfordDivisorConjecture ↔
      ∀ p : ℕ, p.Prime →
        ∃ x : ℕ, 0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
          ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧
            ((d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] ∨
              (d ≤ x ∧ (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)])) :=
  Iff.rfl

/-- Characterization of `BradfordDivisorConjecture` in terms of `IsTypeIDivisorWitness` and
`IsTypeIIDivisorWitness`. -/
theorem bradfordDivisorConjecture_iff_witness :
    BradfordDivisorConjecture ↔
      ∀ p : ℕ, p.Prime → ∃ x d : ℕ, IsTypeIDivisorWitness p x d ∨ IsTypeIIDivisorWitness p x d := by
  rw [bradfordDivisorConjecture_iff]
  constructor
  · intro h p hp
    rcases h p hp with ⟨x, hx0, hxlo, hxhi, d, hd0, hdsq, hmod | ⟨hdle, hmod⟩⟩
    · exact ⟨x, d, Or.inl ⟨hx0, hxlo, hxhi, hd0, hdsq, hmod⟩⟩
    · exact ⟨x, d, Or.inr ⟨hx0, hxlo, hxhi, hd0, hdsq, hdle, hmod⟩⟩
  · intro h p hp
    rcases h p hp with ⟨x, d, hI | hII⟩
    · exact ⟨x, hI.pos_fst, hI.ceil_quarter_le, hI.le_ceil_half, d, hI.pos_snd, hI.dvd_sq,
        Or.inl hI.modEq⟩
    · exact ⟨x, hII.pos_fst, hII.ceil_quarter_le, hII.le_ceil_half, d, hII.pos_snd, hII.dvd_sq,
        Or.inr ⟨hII.le_fst, hII.modEq⟩⟩

/-! ### 3. Type I Sufficient Condition -/

/-- Exact divisibility `(4 * x - p) ∣ p * x + d` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.sub_dvd_mul_add {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) : (4 * x - p) ∣ p * x + d := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hmod := h.modEq.symm
  rw [Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨k, hk⟩
  have hZ : ((4 * x - p : ℕ) : ℤ) ∣ ((p * x + d : ℕ) : ℤ) := by
    refine ⟨k, ?_⟩
    push_cast [hlt.le]
    linarith
  exact Int.ofNat_dvd.mp hZ

/-- Exact divisibility `(4 * x - p) ∣ p * (x + p * (x ^ 2 / d))` for a Type I divisor witness. -/
theorem IsTypeIDivisorWitness.sub_dvd_thd_num {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) : (4 * x - p) ∣ p * (x + p * (x ^ 2 / d)) := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hp_ne2 : p ≠ 2 := h.ne_two
  have hnotdvd : ¬ p ∣ x :=
    not_dvd_of_prime_of_pos_of_le_ceil_half hp h.pos_fst h.le_ceil_half
  set m : ℕ := 4 * x - p
  have hm_eq : 4 * x = m + p := by omega
  have hcop_p : Nat.Coprime m p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpm
    have hp4x : p ∣ 4 * x := by rw [hm_eq]; exact dvd_add hpm dvd_rfl
    rcases hp.dvd_mul.mp hp4x with hp4 | hpx
    · have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
      have hp_ge2 : 2 ≤ p := hp.two_le
      exact hp_ne2 (by omega)
    · exact hnotdvd hpx
  have hcop_x : Nat.Coprime m x := by
    refine Nat.coprime_of_dvd' fun q hq hqm hqx ↦ ?_
    have hqp : q ∣ p := by
      have hq4x : q ∣ 4 * x := dvd_mul_of_dvd_right hqx 4
      rw [hm_eq] at hq4x
      exact (Nat.dvd_add_right hqm).mp hq4x
    rcases hp.eq_one_or_self_of_dvd q hqp with rfl | rfl
    · exact dvd_rfl
    · exact absurd hqx hnotdvd
  have hcop : Nat.Coprime m (p * x) := hcop_p.mul_right hcop_x
  set q : ℕ := x ^ 2 / d
  have hqd : q * d = x ^ 2 := Nat.div_mul_cancel h.dvd_sq
  have hqdZ : (q : ℤ) * d = (x : ℤ) ^ 2 := by exact_mod_cast hqd
  have hmod : (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (m : ℤ)] := by
    have hmZ : (m : ℤ) = 4 * (x : ℤ) - p := by omega
    simpa [hmZ] using h.modEq
  have hdiv : (m : ℤ) ∣ ((p : ℤ) * (x + p * q)) * ((p : ℤ) * x) := by
    have h1 := hmod.symm
    rw [Int.modEq_iff_dvd] at h1
    rcases h1 with ⟨k, hk⟩
    refine ⟨(p : ℤ) ^ 2 * q * k, ?_⟩
    calc (p : ℤ) * (x + p * q) * ((p : ℤ) * x)
      _ = (p : ℤ) ^ 2 * ((x : ℤ) ^ 2 + q * ((p : ℤ) * x)) := by ring
      _ = (p : ℤ) ^ 2 * ((q : ℤ) * d + q * ((p : ℤ) * x)) := by rw [← hqdZ]
      _ = (p : ℤ) ^ 2 * q * ((d : ℤ) - -((p : ℤ) * x)) := by ring
      _ = (p : ℤ) ^ 2 * q * ((m : ℤ) * k) := by rw [hk]
      _ = (m : ℤ) * ((p : ℤ) ^ 2 * q * k) := by ring
  have hdivN : m ∣ (p * (x + p * q)) * (p * x) := by
    exact Int.ofNat_dvd.mp (by simpa [mul_assoc, mul_add] using hdiv)
  exact hcop.dvd_of_dvd_mul_right hdivN

/-- Exact multiplication identity `(4 * x - p) * typeISnd p x d = p * x + d`. -/
theorem IsTypeIDivisorWitness.mul_typeISnd {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) : (4 * x - p) * typeISnd p x d = p * x + d :=
  Nat.mul_div_cancel' (h.sub_dvd_mul_add hp)

/-- Exact multiplication identity `(4 * x - p) * typeIThd p x d = p * (x + p * (x ^ 2 / d))`. -/
theorem IsTypeIDivisorWitness.mul_typeIThd {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) :
    (4 * x - p) * typeIThd p x d = p * (x + p * (x ^ 2 / d)) :=
  Nat.mul_div_cancel' (h.sub_dvd_thd_num hp)

/-- Rational formula `(typeISnd p x d : ℚ) = (p * x + d) / (4 * x - p)` for a Type I divisor
witness. -/
theorem IsTypeIDivisorWitness.cast_typeISnd_rat {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) :
    (typeISnd p x d : ℚ) = ((p : ℚ) * x + d) / (4 * x - p) := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hsub_ne : (4 : ℚ) * x - p ≠ 0 := by
    have hltQ : (p : ℚ) < 4 * x := by exact_mod_cast hlt
    linarith
  rw [eq_div_iff hsub_ne]
  have hmulQ : (((4 * x - p : ℕ) : ℚ)) * typeISnd p x d = (p : ℚ) * x + d := by
    exact_mod_cast h.mul_typeISnd hp
  push_cast [hlt.le] at hmulQ
  linarith

/-- Rational formula `(typeIThd p x d : ℚ) = p * (x + p * (x ^ 2 / d)) / (4 * x - p)` for a Type I
divisor witness. -/
theorem IsTypeIDivisorWitness.cast_typeIThd_rat {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) :
    (typeIThd p x d : ℚ) = (p : ℚ) * (x + p * ((x : ℚ) ^ 2 / d)) / (4 * x - p) := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hsub_ne : (4 : ℚ) * x - p ≠ 0 := by
    have hltQ : (p : ℚ) < 4 * x := by exact_mod_cast hlt
    linarith
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_snd.ne'
  have hdivQ : (((x ^ 2 / d : ℕ) : ℚ)) = (x : ℚ) ^ 2 / d := by
    rw [eq_div_iff hd_ne]
    exact_mod_cast Nat.div_mul_cancel h.dvd_sq
  rw [eq_div_iff hsub_ne, ← hdivQ]
  have hmulQ : (((4 * x - p : ℕ) : ℚ)) * typeIThd p x d =
      (p : ℚ) * (x + p * ((x ^ 2 / d : ℕ) : ℚ)) := by
    exact_mod_cast (h.mul_typeIThd hp)
  push_cast [hlt.le] at hmulQ
  linarith

/-- Every Type I divisor witness `(p, x, d)` produces a Mordell Type I Erdős–Straus solution
`(x, typeISnd p x d, typeIThd p x d)` for `p`. -/
theorem IsTypeIDivisorWitness.isTypeI {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) :
    Nat.IsErdosStrausSolution.IsTypeI p x (typeISnd p x d) (typeIThd p x d) := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hm_pos : 0 < 4 * x - p := by omega
  have hp_ne2 : p ≠ 2 := h.ne_two
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have hnotdvd_x : ¬ p ∣ x :=
    not_dvd_of_prime_of_pos_of_le_ceil_half hp h.pos_fst h.le_ceil_half
  have hx_lt_p : x < p := lt_of_prime_of_le_ceil_half hp h.le_ceil_half
  have hx_hi : x ≤ (p + 1) / 2 := by simpa [ceil_half_eq] using h.le_ceil_half
  have h2x_le : 2 * x ≤ p + 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    omega
  set y := typeISnd p x d
  set z := typeIThd p x d
  have hmy : (4 * x - p) * y = p * x + d := h.mul_typeISnd hp
  have hmz : (4 * x - p) * z = p * (x + p * (x ^ 2 / d)) := h.mul_typeIThd hp
  have hxy : x ≤ y := by
    have hlt_mul : (4 * x - p) * (x - 1) < (4 * x - p) * y := by
      zify [hlt.le, h.pos_fst] at hmy ⊢
      have hxZ : (1 : ℤ) ≤ x := by exact_mod_cast h.pos_fst
      have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast h.pos_snd
      have h2xZ : 2 * (x : ℤ) ≤ p + 1 := by exact_mod_cast h2x_le
      have hid : (4 * (x : ℤ) - p) * (x - 1) - (p : ℤ) * x =
          (2 * (x : ℤ) - p - 1) * (2 * x - 1) - 1 := by ring
      have hprod_nonpos : (2 * (x : ℤ) - p - 1) * (2 * x - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    have hlt_sub : x - 1 < y := (Nat.mul_lt_mul_left hm_pos).mp hlt_mul
    have hx0 := h.pos_fst
    omega
  have hyz : y ≤ z := by
    have hd_le_sq : d ≤ x ^ 2 := Nat.le_of_dvd (pow_pos h.pos_fst 2) h.dvd_sq
    have hd_le_px : d ≤ p * x := le_trans hd_le_sq (by nlinarith)
    set q : ℕ := x ^ 2 / d
    have hqd : q * d = x ^ 2 := Nat.div_mul_cancel h.dvd_sq
    have hd_le_p2q : d ≤ p * (p * q) := by
      have hd2 : d * d ≤ (p * (p * q)) * d := by
        calc d * d ≤ (p * x) * (p * x) := Nat.mul_le_mul hd_le_px hd_le_px
          _ = p * p * x ^ 2 := by ring
          _ = p * p * (q * d) := by rw [← hqd]
          _ = (p * (p * q)) * d := by ring
      exact Nat.le_of_mul_le_mul_right hd2 h.pos_snd
    have hmul_le : (4 * x - p) * y ≤ (4 * x - p) * z := by
      rw [hmy, hmz]
      linarith
    exact Nat.le_of_mul_le_mul_left hmul_le hm_pos
  have hy_pos : 0 < y := lt_of_lt_of_le h.pos_fst hxy
  have hz_pos : 0 < z := lt_of_lt_of_le hy_pos hyz
  have hnot_py : ¬ p ∣ y := by
    intro hpy
    have hpmy : p ∣ (4 * x - p) * y := dvd_mul_of_dvd_right hpy _
    rw [hmy] at hpmy
    have hpd : p ∣ d := (Nat.dvd_add_right (dvd_mul_right p x)).mp hpmy
    have hpx2 : p ∣ x ^ 2 := dvd_trans hpd h.dvd_sq
    exact hnotdvd_x (hp.dvd_of_dvd_pow hpx2)
  rw [Nat.IsErdosStrausSolution.isTypeI_iff, Nat.isErdosStrausSolution_iff_rat]
  refine ⟨⟨hp.pos, h.pos_fst, hxy, hyz, ?_⟩, hnot_py⟩
  have hyQ : (y : ℚ) = ((p : ℚ) * x + d) / (4 * x - p) := h.cast_typeISnd_rat hp
  have hzQ : (z : ℚ) = (p : ℚ) * (x + p * ((x : ℚ) ^ 2 / d)) / (4 * x - p) :=
    h.cast_typeIThd_rat hp
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hxQ : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_fst.ne'
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_snd.ne'
  have hmQ : (4 : ℚ) * x - p ≠ 0 := by
    have hltQ : (p : ℚ) < 4 * x := by exact_mod_cast hlt
    linarith
  have hpy_pos : (0 : ℚ) < (p : ℚ) * x + d := by positivity
  have hpz_pos : (0 : ℚ) < (x : ℚ) + p * ((x : ℚ) ^ 2 / d) := by positivity
  rw [hyQ, hzQ]
  field_simp
  ring

/-- Sufficient condition for positive ordered integers `(x, y, z)` with `¬ p ∣ y` from a divisor
`d ∣ x ^ 2` satisfying `d ≡ -p * x (mod 4 * x - p)`. -/
theorem prop_one {p x d : ℕ} (hp : p.Prime) (hx_pos : 0 < x)
    (hx_lo : ⌈(p : ℚ) / 4⌉₊ ≤ x) (hx_hi : x ≤ ⌈(p : ℚ) / 2⌉₊)
    (hd_pos : 0 < d) (hd_dvd : d ∣ x ^ 2)
    (hd_mod : (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)]) :
    ∃ y z : ℕ,
      (y : ℚ) = ((p : ℚ) * x + d) / (4 * x - p) ∧
      (z : ℚ) = (p : ℚ) * (x + p * ((x : ℚ) ^ 2 / d)) / (4 * x - p) ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ≤ y ∧ y ≤ z ∧ ¬ p ∣ y := by
  have hw : IsTypeIDivisorWitness p x d := ⟨hx_pos, hx_lo, hx_hi, hd_pos, hd_dvd, hd_mod⟩
  have hI := hw.isTypeI hp
  have hsol := (Nat.IsErdosStrausSolution.isTypeI_iff.mp hI).1
  have hnp := (Nat.IsErdosStrausSolution.isTypeI_iff.mp hI).2
  exact ⟨typeISnd p x d, typeIThd p x d, hw.cast_typeISnd_rat hp, hw.cast_typeIThd_rat hp,
    hx_pos, hsol.pos_snd, hsol.pos_thd, hsol.le_fst_snd, hsol.le_snd_thd, hnp⟩

/-- Sufficient modular divisor condition for the existence of a Type I solution to the Erdős–Straus
equation for a prime `p`. -/
theorem cor_one {p : ℕ} (hp : p.Prime)
    (h : ∃ x : ℕ, 0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧
        (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)]) :
    ∃ x y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI p x y z := by
  rcases h with ⟨x, hx0, hxlo, hxhi, d, hd0, hddvd, hdmod⟩
  have hw : IsTypeIDivisorWitness p x d := ⟨hx0, hxlo, hxhi, hd0, hddvd, hdmod⟩
  exact ⟨x, typeISnd p x d, typeIThd p x d, hw.isTypeI hp⟩

/-- Explicit closed-form Type I solution `(x, typeISnd p x d, typeIThd p x d)` and rational unit
fraction decomposition `(4 : ℚ) / p = 1 / x + 1 / y + 1 / z`. -/
theorem cor_one_explicit {p x d : ℕ} (hp : p.Prime) (hx_pos : 0 < x)
    (hx_lo : ⌈(p : ℚ) / 4⌉₊ ≤ x) (hx_hi : x ≤ ⌈(p : ℚ) / 2⌉₊)
    (hd_pos : 0 < d) (hd_dvd : d ∣ x ^ 2)
    (hd_mod : (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)]) :
    Nat.IsErdosStrausSolution.IsTypeI p x (typeISnd p x d) (typeIThd p x d) ∧
      (4 : ℚ) / p = 1 / x + 1 / (typeISnd p x d : ℚ) + 1 / (typeIThd p x d : ℚ) := by
  have hw : IsTypeIDivisorWitness p x d := ⟨hx_pos, hx_lo, hx_hi, hd_pos, hd_dvd, hd_mod⟩
  have hI := hw.isTypeI hp
  have hsol := (Nat.IsErdosStrausSolution.isTypeI_iff.mp hI).1
  exact ⟨hI, (Nat.isErdosStrausSolution_iff_rat.mp hsol).2.2.2.2⟩

/-! ### 4. Type II Sufficient Condition -/

/-- Exact divisibility `(4 * x - p) ∣ x + d` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.sub_dvd_add {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) : (4 * x - p) ∣ x + d := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hmod := h.modEq.symm
  rw [Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨k, hk⟩
  have hZ : ((4 * x - p : ℕ) : ℤ) ∣ ((x + d : ℕ) : ℤ) := by
    refine ⟨k, ?_⟩
    push_cast [hlt.le]
    linarith
  exact Int.ofNat_dvd.mp hZ

/-- Exact divisibility `(4 * x - p) ∣ x + x ^ 2 / d` for a Type II divisor witness. -/
theorem IsTypeIIDivisorWitness.sub_dvd_add_div_sq {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) : (4 * x - p) ∣ x + x ^ 2 / d := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hnotdvd : ¬ p ∣ x :=
    not_dvd_of_prime_of_pos_of_le_ceil_half hp h.pos_fst h.le_ceil_half
  set m : ℕ := 4 * x - p
  have hm_eq : 4 * x = m + p := by omega
  have hcop : Nat.Coprime m x := by
    refine Nat.coprime_of_dvd' fun q hq hqm hqx ↦ ?_
    have hqp : q ∣ p := by
      have hq4x : q ∣ 4 * x := dvd_mul_of_dvd_right hqx 4
      rw [hm_eq] at hq4x
      exact (Nat.dvd_add_right hqm).mp hq4x
    rcases hp.eq_one_or_self_of_dvd q hqp with rfl | rfl
    · exact dvd_rfl
    · exact absurd hqx hnotdvd
  set q : ℕ := x ^ 2 / d
  have hqd : q * d = x ^ 2 := Nat.div_mul_cancel h.dvd_sq
  have hqdZ : (q : ℤ) * d = (x : ℤ) ^ 2 := by exact_mod_cast hqd
  have hmod : (d : ℤ) ≡ -(x : ℤ) [ZMOD (m : ℤ)] := by
    have hmZ : (m : ℤ) = 4 * (x : ℤ) - p := by omega
    simpa [hmZ] using h.modEq
  have hdiv : (m : ℤ) ∣ ((x : ℤ) + q) * (x : ℤ) := by
    have h1 := hmod.symm
    rw [Int.modEq_iff_dvd] at h1
    rcases h1 with ⟨k, hk⟩
    refine ⟨(q : ℤ) * k, ?_⟩
    calc ((x : ℤ) + q) * x
      _ = (x : ℤ) ^ 2 + q * x := by ring
      _ = (q : ℤ) * d + q * x := by rw [← hqdZ]
      _ = (q : ℤ) * ((d : ℤ) - -(x : ℤ)) := by ring
      _ = (q : ℤ) * ((m : ℤ) * k) := by rw [hk]
      _ = (m : ℤ) * ((q : ℤ) * k) := by ring
  have hdivN : m ∣ (x + q) * x := Int.ofNat_dvd.mp (by simpa [add_mul] using hdiv)
  exact hcop.dvd_of_dvd_mul_right hdivN

/-- Exact multiplication identity `(4 * x - p) * typeIISnd p x d = p * (x + d)`. -/
theorem IsTypeIIDivisorWitness.mul_typeIISnd {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) : (4 * x - p) * typeIISnd p x d = p * (x + d) :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_right (h.sub_dvd_add hp) p)

/-- Exact multiplication identity `(4 * x - p) * typeIIThd p x d = p * (x + x ^ 2 / d)`. -/
theorem IsTypeIIDivisorWitness.mul_typeIIThd {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) :
    (4 * x - p) * typeIIThd p x d = p * (x + x ^ 2 / d) :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_right (h.sub_dvd_add_div_sq hp) p)

/-- Rational formula `(typeIISnd p x d : ℚ) = p * (x + d) / (4 * x - p)` for a Type II divisor
witness. -/
theorem IsTypeIIDivisorWitness.cast_typeIISnd_rat {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) :
    (typeIISnd p x d : ℚ) = (p : ℚ) * (x + d) / (4 * x - p) := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hsub_ne : (4 : ℚ) * x - p ≠ 0 := by
    have hltQ : (p : ℚ) < 4 * x := by exact_mod_cast hlt
    linarith
  rw [eq_div_iff hsub_ne]
  have hmulQ : (((4 * x - p : ℕ) : ℚ)) * typeIISnd p x d = (p : ℚ) * (x + d) := by
    exact_mod_cast (h.mul_typeIISnd hp)
  push_cast [hlt.le] at hmulQ
  linarith

/-- Rational formula `(typeIIThd p x d : ℚ) = p * (x + x ^ 2 / d) / (4 * x - p)` for a Type II
divisor witness. -/
theorem IsTypeIIDivisorWitness.cast_typeIIThd_rat {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) :
    (typeIIThd p x d : ℚ) = (p : ℚ) * (x + (x : ℚ) ^ 2 / d) / (4 * x - p) := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hsub_ne : (4 : ℚ) * x - p ≠ 0 := by
    have hltQ : (p : ℚ) < 4 * x := by exact_mod_cast hlt
    linarith
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_snd.ne'
  have hdivQ : (((x ^ 2 / d : ℕ) : ℚ)) = (x : ℚ) ^ 2 / d := by
    rw [eq_div_iff hd_ne]
    exact_mod_cast Nat.div_mul_cancel h.dvd_sq
  rw [eq_div_iff hsub_ne, ← hdivQ]
  have hmulQ : (((4 * x - p : ℕ) : ℚ)) * typeIIThd p x d =
      (p : ℚ) * (x + ((x ^ 2 / d : ℕ) : ℚ)) := by
    exact_mod_cast (h.mul_typeIIThd hp)
  push_cast [hlt.le] at hmulQ
  linarith

/-- Every Type II divisor witness `(p, x, d)` produces a Mordell Type II Erdős–Straus solution
`(x, typeIISnd p x d, typeIIThd p x d)` for `p`. -/
theorem IsTypeIIDivisorWitness.isTypeII {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) :
    Nat.IsErdosStrausSolution.IsTypeII p x (typeIISnd p x d) (typeIIThd p x d) := by
  have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp h.ceil_quarter_le
  have hm_pos : 0 < 4 * x - p := by omega
  have hx_lt_p : x < p := lt_of_prime_of_le_ceil_half hp h.le_ceil_half
  set y := typeIISnd p x d
  set z := typeIIThd p x d
  have hmy : (4 * x - p) * y = p * (x + d) := h.mul_typeIISnd hp
  have hmz : (4 * x - p) * z = p * (x + x ^ 2 / d) := h.mul_typeIIThd hp
  have hy_eq : y = p * ((x + d) / (4 * x - p)) :=
    Nat.mul_div_assoc p (h.sub_dvd_add hp)
  have hpy : p ∣ y := ⟨(x + d) / (4 * x - p), hy_eq⟩
  have hy_pos : 0 < y := by
    refine Nat.pos_of_ne_zero fun hy0 ↦ ?_
    rw [hy0, mul_zero] at hmy
    have hp_pos := hp.pos
    have hx_pos := h.pos_fst
    have hpos_rhs : 0 < p * (x + d) := Nat.mul_pos hp_pos (by omega)
    omega
  have hp_le_y : p ≤ y := Nat.le_of_dvd hy_pos hpy
  have hxy : x ≤ y := le_trans hx_lt_p.le hp_le_y
  have hyz : y ≤ z := by
    have hqd : (x ^ 2 / d) * d = x ^ 2 := Nat.div_mul_cancel h.dvd_sq
    have hd_le_q : d ≤ x ^ 2 / d := by
      have hd2 : d * d ≤ (x ^ 2 / d) * d := by
        rw [hqd, sq]
        exact Nat.mul_le_mul h.le_fst h.le_fst
      exact Nat.le_of_mul_le_mul_right hd2 h.pos_snd
    have hmul_le : (4 * x - p) * y ≤ (4 * x - p) * z := by
      rw [hmy, hmz]
      exact Nat.mul_le_mul_left p (Nat.add_le_add_left hd_le_q x)
    exact Nat.le_of_mul_le_mul_left hmul_le hm_pos
  rw [Nat.IsErdosStrausSolution.isTypeII_iff, Nat.isErdosStrausSolution_iff_rat]
  refine ⟨⟨hp.pos, h.pos_fst, hxy, hyz, ?_⟩, hpy⟩
  have hyQ : (y : ℚ) = (p : ℚ) * (x + d) / (4 * x - p) := h.cast_typeIISnd_rat hp
  have hzQ : (z : ℚ) = (p : ℚ) * (x + (x : ℚ) ^ 2 / d) / (4 * x - p) :=
    h.cast_typeIIThd_rat hp
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hxQ : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_fst.ne'
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos_snd.ne'
  have hmQ : (4 : ℚ) * x - p ≠ 0 := by
    have hltQ : (p : ℚ) < 4 * x := by exact_mod_cast hlt
    linarith
  have hpy_pos : (0 : ℚ) < (x : ℚ) + d := by positivity
  have hpz_pos : (0 : ℚ) < (x : ℚ) + (x : ℚ) ^ 2 / d := by positivity
  rw [hyQ, hzQ]
  field_simp
  ring

/-- Sufficient condition for positive ordered integers `(x, y, z)` with `p ∣ y` from a divisor
`d ∣ x ^ 2` with `d ≤ x` satisfying `d ≡ -x (mod 4 * x - p)`. -/
theorem prop_two {p x d : ℕ} (hp : p.Prime) (hx_pos : 0 < x)
    (hx_lo : ⌈(p : ℚ) / 4⌉₊ ≤ x) (hx_hi : x ≤ ⌈(p : ℚ) / 2⌉₊)
    (hd_pos : 0 < d) (hd_dvd : d ∣ x ^ 2) (hd_le : d ≤ x)
    (hd_mod : (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]) :
    ∃ y z : ℕ,
      (y : ℚ) = (p : ℚ) * (x + d) / (4 * x - p) ∧
      (z : ℚ) = (p : ℚ) * (x + (x : ℚ) ^ 2 / d) / (4 * x - p) ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ≤ y ∧ y ≤ z ∧ p ∣ y := by
  have hw : IsTypeIIDivisorWitness p x d := ⟨hx_pos, hx_lo, hx_hi, hd_pos, hd_dvd, hd_le, hd_mod⟩
  have hII := hw.isTypeII hp
  have hsol := (Nat.IsErdosStrausSolution.isTypeII_iff.mp hII).1
  have hpy := (Nat.IsErdosStrausSolution.isTypeII_iff.mp hII).2
  exact ⟨typeIISnd p x d, typeIIThd p x d, hw.cast_typeIISnd_rat hp, hw.cast_typeIIThd_rat hp,
    hx_pos, hsol.pos_snd, hsol.pos_thd, hsol.le_fst_snd, hsol.le_snd_thd, hpy⟩

/-- Sufficient modular divisor condition for the existence of a Type II solution to the Erdős–Straus
equation for a prime `p`. -/
theorem cor_two {p : ℕ} (hp : p.Prime)
    (h : ∃ x : ℕ, 0 < x ∧ ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧
        (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]) :
    ∃ x y z : ℕ, Nat.IsErdosStrausSolution.IsTypeII p x y z := by
  rcases h with ⟨x, hx0, hxlo, hxhi, d, hd0, hddvd, hdle, hdmod⟩
  have hw : IsTypeIIDivisorWitness p x d := ⟨hx0, hxlo, hxhi, hd0, hddvd, hdle, hdmod⟩
  exact ⟨x, typeIISnd p x d, typeIIThd p x d, hw.isTypeII hp⟩

/-- Explicit closed-form Type II solution `(x, typeIISnd p x d, typeIIThd p x d)` and rational unit
fraction decomposition `(4 : ℚ) / p = 1 / x + 1 / y + 1 / z`. -/
theorem cor_two_explicit {p x d : ℕ} (hp : p.Prime) (hx_pos : 0 < x)
    (hx_lo : ⌈(p : ℚ) / 4⌉₊ ≤ x) (hx_hi : x ≤ ⌈(p : ℚ) / 2⌉₊)
    (hd_pos : 0 < d) (hd_dvd : d ∣ x ^ 2) (hd_le : d ≤ x)
    (hd_mod : (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]) :
    Nat.IsErdosStrausSolution.IsTypeII p x (typeIISnd p x d) (typeIIThd p x d) ∧
      (4 : ℚ) / p = 1 / x + 1 / (typeIISnd p x d : ℚ) + 1 / (typeIIThd p x d : ℚ) := by
  have hw : IsTypeIIDivisorWitness p x d := ⟨hx_pos, hx_lo, hx_hi, hd_pos, hd_dvd, hd_le, hd_mod⟩
  have hII := hw.isTypeII hp
  have hsol := (Nat.IsErdosStrausSolution.isTypeII_iff.mp hII).1
  exact ⟨hII, (Nat.isErdosStrausSolution_iff_rat.mp hsol).2.2.2.2⟩

/-! ### 5. Sufficiency for the Erdős–Straus Conjecture and Concrete Witnesses -/

/-- Sufficiency direction for Bradford's modular divisor conjecture: if `BradfordDivisorConjecture`
holds, then `Nat.ErdosStrausConjecture` holds for every integer `n ≥ 2`. -/
theorem erdosStrausConjecture_of_bradfordDivisorConjecture (h : BradfordDivisorConjecture) :
    Nat.ErdosStrausConjecture := by
  rw [Nat.erdosStrausConjecture_iff_prime]
  intro p hp
  rcases h p hp with ⟨x, hx0, hxlo, hxhi, d, hd0, hdsq, hmodI | ⟨hdle, hmodII⟩⟩
  · rcases cor_one hp ⟨x, hx0, hxlo, hxhi, d, hd0, hdsq, hmodI⟩ with ⟨x', y', z', hI⟩
    exact ⟨x', y', z', (Nat.IsErdosStrausSolution.isTypeI_iff.mp hI).1⟩
  · rcases cor_two hp ⟨x, hx0, hxlo, hxhi, d, hd0, hdsq, hdle, hmodII⟩ with ⟨x', y', z', hII⟩
    exact ⟨x', y', z', (Nat.IsErdosStrausSolution.isTypeII_iff.mp hII).1⟩

/-- Concrete Type I divisor witness at `p = 5, x = 2, d = 2`, yielding the Type I solution
`(2, 4, 20)` (`4 / 5 = 1 / 2 + 1 / 4 + 1 / 20`). -/
theorem isTypeIDivisorWitness_five_two_two :
    IsTypeIDivisorWitness 5 2 2 ∧ typeISnd 5 2 2 = 4 ∧ typeIThd 5 2 2 = 20 ∧
      Nat.IsErdosStrausSolution.IsTypeI 5 2 4 20 := by
  have hw : IsTypeIDivisorWitness 5 2 2 := by
    rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    decide
  have hy : typeISnd 5 2 2 = 4 := by decide
  have hz : typeIThd 5 2 2 = 20 := by decide
  refine ⟨hw, hy, hz, ?_⟩
  simpa only [hy, hz] using hw.isTypeI (by decide : Nat.Prime 5)

/-- Concrete Type II divisor witness at `p = 5, x = 2, d = 1`, yielding the Type II solution
`(2, 5, 10)` (`4 / 5 = 1 / 2 + 1 / 5 + 1 / 10`). -/
theorem isTypeIIDivisorWitness_five_two_one :
    IsTypeIIDivisorWitness 5 2 1 ∧ typeIISnd 5 2 1 = 5 ∧ typeIIThd 5 2 1 = 10 ∧
      Nat.IsErdosStrausSolution.IsTypeII 5 2 5 10 := by
  have hw : IsTypeIIDivisorWitness 5 2 1 := by
    rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    decide
  have hy : typeIISnd 5 2 1 = 5 := by decide
  have hz : typeIIThd 5 2 1 = 10 := by decide
  refine ⟨hw, hy, hz, ?_⟩
  simpa only [hy, hz] using hw.isTypeII (by decide : Nat.Prime 5)

/-- Concrete Type II divisor witness at the even prime `p = 2, x = 1, d = 1`, yielding the unique
Erdős–Straus solution `(1, 2, 2)` (`4 / 2 = 1 / 1 + 1 / 2 + 1 / 2`). -/
theorem isTypeIIDivisorWitness_two_one_one :
    IsTypeIIDivisorWitness 2 1 1 ∧ typeIISnd 2 1 1 = 2 ∧ typeIIThd 2 1 1 = 2 ∧
      Nat.IsErdosStrausSolution.IsTypeII 2 1 2 2 := by
  have hw : IsTypeIIDivisorWitness 2 1 1 := by
    rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    decide
  have hy : typeIISnd 2 1 1 = 2 := by decide
  have hz : typeIIThd 2 1 1 = 2 := by decide
  refine ⟨hw, hy, hz, ?_⟩
  simpa only [hy, hz] using hw.isTypeII (by decide : Nat.Prime 2)

/-- Concrete Type I divisor witness at `p = 73` (`73 ≡ 1 (mod 24)`, where `x = ⌈73 / 4⌉₊ = 19` has
no solution and `k = 1` gives `x = 20, d = 10`), yielding `(20, 210, 30660)`. -/
theorem isTypeIDivisorWitness_seventyThree_twenty_ten :
    73 % 24 = 1 ∧ IsTypeIDivisorWitness 73 20 10 ∧
      typeISnd 73 20 10 = 210 ∧ typeIThd 73 20 10 = 30660 ∧
      Nat.IsErdosStrausSolution.IsTypeI 73 20 210 30660 := by
  have hw : IsTypeIDivisorWitness 73 20 10 := by
    rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    decide
  have hy : typeISnd 73 20 10 = 210 := by decide
  have hz : typeIThd 73 20 10 = 30660 := by decide
  refine ⟨by decide, hw, hy, hz, ?_⟩
  simpa only [hy, hz] using hw.isTypeI (by decide : Nat.Prime 73)

/-- Impossibility of any Type I divisor witness at the even prime `p = 2`. -/
theorem not_exists_isTypeIDivisorWitness_two : ¬ ∃ x d : ℕ, IsTypeIDivisorWitness 2 x d := by
  rintro ⟨x, d, hw⟩
  exact hw.ne_two rfl

end Papers.arxiv_2403_16047
