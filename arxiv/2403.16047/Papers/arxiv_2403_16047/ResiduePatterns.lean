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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2403_16047.SufficientConditions

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Residue-Class Divisor Patterns and Mordell's Mod-840 Reduction

This module formalizes the prime residue-class divisor patterns, offset bounds, and derivation of
Mordell's mod-`840` identities from Bradford's modular divisor conditions in Kyle Bradford,
*Elemental Patterns from the Erdős Straus Conjecture* (`arXiv:2403.16047`).

Writing the smallest denominator in the form `x = ⌈(p : ℚ) / 4⌉₊ + k`, we establish:
1. The offset bound `0 ≤ k ≤ ⌈(p : ℚ) / 4⌉₊` whenever `⌈(p : ℚ) / 4⌉₊ ≤ x ≤ ⌈(p : ℚ) / 2⌉₊`.
2. Guaranteed Type I divisor witnesses and Type I Erdős–Straus solutions at `k = 0`
   (`x = ⌈(p : ℚ) / 4⌉₊`) for every odd prime `p` with `p % 24 ≠ 1`.
3. Guaranteed Type I divisor witnesses and Type I Erdős–Straus solutions at
   `x = ⌈(p : ℚ) / 4⌉₊ + k` for every prime `p ≡ 3 (mod 4)` whenever `k` divides
   `⌈(p : ℚ) / 4⌉₊` (or `k = 0`).
4. Unconditional verification of Bradford's modular divisor conditions—and hence of the
   Erdős–Straus equation—for every prime `p` whose residue modulo `840` lies outside Mordell's six
   exceptional quadratic residues `{1, 121, 169, 289, 361, 529}`, reducing both
   `BradfordDivisorConjecture` and `Nat.ErdosStrausConjecture` to primes in those six residue
   classes modulo `840`.
5. Concrete separation and hypothesis-sharpness witnesses, including `p = 41, k = 3` (`x = 14`),
   which admits a Type II solution but no Type I solution, `p = 73, k = 0` (`x = 19`), which admits
   no Erdős–Straus solution, and the `p = 47` offset verification.

Every declaration in this module is proved under standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- Offset bounds: `ceil_half_le_two_mul_ceil_quarter`, `le_ceil_quarter_of_add_le_ceil_half`,
  `exists_offset_le_ceil_quarter_of_mem_interval`.
- Guaranteed `k = 0` Type I solutions for odd primes `p % 24 ≠ 1`:
  `isTypeIDivisorWitness_ceil_quarter_one_of_mod_four_eq_three`,
  `isTypeIDivisorWitness_ceil_quarter_two_of_mod_twentyFour_eq_five_or_thirteen`,
  `isTypeIDivisorWitness_ceil_quarter_self_of_mod_twentyFour_eq_seventeen`,
  `exists_isTypeIDivisorWitness_ceil_quarter_of_mod_twentyFour_ne_one`,
  `exists_isTypeI_ceil_quarter_of_mod_twentyFour_ne_one`.
- Guaranteed Type I solutions for `p % 4 = 3` when `k ∣ ⌈(p : ℚ) / 4⌉₊`:
  `isTypeIDivisorWitness_add_mul_sq_of_mod_four_eq_three`,
  `exists_isTypeIDivisorWitness_add_of_mod_four_eq_three`,
  `exists_isTypeI_add_of_mod_four_eq_three`,
  `exists_isTypeIDivisorWitness_add_of_eq_zero_or_dvd_ceil_quarter`,
  `exists_isTypeI_add_of_eq_zero_or_dvd_ceil_quarter`.
- Mordell's mod-`840` exceptional residues and unconditional coverage outside them:
  `mordellExceptionalResidues`, `mem_mordellExceptionalResidues`,
  `card_mordellExceptionalResidues`,
  `exists_divisorWitness_of_not_mem_mordellExceptionalResidues`,
  `exists_isErdosStrausSolution_of_not_mem_mordellExceptionalResidues`,
  `bradfordDivisorConjecture_iff_prime_mem_mordellExceptionalResidues`,
  `erdosStrausConjecture_iff_prime_mem_mordellExceptionalResidues`.
- Separation, sharpness, and concrete witnesses:
  `not_exists_isTypeI_ceil_quarter_two`,
  `not_exists_isErdosStrausSolution_ceil_quarter_seventyThree`,
  `not_exists_divisorWitness_ceil_quarter_seventyThree`,
  `not_exists_isErdosStrausSolution_five_three`,
  `not_exists_isTypeI_eleven_five`,
  `isTypeIIDivisorWitness_fortyOne_fourteen_one`,
  `not_exists_isTypeI_fortyOne_fourteen`,
  `not_exists_isTypeIDivisorWitness_fortyOne_fourteen`,
  `isTypeIDivisorWitness_fortySeven_eighteen_fiftyFour`,
  `isTypeIDivisorWitness_fortySeven_twenty_fifty`,
  `not_exists_isErdosStrausSolution_fortySeven_seventeen`,
  `isTypeIDivisorWitness_oneThousandNine_twoHundredFiftyThree_eleven`.

## Source correspondence

- `divisors.tex`, Section 3 (`Computation motivation toward a
  solution`, lines 146–239):
  - Mordell mod-`840` derivation from Bradford's divisor conditions (lines 148–149):
    `mordellExceptionalResidues`, `exists_divisorWitness_of_not_mem_mordellExceptionalResidues`,
    `exists_isErdosStrausSolution_of_not_mem_mordellExceptionalResidues`,
    `bradfordDivisorConjecture_iff_prime_mem_mordellExceptionalResidues`,
    `erdosStrausConjecture_iff_prime_mem_mordellExceptionalResidues`.
  - Offset parameterization `x = ⌈p / 4⌉ + k` with `0 ≤ k ≤ ⌈p / 4⌉` (lines 155, 196):
    `ceil_half_le_two_mul_ceil_quarter`, `le_ceil_quarter_of_add_le_ceil_half`,
    `exists_offset_le_ceil_quarter_of_mem_interval`.
  - Type I guarantee at `k = 0` for prime `p ≠ 2` with `p mod 24 ≠ 1` (line 155):
    `exists_isTypeIDivisorWitness_ceil_quarter_of_mod_twentyFour_ne_one`,
    `exists_isTypeI_ceil_quarter_of_mod_twentyFour_ne_one`.
  - Type I guarantee for prime `p ≡ 3 (mod 4)` when `k ∣ ⌈p / 4⌉` (line 155):
    `exists_isTypeIDivisorWitness_add_of_mod_four_eq_three`,
    `exists_isTypeI_add_of_mod_four_eq_three`.
  - Type II vs. Type I separation at `p = 41, k = 3` (`x = 14`, lines 196–197):
    `isTypeIIDivisorWitness_fortyOne_fourteen_one`, `not_exists_isTypeI_fortyOne_fourteen`,
    `not_exists_isTypeIDivisorWitness_fortyOne_fourteen`.

## Formalization Notes

- In `divisors.tex` (`arXiv:2403.16047v1`), Section 3, Table 1
  (`\label{tab: one}`, line 175), the row for `p = 47` (`⌈47 / 4⌉ = 12`) lists
  `k ∈ {0, 1, 2, 3, 4, 5, 9, 12}`. For `p = 47`, the value `k = 5` (`x = 17`) admits no Type I
  solution (`not_exists_isErdosStrausSolution_fortySeven_seventeen` and
  `not_exists_isTypeIDivisorWitness_fortySeven_seventeen`), whereas `k = 6` (`x = 18, d = 54`, an
  instance of the `k ∣ ⌈p / 4⌉` family stated on line 155 since `6 ∣ 12`) and `k = 8`
  (`x = 20, d = 50`) both yield Type I solutions `(18, 36, 564)` and `(20, 30, 564)`
  (`isTypeIDivisorWitness_fortySeven_eighteen_fiftyFour` and
  `isTypeIDivisorWitness_fortySeven_twenty_fifty`), so the complete set of Type I offsets for
  `p = 47` is `{0, 1, 2, 3, 4, 6, 8, 9, 12}`. All other rows of Table 1 and all rows of Table 2
  match their exact solution sets.
-/

public section

namespace Papers.arxiv_2403_16047

open PaperLib

/-! ### 1. Offset Parameterization `x = ⌈(p : ℚ) / 4⌉₊ + k` -/

/-- For every natural number `p`, one has `⌈(p : ℚ) / 2⌉₊ ≤ 2 * ⌈(p : ℚ) / 4⌉₊`. -/
theorem ceil_half_le_two_mul_ceil_quarter (p : ℕ) :
    ⌈(p : ℚ) / 2⌉₊ ≤ 2 * ⌈(p : ℚ) / 4⌉₊ := by
  rw [ceil_half_eq, ceil_quarter_eq]
  omega

/-- Whenever `⌈(p : ℚ) / 4⌉₊ + k ≤ ⌈(p : ℚ) / 2⌉₊`, the offset satisfies
`k ≤ ⌈(p : ℚ) / 4⌉₊`. -/
theorem le_ceil_quarter_of_add_le_ceil_half {p k : ℕ}
    (h : ⌈(p : ℚ) / 4⌉₊ + k ≤ ⌈(p : ℚ) / 2⌉₊) : k ≤ ⌈(p : ℚ) / 4⌉₊ := by
  have hbound := ceil_half_le_two_mul_ceil_quarter p
  omega

/-- Every `x` in the admissible interval `⌈(p : ℚ) / 4⌉₊ ≤ x ≤ ⌈(p : ℚ) / 2⌉₊` can be written as
`x = ⌈(p : ℚ) / 4⌉₊ + k` with `k ≤ ⌈(p : ℚ) / 4⌉₊`. -/
theorem exists_offset_le_ceil_quarter_of_mem_interval {p x : ℕ}
    (hlo : ⌈(p : ℚ) / 4⌉₊ ≤ x) (hhi : x ≤ ⌈(p : ℚ) / 2⌉₊) :
    ∃ k : ℕ, k ≤ ⌈(p : ℚ) / 4⌉₊ ∧ x = ⌈(p : ℚ) / 4⌉₊ + k := by
  refine ⟨x - ⌈(p : ℚ) / 4⌉₊, ?_, by omega⟩
  exact le_ceil_quarter_of_add_le_ceil_half (by omega)

/-! ### 2. Guaranteed `k = 0` Type I Solutions for Odd Primes `p % 24 ≠ 1` -/

/-- When `p % 4 = 3`, `d = 1` is a Type I divisor witness at `x = ⌈(p : ℚ) / 4⌉₊` (`k = 0`),
since `4 * x - p = 1`. -/
theorem isTypeIDivisorWitness_ceil_quarter_one_of_mod_four_eq_three {p : ℕ}
    (hmod : p % 4 = 3) : IsTypeIDivisorWitness p ⌈(p : ℚ) / 4⌉₊ 1 := by
  rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
  set x : ℕ := (p + 3) / 4
  have h4x : 4 * x = p + 1 := by omega
  refine ⟨by omega, le_rfl, by omega, by omega, one_dvd _, ?_⟩
  rw [Int.modEq_iff_dvd]
  have hmZ : 4 * (x : ℤ) - p = 1 := by omega
  rw [hmZ]
  exact one_dvd _

/-- When `p % 24 = 5` or `p % 24 = 13`, `x = ⌈(p : ℚ) / 4⌉₊` is even with `4 * x - p = 3`, and
`d = 2` is a Type I divisor witness at `x = ⌈(p : ℚ) / 4⌉₊` (`k = 0`). -/
theorem isTypeIDivisorWitness_ceil_quarter_two_of_mod_twentyFour_eq_five_or_thirteen {p : ℕ}
    (hmod : p % 24 = 5 ∨ p % 24 = 13) : IsTypeIDivisorWitness p ⌈(p : ℚ) / 4⌉₊ 2 := by
  rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
  rcases hmod with h5 | h13
  · set t : ℕ := p / 24
    have hp_eq : p = 24 * t + 5 := by omega
    have hx_eq : (p + 3) / 4 = 6 * t + 2 := by omega
    refine ⟨by omega, le_rfl, by omega, by omega, ?_, ?_⟩
    · refine ⟨2 * (3 * t + 1) ^ 2, ?_⟩
      rw [hx_eq]; ring
    · rw [Int.modEq_iff_dvd]
      refine ⟨-((48 * (t : ℤ) ^ 2 + 26 * t + 4)), ?_⟩
      have hpZ : (p : ℤ) = 24 * t + 5 := by exact_mod_cast hp_eq
      have hxZ : (((p + 3) / 4 : ℕ) : ℤ) = 6 * t + 2 := by exact_mod_cast hx_eq
      rw [hpZ, hxZ]; ring
  · set t : ℕ := p / 24
    have hp_eq : p = 24 * t + 13 := by omega
    have hx_eq : (p + 3) / 4 = 6 * t + 4 := by omega
    refine ⟨by omega, le_rfl, by omega, by omega, ?_, ?_⟩
    · refine ⟨2 * (3 * t + 2) ^ 2, ?_⟩
      rw [hx_eq]; ring
    · rw [Int.modEq_iff_dvd]
      refine ⟨-((48 * (t : ℤ) ^ 2 + 58 * t + 18)), ?_⟩
      have hpZ : (p : ℤ) = 24 * t + 13 := by exact_mod_cast hp_eq
      have hxZ : (((p + 3) / 4 : ℕ) : ℤ) = 6 * t + 4 := by exact_mod_cast hx_eq
      rw [hpZ, hxZ]; ring

/-- When `p % 24 = 17`, setting `x = ⌈(p : ℚ) / 4⌉₊` gives `4 * x - p = 3` and `3 ∣ p + 1`, so
`d = x` is a Type I divisor witness at `x = ⌈(p : ℚ) / 4⌉₊` (`k = 0`). -/
theorem isTypeIDivisorWitness_ceil_quarter_self_of_mod_twentyFour_eq_seventeen {p : ℕ}
    (hmod : p % 24 = 17) : IsTypeIDivisorWitness p ⌈(p : ℚ) / 4⌉₊ ⌈(p : ℚ) / 4⌉₊ := by
  rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
  set t : ℕ := p / 24
  have hp_eq : p = 24 * t + 17 := by omega
  have hx_eq : (p + 3) / 4 = 6 * t + 5 := by omega
  refine ⟨by omega, le_rfl, by omega, by omega, ⟨(p + 3) / 4, sq _⟩, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-((8 * (t : ℤ) + 6) * (6 * t + 5)), ?_⟩
  have hpZ : (p : ℤ) = 24 * t + 17 := by exact_mod_cast hp_eq
  have hxZ : (((p + 3) / 4 : ℕ) : ℤ) = 6 * t + 5 := by exact_mod_cast hx_eq
  rw [hpZ, hxZ]; ring

/-- Every prime `p ≠ 2` with `p % 24 ≠ 1` admits a Type I divisor witness at `x = ⌈(p : ℚ) / 4⌉₊`
(`k = 0`). -/
theorem exists_isTypeIDivisorWitness_ceil_quarter_of_mod_twentyFour_ne_one {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hmod : p % 24 ≠ 1) :
    ∃ d : ℕ, IsTypeIDivisorWitness p ⌈(p : ℚ) / 4⌉₊ d := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  rcases eq_or_ne p 3 with rfl | hp3
  · exact ⟨1, isTypeIDivisorWitness_ceil_quarter_one_of_mod_four_eq_three (by decide)⟩
  · have hp_mod3 : p % 3 ≠ 0 := by
      intro hm3
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm3) with h1 | h3
      · omega
      · exact hp3 h3.symm
    have hcases : p % 4 = 3 ∨ (p % 24 = 5 ∨ p % 24 = 13) ∨ p % 24 = 17 := by omega
    rcases hcases with hm4 | hm5_13 | hm17
    · exact ⟨1, isTypeIDivisorWitness_ceil_quarter_one_of_mod_four_eq_three hm4⟩
    · exact ⟨2, isTypeIDivisorWitness_ceil_quarter_two_of_mod_twentyFour_eq_five_or_thirteen hm5_13⟩
    · exact ⟨⌈(p : ℚ) / 4⌉₊,
        isTypeIDivisorWitness_ceil_quarter_self_of_mod_twentyFour_eq_seventeen hm17⟩

/-- Every prime `p ≠ 2` with `p % 24 ≠ 1` admits a Type I Erdős–Straus solution with smallest
denominator `x = ⌈(p : ℚ) / 4⌉₊` (`k = 0`). -/
theorem exists_isTypeI_ceil_quarter_of_mod_twentyFour_ne_one {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hmod : p % 24 ≠ 1) :
    ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI p ⌈(p : ℚ) / 4⌉₊ y z := by
  rcases exists_isTypeIDivisorWitness_ceil_quarter_of_mod_twentyFour_ne_one hp hp2 hmod with
    ⟨d, hd⟩
  exact ⟨typeISnd p ⌈(p : ℚ) / 4⌉₊ d, typeIThd p ⌈(p : ℚ) / 4⌉₊ d, hd.isTypeI hp⟩

/-! ### 3. Guaranteed Type I Solutions for `p % 4 = 3` When `k ∣ ⌈(p : ℚ) / 4⌉₊` -/

/-- Explicit closed-form Type I divisor witness for `p % 4 = 3` and `k ∣ ⌈(p : ℚ) / 4⌉₊`: writing
`m = ⌈(p : ℚ) / 4⌉₊` and `q = m / k`, the divisor `d = k * (q + 1) ^ 2` satisfies
`IsTypeIDivisorWitness p (m + k) d`. -/
theorem isTypeIDivisorWitness_add_mul_sq_of_mod_four_eq_three {p k : ℕ}
    (hmod : p % 4 = 3) (hk_dvd : k ∣ ⌈(p : ℚ) / 4⌉₊) :
    IsTypeIDivisorWitness p (⌈(p : ℚ) / 4⌉₊ + k) (k * (⌈(p : ℚ) / 4⌉₊ / k + 1) ^ 2) := by
  set m : ℕ := ⌈(p : ℚ) / 4⌉₊
  have hm_eq : m = (p + 3) / 4 := ceil_quarter_eq p
  have h4m : 4 * m = p + 1 := by omega
  have hm_pos : 0 < m := by omega
  set q : ℕ := m / k
  have hkq : k * q = m := Nat.mul_div_cancel' hk_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, zero_mul] at hkq; omega
  have hk_le_m : k ≤ m := Nat.le_of_dvd hm_pos hk_dvd
  rw [isTypeIDivisorWitness_iff]
  refine ⟨by omega, Nat.le_add_right m k, ?_, Nat.mul_pos hk_pos (pow_pos (Nat.succ_pos q) 2),
    ?_, ?_⟩
  · rw [ceil_half_eq]
    omega
  · refine ⟨k, ?_⟩
    rw [← hkq]; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((k : ℤ) * q * (q + 1)), ?_⟩
    have hpZ : (p : ℤ) = 4 * (k : ℤ) * q - 1 := by
      have h4mZ : 4 * (m : ℤ) = (p : ℤ) + 1 := by exact_mod_cast h4m
      have hkqZ : (k : ℤ) * q = m := by exact_mod_cast hkq
      linarith
    have hmkZ : ((m + k : ℕ) : ℤ) = (k : ℤ) * q + k := by
      have hkqZ : (k : ℤ) * q = m := by exact_mod_cast hkq
      push_cast; linarith
    rw [hmkZ, hpZ]
    push_cast
    ring

/-- For every prime `p` with `p % 4 = 3` and every positive divisor `k` of `⌈(p : ℚ) / 4⌉₊`,
there exists a Type I divisor witness at `x = ⌈(p : ℚ) / 4⌉₊ + k`. -/
theorem exists_isTypeIDivisorWitness_add_of_mod_four_eq_three {p k : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3) (hk_pos : 0 < k) (hk_dvd : k ∣ ⌈(p : ℚ) / 4⌉₊) :
    ∃ d : ℕ, IsTypeIDivisorWitness p (⌈(p : ℚ) / 4⌉₊ + k) d := by
  set m : ℕ := ⌈(p : ℚ) / 4⌉₊
  have hm_eq : m = (p + 3) / 4 := ceil_quarter_eq p
  have hp2 : 2 ≤ p := hp.two_le
  have h4m : 4 * m = p + 1 := by omega
  rcases hk_dvd with ⟨q, hmq⟩
  have hk_le_m : k ≤ m := Nat.le_of_dvd (by omega) ⟨q, hmq⟩
  refine ⟨k * (q + 1) ^ 2, ?_⟩
  rw [isTypeIDivisorWitness_iff]
  refine ⟨by omega, Nat.le_add_right m k, ?_, Nat.mul_pos hk_pos (pow_pos (Nat.succ_pos q) 2),
    ?_, ?_⟩
  · rw [ceil_half_eq]
    omega
  · refine ⟨k, ?_⟩
    rw [hmq]; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((k : ℤ) * q * (q + 1)), ?_⟩
    have hpZ : (p : ℤ) = 4 * (k : ℤ) * q - 1 := by
      have h4mZ : 4 * (m : ℤ) = (p : ℤ) + 1 := by exact_mod_cast h4m
      have hmqZ : (m : ℤ) = (k : ℤ) * q := by exact_mod_cast hmq
      linarith
    have hmkZ : ((m + k : ℕ) : ℤ) = (k : ℤ) * q + k := by
      have hmqZ : (m : ℤ) = (k : ℤ) * q := by exact_mod_cast hmq
      push_cast; linarith
    rw [hmkZ, hpZ]
    push_cast
    ring

/-- For every prime `p` with `p % 4 = 3` and every positive divisor `k` of `⌈(p : ℚ) / 4⌉₊`,
there exists a Type I Erdős–Straus solution with smallest denominator `x = ⌈(p : ℚ) / 4⌉₊ + k`. -/
theorem exists_isTypeI_add_of_mod_four_eq_three {p k : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3) (hk_pos : 0 < k) (hk_dvd : k ∣ ⌈(p : ℚ) / 4⌉₊) :
    ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI p (⌈(p : ℚ) / 4⌉₊ + k) y z := by
  rcases exists_isTypeIDivisorWitness_add_of_mod_four_eq_three hp hmod hk_pos hk_dvd with ⟨d, hd⟩
  exact ⟨typeISnd p (⌈(p : ℚ) / 4⌉₊ + k) d, typeIThd p (⌈(p : ℚ) / 4⌉₊ + k) d, hd.isTypeI hp⟩

/-- Unified `k = 0` or `k ∣ ⌈(p : ℚ) / 4⌉₊` Type I divisor-witness guarantee for primes
`p % 4 = 3`. -/
theorem exists_isTypeIDivisorWitness_add_of_eq_zero_or_dvd_ceil_quarter {p k : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3) (hk : k = 0 ∨ k ∣ ⌈(p : ℚ) / 4⌉₊) :
    ∃ d : ℕ, IsTypeIDivisorWitness p (⌈(p : ℚ) / 4⌉₊ + k) d := by
  rcases hk with rfl | hk_dvd
  · exact ⟨1, by simpa using isTypeIDivisorWitness_ceil_quarter_one_of_mod_four_eq_three hmod⟩
  · have hm_pos : 0 < ⌈(p : ℚ) / 4⌉₊ := by
      rw [ceil_quarter_eq]; have := hp.two_le; omega
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd hm_pos
    exact exists_isTypeIDivisorWitness_add_of_mod_four_eq_three hp hmod hk_pos hk_dvd

/-- Unified `k = 0` or `k ∣ ⌈(p : ℚ) / 4⌉₊` Type I Erdős–Straus solution guarantee for primes
`p % 4 = 3`. -/
theorem exists_isTypeI_add_of_eq_zero_or_dvd_ceil_quarter {p k : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 3) (hk : k = 0 ∨ k ∣ ⌈(p : ℚ) / 4⌉₊) :
    ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI p (⌈(p : ℚ) / 4⌉₊ + k) y z := by
  rcases exists_isTypeIDivisorWitness_add_of_eq_zero_or_dvd_ceil_quarter hp hmod hk with ⟨d, hd⟩
  exact ⟨typeISnd p (⌈(p : ℚ) / 4⌉₊ + k) d, typeIThd p (⌈(p : ℚ) / 4⌉₊ + k) d, hd.isTypeI hp⟩

/-! ### 4. Mordell's Mod-840 Exceptional Residues and Unconditional Coverage -/

/-- Mordell's six exceptional residue classes `{1, 121, 169, 289, 361, 529}` modulo `840`
(consisting of `{1², 11², 13², 17², 19², 23²}`, the unit squares modulo `840`). -/
@[expose]
def mordellExceptionalResidues : Finset ℕ :=
  {1, 121, 169, 289, 361, 529}

/-- Definitional equality for `mordellExceptionalResidues`. -/
lemma mordellExceptionalResidues_def :
    mordellExceptionalResidues = ({1, 121, 169, 289, 361, 529} : Finset ℕ) :=
  rfl

/-- Membership characterization for `mordellExceptionalResidues`. -/
@[simp, grind =]
theorem mem_mordellExceptionalResidues {r : ℕ} :
    r ∈ mordellExceptionalResidues ↔
      r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529 := by
  simp [mordellExceptionalResidues_def]

/-- Exact cardinality `mordellExceptionalResidues.card = 6`. -/
@[simp]
theorem card_mordellExceptionalResidues : mordellExceptionalResidues.card = 6 := by
  decide

private lemma mem_mordellExceptional_of_unit_qr_twentyFour_five_seven :
    ∀ k : Fin 35,
      ((24 * k.1 + 1) % 5 = 1 ∨ (24 * k.1 + 1) % 5 = 4) →
      ((24 * k.1 + 1) % 7 = 1 ∨ (24 * k.1 + 1) % 7 = 2 ∨ (24 * k.1 + 1) % 7 = 4) →
      (24 * k.1 + 1 = 1 ∨ 24 * k.1 + 1 = 121 ∨ 24 * k.1 + 1 = 169 ∨
        24 * k.1 + 1 = 289 ∨ 24 * k.1 + 1 = 361 ∨ 24 * k.1 + 1 = 529) := by
  decide

private lemma mod_five_or_mod_seven_of_mod_twentyFour_eq_one {p : ℕ}
    (h24 : p % 24 = 1) (h5 : p % 5 ≠ 0) (h7 : p % 7 ≠ 0)
    (hnot : p % 840 ∉ mordellExceptionalResidues) :
    p % 5 = 2 ∨ p % 5 = 3 ∨ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
  by_contra hcontra
  push Not at hcontra
  rcases hcontra with ⟨hne5_2, hne5_3, hne7_3, hne7_5, hne7_6⟩
  have hp5 : p % 5 = 1 ∨ p % 5 = 4 := by
    clear hnot h24 h7 hne7_3 hne7_5 hne7_6
    omega
  have hp7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
    clear hnot h24 h5 hne5_2 hne5_3
    omega
  have hr_lt : p % 840 < 24 * 35 := Nat.mod_lt p (by decide)
  have hr24 : (p % 840) % 24 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 24 ∣ 840)]; exact h24
  have hr5 : (p % 840) % 5 = p % 5 := Nat.mod_mod_of_dvd p (by decide : 5 ∣ 840)
  have hr7 : (p % 840) % 7 = p % 7 := Nat.mod_mod_of_dvd p (by decide : 7 ∣ 840)
  let k : ℕ := (p % 840) / 24
  have hk_lt : k < 35 := Nat.div_lt_of_lt_mul hr_lt
  have hr_eq : 24 * k + 1 = p % 840 := by
    have hdiv := Nat.div_add_mod (p % 840) 24
    rw [hr24] at hdiv
    exact hdiv
  have hqr5 : (24 * k + 1) % 5 = 1 ∨ (24 * k + 1) % 5 = 4 := by
    rw [hr_eq, hr5]; exact hp5
  have hqr7 : (24 * k + 1) % 7 = 1 ∨ (24 * k + 1) % 7 = 2 ∨ (24 * k + 1) % 7 = 4 := by
    rw [hr_eq, hr7]; exact hp7
  have hdisj := mem_mordellExceptional_of_unit_qr_twentyFour_five_seven ⟨k, hk_lt⟩ hqr5 hqr7
  rw [hr_eq, ← mem_mordellExceptionalResidues] at hdisj
  exact hnot hdisj

private lemma isTypeIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_five_eq_two {p : ℕ}
    (h24 : p % 24 = 1) (h5 : p % 5 = 2) :
    IsTypeIDivisorWitness p ⌈(p : ℚ) / 4⌉₊ 5 := by
  rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
  have hp120 : p % 120 = 97 := by omega
  set u : ℕ := p / 120
  have hp_eq : p = 120 * u + 97 := by omega
  have hx_eq : (p + 3) / 4 = 30 * u + 25 := by omega
  refine ⟨by omega, le_rfl, by omega, by omega, ?_, ?_⟩
  · refine ⟨5 * (6 * u + 5) ^ 2, ?_⟩
    rw [hx_eq]; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((1200 * (u : ℤ) ^ 2 + 1970 * u + 810)), ?_⟩
    have hpZ : (p : ℤ) = 120 * u + 97 := by exact_mod_cast hp_eq
    have hxZ : (((p + 3) / 4 : ℕ) : ℤ) = 30 * u + 25 := by exact_mod_cast hx_eq
    rw [hpZ, hxZ]; ring

private lemma isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_seven_eq_three {p : ℕ}
    (h24 : p % 24 = 1) (h7 : p % 7 = 3) :
    IsTypeIIDivisorWitness p (⌈(p : ℚ) / 4⌉₊ + 1) 1 := by
  rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
  have hp168 : p % 168 = 73 := by omega
  set u : ℕ := p / 168
  have hp_eq : p = 168 * u + 73 := by omega
  have hx_eq : (p + 3) / 4 + 1 = 42 * u + 20 := by omega
  refine ⟨by omega, by omega, by omega, by omega, one_dvd _, by omega, ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-((6 * (u : ℤ) + 3)), ?_⟩
  have hpZ : (p : ℤ) = 168 * u + 73 := by exact_mod_cast hp_eq
  have hxZ : (((p + 3) / 4 + 1 : ℕ) : ℤ) = 42 * u + 20 := by exact_mod_cast hx_eq
  rw [hpZ, hxZ]; ring

private lemma isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_seven_eq_five {p : ℕ}
    (h24 : p % 24 = 1) (h7 : p % 7 = 5) :
    IsTypeIIDivisorWitness p (⌈(p : ℚ) / 4⌉₊ + 1) 4 := by
  rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
  have hp168 : p % 168 = 145 := by omega
  set u : ℕ := p / 168
  have hp_eq : p = 168 * u + 145 := by omega
  have hx_eq : (p + 3) / 4 + 1 = 42 * u + 38 := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, by omega, ?_⟩
  · refine ⟨(21 * u + 19) ^ 2, ?_⟩
    rw [hx_eq]; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((6 * (u : ℤ) + 6)), ?_⟩
    have hpZ : (p : ℤ) = 168 * u + 145 := by exact_mod_cast hp_eq
    have hxZ : (((p + 3) / 4 + 1 : ℕ) : ℤ) = 42 * u + 38 := by exact_mod_cast hx_eq
    rw [hpZ, hxZ]; ring

private lemma isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_seven_eq_six {p : ℕ}
    (h24 : p % 24 = 1) (h7 : p % 7 = 6) :
    IsTypeIIDivisorWitness p (⌈(p : ℚ) / 4⌉₊ + 1) 2 := by
  rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
  have hp168 : p % 168 = 97 := by omega
  set u : ℕ := p / 168
  have hp_eq : p = 168 * u + 97 := by omega
  have hx_eq : (p + 3) / 4 + 1 = 42 * u + 26 := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, by omega, ?_⟩
  · refine ⟨2 * (21 * u + 13) ^ 2, ?_⟩
    rw [hx_eq]; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((6 * (u : ℤ) + 4)), ?_⟩
    have hpZ : (p : ℤ) = 168 * u + 97 := by exact_mod_cast hp_eq
    have hxZ : (((p + 3) / 4 + 1 : ℕ) : ℤ) = 42 * u + 26 := by exact_mod_cast hx_eq
    rw [hpZ, hxZ]; ring

private lemma isTypeIIDivisorWitness_of_hundred_dvd_sq {p x d : ℕ}
    (hxlo : ⌈(p : ℚ) / 4⌉₊ ≤ x) (hxhi : x ≤ ⌈(p : ℚ) / 2⌉₊) (hx20 : 20 ≤ x)
    (h100 : 100 ∣ x ^ 2) (hm : 4 * x = p + 7)
    (hd0 : 0 < d) (hd20 : d ≤ 20) (hd100 : d ∣ 100) (h7 : (x + d) % 7 = 0) :
    IsTypeIIDivisorWitness p x d := by
  rw [isTypeIIDivisorWitness_iff]
  refine ⟨by omega, hxlo, hxhi, hd0, dvd_trans hd100 h100, le_trans hd20 hx20, ?_⟩
  rw [Int.modEq_iff_dvd]
  have hmZ : 4 * (x : ℤ) - p = 7 := by omega
  rw [hmZ]
  refine ⟨-(((x + d) / 7 : ℕ) : ℤ), ?_⟩
  have h7_eq : 7 * ((x + d) / 7) = x + d := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h7)
  have h7Z : (7 : ℤ) * (((x + d) / 7 : ℕ) : ℤ) = (x : ℤ) + d := by exact_mod_cast h7_eq
  linarith

private lemma exists_isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_five_eq_three {p : ℕ}
    (h24 : p % 24 = 1) (h5 : p % 5 = 3) (h7 : p % 7 ≠ 0) :
    ∃ d : ℕ, IsTypeIIDivisorWitness p (⌈(p : ℚ) / 4⌉₊ + 1) d := by
  have hp120 : p % 120 = 73 := by omega
  set u : ℕ := p / 120
  have hp_eq : p = 120 * u + 73 := by omega
  set x : ℕ := ⌈(p : ℚ) / 4⌉₊ + 1
  have hx_eq : x = 30 * u + 20 := by
    simp only [x, ceil_quarter_eq]; omega
  have hxlo : ⌈(p : ℚ) / 4⌉₊ ≤ x := Nat.le_add_right _ 1
  have hxhi : x ≤ ⌈(p : ℚ) / 2⌉₊ := by
    rw [ceil_half_eq, hx_eq]; omega
  have hx20 : 20 ≤ x := by omega
  have h100 : 100 ∣ x ^ 2 := ⟨(3 * u + 2) ^ 2, by rw [hx_eq]; ring⟩
  have hm : 4 * x = p + 7 := by omega
  have hx7_ne0 : x % 7 ≠ 0 := by omega
  have hx7_cases :
      x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases hx7_cases with h1 | h2 | h3 | h4 | h5' | h6
  · exact ⟨20, isTypeIIDivisorWitness_of_hundred_dvd_sq hxlo hxhi hx20 h100 hm
      (by omega) (by omega) (by decide) (by omega)⟩
  · exact ⟨5, isTypeIIDivisorWitness_of_hundred_dvd_sq hxlo hxhi hx20 h100 hm
      (by omega) (by omega) (by decide) (by omega)⟩
  · exact ⟨4, isTypeIIDivisorWitness_of_hundred_dvd_sq hxlo hxhi hx20 h100 hm
      (by omega) (by omega) (by decide) (by omega)⟩
  · exact ⟨10, isTypeIIDivisorWitness_of_hundred_dvd_sq hxlo hxhi hx20 h100 hm
      (by omega) (by omega) (by decide) (by omega)⟩
  · exact ⟨2, isTypeIIDivisorWitness_of_hundred_dvd_sq hxlo hxhi hx20 h100 hm
      (by omega) (by omega) (by decide) (by omega)⟩
  · exact ⟨1, isTypeIIDivisorWitness_of_hundred_dvd_sq hxlo hxhi hx20 h100 hm
      (by omega) (by omega) (by decide) (by omega)⟩

/-- Every prime `p` whose residue modulo `840` is not in Mordell's exceptional set
`{1, 121, 169, 289, 361, 529}` satisfies Bradford's modular divisor conditions unconditionally,
admitting an explicit Type I or Type II divisor witness. -/
theorem exists_divisorWitness_of_not_mem_mordellExceptionalResidues {p : ℕ}
    (hp : p.Prime) (hmod : p % 840 ∉ mordellExceptionalResidues) :
    ∃ x d : ℕ, IsTypeIDivisorWitness p x d ∨ IsTypeIIDivisorWitness p x d := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact ⟨1, 1, Or.inr isTypeIIDivisorWitness_two_one_one.1⟩
  · rcases eq_or_ne (p % 24) 1 with h24 | h24_ne
    · have h5_ne0 : p % 5 ≠ 0 := by
        intro hm5
        rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hm5) with h1 | h5
        · omega
        · subst h5; omega
      have h7_ne0 : p % 7 ≠ 0 := by
        intro hm7
        rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero hm7) with h1 | h7
        · omega
        · subst h7; omega
      rcases mod_five_or_mod_seven_of_mod_twentyFour_eq_one h24 h5_ne0 h7_ne0 hmod with
        hm5_2 | hm5_3 | hm7_3 | hm7_5 | hm7_6
      · exact ⟨⌈(p : ℚ) / 4⌉₊, 5, Or.inl
          (isTypeIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_five_eq_two h24 hm5_2)⟩
      · rcases exists_isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_five_eq_three
            h24 hm5_3 h7_ne0 with ⟨d, hd⟩
        exact ⟨⌈(p : ℚ) / 4⌉₊ + 1, d, Or.inr hd⟩
      · exact ⟨⌈(p : ℚ) / 4⌉₊ + 1, 1, Or.inr
          (isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_seven_eq_three h24 hm7_3)⟩
      · exact ⟨⌈(p : ℚ) / 4⌉₊ + 1, 4, Or.inr
          (isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_seven_eq_five h24 hm7_5)⟩
      · exact ⟨⌈(p : ℚ) / 4⌉₊ + 1, 2, Or.inr
          (isTypeIIDivisorWitness_of_mod_twentyFour_eq_one_of_mod_seven_eq_six h24 hm7_6)⟩
    · rcases exists_isTypeIDivisorWitness_ceil_quarter_of_mod_twentyFour_ne_one hp hp2 h24_ne with
        ⟨d, hd⟩
      exact ⟨⌈(p : ℚ) / 4⌉₊, d, Or.inl hd⟩

/-- Mordell's mod-`840` theorem derived via Bradford's sufficient divisor conditions: every prime
`p` with `p % 840 ∉ {1, 121, 169, 289, 361, 529}` admits a positive ordered Erdős–Straus
solution. -/
theorem exists_isErdosStrausSolution_of_not_mem_mordellExceptionalResidues {p : ℕ}
    (hp : p.Prime) (hmod : p % 840 ∉ mordellExceptionalResidues) :
    ∃ x y z : ℕ, Nat.IsErdosStrausSolution p x y z := by
  rcases exists_divisorWitness_of_not_mem_mordellExceptionalResidues hp hmod with
    ⟨x, d, hI | hII⟩
  · exact ⟨x, typeISnd p x d, typeIThd p x d,
      (Nat.IsErdosStrausSolution.isTypeI_iff.mp (hI.isTypeI hp)).1⟩
  · exact ⟨x, typeIISnd p x d, typeIIThd p x d,
      (Nat.IsErdosStrausSolution.isTypeII_iff.mp (hII.isTypeII hp)).1⟩

/-- Reduction of `BradfordDivisorConjecture` to primes in Mordell's six exceptional residue
classes modulo `840`. -/
theorem bradfordDivisorConjecture_iff_prime_mem_mordellExceptionalResidues :
    BradfordDivisorConjecture ↔
      ∀ p : ℕ, p.Prime → p % 840 ∈ mordellExceptionalResidues →
        ∃ x d : ℕ, IsTypeIDivisorWitness p x d ∨ IsTypeIIDivisorWitness p x d := by
  rw [bradfordDivisorConjecture_iff_witness]
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  by_cases hmem : p % 840 ∈ mordellExceptionalResidues
  · exact h p hp hmem
  · exact exists_divisorWitness_of_not_mem_mordellExceptionalResidues hp hmem

/-- Reduction of `Nat.ErdosStrausConjecture` to primes in Mordell's six exceptional residue
classes modulo `840`. -/
theorem erdosStrausConjecture_iff_prime_mem_mordellExceptionalResidues :
    Nat.ErdosStrausConjecture ↔
      ∀ p : ℕ, p.Prime → p % 840 ∈ mordellExceptionalResidues →
        ∃ x y z : ℕ, Nat.IsErdosStrausSolution p x y z := by
  rw [Nat.erdosStrausConjecture_iff_prime]
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  by_cases hmem : p % 840 ∈ mordellExceptionalResidues
  · exact h p hp hmem
  · exact exists_isErdosStrausSolution_of_not_mem_mordellExceptionalResidues hp hmem

/-! ### 5. Separation, Sharpness, and Concrete Witnesses -/

/-- Sharpness of `p ≠ 2` in `exists_isTypeIDivisorWitness_ceil_quarter_of_mod_twentyFour_ne_one`:
`2` is prime and `2 % 24 ≠ 1`, yet no Type I divisor witness exists at `x = ⌈(2 : ℚ) / 4⌉₊`. -/
theorem not_exists_isTypeIDivisorWitness_ceil_quarter_two :
    ¬ ∃ d : ℕ, IsTypeIDivisorWitness 2 ⌈(2 : ℚ) / 4⌉₊ d := by
  rintro ⟨d, hw⟩
  exact hw.ne_two rfl

/-- Sharpness of `p ≠ 2` in `exists_isTypeI_ceil_quarter_of_mod_twentyFour_ne_one`: `2` is prime
and `2 % 24 ≠ 1`, yet no Type I Erdős–Straus solution exists at `x = ⌈(2 : ℚ) / 4⌉₊ = 1`. -/
theorem not_exists_isTypeI_ceil_quarter_two :
    ¬ ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI 2 ⌈(2 : ℚ) / 4⌉₊ y z := by
  rintro ⟨y, z, hI⟩
  rw [Nat.IsErdosStrausSolution.isTypeI_iff] at hI
  rcases Nat.isErdosStrausSolution_two_iff.mp hI.1 with ⟨_, rfl, _⟩
  exact hI.2 dvd_rfl

private lemma mod_three_eq_one_of_prime_factors_mod_three_eq_one :
    ∀ u : ℕ, 0 < u → (∀ q : ℕ, q.Prime → q ∣ u → q % 3 = 1) → u % 3 = 1 := by
  intro u
  refine Nat.strong_induction_on u fun n ih hn0 hprimes ↦ ?_
  rcases eq_or_ne n 1 with rfl | hn1
  · rfl
  · set q : ℕ := n.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hn1
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_mod : q % 3 = 1 := hprimes q hq_prime hq_dvd
    have hqn_eq : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd
    have hdiv_pos : 0 < n / q :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hqn_eq; omega
    have hdiv_lt : n / q < n := Nat.div_lt_self hn0 hq_prime.one_lt
    have hdiv_mod : (n / q) % 3 = 1 :=
      ih (n / q) hdiv_lt hdiv_pos fun r hr hrd ↦
        hprimes r hr (dvd_trans hrd ⟨q, by rw [mul_comm, hqn_eq]⟩)
    rw [← hqn_eq, Nat.mul_mod, hq_mod, hdiv_mod]

/-- Sharpness of `p % 24 ≠ 1` at `k = 0`: for `p = 73` (`73 % 24 = 1`), no Erdős–Straus solution
of either Type I or Type II exists with smallest denominator `x = ⌈(73 : ℚ) / 4⌉₊ = 19`. -/
theorem not_exists_isErdosStrausSolution_ceil_quarter_seventyThree :
    73 % 24 = 1 ∧ ¬ ∃ y z : ℕ, Nat.IsErdosStrausSolution 73 ⌈(73 : ℚ) / 4⌉₊ y z := by
  refine ⟨by decide, ?_⟩
  rintro ⟨y, z, hsol⟩
  have hc : ⌈(73 : ℚ) / 4⌉₊ = 19 := by
    have h := ceil_quarter_eq 73; norm_num at h; exact h
  rw [hc, Nat.isErdosStrausSolution_iff] at hsol
  rcases hsol with ⟨_, hy19, hyz, heq⟩
  have h3yz : 3 * y * z = 1387 * (y + z) := by linarith
  have hy_gt : 1387 < 3 * y := by nlinarith
  have hz_gt : 1387 < 3 * z := by nlinarith
  set u : ℕ := 3 * y - 1387
  set v : ℕ := 3 * z - 1387
  have hu_pos : 0 < u := Nat.sub_pos_of_lt hy_gt
  have huv : u * v = 19 ^ 2 * 73 ^ 2 := by
    have h3yzZ : 3 * (y : ℤ) * z = 1387 * ((y : ℤ) + z) := by exact_mod_cast h3yz
    have huZ : (u : ℤ) = 3 * y - 1387 := by
      dsimp only [u]; rw [Int.ofNat_sub hy_gt.le]; push_cast; rfl
    have hvZ : (v : ℤ) = 3 * z - 1387 := by
      dsimp only [v]; rw [Int.ofNat_sub hz_gt.le]; push_cast; rfl
    have huvZ : (u : ℤ) * v = 19 ^ 2 * 73 ^ 2 := by
      rw [huZ, hvZ]
      linear_combination 3 * h3yzZ
    exact_mod_cast huvZ
  have hu_dvd : u ∣ 19 ^ 2 * 73 ^ 2 := ⟨v, huv.symm⟩
  have hu_mod1 : u % 3 = 1 := by
    refine mod_three_eq_one_of_prime_factors_mod_three_eq_one u hu_pos fun q hq hqu ↦ ?_
    have hq_prod : q ∣ 19 ^ 2 * 73 ^ 2 := dvd_trans hqu hu_dvd
    rcases hq.dvd_mul.mp hq_prod with hq19 | hq73
    · have hq19' : q ∣ 19 := hq.dvd_of_dvd_pow hq19
      rcases (by decide : Nat.Prime 19).eq_one_or_self_of_dvd q hq19' with rfl | rfl
      · exact absurd hq Nat.not_prime_one
      · decide
    · have hq73' : q ∣ 73 := hq.dvd_of_dvd_pow hq73
      rcases (by decide : Nat.Prime 73).eq_one_or_self_of_dvd q hq73' with rfl | rfl
      · exact absurd hq Nat.not_prime_one
      · decide
  have hu_add : u + 1387 = 3 * y := Nat.sub_add_cancel hy_gt.le
  have hmod_eq : (u + 1387) % 3 = (3 * y) % 3 := congrArg (· % 3) hu_add
  rw [Nat.add_mod, hu_mod1, Nat.mul_mod_right] at hmod_eq
  exact absurd hmod_eq (by decide)

/-- Sharpness of `p % 24 ≠ 1` for divisor witnesses at `k = 0`: for `p = 73` (`73 % 24 = 1`),
neither a Type I nor a Type II divisor witness exists at `x = ⌈(73 : ℚ) / 4⌉₊ = 19`. -/
theorem not_exists_divisorWitness_ceil_quarter_seventyThree :
    ¬ ∃ d : ℕ, IsTypeIDivisorWitness 73 ⌈(73 : ℚ) / 4⌉₊ d ∨
      IsTypeIIDivisorWitness 73 ⌈(73 : ℚ) / 4⌉₊ d := by
  rintro ⟨d, hI | hII⟩
  · exact not_exists_isErdosStrausSolution_ceil_quarter_seventyThree.2
      ⟨typeISnd 73 ⌈(73 : ℚ) / 4⌉₊ d, typeIThd 73 ⌈(73 : ℚ) / 4⌉₊ d,
        (Nat.IsErdosStrausSolution.isTypeI_iff.mp (hI.isTypeI (by decide))).1⟩
  · exact not_exists_isErdosStrausSolution_ceil_quarter_seventyThree.2
      ⟨typeIISnd 73 ⌈(73 : ℚ) / 4⌉₊ d, typeIIThd 73 ⌈(73 : ℚ) / 4⌉₊ d,
        (Nat.IsErdosStrausSolution.isTypeII_iff.mp (hII.isTypeII (by decide))).1⟩

/-- Sharpness of `p % 4 = 3` in `exists_isTypeI_add_of_mod_four_eq_three`: for `p = 5`
(`5 % 4 = 1`) and `k = 1` (`1 ∣ ⌈(5 : ℚ) / 4⌉₊ = 2`), no Erdős–Straus solution exists at
`x = ⌈(5 : ℚ) / 4⌉₊ + 1 = 3`. -/
theorem not_exists_isErdosStrausSolution_five_three :
    1 ∣ ⌈(5 : ℚ) / 4⌉₊ ∧ ¬ ∃ y z : ℕ, Nat.IsErdosStrausSolution 5 (⌈(5 : ℚ) / 4⌉₊ + 1) y z := by
  refine ⟨one_dvd _, ?_⟩
  rintro ⟨y, z, hsol⟩
  have hc : ⌈(5 : ℚ) / 4⌉₊ + 1 = 3 := by
    have h := ceil_quarter_eq 5; norm_num at h; omega
  rw [hc, Nat.isErdosStrausSolution_iff] at hsol
  rcases hsol with ⟨_, hy3, hyz, heq⟩
  have h7yz : 7 * y * z = 15 * (y + z) := by linarith
  have hy_le : y ≤ 4 := by nlinarith
  have hy_cases : y = 3 ∨ y = 4 := by omega
  rcases hy_cases with rfl | rfl <;> omega

/-- Sharpness of `k ∣ ⌈(p : ℚ) / 4⌉₊` in `exists_isTypeI_add_of_mod_four_eq_three`: for `p = 11`
(`11 % 4 = 3`, `⌈(11 : ℚ) / 4⌉₊ = 3`) and `k = 2` (`¬ 2 ∣ 3`), no Type I Erdős–Straus solution
exists at `x = ⌈(11 : ℚ) / 4⌉₊ + 2 = 5`. -/
theorem not_exists_isTypeI_eleven_five :
    11 % 4 = 3 ∧ ¬ (2 ∣ ⌈(11 : ℚ) / 4⌉₊) ∧
      ¬ ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI 11 (⌈(11 : ℚ) / 4⌉₊ + 2) y z := by
  have hc4 : ⌈(11 : ℚ) / 4⌉₊ = 3 := by
    have h := ceil_quarter_eq 11; norm_num at h; exact h
  refine ⟨by decide, by rw [hc4]; decide, ?_⟩
  rintro ⟨y, z, hI⟩
  rw [hc4, Nat.IsErdosStrausSolution.isTypeI_iff, Nat.isErdosStrausSolution_iff] at hI
  rcases hI with ⟨⟨_, hy5, hyz, heq⟩, hnot11⟩
  have h9yz : 9 * y * z = 55 * (y + z) := by linarith
  have hy_lt : y < 13 := by nlinarith
  have hy_gt : 55 < 9 * y := by nlinarith
  have hdiv : (9 * y - 55) ∣ 55 * y := ⟨z, by zify [show 55 ≤ 9 * y by omega]; linarith⟩
  have hcheck : ∀ y' : Fin 13, 55 < 9 * y'.1 → ¬ 11 ∣ y'.1 → ¬ (9 * y'.1 - 55) ∣ 55 * y'.1 := by
    decide
  exact hcheck ⟨y, hy_lt⟩ hy_gt hnot11 hdiv

/-- Concrete Type II divisor witness and Type II Erdős–Straus solution `(14, 41, 574)` at
`p = 41, k = 3` (`x = ⌈(41 : ℚ) / 4⌉₊ + 3 = 14`, `d = 1`). -/
theorem isTypeIIDivisorWitness_fortyOne_fourteen_one :
    ⌈(41 : ℚ) / 4⌉₊ + 3 = 14 ∧ IsTypeIIDivisorWitness 41 14 1 ∧
      typeIISnd 41 14 1 = 41 ∧ typeIIThd 41 14 1 = 574 ∧
      Nat.IsErdosStrausSolution.IsTypeII 41 14 41 574 := by
  have hc : ⌈(41 : ℚ) / 4⌉₊ + 3 = 14 := by
    have h := ceil_quarter_eq 41; norm_num at h; omega
  have hw : IsTypeIIDivisorWitness 41 14 1 := by
    rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    decide
  have hy : typeIISnd 41 14 1 = 41 := by rw [typeIISnd_apply]
  have hz : typeIIThd 41 14 1 = 574 := by rw [typeIIThd_apply]; decide
  refine ⟨hc, hw, hy, hz, ?_⟩
  simpa only [hy, hz] using hw.isTypeII (by decide : Nat.Prime 41)

/-- Separation witness at `p = 41, k = 3` (`x = 14`): although `p = 41, x = 14` admits the Type II
solution `(14, 41, 574)`, it admits no Type I Erdős–Straus solution. -/
theorem not_exists_isTypeI_fortyOne_fourteen :
    ¬ ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI 41 14 y z := by
  rintro ⟨y, z, hI⟩
  rw [Nat.IsErdosStrausSolution.isTypeI_iff, Nat.isErdosStrausSolution_iff] at hI
  rcases hI with ⟨⟨_, hy14, hyz, heq⟩, hnot41⟩
  have h15yz : 15 * y * z = 574 * (y + z) := by linarith
  have hy_lt : y < 77 := by nlinarith
  have hy_gt : 574 < 15 * y := by nlinarith
  have hdiv : (15 * y - 574) ∣ 574 * y := ⟨z, by zify [show 574 ≤ 15 * y by omega]; linarith⟩
  have hcheck :
      ∀ y' : Fin 77, 574 < 15 * y'.1 → ¬ 41 ∣ y'.1 → ¬ (15 * y'.1 - 574) ∣ 574 * y'.1 := by
    decide
  exact hcheck ⟨y, hy_lt⟩ hy_gt hnot41 hdiv

/-- Divisor-witness counterpart at `p = 41, x = 14`: no Type I divisor witness exists for
`p = 41` and `x = 14`. -/
theorem not_exists_isTypeIDivisorWitness_fortyOne_fourteen :
    ¬ ∃ d : ℕ, IsTypeIDivisorWitness 41 14 d := by
  rintro ⟨d, hw⟩
  exact not_exists_isTypeI_fortyOne_fourteen
    ⟨typeISnd 41 14 d, typeIThd 41 14 d, hw.isTypeI (by decide)⟩

/-- Genuine Type I offset `k = 6` (`6 ∣ ⌈(47 : ℚ) / 4⌉₊ = 12`, `x = 18`, `d = 54`) for `p = 47`,
yielding the Type I solution `(18, 36, 564)`. -/
theorem isTypeIDivisorWitness_fortySeven_eighteen_fiftyFour :
    ⌈(47 : ℚ) / 4⌉₊ + 6 = 18 ∧ IsTypeIDivisorWitness 47 18 54 ∧
      typeISnd 47 18 54 = 36 ∧ typeIThd 47 18 54 = 564 ∧
      Nat.IsErdosStrausSolution.IsTypeI 47 18 36 564 := by
  have hc : ⌈(47 : ℚ) / 4⌉₊ + 6 = 18 := by
    have h := ceil_quarter_eq 47; norm_num at h; omega
  have hw : IsTypeIDivisorWitness 47 18 54 := by
    rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    decide
  have hy : typeISnd 47 18 54 = 36 := by rw [typeISnd_apply]
  have hz : typeIThd 47 18 54 = 564 := by rw [typeIThd_apply]; decide
  refine ⟨hc, hw, hy, hz, ?_⟩
  simpa only [hy, hz] using hw.isTypeI (by decide : Nat.Prime 47)

/-- Genuine Type I offset `k = 8` (`x = ⌈(47 : ℚ) / 4⌉₊ + 8 = 20`, `d = 50`) for `p = 47`,
yielding the Type I solution `(20, 30, 564)`. -/
theorem isTypeIDivisorWitness_fortySeven_twenty_fifty :
    ⌈(47 : ℚ) / 4⌉₊ + 8 = 20 ∧ IsTypeIDivisorWitness 47 20 50 ∧
      typeISnd 47 20 50 = 30 ∧ typeIThd 47 20 50 = 564 ∧
      Nat.IsErdosStrausSolution.IsTypeI 47 20 30 564 := by
  have hc : ⌈(47 : ℚ) / 4⌉₊ + 8 = 20 := by
    have h := ceil_quarter_eq 47; norm_num at h; omega
  have hw : IsTypeIDivisorWitness 47 20 50 := by
    rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    decide
  have hy : typeISnd 47 20 50 = 30 := by rw [typeISnd_apply]
  have hz : typeIThd 47 20 50 = 564 := by rw [typeIThd_apply]; decide
  refine ⟨hc, hw, hy, hz, ?_⟩
  simpa only [hy, hz] using hw.isTypeI (by decide : Nat.Prime 47)

/-- Offset `k = 5` (`x = ⌈(47 : ℚ) / 4⌉₊ + 5 = 17`) for `p = 47` admits no Erdős–Straus solution
(and in particular no Type I solution). -/
theorem not_exists_isErdosStrausSolution_fortySeven_seventeen :
    ⌈(47 : ℚ) / 4⌉₊ + 5 = 17 ∧ ¬ ∃ y z : ℕ, Nat.IsErdosStrausSolution 47 17 y z := by
  refine ⟨by have h := ceil_quarter_eq 47; norm_num at h; omega, ?_⟩
  rintro ⟨y, z, hsol⟩
  rw [Nat.isErdosStrausSolution_iff] at hsol
  rcases hsol with ⟨_, hy17, hyz, heq⟩
  have h21yz : 21 * y * z = 799 * (y + z) := by linarith
  have hy_lt : y < 77 := by nlinarith
  have hy_gt : 799 < 21 * y := by nlinarith
  have hdiv : (21 * y - 799) ∣ 799 * y := ⟨z, by zify [show 799 ≤ 21 * y by omega]; linarith⟩
  have hcheck : ∀ y' : Fin 77, 799 < 21 * y'.1 → ¬ (21 * y'.1 - 799) ∣ 799 * y'.1 := by
    decide
  exact hcheck ⟨y, hy_lt⟩ hy_gt hdiv

/-- Offset `k = 5` (`x = 17`) for `p = 47` admits no Type I divisor witness. -/
theorem not_exists_isTypeIDivisorWitness_fortySeven_seventeen :
    ¬ ∃ d : ℕ, IsTypeIDivisorWitness 47 17 d := by
  rintro ⟨d, hw⟩
  exact not_exists_isErdosStrausSolution_fortySeven_seventeen.2
    ⟨typeISnd 47 17 d, typeIThd 47 17 d,
      (Nat.IsErdosStrausSolution.isTypeI_iff.mp (hw.isTypeI (by decide))).1⟩

/-- Concrete witness on the smallest prime in Mordell's exceptional residue classes modulo `840`:
`p = 1009` is prime with `1009 % 840 = 169 ∈ mordellExceptionalResidues`, and `(x, d) = (253, 11)`
(`k = 0`) is a Type I divisor witness yielding a Type I Erdős–Straus solution for `1009`. -/
theorem isTypeIDivisorWitness_oneThousandNine_twoHundredFiftyThree_eleven :
    Nat.Prime 1009 ∧ 1009 % 840 ∈ mordellExceptionalResidues ∧
      IsTypeIDivisorWitness 1009 253 11 ∧
      ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI 1009 253 y z := by
  have hp : Nat.Prime 1009 := by norm_num
  have hmem : 1009 % 840 ∈ mordellExceptionalResidues := by simp
  have hw : IsTypeIDivisorWitness 1009 253 11 := by
    rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    refine ⟨by omega, by omega, by omega, by omega, ⟨5819, by norm_num⟩, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-85096, by norm_num⟩
  exact ⟨hp, hmem, hw, typeISnd 1009 253 11, typeIThd 1009 253 11, hw.isTypeI hp⟩

end Papers.arxiv_2403_16047
