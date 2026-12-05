module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Bispels, Muhammet Boran, Steven J.
   Miller, Eliel Sosis, Daniel Tsai, "$v$-Palindromes: An Analogy to the Palindromes",
   arXiv:2405.05267 (v1), https://arxiv.org/abs/2405.05267v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05267.Defs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Infinitely Many Bases with $v$-Palindromes and Further Problems

This module formalizes Sections 5 and 6 of Bispels, Boran, Miller, Sosis, and Tsai,
*$v$-Palindromes: An Analogy to the Palindromes* (`arXiv:2405.05267v1`):

- Section 5: the equality $v(5) = v(6)$ and its coprime scaling
  $v(5t) = v(6t)$ for $(t, 30) = 1$, permissible triples $(a, c, t)$ for base $b$, the
  rational linear system, the minimal multiplier $f(b)$ and permissible set $S(b)$, explicit
  evaluation of $f(30k)$, permissible triples when $b = 30k$ with $k \equiv 4 \pmod{11}$,
  nonemptiness of $\mathbb{V}_b$ whenever $b \equiv 120 \pmod{330}$, and the infinitude and
  positive lower density of bases $b \ge 2$ admitting $v$-palindromes.
- Section 6: the three base-$10$ conjectures (no prime base-$10$
  $v$-palindromes, infinitely many doubly squarefree base-$10$ $v$-palindromes, and uniqueness
  of $n = 49$ with $n \ne r_{10}(n)$ and $n = v(r_{10}(n))$), verification of $377$ consecutive
  non-$v$-palindromes in base $10$ on $[199, 575]$, equalities
  $v(5) = v(6) = v(8) = v(9)$ and $v(7) = v(10) = v(12) = v(18)$, and verification of all $18$
  entries of Table 1 for $\min(\mathbb{V}_b)$ ($2 \le b \le 19$).

## Main declarations

- Section 5 permissible triples & rational system:
  `Papers.arxiv_2405_05267.factorizationSum_five_eq_six`,
  `Papers.arxiv_2405_05267.factorizationSum_five_mul_eq_six_mul`,
  `Papers.arxiv_2405_05267.IsPermissibleTriple` (`isPermissibleTriple_def`,
  `isPermissibleTriple_iff`), `two_digit_mem_vPalindromes_of_isPermissibleTriple`,
  `nonempty_vPalindromes_of_isPermissibleTriple`, `existsUnique_rat_system`,
  `rat_system_sol_eq`.
- Section 5 minimal multiplier $f(b)$ & set $S(b)$:
  `Papers.arxiv_2405_05267.minPermissibleMultiplier` (`minPermissibleMultiplier_def`),
  `Papers.arxiv_2405_05267.permissibleMultiplierSet` (`permissibleMultiplierSet_def`,
  `mem_permissibleMultiplierSet_iff`), `isPermissibleTriple_iff_mem_permissibleMultiplierSet`,
  `minPermissibleMultiplier_mem_permissibleMultiplierSet`,
  `exists_isPermissibleTriple_of_coprime_minPermissibleMultiplier`,
  `minPermissibleMultiplier_dvd_sq_sub_one`, `exists_isPermissibleTriple_of_coprime_sq_sub_one`.
- Section 5 congruences & infinitude of bases:
  `Papers.arxiv_2405_05267.coprime_sq_sub_one_thirty_iff`,
  `minPermissibleMultiplier_thirty_mul`, `minPermissibleMultiplier_thirty_mul_of_mod_eleven`,
  `isPermissibleTriple_thirty_mul`, `two_digit_thirty_mul_mem_vPalindromes`,
  `nonempty_vPalindromes_of_mod_330`, `infinite_bases_nonempty_vPalindromes`,
  `ncard_bases_nonempty_vPalindromes_ge`.
- Section 6 conjectures, non-$v$-palindrome run & Table 1:
  `Papers.arxiv_2405_05267.NoPrimeBaseTenVPalindromeConjecture` (`_def`, `_iff`),
  `Papers.arxiv_2405_05267.InfiniteSquarefreeBaseTenVPalindromesConjecture` (`_def`, `_iff`),
  `Papers.arxiv_2405_05267.UniqueFactorizationSumReverseBaseTenConjecture` (`_def`, `_iff`),
  `forty_nine_eq_factorizationSum_digitReverse`, `not_mem_vPalindromes_ten_Icc_199_575`,
  `factorizationSum_five_six_eight_nine`, `factorizationSum_seven_ten_twelve_eighteen`,
  `Papers.arxiv_2405_05267.minVPalindrome` (`minVPalindrome_def`,
  `minVPalindrome_mem`, `le_minVPalindrome`, `minVPalindrome_eq_iff`),
  `table_one_minVPalindromes`.

## Source correspondence

- `main.tex` (`arXiv:2405.05267v1`):
  - Section 5: `factorizationSum_five_eq_six` through
    `infinite_bases_nonempty_vPalindromes`.
  - Section 6: `NoPrimeBaseTenVPalindromeConjecture` through
    `table_one_minVPalindromes`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05267

open Finset Nat

/-! ### Section 5: Permissible Triples and the Rational System -/

/-- Fundamental base equality $v(5) = v(6)$. -/
theorem factorizationSum_five_eq_six : factorizationSum 5 = factorizationSum 6 := by
  rw [← factorizationSumEval_eq 5, ← factorizationSumEval_eq 6]
  decide

/-- Coprime scaling of $v(5) = v(6)$: for every `t` coprime to `30`, `v(5 * t) = v(6 * t)`. -/
theorem factorizationSum_five_mul_eq_six_mul {t : ℕ} (ht : Nat.Coprime t 30) :
    factorizationSum (5 * t) = factorizationSum (6 * t) := by
  have h5 : Nat.Coprime 5 t := (ht.coprime_dvd_right (by decide : 5 ∣ 30)).symm
  have h6 : Nat.Coprime 6 t := (ht.coprime_dvd_right (by decide : 6 ∣ 30)).symm
  rw [factorizationSum_mul_of_coprime h5, factorizationSum_mul_of_coprime h6,
    factorizationSum_five_eq_six]

/-- A triple `(a, c, t)` of positive integers is *permissible* for base `b` if
`0 < a < c < b`, `Nat.Coprime t 30`, `a * b + c = 5 * t`, and `c * b + a = 6 * t`. -/
def IsPermissibleTriple (b a c t : ℕ) : Prop :=
  0 < a ∧ a < c ∧ c < b ∧ Nat.Coprime t 30 ∧ a * b + c = 5 * t ∧ c * b + a = 6 * t

/-- Definitional expansion of `IsPermissibleTriple`. -/
theorem isPermissibleTriple_def (b a c t : ℕ) :
    IsPermissibleTriple b a c t =
      (0 < a ∧ a < c ∧ c < b ∧ Nat.Coprime t 30 ∧ a * b + c = 5 * t ∧ c * b + a = 6 * t) :=
  rfl

/-- Logical characterization of `IsPermissibleTriple`. -/
@[simp, grind =]
theorem isPermissibleTriple_iff {b a c t : ℕ} :
    IsPermissibleTriple b a c t ↔
      0 < a ∧ a < c ∧ c < b ∧ Nat.Coprime t 30 ∧ a * b + c = 5 * t ∧ c * b + a = 6 * t :=
  Iff.rfl

private lemma digitReverse_two_digit {b a c : ℕ} (ha0 : 0 < a) (hac : a < c) (hcb : c < b) :
    digitReverse b (a * b + c) = c * b + a := by
  have hb : 2 ≤ b := by omega
  have hdigits : ∀ d ∈ [c, a], d < b := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  have hlast : ∀ h : ([c, a] : List ℕ) ≠ [], ([c, a] : List ℕ).getLast h ≠ 0 := by
    intro _; simp [ha0.ne']
  have hval : Nat.ofDigits b [c, a] = a * b + c := by simp [Nat.ofDigits_cons]; ring
  have hrev_val : Nat.ofDigits b ([c, a].reverse) = c * b + a := by
    simp [Nat.ofDigits_cons]; ring
  rw [← hval, digitReverse_ofDigits hb [c, a] hdigits hlast, hrev_val]

/-- Every permissible triple `(a, c, t)` for base `b` yields a two-digit $v$-palindrome
`a * b + c ∈ vPalindromes b`. -/
theorem two_digit_mem_vPalindromes_of_isPermissibleTriple {b a c t : ℕ}
    (h : IsPermissibleTriple b a c t) : a * b + c ∈ vPalindromes b := by
  rcases isPermissibleTriple_iff.mp h with ⟨ha0, hac, hcb, hcop, h5, h6⟩
  have hrev := digitReverse_two_digit ha0 hac hcb
  refine mem_vPalindromes_iff.mpr (isVPalindrome_iff.mpr ⟨by omega, ?_, ?_, ?_⟩)
  · intro hdvd
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb] at hmod
    omega
  · rw [hrev]
    intro heq
    have hdiff : (c - a) * b = c - a := by omega
    nlinarith
  · rw [hrev, h5, h6]
    exact factorizationSum_five_mul_eq_six_mul hcop

/-- Existence of a permissible triple for base `b` guarantees `(vPalindromes b).Nonempty`. -/
theorem nonempty_vPalindromes_of_isPermissibleTriple {b a c t : ℕ}
    (h : IsPermissibleTriple b a c t) : (vPalindromes b).Nonempty :=
  ⟨a * b + c, two_digit_mem_vPalindromes_of_isPermissibleTriple h⟩

/-- Solution formulas and positivity/ordering for the rational linear system
`a * b + c = 5 * t`, `c * b + a = 6 * t` when `2 ≤ b`. -/
theorem rat_system_sol_eq {b t : ℕ} (hb : 2 ≤ b) {a c : ℚ}
    (h1 : a * b + c = 5 * t) (h2 : c * b + a = 6 * t) :
    a = (t * (5 * b - 6) : ℚ) / (b ^ 2 - 1) ∧
      c = (t * (6 * b - 5) : ℚ) / (b ^ 2 - 1) ∧
      (1 ≤ t → 0 < a ∧ a < c) := by
  have hb_gt : (1 : ℚ) < b := by exact_mod_cast (by omega : 1 < b)
  have hden_pos : (0 : ℚ) < (b : ℚ) ^ 2 - 1 := by nlinarith
  have hden_ne : (b : ℚ) ^ 2 - 1 ≠ 0 := hden_pos.ne'
  have ha_eq : a = (t * (5 * b - 6) : ℚ) / (b ^ 2 - 1) := by
    field_simp [hden_ne]; linear_combination (b : ℚ) * h1 - h2
  have hc_eq : c = (t * (6 * b - 5) : ℚ) / (b ^ 2 - 1) := by
    field_simp [hden_ne]; linear_combination (b : ℚ) * h2 - h1
  refine ⟨ha_eq, hc_eq, fun ht ↦ ?_⟩
  have ht_pos : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have h5b_pos : (0 : ℚ) < 5 * (b : ℚ) - 6 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    linarith
  rw [ha_eq, hc_eq]
  exact ⟨div_pos (mul_pos ht_pos h5b_pos) hden_pos,
    div_lt_div_of_pos_right (by nlinarith) hden_pos⟩

/-- For `2 ≤ b` and `1 ≤ t`, the linear system `a * b + c = 5 * t`, `c * b + a = 6 * t`
has a unique rational solution `(a, c) : ℚ × ℚ`, given by
`a = t * (5 * b - 6) / (b ^ 2 - 1)` and `c = t * (6 * b - 5) / (b ^ 2 - 1)`, satisfying
`0 < a ∧ a < c`. -/
theorem existsUnique_rat_system {b t : ℕ} (hb : 2 ≤ b) (ht : 1 ≤ t) :
    (∃! p : ℚ × ℚ, p.1 * b + p.2 = 5 * t ∧ p.2 * b + p.1 = 6 * t) ∧
      ∀ a c : ℚ, a * b + c = 5 * t → c * b + a = 6 * t →
        a = (t * (5 * b - 6) : ℚ) / (b ^ 2 - 1) ∧
          c = (t * (6 * b - 5) : ℚ) / (b ^ 2 - 1) ∧ 0 < a ∧ a < c := by
  have hb_gt : (1 : ℚ) < b := by exact_mod_cast (by omega : 1 < b)
  have hden_ne : (b : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  refine ⟨⟨((t * (5 * b - 6) : ℚ) / (b ^ 2 - 1), (t * (6 * b - 5) : ℚ) / (b ^ 2 - 1)),
    ⟨?_, ?_⟩, ?_⟩, fun a c h1 h2 ↦ ?_⟩
  · field_simp [hden_ne]; ring
  · field_simp [hden_ne]; ring
  · rintro ⟨a, c⟩ ⟨h1, h2⟩
    rcases rat_system_sol_eq hb h1 h2 with ⟨ha, hc, _⟩
    exact Prod.ext ha hc
  · rcases rat_system_sol_eq hb h1 h2 with ⟨ha, hc, hord⟩
    exact ⟨ha, hc, hord ht⟩

/-! ### Section 5: Minimal Multiplier $f(b)$ and Permissible Set $S(b)$ -/

/-- The minimal multiplier `f(b)` required to clear denominators in `(a, c)` for base `b`. -/
def minPermissibleMultiplier (b : ℕ) : ℕ :=
  Nat.lcm ((b ^ 2 - 1) / Nat.gcd (5 * b - 6) (b ^ 2 - 1))
    ((b ^ 2 - 1) / Nat.gcd (6 * b - 5) (b ^ 2 - 1))

/-- Definitional expansion of `minPermissibleMultiplier`. -/
theorem minPermissibleMultiplier_def (b : ℕ) :
    minPermissibleMultiplier b =
      Nat.lcm ((b ^ 2 - 1) / Nat.gcd (5 * b - 6) (b ^ 2 - 1))
        ((b ^ 2 - 1) / Nat.gcd (6 * b - 5) (b ^ 2 - 1)) :=
  rfl

/-- The set `S(b)` of permissible multipliers `t` for base `b`. -/
def permissibleMultiplierSet (b : ℕ) : Set ℕ :=
  {t : ℕ | Nat.Coprime t 30 ∧ minPermissibleMultiplier b ∣ t ∧ t * (6 * b - 5) < b * (b ^ 2 - 1)}

/-- Definitional expansion of `permissibleMultiplierSet`. -/
theorem permissibleMultiplierSet_def (b : ℕ) :
    permissibleMultiplierSet b =
      {t : ℕ | Nat.Coprime t 30 ∧ minPermissibleMultiplier b ∣ t ∧
        t * (6 * b - 5) < b * (b ^ 2 - 1)} :=
  rfl

/-- Membership characterization for `permissibleMultiplierSet b`. -/
@[simp, grind =]
theorem mem_permissibleMultiplierSet_iff {b t : ℕ} :
    t ∈ permissibleMultiplierSet b ↔
      Nat.Coprime t 30 ∧ minPermissibleMultiplier b ∣ t ∧ t * (6 * b - 5) < b * (b ^ 2 - 1) :=
  Iff.rfl

private lemma coprime_thirty_pos {t : ℕ} (ht : Nat.Coprime t 30) : 0 < t :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht

private lemma dvd_sq_sub_one_mul_iff {k t D : ℕ} (hk : 0 < k) :
    D ∣ t * k ↔ D / Nat.gcd k D ∣ t := by
  set g := Nat.gcd k D
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left D hk
  have hcop : Nat.Coprime (D / g) (k / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hmul : D ∣ t * k ↔ g * (D / g) ∣ g * (t * (k / g)) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k D), Nat.mul_left_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left k D)]
  rw [hmul, Nat.mul_dvd_mul_iff_left hg_pos]
  exact hcop.dvd_mul_right

private lemma nat_mul_sq_sub_one_eq {b x t m k : ℕ} (hb : 2 ≤ b) (hk : k ≤ m)
    (hx : x * (b ^ 2 - 1) = t * (m - k)) :
    (x : ℚ) * ((b : ℚ) ^ 2 - 1) = (t : ℚ) * ((m : ℚ) - k) := by
  have h : ((x * (b ^ 2 - 1) : ℕ) : ℚ) = ((t * (m - k) : ℕ) : ℚ) := by exact_mod_cast hx
  push_cast [hk, show 1 ≤ b ^ 2 by nlinarith] at h
  exact h

private lemma rat_div_to_nat_mul {b x t m k : ℕ} (hb : 2 ≤ b) (hk : k ≤ m)
    (hden_ne : (b : ℚ) ^ 2 - 1 ≠ 0)
    (hx : (x : ℚ) = (t : ℚ) * ((m : ℚ) - k) / ((b : ℚ) ^ 2 - 1)) :
    x * (b ^ 2 - 1) = t * (m - k) := by
  have hden_cast : ((b ^ 2 - 1 : ℕ) : ℚ) = (b : ℚ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ b ^ 2), Nat.cast_pow, Nat.cast_one]
  have hq : (x : ℚ) * ((b ^ 2 - 1 : ℕ) : ℚ) = ((t * (m - k) : ℕ) : ℚ) := by
    rw [hden_cast, hx, div_mul_cancel₀ _ hden_ne]
    push_cast [hk]; rfl
  exact_mod_cast hq

/-- Equivalence between permissible triples `(a, c, t)` for base `b ≥ 2` and multipliers
`t ∈ S(b)`. -/
theorem isPermissibleTriple_iff_mem_permissibleMultiplierSet {b a c t : ℕ} (hb : 2 ≤ b) :
    IsPermissibleTriple b a c t ↔
      t ∈ permissibleMultiplierSet b ∧
        a = t * (5 * b - 6) / (b ^ 2 - 1) ∧
        c = t * (6 * b - 5) / (b ^ 2 - 1) := by
  have hden_pos : 0 < b ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have hk1_pos : 0 < 5 * b - 6 := by omega
  have hk2_pos : 0 < 6 * b - 5 := by omega
  have hb_cast : ((b : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (1 : ℚ) < b := by exact_mod_cast (by omega : 1 < b)
    nlinarith
  rw [isPermissibleTriple_iff, mem_permissibleMultiplierSet_iff]
  constructor
  · rintro ⟨_, _, hcb, hcop, h5, h6⟩
    have h1q : (a : ℚ) * b + c = 5 * t := by exact_mod_cast h5
    have h2q : (c : ℚ) * b + a = 6 * t := by exact_mod_cast h6
    rcases rat_system_sol_eq hb h1q h2q with ⟨haq, hcq, _⟩
    have ha_mul := rat_div_to_nat_mul hb (by omega : 6 ≤ 5 * b) hb_cast
      (by simpa [Nat.cast_mul] using haq)
    have hc_mul := rat_div_to_nat_mul hb (by omega : 5 ≤ 6 * b) hb_cast
      (by simpa [Nat.cast_mul] using hcq)
    have hdiv1 := (dvd_sq_sub_one_mul_iff hk1_pos).mp ⟨a, by rw [← ha_mul, Nat.mul_comm]⟩
    have hdiv2 := (dvd_sq_sub_one_mul_iff hk2_pos).mp ⟨c, by rw [← hc_mul, Nat.mul_comm]⟩
    have hlt_prod : t * (6 * b - 5) < b * (b ^ 2 - 1) := by
      rw [← hc_mul]; exact Nat.mul_lt_mul_of_pos_right hcb hden_pos
    exact ⟨⟨hcop, minPermissibleMultiplier_def b ▸ Nat.lcm_dvd hdiv1 hdiv2, hlt_prod⟩,
      by rw [← ha_mul, Nat.mul_div_cancel _ hden_pos],
      by rw [← hc_mul, Nat.mul_div_cancel _ hden_pos]⟩
  · rintro ⟨⟨hcop, hf, hlt_prod⟩, ha_div, hc_div⟩
    have ht_pos : 0 < t := coprime_thirty_pos hcop
    have hf' := minPermissibleMultiplier_def b ▸ hf
    have hd1 : b ^ 2 - 1 ∣ t * (5 * b - 6) :=
      (dvd_sq_sub_one_mul_iff hk1_pos).mpr (dvd_trans (Nat.dvd_lcm_left _ _) hf')
    have hd2 : b ^ 2 - 1 ∣ t * (6 * b - 5) :=
      (dvd_sq_sub_one_mul_iff hk2_pos).mpr (dvd_trans (Nat.dvd_lcm_right _ _) hf')
    have ha_mul : a * (b ^ 2 - 1) = t * (5 * b - 6) := ha_div ▸ Nat.div_mul_cancel hd1
    have hc_mul : c * (b ^ 2 - 1) = t * (6 * b - 5) := hc_div ▸ Nat.div_mul_cancel hd2
    have haq : (a : ℚ) * ((b : ℚ) ^ 2 - 1) = (t : ℚ) * (5 * b - 6) := by
      simpa [Nat.cast_mul] using nat_mul_sq_sub_one_eq hb (by omega : 6 ≤ 5 * b) ha_mul
    have hcq : (c : ℚ) * ((b : ℚ) ^ 2 - 1) = (t : ℚ) * (6 * b - 5) := by
      simpa [Nat.cast_mul] using nat_mul_sq_sub_one_eq hb (by omega : 5 ≤ 6 * b) hc_mul
    have h1q : (a : ℚ) * b + c = 5 * t :=
      mul_right_cancel₀ hb_cast (by linear_combination (b : ℚ) * haq + hcq)
    have h2q : (c : ℚ) * b + a = 6 * t :=
      mul_right_cancel₀ hb_cast (by linear_combination (b : ℚ) * hcq + haq)
    have hpos_prod : 0 < t * (5 * b - 6) := Nat.mul_pos ht_pos hk1_pos
    have hlt_num : t * (5 * b - 6) < t * (6 * b - 5) :=
      Nat.mul_lt_mul_of_pos_left (by omega) ht_pos
    exact ⟨by nlinarith, by nlinarith, by nlinarith, hcop,
      by exact_mod_cast h1q, by exact_mod_cast h2q⟩

/-- When `minPermissibleMultiplier b` is coprime to `30` and satisfies the upper bound (which
automatically forces `2 ≤ b`), `minPermissibleMultiplier b ∈ permissibleMultiplierSet b`. -/
theorem minPermissibleMultiplier_mem_permissibleMultiplierSet {b : ℕ}
    (hcop : Nat.Coprime (minPermissibleMultiplier b) 30)
    (hlt : minPermissibleMultiplier b * (6 * b - 5) < b * (b ^ 2 - 1)) :
    minPermissibleMultiplier b ∈ permissibleMultiplierSet b :=
  mem_permissibleMultiplierSet_iff.mpr ⟨hcop, dvd_rfl, hlt⟩

/-- Sufficient condition for `minPermissibleMultiplier b ∈ permissibleMultiplierSet b` and
existence of a permissible triple in terms of `minPermissibleMultiplier b`. -/
theorem exists_isPermissibleTriple_of_coprime_minPermissibleMultiplier {b : ℕ} (hb : 2 ≤ b)
    (hcop : Nat.Coprime (minPermissibleMultiplier b) 30)
    (hlt : minPermissibleMultiplier b * (6 * b - 5) < b * (b ^ 2 - 1)) :
    minPermissibleMultiplier b ∈ permissibleMultiplierSet b ∧
      ∃ a c, IsPermissibleTriple b a c (minPermissibleMultiplier b) :=
  ⟨minPermissibleMultiplier_mem_permissibleMultiplierSet hcop hlt,
    minPermissibleMultiplier b * (5 * b - 6) / (b ^ 2 - 1),
    minPermissibleMultiplier b * (6 * b - 5) / (b ^ 2 - 1),
    (isPermissibleTriple_iff_mem_permissibleMultiplierSet hb).mpr
      ⟨minPermissibleMultiplier_mem_permissibleMultiplierSet hcop hlt, rfl, rfl⟩⟩

/-- `minPermissibleMultiplier b` always divides `b ^ 2 - 1` when `2 ≤ b`. -/
theorem minPermissibleMultiplier_dvd_sq_sub_one {b : ℕ} (hb : 2 ≤ b) :
    minPermissibleMultiplier b ∣ b ^ 2 - 1 := by
  have hD : 0 < b ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  rw [minPermissibleMultiplier_def]
  exact Nat.lcm_dvd
    ((Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right _ _)
      (Nat.gcd_pos_of_pos_right _ hD)).mpr (Nat.dvd_mul_left _ _))
    ((Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right _ _)
      (Nat.gcd_pos_of_pos_right _ hD)).mpr (Nat.dvd_mul_left _ _))

/-- Weakened sufficient condition using `Nat.Coprime (b ^ 2 - 1) 30`. -/
theorem exists_isPermissibleTriple_of_coprime_sq_sub_one {b : ℕ} (hb : 2 ≤ b)
    (hcop : Nat.Coprime (b ^ 2 - 1) 30)
    (hlt : minPermissibleMultiplier b * (6 * b - 5) < b * (b ^ 2 - 1)) :
    minPermissibleMultiplier b ∈ permissibleMultiplierSet b ∧
      ∃ a c, IsPermissibleTriple b a c (minPermissibleMultiplier b) :=
  exists_isPermissibleTriple_of_coprime_minPermissibleMultiplier hb
    (hcop.coprime_dvd_left (minPermissibleMultiplier_dvd_sq_sub_one hb)) hlt

/-! ### Section 5: Congruence Analysis and Infinitely Many Bases -/

private lemma coprime_prime_iff_mod {n p : ℕ} (hp : p.Prime) : Nat.Coprime n p ↔ n % p ≠ 0 := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]

/-- Congruence characterization of `(b ^ 2 - 1, 30) = 1` for `2 ≤ b`:
`b % 6 = 0` and `b % 5 ∈ {0, 2, 3}`. -/
theorem coprime_sq_sub_one_thirty_iff {b : ℕ} (hb : 2 ≤ b) :
    Nat.Coprime (b ^ 2 - 1) 30 ↔ b % 6 = 0 ∧ (b % 5 = 0 ∨ b % 5 = 2 ∨ b % 5 = 3) := by
  have h1 : 1 ≤ b ^ 2 := by nlinarith
  have hmod {p : ℕ} (hp : 0 < p) : (b ^ 2 - 1) % p = ((b % p) ^ 2 + (p - 1)) % p := by
    have hq : b ^ 2 - 1 + p = b * b + (p - 1) := by
      have : b ^ 2 - 1 + 1 = b * b := by rw [Nat.sub_add_cancel h1, sq]
      omega
    rw [← Nat.add_mod_right (b ^ 2 - 1) p, hq, Nat.add_mod, Nat.mul_mod, ← sq,
      Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.mod_add_mod]
  rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right, coprime_prime_iff_mod (by norm_num),
    coprime_prime_iff_mod (by norm_num), coprime_prime_iff_mod (by norm_num), and_assoc,
    hmod (by decide), hmod (by decide), hmod (by decide),
    show (b % 6 = 0) ↔ (b % 2 = 0 ∧ b % 3 = 0) by omega]
  have hr2 : b % 2 < 2 := Nat.mod_lt b (by decide)
  have hr3 : b % 3 < 3 := Nat.mod_lt b (by decide)
  have hr5 : b % 5 < 5 := Nat.mod_lt b (by decide)
  constructor
  · rintro ⟨h2, h3, h5⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · interval_cases (b % 2) <;> simp_all
    · interval_cases (b % 3) <;> simp_all
    · interval_cases (b % 5) <;> simp_all
  · rintro ⟨⟨h2, h3⟩, h5⟩
    refine ⟨by rw [h2]; decide, by rw [h3]; decide, ?_⟩
    rcases h5 with h5 | h5 | h5 <;> rw [h5] <;> decide

private lemma gcd_five_mul_thirty_k {k : ℕ} (hk : 1 ≤ k) :
    Nat.gcd (5 * (30 * k) - 6) ((30 * k) ^ 2 - 1) = Nat.gcd (6 * k - 2) 11 := by
  have hk_le : 6 ≤ 5 * (30 * k) := by omega
  have hsq_le : 1 ≤ (30 * k) ^ 2 := by nlinarith
  have h6k_le : 2 ≤ 6 * k := by omega
  set g := Nat.gcd (5 * (30 * k) - 6) ((30 * k) ^ 2 - 1)
  have hg1 : (g : ℤ) ∣ 150 * (k : ℤ) - 6 := by
    have h' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (5 * (30 * k) - 6) ((30 * k) ^ 2 - 1))
    push_cast [hk_le] at h'
    simpa only [show (5 : ℤ) * (30 * (k : ℤ)) = 150 * (k : ℤ) by ring] using h'
  have hg2 : (g : ℤ) ∣ (30 * (k : ℤ)) ^ 2 - 1 := by
    have h' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (5 * (30 * k) - 6) ((30 * k) ^ 2 - 1))
    push_cast [hsq_le] at h'; exact h'
  have hdvd11 : (g : ℤ) ∣ 11 := by
    have hneg : (g : ℤ) ∣ (-11 : ℤ) := by
      rw [show (-11 : ℤ) =
          25 * (6 * (k : ℤ) * (150 * (k : ℤ) - 6) - ((30 * (k : ℤ)) ^ 2 - 1)) +
            6 * (150 * (k : ℤ) - 6) by ring]
      exact ((hg1.mul_left _).sub hg2).mul_left 25 |>.add (hg1.mul_left 6)
    exact Int.dvd_neg.mp hneg
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Int.natCast_dvd_natCast.mp hdvd11)
    have hcop30 : Nat.Coprime ((30 * k) ^ 2 - 1) 30 :=
      (coprime_sq_sub_one_thirty_iff (by omega)).mpr ⟨by omega, Or.inl (by omega)⟩
    have hg_cop : Nat.Coprime g 25 :=
      ((hcop30.coprime_dvd_right (by decide : 5 ∣ 30)).pow_right 2).coprime_dvd_left
        (Nat.gcd_dvd_right _ _)
    have hdvd25 : (g : ℤ) ∣ ((25 * (6 * k - 2) : ℕ) : ℤ) := by
      push_cast [h6k_le]
      rw [show 25 * (6 * (k : ℤ) - 2) = (150 * (k : ℤ) - 6) - 4 * 11 by ring]
      exact hg1.sub (hdvd11.mul_left 4)
    exact hg_cop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdvd25)
  · have h1 : (Nat.gcd (6 * k - 2) 11 : ℤ) ∣ 6 * (k : ℤ) - 2 := by
      have h' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (6 * k - 2) 11)
      push_cast [h6k_le] at h'; exact h'
    have h2 : (Nat.gcd (6 * k - 2) 11 : ℤ) ∣ 11 :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (6 * k - 2) 11)
    refine Nat.dvd_gcd (Int.natCast_dvd_natCast.mp ?_) (Int.natCast_dvd_natCast.mp ?_)
    · push_cast [hk_le]
      rw [show 5 * (30 * (k : ℤ)) - 6 = 25 * (6 * (k : ℤ) - 2) + 4 * 11 by ring]
      exact (h1.mul_left 25).add (h2.mul_left 4)
    · push_cast [hsq_le]
      rw [show (30 * (k : ℤ)) ^ 2 - 1 = (150 * (k : ℤ) + 50) * (6 * (k : ℤ) - 2) + 9 * 11 by ring]
      exact (h1.mul_left _).add (h2.mul_left 9)

private lemma gcd_six_mul_thirty_k {k : ℕ} (hk : 1 ≤ k) :
    Nat.gcd (6 * (30 * k) - 5) ((30 * k) ^ 2 - 1) = Nat.gcd (5 * k + 2) 11 := by
  have hk_le : 5 ≤ 6 * (30 * k) := by omega
  have hsq_le : 1 ≤ (30 * k) ^ 2 := by nlinarith
  set g := Nat.gcd (6 * (30 * k) - 5) ((30 * k) ^ 2 - 1)
  have hg1 : (g : ℤ) ∣ 180 * (k : ℤ) - 5 := by
    have h' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (6 * (30 * k) - 5) ((30 * k) ^ 2 - 1))
    push_cast [hk_le] at h'
    simpa only [show (6 : ℤ) * (30 * (k : ℤ)) = 180 * (k : ℤ) by ring] using h'
  have hg2 : (g : ℤ) ∣ (30 * (k : ℤ)) ^ 2 - 1 := by
    have h' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (6 * (30 * k) - 5) ((30 * k) ^ 2 - 1))
    push_cast [hsq_le] at h'; exact h'
  have hdvd11 : (g : ℤ) ∣ 11 := by
    rw [show (11 : ℤ) =
        36 * (5 * (k : ℤ) * (180 * (k : ℤ) - 5) - ((30 * (k : ℤ)) ^ 2 - 1)) +
          5 * (180 * (k : ℤ) - 5) by ring]
    exact ((hg1.mul_left _).sub hg2).mul_left 36 |>.add (hg1.mul_left 5)
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Int.natCast_dvd_natCast.mp hdvd11)
    have hcop30 : Nat.Coprime ((30 * k) ^ 2 - 1) 30 :=
      (coprime_sq_sub_one_thirty_iff (by omega)).mpr ⟨by omega, Or.inl (by omega)⟩
    have hg_cop : Nat.Coprime g 36 :=
      ((hcop30.coprime_dvd_right (by decide : 6 ∣ 30)).pow_right 2).coprime_dvd_left
        (Nat.gcd_dvd_right _ _)
    have hdvd36 : (g : ℤ) ∣ ((36 * (5 * k + 2) : ℕ) : ℤ) := by
      push_cast
      rw [show 36 * (5 * (k : ℤ) + 2) = (180 * (k : ℤ) - 5) + 7 * 11 by ring]
      exact hg1.add (hdvd11.mul_left 7)
    exact hg_cop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdvd36)
  · have h1 : (Nat.gcd (5 * k + 2) 11 : ℤ) ∣ 5 * (k : ℤ) + 2 := by
      have h' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (5 * k + 2) 11)
      push_cast at h'; exact h'
    have h2 : (Nat.gcd (5 * k + 2) 11 : ℤ) ∣ 11 :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (5 * k + 2) 11)
    refine Nat.dvd_gcd (Int.natCast_dvd_natCast.mp ?_) (Int.natCast_dvd_natCast.mp ?_)
    · push_cast [hk_le]
      rw [show 6 * (30 * (k : ℤ)) - 5 = 36 * (5 * (k : ℤ) + 2) - 7 * 11 by ring]
      exact (h1.mul_left 36).sub (h2.mul_left 7)
    · push_cast [hsq_le]
      rw [show (30 * (k : ℤ)) ^ 2 - 1 = (180 * (k : ℤ) - 72) * (5 * (k : ℤ) + 2) + 13 * 11 by ring]
      exact (h1.mul_left _).add (h2.mul_left 13)

/-- Explicit formula for `minPermissibleMultiplier (30 * k)` for `1 ≤ k`. -/
theorem minPermissibleMultiplier_thirty_mul {k : ℕ} (hk : 1 ≤ k) :
    minPermissibleMultiplier (30 * k) =
      Nat.lcm (((30 * k) ^ 2 - 1) / Nat.gcd (6 * k - 2) 11)
        (((30 * k) ^ 2 - 1) / Nat.gcd (5 * k + 2) 11) := by
  rw [minPermissibleMultiplier_def, gcd_five_mul_thirty_k hk, gcd_six_mul_thirty_k hk]

/-- When `1 ≤ k` and `k % 11 = 4`, `minPermissibleMultiplier (30 * k) = ((30 * k) ^ 2 - 1) / 11`. -/
theorem minPermissibleMultiplier_thirty_mul_of_mod_eleven {k : ℕ} (hk : 1 ≤ k)
    (hmod : k % 11 = 4) :
    minPermissibleMultiplier (30 * k) = ((30 * k) ^ 2 - 1) / 11 := by
  rw [minPermissibleMultiplier_thirty_mul hk, Nat.gcd_eq_right (by omega : 11 ∣ 6 * k - 2),
    Nat.gcd_eq_right (by omega : 11 ∣ 5 * k + 2), Nat.lcm_self]

private lemma mul_div_eleven_eq_div_sq_sub_one {D c : ℕ} (hD_pos : 0 < D) (hD11 : 11 ∣ D)
    (hc11 : 11 ∣ c) : c / 11 = (D / 11) * c / D := by
  have hmul : (D / 11) * c = (c / 11) * D := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 11)
    rw [← mul_assoc, Nat.mul_div_cancel' hD11]
    calc
      D * c = c * D := by ring
      _ = (11 * (c / 11)) * D := by rw [Nat.mul_div_cancel' hc11]
      _ = 11 * ((c / 11) * D) := by ring
  rw [hmul, Nat.mul_div_cancel _ hD_pos]

/-- Explicit permissible triple for base `30 * k` whenever `1 ≤ k` and `k % 11 = 4`. -/
theorem isPermissibleTriple_thirty_mul {k : ℕ} (hk : 1 ≤ k) (hmod : k % 11 = 4) :
    IsPermissibleTriple (30 * k) ((150 * k - 6) / 11) ((180 * k - 5) / 11)
      ((900 * k ^ 2 - 1) / 11) := by
  have hb : 2 ≤ 30 * k := by omega
  have h900 : (30 * k) ^ 2 - 1 = 900 * k ^ 2 - 1 := by congr 1; ring
  have hf_eq : minPermissibleMultiplier (30 * k) = (900 * k ^ 2 - 1) / 11 := by
    rw [minPermissibleMultiplier_thirty_mul_of_mod_eleven hk hmod, h900]
  have hsq_dvd : 11 ∣ 900 * k ^ 2 - 1 := by
    have hqz : (k : ℤ) = 11 * (k / 11 : ℕ) + 4 := by
      exact_mod_cast (by omega : k = 11 * (k / 11) + 4)
    have h11 : (11 : ℤ) ∣ ((900 * k ^ 2 - 1 : ℕ) : ℤ) := by
      push_cast [show 1 ≤ 900 * k ^ 2 by nlinarith]
      refine ⟨9900 * ((k / 11 : ℕ) : ℤ) ^ 2 + 7200 * (k / 11 : ℕ) + 1309, ?_⟩
      rw [hqz]; ring
    exact Int.natCast_dvd_natCast.mp h11
  have hcop_t : Nat.Coprime ((900 * k ^ 2 - 1) / 11) 30 := by
    have hcop_sq := (coprime_sq_sub_one_thirty_iff hb).mpr ⟨by omega, Or.inl (by omega)⟩
    exact (h900 ▸ hcop_sq).coprime_dvd_left (Nat.div_dvd_of_dvd hsq_dvd)
  have hpos_900 : 0 < 900 * k ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have hlt : minPermissibleMultiplier (30 * k) * (6 * (30 * k) - 5) <
      (30 * k) * ((30 * k) ^ 2 - 1) := by
    rw [hf_eq, h900, ← Nat.mul_lt_mul_left (by decide : 0 < 11), ← mul_assoc,
      Nat.mul_div_cancel' hsq_dvd]
    calc
      (900 * k ^ 2 - 1) * (6 * (30 * k) - 5) < (900 * k ^ 2 - 1) * (11 * (30 * k)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos_900
      _ = 11 * (30 * k * (900 * k ^ 2 - 1)) := by ring
  have hmem : (900 * k ^ 2 - 1) / 11 ∈ permissibleMultiplierSet (30 * k) := by
    rw [← hf_eq]
    exact minPermissibleMultiplier_mem_permissibleMultiplierSet (hf_eq ▸ hcop_t) hlt
  have ha_eq : (150 * k - 6) / 11 =
      ((900 * k ^ 2 - 1) / 11) * (5 * (30 * k) - 6) / ((30 * k) ^ 2 - 1) := by
    rw [show 5 * (30 * k) - 6 = 150 * k - 6 by omega, h900]
    exact mul_div_eleven_eq_div_sq_sub_one hpos_900 hsq_dvd (by omega)
  have hc_eq : (180 * k - 5) / 11 =
      ((900 * k ^ 2 - 1) / 11) * (6 * (30 * k) - 5) / ((30 * k) ^ 2 - 1) := by
    rw [show 6 * (30 * k) - 5 = 180 * k - 5 by omega, h900]
    exact mul_div_eleven_eq_div_sq_sub_one hpos_900 hsq_dvd (by omega)
  exact (isPermissibleTriple_iff_mem_permissibleMultiplierSet hb).mpr ⟨hmem, ha_eq, hc_eq⟩

/-- Explicit two-digit $v$-palindrome in base `30 * k` whenever `1 ≤ k` and `k % 11 = 4`. -/
theorem two_digit_thirty_mul_mem_vPalindromes {k : ℕ} (hk : 1 ≤ k) (hmod : k % 11 = 4) :
    ((150 * k - 6) / 11) * (30 * k) + (180 * k - 5) / 11 ∈ vPalindromes (30 * k) :=
  two_digit_mem_vPalindromes_of_isPermissibleTriple (isPermissibleTriple_thirty_mul hk hmod)

/-- Every positive integer `b ≡ 120 [MOD 330]` admits a base-`b` $v$-palindrome. -/
theorem nonempty_vPalindromes_of_mod_330 {b : ℕ} (hb : 0 < b) (hmod : b % 330 = 120) :
    (vPalindromes b).Nonempty := by
  obtain ⟨k, rfl⟩ := (by omega : 30 ∣ b)
  exact nonempty_vPalindromes_of_isPermissibleTriple
    (isPermissibleTriple_thirty_mul (Nat.pos_of_mul_pos_left hb) (by omega))

/-- There exist infinitely many bases `b ≥ 2` for which `(vPalindromes b).Nonempty`. -/
theorem infinite_bases_nonempty_vPalindromes :
    Set.Infinite {b : ℕ | 2 ≤ b ∧ (vPalindromes b).Nonempty} := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 330 * m + 120) ?_ ?_
  · intro m₁ m₂ h; dsimp only at h; omega
  · intro m; exact ⟨by omega, nonempty_vPalindromes_of_mod_330 (by omega) (by omega)⟩

/-- Positive lower density bound: for every `N : ℕ`, at least `N / 330` bases `2 ≤ b ≤ N`
admit a base-`b` $v$-palindrome. -/
theorem ncard_bases_nonempty_vPalindromes_ge (N : ℕ) :
    N / 330 ≤ ({b : ℕ | 2 ≤ b ∧ b ≤ N ∧ (vPalindromes b).Nonempty}).ncard := by
  set S : Finset ℕ := (Finset.range (N / 330)).image (fun m : ℕ ↦ 330 * m + 120)
  have hinj : Set.InjOn (fun m : ℕ ↦ 330 * m + 120) (Finset.range (N / 330)) := by
    intro m₁ _ m₂ _ h; dsimp only at h; omega
  have hcard : S.card = N / 330 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (S : Set ℕ) ⊆ {b : ℕ | 2 ≤ b ∧ b ≤ N ∧ (vPalindromes b).Nonempty} := by
    intro b hb
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨m, hm, rfl⟩
    have hm_lt : m < N / 330 := Finset.mem_range.mp hm
    refine ⟨by omega, by omega, nonempty_vPalindromes_of_mod_330 (by omega) (by omega)⟩
  have hfin : ({b : ℕ | 2 ≤ b ∧ b ≤ N ∧ (vPalindromes b).Nonempty}).Finite :=
    (Set.finite_Iic N).subset fun _ hb ↦ hb.2.1
  calc
    N / 330 = S.card := hcard.symm
    _ = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ ({b : ℕ | 2 ≤ b ∧ b ≤ N ∧ (vPalindromes b).Nonempty}).ncard :=
      Set.ncard_le_ncard hsub hfin

/-! ### Section 6: Three Conjectures, Non-$v$-Palindrome Runs, and Equalities -/

/-- Open conjecture (Tsai, Sūgaku Seminar 2018): there does not exist a prime $v$-palindrome in
base ten. -/
def NoPrimeBaseTenVPalindromeConjecture : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ p ∈ vPalindromes 10

/-- Definitional expansion of `NoPrimeBaseTenVPalindromeConjecture`. -/
theorem noPrimeBaseTenVPalindromeConjecture_def :
    NoPrimeBaseTenVPalindromeConjecture = (¬ ∃ p : ℕ, p.Prime ∧ p ∈ vPalindromes 10) :=
  rfl

/-- Logical characterization of `NoPrimeBaseTenVPalindromeConjecture`. -/
@[simp, grind =]
theorem noPrimeBaseTenVPalindromeConjecture_iff :
    NoPrimeBaseTenVPalindromeConjecture ↔ ¬ ∃ p : ℕ, p.Prime ∧ p ∈ vPalindromes 10 :=
  Iff.rfl

/-- Open conjecture (Tsai, Sūgaku Seminar 2018): there are infinitely many $v$-palindromes `n` in
base ten such that both `n` and `r_{10}(n)` are squarefree. -/
def InfiniteSquarefreeBaseTenVPalindromesConjecture : Prop :=
  Set.Infinite {n : ℕ | n ∈ vPalindromes 10 ∧ Squarefree n ∧ Squarefree (digitReverse 10 n)}

/-- Definitional expansion of `InfiniteSquarefreeBaseTenVPalindromesConjecture`. -/
theorem infiniteSquarefreeBaseTenVPalindromesConjecture_def :
    InfiniteSquarefreeBaseTenVPalindromesConjecture =
      Set.Infinite {n : ℕ | n ∈ vPalindromes 10 ∧ Squarefree n ∧ Squarefree (digitReverse 10 n)} :=
  rfl

/-- Logical characterization of `InfiniteSquarefreeBaseTenVPalindromesConjecture`. -/
@[simp, grind =]
theorem infiniteSquarefreeBaseTenVPalindromesConjecture_iff :
    InfiniteSquarefreeBaseTenVPalindromesConjecture ↔
      Set.Infinite {n : ℕ | n ∈ vPalindromes 10 ∧ Squarefree n ∧ Squarefree (digitReverse 10 n)} :=
  Iff.rfl

/-- Open conjecture (Tsai, Sūgaku Seminar 2018): the only positive integer `n` such that
`n ≠ r_{10}(n)` and `n = v(r_{10}(n))` is `49`. -/
def UniqueFactorizationSumReverseBaseTenConjecture : Prop :=
  ∀ n : ℕ, (0 < n ∧ n ≠ digitReverse 10 n ∧ n = factorizationSum (digitReverse 10 n)) ↔ n = 49

/-- Definitional expansion of `UniqueFactorizationSumReverseBaseTenConjecture`. -/
theorem uniqueFactorizationSumReverseBaseTenConjecture_def :
    UniqueFactorizationSumReverseBaseTenConjecture =
      (∀ n : ℕ, (0 < n ∧ n ≠ digitReverse 10 n ∧ n = factorizationSum (digitReverse 10 n)) ↔
        n = 49) :=
  rfl

/-- Logical characterization of `UniqueFactorizationSumReverseBaseTenConjecture`. -/
@[simp, grind =]
theorem uniqueFactorizationSumReverseBaseTenConjecture_iff :
    UniqueFactorizationSumReverseBaseTenConjecture ↔
      ∀ n : ℕ, (0 < n ∧ n ≠ digitReverse 10 n ∧ n = factorizationSum (digitReverse 10 n)) ↔
        n = 49 :=
  Iff.rfl

/-- Witness confirming that `49` satisfies `49 ≠ r_{10}(49)` and `49 = v(r_{10}(49))`. -/
theorem forty_nine_eq_factorizationSum_digitReverse :
    49 ≠ digitReverse 10 49 ∧ 49 = factorizationSum (digitReverse 10 49) := by
  rw [← factorizationSumEval_eq (digitReverse 10 49)]
  decide

/-- Common factorization-sum value `v(5) = v(6) = v(8) = v(9) = 5`. -/
theorem factorizationSum_five_six_eight_nine :
    factorizationSum 5 = 5 ∧ factorizationSum 6 = 5 ∧
      factorizationSum 8 = 5 ∧ factorizationSum 9 = 5 := by
  rw [← factorizationSumEval_eq 5, ← factorizationSumEval_eq 6,
    ← factorizationSumEval_eq 8, ← factorizationSumEval_eq 9]
  decide

/-- Common factorization-sum value `v(7) = v(10) = v(12) = v(18) = 7`. -/
theorem factorizationSum_seven_ten_twelve_eighteen :
    factorizationSum 7 = 7 ∧ factorizationSum 10 = 7 ∧
      factorizationSum 12 = 7 ∧ factorizationSum 18 = 7 := by
  rw [← factorizationSumEval_eq 7, ← factorizationSumEval_eq 10,
    ← factorizationSumEval_eq 12, ← factorizationSumEval_eq 18]
  decide

/-! ### Section 6: Smallest Base-`b` $v$-Palindromes and Table 1 -/

/-- The smallest base-`b` $v$-palindrome `min(V_b)` when `(vPalindromes b).Nonempty`,
and `0` otherwise. -/
noncomputable def minVPalindrome (b : ℕ) : ℕ :=
  @dite _ ((vPalindromes b).Nonempty) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional expansion of `minVPalindrome`. -/
theorem minVPalindrome_def (b : ℕ) :
    minVPalindrome b =
      @dite _ ((vPalindromes b).Nonempty) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) :=
  rfl

/-- If `(vPalindromes b).Nonempty`, then `minVPalindrome b ∈ vPalindromes b`. -/
theorem minVPalindrome_mem {b : ℕ} (h : (vPalindromes b).Nonempty) :
    minVPalindrome b ∈ vPalindromes b := by
  rw [minVPalindrome_def, dite_eq_left h]
  exact @Nat.find_spec _ (Classical.decPred _) h

/-- Every `n ∈ vPalindromes b` satisfies `minVPalindrome b ≤ n`. -/
theorem le_minVPalindrome {b n : ℕ} (hn : n ∈ vPalindromes b) : minVPalindrome b ≤ n := by
  have hne : (vPalindromes b).Nonempty := ⟨n, hn⟩
  rw [minVPalindrome_def, dite_eq_left hne]
  exact @Nat.find_min' _ (Classical.decPred _) hne n hn

/-- Characterization of `minVPalindrome b = n`. -/
theorem minVPalindrome_eq_iff {b n : ℕ} :
    minVPalindrome b = n ↔
      (n ∈ vPalindromes b ∧ ∀ m < n, m ∉ vPalindromes b) ∨
        (¬ (vPalindromes b).Nonempty ∧ n = 0) := by
  by_cases hne : (vPalindromes b).Nonempty
  · rw [minVPalindrome_def, dite_eq_left hne]
    simp only [hne, not_true_eq_false, false_and, or_false]
    classical exact Nat.find_eq_iff hne
  · rw [minVPalindrome_def, dite_eq_right hne]
    have hnot : ¬ (n ∈ vPalindromes b ∧ ∀ m < n, m ∉ vPalindromes b) :=
      fun ⟨hn, _⟩ ↦ hne ⟨n, hn⟩
    simp only [hne, not_false_eq_true, true_and, hnot, false_or, eq_comm]

private lemma minVPalindrome_eq_of_witness {b n : ℕ} (hn : IsVPalindrome b n)
    (hmin : ∀ m < n, ¬ IsVPalindrome b m) :
    minVPalindrome b = n := by
  refine minVPalindrome_eq_iff.mpr (Or.inl ⟨mem_vPalindromes_iff.mpr hn, fun m hm ↦ ?_⟩)
  rw [mem_vPalindromes_iff]; exact hmin m hm

private def fastStrip : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | fuel + 1, d, n =>
    if d ≤ 1 then (0, n)
    else if n % d = 0 then
      let res := fastStrip fuel d (n / d)
      (res.1 + 1, res.2)
    else (0, n)

private lemma fastStrip_spec {d : ℕ} (hd : 2 ≤ d) :
    ∀ {k n : ℕ}, 1 ≤ n → n < d ^ k →
      let res := fastStrip k d n
      n = d ^ res.1 * res.2 ∧ 1 ≤ res.2 ∧ ¬ d ∣ res.2
  | 0, n, hn1, hlt => by simp at hlt; omega
  | k + 1, n, hn1, hlt => by
    rw [fastStrip, ite_eq_right_iff.mpr (by omega)]
    split_ifs with hmod
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pow : n / d < d ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']; exact hlt
      have ih := fastStrip_spec hd (Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (by omega)) hdiv_pow
      dsimp only at ih ⊢
      refine ⟨?_, ih.2.1, ih.2.2⟩
      rw [pow_succ', mul_assoc, ← ih.1, Nat.mul_div_cancel' hdvd]
    · exact ⟨by simp, hn1, fun hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩

private def oddSumGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => if n ≤ 1 then 0 else n
  | fuel + 1, d, n =>
    if n ≤ 1 then 0
    else if d * d > n then n
    else if n % d = 0 then
      let res := fastStrip 14 d n
      primeFactorTerm d res.1 + oddSumGo fuel (d + 2) res.2
    else
      oddSumGo fuel (d + 2) n

private lemma prime_of_min_fac {d n : ℕ} (hn : 2 ≤ n)
    (hmin : ∀ p ∈ n.primeFactors, d ≤ p) (hgt : n < d * d) : n.Prime := by
  by_contra hnp
  have hdp : d ≤ n.minFac := hmin n.minFac
    (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmul : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul hdp hdp
  omega

private lemma not_prime_succ_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) : ¬ (d + 1).Prime := by
  intro hp1
  obtain ⟨k, rfl⟩ := hodd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1).mp ⟨k + 1, by ring⟩
  omega

private lemma le_of_mem_primeFactors_odd {d m : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hmin : ∀ p ∈ m.primeFactors, d ≤ p) (hndvd : ¬ d ∣ m) :
    ∀ p ∈ m.primeFactors, d + 2 ≤ p := by
  have hnp_succ : ¬ (d + 1).Prime := not_prime_succ_of_odd hd hodd
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hdp := hmin p hp
  have hne1 : p ≠ d := fun hpeq ↦ hndvd (hpeq ▸ Nat.dvd_of_mem_primeFactors hp)
  have hne2 : p ≠ d + 1 := fun hpeq ↦ hnp_succ (hpeq ▸ hp_prime)
  omega

private lemma oddSumGo_eq :
    ∀ (fuel d n : ℕ), 3 ≤ d → Odd d → (∀ p ∈ n.primeFactors, d ≤ p) →
      n < (d + 2 * fuel) ^ 2 → n < 2 ^ 14 → oddSumGo fuel d n = factorizationSum n
  | 0, d, n, hd, _, hmin, hlt_sq, _ => by
    rw [oddSumGo]
    split_ifs with hn1
    · interval_cases n <;> simp
    · exact (factorizationSum_prime
        (prime_of_min_fac (by omega) hmin
          (by simpa only [mul_zero, add_zero, sq] using hlt_sq))).symm
  | fuel + 1, d, n, hd, hodd, hmin, hlt_sq, hn14 => by
    have hodd2 : Odd (d + 2) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by ring⟩
    rw [oddSumGo]
    split_ifs with hn1 hgt hmod
    · interval_cases n <;> simp
    · exact (factorizationSum_prime (prime_of_min_fac (by omega) hmin hgt)).symm
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd_prime : d.Prime := by
        have hmf : d.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), (Nat.minFac_dvd d).trans hdvd, by omega⟩
        have heq : d.minFac = d := by
          have := hmin d.minFac hmf
          have := Nat.minFac_le (by omega : 0 < d)
          omega
        exact heq ▸ Nat.minFac_prime (by omega)
      have hstrip := fastStrip_spec (by omega : 2 ≤ d) (by omega)
        (hn14.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ d) 14))
      dsimp only at hstrip ⊢
      set res := fastStrip 14 d n
      obtain ⟨hdecomp, hm1, hndvd_m⟩ := hstrip
      have hres_le : res.2 ≤ n := by
        calc
          res.2 = 1 * res.2 := (one_mul _).symm
          _ ≤ d ^ res.1 * res.2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ d (by omega))
          _ = n := hdecomp.symm
      have hm_lt_sq : res.2 < (d + 2 + 2 * fuel) ^ 2 := by
        rw [show d + 2 + 2 * fuel = d + 2 * (fuel + 1) by ring]
        exact hres_le.trans_lt hlt_sq
      have hm_min : ∀ p ∈ res.2.primeFactors, d + 2 ≤ p := by
        refine le_of_mem_primeFactors_odd hd hodd (fun p hp ↦ ?_) hndvd_m
        have hp_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans ⟨d ^ res.1, hdecomp.trans (mul_comm _ _)⟩,
            by omega⟩
        exact hmin p hp_n
      have hcop : Nat.Coprime (d ^ res.1) res.2 :=
        (hd_prime.coprime_iff_not_dvd.mpr hndvd_m).pow_left _
      rw [oddSumGo_eq fuel (d + 2) res.2 (by omega) hodd2 hm_min hm_lt_sq
          (hres_le.trans_lt hn14),
        hdecomp, factorizationSum_mul_of_coprime hcop, factorizationSum_prime_pow hd_prime]
    · exact oddSumGo_eq fuel (d + 2) n (by omega) hodd2
        (le_of_mem_primeFactors_odd hd hodd hmin (fun hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)))
        (by rw [show d + 2 + 2 * fuel = d + 2 * (fuel + 1) by ring]; exact hlt_sq) hn14

private def fastFactorSum (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then
    let res := fastStrip 14 2 n
    primeFactorTerm 2 res.1 + oddSumGo 49 3 res.2
  else
    oddSumGo 49 3 n

private lemma fastFactorSum_eq {n : ℕ} (hn : n < 10201) :
    fastFactorSum n = factorizationSum n := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hn14 : n < 2 ^ 14 := lt_trans hn (by decide : 10201 < 2 ^ 14)
  rw [fastFactorSum]
  split_ifs with hn1 hmod
  · interval_cases n <;> simp
  · have hstrip := fastStrip_spec le_rfl (by omega : 1 ≤ n) hn14
    dsimp only at hstrip ⊢
    set res := fastStrip 14 2 n
    obtain ⟨hdecomp, hm1, hndvd_m⟩ := hstrip
    have hres_le : res.2 ≤ n := by
      calc
        res.2 = 1 * res.2 := (one_mul _).symm
        _ ≤ 2 ^ res.1 * res.2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ 2 (by omega))
        _ = n := hdecomp.symm
    have hm_min : ∀ p ∈ res.2.primeFactors, 3 ≤ p := by
      intro p hp
      have hne2 : p ≠ 2 := fun hpeq ↦ hndvd_m (hpeq ▸ Nat.dvd_of_mem_primeFactors hp)
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    have hcop : Nat.Coprime (2 ^ res.1) res.2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd_m).pow_left _
    rw [oddSumGo_eq 49 3 res.2 le_rfl hodd3 hm_min (hres_le.trans_lt hn) (hres_le.trans_lt hn14),
      hdecomp, factorizationSum_mul_of_coprime hcop, factorizationSum_prime_pow Nat.prime_two]
  · refine oddSumGo_eq 49 3 n le_rfl hodd3 (fun p hp ↦ ?_) hn hn14
    have hne2 : p ≠ 2 := fun hpeq ↦
      hmod (Nat.mod_eq_zero_of_dvd (hpeq ▸ Nat.dvd_of_mem_primeFactors hp))
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega

private def fastIsVP (b n : ℕ) : Bool :=
  decide (2 ≤ b) && (n % b != 0 &&
    (let r := digitReverse b n; n != r && fastFactorSum n == fastFactorSum r))

private lemma fastIsVP_eq_decide {b n : ℕ} (hn : n < 10201) (hr : digitReverse b n < 10201) :
    fastIsVP b n = decide (IsVPalindrome b n) := by
  have hfn : fastFactorSum n = factorizationSum n := fastFactorSum_eq hn
  have hfr : fastFactorSum (digitReverse b n) = factorizationSum (digitReverse b n) :=
    fastFactorSum_eq hr
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, isVPalindrome_iff]
  simp only [fastIsVP, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Nat.dvd_iff_mod_eq_zero, hfn, hfr]

private lemma digitReverse_lt_of_mul_le {b hi m : ℕ} (hb : 2 ≤ b) (hm : m < hi)
    (hprod : b * hi ≤ 10201) : digitReverse b m < 10201 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [digitReverse_zero]; omega
  · calc
      digitReverse b m < b ^ (Nat.digits b m).length := digitReverse_lt_base_pow_length hb
      _ ≤ b * m := Nat.base_pow_length_digits_le b m (by omega) hm0
      _ < b * hi := Nat.mul_lt_mul_of_pos_left hm (by omega)
      _ ≤ 10201 := hprod

private def allNotVPTreeLt (b hi lo : ℕ) : ℕ → Bool
  | 0 => hi ≤ lo || !fastIsVP b lo
  | depth + 1 => allNotVPTreeLt b hi lo depth && allNotVPTreeLt b hi (lo + 2 ^ depth) depth

private lemma allNotVPTreeLt_spec {b hi lo depth : ℕ} (hb : 2 ≤ b) (hprod : b * hi ≤ 10201)
    (h : allNotVPTreeLt b hi lo depth = true) :
    ∀ m, lo ≤ m → m < lo + 2 ^ depth → m < hi → ¬ IsVPalindrome b m := by
  induction depth generalizing lo with
  | zero =>
    intro m h1 h2 hlt
    have hm : m = lo := by omega
    subst hm
    intro hpal
    simp only [allNotVPTreeLt, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with hle | hf
    · omega
    · have heq := fastIsVP_eq_decide (by nlinarith) (digitReverse_lt_of_mul_le hb hlt hprod)
      rw [hf] at heq
      exact decide_eq_false_iff_not.mp heq.symm hpal
  | succ depth ih =>
    intro m h1 h2 hlt
    simp only [allNotVPTreeLt, Bool.and_eq_true] at h
    by_cases hmid : m < lo + 2 ^ depth
    · exact ih h.1 m h1 hmid hlt
    · have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by ring
      exact ih h.2 m (by omega) (by omega) hlt

/-- None of the `377` consecutive integers `199 ≤ n ≤ 575` is a $v$-palindrome in base ten. -/
theorem not_mem_vPalindromes_ten_Icc_199_575 :
    ∀ n ∈ Finset.Icc 199 575, n ∉ vPalindromes 10 := by
  have h1 : allNotVPTreeLt 10 576 199 7 = true := by decide
  have h2 : allNotVPTreeLt 10 576 327 7 = true := by decide
  have h3 : allNotVPTreeLt 10 576 455 7 = true := by decide
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [mem_vPalindromes_iff]
  by_cases hle1 : n < 327
  · exact allNotVPTreeLt_spec (by decide) (by decide) h1 n hn.1 hle1 (by omega)
  · by_cases hle2 : n < 455
    · exact allNotVPTreeLt_spec (by decide) (by decide) h2 n (by omega) hle2 (by omega)
    · exact allNotVPTreeLt_spec (by decide) (by decide) h3 n (by omega) (by omega) (by omega)

private lemma minVPalindrome_eq_of_chunks (k : ℕ) {b n : ℕ} (hb : 2 ≤ b) (hn : IsVPalindrome b n)
    (hhi : n ≤ 128 * k) (hprod : b * n ≤ 10201)
    (hall : ∀ i < k, allNotVPTreeLt b n (128 * i) 7 = true) :
    minVPalindrome b = n := by
  refine minVPalindrome_eq_of_witness hn fun m hm ↦ ?_
  have hlt_k : m / 128 < k := Nat.div_lt_of_lt_mul (by omega)
  have hlo : 128 * (m / 128) ≤ m := Nat.mul_div_le m 128
  exact allNotVPTreeLt_spec hb hprod (hall (m / 128) hlt_k) m hlo (by omega) hm

private lemma minVP_1 {b n d : ℕ} (h : 2 ≤ b ∧ n ≤ 2 ^ d ∧ b * n ≤ 10201)
    (hn : IsVPalindrome b n) (h0 : allNotVPTreeLt b n 0 d = true) :
    minVPalindrome b = n :=
  minVPalindrome_eq_of_witness hn fun m hm ↦
    allNotVPTreeLt_spec h.1 h.2.2 h0 m (Nat.zero_le m) (hm.trans_le (by omega)) hm

private lemma minVP_2 {b n : ℕ} (h : 2 ≤ b ∧ n ≤ 256 ∧ b * n ≤ 10201)
    (hn : IsVPalindrome b n)
    (h0 : allNotVPTreeLt b n 0 7 = true) (h1 : allNotVPTreeLt b n 128 7 = true) :
    minVPalindrome b = n :=
  minVPalindrome_eq_of_chunks 2 h.1 hn h.2.1 h.2.2 (fun i hi ↦ by interval_cases i <;> assumption)

private lemma minVP_3 {b n : ℕ} (h : 2 ≤ b ∧ n ≤ 384 ∧ b * n ≤ 10201)
    (hn : IsVPalindrome b n) (h0 : allNotVPTreeLt b n 0 7 = true)
    (h1 : allNotVPTreeLt b n 128 7 = true) (h2 : allNotVPTreeLt b n 256 7 = true) :
    minVPalindrome b = n :=
  minVPalindrome_eq_of_chunks 3 h.1 hn h.2.1 h.2.2 (fun i hi ↦ by interval_cases i <;> assumption)

private lemma minVPalindrome_eq_581 : minVPalindrome 17 = 581 := by
  have h0 : allNotVPTreeLt 17 581 0 7 = true := by decide
  have h1 : allNotVPTreeLt 17 581 128 7 = true := by decide
  have h2 : allNotVPTreeLt 17 581 256 7 = true := by decide
  have h3 : allNotVPTreeLt 17 581 384 7 = true := by decide
  have h4 : allNotVPTreeLt 17 581 512 7 = true := by decide
  exact minVPalindrome_eq_of_chunks 5 (by decide) (by decide) (by decide) (by decide)
    (fun i hi ↦ by interval_cases i <;> assumption)

private lemma minVPalindrome_eq_731 : minVPalindrome 7 = 731 := by
  have h0 : allNotVPTreeLt 7 731 0 7 = true := by decide
  have h1 : allNotVPTreeLt 7 731 128 7 = true := by decide
  have h2 : allNotVPTreeLt 7 731 256 7 = true := by decide
  have h3 : allNotVPTreeLt 7 731 384 7 = true := by decide
  have h4 : allNotVPTreeLt 7 731 512 7 = true := by decide
  have h5 : allNotVPTreeLt 7 731 640 7 = true := by decide
  exact minVPalindrome_eq_of_chunks 6 (by decide) (by decide) (by decide) (by decide)
    (fun i hi ↦ by interval_cases i <;> assumption)

private lemma minVPalindrome_eq_1280 : minVPalindrome 3 = 1280 := by
  have h0 : allNotVPTreeLt 3 1280 0 7 = true := by decide
  have h1 : allNotVPTreeLt 3 1280 128 7 = true := by decide
  have h2 : allNotVPTreeLt 3 1280 256 7 = true := by decide
  have h3 : allNotVPTreeLt 3 1280 384 7 = true := by decide
  have h4 : allNotVPTreeLt 3 1280 512 7 = true := by decide
  have h5 : allNotVPTreeLt 3 1280 640 7 = true := by decide
  have h6 : allNotVPTreeLt 3 1280 768 7 = true := by decide
  have h7 : allNotVPTreeLt 3 1280 896 7 = true := by decide
  have h8 : allNotVPTreeLt 3 1280 1024 7 = true := by decide
  have h9 : allNotVPTreeLt 3 1280 1152 7 = true := by decide
  exact minVPalindrome_eq_of_chunks 10 (by decide) (by decide) (by decide) (by decide)
    (fun i hi ↦ by interval_cases i <;> assumption)

/-- For every base `2 ≤ b ≤ 19`, the smallest base-`b` $v$-palindrome `minVPalindrome b` and its
big-endian base-`b` digit list `(Nat.digits b (minVPalindrome b)).reverse`. -/
theorem table_one_minVPalindromes :
    (minVPalindrome 2 = 175 ∧ (Nat.digits 2 175).reverse = [1, 0, 1, 0, 1, 1, 1, 1]) ∧
    (minVPalindrome 3 = 1280 ∧ (Nat.digits 3 1280).reverse = [1, 2, 0, 2, 1, 0, 2]) ∧
    (minVPalindrome 4 = 6 ∧ (Nat.digits 4 6).reverse = [1, 2]) ∧
    (minVPalindrome 5 = 288 ∧ (Nat.digits 5 288).reverse = [2, 1, 2, 3]) ∧
    (minVPalindrome 6 = 10 ∧ (Nat.digits 6 10).reverse = [1, 4]) ∧
    (minVPalindrome 7 = 731 ∧ (Nat.digits 7 731).reverse = [2, 0, 6, 3]) ∧
    (minVPalindrome 8 = 14 ∧ (Nat.digits 8 14).reverse = [1, 6]) ∧
    (minVPalindrome 9 = 93 ∧ (Nat.digits 9 93).reverse = [1, 1, 3]) ∧
    (minVPalindrome 10 = 18 ∧ (Nat.digits 10 18).reverse = [1, 8]) ∧
    (minVPalindrome 11 = 135 ∧ (Nat.digits 11 135).reverse = [1, 1, 3]) ∧
    (minVPalindrome 12 = 22 ∧ (Nat.digits 12 22).reverse = [1, 10]) ∧
    (minVPalindrome 13 = 63 ∧ (Nat.digits 13 63).reverse = [4, 11]) ∧
    (minVPalindrome 14 = 26 ∧ (Nat.digits 14 26).reverse = [1, 12]) ∧
    (minVPalindrome 15 = 291 ∧ (Nat.digits 15 291).reverse = [1, 4, 6]) ∧
    (minVPalindrome 16 = 109 ∧ (Nat.digits 16 109).reverse = [6, 13]) ∧
    (minVPalindrome 17 = 581 ∧ (Nat.digits 17 581).reverse = [2, 0, 3]) ∧
    (minVPalindrome 18 = 34 ∧ (Nat.digits 18 34).reverse = [1, 16]) ∧
    (minVPalindrome 19 = 144 ∧ (Nat.digits 19 144).reverse = [7, 11]) := by
  refine ⟨⟨minVP_2 (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVPalindrome_eq_1280, by decide⟩,
    ⟨minVP_1 (d := 3) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_3 (by decide) (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_1 (d := 4) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVPalindrome_eq_731, by decide⟩,
    ⟨minVP_1 (d := 4) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_2 (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_1 (d := 5) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_2 (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_1 (d := 5) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_1 (d := 6) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_1 (d := 5) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_3 (by decide) (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_2 (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVPalindrome_eq_581, by decide⟩,
    ⟨minVP_1 (d := 6) (by decide) (by decide) (by decide), by decide⟩,
    ⟨minVP_2 (by decide) (by decide) (by decide) (by decide), by decide⟩⟩

end Papers.arxiv_2405_05267
