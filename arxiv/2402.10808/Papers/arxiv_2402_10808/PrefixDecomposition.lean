module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Zakharov, "Most integers are not a
   sum of two palindromes", arXiv:2402.10808, https://arxiv.org/abs/2402.10808, DOI:
   https://doi.org/10.1017/S0305004124000276. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Palindrome
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sumset Decomposition and Small-Length Tail Bound for Base-`g` Palindromes

This module formalizes the sumset setup, fixed-length block decomposition, and small-length tail
estimate for sums of two base-`g` palindromes from Dmitrii Zakharov's paper *Most integers are not
a sum of two palindromes* (`arXiv:2402.10808`).

Given a radix `g ≥ 2`, a positive integer is a base-`g` palindrome (`Nat.IsBasePalindrome g a`) if
its canonical base-`g` digit expansion is palindromic (`0` is excluded since canonical positive
expansions forbid leading zeros, and degenerate radices `g < 2` admit no base-`g` palindromes). We
introduce the predicate `Papers.arxiv_2402_10808.IsSumOfTwoBasePalindromes g s` together with its
bounded counting set `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow g X` (as well as the
`2 ≤ g`-guarded `0`-inclusive `Nat.digits`-palindrome variant
`Papers.arxiv_2402_10808.IsSumOfTwoPalindromeDigits` and its unconditional comparison
bound). Restricting to radix powers `X = g ^ k`, we prove the exact union decomposition of
`sumsOfTwoBasePalindromesBelow g (g ^ k)` across ordered digit-length pairs `1 ≤ m ≤ n ≤ k`, split
the resulting sumset cardinality bound at an arbitrary real length threshold `L`, and establish the
small-length tail estimate for `m ≤ k - γ * Real.log k`.

## Main declarations

* `Papers.arxiv_2402_10808.IsSumOfTwoBasePalindromes`,
  `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow`: predicate asserting that `s = p + q` for
  two positive base-`g` palindromes `p, q` (false for `g < 2`), and the `Finset ℕ` of such sums
  strictly below `X` (empty for `g < 2`).
* `Papers.arxiv_2402_10808.IsSumOfTwoPalindromeDigits`,
  `Papers.arxiv_2402_10808.card_filter_isSumOfTwoPalindromeDigits_le`: `2 ≤ g`-guarded
  `0`-inclusive sum-of-two-palindromes variant using `(Nat.digits g ·).Palindrome` directly, bounded
  above for all `g, X` by `#(sumsOfTwoBasePalindromesBelow g X) + #(basePalindromesBelow g X) + 1`.
* `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow_pow_eq_biUnion`,
  `Papers.arxiv_2402_10808.card_sumsOfTwoBasePalindromesBelow_pow_le_sum`: exact decomposition of
  `sumsOfTwoBasePalindromesBelow g (g ^ k)` into `(basePalindromesOfLength g n +
  basePalindromesOfLength g m) ∩ range (g ^ k)` over `1 ≤ m ≤ n ≤ k`, and the resulting upper bound
  by `∑ n ∈ Icc 1 k, ∑ m ∈ Icc 1 n, #(basePalindromesOfLength g n + basePalindromesOfLength g m)`.
* `Papers.arxiv_2402_10808.sum_card_add_basePalindromesOfLength_eq_add`: partition of the double sum
  of sumset cardinalities into the small-length regime `(m : ℝ) ≤ L` and the large-length regime
  `L < (m : ℝ)`.
* `Papers.arxiv_2402_10808.sum_filter_le_card_basePalindromesOfLength_le`: real-threshold prefix
  bound `∑ m ∈ (Icc 1 k).filter (fun m : ℕ ↦ (m : ℝ) ≤ L), (#(basePalindromesOfLength g m) : ℝ) ≤
  2 * (g : ℝ) ^ ((L + 1) / 2)`.
* `Papers.arxiv_2402_10808.sum_small_length_card_add_basePalindromesOfLength_le`,
  `Papers.arxiv_2402_10808.sum_small_length_card_add_basePalindromesOfLength_le_sixteen`,
  `Papers.arxiv_2402_10808.sum_small_length_le_div_rpow_log`: upper bounds on the small-length
  double sum (`m ≤ k - γ * Real.log k`) with sharp factor `4`, paper factor `16`, and power-of-`g`
  ratio form `4 * g * g ^ k / k ^ (γ * Real.log g / 2)`.

## Source correspondence

* `main.tex`, lines 129–158 (`\label{eq1}`, `\label{main}`):
  `IsSumOfTwoBasePalindromes`, `isSumOfTwoBasePalindromes_def`,
  `isSumOfTwoBasePalindromes_iff`, `isSumOfTwoBasePalindromes_iff_exists_le`,
  `instDecidableIsSumOfTwoBasePalindromes`, `not_isSumOfTwoBasePalindromes_of_lt_two`,
  `not_isSumOfTwoBasePalindromes_zero`, `not_isSumOfTwoBasePalindromes_one`,
  `isSumOfTwoBasePalindromes_two`, `sumsOfTwoBasePalindromesBelow`,
  `sumsOfTwoBasePalindromesBelow_def`, `sumsOfTwoBasePalindromesBelow_of_lt_two`,
  `sumsOfTwoBasePalindromesBelow_zero`, `mem_sumsOfTwoBasePalindromesBelow`,
  `sumsOfTwoBasePalindromesBelow_mono`, `card_sumsOfTwoBasePalindromesBelow_mono`,
  `IsSumOfTwoPalindromeDigits`, `isSumOfTwoPalindromeDigits_def`,
  `isSumOfTwoPalindromeDigits_iff`, `isSumOfTwoPalindromeDigits_iff_exists_le`,
  `instDecidableIsSumOfTwoPalindromeDigits`, `not_isSumOfTwoPalindromeDigits_of_lt_two`,
  `isSumOfTwoPalindromeDigits_iff_or`, `filter_isSumOfTwoPalindromeDigits_subset`,
  `card_filter_isSumOfTwoPalindromeDigits_le`, `sumsOfTwoBasePalindromesBelow_two_eight`,
  `card_filter_isSumOfTwoPalindromeDigits_two_eight`.
* `main.tex`, lines 155–161 (`\label{eqsum}`):
  `sumsOfTwoBasePalindromesBelow_pow_eq_biUnion`,
  `card_sumsOfTwoBasePalindromesBelow_pow_le_sum`,
  `sum_card_add_basePalindromesOfLength_eq_add`.
* `main.tex`, lines 162–169 (`\label{eqcrap}`):
  `card_add_basePalindromesOfLength_le_mul`,
  `sum_filter_le_card_basePalindromesOfLength_le`,
  `sum_small_length_card_add_basePalindromesOfLength_le`,
  `sum_small_length_card_add_basePalindromesOfLength_le_sixteen`,
  `rpow_sub_log_eq_pow_mul_div_rpow`,
  `sum_small_length_le_div_rpow_log`.
-/

public section

namespace Papers.arxiv_2402_10808

open Nat Finset
open scoped Pointwise

/-! ### Sums of Two Base-`g` Palindromes and Bounded Counting Finsets -/

/-- A natural number `s` is a sum of two base-`g` palindromes if `s = p + q` for some positive
base-`g` palindromes `p` and `q`. -/
def IsSumOfTwoBasePalindromes (g s : ℕ) : Prop :=
  ∃ p q, IsBasePalindrome g p ∧ IsBasePalindrome g q ∧ p + q = s

/-- Definitional expansion of `Papers.arxiv_2402_10808.IsSumOfTwoBasePalindromes`. -/
theorem isSumOfTwoBasePalindromes_def (g s : ℕ) :
    IsSumOfTwoBasePalindromes g s =
      (∃ p q, IsBasePalindrome g p ∧ IsBasePalindrome g q ∧ p + q = s) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2402_10808.IsSumOfTwoBasePalindromes`. -/
@[grind =]
theorem isSumOfTwoBasePalindromes_iff {g s : ℕ} :
    IsSumOfTwoBasePalindromes g s ↔
      ∃ p q, IsBasePalindrome g p ∧ IsBasePalindrome g q ∧ p + q = s := by
  rfl

/-- Bounded existential characterization of `IsSumOfTwoBasePalindromes g s` restricting the first
summand to `range (s + 1)`. -/
theorem isSumOfTwoBasePalindromes_iff_exists_le {g s : ℕ} :
    IsSumOfTwoBasePalindromes g s ↔
      ∃ p ∈ range (s + 1), IsBasePalindrome g p ∧ IsBasePalindrome g (s - p) := by
  rw [isSumOfTwoBasePalindromes_iff]
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨p, mem_range.mpr (by omega), hp, ?_⟩
    rwa [Nat.add_sub_cancel_left]
  · rintro ⟨p, hp_mem, hp, hq⟩
    have hps : p ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hp_mem)
    exact ⟨p, s - p, hp, hq, Nat.add_sub_of_le hps⟩

/-- Decidability of `Papers.arxiv_2402_10808.IsSumOfTwoBasePalindromes g s` via bounded search
over `range (s + 1)`. -/
instance instDecidableIsSumOfTwoBasePalindromes (g s : ℕ) :
    Decidable (IsSumOfTwoBasePalindromes g s) :=
  decidable_of_iff' _ isSumOfTwoBasePalindromes_iff_exists_le

/-- No natural number is a sum of two base-`g` palindromes in degenerate radices `g < 2`. -/
@[simp, grind .]
theorem not_isSumOfTwoBasePalindromes_of_lt_two {g : ℕ} (hg : g < 2) (s : ℕ) :
    ¬ IsSumOfTwoBasePalindromes g s := by
  rintro ⟨p, _, hp, _, _⟩
  exact not_isBasePalindrome_of_lt_two hg p hp

/-- Zero is never a sum of two positive base-`g` palindromes in any radix `g`. -/
@[simp]
theorem not_isSumOfTwoBasePalindromes_zero (g : ℕ) : ¬ IsSumOfTwoBasePalindromes g 0 := by
  rintro ⟨p, q, hp, _, hpq⟩
  have hp0 := hp.pos
  omega

/-- One is never a sum of two positive base-`g` palindromes in any radix `g`, since every base-`g`
palindrome is at least `1`. -/
@[simp]
theorem not_isSumOfTwoBasePalindromes_one (g : ℕ) : ¬ IsSumOfTwoBasePalindromes g 1 := by
  rintro ⟨p, q, hp, hq, hpq⟩
  have hp0 := hp.pos
  have hq0 := hq.pos
  omega

/-- For `2 ≤ g`, `2 = 1 + 1` is a sum of two base-`g` palindromes. -/
theorem isSumOfTwoBasePalindromes_two {g : ℕ} (hg : 2 ≤ g) : IsSumOfTwoBasePalindromes g 2 := by
  have h1 : IsBasePalindrome g 1 := isBasePalindrome_of_lt hg zero_lt_one (by omega)
  exact ⟨1, 1, h1, h1, rfl⟩

/-- Finite set of natural numbers strictly below `X` that are sums of two positive base-`g`
palindromes (empty when `g < 2` or `X ≤ 2`). -/
def sumsOfTwoBasePalindromesBelow (g X : ℕ) : Finset ℕ :=
  (range X).filter (IsSumOfTwoBasePalindromes g)

/-- Definitional expansion of `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow`. -/
theorem sumsOfTwoBasePalindromesBelow_def (g X : ℕ) :
    sumsOfTwoBasePalindromesBelow g X = (range X).filter (IsSumOfTwoBasePalindromes g) := by
  rfl

/-- `sumsOfTwoBasePalindromesBelow g X` is empty for degenerate radices `g < 2`. -/
@[simp, grind =]
theorem sumsOfTwoBasePalindromesBelow_of_lt_two {g : ℕ} (hg : g < 2) (X : ℕ) :
    sumsOfTwoBasePalindromesBelow g X = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro s hs
  exact not_isSumOfTwoBasePalindromes_of_lt_two hg s
    ((mem_filter.mp hs).2)

/-- `sumsOfTwoBasePalindromesBelow g 0` is empty. -/
@[simp]
theorem sumsOfTwoBasePalindromesBelow_zero (g : ℕ) : sumsOfTwoBasePalindromesBelow g 0 = ∅ := by
  rw [sumsOfTwoBasePalindromesBelow_def, range_zero, filter_empty]

/-- Membership characterization for `Papers.arxiv_2402_10808.sumsOfTwoBasePalindromesBelow g X`. -/
@[simp, grind =]
theorem mem_sumsOfTwoBasePalindromesBelow {g X s : ℕ} :
    s ∈ sumsOfTwoBasePalindromesBelow g X ↔ s < X ∧ IsSumOfTwoBasePalindromes g s := by
  rw [sumsOfTwoBasePalindromesBelow_def, mem_filter, mem_range]

/-- Inclusion monotonicity of `sumsOfTwoBasePalindromesBelow g` in the upper bound `X`. -/
theorem sumsOfTwoBasePalindromesBelow_mono {g X Y : ℕ} (hXY : X ≤ Y) :
    sumsOfTwoBasePalindromesBelow g X ⊆ sumsOfTwoBasePalindromesBelow g Y := by
  intro s hs
  rw [mem_sumsOfTwoBasePalindromesBelow] at hs ⊢
  exact ⟨lt_of_lt_of_le hs.1 hXY, hs.2⟩

/-- Cardinality monotonicity of `sumsOfTwoBasePalindromesBelow g` in the upper bound `X`. -/
theorem card_sumsOfTwoBasePalindromesBelow_mono {g X Y : ℕ} (hXY : X ≤ Y) :
    #(sumsOfTwoBasePalindromesBelow g X) ≤ #(sumsOfTwoBasePalindromesBelow g Y) :=
  card_le_card (sumsOfTwoBasePalindromesBelow_mono hXY)

/-- Zero-inclusive variant asserting that `2 ≤ g` and `s = p + q` for two natural numbers `p, q`
whose `Nat.digits g` lists are palindromes (allowing `p = 0` or `q = 0`, since
`Nat.digits g 0 = []`, and excluding degenerate radices `g < 2`). -/
def IsSumOfTwoPalindromeDigits (g s : ℕ) : Prop :=
  2 ≤ g ∧ ∃ p q, (Nat.digits g p).Palindrome ∧ (Nat.digits g q).Palindrome ∧ p + q = s

/-- Definitional expansion of `Papers.arxiv_2402_10808.IsSumOfTwoPalindromeDigits`. -/
theorem isSumOfTwoPalindromeDigits_def (g s : ℕ) :
    IsSumOfTwoPalindromeDigits g s =
      (2 ≤ g ∧ ∃ p q, (Nat.digits g p).Palindrome ∧ (Nat.digits g q).Palindrome ∧ p + q = s) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2402_10808.IsSumOfTwoPalindromeDigits`. -/
@[grind =]
theorem isSumOfTwoPalindromeDigits_iff {g s : ℕ} :
    IsSumOfTwoPalindromeDigits g s ↔
      2 ≤ g ∧ ∃ p q, (Nat.digits g p).Palindrome ∧ (Nat.digits g q).Palindrome ∧ p + q = s := by
  rfl

/-- Bounded existential characterization of `IsSumOfTwoPalindromeDigits g s` over
`range (s + 1)`. -/
theorem isSumOfTwoPalindromeDigits_iff_exists_le {g s : ℕ} :
    IsSumOfTwoPalindromeDigits g s ↔
      2 ≤ g ∧
        ∃ p ∈ range (s + 1), (Nat.digits g p).Palindrome ∧ (Nat.digits g (s - p)).Palindrome := by
  rw [isSumOfTwoPalindromeDigits_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨p, mem_range.mpr (by omega), hp, ?_⟩
    rwa [Nat.add_sub_cancel_left]
  · rintro ⟨p, hp_mem, hp, hq⟩
    have hps : p ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hp_mem)
    exact ⟨p, s - p, hp, hq, Nat.add_sub_of_le hps⟩

/-- Decidability of `Papers.arxiv_2402_10808.IsSumOfTwoPalindromeDigits g s` via bounded search
over `range (s + 1)`. -/
instance instDecidableIsSumOfTwoPalindromeDigits (g s : ℕ) :
    Decidable (IsSumOfTwoPalindromeDigits g s) :=
  decidable_of_iff' _ isSumOfTwoPalindromeDigits_iff_exists_le

/-- No natural number satisfies `IsSumOfTwoPalindromeDigits g` in degenerate radices `g < 2`. -/
@[simp, grind .]
theorem not_isSumOfTwoPalindromeDigits_of_lt_two {g : ℕ} (hg : g < 2) (s : ℕ) :
    ¬ IsSumOfTwoPalindromeDigits g s := by
  rintro ⟨hg2, _⟩
  omega

/-- For `2 ≤ g`, `IsSumOfTwoPalindromeDigits g s` holds if and only if `s = 0`, `s` is a single
positive base-`g` palindrome (`s = p + 0`), or `s` is a sum of two positive base-`g`
palindromes. -/
theorem isSumOfTwoPalindromeDigits_iff_or {g s : ℕ} (hg : 2 ≤ g) :
    IsSumOfTwoPalindromeDigits g s ↔
      s = 0 ∨ IsBasePalindrome g s ∨ IsSumOfTwoBasePalindromes g s := by
  rw [isSumOfTwoPalindromeDigits_iff]
  have hzero : (Nat.digits g 0).Palindrome := by
    rw [digits_zero]
    exact List.Palindrome.nil
  constructor
  · rintro ⟨_, p, q, hp, hq, rfl⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · rcases Nat.eq_zero_or_pos q with rfl | hq0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (isBasePalindrome_iff.mpr
          ⟨hg, by simpa only [zero_add] using hq0, by simpa only [zero_add] using hq⟩))
    · rcases Nat.eq_zero_or_pos q with rfl | hq0
      · exact Or.inr (Or.inl (isBasePalindrome_iff.mpr
          ⟨hg, by simpa only [add_zero] using hp0, by simpa only [add_zero] using hp⟩))
      · exact Or.inr (Or.inr ⟨p, q, isBasePalindrome_iff.mpr ⟨hg, hp0, hp⟩,
          isBasePalindrome_iff.mpr ⟨hg, hq0, hq⟩, rfl⟩)
  · rintro (rfl | hs | ⟨p, q, hp, hq, rfl⟩)
    · exact ⟨hg, 0, 0, hzero, hzero, rfl⟩
    · exact ⟨hg, s, 0, hs.palindrome_digits, hzero, Nat.add_zero s⟩
    · exact ⟨hg, p, q, hp.palindrome_digits, hq.palindrome_digits, rfl⟩

/-- Every `s < X` satisfying `IsSumOfTwoPalindromeDigits g s` is either `0`, an element of
`sumsOfTwoBasePalindromesBelow g X`, or an element of `basePalindromesBelow g X`. -/
theorem filter_isSumOfTwoPalindromeDigits_subset (g X : ℕ) :
    (range X).filter (IsSumOfTwoPalindromeDigits g) ⊆
      insert 0 (sumsOfTwoBasePalindromesBelow g X ∪ basePalindromesBelow g X) := by
  intro s hs
  by_cases hg : 2 ≤ g
  · rw [mem_filter, mem_range, isSumOfTwoPalindromeDigits_iff_or hg] at hs
    obtain ⟨hsX, rfl | hs_pal | hs_sum⟩ := hs
    · exact mem_insert_self 0 _
    · exact mem_insert_of_mem (mem_union_right _ (mem_basePalindromesBelow.mpr ⟨hsX, hs_pal⟩))
    · exact mem_insert_of_mem
        (mem_union_left _ (mem_sumsOfTwoBasePalindromesBelow.mpr ⟨hsX, hs_sum⟩))
  · exact absurd (mem_filter.mp hs).2
      (not_isSumOfTwoPalindromeDigits_of_lt_two (Nat.lt_of_not_ge hg) s)

/-- Including `0` as a palindrome increases the count of two-palindrome sums strictly below `X` by
at most `#(basePalindromesBelow g X) + 1`. -/
theorem card_filter_isSumOfTwoPalindromeDigits_le (g X : ℕ) :
    #((range X).filter (IsSumOfTwoPalindromeDigits g)) ≤
      #(sumsOfTwoBasePalindromesBelow g X) + #(basePalindromesBelow g X) + 1 := by
  calc
    #((range X).filter (IsSumOfTwoPalindromeDigits g))
        ≤ #(insert 0 (sumsOfTwoBasePalindromesBelow g X ∪ basePalindromesBelow g X)) :=
      card_le_card (filter_isSumOfTwoPalindromeDigits_subset g X)
    _ ≤ #(sumsOfTwoBasePalindromesBelow g X ∪ basePalindromesBelow g X) + 1 := card_insert_le _ _
    _ ≤ #(sumsOfTwoBasePalindromesBelow g X) + #(basePalindromesBelow g X) + 1 :=
      Nat.add_le_add_right (card_union_le _ _) 1

/-- In base `2`, the sums of two positive base-`2` palindromes strictly below `8` are precisely
`{2, 4, 6}` (since every positive base-`2` palindrome is odd). -/
theorem sumsOfTwoBasePalindromesBelow_two_eight :
    sumsOfTwoBasePalindromesBelow 2 8 = {2, 4, 6} := by
  decide

/-- At `(g, X) = (2, 8)`, all `8` integers in `range 8` satisfy `IsSumOfTwoPalindromeDigits 2`,
attaining `card_filter_isSumOfTwoPalindromeDigits_le` (`8 = 3 + 4 + 1`) with equality. -/
theorem card_filter_isSumOfTwoPalindromeDigits_two_eight :
    #((range 8).filter (IsSumOfTwoPalindromeDigits 2)) = 8 := by
  decide

/-! ### Exact Power-of-`g` Sumset Decomposition and Length Splitting -/

private lemma mem_biUnion_ordered_lengths {g k a b : ℕ} (hg : 2 ≤ g) (ha : IsBasePalindrome g a)
    (hb : IsBasePalindrome g b) (hba : b ≤ a) (hab : a + b < g ^ k) :
    a + b ∈ (Icc 1 k).biUnion fun n ↦
      (Icc 1 n).biUnion fun m ↦
        (basePalindromesOfLength g n + basePalindromesOfLength g m) ∩ range (g ^ k) := by
  set n := (Nat.digits g a).length
  set m := (Nat.digits g b).length
  have hn1 : 1 ≤ n := List.length_pos_iff.mpr (digits_ne_nil_iff_ne_zero.mpr ha.pos.ne')
  have hm1 : 1 ≤ m := List.length_pos_iff.mpr (digits_ne_nil_iff_ne_zero.mpr hb.pos.ne')
  have hnk : n ≤ k := (digits_length_le_iff hg a).mpr (by omega)
  have ha_lt_n : a < g ^ n := (digits_length_le_iff hg a).mp le_rfl
  have hmn : m ≤ n := (digits_length_le_iff hg b).mpr (lt_of_le_of_lt hba ha_lt_n)
  have ha_mem : a ∈ basePalindromesOfLength g n :=
    (mem_basePalindromesOfLength_iff_isBasePalindrome hg hn1).mpr ⟨ha, rfl⟩
  have hb_mem : b ∈ basePalindromesOfLength g m :=
    (mem_basePalindromesOfLength_iff_isBasePalindrome hg hm1).mpr ⟨hb, rfl⟩
  rw [mem_biUnion]
  refine ⟨n, mem_Icc.mpr ⟨hn1, hnk⟩, ?_⟩
  rw [mem_biUnion]
  exact ⟨m, mem_Icc.mpr ⟨hm1, hmn⟩,
    mem_inter.mpr ⟨add_mem_add ha_mem hb_mem, mem_range.mpr hab⟩⟩

/-- For `2 ≤ g` and any `k : ℕ`, the set of sums of two base-`g` palindromes strictly below `g ^ k`
decomposes as the union over `1 ≤ m ≤ n ≤ k` of
`(basePalindromesOfLength g n + basePalindromesOfLength g m) ∩ range (g ^ k)`. -/
theorem sumsOfTwoBasePalindromesBelow_pow_eq_biUnion {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    sumsOfTwoBasePalindromesBelow g (g ^ k) =
      (Icc 1 k).biUnion fun n ↦
        (Icc 1 n).biUnion fun m ↦
          (basePalindromesOfLength g n + basePalindromesOfLength g m) ∩ range (g ^ k) := by
  ext s
  rw [mem_sumsOfTwoBasePalindromesBelow]
  constructor
  · rintro ⟨hs_lt, p, q, hp, hq, rfl⟩
    rcases le_total q p with hqp | hpq
    · exact mem_biUnion_ordered_lengths hg hp hq hqp hs_lt
    · rw [Nat.add_comm] at hs_lt ⊢
      exact mem_biUnion_ordered_lengths hg hq hp hpq hs_lt
  · intro hs
    rw [mem_biUnion] at hs
    obtain ⟨n, hn, hs⟩ := hs
    rw [mem_biUnion] at hs
    obtain ⟨m, hm, hs⟩ := hs
    obtain ⟨hs_add, hs_lt⟩ := mem_inter.mp hs
    obtain ⟨hn1, _⟩ := mem_Icc.mp hn
    obtain ⟨hm1, _⟩ := mem_Icc.mp hm
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hs_add
    have hp_pal := ((mem_basePalindromesOfLength_iff_isBasePalindrome hg hn1).mp hp).1
    have hq_pal := ((mem_basePalindromesOfLength_iff_isBasePalindrome hg hm1).mp hq).1
    exact ⟨mem_range.mp hs_lt, p, q, hp_pal, hq_pal, rfl⟩

/-- For `2 ≤ g` and any `k : ℕ`, `#(sumsOfTwoBasePalindromesBelow g (g ^ k))` is bounded above by
the double sum of `#(basePalindromesOfLength g n + basePalindromesOfLength g m)` over ordered
digit lengths `1 ≤ m ≤ n ≤ k`. -/
theorem card_sumsOfTwoBasePalindromesBelow_pow_le_sum {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    #(sumsOfTwoBasePalindromesBelow g (g ^ k)) ≤
      ∑ n ∈ Icc 1 k, ∑ m ∈ Icc 1 n,
        #(basePalindromesOfLength g n + basePalindromesOfLength g m) := by
  rw [sumsOfTwoBasePalindromesBelow_pow_eq_biUnion hg k]
  refine card_biUnion_le.trans (sum_le_sum fun n _ ↦ ?_)
  refine card_biUnion_le.trans (sum_le_sum fun m _ ↦ ?_)
  exact card_le_card inter_subset_left

/-- Partition of the double sum of fixed-length palindrome sumset cardinalities into the
small-length range `(m : ℝ) ≤ L` and the large-length range `L < (m : ℝ)`. -/
theorem sum_card_add_basePalindromesOfLength_eq_add {g k : ℕ} (L : ℝ) :
    (∑ n ∈ Icc 1 k, ∑ m ∈ Icc 1 n,
        (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) =
      (∑ n ∈ Icc 1 k, ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ L),
        (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) +
      (∑ n ∈ Icc 1 k, ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ L < (m : ℝ)),
        (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  have hnot :
      (Icc 1 n).filter (fun m : ℕ ↦ L < (m : ℝ)) =
        (Icc 1 n).filter (fun m : ℕ ↦ ¬ (m : ℝ) ≤ L) :=
    filter_congr fun m _ ↦ not_le.symm
  rw [hnot, sum_filter_add_sum_filter_not]

/-! ### Small-`m` Sumset Tail Bound -/

/-- Trivial product upper bound on the cardinality of a sumset of fixed-length base-`g` palindrome
sets. -/
theorem card_add_basePalindromesOfLength_le_mul (g n m : ℕ) :
    #(basePalindromesOfLength g n + basePalindromesOfLength g m) ≤
      #(basePalindromesOfLength g n) * #(basePalindromesOfLength g m) :=
  card_add_le

/-- For `2 ≤ g`, summing `#(basePalindromesOfLength g m)` over lengths `m ∈ Icc 1 k` satisfying
`(m : ℝ) ≤ L` is at most `2 * (g : ℝ) ^ ((L + 1) / 2)`. -/
theorem sum_filter_le_card_basePalindromesOfLength_le {g k : ℕ} (hg : 2 ≤ g) {L : ℝ} :
    (∑ m ∈ (Icc 1 k).filter (fun m : ℕ ↦ (m : ℝ) ≤ L), (#(basePalindromesOfLength g m) : ℝ)) ≤
      2 * (g : ℝ) ^ ((L + 1) / 2) := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  by_cases hL : L < 1
  · have hemp : (Icc 1 k).filter (fun m : ℕ ↦ (m : ℝ) ≤ L) = ∅ := by
      rw [filter_eq_empty_iff]
      intro m hm hle
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      linarith
    rw [hemp, sum_empty]
    positivity
  · have hL0 : 0 ≤ L := by linarith
    set M := ⌊L⌋₊
    have hsub : (Icc 1 k).filter (fun m : ℕ ↦ (m : ℝ) ≤ L) ⊆ Icc 1 M := by
      intro m hm
      obtain ⟨hmIcc, hmL⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨(mem_Icc.mp hmIcc).1, Nat.le_floor hmL⟩
    have hsum_nat :
        (∑ m ∈ Icc 1 M, (#(basePalindromesOfLength g m) : ℝ)) ≤
          2 * (g : ℝ) ^ (((M + 1) / 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast sum_Icc_card_basePalindromesOfLength_le (b := g) (M := M) hg
    have hM_div : (((M + 1) / 2 : ℕ) : ℝ) * 2 ≤ (M : ℝ) + 1 := by
      exact_mod_cast Nat.div_mul_le_self (M + 1) 2
    have hML : (M : ℝ) ≤ L := Nat.floor_le hL0
    have hexp : (((M + 1) / 2 : ℕ) : ℝ) ≤ (L + 1) / 2 := by linarith
    calc
      (∑ m ∈ (Icc 1 k).filter (fun m : ℕ ↦ (m : ℝ) ≤ L), (#(basePalindromesOfLength g m) : ℝ))
          ≤ ∑ m ∈ Icc 1 M, (#(basePalindromesOfLength g m) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ 2 * (g : ℝ) ^ (((M + 1) / 2 : ℕ) : ℝ) := hsum_nat
      _ ≤ 2 * (g : ℝ) ^ ((L + 1) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hg1 hexp) (by positivity)

/-- Small-length tail bound for fixed-length base-`g` palindrome sumsets (`2 ≤ g`): summing
`#(basePalindromesOfLength g n + basePalindromesOfLength g m)` over `1 ≤ m ≤ n ≤ k` with
`m ≤ k - γ * Real.log k` is at most `4 * g ^ (k + 1 - γ * Real.log k / 2)`. -/
theorem sum_small_length_card_add_basePalindromesOfLength_le {g k : ℕ} (hg : 2 ≤ g) (γ : ℝ) :
    (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ (k : ℝ) - γ * Real.log (k : ℝ)),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) ≤
      4 * (g : ℝ) ^ ((k : ℝ) + 1 - γ * Real.log (k : ℝ) / 2) := by
  set L : ℝ := (k : ℝ) - γ * Real.log (k : ℝ)
  have hg0 : 0 < (g : ℝ) := by positivity
  have hinner : ∀ n ∈ Icc 1 k,
      (∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ L),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) ≤
        (#(basePalindromesOfLength g n) : ℝ) * (2 * (g : ℝ) ^ ((L + 1) / 2)) := by
    intro n _
    calc
      (∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ L),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ))
          ≤ ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ L),
              (#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g m) : ℝ) := by
            refine sum_le_sum fun m _ ↦ ?_
            exact_mod_cast card_add_basePalindromesOfLength_le_mul g n m
      _ = (#(basePalindromesOfLength g n) : ℝ) *
            ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ L),
              (#(basePalindromesOfLength g m) : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (#(basePalindromesOfLength g n) : ℝ) * (2 * (g : ℝ) ^ ((L + 1) / 2)) :=
            mul_le_mul_of_nonneg_left
              (sum_filter_le_card_basePalindromesOfLength_le hg) (Nat.cast_nonneg _)
  have houter :
      (∑ n ∈ Icc 1 k, (#(basePalindromesOfLength g n) : ℝ)) ≤
        2 * (g : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    have hfilt : (Icc 1 k).filter (fun n : ℕ ↦ (n : ℝ) ≤ (k : ℝ)) = Icc 1 k :=
      filter_eq_self.mpr fun n hn ↦ by exact_mod_cast (mem_Icc.mp hn).2
    rw [← hfilt]
    exact sum_filter_le_card_basePalindromesOfLength_le hg
  calc
    (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ L),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ))
        ≤ ∑ n ∈ Icc 1 k,
            (#(basePalindromesOfLength g n) : ℝ) * (2 * (g : ℝ) ^ ((L + 1) / 2)) :=
      sum_le_sum hinner
    _ = (∑ n ∈ Icc 1 k, (#(basePalindromesOfLength g n) : ℝ)) *
          (2 * (g : ℝ) ^ ((L + 1) / 2)) := (sum_mul _ _ _).symm
    _ ≤ (2 * (g : ℝ) ^ (((k : ℝ) + 1) / 2)) * (2 * (g : ℝ) ^ ((L + 1) / 2)) :=
      mul_le_mul_of_nonneg_right houter (by positivity)
    _ = 4 * ((g : ℝ) ^ (((k : ℝ) + 1) / 2) * (g : ℝ) ^ ((L + 1) / 2)) := by ring
    _ = 4 * (g : ℝ) ^ (((k : ℝ) + 1) / 2 + (L + 1) / 2) := by rw [← Real.rpow_add hg0]
    _ = 4 * (g : ℝ) ^ ((k : ℝ) + 1 - γ * Real.log (k : ℝ) / 2) := by
      congr 2
      dsimp only [L]
      ring

/-- Small-length tail bound for fixed-length base-`g` palindrome sumsets with the paper's constant
factor `16` (`2 ≤ g`). -/
theorem sum_small_length_card_add_basePalindromesOfLength_le_sixteen {g k : ℕ} (hg : 2 ≤ g)
    (γ : ℝ) :
    (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ (k : ℝ) - γ * Real.log (k : ℝ)),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) ≤
      16 * (g : ℝ) ^ ((k : ℝ) + 1 - γ * Real.log (k : ℝ) / 2) := by
  have hpos : 0 < (g : ℝ) ^ ((k : ℝ) + 1 - γ * Real.log (k : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  linarith [sum_small_length_card_add_basePalindromesOfLength_le (k := k) hg γ]

/-- For `2 ≤ g` and `1 ≤ k`, rewriting `g ^ (k + 1 - γ * Real.log k / 2)` as the ratio
`g * g ^ k / k ^ (γ * Real.log g / 2)`. -/
theorem rpow_sub_log_eq_pow_mul_div_rpow {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) (γ : ℝ) :
    (g : ℝ) ^ ((k : ℝ) + 1 - γ * Real.log (k : ℝ) / 2) =
      (g : ℝ) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ (γ * Real.log (g : ℝ) / 2) := by
  have hg0 : 0 < (g : ℝ) := by positivity
  have hk0 : 0 < (k : ℝ) := by positivity
  have hnum : (g : ℝ) ^ ((k : ℝ) + 1) = (g : ℝ) * ((g ^ k : ℕ) : ℝ) := by
    rw [Real.rpow_add hg0, Real.rpow_natCast, Real.rpow_one, Nat.cast_pow, mul_comm]
  have hden :
      (g : ℝ) ^ (γ * Real.log (k : ℝ) / 2) = (k : ℝ) ^ (γ * Real.log (g : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hg0, Real.rpow_def_of_pos hk0]
    congr 1
    ring
  rw [Real.rpow_sub hg0, hnum, hden]

/-- Combined small-length tail bound in power-of-`g` ratio form (`2 ≤ g`, `1 ≤ k`): summing
`#(basePalindromesOfLength g n + basePalindromesOfLength g m)` over `1 ≤ m ≤ n ≤ k` with
`m ≤ k - γ * Real.log k` is at most `4 * g * g ^ k / k ^ (γ * Real.log g / 2)`. -/
theorem sum_small_length_le_div_rpow_log {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) (γ : ℝ) :
    (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ (k : ℝ) - γ * Real.log (k : ℝ)),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ)) ≤
      4 * (g : ℝ) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ (γ * Real.log (g : ℝ) / 2) := by
  calc
    (∑ n ∈ Icc 1 k,
        ∑ m ∈ (Icc 1 n).filter (fun m : ℕ ↦ (m : ℝ) ≤ (k : ℝ) - γ * Real.log (k : ℝ)),
          (#(basePalindromesOfLength g n + basePalindromesOfLength g m) : ℝ))
        ≤ 4 * (g : ℝ) ^ ((k : ℝ) + 1 - γ * Real.log (k : ℝ) / 2) :=
      sum_small_length_card_add_basePalindromesOfLength_le hg γ
    _ = 4 * ((g : ℝ) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ (γ * Real.log (g : ℝ) / 2)) := by
      rw [rpow_sub_log_eq_pow_mul_div_rpow hg hk γ]
    _ = 4 * (g : ℝ) * ((g ^ k : ℕ) : ℝ) / (k : ℝ) ^ (γ * Real.log (g : ℝ) / 2) := by
      ring

end Papers.arxiv_2402_10808
end
