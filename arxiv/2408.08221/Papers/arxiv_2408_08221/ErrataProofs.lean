module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, Andrey Kupavskii,
   "Intersection Problems and a Correlation Inequality for Integer Sequences", arXiv:2408.08221,
   https://arxiv.org/abs/2408.08221, DOI: https://doi.org/10.1137/24m168550x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SequenceIntersection
public import Papers.arxiv_2408_08221.WeightedGeneral

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3 and 4 Errata Counterexamples for `arXiv:2408.08221`

This module provides compiling, genuine-carrier counterexamples documenting the statement
discrepancies in Sections 3 and 4 of Peter Frankl and Andrey Kupavskii (*Intersection Problems
and a Correlation Inequality for Integer Sequences*, `arXiv:2408.08221`, CC BY 4.0). All results
are proved under standard Lean axioms.

1. **`exists_counterexample_thmmain2_unclamped_ceil`**: at `s = 3`, `n = 6`, `t = ![3, 1, 1]`,
   every literal hypothesis of the Section 4 weighted product theorem holds—including the
   unclamped ceiling sum `∑ i, (t i + 2 * ⌈(t i - s + 1) / (s - 2)⌉) = 3 ≤ 6` and the
   parenthetical linear bound `∑ i, t i = 5 ≤ ((s - 2) / s) n + s = 5`—yet the product
   formula `pMax 6 3 t = ∏ i, weightedTInterMax 6 (t i) (1 / 3)` fails (`3 ^ 6 * ∏ = 11 / 3 ∉ ℕ`).
2. **`exists_counterexample_thmmain2_parenthetical_large_t`**: at `s = 5`, `n = 34`,
   `t = fun _ ↦ 5`, all `t i ≥ s` and `∑ i, t i = 25 ≤ ((5 - 2) / 5) * 34 + 5 = 25.4`, yet both
   the clamped shift sum and the unclamped ceiling sum equal `35 > 34`.
3. **`exists_counterexample_lFamily_chernoff`**: at `s = 3`, `n = 101`, `t = 1`, `X = univ`,
   `ε = 33 / 50`, `X.card % 2 = t % 2`, `((1 / s) + ε) n < X.card`, and `lFamily` is
   `(1, 0, 0)`-intersecting, yet `exp (-2 ε^2 n / s^2) < #(lFamily ...) / 3 ^ 101`.
4. **`exists_counterexample_kFamily_nonempty_inter`**: for all `n ≥ 1`, `t₁ ≥ 1`, and `t₂ ≥ 1`,
   choosing `X₁ = X₂ = Finset.univ` on `Fin n` satisfies `(X₁ ∩ X₂).Nonempty`, `#X₁ = n`, and
   `#X₂ = n`, yet `Finset.franklBinaryFamily X₁ X₂ t₁ t₂ = ∅` (density `0`, showing that the
   Section 3 binary construction requires `X₁ ∩ X₂ = ∅`, i.e., `Disjoint X₁ X₂`).

## Main declarations

- `Papers.arxiv_2408_08221.exists_counterexample_thmmain2_unclamped_ceil`
- `Papers.arxiv_2408_08221.exists_counterexample_thmmain2_parenthetical_large_t`
- `Papers.arxiv_2408_08221.exists_counterexample_lFamily_chernoff`
- `Papers.arxiv_2408_08221.exists_counterexample_kFamily_nonempty_inter`

## Source correspondence

From `main.tex` and `README.md#formalization-notes`:

- Lines 198–200 (Section 3 binary construction `𝓚(X₁, X₂, t⃗)` with `X₁ ∩ X₂ ≠ ∅`):
  `exists_counterexample_kFamily_nonempty_inter`.
- Line 220 (Section 4 Chernoff bound for `ℒ(X)`): `exists_counterexample_lFamily_chernoff`.
- Lines 252–255 (Section 4 `\label{thmmain2}` unclamped ceiling sum and parenthetical linear
  hypothesis): `exists_counterexample_thmmain2_unclamped_ceil`,
  `exists_counterexample_thmmain2_parenthetical_large_t`.

## Formalization Notes

This module formalizes counterexamples documenting the statement discrepancies recorded in
`README.md#formalization-notes`:

- Section 3 (`main.tex` lines 198–200): printing `X₁ ∩ X₂ ≠ ∅` instead of `X₁ ∩ X₂ = ∅`
  (`Disjoint X₁ X₂`) allows `X₁ = X₂ = [n]`, for which `𝓚(X₁, X₂, t⃗)` is empty for all
  `n, t₁, t₂ ≥ 1` (`exists_counterexample_kFamily_nonempty_inter`).
- Section 4 (`main.tex` line 220): `|X| > (1 / s + ε) n` with `ε > 0` and `|X| ≡ t (mod 2)`
  does not unconditionally imply `|ℒ(X)| / s^n ≤ exp (-2 ε^2 n / s^2)` without a variance
  bound on `ε` (`exists_counterexample_lFamily_chernoff`).
- Section 4 (`main.tex` lines 252–255): omitting `max 0` in the shift
  ceiling `⌈(t_i - s + 1) / (s - 2)⌉` allows negative terms for `t_i < s - 1` to cancel
  positive shifts, and the `+ s` slack in `∑ t_i ≤ ((s - 2) / s) n + s` exceeds `n` even when
  all `t_i ≥ s` (`exists_counterexample_thmmain2_unclamped_ceil`,
  `exists_counterexample_thmmain2_parenthetical_large_t`).
-/

@[expose] public section

namespace Papers.arxiv_2408_08221

open Finset

/-! ### 1. Counterexample to unclamped ceiling in the general weighted theorem -/

section UnclampedCeilCounterexample

private lemma akShiftIdx_three_three : akShiftIdx 3 3 = 1 := by
  rw [akShiftIdx_def]
  decide

private lemma akShiftIdx_three_one : akShiftIdx 3 1 = 0 :=
  akShiftIdx_of_le (Or.inr (by omega))

private lemma weightedTInterMax_six_three :
    weightedTInterMax 6 3 (1 / (3 : ℝ)) = 11 / 243 := by
  have hle : 3 + 2 * akShiftIdx 3 3 ≤ 6 := by rw [akShiftIdx_three_three]; omega
  have hwt := Finset.weightedTInterMax_inv_nat_eq_akMeasure (n := 6) (t := 3) (by omega) hle
  norm_num at hwt
  rw [hwt, akShiftIdx_three_three, akMeasure_eq_sum_choose]
  have hIcc : Icc (3 + 1) (3 + 2 * 1) = {4, 5} := by decide
  rw [hIcc, sum_pair (by decide)]
  norm_num [Nat.choose]

private lemma weightedTInterMax_six_one :
    weightedTInterMax 6 1 (1 / (3 : ℝ)) = 1 / 3 := by
  have hle : 1 + 2 * akShiftIdx 3 1 ≤ 6 := by rw [akShiftIdx_three_one]; omega
  have hwt := Finset.weightedTInterMax_inv_nat_eq_akMeasure (n := 6) (t := 1) (by omega) hle
  norm_num at hwt
  exact hwt

private lemma prod_weightedTInterMax_six_three :
    ∏ i : Fin 3, weightedTInterMax 6 ((![3, 1, 1] : Fin 3 → ℕ) i) (1 / (3 : ℝ)) = 11 / 2187 := by
  have h0 : (![3, 1, 1] : Fin 3 → ℕ) 0 = 3 := rfl
  have h1 : (![3, 1, 1] : Fin 3 → ℕ) 1 = 1 := rfl
  have h2 : (![3, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  rw [Fin.prod_univ_three, h0, h1, h2, weightedTInterMax_six_three, weightedTInterMax_six_one]
  norm_num

private lemma unclamped_ceil_sum_six_three :
    (∑ i : Fin 3, (((![3, 1, 1] : Fin 3 → ℕ) i : ℤ) +
      2 * ⌈(((((![3, 1, 1] : Fin 3 → ℕ) i : ℕ) : ℝ) - (3 : ℕ) + 1) / ((3 : ℕ) - 2))⌉)) = 3 := by
  rw [Fin.sum_univ_three]
  have h0 : (![3, 1, 1] : Fin 3 → ℕ) 0 = 3 := rfl
  have h1 : (![3, 1, 1] : Fin 3 → ℕ) 1 = 1 := rfl
  have h2 : (![3, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  rw [h0, h1, h2]
  have hc3 : ⌈((3 : ℝ) - 3 + 1) / (3 - 2)⌉ = 1 := by
    rw [show ((3 : ℝ) - 3 + 1) / (3 - 2) = ((1 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
  have hc1 : ⌈((1 : ℝ) - 3 + 1) / (3 - 2)⌉ = -1 := by
    rw [show ((1 : ℝ) - 3 + 1) / (3 - 2) = ((-1 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
  push_cast
  rw [hc3, hc1]
  norm_num

private lemma clamped_shift_sum_six_three :
    ∑ i : Fin 3, ((![3, 1, 1] : Fin 3 → ℕ) i + 2 * akShiftIdx 3 ((![3, 1, 1] : Fin 3 → ℕ) i)) =
      7 := by
  have h0 : (![3, 1, 1] : Fin 3 → ℕ) 0 = 3 := rfl
  have h1 : (![3, 1, 1] : Fin 3 → ℕ) 1 = 1 := rfl
  have h2 : (![3, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  rw [Fin.sum_univ_three, h0, h1, h2, akShiftIdx_three_three, akShiftIdx_three_one]

private lemma one_le_maxTupleTInterCard_six_three :
    1 ≤ maxTupleTInterCard 6 3 ![3, 1, 1] := by
  let y₀ : Fin 6 → Fin 3 := ![0, 0, 0, 1, 2, 0]
  have hcoord : ∀ a : Fin 3, coordLetterSet y₀ a = Finset.univ.filter fun j ↦ y₀ j = a :=
    fun a ↦ by ext j; simp
  have hwt : IsWordTIntersecting (![3, 1, 1] : Fin 3 → ℕ)
      (({y₀} : Finset (Fin 6 → Fin 3)) : Set (Fin 6 → Fin 3)) := by
    rw [isWordTIntersecting_iff]
    intro y hy z hz a
    simp only [mem_coe, mem_singleton] at hy hz
    subst hy hz
    rw [hcoord a, inter_self]
    fin_cases a <;> decide
  simpa using card_le_maxTupleTInterCard hwt

private lemma card_div_pow_ne_prod_six_three (k : ℕ) :
    (k : ℝ) / (3 : ℝ) ^ 6 ≠ 11 / 2187 := by
  intro hEq
  have hmul : (3 : ℝ) * (k : ℝ) = 11 := by
    have h2187 : (2187 : ℝ) = 3 * (3 : ℝ) ^ 6 := by norm_num
    have hpow : (3 : ℝ) ^ 6 ≠ 0 := by positivity
    calc (3 : ℝ) * (k : ℝ)
        = (3 : ℝ) * (3 : ℝ) ^ 6 * ((k : ℝ) / (3 : ℝ) ^ 6) := by field_simp [hpow]
      _ = 2187 * (11 / 2187) := by rw [← h2187, hEq]
      _ = 11 := by norm_num
  have hnat : 3 * k = 11 := by exact_mod_cast hmul
  omega

/-- Concrete genuine-carrier counterexample showing that the literal unclamped ceiling
condition `∑ i, (t_i + 2 * ⌈(t_i - s + 1) / (s - 2)⌉) ≤ n` (as well as the parenthetical
linear condition `∑ i, t_i ≤ ((s - 2) / s) n + s`) does not imply
`pMax n s t = ∏ i, weightedTInterMax n (t i) (1 / s)`: at `s = 3, n = 6, t = ![3, 1, 1]`,
every hypothesis holds (and `𝒢` is nonempty), yet the RHS equals `11 / 3 ^ 7` while the LHS
is a multiple of `1 / 3 ^ 6`. Meanwhile, the clamped sum `∑ i, (t i + 2 * akShiftIdx 3 (t i))`
equals `7 > 6`. -/
theorem exists_counterexample_thmmain2_unclamped_ceil :
    ∃ s n : ℕ, ∃ t : Fin s → ℕ, ∃ 𝒢 : Finset (Fin n → Fin s),
      3 ≤ s ∧ s ≤ n ∧
      IsWordTIntersecting t (𝒢 : Set (Fin n → Fin s)) ∧
      #𝒢 = maxTupleTInterCard n s t ∧
      𝒢.Nonempty ∧
      (∑ i : Fin s, ((t i : ℤ) + 2 * ⌈((t i : ℝ) - s + 1) / (s - 2)⌉)) ≤ n ∧
      n < ∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) ∧
      (∑ i : Fin s, (t i : ℝ)) ≤ ((s : ℝ) - 2) / (s : ℝ) * n + s ∧
      (#𝒢 : ℝ) / (s : ℝ) ^ n ≠ ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) ∧
      pMax n s t ≠ ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) := by
  let t : Fin 3 → ℕ := ![3, 1, 1]
  obtain ⟨𝒢, h𝒢t, h𝒢max⟩ := exists_maxTupleTInterCard 6 3 t
  have h𝒢ne : 𝒢.Nonempty := by
    rw [← card_pos, h𝒢max]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one one_le_maxTupleTInterCard_six_three
  have hlin : (∑ i : Fin 3, (t i : ℝ)) ≤ ((3 : ℝ) - 2) / (3 : ℝ) * (6 : ℕ) + (3 : ℕ) := by
    rw [Fin.sum_univ_three]
    norm_num [t]
  have hceil : (∑ i : Fin 3, ((t i : ℤ) + 2 * ⌈((t i : ℝ) - (3 : ℕ) + 1) / ((3 : ℕ) - 2)⌉)) ≤
      (6 : ℕ) := by
    rw [unclamped_ceil_sum_six_three]
    norm_num
  have hclamp : 6 < ∑ i : Fin 3, (t i + 2 * akShiftIdx 3 (t i)) := by
    rw [clamped_shift_sum_six_three]
    omega
  have hne_G : (#𝒢 : ℝ) / (3 : ℝ) ^ 6 ≠ ∏ i : Fin 3, weightedTInterMax 6 (t i) (1 / (3 : ℝ)) := by
    rw [prod_weightedTInterMax_six_three]
    exact card_div_pow_ne_prod_six_three #𝒢
  have hne_p : pMax 6 3 t ≠ ∏ i : Fin 3, weightedTInterMax 6 (t i) (1 / (3 : ℝ)) := by
    rw [pMax_def, prod_weightedTInterMax_six_three]
    exact card_div_pow_ne_prod_six_three (maxTupleTInterCard 6 3 t)
  exact ⟨3, 6, t, 𝒢, by omega, by omega, h𝒢t, h𝒢max, h𝒢ne, hceil, hclamp, hlin, hne_G, hne_p⟩

end UnclampedCeilCounterexample

/-! ### 2. Counterexample to the parenthetical linear condition for large `t` -/

section ParentheticalLargeTCounterexample

private lemma akShiftIdx_five_five : akShiftIdx 5 5 = 1 := by
  rw [akShiftIdx_def]
  decide

/-- Concrete genuine-carrier counterexample showing that the parenthetical linear condition
`∑ i, t_i ≤ ((s - 2) / s) n + s` does not imply `∑ i, (t_i + 2 * akShiftIdx s (t_i)) ≤ n` or
`∑ i, (t_i + 2 * ⌈(t_i - s + 1) / (s - 2)⌉) ≤ n`, even when `t_i ≥ s` for every `i`:
at `s = 5`, `n = 34`, `t = fun _ ↦ 5`, we have `∑ i, t_i = 25 ≤ (3 / 5) * 34 + 5 = 25.4`,
yet both shift sums equal `35 > 34`. -/
theorem exists_counterexample_thmmain2_parenthetical_large_t :
    ∃ s n : ℕ, ∃ t : Fin s → ℕ,
      3 ≤ s ∧ s ≤ n ∧ (∀ i : Fin s, s ≤ t i) ∧
      (∑ i : Fin s, (t i : ℝ)) ≤ ((s : ℝ) - 2) / (s : ℝ) * n + s ∧
      n < ∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) ∧
      (n : ℤ) < ∑ i : Fin s, ((t i : ℤ) + 2 * ⌈((t i : ℝ) - s + 1) / (s - 2)⌉) := by
  let t : Fin 5 → ℕ := fun _ ↦ 5
  have hlin : (∑ i : Fin 5, (t i : ℝ)) ≤ ((5 : ℝ) - 2) / (5 : ℝ) * (34 : ℕ) + (5 : ℕ) := by
    simp [t]
    norm_num
  have hclamp : 34 < ∑ i : Fin 5, (t i + 2 * akShiftIdx 5 (t i)) := by
    simp [t, akShiftIdx_five_five]
  have hceil1 : ⌈(((5 : ℕ) : ℝ) - (5 : ℕ) + 1) / ((5 : ℕ) - 2)⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    norm_num
  have hceil : (34 : ℤ) <
      ∑ i : Fin 5, ((t i : ℤ) + 2 * ⌈((t i : ℝ) - (5 : ℕ) + 1) / ((5 : ℕ) - 2)⌉) := by
    have hterm : ∀ i : Fin 5,
        ((t i : ℤ) + 2 * ⌈((t i : ℝ) - (5 : ℕ) + 1) / ((5 : ℕ) - 2)⌉) = 7 := fun i ↦ by
      dsimp only [t]
      rw [hceil1]
      norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  exact ⟨5, 34, t, by omega, by omega, fun _ ↦ le_rfl, hlin, hclamp, hceil⟩

end ParentheticalLargeTCounterexample

/-! ### 3. Counterexample to the unconditional Chernoff bound for `ℒ(X)` -/

section LFamilyChernoffCounterexample

private lemma choose_101_51_lower :
    (101 : ℝ) / 51 * (10 / 142) * (4 : ℝ) ^ 50 ≤ ((101 : ℕ).choose 51 : ℝ) := by
  have hwallis := Real.inv_two_mul_sqrt_le_centralBinomHalf (m := 50) (by omega)
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hwallis
  have hsqrt : Real.sqrt 50 < 71 / 10 := (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  have hinv : (10 / 142 : ℝ) < 1 / (2 * Real.sqrt 50) := by
    have h2 : 2 * Real.sqrt 50 < 142 / 10 := by linarith
    have hpos : 0 < 2 * Real.sqrt 50 := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    linarith
  have h100 : (10 / 142 : ℝ) * (4 : ℝ) ^ 50 ≤ ((100 : ℕ).choose 50 : ℝ) := by
    have hle := hinv.le.trans hwallis
    rwa [le_div_iff₀ (by positivity)] at hle
  have hrel : (101 : ℕ) * (100 : ℕ).choose 50 = (101 : ℕ).choose 51 * 51 := by
    simpa using Nat.add_one_mul_choose_eq 100 50
  have hrelR : (101 : ℝ) * ((100 : ℕ).choose 50 : ℝ) = ((101 : ℕ).choose 51 : ℝ) * 51 := by
    exact_mod_cast hrel
  have h51 : ((101 : ℕ).choose 51 : ℝ) = (101 : ℝ) / 51 * ((100 : ℕ).choose 50 : ℝ) := by
    linarith
  rw [h51]
  have hmul : (101 : ℝ) / 51 * ((10 / 142 : ℝ) * (4 : ℝ) ^ 50) ≤
      (101 : ℝ) / 51 * ((100 : ℕ).choose 50 : ℝ) :=
    mul_le_mul_of_nonneg_left h100 (by positivity)
  linarith

private lemma exp_neg_nine_lt : Real.exp (-9 : ℝ) < (1000 / 2718 : ℝ) ^ 9 := by
  have h27 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2718 / 1000 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
    pow_lt_pow_left₀ h27 (by positivity) (by norm_num)
  have hexp9 : Real.exp (-9 : ℝ) = ((Real.exp 1) ^ 9)⁻¹ := by
    rw [show (-9 : ℝ) = -(((9 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul]
  have hinv : ((Real.exp 1) ^ 9)⁻¹ < ((2718 / 1000 : ℝ) ^ 9)⁻¹ :=
    inv_strictAnti₀ (by positivity) hpow
  rw [hexp9]
  refine hinv.trans_eq ?_
  norm_num

/-- Concrete genuine-carrier counterexample showing that `|X| > (1 / s + ε) n` with `ε > 0` and
`|X| ≡ t (mod 2)` does not unconditionally imply `|ℒ(X)| / s^n ≤ exp (-2 ε^2 n / s^2)`: at
`s = 3`, `n = 101`, `t = 1`, `X = Finset.univ`, `ε = 33 / 50`, we have
`(1 / 3 + 33 / 50) * 101 = 15049 / 150 < 101`, `101 % 2 = 1 % 2`, and `lFamily` is
`(1, 0, 0)`-intersecting, yet `exp (-2 ε^2 n / s^2) < #(lFamily ...) / 3 ^ 101`. -/
theorem exists_counterexample_lFamily_chernoff :
    ∃ s n t : ℕ, ∃ hs : 0 < s, ∃ X : Finset (Fin n), ∃ ε : ℝ,
      3 ≤ s ∧
      X.card % 2 = t % 2 ∧
      0 < ε ∧
      ((1 : ℝ) / (s : ℝ) + ε) * (n : ℝ) < (X.card : ℝ) ∧
      IsWordTIntersecting (Pi.single ⟨0, hs⟩ t)
        (lFamily hs X t : Set (Fin n → Fin s)) ∧
      Real.exp (-2 * ε ^ 2 * (n : ℝ) / (s : ℝ) ^ 2) <
        (#(lFamily hs X t) : ℝ) / (s : ℝ) ^ n := by
  have hs0 : 0 < 3 := by omega
  let X : Finset (Fin 101) := Finset.univ
  let ε : ℝ := 33 / 50
  have hpar : X.card % 2 = 1 % 2 := by simp [X]
  have hX_cond : ((1 : ℝ) / ((3 : ℕ) : ℝ) + ε) * ((101 : ℕ) : ℝ) < (X.card : ℝ) := by
    simp only [X, Finset.card_univ, Fintype.card_fin]
    norm_num [ε]
  have hwt : IsWordTIntersecting (Pi.single ⟨0, hs0⟩ 1)
      (lFamily hs0 X 1 : Set (Fin 101 → Fin 3)) :=
    isWordTIntersecting_lFamily hs0 X 1
  have hcard_ge : (101 : ℕ).choose 51 * 2 ^ 50 ≤ #(lFamily hs0 X 1) := by
    rw [card_lFamily_eq_sum]
    have hXcard : X.card = 101 := by simp [X]
    rw [hXcard, Nat.sub_self, pow_zero, one_mul]
    have h51 : 51 ∈ Icc ((101 + 1 + 1) / 2) 101 := by rw [mem_Icc]; omega
    have hsingle := Finset.single_le_sum (f := fun k ↦ (101 : ℕ).choose k * (3 - 1) ^ (101 - k))
      (fun _ _ ↦ Nat.zero_le _) h51
    rwa [show (3 - 1 : ℕ) = 2 by decide, show 101 - 51 = 50 by decide] at hsingle
  have hcard_real :
      ((101 : ℝ) / 51 * (10 / 142) * (4 : ℝ) ^ 50 * (2 : ℝ) ^ 50) / ((3 : ℕ) : ℝ) ^ 101 ≤
        (#(lFamily hs0 X 1) : ℝ) / ((3 : ℕ) : ℝ) ^ 101 := by
    have h1 : ((101 : ℕ).choose 51 : ℝ) * (2 : ℝ) ^ 50 ≤ (#(lFamily hs0 X 1) : ℝ) := by
      exact_mod_cast hcard_ge
    have h2 : (101 : ℝ) / 51 * (10 / 142) * (4 : ℝ) ^ 50 * (2 : ℝ) ^ 50 ≤
        ((101 : ℕ).choose 51 : ℝ) * (2 : ℝ) ^ 50 :=
      mul_le_mul_of_nonneg_right choose_101_51_lower (by positivity)
    exact div_le_div_of_nonneg_right (h2.trans h1) (by positivity)
  have hexp_le :
      Real.exp (-2 * ε ^ 2 * ((101 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-9 : ℝ) := by
    rw [Real.exp_le_exp]
    norm_num [ε]
  have hgap :
      (1000 / 2718 : ℝ) ^ 9 <
        ((101 : ℝ) / 51 * (10 / 142) * (4 : ℝ) ^ 50 * (2 : ℝ) ^ 50) / ((3 : ℕ) : ℝ) ^ 101 := by
    norm_num
  have hineq : Real.exp (-2 * ε ^ 2 * ((101 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ 2) <
      (#(lFamily hs0 X 1) : ℝ) / ((3 : ℕ) : ℝ) ^ 101 :=
    hexp_le.trans_lt (exp_neg_nine_lt.trans (hgap.trans_le hcard_real))
  have hε : 0 < ε := by norm_num [ε]
  exact ⟨3, 101, 1, hs0, X, ε, le_rfl, hpar, hε, hX_cond, hwt, hineq⟩

end LFamilyChernoffCounterexample

/-! ### 4. Counterexample to nonempty intersection `X₁ ∩ X₂ ≠ ∅` for `franklBinaryFamily` -/

section KFamilyNonemptyInterCounterexample

private lemma fin_two_eq_zero_or_one (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_filter_zero_add_one {n : ℕ} (y : Fin n → Fin 2) :
    #(Finset.univ.filter fun j : Fin n ↦ y j = 0) +
      #(Finset.univ.filter fun j : Fin n ↦ y j = 1) = n := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ y j = 0)
      (Finset.univ.filter fun j : Fin n ↦ y j = 1) := by
    rw [Finset.disjoint_left]
    intro j hj0 hj1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hj1
    exact absurd (hj0.symm.trans hj1) (by decide)
  have hunion : (Finset.univ.filter fun j : Fin n ↦ y j = 0) ∪
      (Finset.univ.filter fun j : Fin n ↦ y j = 1) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin_two_eq_zero_or_one (y j)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma franklBinaryFamily_univ_univ_eq_empty {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Finset.franklBinaryFamily (Finset.univ : Finset (Fin n)) Finset.univ t₁ t₂ = ∅ := by
  refine Finset.Subset.antisymm (fun y hy ↦ ?_) (Finset.empty_subset _)
  rw [Finset.mem_franklBinaryFamily, Finset.card_univ, Fintype.card_fin] at hy
  have hpart := card_filter_zero_add_one y
  have h0 : n + 1 ≤ 2 * #(Finset.univ.filter fun j : Fin n ↦ y j = 0) :=
    (Nat.add_le_add_left ht₁ n).trans hy.1
  have h1 : n + 1 ≤ 2 * #(Finset.univ.filter fun j : Fin n ↦ y j = 1) :=
    (Nat.add_le_add_left ht₂ n).trans hy.2
  omega

/-- Concrete genuine-carrier counterexample showing that `X₁ ∩ X₂ ≠ ∅` does not yield positive
asymptotic density for `Finset.franklBinaryFamily`: for every `n ≥ 1` and positive thresholds
`t₁ ≥ 1`, `t₂ ≥ 1`, choosing `X₁ = X₂ = Finset.univ` on `Fin n` satisfies `(X₁ ∩ X₂).Nonempty`,
`#X₁ = n`, and `#X₂ = n`, yet `Finset.franklBinaryFamily X₁ X₂ t₁ t₂ = ∅` and its uniform density
`(#(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) : ℝ) / 2 ^ n` vanishes identically (showing that the
asymptotic density `(1 / 2 + o(1)) ^ 2` requires `Disjoint X₁ X₂`, i.e., `X₁ ∩ X₂ = ∅`). -/
theorem exists_counterexample_kFamily_nonempty_inter {n t₁ t₂ : ℕ} (hn : 1 ≤ n) (ht₁ : 1 ≤ t₁)
    (ht₂ : 1 ≤ t₂) :
    ∃ X₁ X₂ : Finset (Fin n),
      (X₁ ∩ X₂).Nonempty ∧
      #X₁ = n ∧
      #X₂ = n ∧
      Finset.franklBinaryFamily X₁ X₂ t₁ t₂ = ∅ ∧
      (#(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) : ℝ) / (2 : ℝ) ^ n = 0 := by
  let X₁ : Finset (Fin n) := Finset.univ
  let X₂ : Finset (Fin n) := Finset.univ
  have hne : (X₁ ∩ X₂).Nonempty := ⟨⟨0, hn⟩, by simp [X₁, X₂]⟩
  have hX₁ : #X₁ = n := by simp [X₁]
  have hX₂ : #X₂ = n := by simp [X₂]
  have hemp : Finset.franklBinaryFamily X₁ X₂ t₁ t₂ = ∅ :=
    franklBinaryFamily_univ_univ_eq_empty ht₁ ht₂
  have hdens : (#(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) : ℝ) / (2 : ℝ) ^ n = 0 := by
    rw [hemp]
    simp
  exact ⟨X₁, X₂, hne, hX₁, hX₂, hemp, hdens⟩

end KFamilyNonemptyInterCounterexample

end Papers.arxiv_2408_08221
