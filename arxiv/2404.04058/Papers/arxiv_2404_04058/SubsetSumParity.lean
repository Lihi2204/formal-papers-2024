module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Chen, "Alternative Proof of the Determinant of Complete Non-Ambiguous Trees",
arXiv:2404.04058 (v1), https://arxiv.org/abs/2404.04058v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Parity of Subset Sums and Alternating Binomial Counts

This module formalizes the subset-sum parity enumerators $e^n_k$ and $o^n_k$ from Section 4 of
Daniel Chen, *Alternative Proof of the Determinant of Complete Non-Ambiguous Trees*
(`arXiv:2404.04058v1`), together with their generating-polynomial evaluation in $\mathbb{Z}[X]$,
signed difference formulas, vanishing for odd-sized subsets of $\{1, \dots, 2m\}$, bridges to
subsets of nonzero elements of `Fin (n + 1)`, and concrete small-parameter witnesses.

## Main declarations

- `Papers.arxiv_2404_04058.evenSumSubsetCount`: number $e^n_k$ of $k$-element subsets of
  $\{1, \dots, n\}$ with even sum, with `Papers.arxiv_2404_04058.evenSumSubsetCount_def`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_zero_right`, and
  `Papers.arxiv_2404_04058.evenSumSubsetCount_eq_zero_of_lt`.
- `Papers.arxiv_2404_04058.oddSumSubsetCount`: number $o^n_k$ of $k$-element subsets of
  $\{1, \dots, n\}$ with odd sum, with `Papers.arxiv_2404_04058.oddSumSubsetCount_def`,
  `Papers.arxiv_2404_04058.oddSumSubsetCount_zero_right`, and
  `Papers.arxiv_2404_04058.oddSumSubsetCount_eq_zero_of_lt`.
- `Papers.arxiv_2404_04058.evenSumSubsetCount_add_oddSumSubsetCount`: partition identity
  $e^n_k + o^n_k = \binom{n}{k}$.
- `Papers.arxiv_2404_04058.card_filter_even_powersetCard_fin_pos`,
  `Papers.arxiv_2404_04058.card_filter_odd_powersetCard_fin_pos`,
  `Papers.arxiv_2404_04058.card_filter_even_powersetCard_fin_erase_zero`,
  `Papers.arxiv_2404_04058.card_filter_odd_powersetCard_fin_erase_zero`: bijective bridges
  between $k$-subsets of nonzero indices in `Fin (n + 1)` and `evenSumSubsetCount n k` /
  `oddSumSubsetCount n k`.
- `Papers.arxiv_2404_04058.coeff_prod_one_add_neg_one_pow_smul_X`,
  `Papers.arxiv_2404_04058.prod_one_add_neg_one_pow_smul_X_two_mul`,
  `Papers.arxiv_2404_04058.prod_one_add_neg_one_pow_smul_X_two_mul_sub_one`:
  generating-polynomial expansion $\prod_{i=1}^n (1 + (-1)^i X) = \sum_k (e^n_k - o^n_k) X^k$ in
  $\mathbb{Z}[X]$ and closed forms $(1 - X^2)^m$ for $2m$ and $(1 - X^2)^{n-1}(1 - X)$ for
  $2n - 1$ ($n \ge 1$).
- `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_even`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_eq_oddSumSubsetCount_two_mul_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_eq_oddSumSubsetCount_of_even_of_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_eq_oddSumSubsetCount_one_of_even`: parity-balance
  and signed binomial identities on $\{1, \dots, 2m\}$.
- `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_int_even`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_int_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_pred_mul`: closed forms for
  $e^{2n-1}_{2k} - o^{2n-1}_{2k}$ and $e^{2n-1}_{2k+1} - o^{2n-1}_{2k+1}$ in both natural-number
  and integer-binder formulations, plus their consecutive-index product.
- `Papers.arxiv_2404_04058.evenSumSubsetCount_three_one`,
  `Papers.arxiv_2404_04058.oddSumSubsetCount_three_one`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_three_two`,
  `Papers.arxiv_2404_04058.oddSumSubsetCount_three_two`:
  concrete evaluation witnesses on $\{1, 2, 3\}$.

## Source correspondence

- Section 4, Definition of $e^n_k$ and $o^n_k$ (`main.tex` lines 139–141):
  `Papers.arxiv_2404_04058.evenSumSubsetCount`, `Papers.arxiv_2404_04058.oddSumSubsetCount`.
- Section 4, Lemma `\label{lem:dets_evenminusodd}` (`main.tex` lines 197–205):
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_int_even`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_int_odd`.
- Section 4, odd-case parity balance $e^{n-1}_1 = o^{n-1}_1$ and $e^{n-1}_{n-2} = o^{n-1}_{n-2}$
  (`main.tex` line 219) and even-case consecutive product (`main.tex` lines 222–223):
  `Papers.arxiv_2404_04058.evenSumSubsetCount_eq_oddSumSubsetCount_two_mul_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_eq_oddSumSubsetCount_of_even_of_odd`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_eq_oddSumSubsetCount_one_of_even`,
  `Papers.arxiv_2404_04058.evenSumSubsetCount_sub_oddSumSubsetCount_pred_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_04058

/-! ### Subset-sum parity counts and basic properties -/

/-- Number $e^n_k$ of $k$-element subsets of $\{1, \dots, n\}$ whose element sum is even. -/
def evenSumSubsetCount (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Even (∑ x ∈ s, x)).card

/-- Number $o^n_k$ of $k$-element subsets of $\{1, \dots, n\}$ whose element sum is odd. -/
def oddSumSubsetCount (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Odd (∑ x ∈ s, x)).card

theorem evenSumSubsetCount_def (n k : ℕ) :
    evenSumSubsetCount n k =
      ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Even (∑ x ∈ s, x)).card :=
  rfl

theorem oddSumSubsetCount_def (n k : ℕ) :
    oddSumSubsetCount n k =
      ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Odd (∑ x ∈ s, x)).card :=
  rfl

@[simp, grind =]
theorem evenSumSubsetCount_zero_right (n : ℕ) : evenSumSubsetCount n 0 = 1 := by
  simp [evenSumSubsetCount, Finset.filter_singleton]

@[simp, grind =]
theorem oddSumSubsetCount_zero_right (n : ℕ) : oddSumSubsetCount n 0 = 0 := by
  simp [oddSumSubsetCount]

/-- Every $k$-element subset of $\{1, \dots, n\}$ has either an even sum or an odd sum, so
$e^n_k + o^n_k = \binom{n}{k}$. -/
theorem evenSumSubsetCount_add_oddSumSubsetCount (n k : ℕ) :
    evenSumSubsetCount n k + oddSumSubsetCount n k = n.choose k := by
  rw [evenSumSubsetCount, oddSumSubsetCount]
  have hodd :
      ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Odd (∑ x ∈ s, x)) =
        ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ ¬ Even (∑ x ∈ s, x)) := by
    refine Finset.filter_congr fun s _ ↦ ?_
    exact Nat.not_even_iff_odd.symm
  rw [hodd, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard, Nat.card_Icc]
  simp

/-- When $n < k$, there are no $k$-element subsets of $\{1, \dots, n\}$, so $e^n_k = 0$. -/
theorem evenSumSubsetCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    evenSumSubsetCount n k = 0 := by
  have hsum := evenSumSubsetCount_add_oddSumSubsetCount n k
  rw [Nat.choose_eq_zero_of_lt h] at hsum
  omega

/-- When $n < k$, there are no $k$-element subsets of $\{1, \dots, n\}$, so $o^n_k = 0$. -/
theorem oddSumSubsetCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    oddSumSubsetCount n k = 0 := by
  have hsum := evenSumSubsetCount_add_oddSumSubsetCount n k
  rw [Nat.choose_eq_zero_of_lt h] at hsum
  omega

/-! ### Bridges from nonzero `Fin (n + 1)` indices -/

private lemma map_valEmbedding_fin_pos (n : ℕ) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < i.val).map Fin.valEmbedding =
      Finset.Icc 1 n := by
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, Nat.le_of_lt_succ i.isLt⟩
  · rintro ⟨hm1, hmn⟩
    exact ⟨⟨m, Nat.lt_succ_of_le hmn⟩, hm1, rfl⟩

private lemma fin_filter_pos_eq_erase_zero (n : ℕ) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < i.val) =
      (Finset.univ : Finset (Fin (n + 1))).erase 0 := by
  ext i
  simp [Fin.pos_iff_ne_zero]

private lemma card_filter_powersetCard_fin_pos (n k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < i.val).powersetCard k |>.filter
        fun s ↦ p (∑ x ∈ s, x.val)).card =
      ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ p (∑ x ∈ s, x)).card := by
  rw [← map_valEmbedding_fin_pos n, Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
  congr 2
  ext s
  simp [Finset.mapEmbedding_apply]

/-- Mapping indices in `Fin (n + 1)` with positive value to `{1, ..., n}` identifies $k$-subsets
with even index sum with `evenSumSubsetCount n k`. -/
theorem card_filter_even_powersetCard_fin_pos (n k : ℕ) :
    ((Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < i.val).powersetCard k |>.filter
        fun s ↦ Even (∑ x ∈ s, x.val)).card = evenSumSubsetCount n k :=
  card_filter_powersetCard_fin_pos n k Even

/-- Mapping indices in `Fin (n + 1)` with positive value to `{1, ..., n}` identifies $k$-subsets
with odd index sum with `oddSumSubsetCount n k`. -/
theorem card_filter_odd_powersetCard_fin_pos (n k : ℕ) :
    ((Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < i.val).powersetCard k |>.filter
        fun s ↦ Odd (∑ x ∈ s, x.val)).card = oddSumSubsetCount n k :=
  card_filter_powersetCard_fin_pos n k Odd

/-- Equivalently, $k$-subsets of `Finset.univ.erase (0 : Fin (n + 1))` with even index sum are
enumerated by `evenSumSubsetCount n k`. -/
theorem card_filter_even_powersetCard_fin_erase_zero (n k : ℕ) :
    (((Finset.univ : Finset (Fin (n + 1))).erase 0).powersetCard k |>.filter
        fun s ↦ Even (∑ x ∈ s, x.val)).card = evenSumSubsetCount n k := by
  rw [← fin_filter_pos_eq_erase_zero, card_filter_even_powersetCard_fin_pos]

/-- Equivalently, $k$-subsets of `Finset.univ.erase (0 : Fin (n + 1))` with odd index sum are
enumerated by `oddSumSubsetCount n k`. -/
theorem card_filter_odd_powersetCard_fin_erase_zero (n k : ℕ) :
    (((Finset.univ : Finset (Fin (n + 1))).erase 0).powersetCard k |>.filter
        fun s ↦ Odd (∑ x ∈ s, x.val)).card = oddSumSubsetCount n k := by
  rw [← fin_filter_pos_eq_erase_zero, card_filter_odd_powersetCard_fin_pos]

/-! ### Generating-polynomial expansion and closed forms -/

private lemma prod_neg_one_pow_smul_X (s : Finset ℕ) :
    (∏ i ∈ s, ((-1 : ℤ) ^ i • (Polynomial.X : Polynomial ℤ))) =
      ((-1 : ℤ) ^ (∑ i ∈ s, i)) • (Polynomial.X : Polynomial ℤ) ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, ih, Finset.sum_cons, Finset.card_cons, pow_add, pow_succ']
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring

/-- The coefficient of $X^k$ in $\prod_{i=1}^n (1 + (-1)^i X) \in \mathbb{Z}[X]$ equals the signed
subset-sum parity count $e^n_k - o^n_k$. -/
theorem coeff_prod_one_add_neg_one_pow_smul_X (n k : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 + (-1 : ℤ) ^ i • (Polynomial.X : Polynomial ℤ))).coeff k =
      (evenSumSubsetCount n k : ℤ) - (oddSumSubsetCount n k : ℤ) := by
  rw [Finset.prod_one_add]
  simp_rw [prod_neg_one_pow_smul_X]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  have hfilter :
      ∑ t ∈ (Finset.Icc 1 n).powerset,
          (if k = t.card then (-1 : ℤ) ^ (∑ i ∈ t, i) else 0) =
        ∑ t ∈ (Finset.Icc 1 n).powersetCard k, (-1 : ℤ) ^ (∑ i ∈ t, i) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp [Finset.mem_powersetCard, Finset.mem_powerset, eq_comm]
  rw [hfilter, ← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 n).powersetCard k)
      (fun s ↦ Even (∑ i ∈ s, i))]
  have heven :
      ∑ x ∈ (Finset.Icc 1 n).powersetCard k with Even (∑ i ∈ x, i), (-1 : ℤ) ^ (∑ i ∈ x, i) =
        (evenSumSubsetCount n k : ℤ) := by
    rw [evenSumSubsetCount]
    calc
      ∑ x ∈ (Finset.Icc 1 n).powersetCard k with Even (∑ i ∈ x, i), (-1 : ℤ) ^ (∑ i ∈ x, i)
        = ∑ _x ∈ (Finset.Icc 1 n).powersetCard k with Even (∑ i ∈ _x, i), (1 : ℤ) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            exact ((Finset.mem_filter.mp hs).2).neg_one_pow
      _ = (((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Even (∑ i ∈ s, i)).card : ℤ) := by
            simp
  have hodd :
      ∑ x ∈ (Finset.Icc 1 n).powersetCard k with ¬ Even (∑ i ∈ x, i), (-1 : ℤ) ^ (∑ i ∈ x, i) =
        -(oddSumSubsetCount n k : ℤ) := by
    rw [oddSumSubsetCount]
    have hcongr :
        ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ ¬ Even (∑ i ∈ s, i)) =
          ((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Odd (∑ i ∈ s, i)) := by
      refine Finset.filter_congr fun s _ ↦ ?_
      exact Nat.not_even_iff_odd
    rw [hcongr]
    calc
      ∑ x ∈ (Finset.Icc 1 n).powersetCard k with Odd (∑ i ∈ x, i), (-1 : ℤ) ^ (∑ i ∈ x, i)
        = ∑ _x ∈ (Finset.Icc 1 n).powersetCard k with Odd (∑ i ∈ _x, i), (-1 : ℤ) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            exact ((Finset.mem_filter.mp hs).2).neg_one_pow
      _ = -(((Finset.Icc 1 n).powersetCard k |>.filter fun s ↦ Odd (∑ i ∈ s, i)).card : ℤ) := by
            simp
  rw [heven, hodd, sub_eq_add_neg]

/-- Grouping consecutive odd-even pairs $(2t - 1, 2t)$ evaluates
$\prod_{i=1}^{2m} (1 + (-1)^i X) = (1 - X^2)^m$ in $\mathbb{Z}[X]$. -/
theorem prod_one_add_neg_one_pow_smul_X_two_mul (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 (2 * m), (1 + (-1 : ℤ) ^ i • (Polynomial.X : Polynomial ℤ))) =
      (1 - Polynomial.X ^ 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), ih]
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have heven : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
    rw [hodd, heven, neg_one_smul, one_smul, pow_succ]
    ring

/-- For $n \ge 1$, the alternating generating product over $\{1, \dots, 2n - 1\}$ evaluates to
$(1 - X^2)^{n-1}(1 - X)$ in $\mathbb{Z}[X]$. -/
theorem prod_one_add_neg_one_pow_smul_X_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Finset.Icc 1 (2 * n - 1), (1 + (-1 : ℤ) ^ i • (Polynomial.X : Polynomial ℤ))) =
      (1 - Polynomial.X ^ 2) ^ (n - 1) * (1 - Polynomial.X) := by
  have htop : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  rw [htop, Finset.prod_Icc_succ_top (by omega), prod_one_add_neg_one_pow_smul_X_two_mul]
  have hodd : (-1 : ℤ) ^ (2 * (n - 1) + 1) = -1 := Odd.neg_one_pow ⟨n - 1, rfl⟩
  rw [hodd, neg_one_smul]
  ring

private lemma neg_X_sq_pow_mul_choose (m j : ℕ) :
    (-Polynomial.X ^ 2 : Polynomial ℤ) ^ j * 1 ^ (m - j) * (m.choose j : Polynomial ℤ) =
      ((-1 : ℤ) ^ j * (m.choose j : ℤ)) • (Polynomial.X : Polynomial ℤ) ^ (2 * j) := by
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  ring

private lemma coeff_one_sub_X_sq_pow_even (m k : ℕ) :
    ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m).coeff (2 * k) =
      (-1 : ℤ) ^ k * (m.choose k : ℤ) := by
  have hexp :
      ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m) =
        ∑ j ∈ Finset.range (m + 1),
          (-Polynomial.X ^ 2 : Polynomial ℤ) ^ j * 1 ^ (m - j) * (m.choose j : Polynomial ℤ) := by
    simpa [sub_eq_add_neg, add_comm] using
      add_pow (-Polynomial.X ^ 2 : Polynomial ℤ) 1 m
  rw [hexp, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ j, ((-Polynomial.X ^ 2 : Polynomial ℤ) ^ j * 1 ^ (m - j) *
            (m.choose j : Polynomial ℤ)).coeff (2 * k) =
          if j = k then (-1 : ℤ) ^ k * (m.choose k : ℤ) else 0 := by
    intro j
    rw [neg_X_sq_pow_mul_choose, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
      smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : 2 * k ≠ 2 * j := by omega
      simp [hne, hjk]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hkm : k ≤ m
  · simp [Finset.mem_range, Nat.lt_succ_of_le hkm]
  · have hmk : m < k := Nat.lt_of_not_ge hkm
    simp [Finset.mem_range, Nat.choose_eq_zero_of_lt hmk]

private lemma coeff_one_sub_X_sq_pow_odd (m k : ℕ) :
    ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m).coeff (2 * k + 1) = 0 := by
  have hexp :
      ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ m) =
        ∑ j ∈ Finset.range (m + 1),
          (-Polynomial.X ^ 2 : Polynomial ℤ) ^ j * 1 ^ (m - j) * (m.choose j : Polynomial ℤ) := by
    simpa [sub_eq_add_neg, add_comm] using
      add_pow (-Polynomial.X ^ 2 : Polynomial ℤ) 1 m
  rw [hexp, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : 2 * k + 1 ≠ 2 * j := by omega
  rw [neg_X_sq_pow_mul_choose, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow]
  simp [hne]

/-! ### Parity-difference identities on $\{1, \dots, 2m\}$ and $\{1, \dots, 2n - 1\}$ -/

/-- For an even ground-set size $2m$ and even subset size $2k$, the signed parity difference is
$e^{2m}_{2k} - o^{2m}_{2k} = (-1)^k \binom{m}{k}$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_even (m k : ℕ) :
    (evenSumSubsetCount (2 * m) (2 * k) : ℤ) - oddSumSubsetCount (2 * m) (2 * k) =
      (-1 : ℤ) ^ k * (m.choose k : ℤ) := by
  rw [← coeff_prod_one_add_neg_one_pow_smul_X, prod_one_add_neg_one_pow_smul_X_two_mul,
    coeff_one_sub_X_sq_pow_even]

/-- For an even ground-set size $2m$ and odd subset size $2k + 1$, the signed parity difference
vanishes: $e^{2m}_{2k+1} - o^{2m}_{2k+1} = 0$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_odd (m k : ℕ) :
    (evenSumSubsetCount (2 * m) (2 * k + 1) : ℤ) - oddSumSubsetCount (2 * m) (2 * k + 1) = 0 := by
  rw [← coeff_prod_one_add_neg_one_pow_smul_X, prod_one_add_neg_one_pow_smul_X_two_mul,
    coeff_one_sub_X_sq_pow_odd]

/-- Odd-sized subsets of $\{1, \dots, 2m\}$ are equally split between even and odd sums:
$e^{2m}_{2k+1} = o^{2m}_{2k+1}$. -/
theorem evenSumSubsetCount_eq_oddSumSubsetCount_two_mul_odd (m k : ℕ) :
    evenSumSubsetCount (2 * m) (2 * k + 1) = oddSumSubsetCount (2 * m) (2 * k + 1) := by
  have h := evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_odd m k
  omega

/-- Whenever $n$ is even and $k$ is odd, $\{1, \dots, n\}$ has equally many $k$-element subsets of
even sum and of odd sum. -/
theorem evenSumSubsetCount_eq_oddSumSubsetCount_of_even_of_odd {n k : ℕ} (hn : Even n)
    (hk : Odd k) : evenSumSubsetCount n k = oddSumSubsetCount n k := by
  rcases hn with ⟨m, rfl⟩
  rcases hk with ⟨j, rfl⟩
  simpa [two_mul] using evenSumSubsetCount_eq_oddSumSubsetCount_two_mul_odd m j

/-- When $n$ is even, $\{1, \dots, n\}$ has equally many singleton subsets of even sum and of odd
sum ($e^n_1 = o^n_1$). -/
theorem evenSumSubsetCount_eq_oddSumSubsetCount_one_of_even {n : ℕ} (hn : Even n) :
    evenSumSubsetCount n 1 = oddSumSubsetCount n 1 :=
  evenSumSubsetCount_eq_oddSumSubsetCount_of_even_of_odd hn odd_one

/-- Natural-number formulation of the even-cardinality signed subset-sum identity: for $k < n$,
$e^{2n-1}_{2k} - o^{2n-1}_{2k} = (-1)^k \binom{n-1}{k}$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even {n k : ℕ} (hk : k < n) :
    (evenSumSubsetCount (2 * n - 1) (2 * k) : ℤ) - oddSumSubsetCount (2 * n - 1) (2 * k) =
      (-1 : ℤ) ^ k * ((n - 1).choose k : ℤ) := by
  have hn : 1 ≤ n := by omega
  rw [← coeff_prod_one_add_neg_one_pow_smul_X, prod_one_add_neg_one_pow_smul_X_two_mul_sub_one hn,
    mul_sub, mul_one, Polynomial.coeff_sub]
  rcases k with _ | r
  · simpa using coeff_one_sub_X_sq_pow_even (n - 1) 0
  · have hidx : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [coeff_one_sub_X_sq_pow_even, hidx, Polynomial.coeff_mul_X, coeff_one_sub_X_sq_pow_odd,
      sub_zero]

/-- Natural-number formulation of the odd-cardinality signed subset-sum identity: for $k < n$,
$e^{2n-1}_{2k+1} - o^{2n-1}_{2k+1} = (-1)^{k+1} \binom{n-1}{k}$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd {n k : ℕ} (hk : k < n) :
    (evenSumSubsetCount (2 * n - 1) (2 * k + 1) : ℤ) - oddSumSubsetCount (2 * n - 1) (2 * k + 1) =
      (-1 : ℤ) ^ (k + 1) * ((n - 1).choose k : ℤ) := by
  have hn : 1 ≤ n := by omega
  rw [← coeff_prod_one_add_neg_one_pow_smul_X, prod_one_add_neg_one_pow_smul_X_two_mul_sub_one hn,
    mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X, coeff_one_sub_X_sq_pow_odd,
    coeff_one_sub_X_sq_pow_even, zero_sub, pow_succ']
  ring

/-- Integer-binder formulation of the even-cardinality signed subset-sum identity: for
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$ satisfying $0 \le k \le n - 1$,
$e^{2n-1}_{2k} - o^{2n-1}_{2k} = (-1)^k \binom{n-1}{k}$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_int_even (n : ℕ) (k : ℤ) (hk0 : 0 ≤ k)
    (hkn : k ≤ (n : ℤ) - 1) :
    (evenSumSubsetCount (2 * n - 1) (2 * k.toNat) : ℤ) -
        oddSumSubsetCount (2 * n - 1) (2 * k.toNat) =
      (-1 : ℤ) ^ k.toNat * ((n - 1).choose k.toNat : ℤ) :=
  evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even (by omega)

/-- Integer-binder formulation of the odd-cardinality signed subset-sum identity: for
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$ satisfying $0 \le k \le n - 1$,
$e^{2n-1}_{2k+1} - o^{2n-1}_{2k+1} = (-1)^{k+1} \binom{n-1}{k}$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_int_odd (n : ℕ) (k : ℤ) (hk0 : 0 ≤ k)
    (hkn : k ≤ (n : ℤ) - 1) :
    (evenSumSubsetCount (2 * n - 1) (2 * k.toNat + 1) : ℤ) -
        oddSumSubsetCount (2 * n - 1) (2 * k.toNat + 1) =
      (-1 : ℤ) ^ (k.toNat + 1) * ((n - 1).choose k.toNat : ℤ) :=
  evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd (by omega)

/-- For $1 \le r < j$, the consecutive parity differences at $2r - 1$ and $2r$ on
$\{1, \dots, 2j - 1\}$ have cancelling signs $(-1)^r (-1)^r = 1$, giving
$(e^{2j-1}_{2r-1} - o^{2j-1}_{2r-1})(e^{2j-1}_{2r} - o^{2j-1}_{2r})
= \binom{j-1}{r-1}\binom{j-1}{r}$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_pred_mul {j r : ℕ} (hr1 : 1 ≤ r) (hrj : r < j) :
    ((evenSumSubsetCount (2 * j - 1) (2 * r - 1) : ℤ) -
        oddSumSubsetCount (2 * j - 1) (2 * r - 1)) *
      ((evenSumSubsetCount (2 * j - 1) (2 * r) : ℤ) -
        oddSumSubsetCount (2 * j - 1) (2 * r)) =
      ((j - 1).choose (r - 1) : ℤ) * ((j - 1).choose r : ℤ) := by
  have hpred : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
  have hrsub : r - 1 + 1 = r := by omega
  rw [hpred, evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd (by omega),
    evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even hrj, hrsub]
  calc
    ((-1 : ℤ) ^ r * ((j - 1).choose (r - 1) : ℤ)) * ((-1 : ℤ) ^ r * ((j - 1).choose r : ℤ))
      = ((-1 : ℤ) * (-1 : ℤ)) ^ r *
          (((j - 1).choose (r - 1) : ℤ) * ((j - 1).choose r : ℤ)) := by
          rw [mul_pow]
          ring
    _ = ((j - 1).choose (r - 1) : ℤ) * ((j - 1).choose r : ℤ) := by simp

/-! ### Concrete small-parameter witnesses -/

/-- Among the singletons in $\{1, 2, 3\}$, only $\{2\}$ has an even sum, so $e^3_1 = 1$. -/
theorem evenSumSubsetCount_three_one : evenSumSubsetCount 3 1 = 1 := by
  decide

/-- Among the singletons in $\{1, 2, 3\}$, $\{1\}$ and $\{3\}$ have odd sums, so $o^3_1 = 2$. -/
theorem oddSumSubsetCount_three_one : oddSumSubsetCount 3 1 = 2 := by
  decide

/-- Among the $2$-element subsets of $\{1, 2, 3\}$, only $\{1, 3\}$ has an even sum, so
$e^3_2 = 1$. -/
theorem evenSumSubsetCount_three_two : evenSumSubsetCount 3 2 = 1 := by
  decide

/-- Among the $2$-element subsets of $\{1, 2, 3\}$, $\{1, 2\}$ and $\{2, 3\}$ have odd sums, so
$o^3_2 = 2$. -/
theorem oddSumSubsetCount_three_two : oddSumSubsetCount 3 2 = 2 := by
  decide

end Papers.arxiv_2404_04058

end
