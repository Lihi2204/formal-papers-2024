module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Adam Dombrowski, "Connecting the
   Stirling numbers and $k$-bonacci sums", arXiv:2407.18355 (v1), https://arxiv.org/abs/2407.18355.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18355.Preliminaries
public import Papers.arxiv_2407_18355.StirlingBridge

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Stirling Formula and Closed Forms for $mk$-Bonacci Partial Sums

This module formalizes under standard Lean axioms the Parks–Wills specialization at $n = m k - 1$,
the main double-sum formula expressing the sum of the first $m k$ non-zero $k$-bonacci numbers in
terms of unsigned Stirling numbers of the first kind, its equivalence with the rational $mk$-sum
coefficient pyramid, the closed-form polynomial-exponential formulas for
$m \in \{1, 2, 3, 4, 5, 6\}$, and a concrete tribonacci benchmark from Muhammad Adam Dombrowski,
*Connecting the Stirling numbers and $k$-bonacci sums* (`arXiv:2407.18355v1`).

## Main declarations

* `Papers.arxiv_2407_18355.kBonacciSum_mul_eq_parksWills_bounds1` and
  `Papers.arxiv_2407_18355.kBonacciSum_mul_eq_parksWills_bounds2`: specialization of the
  Parks–Wills summation identity at $n = m k - 1$ and extension of its upper summation index to
  $m - 1$ with factored powers of $2$.
* `Papers.arxiv_2407_18355.parksWills_mk_sub_one_div_le`,
  `Papers.arxiv_2407_18355.parksWills_mk_sub_one_div_eq`,
  `Papers.arxiv_2407_18355.parksWills_mk_sub_one_div_eq_iff`, and
  `Papers.arxiv_2407_18355.parksWills_mk_sub_one_div_ne`: analysis of the floor bound
  $\lfloor (m k - 1) / (k + 1) \rfloor$ relative to $m - 1$.
* `Papers.arxiv_2407_18355.kBonacciSum_mul_eq_stirling` and
  `Papers.arxiv_2407_18355.kBonacciSum_mul_eq_pyramidEntry_sum`: main formula expressing
  `kBonacciSum k (m * k)` via unsigned Stirling numbers of the first kind and via the $mk$-sum
  rational coefficient pyramid.
* `Papers.arxiv_2407_18355.kBonacciSum_one_mul`,
  `Papers.arxiv_2407_18355.kBonacciSum_two_mul`,
  `Papers.arxiv_2407_18355.kBonacciSum_three_mul`,
  `Papers.arxiv_2407_18355.kBonacciSum_four_mul`,
  `Papers.arxiv_2407_18355.kBonacciSum_four_mul_ne_verbatim`,
  `Papers.arxiv_2407_18355.kBonacciSum_five_mul`, and
  `Papers.arxiv_2407_18355.kBonacciSum_six_mul`: explicit closed-form specializations for
  $1k$ through $6k$ partial sums and counterexample to the unedited $8^k$ coefficient in the $4k$
  formula.
* `Papers.arxiv_2407_18355.tribonacci_four_mul_benchmark`: concrete verification at $k = 3$,
  $m = 4$ ($12$ non-zero tribonacci terms summing to $1104$).

## Source correspondence

Source file: `main.tex` (`arXiv:2407.18355v1`; see `Papers/arxiv_2407_18355/README.md` for
detailed formalization notes on Eq. (5) and Eq. (9)):

* Section 2.1, Eq. (2) (`main.tex`, line 123) and pyramid polynomial expansion (lines 146–157, 252):
  `kBonacciSum_mul_eq_pyramidEntry_sum`.
* Section 2.1, Footnote 3 (`main.tex`, line 128, $m = 1$): `kBonacciSum_one_mul`.
* Section 2.1, Eq. (3) (`main.tex`, line 131): `kBonacciSum_two_mul`.
* Section 2.1, Eq. (4) (`main.tex`, line 135): `kBonacciSum_three_mul`.
* Section 2.1, Eq. (5) (`main.tex`, line 139, and line 178):
  `kBonacciSum_four_mul`, `kBonacciSum_four_mul_ne_verbatim`, and `tribonacci_four_mul_benchmark`.
* Section 2.1, $5k$ pyramid row (`main.tex`, line 224) and $6k$ pyramid table
  (`main.tex`, lines 150–165): `kBonacciSum_five_mul` and `kBonacciSum_six_mul`.
* Section 2.2, Theorem 1 / Eq. (6) (`main.tex`, lines 254–260):
  `kBonacciSum_mul_eq_stirling`.
* Section 3, Eq. (8) (`main.tex`, line 275):
  `kBonacciSum_mul_eq_parksWills_bounds1`.
* Section 3, floor-bound remark and Eq. (9) (`main.tex`, lines 278–282):
  `parksWills_mk_sub_one_div_le`, `parksWills_mk_sub_one_div_eq`,
  `parksWills_mk_sub_one_div_eq_iff`, `parksWills_mk_sub_one_div_ne`, and
  `kBonacciSum_mul_eq_parksWills_bounds2`.
* Section 3, Eq. (10) (`main.tex`, line 287): `sum_two_pow_mul_sub_reindex`.
-/

public section

namespace Papers.arxiv_2407_18355

/-! ### Private reindexing and finite-sum expansion helpers -/

private lemma sum_range_eq_sum_Icc_add_one {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range m, f j = ∑ i ∈ Finset.Icc 1 m, f (i - 1) := by
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp

private lemma sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ x ∈ Finset.Icc 1 (n + 1), f x = (∑ x ∈ Finset.Icc 1 n, f x) + f (n + 1) :=
  Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) f

private lemma stirlingFirst_small_values :
    Nat.stirlingFirst 1 1 = 1 ∧
    Nat.stirlingFirst 2 2 = 1 ∧ Nat.stirlingFirst 2 1 = 1 ∧
    Nat.stirlingFirst 3 3 = 1 ∧ Nat.stirlingFirst 3 2 = 3 ∧ Nat.stirlingFirst 3 1 = 2 ∧
    Nat.stirlingFirst 4 4 = 1 ∧ Nat.stirlingFirst 4 3 = 6 ∧
    Nat.stirlingFirst 4 2 = 11 ∧ Nat.stirlingFirst 4 1 = 6 ∧
    Nat.stirlingFirst 5 5 = 1 ∧ Nat.stirlingFirst 5 4 = 10 ∧ Nat.stirlingFirst 5 3 = 35 ∧
    Nat.stirlingFirst 5 2 = 50 ∧ Nat.stirlingFirst 5 1 = 24 ∧
    Nat.stirlingFirst 6 6 = 1 ∧ Nat.stirlingFirst 6 5 = 15 ∧ Nat.stirlingFirst 6 4 = 85 ∧
    Nat.stirlingFirst 6 3 = 225 ∧ Nat.stirlingFirst 6 2 = 274 ∧ Nat.stirlingFirst 6 1 = 120 := by
  decide

/-! ### Parks–Wills specialization at $n = m k - 1$ -/

/-- For $m \ge 1$ and $k \ge 1$, the Parks–Wills upper summation index
$\lfloor (m k - 1) / (k + 1) \rfloor$ never exceeds $m - 1$. -/
theorem parksWills_mk_sub_one_div_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m * k - 1) / (k + 1) ≤ m - 1 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hmk : 1 ≤ (m' + 1) * k := Nat.mul_pos (Nat.succ_pos m') hk
  rw [Nat.add_sub_cancel]
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr ?_)
  exact lt_of_lt_of_le (Nat.sub_lt hmk Nat.one_pos)
    (Nat.mul_le_mul_left (m' + 1) (Nat.le_succ k))

/-- When $1 \le m \le k$, the quotient $\lfloor (m k - 1) / (k + 1) \rfloor$ equals $m - 1$. -/
theorem parksWills_mk_sub_one_div_eq {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    (m * k - 1) / (k + 1) = m - 1 := by
  have hk : 1 ≤ k := le_trans hm hmk
  apply le_antisymm (parksWills_mk_sub_one_div_le hm hk)
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
  omega

/-- For $m \ge 1$ and $k \ge 1$, $\lfloor (m k - 1) / (k + 1) \rfloor = m - 1$ holds if and only
if $m \le k$. -/
theorem parksWills_mk_sub_one_div_eq_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m * k - 1) / (k + 1) = m - 1 ↔ m ≤ k := by
  refine ⟨fun heq => ?_, parksWills_mk_sub_one_div_eq hm⟩
  have hle : m - 1 ≤ (m * k - 1) / (k + 1) := heq.symm.le
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)] at hle
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hmk_pos : 1 ≤ (m' + 1) * k := Nat.mul_pos (Nat.succ_pos m') hk
  rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ] at hle
  omega

/-- Witness ($m = 3$, $k = 2$) showing that $\lfloor (m k - 1) / (k + 1) \rfloor$ can be strictly
smaller than $m - 1$ when $m > k$. -/
theorem parksWills_mk_sub_one_div_ne :
    ∃ m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧ (m * k - 1) / (k + 1) ≠ m - 1 :=
  ⟨3, 2, by decide, by decide, by decide⟩

/-- Specialization of the Parks–Wills identity to the sum of the first $m k$ non-zero $k$-bonacci
numbers ($n = m k - 1$) for $m \ge 1$ and $k \ge 1$. -/
theorem kBonacciSum_mul_eq_parksWills_bounds1 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (kBonacciSum k (m * k) : ℤ) =
      ∑ j ∈ Finset.range ((m * k - 1) / (k + 1) + 1),
        (-1 : ℤ) ^ j * (((m * k - 1) - j * k).choose j : ℤ) *
          (2 : ℤ) ^ (m * k - 1 - j * (k + 1)) := by
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  conv_lhs => rw [← Nat.sub_add_cancel hmk]
  exact kBonacciSum_succ_eq_parksWills hk (m * k - 1)

/-- Rational form of the Parks–Wills identity for `kBonacciSum k (m * k)` ($m \ge 1$, $k \ge 1$)
with upper summation index $m - 1$ and factored powers $2^{(m - j) k} \cdot 2^{-j - 1}$. -/
theorem kBonacciSum_mul_eq_parksWills_bounds2 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (kBonacciSum k (m * k) : ℚ) =
      ∑ j ∈ Finset.range m,
        (-1 : ℚ) ^ j * ((((m * k - 1) - j * k).choose j : ℕ) : ℚ) *
          (2 : ℚ) ^ ((m - j) * k) * (2 : ℚ) ^ (-(j : ℤ) - 1) := by
  have h1 := congrArg (Int.cast (R := ℚ)) (kBonacciSum_mul_eq_parksWills_bounds1 hm hk)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat] at h1
  rw [h1]
  have hbound : (m * k - 1) / (k + 1) + 1 ≤ m := by
    have hle := parksWills_mk_sub_one_div_le hm hk
    omega
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hbound) ?_ ?_
  · intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
    have hdiv_lt : (m * k - 1) / (k + 1) < j := by omega
    have hlt_mul : m * k - 1 < j * (k + 1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hdiv_lt
    have hlt_sub : (m * k - 1) - j * k < j := by
      rcases j with _ | j
      · simp at hlt_mul
      · rw [Nat.mul_succ] at hlt_mul
        omega
    rw [Nat.choose_eq_zero_of_lt hlt_sub]
    simp
  · intro j hj
    rw [Finset.mem_range] at hj
    have hj_div : j ≤ (m * k - 1) / (k + 1) := by omega
    have hj_mul : j * (k + 1) ≤ m * k - 1 :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hj_div
    have hj_le_m : j ≤ m := le_trans hj_div (by have := parksWills_mk_sub_one_div_le hm hk; omega)
    have hmk_pos : 1 ≤ m * k := Nat.mul_pos hm hk
    rw [mul_assoc ((-1 : ℚ) ^ j * ((((m * k - 1) - j * k).choose j : ℕ) : ℚ))]
    congr 1
    rw [← zpow_natCast (2 : ℚ) (m * k - 1 - j * (k + 1)),
      ← zpow_natCast (2 : ℚ) ((m - j) * k),
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 1
    rw [Nat.cast_sub hj_mul, Nat.cast_sub hmk_pos]
    push_cast [hj_le_m]
    ring

/-- Index-shift identity $\sum_{j=0}^{m-1} 2^{(m-j)k} = \sum_{i=1}^{m} 2^{(m-i+1)k}$ matching the
powers of $2$ across $0$-based and $1$-based summation bounds. -/
theorem sum_two_pow_mul_sub_reindex (m k : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ℕ) ^ ((m - j) * k) =
      ∑ i ∈ Finset.Icc 1 m, (2 : ℕ) ^ ((m - i + 1) * k) := by
  rw [sum_range_eq_sum_Icc_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have hsub : m - (i - 1) = m - i + 1 := by omega
  rw [hsub]

/-! ### Main Stirling summation theorem and pyramid expansion -/

/-- For $k \ge 1$ and $m \ge 1$, the sum of the first $m k$ non-zero $k$-bonacci numbers is given
by the double sum of unsigned Stirling numbers of the first kind
$$\sum_{i=1}^{m} \sum_{j=1}^{i}
  \frac{2^{(m - i + 1) k} (-1)^{j - 1} k^{j - 1} \genfrac{[}{]}{0pt}{}{i}{j} (m - i + 1)^{j - 1}}
       {(i - 1)!\, 2^i}.$$ -/
theorem kBonacciSum_mul_eq_stirling {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (kBonacciSum k (m * k) : ℚ) =
      ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 i,
        (2 : ℚ) ^ ((m - i + 1) * k) * (-1 : ℚ) ^ (j - 1) * (k : ℚ) ^ (j - 1) *
          (Nat.stirlingFirst i j : ℚ) * ((m - i + 1 : ℕ) : ℚ) ^ (j - 1) /
          (((i - 1).factorial : ℚ) * (2 : ℚ) ^ i) := by
  rw [kBonacciSum_mul_eq_parksWills_bounds2 hm hk, sum_range_eq_sum_Icc_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rcases hi with ⟨hi1, him⟩
  have ha : 1 ≤ m - i + 1 := by omega
  have hsub_m : m - (i - 1) = m - i + 1 := by omega
  have harg : (m * k - 1) - (i - 1) * k = (m - i + 1) * k - 1 := by
    have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
    have hak : 1 ≤ (m - i + 1) * k := Nat.mul_pos ha hk
    have hmul_eq : (m - i + 1) * k + (i - 1) * k = m * k := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have hzpow : (2 : ℚ) ^ (-((i - 1 : ℕ) : ℤ) - 1) = ((2 : ℚ) ^ i)⁻¹ := by
    have hexp : -((i - 1 : ℕ) : ℤ) - 1 = -(i : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hsub_m, harg, hzpow, termwise_choose_eq_stirling_div_factorial hi1 ha hk,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Representation of `kBonacciSum k (m * k)` ($k \ge 1$, $m \ge 1$) via the $mk$-sum rational
coefficient pyramid: row $r$ furnishes the $(r - 1)$-st degree polynomial in $k$ multiplying
$2^{(m - r + 1) k}$. -/
theorem kBonacciSum_mul_eq_pyramidEntry_sum {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (kBonacciSum k (m * k) : ℚ) =
      ∑ r ∈ Finset.Icc 1 m,
        (∑ c ∈ Finset.Icc 1 r, pyramidEntry m r c * (k : ℚ) ^ (r - c)) *
          (2 : ℚ) ^ ((m - r + 1) * k) := by
  rw [kBonacciSum_mul_eq_stirling hk hm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  rcases hr with ⟨hr1, hrm⟩
  rw [Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun c _ => r + 1 - c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_Icc] at hc ⊢
    omega
  · intro c₁ hc₁ c₂ hc₂ h
    rw [Finset.mem_Icc] at hc₁ hc₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨r + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro c hc
    rw [Finset.mem_Icc] at hc
    rw [pyramidEntry_of_mem hr1 hrm hc.1 hc.2]
    have hsub : r + 1 - c - 1 = r - c := by omega
    rw [hsub]
    ring

/-! ### Closed-form specializations for $1k$ through $6k$ partial sums -/

/-- Closed form for the sum of the first $1 \cdot k$ non-zero $k$-bonacci numbers ($k \ge 1$):
$\frac{1}{2} \cdot 2^k$. -/
theorem kBonacciSum_one_mul {k : ℕ} (hk : 1 ≤ k) :
    (kBonacciSum k (1 * k) : ℚ) = (1 / 2 : ℚ) * (2 : ℚ) ^ k := by
  obtain ⟨h11, _⟩ := stirlingFirst_small_values
  rw [kBonacciSum_mul_eq_pyramidEntry_sum hk (by decide)]
  simp only [sum_Icc_one_succ, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
    zero_add]
  norm_num [pyramidEntry_def, pow_mul, Nat.factorial, h11]

/-- Closed form for the sum of the first $2 k$ non-zero $k$-bonacci numbers ($k \ge 1$):
$\frac{1}{2} 4^k + (-\frac{1}{4} k + \frac{1}{4}) 2^k$. -/
theorem kBonacciSum_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (kBonacciSum k (2 * k) : ℚ) =
      (1 / 2 : ℚ) * (4 : ℚ) ^ k + (-(1 / 4 : ℚ) * (k : ℚ) + 1 / 4) * (2 : ℚ) ^ k := by
  obtain ⟨h11, h22, h21, _⟩ := stirlingFirst_small_values
  rw [kBonacciSum_mul_eq_pyramidEntry_sum hk (by decide)]
  simp only [sum_Icc_one_succ, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
    zero_add]
  norm_num [pyramidEntry_def, pow_mul, Nat.factorial, h11, h22, h21]

/-- Closed form for the sum of the first $3 k$ non-zero $k$-bonacci numbers ($k \ge 1$):
$\frac{1}{2} 8^k + (-\frac{1}{2} k + \frac{1}{4}) 4^k
  + (\frac{1}{16} k^2 - \frac{3}{16} k + \frac{1}{8}) 2^k$. -/
theorem kBonacciSum_three_mul {k : ℕ} (hk : 1 ≤ k) :
    (kBonacciSum k (3 * k) : ℚ) =
      (1 / 2 : ℚ) * (8 : ℚ) ^ k + (-(1 / 2 : ℚ) * (k : ℚ) + 1 / 4) * (4 : ℚ) ^ k +
        ((1 / 16 : ℚ) * (k : ℚ) ^ 2 - (3 / 16 : ℚ) * (k : ℚ) + 1 / 8) * (2 : ℚ) ^ k := by
  obtain ⟨h11, h22, h21, h33, h32, h31, _⟩ := stirlingFirst_small_values
  rw [kBonacciSum_mul_eq_pyramidEntry_sum hk (by decide)]
  simp only [sum_Icc_one_succ, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
    zero_add]
  norm_num [pyramidEntry_def, pow_mul, Nat.factorial, h11, h22, h21, h33, h32, h31]
  ring

/-- Closed form for the sum of the first $4 k$ non-zero $k$-bonacci numbers ($k \ge 1$), with the
corrected coefficient $(-\frac{3}{4} k + \frac{1}{4})$ on $8^k$. -/
theorem kBonacciSum_four_mul {k : ℕ} (hk : 1 ≤ k) :
    (kBonacciSum k (4 * k) : ℚ) =
      (1 / 2 : ℚ) * (16 : ℚ) ^ k + (-(3 / 4 : ℚ) * (k : ℚ) + 1 / 4) * (8 : ℚ) ^ k +
        ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (3 / 8 : ℚ) * (k : ℚ) + 1 / 8) * (4 : ℚ) ^ k +
        (-(1 / 96 : ℚ) * (k : ℚ) ^ 3 + (1 / 16 : ℚ) * (k : ℚ) ^ 2 -
          (11 / 96 : ℚ) * (k : ℚ) + 1 / 16) * (2 : ℚ) ^ k := by
  obtain ⟨h11, h22, h21, h33, h32, h31, h44, h43, h42, h41, _⟩ := stirlingFirst_small_values
  rw [kBonacciSum_mul_eq_pyramidEntry_sum hk (by decide)]
  simp only [sum_Icc_one_succ, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
    zero_add]
  norm_num [pyramidEntry_def, pow_mul, Nat.factorial,
    h11, h22, h21, h33, h32, h31, h44, h43, h42, h41]
  ring

/-- Counterexample ($k = 2$) showing that replacing $(-\frac{3}{4} k + \frac{1}{4}) 8^k$ with
$(k + \frac{1}{4}) 8^k$ in the $4 k$ partial-sum formula yields $278$ rather than the true
8-term Fibonacci sum $54$. -/
theorem kBonacciSum_four_mul_ne_verbatim :
    ∃ k : ℕ, 1 ≤ k ∧
      (kBonacciSum k (4 * k) : ℚ) ≠
        (1 / 2 : ℚ) * (16 : ℚ) ^ k + ((k : ℚ) + 1 / 4) * (8 : ℚ) ^ k +
          ((1 / 4 : ℚ) * (k : ℚ) ^ 2 - (3 / 8 : ℚ) * (k : ℚ) + 1 / 8) * (4 : ℚ) ^ k +
          (-(1 / 96 : ℚ) * (k : ℚ) ^ 3 + (1 / 16 : ℚ) * (k : ℚ) ^ 2 -
            (11 / 96 : ℚ) * (k : ℚ) + 1 / 16) * (2 : ℚ) ^ k := by
  refine ⟨2, by decide, ?_⟩
  rw [kBonacciSum_four_mul (by decide)]
  norm_num

/-- Closed form for the sum of the first $5 k$ non-zero $k$-bonacci numbers ($k \ge 1$). -/
theorem kBonacciSum_five_mul {k : ℕ} (hk : 1 ≤ k) :
    (kBonacciSum k (5 * k) : ℚ) =
      (1 / 2 : ℚ) * (32 : ℚ) ^ k + (-(k : ℚ) + 1 / 4) * (16 : ℚ) ^ k +
        ((9 / 16 : ℚ) * (k : ℚ) ^ 2 - (9 / 16 : ℚ) * (k : ℚ) + 1 / 8) * (8 : ℚ) ^ k +
        (-(1 / 12 : ℚ) * (k : ℚ) ^ 3 + (1 / 4 : ℚ) * (k : ℚ) ^ 2 -
          (11 / 48 : ℚ) * (k : ℚ) + 1 / 16) * (4 : ℚ) ^ k +
        ((1 / 768 : ℚ) * (k : ℚ) ^ 4 - (5 / 384 : ℚ) * (k : ℚ) ^ 3 +
          (35 / 768 : ℚ) * (k : ℚ) ^ 2 - (25 / 384 : ℚ) * (k : ℚ) + 1 / 32) * (2 : ℚ) ^ k := by
  obtain ⟨h11, h22, h21, h33, h32, h31, h44, h43, h42, h41,
    h55, h54, h53, h52, h51, _⟩ := stirlingFirst_small_values
  rw [kBonacciSum_mul_eq_pyramidEntry_sum hk (by decide)]
  simp only [sum_Icc_one_succ, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
    zero_add]
  norm_num [pyramidEntry_def, pow_mul, Nat.factorial,
    h11, h22, h21, h33, h32, h31, h44, h43, h42, h41,
    h55, h54, h53, h52, h51]
  ring

/-- Closed form for the sum of the first $6 k$ non-zero $k$-bonacci numbers ($k \ge 1$) matching
all six rows of the $6 k$-sum coefficient pyramid. -/
theorem kBonacciSum_six_mul {k : ℕ} (hk : 1 ≤ k) :
    (kBonacciSum k (6 * k) : ℚ) =
      (1 / 2 : ℚ) * (64 : ℚ) ^ k + (-(5 / 4 : ℚ) * (k : ℚ) + 1 / 4) * (32 : ℚ) ^ k +
        ((k : ℚ) ^ 2 - (3 / 4 : ℚ) * (k : ℚ) + 1 / 8) * (16 : ℚ) ^ k +
        (-(9 / 32 : ℚ) * (k : ℚ) ^ 3 + (9 / 16 : ℚ) * (k : ℚ) ^ 2 -
          (11 / 32 : ℚ) * (k : ℚ) + 1 / 16) * (8 : ℚ) ^ k +
        ((1 / 48 : ℚ) * (k : ℚ) ^ 4 - (5 / 48 : ℚ) * (k : ℚ) ^ 3 +
          (35 / 192 : ℚ) * (k : ℚ) ^ 2 - (25 / 192 : ℚ) * (k : ℚ) + 1 / 32) * (4 : ℚ) ^ k +
        (-(1 / 7680 : ℚ) * (k : ℚ) ^ 5 + (1 / 512 : ℚ) * (k : ℚ) ^ 4 -
          (17 / 1536 : ℚ) * (k : ℚ) ^ 3 + (15 / 512 : ℚ) * (k : ℚ) ^ 2 -
          (137 / 3840 : ℚ) * (k : ℚ) + 1 / 64) * (2 : ℚ) ^ k := by
  obtain ⟨h11, h22, h21, h33, h32, h31, h44, h43, h42, h41,
    h55, h54, h53, h52, h51, h66, h65, h64, h63, h62, h61⟩ := stirlingFirst_small_values
  rw [kBonacciSum_mul_eq_pyramidEntry_sum hk (by decide)]
  simp only [sum_Icc_one_succ, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
    zero_add]
  norm_num [pyramidEntry_def, pow_mul, Nat.factorial,
    h11, h22, h21, h33, h32, h31, h44, h43, h42, h41,
    h55, h54, h53, h52, h51, h66, h65, h64, h63, h62, h61]
  ring

/-! ### Tribonacci intended-domain benchmark -/

/-- Concrete benchmark for $k = 3$ (tribonacci) and $m = 4$: the first $12$ non-zero tribonacci
numbers ($1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504$) sum to $1104$, agreeing with the double
Stirling summation formula. -/
theorem tribonacci_four_mul_benchmark :
    kBonacciSum 3 12 = 1104 ∧
      (∑ i ∈ Finset.Icc 1 4, ∑ j ∈ Finset.Icc 1 i,
        (2 : ℚ) ^ ((4 - i + 1) * 3) * (-1 : ℚ) ^ (j - 1) * (3 : ℚ) ^ (j - 1) *
          (Nat.stirlingFirst i j : ℚ) * ((4 - i + 1 : ℕ) : ℚ) ^ (j - 1) /
          (((i - 1).factorial : ℚ) * (2 : ℚ) ^ i)) = 1104 := by
  have hsum_rat : (kBonacciSum 3 (4 * 3) : ℚ) = 1104 := by
    rw [kBonacciSum_four_mul (by decide)]
    norm_num
  have hsum_nat : kBonacciSum 3 12 = 1104 := by
    exact_mod_cast hsum_rat
  refine ⟨hsum_nat, ?_⟩
  have hst := kBonacciSum_mul_eq_stirling (k := 3) (m := 4) (by decide) (by decide)
  simpa only [Nat.cast_ofNat] using hst.symm.trans hsum_rat

end Papers.arxiv_2407_18355
