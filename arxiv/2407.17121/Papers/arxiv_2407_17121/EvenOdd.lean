module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Gurin, "Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3",
arXiv:2407.17121 (dated 2025-06-30), https://arxiv.org/abs/2407.17121. Original paper copyright
(c) 2025 Nikita Gurin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_17121.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Even and Odd Nested Power-Sum Representations

Formalization of Section 2 ("Even and Odd Representations") of Nikita Gurin, *"Integer Powers
Expressed as Nested Sums of Lower Powers modulo 2, 3"* (`arXiv:2407.17121`, dated `2025-06-30`),
establishing the parity-sensitive nested power-sum identity expressing $x^n$ as $x$ plus a linear
combination of nested double sums $\sum_{k=1}^{x-1}\sum_{j=1}^k j^{n-2s}$ over exponents of the
same parity as $n$, together with all intermediate regrouping and alternating-factorial lemmas and
the numerical example for $x = 5, n = 7$.

## Main declarations

- `Papers.arxiv_2407_17121.evenOddUpperBound`, `Papers.arxiv_2407_17121.evenOddUpperBound_def`,
  `evenOddUpperBound_eq_div_two`, `evenOddUpperBound_of_even`,
  `Papers.arxiv_2407_17121.evenOddUpperBound_of_odd`: upper summation bound $m$ ($n/2$ for even $n$,
  $(n-1)/2$ for odd $n$) and its evaluation lemmas.
- `Papers.arxiv_2407_17121.succ_pow_sub_pow_sub_one_eq_sum`,
  `Papers.arxiv_2407_17121.pow_sub_eq_nested_sum_binomial`,
  `pow_eq_add_sum_regrouped_rat`: binomial expansion, nested difference-of-powers
  expansion, and regrouped rational power-sum identity.
- `Papers.arxiv_2407_17121.odd_alternating_factorial_sum_peel`,
  `odd_alternating_factorial_sum_eq_zero`: endpoint-peeling invariant $P(t)$ and
  vanishing of the alternating reciprocal-factorial sum for odd $r = 2s + 1$.
- `Papers.arxiv_2407_17121.even_alternating_factorial_sum_step_rhs`,
  `Papers.arxiv_2407_17121.even_alternating_factorial_sum_bridge`,
  `Papers.arxiv_2407_17121.even_alternating_factorial_sum_split`,
  `even_alternating_factorial_sum_eq`: algebraic step identities and inductive
  evaluation $\sum_{i=1}^{2s-1} \frac{(-1)^{2s+1-i}}{i!(2s-i)!} = \frac{2}{(2s)!}$ for even
  $r = 2s$.
- `Papers.arxiv_2407_17121.pow_eq_add_nested_sum_even_odd_rat`,
  `Papers.arxiv_2407_17121.pow_eq_add_nested_sum_even_odd`,
  `pow_eq_add_nested_sum_even_odd_nat`: even/odd nested power-sum representation
  over `ℚ`, `ℤ`, and `ℕ`.
- `Papers.arxiv_2407_17121.example_five_pow_seven`: numerical verification of the representation at
  $x = 5, n = 7$.

## Source correspondence

- Source file (in `arXiv:2407.17121`, `arXiv:2407.17121` dated `2025-06-30`):
  `Integer_Powers_Expressed_as_Nested_Sums_of_Lower_Powers_modulo_2,_3.tex`, Section 2 (`L84-264`):
  - `L88-93` (Theorem 2.1, Identity (3)): `Papers.arxiv_2407_17121.evenOddUpperBound`,
    `evenOddUpperBound_def`, `evenOddUpperBound_eq_div_two`,
    `evenOddUpperBound_of_even`, `evenOddUpperBound_of_odd`,
    `Papers.arxiv_2407_17121.pow_eq_add_nested_sum_even_odd_rat`,
    `Papers.arxiv_2407_17121.pow_eq_add_nested_sum_even_odd`,
    `Papers.arxiv_2407_17121.pow_eq_add_nested_sum_even_odd_nat`.
  - `L99-105` (Example, $x = 5, n = 7$): `Papers.arxiv_2407_17121.example_five_pow_seven`.
  - `L112`: `Papers.arxiv_2407_17121.succ_pow_sub_pow_sub_one_eq_sum`.
  - `L115-127` (Identity (4)): `Papers.arxiv_2407_17121.pow_sub_eq_nested_sum_binomial`.
  - `L155-163` (Identity (5)): `Papers.arxiv_2407_17121.pow_eq_add_sum_regrouped_rat`.
  - `L166-202` (Case 1, $r = 2s+1$, invariant $P(t)$):
    `Papers.arxiv_2407_17121.odd_alternating_factorial_sum_peel`,
    `Papers.arxiv_2407_17121.odd_alternating_factorial_sum_eq_zero`.
  - `L216` (Identity (6)): `Papers.arxiv_2407_17121.even_alternating_factorial_sum_step_rhs`.
  - `L218` (Identity (7)): `Papers.arxiv_2407_17121.even_alternating_factorial_sum_bridge`.
  - `L220-223` (Identity (8)): `Papers.arxiv_2407_17121.even_alternating_factorial_sum_split`.
  - `L206-239` (Case 2, $r = 2s$): `Papers.arxiv_2407_17121.even_alternating_factorial_sum_eq`.
-/

public section

open scoped Nat

namespace Papers.arxiv_2407_17121

/-! ### 1. Upper Summation Bound -/

/-- Upper summation bound in the even/odd nested power-sum representation: `n / 2` when `n` is
even and `(n - 1) / 2` when `n` is odd. -/
def evenOddUpperBound (n : ℕ) : ℕ :=
  if Even n then n / 2 else (n - 1) / 2

/-- Definitional unfolding lemma for `evenOddUpperBound`. -/
theorem evenOddUpperBound_def (n : ℕ) :
    evenOddUpperBound n = if Even n then n / 2 else (n - 1) / 2 :=
  (rfl)

/-- Over `ℕ`, `evenOddUpperBound n` agrees with integer division `n / 2` for every parity. -/
@[simp, grind =]
theorem evenOddUpperBound_eq_div_two (n : ℕ) : evenOddUpperBound n = n / 2 := by
  rw [evenOddUpperBound_def]
  split_ifs with hn
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    omega

/-- Evaluation of `evenOddUpperBound` on an even natural number. -/
theorem evenOddUpperBound_of_even {n : ℕ} (hn : Even n) : evenOddUpperBound n = n / 2 := by
  rw [evenOddUpperBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Evaluation of `evenOddUpperBound` on an odd natural number. -/
theorem evenOddUpperBound_of_odd {n : ℕ} (hn : Odd n) :
    evenOddUpperBound n = (n - 1) / 2 := by
  rw [evenOddUpperBound_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

/-! ### 2. Binomial Expansion and Regrouping -/

/-- Binomial expansion of `(k + 1) ^ n - (k ^ n + 1)` into descending powers `k ^ (n - ε)` for
`1 ≤ ε ≤ n - 1` when `0 < n`. -/
theorem succ_pow_sub_pow_sub_one_eq_sum (k : ℤ) (n : ℕ) (hn : 0 < n) :
    (k + 1) ^ n - (k ^ n + 1) =
      ∑ ε ∈ Finset.Icc 1 (n - 1), (n.choose ε : ℤ) * k ^ (n - ε) := by
  have hbinom := add_pow (1 : ℤ) k n
  rw [add_comm (1 : ℤ) k] at hbinom
  have hsplit :
      ∑ ε ∈ Finset.range (n + 1), (1 : ℤ) ^ ε * k ^ (n - ε) * (n.choose ε : ℤ) =
        k ^ n + (∑ ε ∈ Finset.Icc 1 (n - 1), (n.choose ε : ℤ) * k ^ (n - ε)) + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hn]
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hIco : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, hn1]
    rw [hIco]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      one_pow, Nat.sub_self, Nat.choose_self]
    have hcomm :
        ∑ ε ∈ Finset.Icc 1 (n - 1), k ^ (n - ε) * (n.choose ε : ℤ) =
          ∑ ε ∈ Finset.Icc 1 (n - 1), (n.choose ε : ℤ) * k ^ (n - ε) := by
      refine Finset.sum_congr rfl fun ε _ ↦ mul_comm _ _
    rw [hcomm]
  rw [hbinom, hsplit]
  ring

/-- Nested binomial difference-of-powers expansion of `k ^ (n - ε)` for `0 ≤ k` and
`1 ≤ ε ≤ n - 1`, derived from `pow_eq_sum_sub_pred`. -/
theorem pow_sub_eq_nested_sum_binomial (k : ℤ) (hk : 0 ≤ k) (n ε : ℕ) (hε1 : 1 ≤ ε)
    (hεn : ε ≤ n - 1) :
    k ^ (n - ε) =
      ∑ j ∈ Finset.Icc (1 : ℤ) k,
        ∑ lam ∈ Finset.Icc 1 (n - ε),
          (-1 : ℤ) ^ (lam + 1) * ((n - ε).choose lam : ℤ) * j ^ (n - ε - lam) := by
  have hm : 0 < n - ε := by omega
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · simp [hm.ne']
  · have hpred := pow_eq_sum_sub_pred k hkpos (n - ε) hm
    rw [hpred]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbinom := add_pow (-1 : ℤ) j (n - ε)
    have hj : (-1 : ℤ) + j = j - 1 := by ring
    rw [hj, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n - ε)), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc] at hbinom
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      mul_one] at hbinom
    rw [hbinom, sub_add_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [pow_succ' (-1 : ℤ) lam]
    ring

private lemma nat_choose_cast_rat {m k : ℕ} (hk : k ≤ m) :
    (m.choose k : ℚ) = (m ! : ℚ) / ((k ! : ℚ) * ((m - k)! : ℚ)) := by
  have hnat : m.choose k * k ! * (m - k)! = m ! := Nat.choose_mul_factorial_mul_factorial hk
  have hnz : (k ! : ℚ) * ((m - k)! : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hnz]
  have hcast : (m.choose k : ℚ) * (k ! : ℚ) * ((m - k)! : ℚ) = (m ! : ℚ) := by
    exact_mod_cast hnat
  linarith

private lemma choose_mul_choose_rat {n r i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r - 1) (hr : r ≤ n) :
    (n.choose i : ℚ) * ((n - i).choose (r - i) : ℚ) =
      ((n ! : ℚ) / ((n - r)! : ℚ)) * (1 / ((i ! : ℚ) * ((r - i)! : ℚ))) := by
  rw [nat_choose_cast_rat (by omega : i ≤ n),
    nat_choose_cast_rat (by omega : r - i ≤ n - i),
    show n - i - (r - i) = n - r by omega]
  have hi_nz : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hni_nz : ((n - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hri_nz : ((r - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnr_nz : ((n - r)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private lemma sum_Icc_sum_Icc_eq_sum_Icc_sum_Icc (n : ℕ) (g : ℕ → ℕ → ℚ) :
    (∑ ε ∈ Finset.Icc 1 (n - 1), ∑ lam ∈ Finset.Icc 1 (n - ε), g (ε + lam) ε) =
      ∑ r ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 1 (r - 1), g r i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 - q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
    omega
  · intro ⟨ε, lam⟩ _
    simp
  · intro ⟨r, i⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    simp [show i + (r - i) = r by omega]
  · intro _ _
    rfl

/-- Regrouped rational nested power-sum identity, obtained by inserting the nested binomial
expansion into the base representation and collecting `j ^ (n - r)` terms by `r = ε + λ`. -/
theorem pow_eq_add_sum_regrouped_rat (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    (x : ℚ) ^ n =
      (x : ℚ) +
        ∑ r ∈ Finset.Icc 2 n,
          ((n ! : ℚ) / ((n - r)! : ℚ)) *
            (∑ i ∈ Finset.Icc 1 (r - 1),
              (-1 : ℚ) ^ (r - i + 1) / ((i ! : ℚ) * ((r - i)! : ℚ))) *
            ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ (n - r) := by
  have hbase :
      x ^ n =
        x +
          ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
            ∑ ε ∈ Finset.Icc 1 (n - 1),
              ∑ j ∈ Finset.Icc (1 : ℤ) k,
                ∑ lam ∈ Finset.Icc 1 (n - ε),
                  (n.choose ε : ℤ) *
                    ((-1 : ℤ) ^ (lam + 1) * ((n - ε).choose lam : ℤ) *
                      j ^ (n - ε - lam)) := by
    rw [pow_eq_add_sum_succ_sub x hx n hn]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [succ_pow_sub_pow_sub_one_eq_sum k n hn]
    refine Finset.sum_congr rfl fun ε hε ↦ ?_
    rw [Finset.mem_Icc] at hε
    rw [pow_sub_eq_nested_sum_binomial k (by omega) n ε hε.1 hε.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hrat := congrArg (Int.cast (R := ℚ)) hbase
  push_cast at hrat
  rw [hrat]
  congr 1
  have hreidx :
      (∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
        ∑ ε ∈ Finset.Icc 1 (n - 1),
          ∑ j ∈ Finset.Icc (1 : ℤ) k,
            ∑ lam ∈ Finset.Icc 1 (n - ε),
              (n.choose ε : ℚ) *
                ((-1 : ℚ) ^ (lam + 1) * ((n - ε).choose lam : ℚ) *
                  (j : ℚ) ^ (n - ε - lam))) =
        ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
          ∑ r ∈ Finset.Icc 2 n,
            ∑ j ∈ Finset.Icc (1 : ℤ) k,
              ((n ! : ℚ) / ((n - r)! : ℚ)) *
                (∑ i ∈ Finset.Icc 1 (r - 1),
                  (-1 : ℚ) ^ (r - i + 1) / ((i ! : ℚ) * ((r - i)! : ℚ))) *
                (j : ℚ) ^ (n - r) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner :
        (∑ j ∈ Finset.Icc (1 : ℤ) k,
          ∑ ε ∈ Finset.Icc 1 (n - 1),
            ∑ lam ∈ Finset.Icc 1 (n - ε),
              (n.choose ε : ℚ) *
                ((-1 : ℚ) ^ (lam + 1) * ((n - ε).choose lam : ℚ) *
                  (j : ℚ) ^ (n - ε - lam))) =
          ∑ j ∈ Finset.Icc (1 : ℤ) k,
            ∑ r ∈ Finset.Icc 2 n,
              ((n ! : ℚ) / ((n - r)! : ℚ)) *
                (∑ i ∈ Finset.Icc 1 (r - 1),
                  (-1 : ℚ) ^ (r - i + 1) / ((i ! : ℚ) * ((r - i)! : ℚ))) *
                (j : ℚ) ^ (n - r) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmatch :
          (∑ ε ∈ Finset.Icc 1 (n - 1),
            ∑ lam ∈ Finset.Icc 1 (n - ε),
              (n.choose ε : ℚ) *
                ((-1 : ℚ) ^ (lam + 1) * ((n - ε).choose lam : ℚ) *
                  (j : ℚ) ^ (n - ε - lam))) =
            ∑ ε ∈ Finset.Icc 1 (n - 1),
              ∑ lam ∈ Finset.Icc 1 (n - ε),
                (n.choose ε : ℚ) *
                  ((-1 : ℚ) ^ (ε + lam - ε + 1) * ((n - ε).choose (ε + lam - ε) : ℚ) *
                    (j : ℚ) ^ (n - (ε + lam))) := by
        refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
      rw [hmatch, sum_Icc_sum_Icc_eq_sum_Icc_sum_Icc n
        (fun r i ↦ (n.choose i : ℚ) *
          ((-1 : ℚ) ^ (r - i + 1) * ((n - i).choose (r - i) : ℚ) * (j : ℚ) ^ (n - r)))]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [mul_assoc ((n ! : ℚ) / ((n - r)! : ℚ)), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hcoeff := choose_mul_choose_rat hi.1 hi.2 hr.2
      calc
        (n.choose i : ℚ) *
            ((-1 : ℚ) ^ (r - i + 1) * ((n - i).choose (r - i) : ℚ) * (j : ℚ) ^ (n - r)) =
            ((n.choose i : ℚ) * ((n - i).choose (r - i) : ℚ)) *
              ((-1 : ℚ) ^ (r - i + 1) * (j : ℚ) ^ (n - r)) := by ring
        _ = ((n ! : ℚ) / ((n - r)! : ℚ)) *
              ((-1 : ℚ) ^ (r - i + 1) / ((i ! : ℚ) * ((r - i)! : ℚ)) * (j : ℚ) ^ (n - r)) := by
            rw [hcoeff]
            ring
    rw [hinner, Finset.sum_comm]
  rw [hreidx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [← Finset.mul_sum]

/-! ### 3. Odd-Index Vanishing (Case 1) -/

private lemma odd_alternating_factorial_sum_peel_step (s t : ℕ) :
    (∑ i ∈ Finset.Icc (1 + t) (2 * s - t),
        (-1 : ℚ) ^ (2 * s + 2 - i) / ((i ! : ℚ) * ((2 * s + 1 - i)! : ℚ))) =
      ∑ i ∈ Finset.Icc (1 + (t + 1)) (2 * s - (t + 1)),
        (-1 : ℚ) ^ (2 * s + 2 - i) / ((i ! : ℚ) * ((2 * s + 1 - i)! : ℚ)) := by
  by_cases hts : t < s
  · have hle1 : 1 + t ≤ 2 * s - t := by omega
    have hmem : 1 + t ∉ Finset.Icc (1 + t + 1) (2 * s - t) := by simp
    have hleft :
        Finset.Icc (1 + t) (2 * s - t) = insert (1 + t) (Finset.Icc (1 + t + 1) (2 * s - t)) :=
      (Finset.insert_Icc_add_one_left_eq_Icc hle1).symm
    rw [hleft, Finset.sum_insert hmem]
    have htop : 2 * s - t = (2 * s - (t + 1)) + 1 := by omega
    have hright :
        Finset.Icc (1 + t + 1) (2 * s - t) =
          Finset.Icc (1 + t + 1) ((2 * s - (t + 1)) + 1) := by
      rw [htop]
    rw [hright, Finset.sum_Icc_succ_top (by omega : 1 + t + 1 ≤ (2 * s - (t + 1)) + 1), ← htop]
    have hp1 : 2 * s + 2 - (1 + t) = 2 * s + 1 - t := by omega
    have hf1 : 2 * s + 1 - (1 + t) = 2 * s - t := by omega
    have hp2 : 2 * s + 2 - (2 * s - t) = 2 + t := by omega
    have hf2 : 2 * s + 1 - (2 * s - t) = 1 + t := by omega
    have hpair :
        (-1 : ℚ) ^ (2 * s + 2 - (1 + t)) / (((1 + t)! : ℚ) * ((2 * s + 1 - (1 + t))! : ℚ)) +
          (-1 : ℚ) ^ (2 * s + 2 - (2 * s - t)) /
            (((2 * s - t)! : ℚ) * ((2 * s + 1 - (2 * s - t))! : ℚ)) = 0 := by
      rw [hp1, hf1, hp2, hf2]
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hodd : Odd (2 * s + 1 - (m + m)) := ⟨s - m, by omega⟩
        have heven : Even (2 + (m + m)) := ⟨1 + m, by omega⟩
        rw [hodd.neg_one_pow, heven.neg_one_pow]
        ring
      · have heven : Even (2 * s + 1 - (2 * m + 1)) := ⟨s - m, by omega⟩
        have hodd : Odd (2 + (2 * m + 1)) := ⟨m + 1, by omega⟩
        rw [heven.neg_one_pow, hodd.neg_one_pow]
        ring
    have hmid : 1 + (t + 1) = 1 + t + 1 := by omega
    rw [← hmid]
    linarith
  · have he1 : Finset.Icc (1 + t) (2 * s - t) = ∅ := Finset.Icc_eq_empty (by omega)
    have he2 : Finset.Icc (1 + (t + 1)) (2 * s - (t + 1)) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he1, he2]

/-- Endpoint-peeling invariant `P(t)` for odd `2 * s + 1`: peeling `t` symmetric endpoint pairs
from `Finset.Icc 1 (2 * s)` preserves the alternating reciprocal-factorial sum. -/
theorem odd_alternating_factorial_sum_peel (s t : ℕ) (hs : 0 < s) :
    ∑ i ∈ Finset.Icc 1 (2 * s),
        (-1 : ℚ) ^ (2 * s + 2 - i) / ((i ! : ℚ) * ((2 * s + 1 - i)! : ℚ)) =
      ∑ i ∈ Finset.Icc (1 + t) (2 * s - t),
        (-1 : ℚ) ^ (2 * s + 2 - i) / ((i ! : ℚ) * ((2 * s + 1 - i)! : ℚ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · have hle : 1 < 2 * s := by omega
      have hleft : Finset.Icc 1 (2 * s) = insert 1 (Finset.Icc 2 (2 * s)) :=
        (Finset.insert_Icc_add_one_left_eq_Icc hle.le).symm
      have hmem : 1 ∉ Finset.Icc 2 (2 * s) := by simp
      have htop : 2 * s = (2 * s - 1) + 1 := by omega
      have hright : Finset.Icc 2 (2 * s) = Finset.Icc 2 ((2 * s - 1) + 1) := by
        congr 1
      rw [hleft, Finset.sum_insert hmem, hright,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ (2 * s - 1) + 1), ← htop]
      have hpair :
          (-1 : ℚ) ^ (2 * s + 2 - 1) / ((1 ! : ℚ) * ((2 * s + 1 - 1)! : ℚ)) +
            (-1 : ℚ) ^ (2 * s + 2 - 2 * s) /
              (((2 * s)! : ℚ) * ((2 * s + 1 - 2 * s)! : ℚ)) = 0 := by
        have hp1 : 2 * s + 2 - 1 = 2 * s + 1 := by omega
        have hf1 : 2 * s + 1 - 1 = 2 * s := by omega
        have hp2 : 2 * s + 2 - 2 * s = 2 := by omega
        have hf2 : 2 * s + 1 - 2 * s = 1 := by omega
        have hodd : Odd (2 * s + 1) := ⟨s, rfl⟩
        rw [hp1, hf1, hp2, hf2, hodd.neg_one_pow]
        norm_num
        ring
      rw [show 1 + (0 + 1) = 2 by omega, show 2 * s - (0 + 1) = 2 * s - 1 by omega]
      linarith
    · exact ih.trans (odd_alternating_factorial_sum_peel_step s t)

/-- Vanishing of the alternating reciprocal-factorial sum for odd `2 * s + 1` (`0 < s`),
obtained by taking `t = s` in `odd_alternating_factorial_sum_peel`. -/
theorem odd_alternating_factorial_sum_eq_zero (s : ℕ) (hs : 0 < s) :
    ∑ i ∈ Finset.Icc 1 (2 * s),
        (-1 : ℚ) ^ (2 * s + 2 - i) / ((i ! : ℚ) * ((2 * s + 1 - i)! : ℚ)) = 0 := by
  rw [odd_alternating_factorial_sum_peel s s hs, Finset.Icc_eq_empty (by omega),
    Finset.sum_empty]

/-! ### 4. Even-Index Evaluation (Case 2) -/

/-- Algebraic induction-step identity for the right-hand side of the alternating
reciprocal-factorial identity at even indices. -/
theorem even_alternating_factorial_sum_step_rhs (s : ℕ)
    (ih : ∑ i ∈ Finset.Icc 1 (2 * s - 1),
        (-1 : ℚ) ^ (2 * s + 1 - i) / ((i ! : ℚ) * ((2 * s - i)! : ℚ)) =
      2 / ((2 * s)! : ℚ)) :
    (∑ i ∈ Finset.Icc 1 (2 * s - 1),
        (-1 : ℚ) ^ (2 * s + 1 - i) / ((i ! : ℚ) * ((2 * s - i)! : ℚ))) +
      2 * (1 - ((2 * s + 1 : ℚ) * (2 * s + 2))) / ((2 * s + 2)! : ℚ) =
    2 / ((2 * s + 2)! : ℚ) := by
  rw [ih]
  have hfac : ((2 * s + 2)! : ℚ) = (2 * (s : ℚ) + 2) * (2 * (s : ℚ) + 1) * ((2 * s)! : ℚ) := by
    have hnat : (2 * s + 2)! = (2 * s + 2) * (2 * s + 1) * (2 * s)! := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    exact_mod_cast hnat
  have hnz : ((2 * s)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  field_simp
  ring

private lemma sum_Icc_neg_one_pow_mul_choose (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Icc 1 (m - 1), (-1 : ℚ) ^ (1 + i) * (m.choose i : ℚ) = 1 + (-1 : ℚ) ^ m := by
  have hbinom := add_pow (-1 : ℚ) (1 : ℚ) m
  have hzero : (-1 : ℚ) + 1 = 0 := by norm_num
  rw [hzero, zero_pow (by omega : m ≠ 0), Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (by omega : 0 < m)] at hbinom
  have hm1 : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hm1] at hbinom
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one,
    Nat.sub_self, Nat.choose_self] at hbinom
  have hneg :
      ∑ i ∈ Finset.Icc 1 (m - 1), (-1 : ℚ) ^ (1 + i) * (m.choose i : ℚ) =
        -∑ i ∈ Finset.Icc 1 (m - 1), (-1 : ℚ) ^ i * (m.choose i : ℚ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add]
    ring
  rw [hneg]
  linarith

private lemma two_s_add_two_sub_i_factorial_rat {s i : ℕ} (hi : i ≤ 2 * s - 1) (hs : 0 < s) :
    ((2 * s + 2 - i)! : ℚ) =
      (2 * (s : ℚ) - (i : ℚ) + 2) * (2 * (s : ℚ) - (i : ℚ) + 1) * ((2 * s - i)! : ℚ) := by
  have hnat : (2 * s + 2 - i)! = (2 * s + 2 - i) * (2 * s + 1 - i) * (2 * s - i)! := by
    rw [show 2 * s + 2 - i = (2 * s + 1 - i) + 1 by omega, Nat.factorial_succ,
      show 2 * s + 1 - i = (2 * s - i) + 1 by omega, Nat.factorial_succ, mul_assoc]
  have hcast := congrArg (Nat.cast (R := ℚ)) hnat
  push_cast [show i ≤ 2 * s by omega, show i ≤ 2 * s + 1 by omega,
    show i ≤ 2 * s + 2 by omega] at hcast
  rw [hcast]
  ring

/-- Polynomial-weighted alternating factorial identity used in the inductive step for even
indices `0 < s`. -/
theorem even_alternating_factorial_sum_bridge (s : ℕ) (hs : 0 < s) :
    (-1 : ℚ) / (((2 * s)! : ℚ) * (2 ! : ℚ)) +
      (1 : ℚ) / (((2 * s + 1)! : ℚ) * (1 ! : ℚ)) +
      2 * (((2 * s + 1 : ℚ) * (2 * s + 2)) - 1) / ((2 * s + 2)! : ℚ) =
    ∑ i ∈ Finset.Icc 1 (2 * s - 1),
      (-1 : ℚ) ^ (1 + i) *
          (((2 * s : ℚ) - (i : ℚ)) ^ 2 + 3 * ((2 * s : ℚ) - (i : ℚ)) + 1) /
        ((i ! : ℚ) * ((2 * s + 2 - i)! : ℚ)) := by
  have hfac1 : ((2 * s + 2)! : ℚ) = (2 * (s : ℚ) + 2) * (2 * (s : ℚ) + 1) * ((2 * s)! : ℚ) := by
    have hnat : (2 * s + 2)! = (2 * s + 2) * (2 * s + 1) * (2 * s)! := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    exact_mod_cast hnat
  have hfac_nz : ((2 * s + 2)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hfac_nz
  rw [Finset.mul_sum]
  have hterms :
      (∑ i ∈ Finset.Icc 1 (2 * s - 1),
        ((2 * s + 2)! : ℚ) *
          ((-1 : ℚ) ^ (1 + i) *
              (((2 * s : ℚ) - (i : ℚ)) ^ 2 + 3 * ((2 * s : ℚ) - (i : ℚ)) + 1) /
            ((i ! : ℚ) * ((2 * s + 2 - i)! : ℚ)))) =
        (2 * (s : ℚ) + 2) * (2 * (s : ℚ) + 1) *
            (∑ i ∈ Finset.Icc 1 (2 * s - 1), (-1 : ℚ) ^ (1 + i) * ((2 * s).choose i : ℚ)) -
          ∑ i ∈ Finset.Icc 1 (2 * s - 1), (-1 : ℚ) ^ (1 + i) * ((2 * s + 2).choose i : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [nat_choose_cast_rat (by omega : i ≤ 2 * s),
      nat_choose_cast_rat (by omega : i ≤ 2 * s + 2),
      hfac1, two_s_add_two_sub_i_factorial_rat hi.2 hs]
    set a : ℚ := 2 * (s : ℚ) - (i : ℚ)
    have ha : 0 < a := by
      have hlt : i < 2 * s := by omega
      have hcast : (i : ℚ) < 2 * (s : ℚ) := by exact_mod_cast hlt
      dsimp [a]
      linarith
    have hi_nz : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsi_nz : ((2 * s - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ha1 : a + 1 ≠ 0 := by positivity
    have ha2 : a + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hterms]
  have hs1 := sum_Icc_neg_one_pow_mul_choose (2 * s) (by omega)
  have heven2s : Even (2 * s) := ⟨s, by omega⟩
  rw [heven2s.neg_one_pow] at hs1
  have hs2 := sum_Icc_neg_one_pow_mul_choose (2 * s + 2) (by omega)
  have heven2s2 : Even (2 * s + 2) := ⟨s + 1, by omega⟩
  rw [heven2s2.neg_one_pow, show 2 * s + 2 - 1 = 2 * s + 1 by omega] at hs2
  have hpeel :
      ∑ i ∈ Finset.Icc 1 (2 * s + 1), (-1 : ℚ) ^ (1 + i) * ((2 * s + 2).choose i : ℚ) =
        (∑ i ∈ Finset.Icc 1 (2 * s - 1), (-1 : ℚ) ^ (1 + i) * ((2 * s + 2).choose i : ℚ)) +
          (-1 : ℚ) ^ (1 + 2 * s) * ((2 * s + 2).choose (2 * s) : ℚ) +
          (-1 : ℚ) ^ (1 + (2 * s + 1)) * ((2 * s + 2).choose (2 * s + 1) : ℚ) := by
    have htop2 : 2 * s = (2 * s - 1) + 1 := by omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * s + 1)]
    conv_lhs =>
      lhs
      rw [htop2, Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * s - 1) + 1), ← htop2]
  have hc2s :
      ((2 * s + 2).choose (2 * s) : ℚ) = ((2 * s + 2)! : ℚ) / (((2 * s)! : ℚ) * (2 ! : ℚ)) := by
    rw [nat_choose_cast_rat (by omega : 2 * s ≤ 2 * s + 2), show 2 * s + 2 - 2 * s = 2 by omega]
  have hc2s1 :
      ((2 * s + 2).choose (2 * s + 1) : ℚ) =
        ((2 * s + 2)! : ℚ) / (((2 * s + 1)! : ℚ) * (1 ! : ℚ)) := by
    rw [nat_choose_cast_rat (by omega : 2 * s + 1 ≤ 2 * s + 2),
      show 2 * s + 2 - (2 * s + 1) = 1 by omega]
  have hodd_pow : Odd (1 + 2 * s) := ⟨s, by omega⟩
  have heven_pow : Even (1 + (2 * s + 1)) := ⟨s + 1, by omega⟩
  rw [hpeel, hodd_pow.neg_one_pow, heven_pow.neg_one_pow] at hs2
  have hsub_sum :
      ∑ i ∈ Finset.Icc 1 (2 * s - 1), (-1 : ℚ) ^ (1 + i) * ((2 * s + 2).choose i : ℚ) =
        2 + ((2 * s + 2).choose (2 * s) : ℚ) - ((2 * s + 2).choose (2 * s + 1) : ℚ) := by
    linarith
  rw [hs1, hsub_sum, hc2s, hc2s1]
  have h2s_nz : ((2 * s)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2s1_nz : ((2 * s + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

/-- Splitting the polynomial-weighted alternating factorial sum into the difference of the `2 * s`
and `2 * s + 2` sums over `1 ≤ i ≤ 2 * s - 1`. -/
theorem even_alternating_factorial_sum_split (s : ℕ) :
    (∑ i ∈ Finset.Icc 1 (2 * s - 1),
        (-1 : ℚ) ^ (1 + i) *
            (((2 * s : ℚ) - (i : ℚ)) ^ 2 + 3 * ((2 * s : ℚ) - (i : ℚ)) + 1) /
          ((i ! : ℚ) * ((2 * s + 2 - i)! : ℚ))) =
      (∑ i ∈ Finset.Icc 1 (2 * s - 1),
          (-1 : ℚ) ^ (2 * s + 1 - i) / ((i ! : ℚ) * ((2 * s - i)! : ℚ))) -
        (∑ i ∈ Finset.Icc 1 (2 * s - 1),
          (-1 : ℚ) ^ (2 * s + 3 - i) / ((i ! : ℚ) * ((2 * s + 2 - i)! : ℚ))) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hspos : 0 < s := by omega
  have hs1 : (-1 : ℚ) ^ (2 * s + 1 - i) = (-1 : ℚ) ^ (1 + i) := by
    have hmul : (-1 : ℚ) ^ (1 + i) * (-1 : ℚ) ^ (2 * s + 1 - i) = 1 := by
      rw [← pow_add, show 1 + i + (2 * s + 1 - i) = 2 * (s + 1) by omega, pow_mul]
      norm_num
    have hsq : (-1 : ℚ) ^ (1 + i) * (-1 : ℚ) ^ (1 + i) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    exact mul_left_cancel₀ (pow_ne_zero (1 + i) (by norm_num)) (hmul.trans hsq.symm)
  have hs2 : (-1 : ℚ) ^ (2 * s + 3 - i) = (-1 : ℚ) ^ (1 + i) := by
    have hmul : (-1 : ℚ) ^ (1 + i) * (-1 : ℚ) ^ (2 * s + 3 - i) = 1 := by
      rw [← pow_add, show 1 + i + (2 * s + 3 - i) = 2 * (s + 2) by omega, pow_mul]
      norm_num
    have hsq : (-1 : ℚ) ^ (1 + i) * (-1 : ℚ) ^ (1 + i) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    exact mul_left_cancel₀ (pow_ne_zero (1 + i) (by norm_num)) (hmul.trans hsq.symm)
  rw [hs1, hs2, two_s_add_two_sub_i_factorial_rat hi.2 hspos]
  set a : ℚ := 2 * (s : ℚ) - (i : ℚ)
  have ha : 0 < a := by
    have hlt : i < 2 * s := by omega
    have hcast : (i : ℚ) < 2 * (s : ℚ) := by exact_mod_cast hlt
    dsimp [a]
    linarith
  have hi_nz : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsi_nz : ((2 * s - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha1 : a + 1 ≠ 0 := by positivity
  have ha2 : a + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Evaluation of the alternating reciprocal-factorial sum for even indices `2 * s` (`0 < s`),
proved by induction from `s = 1`. -/
theorem even_alternating_factorial_sum_eq (s : ℕ) (hs : 0 < s) :
    ∑ i ∈ Finset.Icc 1 (2 * s - 1),
        (-1 : ℚ) ^ (2 * s + 1 - i) / ((i ! : ℚ) * ((2 * s - i)! : ℚ)) =
      2 / ((2 * s)! : ℚ) := by
  induction s, hs using Nat.le_induction with
  | base =>
    simp [Nat.factorial]
  | succ s hs' ih =>
    have h6 := even_alternating_factorial_sum_step_rhs s ih
    have h7 := even_alternating_factorial_sum_bridge s hs'
    have h8 := even_alternating_factorial_sum_split s
    have hneg :
        2 * (1 - ((2 * s + 1 : ℚ) * (2 * s + 2))) / ((2 * s + 2)! : ℚ) =
          -(2 * (((2 * s + 1 : ℚ) * (2 * s + 2)) - 1) / ((2 * s + 2)! : ℚ)) := by
      ring
    have hcomb :
        (∑ i ∈ Finset.Icc 1 (2 * s - 1),
            (-1 : ℚ) ^ (2 * s + 3 - i) / ((i ! : ℚ) * ((2 * s + 2 - i)! : ℚ))) +
          (-1 : ℚ) / (((2 * s)! : ℚ) * (2 ! : ℚ)) +
          (1 : ℚ) / (((2 * s + 1)! : ℚ) * (1 ! : ℚ)) =
          2 / ((2 * s + 2)! : ℚ) := by
      linarith [h6, h7, h8, hneg]
    have hmerge :
        ∑ i ∈ Finset.Icc 1 (2 * (s + 1) - 1),
            (-1 : ℚ) ^ (2 * (s + 1) + 1 - i) / ((i ! : ℚ) * ((2 * (s + 1) - i)! : ℚ)) =
          (∑ i ∈ Finset.Icc 1 (2 * s - 1),
              (-1 : ℚ) ^ (2 * s + 3 - i) / ((i ! : ℚ) * ((2 * s + 2 - i)! : ℚ))) +
            (-1 : ℚ) / (((2 * s)! : ℚ) * (2 ! : ℚ)) +
            (1 : ℚ) / (((2 * s + 1)! : ℚ) * (1 ! : ℚ)) := by
      have htop1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
      have htop2 : 2 * s = (2 * s - 1) + 1 := by omega
      rw [htop1, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * s + 1)]
      conv_lhs =>
        lhs
        rw [htop2, Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * s - 1) + 1), ← htop2]
      have hcong :
          ∑ i ∈ Finset.Icc 1 (2 * s - 1),
              (-1 : ℚ) ^ (2 * (s + 1) + 1 - i) / ((i ! : ℚ) * ((2 * (s + 1) - i)! : ℚ)) =
            ∑ i ∈ Finset.Icc 1 (2 * s - 1),
              (-1 : ℚ) ^ (2 * s + 3 - i) / ((i ! : ℚ) * ((2 * s + 2 - i)! : ℚ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show 2 * (s + 1) + 1 - i = 2 * s + 3 - i by omega,
          show 2 * (s + 1) - i = 2 * s + 2 - i by omega]
      rw [hcong]
      have ht1 :
          (-1 : ℚ) ^ (2 * (s + 1) + 1 - 2 * s) /
              (((2 * s)! : ℚ) * ((2 * (s + 1) - 2 * s)! : ℚ)) =
            (-1 : ℚ) / (((2 * s)! : ℚ) * (2 ! : ℚ)) := by
        rw [show 2 * (s + 1) + 1 - 2 * s = 3 by omega, show 2 * (s + 1) - 2 * s = 2 by omega]
        norm_num
      have ht2 :
          (-1 : ℚ) ^ (2 * (s + 1) + 1 - (2 * s + 1)) /
              (((2 * s + 1)! : ℚ) * ((2 * (s + 1) - (2 * s + 1))! : ℚ)) =
            (1 : ℚ) / (((2 * s + 1)! : ℚ) * (1 ! : ℚ)) := by
        rw [show 2 * (s + 1) + 1 - (2 * s + 1) = 2 by omega,
          show 2 * (s + 1) - (2 * s + 1) = 1 by omega]
        norm_num
      rw [ht1, ht2]
    rw [hmerge, hcomb, show 2 * (s + 1) = 2 * s + 2 by omega]

/-! ### 5. Even and Odd Nested Power-Sum Representations -/

/-- Even/odd nested power-sum representation over `ℚ`: for positive integer `x` and positive
natural `n`, `(x : ℚ) ^ n` equals `(x : ℚ)` plus a linear combination of nested double sums of
powers `j ^ (n - 2 * s)` for `1 ≤ s ≤ evenOddUpperBound n`. -/
theorem pow_eq_add_nested_sum_even_odd_rat (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    (x : ℚ) ^ n =
      (x : ℚ) +
        ∑ s ∈ Finset.Icc 1 (evenOddUpperBound n),
          (2 * (n ! : ℚ) / (((2 * s)! : ℚ) * ((n - 2 * s)! : ℚ))) *
            ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1),
              ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ (n - 2 * s) := by
  rw [pow_eq_add_sum_regrouped_rat x hx n hn]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 n) Even]
  have hodd :
      (∑ r ∈ Finset.Icc 2 n with ¬Even r,
        ((n ! : ℚ) / ((n - r)! : ℚ)) *
          (∑ i ∈ Finset.Icc 1 (r - 1),
            (-1 : ℚ) ^ (r - i + 1) / ((i ! : ℚ) * ((r - i)! : ℚ))) *
          ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ (n - r)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hr.2
    have hs_pos : 0 < s := by omega
    have hcoeff :
        (∑ i ∈ Finset.Icc 1 (r - 1),
          (-1 : ℚ) ^ (r - i + 1) / ((i ! : ℚ) * ((r - i)! : ℚ))) = 0 := by
      have hzero := odd_alternating_factorial_sum_eq_zero s hs_pos
      rw [← hzero]
      have hr1 : r - 1 = 2 * s := by omega
      rw [hr1]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [show r - i + 1 = 2 * s + 2 - i by omega, show r - i = 2 * s + 1 - i by omega]
    rw [hcoeff, mul_zero, zero_mul]
  rw [hodd, add_zero]
  refine Finset.sum_nbij' (fun r ↦ r / 2) (fun s ↦ 2 * s) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [Finset.mem_Icc, evenOddUpperBound_eq_div_two]
    obtain ⟨k, rfl⟩ := hr.2
    omega
  · intro s hs
    rw [Finset.mem_Icc, evenOddUpperBound_eq_div_two] at hs
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, even_two_mul s⟩
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨k, rfl⟩ := hr.2
    omega
  · intro s _
    omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨k, rfl⟩ := hr.2
    have hkpos : 0 < k := by omega
    have hhk : (k + k) / 2 = k := by omega
    have heven := even_alternating_factorial_sum_eq k hkpos
    have hsum_eq :
        ∑ i ∈ Finset.Icc 1 (k + k - 1),
            (-1 : ℚ) ^ (k + k - i + 1) / ((i ! : ℚ) * ((k + k - i)! : ℚ)) =
          ∑ i ∈ Finset.Icc 1 (2 * k - 1),
            (-1 : ℚ) ^ (2 * k + 1 - i) / ((i ! : ℚ) * ((2 * k - i)! : ℚ)) := by
      rw [show k + k - 1 = 2 * k - 1 by omega]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [show k + k - i + 1 = 2 * k + 1 - i by omega, show k + k - i = 2 * k - i by omega]
    rw [hhk, hsum_eq, heven, show k + k = 2 * k by omega]
    field_simp

/-- Even/odd nested power-sum representation over `ℤ`: for positive integer `x` and positive
natural `n`, `x ^ n` equals `x` plus the binomial-weighted nested sum over
`1 ≤ s ≤ evenOddUpperBound n`. -/
theorem pow_eq_add_nested_sum_even_odd (x : ℤ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    x ^ n =
      x +
        ∑ s ∈ Finset.Icc 1 (evenOddUpperBound n),
          2 * (n.choose (2 * s) : ℤ) *
            ∑ k ∈ Finset.Icc (1 : ℤ) (x - 1), ∑ j ∈ Finset.Icc (1 : ℤ) k, j ^ (n - 2 * s) := by
  apply Rat.intCast_injective
  have hrat := pow_eq_add_nested_sum_even_odd_rat x hx n hn
  push_cast
  rw [hrat]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc, evenOddUpperBound_eq_div_two] at hs
  rw [nat_choose_cast_rat (by omega : 2 * s ≤ n)]
  ring

/-- Natural-number even/odd nested power-sum representation: for positive natural numbers `x` and
`n`, `x ^ n` equals `x` plus the binomial-weighted nested sum over
`1 ≤ s ≤ evenOddUpperBound n`. -/
theorem pow_eq_add_nested_sum_even_odd_nat (x n : ℕ) (hx : 0 < x) (hn : 0 < n) :
    x ^ n =
      x +
        ∑ s ∈ Finset.Icc 1 (evenOddUpperBound n),
          2 * n.choose (2 * s) *
            ∑ k ∈ Finset.Ico 1 x, ∑ j ∈ Finset.Icc 1 k, j ^ (n - 2 * s) := by
  have hz := pow_eq_add_nested_sum_even_odd (x : ℤ) (Int.natCast_pos.mpr hx) n hn
  have hcast :
      ((x + ∑ s ∈ Finset.Icc 1 (evenOddUpperBound n),
          2 * n.choose (2 * s) *
            ∑ k ∈ Finset.Ico 1 x, ∑ j ∈ Finset.Icc 1 k, j ^ (n - 2 * s) : ℕ) : ℤ) =
        (x : ℤ) +
          ∑ s ∈ Finset.Icc 1 (evenOddUpperBound n),
            2 * (n.choose (2 * s) : ℤ) *
              ∑ k ∈ Finset.Icc (1 : ℤ) ((x : ℤ) - 1),
                ∑ j ∈ Finset.Icc (1 : ℤ) k, j ^ (n - 2 * s) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.sum_nbij' (fun k : ℕ ↦ (k : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k _
      exact Int.toNat_natCast k
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Int.toNat_of_nonneg (by omega)
    · intro k _
      refine Finset.sum_nbij' (fun j : ℕ ↦ (j : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j _
        exact Int.toNat_natCast j
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Int.toNat_of_nonneg (by omega)
      · intro j _
        simp
  exact Int.natCast_inj.mp (by rw [Nat.cast_pow, hcast]; exact hz)

/-! ### 6. Numerical Example (`x = 5, n = 7`) -/

private lemma sum_int_Icc_one_four (f : ℤ → ℚ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) 4, f k = f 1 + f 2 + f 3 + f 4 := by
  have h4 := sum_int_Icc_one_succ 3 (by norm_num) f
  have h3 := sum_int_Icc_one_succ 2 (by norm_num) f
  have h2 := sum_int_Icc_one_succ 1 (by norm_num) f
  norm_num at h4 h3 h2
  rw [h4, h3, h2]

private lemma sum_int_Icc_one_three (f : ℤ → ℚ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) 3, f k = f 1 + f 2 + f 3 := by
  have h3 := sum_int_Icc_one_succ 2 (by norm_num) f
  have h2 := sum_int_Icc_one_succ 1 (by norm_num) f
  norm_num at h3 h2
  rw [h3, h2]

private lemma sum_int_Icc_one_two (f : ℤ → ℚ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) 2, f k = f 1 + f 2 := by
  have h2 := sum_int_Icc_one_succ 1 (by norm_num) f
  norm_num at h2
  rw [h2]

private lemma sum_nested_four (p : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) 4, ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ p =
      1 + (1 + 2 ^ p) + (1 + 2 ^ p + 3 ^ p) + (1 + 2 ^ p + 3 ^ p + 4 ^ p) := by
  rw [sum_int_Icc_one_four, Finset.Icc_self, Finset.sum_singleton, sum_int_Icc_one_two,
    sum_int_Icc_one_three, sum_int_Icc_one_four]
  norm_num

/-- Numerical verification at `x = 5, n = 7`: `5 ^ 7 = 78125`, the three `s = 1, 2, 3` terms
evaluate to `67620`, `10220`, and `280`, and `5 + 67620 + 10220 + 280 = 78125`. -/
theorem example_five_pow_seven :
    (5 : ℚ) ^ 7 = 78125 ∧
      (2 * (7 ! : ℚ) / ((2 ! : ℚ) * (5 ! : ℚ))) *
          ∑ k ∈ Finset.Icc (1 : ℤ) 4, ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ 5 = 67620 ∧
      (2 * (7 ! : ℚ) / ((4 ! : ℚ) * (3 ! : ℚ))) *
          ∑ k ∈ Finset.Icc (1 : ℤ) 4, ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ 3 = 10220 ∧
      (2 * (7 ! : ℚ) / ((6 ! : ℚ) * (1 ! : ℚ))) *
          ∑ k ∈ Finset.Icc (1 : ℤ) 4, ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ 1 = 280 ∧
      (5 : ℚ) + 67620 + 10220 + 280 = 78125 := by
  have ht1 :
      (2 * (7 ! : ℚ) / ((2 ! : ℚ) * (5 ! : ℚ))) *
          ∑ k ∈ Finset.Icc (1 : ℤ) 4, ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ 5 = 67620 := by
    rw [sum_nested_four]
    norm_num [Nat.factorial]
  have ht2 :
      (2 * (7 ! : ℚ) / ((4 ! : ℚ) * (3 ! : ℚ))) *
          ∑ k ∈ Finset.Icc (1 : ℤ) 4, ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ 3 = 10220 := by
    rw [sum_nested_four]
    norm_num [Nat.factorial]
  have ht3 :
      (2 * (7 ! : ℚ) / ((6 ! : ℚ) * (1 ! : ℚ))) *
          ∑ k ∈ Finset.Icc (1 : ℤ) 4, ∑ j ∈ Finset.Icc (1 : ℤ) k, (j : ℚ) ^ 1 = 280 := by
    rw [sum_nested_four]
    norm_num [Nat.factorial]
  have hsum : (5 : ℚ) + 67620 + 10220 + 280 = 78125 := by norm_num
  have hpow : (5 : ℚ) ^ 7 = 78125 := by
    have hthm := pow_eq_add_nested_sum_even_odd_rat 5 (by norm_num) 7 (by norm_num)
    have hbound : evenOddUpperBound 7 = 3 := by
      rw [evenOddUpperBound_of_odd (by decide : Odd 7)]
    rw [hbound, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 1 + 1), Finset.Icc_self,
      Finset.sum_singleton] at hthm
    rw [show (5 : ℤ) - 1 = 4 by norm_num, show 2 * 1 = 2 by rfl, show 7 - 2 = 5 by rfl,
      show 2 * 2 = 4 by rfl, show 7 - 4 = 3 by rfl, show 2 * 3 = 6 by rfl,
      show 7 - 6 = 1 by rfl] at hthm
    rw [ht1, ht2, ht3] at hthm
    linarith
  exact ⟨hpow, ht1, ht2, ht3, hsum⟩

end Papers.arxiv_2407_17121

end
